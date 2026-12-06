#!/usr/bin/env python3
"""
S.T.A.L.K.E.R.: Soul Zone MMO 24/7 — Hybrid BitTorrent (.torrent + BEP-19 WebSeed) Builder & Verifier.

Generates:
  1. Helper files inside tools/torrent_assets/:
     - 0_READ_ME_INSTALL.txt   (UTF-8 Russian quick-start guide)
     - 1_INSTALL_SOULZONE.bat  (1-click resumable unpacker + auto-launcher downloader)
  2. Verified BitTorrent v1 metainfo (.torrent) with BEP-19 WebSeed (https://soulzone.bar/torrent-cdn/)
     and public UDP/HTTPS trackers + DHT/PEX enabled (non-private).

All 50 client shards (59.36 GiB) are streamed in parallel in RAM (zero local disk usage),
SHA-256 verified against bootstrap_manifest.txt, and sliced into 16 MiB SHA-1 pieces.

Usage:
  python tools/build_client_torrent.py --selftest
  python tools/build_client_torrent.py --prepare-assets
  python tools/build_client_torrent.py --upload-assets
  python tools/build_client_torrent.py --build-torrent --output STALKER-SoulZone-MMO-Client.torrent --workers 12
  python tools/build_client_torrent.py --verify-torrent Release-For-Testers/STALKER-SoulZone-MMO-Client.torrent
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import math
import os
import random
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import dataclass
from typing import Any

ROOT_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
DEFAULT_MANIFEST = os.path.join(ROOT_DIR, "Server", "appdata_server", "server_data", "bootstrap_manifest.txt")
ASSETS_DIR = os.path.join(ROOT_DIR, "tools", "torrent_assets")

TORRENT_ROOT_NAME = "SoulZone-Client"
PIECE_LENGTH = 16 * 1024 * 1024  # 16 MiB (~3,800 pieces for 59.36 GiB -> ~80 KiB .torrent)

GITHUB_CDN_REPO = "NegliadoV/soulzone-client-cdn"
GITHUB_CDN_TAG = "client-v1"
GITHUB_CDN_BASE = f"https://github.com/{GITHUB_CDN_REPO}/releases/download/{GITHUB_CDN_TAG}/"

WEBSEED_URLS = [
    "https://soulzone.bar/torrent-cdn/",
]

PUBLIC_TRACKERS = [
    "udp://tracker.opentrackr.org:1337/announce",
    "udp://open.stealth.si:80/announce",
    "udp://tracker.torrent.eu.org:451/announce",
    "udp://exodus.desync.com:6969/announce",
    "udp://tracker.openbittorrent.com:6969/announce",
    "https://tracker.tamersunion.org:443/announce",
]

README_FILENAME = "0_READ_ME_INSTALL.txt"
INSTALLER_FILENAME = "1_INSTALL_SOULZONE.bat"


# =============================================================================
# BENCODE ENCODER / DECODER (PURE PYTHON, BEP-3 COMPLIANT)
# =============================================================================

def bencode(obj: Any) -> bytes:
    if isinstance(obj, bool):
        raise TypeError("Bencode does not support bool directly; pass int 0/1")
    if isinstance(obj, int):
        return b"i" + str(obj).encode("ascii") + b"e"
    if isinstance(obj, bytes):
        return str(len(obj)).encode("ascii") + b":" + obj
    if isinstance(obj, str):
        raw = obj.encode("utf-8")
        return str(len(raw)).encode("ascii") + b":" + raw
    if isinstance(obj, list):
        return b"l" + b"".join(bencode(x) for x in obj) + b"e"
    if isinstance(obj, dict):
        items = []
        for k, v in obj.items():
            kb = k.encode("utf-8") if isinstance(k, str) else bytes(k)
            items.append((kb, v))
        items.sort(key=lambda kv: kv[0])
        out = [b"d"]
        for kb, v in items:
            out.append(bencode(kb))
            out.append(bencode(v))
        out.append(b"e")
        return b"".join(out)
    raise TypeError(f"Unsupported bencode type: {type(obj).__name__}")


def bdecode(data: bytes) -> Any:
    val, end = _bdecode_at(data, 0)
    if end != len(data):
        raise ValueError(f"Trailing bytes after bencoded object: {len(data) - end}")
    return val


def _bdecode_at(data: bytes, idx: int) -> tuple[Any, int]:
    ch = data[idx : idx + 1]
    if ch == b"i":
        end = data.index(b"e", idx + 1)
        return int(data[idx + 1 : end].decode("ascii")), end + 1
    if ch == b"l":
        out = []
        pos = idx + 1
        while data[pos : pos + 1] != b"e":
            item, pos = _bdecode_at(data, pos)
            out.append(item)
        return out, pos + 1
    if ch == b"d":
        out = {}
        pos = idx + 1
        while data[pos : pos + 1] != b"e":
            key, pos = _bdecode_at(data, pos)
            if not isinstance(key, bytes):
                raise ValueError("Bencode dict key must be bytes")
            val, pos = _bdecode_at(data, pos)
            out[key] = val
        return out, pos + 1
    if ch.isdigit():
        colon = data.index(b":", idx)
        length = int(data[idx:colon].decode("ascii"))
        start = colon + 1
        end = start + length
        if end > len(data):
            raise ValueError("Truncated bencode byte string")
        return data[start:end], end
    raise ValueError(f"Invalid bencode token at offset {idx}: {ch!r}")


# =============================================================================
# MANIFEST PARSING
# =============================================================================

@dataclass
class ShardInfo:
    tier: str
    name: str
    zip_bytes: int
    raw_bytes: int
    sha256: str


@dataclass
class BootstrapManifest:
    version: str
    base_zip_bytes: int
    base_raw_bytes: int
    gfx_zip_bytes: int
    gfx_raw_bytes: int
    gfx_pack_sha256: str
    shards: list[ShardInfo]


def parse_bootstrap_manifest(path_or_text: str, is_text: bool = False) -> BootstrapManifest:
    text = path_or_text if is_text else open(path_or_text, "r", encoding="utf-8").read()
    version = ""
    base_zip = 0
    base_raw = 0
    gfx_zip = 0
    gfx_raw = 0
    gfx_sha = ""
    shards: list[ShardInfo] = []
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("VERSION="):
            version = line.split("=", 1)[1].strip()
        elif line.startswith("BASE_ZIP_BYTES="):
            base_zip = int(line.split("=", 1)[1].strip())
        elif line.startswith("BASE_RAW_BYTES="):
            base_raw = int(line.split("=", 1)[1].strip())
        elif line.startswith("GFX_ZIP_BYTES="):
            gfx_zip = int(line.split("=", 1)[1].strip())
        elif line.startswith("GFX_RAW_BYTES="):
            gfx_raw = int(line.split("=", 1)[1].strip())
        elif line.startswith("GFX_PACK_SHA256="):
            gfx_sha = line.split("=", 1)[1].strip().lower()
        elif line.startswith("SHARD|"):
            parts = line.split("|")
            if len(parts) < 6:
                raise ValueError(f"Malformed SHARD line: {line}")
            shards.append(
                ShardInfo(
                    tier=parts[1].strip(),
                    name=parts[2].strip(),
                    zip_bytes=int(parts[3].strip()),
                    raw_bytes=int(parts[4].strip()),
                    sha256=parts[5].strip().lower(),
                )
            )
    if not shards:
        raise ValueError("No SHARD entries found in bootstrap manifest")
    return BootstrapManifest(
        version=version,
        base_zip_bytes=base_zip,
        base_raw_bytes=base_raw,
        gfx_zip_bytes=gfx_zip,
        gfx_raw_bytes=gfx_raw,
        gfx_pack_sha256=gfx_sha,
        shards=shards,
    )


def load_manifest_source(manifest_arg: str) -> BootstrapManifest:
    if manifest_arg.startswith("http://") or manifest_arg.startswith("https://"):
        req = urllib.request.Request(manifest_arg, headers={"User-Agent": "SoulZone-TorrentBuilder/1.0"})
        with urllib.request.urlopen(req, timeout=30) as resp:
            return parse_bootstrap_manifest(resp.read().decode("utf-8"), is_text=True)
    return parse_bootstrap_manifest(manifest_arg, is_text=False)


# =============================================================================
# HELPER ASSET GENERATION (README + 1-CLICK UNPACKER BAT)
# =============================================================================

def render_readme_bytes(mf: BootstrapManifest) -> bytes:
    total_gb = (mf.base_zip_bytes + mf.gfx_zip_bytes) / (1024 ** 3)
    raw_gb = (mf.base_raw_bytes + mf.gfx_raw_bytes) / (1024 ** 3)
    lines = [
        "==============================================================================",
        "  S.T.A.L.K.E.R.: SOUL ZONE MMO 24/7 — Полный клиент (Торрент + WebSeed)",
        "==============================================================================",
        "",
        "Официальный сайт:  https://soulzone.bar",
        "Лаунчер (прямой):  https://soulzone.bar/api/download/launcher",
        "Торрент-файл:      https://soulzone.bar/api/download/torrent",
        "",
        f"Состав раздачи: {len(mf.shards)} проверенных архивов ({total_gb:.2f} ГБ).",
        f"Место на диске после распаковки: ~{raw_gb + 2.0:.0f} ГБ (рекомендуется SSD).",
        "Чистая Anomaly 1.5.3 отдельно НЕ требуется — всё уже внутри этой раздачи.",
        "",
        "------------------------------------------------------------------------------",
        "  КАК УСТАНОВИТЬ ЗА 3 ШАГА",
        "------------------------------------------------------------------------------",
        "",
        "1. Дождитесь 100% завершения загрузки в торрент-клиенте",
        "   (qBittorrent / uTorrent / Transmission / MediaGet).",
        "",
        "2. Запустите файл 1_INSTALL_SOULZONE.bat двойным кликом.",
        "   - Укажите папку для установки игры (например: D:\\Games\\SoulZone)",
        "     или просто нажмите Enter для папки по умолчанию.",
        "   - Скрипт автоматически распакует все 50 архивов (при прерывании можно",
        "     запустить повторно — распаковка продолжится с того же места).",
        "   - В конце скрипт сам скачает актуальный SoulZone-Launcher.exe в папку",
        "     игры и запустит его.",
        "",
        "3. В открывшемся SoulZone-Launcher.exe нажмите «Обновить и играть».",
        "   Лаунчер увидит, что весь базовый клиент и HD-текстуры уже на месте,",
        "   докачает только свежий патч (~100 МБ) и сразу запустит игру.",
        "",
        "------------------------------------------------------------------------------",
        "  ПОЛЕЗНО ЗНАТЬ",
        "------------------------------------------------------------------------------",
        "- Раздача поддерживает WebSeed (скачивание напрямую с CDN на скорости",
        "  вашего интернета даже без сидеров) + обычный P2P обмен между игроками.",
        "- После распаковки исходные .zip архивы НЕ удаляются автоматически:",
        "  вы можете остаться на раздаче, чтобы помочь другим сталкерам качать быстрее,",
        "  либо удалить папку с .zip архивами вручную, чтобы освободить ~60 ГБ.",
        "- Если антивирус ругается на SoulZone-Launcher.exe, добавьте папку игры",
        "  в исключения и перекачайте лаунчер с https://soulzone.bar/api/download/launcher",
        "",
        "Удачной охоты, сталкер. Встретимся в Зоне.",
        "",
    ]
    # UTF-8 with BOM so both legacy and modern Windows Notepad render Russian cleanly
    return b"\xef\xbb\xbf" + ("\r\n".join(lines)).encode("utf-8")


def render_installer_bat_bytes(mf: BootstrapManifest) -> bytes:
    """
    Generates a clean, zero-BOM UTF-8 Windows batch unpacker.
    Avoids '!' inside echo statements so EnableDelayedExpansion never eats characters.
    """
    shard_lines = []
    for idx, sh in enumerate(mf.shards, start=1):
        shard_lines.append(f'call :extract_one {idx} "{sh.name}" "{sh.sha256}" || goto :fail_extract')

    # Check existence of all 50 shards before extracting
    check_lines = []
    for sh in mf.shards:
        check_lines.append(f'if not exist "%SRC_DIR%\\{sh.name}" (set /a MISSING+=1 & echo   [НЕ НАЙДЕН] {sh.name})')

    total_shards = len(mf.shards)
    lines = [
        "@echo off",
        "chcp 65001 >nul",
        "setlocal EnableExtensions EnableDelayedExpansion",
        "title S.T.A.L.K.E.R.: Soul Zone MMO 24/7 — Установка клиента",
        "",
        'set "SRC_DIR=%~dp0"',
        'if "%SRC_DIR:~-1%"=="\\" set "SRC_DIR=%SRC_DIR:~0,-1%"',
        'for %%I in ("%SRC_DIR%\\..") do set "PARENT_DIR=%%~fI"',
        'if "%PARENT_DIR:~-1%"=="\\" set "PARENT_DIR=%PARENT_DIR:~0,-1%"',
        'set "DEFAULT_DEST=%PARENT_DIR%\\STALKER-SoulZone-MMO"',
        f'set "TOTAL_SHARDS={total_shards}"',
        f'set "GFX_PACK_SHA={mf.gfx_pack_sha256}"',
        'set "LAUNCHER_URL=https://soulzone.bar/api/download/launcher"',
        "",
        "echo ==============================================================================",
        "echo   S.T.A.L.K.E.R.: SOUL ZONE MMO 24/7 — Распаковка полного клиента",
        "echo ==============================================================================",
        "echo.",
        'echo Папка с загруженными архивами: "%SRC_DIR%"',
        "echo.",
        "",
        "echo [1/4] Проверка наличия всех 50 архивов раздачи...",
        "set /a MISSING=0",
        *check_lines,
        'if %MISSING% GTR 0 (',
        "    echo.",
        "    echo [ОШИБКА] Не хватает %MISSING% архивов из %TOTAL_SHARDS%.",
        "    echo Дождитесь 100%% загрузки в торрент-клиенте и запустите скрипт повторно.",
        "    echo.",
        "    pause",
        "    exit /b 1",
        ")",
        "echo Все %TOTAL_SHARDS% архивов на месте.",
        "echo.",
        "",
        ":ask_dest",
        "echo Укажите папку, куда распаковать игру (рекомендуется SSD, нужно ~88 ГБ свободно).",
        'echo Нажмите Enter, чтобы использовать папку по умолчанию:',
        'echo   %DEFAULT_DEST%',
        "echo.",
        'set "DEST_DIR="',
        'set /p "DEST_DIR=Путь установки [Enter = по умолчанию]: "',
        'if "%DEST_DIR%"=="" set "DEST_DIR=%DEFAULT_DEST%"',
        'set "DEST_DIR=%DEST_DIR:"=%"',
        'if "%DEST_DIR:~-1%"=="\\" set "DEST_DIR=%DEST_DIR:~0,-1%"',
        'if /I "%DEST_DIR%"=="%SRC_DIR%" (',
        "    echo.",
        "    echo [ВНИМАНИЕ] Нельзя распаковывать прямо в папку торрента — это повредит раздачу.",
        "    echo Выберите другую папку, например: D:\\Games\\SoulZone",
        "    echo.",
        "    goto :ask_dest",
        ")",
        "",
        "echo.",
        'echo Целевая папка игры: "%DEST_DIR%"',
        "echo [2/4] Проверка свободного места на диске...",
        'for %%D in ("%DEST_DIR%") do set "SZ_DRIVE=%%~dD"',
        'set "FREE_GB=-1"',
        'call :check_free_space',
        'if not "%FREE_GB%"=="-1" (',
        '    echo Свободно на диске %SZ_DRIVE%: %FREE_GB% ГБ — требуется ~88 ГБ.',
        '    if %FREE_GB% LSS 88 (',
        "        echo [ПРЕДУПРЕЖДЕНИЕ] На диске %SZ_DRIVE% может не хватить места для полной распаковки.",
        '        set "CONT_LOW="',
        '        set /p "CONT_LOW=Продолжить всё равно? [y/N]: "',
        '        if /I not "!CONT_LOW!"=="y" goto :ask_dest',
        "    )",
        ")",
        "",
        'if not exist "%DEST_DIR%" mkdir "%DEST_DIR%"',
        'if not exist "%DEST_DIR%\\appdata" mkdir "%DEST_DIR%\\appdata"',
        'set "LEDGER=%DEST_DIR%\\appdata\\bootstrap_installed_shards.txt"',
        'if not exist "%LEDGER%" type nul > "%LEDGER%"',
        "",
        'set "USE_TAR=0"',
        'where tar.exe >nul 2>&1 && set "USE_TAR=1"',
        'if "%USE_TAR%"=="1" echo Распаковщик: встроенный Windows tar.exe (быстрый режим).',
        'if not "%USE_TAR%"=="1" echo Распаковщик: PowerShell ZipFile (резервный режим).',
        "echo.",
        "echo [3/4] Распаковка клиента (займет 5-15 минут на SSD, можно прервать и продолжить)...",
        "echo.",
        "",
        *shard_lines,
        "",
        "echo.",
        "echo Запись маркеров готовности клиента для SoulZone-Launcher...",
        'echo OK>"%DEST_DIR%\\appdata\\bootstrap_base_complete.flag"',
        'echo %GFX_PACK_SHA%>"%DEST_DIR%\\appdata\\client_gfx_pack_version.txt"',
        "",
        "echo.",
        "echo [4/4] Проверка SoulZone-Launcher.exe...",
        'if not exist "%DEST_DIR%\\SoulZone-Launcher.exe" call :download_launcher',
        "",
        "echo.",
        "echo ==============================================================================",
        "echo   УСТАНОВКА БАЗОВОГО КЛИЕНТА ЗАВЕРШЕНА",
        "echo ==============================================================================",
        'echo Папка игры: "%DEST_DIR%"',
        "echo.",
        "echo Что делать дальше:",
        "echo   1. В открывшемся лаунчере нажмите «Обновить и играть» — он докачает",
        "echo      только свежий патч (~100 МБ) и запустит Soul Zone.",
        "echo   2. Исходные .zip-архивы в папке торрента НЕ удалены: вы можете остаться",
        "echo      на раздаче для других игроков или удалить папку с архивами вручную.",
        "echo.",
        'if exist "%DEST_DIR%\\SoulZone-Launcher.exe" goto :ask_launch',
        "echo [ВНИМАНИЕ] Не удалось автоматически скачать SoulZone-Launcher.exe.",
        "echo Скачайте его вручную с https://soulzone.bar или в нашем Discord и положите в:",
        'echo   "%DEST_DIR%"',
        "echo.",
        "pause",
        "exit /b 0",
        "",
        ":ask_launch",
        'set "RUN_NOW="',
        'set /p "RUN_NOW=Запустить SoulZone-Launcher.exe прямо сейчас? [Y/n]: "',
        'if /I not "%RUN_NOW%"=="n" start "" /D "%DEST_DIR%" "%DEST_DIR%\\SoulZone-Launcher.exe"',
        "echo.",
        "pause",
        "exit /b 0",
        "",
        ":check_free_space",
        'for /f "usebackq delims=" %%F in (`powershell -NoProfile -Command "$d = $env:SZ_DRIVE.TrimEnd(\':\'); try { [int][math]::Floor((Get-PSDrive -Name $d).Free / 1GB) } catch { -1 }"`) do set "FREE_GB=%%F"',
        "exit /b 0",
        "",
        ":download_launcher",
        'echo Скачивание актуального SoulZone-Launcher.exe с %LAUNCHER_URL% ...',
        'set "SZ_URL=%LAUNCHER_URL%"',
        'set "SZ_OUT=%DEST_DIR%\\SoulZone-Launcher.exe"',
        'where curl.exe >nul 2>&1',
        'if errorlevel 1 goto :download_launcher_ps',
        'curl.exe -fL --retry 3 --connect-timeout 15 -o "%SZ_OUT%" "%SZ_URL%"',
        'if not errorlevel 1 exit /b 0',
        ":download_launcher_ps",
        'powershell -NoProfile -Command "[Net.ServicePointManager]::SecurityProtocol = [Net.SecurityProtocolType]::Tls12; Invoke-WebRequest -UseBasicParsing -Uri $env:SZ_URL -OutFile $env:SZ_OUT"',
        "exit /b 0",
        "",
        ":extract_one",
        'set "SH_IDX=%~1"',
        'set "SH_NAME=%~2"',
        'set "SH_SHA=%~3"',
        'findstr /I /X /C:"%SH_SHA%" "%LEDGER%" >nul 2>&1',
        "if not errorlevel 1 (",
        "    echo   [%SH_IDX%/%TOTAL_SHARDS%] %SH_NAME% — уже распакован, пропуск.",
        "    exit /b 0",
        ")",
        "echo   [%SH_IDX%/%TOTAL_SHARDS%] Распаковка %SH_NAME% ...",
        'set "SZ_ZIP=%SRC_DIR%\\%SH_NAME%"',
        'set "SZ_DEST=%DEST_DIR%"',
        'if not "%USE_TAR%"=="1" goto :extract_one_ps',
        'tar.exe -xf "%SZ_ZIP%" -C "%SZ_DEST%"',
        "if not errorlevel 1 goto :extract_one_ok",
        "echo     tar.exe вернул ошибку, повтор через PowerShell ZipFile...",
        ":extract_one_ps",
        'powershell -NoProfile -Command "Add-Type -AssemblyName System.IO.Compression.FileSystem; $z = [System.IO.Compression.ZipFile]::OpenRead($env:SZ_ZIP); try { foreach ($e in $z.Entries) { $p = Join-Path $env:SZ_DEST $e.FullName; if ($e.FullName.EndsWith(\'/\') -or $e.FullName.EndsWith(\'\\\')) { New-Item -ItemType Directory -Force -Path $p | Out-Null } else { $d = Split-Path -Parent $p; if ($d) { New-Item -ItemType Directory -Force -Path $d | Out-Null }; [System.IO.Compression.ZipFileExtensions]::ExtractToFile($e, $p, $true) } } } finally { $z.Dispose() }"',
        "if errorlevel 1 exit /b 1",
        ":extract_one_ok",
        'echo %SH_SHA%>>"%LEDGER%"',
        "exit /b 0",
        "",
        ":fail_extract",
        "echo.",
        "echo [ОШИБКА] Не удалось распаковать архив %SH_NAME%.",
        "echo Проверьте свободное место на диске и перепроверьте хеш раздачи в торрент-клиенте.",
        "echo После исправления просто запустите 1_INSTALL_SOULZONE.bat снова — распаковка продолжится.",
        "echo.",
        "pause",
        "exit /b 1",
        "",
    ]
    # Strict UTF-8 WITHOUT BOM + CRLF for Windows cmd.exe
    return ("\r\n".join(lines)).encode("utf-8")


# =============================================================================
# PARALLEL RAM-STREAMING PIECE HASHER (ZERO DISK USED)
# =============================================================================

@dataclass
class TorrentFileSpec:
    name: str
    length: int
    expected_sha256: str | None
    url: str | None = None
    inline_bytes: bytes | None = None


class StreamingPieceCollector:
    """
    Thread-safe BitTorrent v1 piece hasher supporting parallel out-of-order streaming
    of files with exact cross-file piece stitching in RAM.
    """

    def __init__(self, files: list[TorrentFileSpec], piece_length: int = PIECE_LENGTH) -> None:
        self.files = files
        self.piece_length = piece_length
        self.starts: list[int] = []
        offset = 0
        for f in files:
            self.starts.append(offset)
            offset += f.length
        self.total_bytes = offset
        self.num_pieces = math.ceil(self.total_bytes / self.piece_length) if self.total_bytes > 0 else 0
        self._lock = threading.Lock()
        self.piece_hashes: list[bytes | None] = [None] * self.num_pieces
        # For pieces split across multiple files: piece_idx -> list[(offset_in_piece, bytes)]
        self._fragments: dict[int, list[tuple[int, bytes]]] = {}

    def expected_piece_len(self, piece_idx: int) -> int:
        if piece_idx == self.num_pieces - 1:
            rem = self.total_bytes - piece_idx * self.piece_length
            return rem
        return self.piece_length

    def feed_file_stream(self, file_idx: int, chunk_iter) -> tuple[int, str]:
        """
        Consumes bytes of files[file_idx] from chunk_iter, computes SHA-256 of the file,
        hashes interior complete pieces immediately (zero memory retained), and stores
        only cross-file boundary fragments.
        """
        spec = self.files[file_idx]
        file_start = self.starts[file_idx]
        pos_in_file = 0
        sha256 = hashlib.sha256()

        # Current piece assembly buffer for this file (at most piece_length bytes in flight)
        cur_piece_idx: int | None = None
        cur_piece_start_offset_in_piece: int = 0
        cur_piece_buf = bytearray()

        def flush_piece_buf() -> None:
            nonlocal cur_piece_idx, cur_piece_start_offset_in_piece, cur_piece_buf
            if cur_piece_idx is None or not cur_piece_buf:
                return
            p_idx = cur_piece_idx
            exp_len = self.expected_piece_len(p_idx)
            if cur_piece_start_offset_in_piece == 0 and len(cur_piece_buf) == exp_len:
                digest = hashlib.sha1(cur_piece_buf).digest()
                with self._lock:
                    if self.piece_hashes[p_idx] is not None:
                        raise RuntimeError(f"Duplicate hash for piece {p_idx}")
                    self.piece_hashes[p_idx] = digest
            else:
                frag = bytes(cur_piece_buf)
                start_off = cur_piece_start_offset_in_piece
                with self._lock:
                    frags = self._fragments.setdefault(p_idx, [])
                    frags.append((start_off, frag))
                    # Eagerly finalize if all bytes of this boundary piece are now present!
                    total_frag_len = sum(len(b) for _, b in frags)
                    if total_frag_len == exp_len:
                        frags.sort(key=lambda t: t[0])
                        h = hashlib.sha1()
                        cursor = 0
                        for off, data in frags:
                            if off != cursor:
                                raise RuntimeError(
                                    f"Boundary piece {p_idx} gap/overlap: expected offset {cursor}, got {off}"
                                )
                            h.update(data)
                            cursor += len(data)
                        if cursor != exp_len:
                            raise RuntimeError(f"Boundary piece {p_idx} length mismatch: {cursor} != {exp_len}")
                        self.piece_hashes[p_idx] = h.digest()
                        del self._fragments[p_idx]
            cur_piece_idx = None
            cur_piece_start_offset_in_piece = 0
            cur_piece_buf = bytearray()

        for chunk in chunk_iter:
            if not chunk:
                continue
            sha256.update(chunk)
            mv = memoryview(chunk)
            c_off = 0
            c_len = len(mv)
            while c_off < c_len:
                global_pos = file_start + pos_in_file
                p_idx = global_pos // self.piece_length
                off_in_piece = global_pos % self.piece_length
                space_left_in_piece = self.expected_piece_len(p_idx) - off_in_piece

                if cur_piece_idx is None:
                    cur_piece_idx = p_idx
                    cur_piece_start_offset_in_piece = off_in_piece
                elif cur_piece_idx != p_idx:
                    flush_piece_buf()
                    cur_piece_idx = p_idx
                    cur_piece_start_offset_in_piece = off_in_piece

                take = min(c_len - c_off, space_left_in_piece)
                cur_piece_buf.extend(mv[c_off : c_off + take])
                c_off += take
                pos_in_file += take

                if off_in_piece + take == self.expected_piece_len(p_idx):
                    flush_piece_buf()

        flush_piece_buf()

        digest_hex = sha256.hexdigest().lower()
        if pos_in_file != spec.length:
            raise RuntimeError(f"{spec.name}: byte length mismatch ({pos_in_file} != {spec.length})")
        if spec.expected_sha256 and digest_hex != spec.expected_sha256.lower():
            raise RuntimeError(f"{spec.name}: SHA-256 mismatch ({digest_hex} != {spec.expected_sha256})")
        return pos_in_file, digest_hex

    def finalize_pieces(self) -> bytes:
        if self._fragments:
            leftover = sorted(self._fragments.keys())
            raise RuntimeError(f"Unresolved boundary fragments remain for pieces: {leftover[:10]}")
        missing = [i for i, h in enumerate(self.piece_hashes) if h is None]
        if missing:
            raise RuntimeError(f"Missing piece hashes for indices: {missing[:10]}")
        return b"".join(self.piece_hashes)  # type: ignore[arg-type]


def stream_url_chunks(url: str, expected_len: int, chunk_size: int = 1024 * 1024, max_retries: int = 5):
    """Resumable HTTP/HTTPS byte stream generator using Range headers on retry."""
    downloaded = 0
    attempt = 0
    while downloaded < expected_len:
        headers = {"User-Agent": "SoulZone-TorrentBuilder/1.0"}
        if downloaded > 0:
            headers["Range"] = f"bytes={downloaded}-{expected_len - 1}"
        req = urllib.request.Request(url, headers=headers)
        try:
            with urllib.request.urlopen(req, timeout=60) as resp:
                if downloaded > 0 and resp.status != 206:
                    raise RuntimeError(f"Expected HTTP 206 on resume for {url}, got {resp.status}")
                while True:
                    block = resp.read(chunk_size)
                    if not block:
                        break
                    downloaded += len(block)
                    yield block
                    attempt = 0
        except Exception as exc:
            attempt += 1
            if attempt > max_retries:
                raise RuntimeError(f"Failed streaming {url} at byte {downloaded}/{expected_len}: {exc}") from exc
            sleep_s = min(15, 2 ** attempt)
            print(f"[Retry {attempt}/{max_retries}] {os.path.basename(url)} @ {downloaded}/{expected_len}: {exc} (wait {sleep_s}s)", flush=True)
            time.sleep(sleep_s)


def build_torrent_metainfo(files: list[TorrentFileSpec], pieces_blob: bytes, piece_length: int = PIECE_LENGTH) -> tuple[bytes, str, str]:
    info_files = [{"length": f.length, "path": [f.name]} for f in files]
    info_dict = {
        "name": TORRENT_ROOT_NAME,
        "piece length": piece_length,
        "pieces": pieces_blob,
        "files": info_files,
    }
    info_bencoded = bencode(info_dict)
    infohash_hex = hashlib.sha1(info_bencoded).hexdigest().lower()

    meta: dict[str, Any] = {
        "announce": PUBLIC_TRACKERS[0],
        "announce-list": [[tr] for tr in PUBLIC_TRACKERS],
        "url-list": WEBSEED_URLS if len(WEBSEED_URLS) > 1 else WEBSEED_URLS[0],
        "comment": "S.T.A.L.K.E.R.: Soul Zone MMO 24/7 — Полный клиент (WebSeed + P2P). https://soulzone.bar",
        "created by": "SoulZone-TorrentBuilder/1.0",
        "creation date": int(time.time()),
        "encoding": "UTF-8",
        "info": info_dict,
    }
    torrent_bytes = bencode(meta)

    magnet_parts = [
        f"xt=urn:btih:{infohash_hex}",
        f"dn={urllib.parse.quote('STALKER-SoulZone-MMO-Client')}",
    ]
    for tr in PUBLIC_TRACKERS:
        magnet_parts.append(f"tr={urllib.parse.quote(tr, safe='')}")
    for ws in WEBSEED_URLS:
        magnet_parts.append(f"ws={urllib.parse.quote(ws, safe='')}")
    magnet_uri = "magnet:?" + "&".join(magnet_parts)
    return torrent_bytes, infohash_hex, magnet_uri


# =============================================================================
# GITHUB RELEASE UPLOADER
# =============================================================================

def resolve_github_token() -> str:
    for env_name in ("GITHUB_TOKEN", "GH_TOKEN"):
        val = os.environ.get(env_name, "").strip()
        if val:
            return val
    key_path = os.path.join(ROOT_DIR, "Server", "github_token.key")
    if os.path.isfile(key_path):
        val = open(key_path, "r", encoding="utf-8").read().strip()
        if val:
            return val
    try:
        proc = subprocess.run(
            ["git", "credential", "fill"],
            input=b"protocol=https\nhost=github.com\n\n",
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            timeout=8,
            check=False,
        )
        if proc.returncode == 0 and proc.stdout:
            for ln in proc.stdout.decode("utf-8", errors="ignore").splitlines():
                if ln.startswith("password="):
                    val = ln.split("=", 1)[1].strip()
                    if val:
                        return val
    except Exception:
        pass
    return ""


def github_upload_release_asset(repo: str, tag: str, asset_name: str, data: bytes, content_type: str, token: str) -> str:
    headers = {
        "Authorization": f"Bearer {token}",
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "SoulZone-TorrentBuilder/1.0",
    }
    rel_url = f"https://api.github.com/repos/{repo}/releases/tags/{tag}"
    with urllib.request.urlopen(urllib.request.Request(rel_url, headers=headers), timeout=30) as resp:
        rel = json.loads(resp.read().decode("utf-8"))

    for existing in rel.get("assets", []):
        if existing.get("name") == asset_name:
            del_url = f"https://api.github.com/repos/{repo}/releases/assets/{existing['id']}"
            urllib.request.urlopen(urllib.request.Request(del_url, headers=headers, method="DELETE"), timeout=30).read()
            print(f"[GitHub] Replaced existing asset {asset_name} (id={existing['id']})", flush=True)

    upload_base = rel["upload_url"].split("{", 1)[0]
    upload_url = f"{upload_base}?name={urllib.parse.quote(asset_name)}"
    up_headers = {**headers, "Content-Type": content_type, "Content-Length": str(len(data))}
    req = urllib.request.Request(upload_url, data=data, headers=up_headers, method="POST")
    with urllib.request.urlopen(req, timeout=120) as resp:
        res = json.loads(resp.read().decode("utf-8"))
        dl_url = res.get("browser_download_url", "")
        print(f"[GitHub] Uploaded {asset_name} ({len(data):,} bytes) -> {dl_url}", flush=True)
        return dl_url


# =============================================================================
# VERIFIER (REAL HTTP RANGE WEBSEED PIECE CHECK)
# =============================================================================

def verify_torrent_file(torrent_path: str, test_webseed: bool = True) -> None:
    raw = open(torrent_path, "rb").read()
    meta = bdecode(raw)
    info = meta[b"info"]
    info_benc = bencode(info)
    infohash = hashlib.sha1(info_benc).hexdigest().lower()

    root_name = info[b"name"].decode("utf-8")
    piece_len = int(info[b"piece length"])
    pieces_raw = info[b"pieces"]
    assert len(pieces_raw) % 20 == 0, "pieces length not multiple of 20"
    num_pieces = len(pieces_raw) // 20

    files_meta = info[b"files"]
    files: list[tuple[str, int, int]] = []
    offset = 0
    for fm in files_meta:
        path_str = "/".join(p.decode("utf-8") for p in fm[b"path"])
        flen = int(fm[b"length"])
        files.append((path_str, offset, flen))
        offset += flen
    total_bytes = offset
    expected_num_pieces = math.ceil(total_bytes / piece_len)
    assert num_pieces == expected_num_pieces, f"piece count {num_pieces} != {expected_num_pieces}"

    url_list_raw = meta.get(b"url-list")
    if isinstance(url_list_raw, bytes):
        webseeds = [url_list_raw.decode("utf-8")]
    elif isinstance(url_list_raw, list):
        webseeds = [u.decode("utf-8") for u in url_list_raw]
    else:
        webseeds = []

    print(f"[Verify] Torrent: {torrent_path} ({len(raw):,} bytes)")
    print(f"[Verify] Name:    {root_name}")
    print(f"[Verify] Hash:    {infohash}")
    print(f"[Verify] Files:   {len(files)} | Total: {total_bytes:,} bytes ({total_bytes / (1024**3):.2f} GiB)")
    print(f"[Verify] Pieces:  {num_pieces} x {piece_len // (1024*1024)} MiB")
    print(f"[Verify] WebSeed: {webseeds}")

    if not test_webseed or not webseeds:
        return

    ws_base = webseeds[0].rstrip("/")

    def fetch_global_range(g_start: int, g_end: int) -> bytes:
        """Simulates a real BEP-19 BitTorrent client fetching byte span [g_start, g_end) across files."""
        buf = bytearray()
        for rel_path, f_start, f_len in files:
            f_end = f_start + f_len
            if f_end <= g_start or f_start >= g_end:
                continue
            lo = max(g_start, f_start) - f_start
            hi = min(g_end, f_end) - f_start - 1
            url = f"{ws_base}/{root_name}/{rel_path}"
            req = urllib.request.Request(
                url,
                headers={"Range": f"bytes={lo}-{hi}", "User-Agent": "SoulZone-WebSeedVerifier/1.0"},
            )
            with urllib.request.urlopen(req, timeout=60) as r:
                if r.status not in (200, 206):
                    raise RuntimeError(f"Unexpected HTTP {r.status} for {url}")
                data = r.read()
                if r.status == 200:
                    data = data[lo : hi + 1]
                expected_slice = hi - lo + 1
                if len(data) != expected_slice:
                    raise RuntimeError(f"Short read on {url}: {len(data)} != {expected_slice}")
                buf.extend(data)
        return bytes(buf)

    # Check Piece #0 (spans README + BAT + head of soulzone_bin_01.zip!),
    # a mid cross-file boundary piece (bin_01 -> base_01), and the LAST piece!
    bin_end = files[2][1] + files[2][2]
    cross_piece = bin_end // piece_len
    check_indices = sorted(set([0, cross_piece, num_pieces - 1]))
    for p_idx in check_indices:
        g_start = p_idx * piece_len
        g_end = min(total_bytes, g_start + piece_len)
        expected_sha1 = pieces_raw[p_idx * 20 : (p_idx + 1) * 20].hex()
        t0 = time.perf_counter()
        fetched = fetch_global_range(g_start, g_end)
        actual_sha1 = hashlib.sha1(fetched).hexdigest()
        dt = time.perf_counter() - t0
        ok = actual_sha1 == expected_sha1
        print(
            f"[Verify] WebSeed Piece #{p_idx:4d} ({len(fetched):>8,d} B in {dt:.2f}s): "
            f"{'PASS' if ok else 'FAIL'} sha1={actual_sha1}"
        )
        if not ok:
            raise RuntimeError(f"Piece #{p_idx} SHA-1 mismatch! expected={expected_sha1} actual={actual_sha1}")
    print("[Verify] ALL CHECKS PASSED 100%.")


# =============================================================================
# SELF-TEST FOR STREAMING PIECE SLICER
# =============================================================================

def run_selftest() -> None:
    rng = random.Random(42)
    piece_len = 64  # small piece size to stress every boundary alignment
    # Tiny files, exact piece multiples, misaligned cross-file boundaries, uneven tail
    sizes = [11, 23, 30, 128, 65, 1, 63, 199, 5, 70]
    raw_blobs = [rng.randbytes(sz) for sz in sizes]
    specs = [
        TorrentFileSpec(
            name=f"file_{i:02d}.bin",
            length=len(b),
            expected_sha256=hashlib.sha256(b).hexdigest(),
            inline_bytes=b,
        )
        for i, b in enumerate(raw_blobs)
    ]

    collector = StreamingPieceCollector(specs, piece_length=piece_len)
    # Shuffle worker order & chunk sizes to verify thread-safety and out-of-order stitching
    order = list(range(len(specs)))
    rng.shuffle(order)

    def feed_one(idx: int):
        data = raw_blobs[idx]
        pos = 0
        chunks = []
        while pos < len(data):
            step = rng.randint(1, 37)
            chunks.append(data[pos : pos + step])
            pos += step
        collector.feed_file_stream(idx, chunks)

    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
        list(ex.map(feed_one, order))

    streamed_pieces = collector.finalize_pieces()

    # Ground-truth naive concatenation
    joined = b"".join(raw_blobs)
    naive_pieces = b"".join(
        hashlib.sha1(joined[i : i + piece_len]).digest()
        for i in range(0, len(joined), piece_len)
    )
    assert streamed_pieces == naive_pieces, "Piece hashes differed from naive concatenation!"

    # Also test bencode/bdecode round-trip
    tor_bytes, ih, mag = build_torrent_metainfo(specs, streamed_pieces, piece_length=piece_len)
    dec = bdecode(tor_bytes)
    assert dec[b"info"][b"pieces"] == naive_pieces
    assert hashlib.sha1(bencode(dec[b"info"])).hexdigest() == ih
    print(f"[SelfTest] PASS: {len(specs)} files, {len(joined)} bytes, {len(naive_pieces)//20} pieces, infohash={ih}")


# =============================================================================
# CLI ENTRYPOINT
# =============================================================================

def main() -> None:
    parser = argparse.ArgumentParser(description="Soul Zone MMO Hybrid BitTorrent Builder")
    parser.add_argument("--manifest", default=DEFAULT_MANIFEST, help="Path or URL to bootstrap_manifest.txt")
    parser.add_argument("--cdn-base", default=GITHUB_CDN_BASE, help="Base URL for streaming shards")
    parser.add_argument("--assets-dir", default=ASSETS_DIR, help="Directory for generated README/BAT assets")
    parser.add_argument("--output", default=os.path.join(ROOT_DIR, "Release-For-Testers", "STALKER-SoulZone-MMO-Client.torrent"))
    parser.add_argument("--workers", type=int, default=12, help="Parallel streaming workers")
    parser.add_argument("--selftest", action="store_true", help="Run unit self-test on piece slicer & bencoder")
    parser.add_argument("--prepare-assets", action="store_true", help="Write 0_READ_ME_INSTALL.txt and 1_INSTALL_SOULZONE.bat")
    parser.add_argument("--upload-assets", action="store_true", help="Upload README and BAT to GitHub client-v1 release")
    parser.add_argument("--build-torrent", action="store_true", help="Stream all shards in RAM and write .torrent + .json")
    parser.add_argument("--upload-torrent", action="store_true", help="Upload built .torrent to GitHub client-v1 release")
    parser.add_argument("--verify-torrent", default="", help="Verify an existing .torrent file (including live WebSeed check)")
    parser.add_argument("--skip-webseed-check", action="store_true", help="Skip live HTTP check in --verify-torrent")
    args = parser.parse_args()

    if args.selftest:
        run_selftest()
        if not (args.prepare_assets or args.upload_assets or args.build_torrent or args.verify_torrent):
            return

    if args.verify_torrent:
        verify_torrent_file(args.verify_torrent, test_webseed=not args.skip_webseed_check)
        return

    mf = load_manifest_source(args.manifest)
    readme_bytes = render_readme_bytes(mf)
    installer_bytes = render_installer_bat_bytes(mf)

    if args.prepare_assets or args.upload_assets or args.build_torrent:
        os.makedirs(args.assets_dir, exist_ok=True)
        with open(os.path.join(args.assets_dir, README_FILENAME), "wb") as f:
            f.write(readme_bytes)
        with open(os.path.join(args.assets_dir, INSTALLER_FILENAME), "wb") as f:
            f.write(installer_bytes)
        print(
            f"[Assets] Generated {README_FILENAME} ({len(readme_bytes):,} B) & "
            f"{INSTALLER_FILENAME} ({len(installer_bytes):,} B) in {args.assets_dir}",
            flush=True,
        )

    if args.upload_assets:
        tok = resolve_github_token()
        if not tok:
            raise SystemExit("Missing GitHub token (set GITHUB_TOKEN or configure git credential helper)")
        github_upload_release_asset(GITHUB_CDN_REPO, GITHUB_CDN_TAG, README_FILENAME, readme_bytes, "text/plain; charset=utf-8", tok)
        github_upload_release_asset(GITHUB_CDN_REPO, GITHUB_CDN_TAG, INSTALLER_FILENAME, installer_bytes, "text/plain; charset=utf-8", tok)

    if args.build_torrent:
        cdn_base = args.cdn_base.rstrip("/") + "/"
        specs: list[TorrentFileSpec] = [
            TorrentFileSpec(
                name=README_FILENAME,
                length=len(readme_bytes),
                expected_sha256=hashlib.sha256(readme_bytes).hexdigest(),
                inline_bytes=readme_bytes,
            ),
            TorrentFileSpec(
                name=INSTALLER_FILENAME,
                length=len(installer_bytes),
                expected_sha256=hashlib.sha256(installer_bytes).hexdigest(),
                inline_bytes=installer_bytes,
            ),
        ]
        for sh in mf.shards:
            specs.append(
                TorrentFileSpec(
                    name=sh.name,
                    length=sh.zip_bytes,
                    expected_sha256=sh.sha256,
                    url=cdn_base + sh.name,
                )
            )

        collector = StreamingPieceCollector(specs, piece_length=PIECE_LENGTH)
        print(
            f"[Build] Hashing {len(specs)} files ({collector.total_bytes / (1024**3):.2f} GiB -> "
            f"{collector.num_pieces} pieces of {PIECE_LENGTH // (1024*1024)} MiB) with {args.workers} workers...",
            flush=True,
        )
        t0 = time.perf_counter()
        done_bytes = 0
        done_files = 0
        prog_lock = threading.Lock()

        def process_one(idx: int) -> None:
            nonlocal done_bytes, done_files
            sp = specs[idx]
            ft0 = time.perf_counter()
            if sp.inline_bytes is not None:
                collector.feed_file_stream(idx, [sp.inline_bytes])
            else:
                assert sp.url is not None
                collector.feed_file_stream(idx, stream_url_chunks(sp.url, sp.length))
            fdt = time.perf_counter() - ft0
            with prog_lock:
                done_bytes += sp.length
                done_files += 1
                elapsed = max(0.001, time.perf_counter() - t0)
                avg_mibs = (done_bytes / (1024 * 1024)) / elapsed
                pct = (done_bytes / collector.total_bytes) * 100.0
                print(
                    f"  [{done_files:2d}/{len(specs)}] {sp.name:28s} "
                    f"{sp.length / (1024*1024):7.1f} MiB in {fdt:5.1f}s | "
                    f"Total {pct:5.1f}% ({avg_mibs:5.1f} MiB/s)",
                    flush=True,
                )

        # Feed inline tiny files first, then fan out remote downloads in parallel
        for i, sp in enumerate(specs):
            if sp.inline_bytes is not None:
                process_one(i)

        remote_indices = [i for i, sp in enumerate(specs) if sp.inline_bytes is None]
        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.workers)) as ex:
            futures = [ex.submit(process_one, idx) for idx in remote_indices]
            for fut in concurrent.futures.as_completed(futures):
                fut.result()

        pieces_blob = collector.finalize_pieces()
        tor_bytes, infohash, magnet_uri = build_torrent_metainfo(specs, pieces_blob, piece_length=PIECE_LENGTH)

        out_dir = os.path.dirname(os.path.abspath(args.output))
        os.makedirs(out_dir, exist_ok=True)
        with open(args.output, "wb") as f:
            f.write(tor_bytes)

        meta_json = {
            "filename": os.path.basename(args.output),
            "torrent_bytes": len(tor_bytes),
            "infohash": infohash,
            "magnet": magnet_uri,
            "root_name": TORRENT_ROOT_NAME,
            "files_count": len(specs),
            "total_bytes": collector.total_bytes,
            "total_gib": round(collector.total_bytes / (1024 ** 3), 2),
            "piece_length": PIECE_LENGTH,
            "pieces_count": collector.num_pieces,
            "webseeds": WEBSEED_URLS,
            "trackers": PUBLIC_TRACKERS,
            "manifest_version": mf.version,
            "built_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        }
        json_path = args.output + ".json"
        with open(json_path, "w", encoding="utf-8") as f:
            json.dump(meta_json, f, ensure_ascii=False, indent=2)

        dt = time.perf_counter() - t0
        print(
            f"[Build] DONE in {dt:.1f}s! Torrent: {args.output} ({len(tor_bytes):,} B) | "
            f"InfoHash: {infohash}",
            flush=True,
        )

        if args.upload_torrent:
            tok = resolve_github_token()
            if not tok:
                raise SystemExit("Missing GitHub token for --upload-torrent")
            github_upload_release_asset(
                GITHUB_CDN_REPO,
                GITHUB_CDN_TAG,
                os.path.basename(args.output),
                tor_bytes,
                "application/x-bittorrent",
                tok,
            )
            github_upload_release_asset(
                GITHUB_CDN_REPO,
                GITHUB_CDN_TAG,
                os.path.basename(json_path),
                json.dumps(meta_json, ensure_ascii=False, indent=2).encode("utf-8"),
                "application/json",
                tok,
            )


if __name__ == "__main__":
    main()
