"""Tiny always-on-top overlay showing CPU / RAM / GPU usage and per-drive
free space, read / write speed and active time.

- The overlay ignores the mouse (clicks pass through to whatever is below).
- Clicking the tray icon (taskbar, bottom-right) opens a settings popup:
  show/hide the overlay for a while, game mode (RAM / GPU / network / ping), edit mode (drag to move), reset position,
  opacity, run at startup, language (Korean / English), exit. Right-click the
  icon for quick toggles. In edit mode, double-click the overlay (or press
  Done in the popup) to finish.
- Settings live in perf_overlay.json next to this script ("drives" picks
  which drives to show; plugged-in USB storage is added by itself).

Requires: psutil. GPU stats use nvml.dll, which ships with the NVIDIA driver.
"""
import ctypes
import ctypes.wintypes as wintypes
import json
import os
import queue
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import tkinter as tk
import traceback
import winreg

import psutil

from win_tray import TrayIcon


HERE = os.path.dirname(os.path.abspath(__file__))
CONFIG_PATH = os.path.join(HERE, "perf_overlay.json")
LOG_PATH = os.path.join(HERE, "perf_overlay.log")
RESTART_FLAG = "--restarted-at"  # followed by the epoch time of an nvml.dll-fault restart
_instance_mutex = None
TASK_NAME = "PerfOverlay"
# Older versions registered here; Windows' startup-app runner was seen skipping it.
RUN_KEY = r"Software\Microsoft\Windows\CurrentVersion\Run"
RUN_NAME = "PerfOverlay"
INTERVAL_MS = 1000
HIDDEN_INTERVAL_MS = 15000

BG = "#111418"
FG = "#e8e8e8"
DIM = "#8a9099"
TRACK = "#262b32"
ACCENT = "#4da3ff"
ACCENT_HOVER = "#6ab4ff"
PANEL = "#1b1f25"
BTN = "#2a3038"
BTN_HOVER = "#353c46"

GWL_EXSTYLE = -20
WS_EX_LAYERED = 0x00080000
WS_EX_TRANSPARENT = 0x00000020
WS_EX_TOOLWINDOW = 0x00000080
WS_EX_NOACTIVATE = 0x08000000
HWND_TOPMOST = -1
SWP_NOSIZE, SWP_NOMOVE, SWP_NOACTIVATE = 0x1, 0x2, 0x10
GW_HWNDNEXT = 2
DWMWA_CLOAKED = 14

# Screen-capture tools the overlay must never cover (lowercase process names).
CAPTURE_TOOLS = {"snippingtool.exe", "screenclippinghost.exe", "screensketch.exe",
                 "sharex.exe", "greenshot.exe", "lightshot.exe", "picpick.exe"}

STRINGS = {
    "ko": {
        "show": "오버레이 표시",
        "show_sub": "끄면 다시 켤 때까지 숨김",
        "game": "게임 모드",
        "game_sub": "RAM · GPU · 네트워크 · 핑을 한 줄로 표시",
        "position": "위치",
        "move": "위치 편집",
        "done": "완료",
        "top_right": "우측 상단으로",
        "move_hint": "오버레이를 드래그해서 옮기세요. 더블클릭해도 완료됩니다.",
        "opacity": "투명도",
        "startup": "Windows 시작 시 실행",
        "startup_error": "설정 확인 실패",
        "language": "언어",
        "quit": "종료",
        "settings": "설정",
        "move_mode": "위치 편집 모드",
        "hidden_tip": "Perf Overlay (숨김)",
        "game_tip": "[게임 모드]",
        "game_tip_auto": "[게임 모드 · 자동]",
        "auto_game": "게임 실행 시 자동 전환",
        "auto_game_sub": "게임이 켜지면 게임 모드, 끄면 원래대로",
        "auto_game_on": "감지됨: {name}",
        "hover_hide": "마우스 올리면 숨기기",
        "hover_hide_sub": "커서가 오면 사라지고, 벗어나면 다시 표시",
        "threads": "{n} 스레드",
        "disk_used": "{pct}% 사용 / {total}",
        "disk_free": "{free} 여유",
        "disk_read": "읽기",
        "disk_write": "쓰기",
        "disk_active": "활성",
    },
    "en": {
        "show": "Show overlay",
        "show_sub": "Hidden until you turn it back on",
        "game": "Game mode",
        "game_sub": "RAM · GPU · network · ping on one line",
        "position": "Position",
        "move": "Move",
        "done": "Done",
        "top_right": "Snap to top-right",
        "move_hint": "Drag the overlay to move it. Double-click it to finish.",
        "opacity": "Opacity",
        "startup": "Start with Windows",
        "startup_error": "Check failed",
        "language": "Language",
        "quit": "Quit",
        "settings": "Settings",
        "move_mode": "Move mode",
        "hidden_tip": "Perf Overlay (hidden)",
        "game_tip": "[Game mode]",
        "game_tip_auto": "[Game mode · auto]",
        "auto_game": "Auto-switch for games",
        "auto_game_sub": "Game mode while a game is running",
        "auto_game_on": "Detected: {name}",
        "hover_hide": "Hide on mouse-over",
        "hover_hide_sub": "Fades out while the cursor is over it",
        "threads": "{n} threads",
        "disk_used": "{pct}% of {total}",
        "disk_free": "{free} free",
        "disk_read": "R",
        "disk_write": "W",
        "disk_active": "busy",
    },
}
LANGUAGES = [("ko", "한국어"), ("en", "English")]


def default_language():
    """Korean if Windows' UI language is Korean (primary language id 0x12), else English."""
    try:
        return "ko" if ctypes.windll.kernel32.GetUserDefaultUILanguage() & 0x3FF == 0x12 else "en"
    except Exception:
        return "en"


def load_color(pct):
    if pct >= 85:
        return "#ff5c5c"
    if pct >= 60:
        return "#ffb84d"
    return "#4cd964"


def load_config(path):
    """Tolerate partial, older and manually edited settings without losing extra keys."""
    defaults = {"x": None, "y": None, "alpha": 0.85, "drives": ["C:\\", "D:\\"],
                "game_mode": False, "lang": default_language(), "auto_game": True,
                "extra_games": [], "not_games": [], "hover_hide": True, "ping_host": "1.1.1.1",
                "usb_drives": True, "show_net": False}
    try:
        with open(path, encoding="utf-8-sig") as f:
            data = json.load(f)
    except (OSError, ValueError, RecursionError):
        return defaults
    if not isinstance(data, dict):
        return defaults
    # Older releases showed a NET row on the desktop. Keep it on upgrades only.
    if "drives" in data and "usb_drives" not in data and "ping_host" not in data:
        defaults["show_net"] = True
    cfg = {**defaults, **data}
    for key, value in defaults.items():
        if isinstance(value, bool) and not isinstance(cfg[key], bool):
            cfg[key] = value
    for key in ("x", "y"):
        if type(cfg[key]) is not int:
            cfg[key] = None
    if type(cfg["alpha"]) not in (int, float) or not 0.3 <= cfg["alpha"] <= 1:
        cfg["alpha"] = defaults["alpha"]
    if not isinstance(cfg["lang"], str) or cfg["lang"] not in STRINGS:
        cfg["lang"] = defaults["lang"]
    for key in ("extra_games", "not_games"):
        names = cfg[key]
        cfg[key] = [n for n in names if isinstance(n, str) and n] if isinstance(names, list) else []
    drives = cfg["drives"]
    if isinstance(drives, list):
        valid = [d[0].upper() + ":\\" for d in drives
                 if isinstance(d, str) and re.fullmatch(r"[A-Za-z]:[\\/]?", d)]
        cfg["drives"] = list(dict.fromkeys(valid)) if valid or not drives else defaults["drives"]
    else:
        cfg["drives"] = defaults["drives"]
    host = cfg["ping_host"]
    if not isinstance(host, str) or not host.strip() or "\x00" in host or len(host) > 253:
        cfg["ping_host"] = defaults["ping_host"]
    return cfg


def save_config(path, data):
    """Never truncate the previous settings if a write fails or is interrupted."""
    tmp = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=os.path.dirname(path),
                                         prefix=".perf-overlay-", suffix=".tmp", delete=False) as f:
            tmp = f.name
            json.dump(data, f, indent=2)
        os.replace(tmp, path)
        tmp = None
    finally:
        if tmp:
            try:
                os.unlink(tmp)
            except OSError:
                pass


class Sampler:
    """One outstanding read per device group. A stalled driver cannot block Tk or queue more reads."""

    def __init__(self, reader, post, receive):
        self.reader, self.post, self.receive = reader, post, receive
        self.jobs = queue.SimpleQueue()
        self.thread = None
        self.epoch = 0
        self.started = None
        self.active = self.stale = False

    def request(self, *args):
        if self.started is not None:
            if self.active and not self.stale and time.monotonic() - self.started >= 3:
                self.stale = True
                self.receive(None)
            return False
        if self.thread is None:
            self.thread = threading.Thread(target=self._run, name=type(self.reader).__name__,
                                           daemon=True)
            self.thread.start()
        self.active, self.stale = True, False
        self.started = time.monotonic()
        self.jobs.put((self.epoch, args))
        return True

    def pause(self):
        if self.active:
            self.active = False
            self.epoch += 1
            self.jobs.put(None)  # release handles on their own thread

    def stop(self):
        self.pause()
        self.receive = None  # do not retain a bound Tk callback during driver shutdown
        if self.thread:
            self.jobs.put(False)

    def _run(self):
        log_after = 0
        while True:
            job = self.jobs.get()
            if job is False:
                return
            result = None
            try:
                if job is None:
                    self.reader.close()
                else:
                    epoch, args = job
                    if epoch == self.epoch:
                        result = self.reader.read(*args)
            except Exception:
                if time.monotonic() >= log_after:
                    traceback.print_exc()
                    log_after = time.monotonic() + 60
            if job is not None:
                self.post(self._deliver, epoch, result)

    def _deliver(self, epoch, result):
        self.started = None
        if self.active and self.epoch == epoch:
            self.receive(result)


class Gpu:
    """NVIDIA GPU utilization and VRAM via NVML."""

    class _Util(ctypes.Structure):
        _fields_ = [("gpu", ctypes.c_uint), ("memory", ctypes.c_uint)]

    class _Mem(ctypes.Structure):
        _fields_ = [("total", ctypes.c_ulonglong), ("free", ctypes.c_ulonglong),
                    ("used", ctypes.c_ulonglong)]

    RETRY_S = 5

    def __init__(self):
        self.handle = None
        self.nvml = None
        self.retry_at = 0.0
        self.crashed = False  # nvml.dll faulted; it can't be used again in this process
        self.loaded = False

    def close(self):
        if self.handle is not None and not self.crashed:
            self.handle = None
            try:
                self.nvml.nvmlShutdown()
            except OSError:
                self.crashed = True

    def _connect(self):
        self.handle = None
        try:
            self.nvml.nvmlShutdown()  # harmless if not initialized; drops a stale session
            if self.nvml.nvmlInit_v2() == 0:
                h = ctypes.c_void_p()
                if self.nvml.nvmlDeviceGetHandleByIndex_v2(0, ctypes.byref(h)) == 0:
                    self.handle = h
        except OSError:
            self.crashed = True
        if self.handle is None:
            self.retry_at = time.monotonic() + self.RETRY_S

    def read(self):
        """Returns (util %, used GB, total GB), or None if unavailable.

        An error code (e.g. GPU lost, driver not ready at logon) reconnects a few
        seconds later. An access violation inside nvml.dll (seen once, likely a
        stale handle after a driver reset) is different: nvml stays locked up in
        this process and any further call hangs, so it sets `crashed` and the
        overlay restarts itself.
        """
        if not self.loaded:
            self.loaded = True
            try:
                self.nvml = ctypes.WinDLL("nvml.dll")
            except OSError:
                return None  # no NVIDIA driver
        if self.nvml is None or self.crashed:
            return None
        if self.handle is None:
            if time.monotonic() < self.retry_at:
                return None
            self._connect()
            if self.handle is None:
                return None
        util, mem = self._Util(), self._Mem()
        try:
            ok = (self.nvml.nvmlDeviceGetUtilizationRates(self.handle, ctypes.byref(util)) == 0
                  and self.nvml.nvmlDeviceGetMemoryInfo(self.handle, ctypes.byref(mem)) == 0)
        except OSError:  # access violation inside nvml.dll
            self.crashed, self.handle = True, None
            return None
        if not ok:
            self.handle = None
            self.retry_at = time.monotonic() + self.RETRY_S
            return None
        return util.gpu, mem.used / 2**30, mem.total / 2**30



class _DiskPerf(ctypes.Structure):
    """DISK_PERFORMANCE; times are in 100 ns units."""
    _fields_ = [("bytes_read", ctypes.c_longlong), ("bytes_written", ctypes.c_longlong),
                ("read_time", ctypes.c_longlong), ("write_time", ctypes.c_longlong),
                ("idle_time", ctypes.c_longlong), ("read_count", wintypes.DWORD),
                ("write_count", wintypes.DWORD), ("queue_depth", wintypes.DWORD),
                ("split_count", wintypes.DWORD), ("query_time", ctypes.c_longlong),
                ("device_number", wintypes.DWORD), ("manager", wintypes.WCHAR * 8)]


_k32 = ctypes.WinDLL("kernel32", use_last_error=True)
_k32.CreateFileW.restype = wintypes.HANDLE
_k32.CreateFileW.argtypes = [wintypes.LPCWSTR, wintypes.DWORD, wintypes.DWORD, wintypes.LPVOID,
                             wintypes.DWORD, wintypes.DWORD, wintypes.HANDLE]
_k32.DeviceIoControl.argtypes = [wintypes.HANDLE, wintypes.DWORD, wintypes.LPVOID, wintypes.DWORD,
                                 wintypes.LPVOID, wintypes.DWORD,
                                 ctypes.POINTER(wintypes.DWORD), wintypes.LPVOID]
_k32.CloseHandle.argtypes = [wintypes.HANDLE]
_k32.GetDriveTypeW.argtypes = [wintypes.LPCWSTR]
INVALID_HANDLE = wintypes.HANDLE(-1).value
IOCTL_DISK_PERFORMANCE = 0x70020
IOCTL_STORAGE_QUERY_PROPERTY = 0x2D1400
DRIVE_REMOVABLE, DRIVE_FIXED = 2, 3
PLUG_IN_BUSES = {7, 12, 13}  # STORAGE_BUS_TYPE: USB, SD, MMC


class _StorageQuery(ctypes.Structure):
    """STORAGE_PROPERTY_QUERY; all zeros asks for the device descriptor."""
    _fields_ = [("property_id", wintypes.DWORD), ("query_type", wintypes.DWORD),
                ("extra", ctypes.c_ubyte * 4)]


class _StorageDevice(ctypes.Structure):
    """STORAGE_DEVICE_DESCRIPTOR, with room for the id strings Windows appends."""
    _fields_ = [("version", wintypes.DWORD), ("size", wintypes.DWORD),
                ("device_type", ctypes.c_ubyte), ("device_type_modifier", ctypes.c_ubyte),
                ("removable_media", ctypes.c_ubyte), ("command_queueing", ctypes.c_ubyte),
                ("vendor_offset", wintypes.DWORD), ("product_offset", wintypes.DWORD),
                ("revision_offset", wintypes.DWORD), ("serial_offset", wintypes.DWORD),
                ("bus_type", wintypes.DWORD), ("raw_length", wintypes.DWORD),
                ("raw", ctypes.c_ubyte * 1024)]


def open_volume(drive):
    """Handle to a volume (e.g. C:), or None. No read/write access, so no admin needed."""
    h = _k32.CreateFileW("\\\\.\\" + drive.rstrip("\\"), 0, 3, None, 3, 0, None)  # share r/w, OPEN_EXISTING
    return None if h in (None, INVALID_HANDLE) else h


def is_plug_in(drive):
    """True for storage that gets plugged in: USB sticks, external disks, memory cards.

    An external disk calls itself a fixed drive just like an internal one, so
    the bus it's attached through decides.
    """
    kind = _k32.GetDriveTypeW(drive)
    if kind == DRIVE_REMOVABLE:
        return True
    if kind != DRIVE_FIXED:  # network, CD, RAM disk
        return False
    h = open_volume(drive)
    if h is None:
        return False
    q, d, n = _StorageQuery(), _StorageDevice(), wintypes.DWORD()
    ok = _k32.DeviceIoControl(h, IOCTL_STORAGE_QUERY_PROPERTY, ctypes.byref(q), ctypes.sizeof(q),
                              ctypes.byref(d), ctypes.sizeof(d), ctypes.byref(n), None)
    _k32.CloseHandle(h)
    return bool(ok) and d.bus_type in PLUG_IN_BUSES


class DiskIO:
    """Read / write throughput and active time of one volume (e.g. C:).

    Asks the volume itself (IOCTL_DISK_PERFORMANCE), so it's per drive letter
    even when several share a physical disk, and needs no admin: the handle is
    opened with no read/write access. Active time is Task Manager's "활성
    시간": the share of the interval the volume had I/O in flight.
    """

    RETRY_S = 10

    def __init__(self, drive, removable):
        self.drive = drive
        # A handle left open would keep Windows from safely removing the drive.
        self.hold = not removable
        self.handle = None
        self.last = None
        self.retry_at = 0.0

    def _release(self):
        if self.handle is not None:
            _k32.CloseHandle(self.handle)
        self.handle = None

    def close(self):
        self._release()
        self.last = None

    def read(self):
        """Returns (read B/s, write B/s, active %), or None if unavailable."""
        if self.handle is None:
            if time.monotonic() < self.retry_at:
                return None
            self.handle = open_volume(self.drive)
            if self.handle is None:
                self.retry_at = time.monotonic() + self.RETRY_S
                return None
        p, n = _DiskPerf(), wintypes.DWORD()
        if not _k32.DeviceIoControl(self.handle, IOCTL_DISK_PERFORMANCE, None, 0, ctypes.byref(p),
                                    ctypes.sizeof(p), ctypes.byref(n), None):
            self.close()  # e.g. the drive was removed; reopen later
            self.retry_at = time.monotonic() + self.RETRY_S
            return None
        if not self.hold:
            self._release()
        prev, self.last = self.last, p
        if prev is None:
            return 0.0, 0.0, 0.0
        span = p.query_time - prev.query_time  # 100 ns units
        if not 0 < span < 3e7:  # >3 s: not sampled meanwhile (hidden / game mode); start over
            return 0.0, 0.0, 0.0
        sec = span / 1e7
        rd = max(0, p.bytes_read - prev.bytes_read) / sec
        wr = max(0, p.bytes_written - prev.bytes_written) / sec
        active = 100.0 * (1 - (p.idle_time - prev.idle_time) / span)
        return rd, wr, max(0.0, min(100.0, active))


class Drives:
    """Sample I/O every second. Refresh capacity and device types much less often."""

    RESCAN_S = 15

    def __init__(self, cfg):
        self.configured = tuple(cfg["drives"])
        self.usb = cfg["usb_drives"]
        self.readers = {}
        self.usage = {}
        self.mask = None
        self.rescan_at = 0

    def close(self):
        for reader in self.readers.values():
            reader.close()
        self.readers.clear()
        self.mask = None

    def _scan(self, mask):
        candidates = list(self.configured)
        if self.usb:
            for bit in range(26):
                drive = f"{chr(65 + bit)}:\\"
                if mask & (1 << bit) and drive not in candidates:
                    candidates.append(drive)
        usage = {}
        for drive in candidates:
            if not mask & (1 << (ord(drive[0]) - 65)):
                continue
            removable = is_plug_in(drive)
            if drive not in self.configured and not removable:
                continue
            try:
                usage[drive] = psutil.disk_usage(drive)
            except OSError:  # unplugged or empty card reader
                continue
            reader = self.readers.get(drive)
            if reader is None or reader.hold == removable:
                if reader:
                    reader.close()
                self.readers[drive] = DiskIO(drive, removable)
        for drive in self.readers.keys() - usage.keys():
            self.readers.pop(drive).close()
        self.usage, self.mask = usage, mask
        self.rescan_at = time.monotonic() + self.RESCAN_S

    def read(self, force=False):
        mask = _k32.GetLogicalDrives()
        if not mask:
            return None
        if force or mask != self.mask or time.monotonic() >= self.rescan_at:
            self._scan(mask)
        return self.usage, {d: self.readers[d].read() for d in self.usage}


class _Guid(ctypes.Structure):
    _fields_ = [("bytes", ctypes.c_ubyte * 16)]


class _IfRow2(ctypes.Structure):
    """MIB_IF_ROW2 (1352 bytes), including link speeds and byte counters."""
    _fields_ = [("luid", ctypes.c_uint64), ("index", wintypes.ULONG), ("guid", _Guid),
                ("alias", wintypes.WCHAR * 257), ("description", wintypes.WCHAR * 257),
                ("phys_len", wintypes.ULONG), ("phys", ctypes.c_ubyte * 32),
                ("perm_phys", ctypes.c_ubyte * 32), ("mtu", wintypes.ULONG),
                ("type", wintypes.ULONG), ("tunnel_type", ctypes.c_int),
                ("media_type", ctypes.c_int), ("phys_medium", ctypes.c_int),
                ("access_type", ctypes.c_int), ("direction", ctypes.c_int),
                ("flags", ctypes.c_ubyte), ("oper_status", ctypes.c_int),
                ("admin_status", ctypes.c_int), ("connect_state", ctypes.c_int),
                ("network_guid", _Guid), ("connection_type", ctypes.c_int),
                ("tx_speed", ctypes.c_uint64), ("rx_speed", ctypes.c_uint64),
                ("in_octets", ctypes.c_uint64)] + [
                (f"_c{i}", ctypes.c_uint64) for i in range(8)] + [
                ("out_octets", ctypes.c_uint64)] + [
                (f"_d{i}", ctypes.c_uint64) for i in range(8)]


_iphlp = ctypes.WinDLL("iphlpapi")
_iphlp.IcmpCreateFile.restype = wintypes.HANDLE
_iphlp.IcmpSendEcho.argtypes = [wintypes.HANDLE, wintypes.DWORD, wintypes.LPVOID, wintypes.WORD,
                                wintypes.LPVOID, wintypes.LPVOID, wintypes.DWORD, wintypes.DWORD]


_iphlp.IcmpCloseHandle.argtypes = [wintypes.HANDLE]


def ipv4(host):
    """IPv4 address as the integer Windows' IPAddr expects, or None if it can't resolve."""
    try:
        return int.from_bytes(socket.inet_aton(socket.gethostbyname(host)), "little")
    except (OSError, UnicodeError, ValueError):
        return None


class Net:
    """Down / up speed of the adapter Windows routes internet traffic through.

    Reads just one interface, including for legacy configurations with a NET row.
    """

    ROUTE_DEST = ipv4("1.1.1.1")  # any internet address works; it only picks the route
    REPICK_S = 30                 # follow a switch to Wi-Fi / VPN

    def __init__(self):
        self.reset()

    def reset(self):
        self.row = _IfRow2()
        self.picked_at, self.last = -1e9, None

    def _pick(self):
        idx = wintypes.DWORD()
        self.picked_at = time.monotonic()
        if _iphlp.GetBestInterface(wintypes.DWORD(self.ROUTE_DEST), ctypes.byref(idx)) != 0:
            self.row, self.last = _IfRow2(), None
            return False
        if idx.value != self.row.index:
            # GetIfEntry2 prioritizes a nonzero LUID, even when the index changed.
            self.row, self.last = _IfRow2(), None
            self.row.index = idx.value
        return True

    def read(self):
        """Returns (down B/s, up B/s), or None while offline."""
        now = time.monotonic()
        if not self.row.index or now - self.picked_at > self.REPICK_S:
            if not self._pick():
                return None
        if _iphlp.GetIfEntry2(ctypes.byref(self.row)) != 0:
            self.reset()
            return None
        prev, self.last = self.last, (self.row.in_octets, self.row.out_octets, now)
        if prev is None or not 0 < now - prev[2] < 3:
            return 0.0, 0.0
        dt = now - prev[2]
        return max(0, self.row.in_octets - prev[0]) / dt, max(0, self.row.out_octets - prev[1]) / dt


class Pinger:
    """A single ICMP worker, created only on entering a visible game mode."""

    TIMEOUT_MS = 1000

    def __init__(self, host):
        self.host = host
        self.rtt = None
        self.active = threading.Event()
        self.thread = None
        self.epoch = 0
        self.lock = threading.Lock()

    def set_active(self, on):
        if on == self.active.is_set():
            return
        with self.lock:
            self.epoch += 1
            self.rtt = None
            if not on:
                self.active.clear()
                return
            self.active.set()
            if self.thread is None:
                self.thread = threading.Thread(target=self._run, name="PerfOverlay-Ping", daemon=True)
                self.thread.start()

    def _ping(self, handle, addr, reply):
        if not handle or handle == INVALID_HANDLE or addr is None:
            return -1
        if not _iphlp.IcmpSendEcho(handle, addr, b"perf", 4, None, reply, len(reply),
                                   self.TIMEOUT_MS):
            return -1
        # A reply such as "destination unreachable" is not a successful echo.
        if int.from_bytes(reply.raw[4:8], "little"):
            return -1
        return int.from_bytes(reply.raw[8:12], "little")

    def _run(self):
        reply = ctypes.create_string_buffer(64)
        while True:
            self.active.wait()
            epoch = self.epoch
            handle = None
            try:
                handle = _iphlp.IcmpCreateFile()
                addr = None
                while self.active.is_set() and epoch == self.epoch:
                    start = time.monotonic()
                    if addr is None:
                        addr = ipv4(self.host)
                    if epoch != self.epoch:
                        break
                    rtt = self._ping(handle, addr, reply)
                    with self.lock:
                        if epoch == self.epoch:
                            self.rtt = rtt
                    time.sleep(max(0.0, 1.0 - (time.monotonic() - start)))
                    if not handle or handle == INVALID_HANDLE:
                        break  # retry creation, without spinning
            except OSError:
                with self.lock:
                    if epoch == self.epoch:
                        self.rtt = -1
                time.sleep(1)
            finally:
                if handle and handle != INVALID_HANDLE:
                    _iphlp.IcmpCloseHandle(handle)


def fmt_rate_short(bps):
    """At most 4 characters: 512K, 2.1M, 85M."""
    k = bps / 1024
    if k < 999.5:
        return f"{k:.0f}K"
    m = k / 1024
    return f"{m:.1f}M" if m < 9.95 else f"{m:.0f}M"


def fmt_rate(bps):
    """At most 8 characters: 0 B/s, 512 KB/s, 3.4 MB/s, 85 MB/s, 1.2 GB/s."""
    for unit in ("B/s", "KB/s", "MB/s"):
        if bps < 999.5:
            if unit == "B/s" or bps >= 9.95:
                return f"{bps:.0f} {unit}"
            return f"{bps:.1f} {unit}"
        bps /= 1024
    return f"{bps:.1f} GB/s"


def fmt_size(nbytes):
    gb = nbytes / 2**30
    return f"{gb / 1024:.1f} TB" if gb >= 1000 else f"{gb:.0f} GB"


def _run_hidden(args):
    return subprocess.run(args, capture_output=True, text=True, errors="replace", timeout=15,
                          creationflags=subprocess.CREATE_NO_WINDOW)


def named_exe():
    """Path of PerfOverlay.exe, a copy of pythonw.exe kept in runtime/.

    Under its own process name the overlay survives commands that end every
    "pythonw" on the PC, and Task Manager shows what it is. runtime/ is laid out
    like a venv, so the copy uses the installed Python's library and packages.
    """
    if os.path.basename(sys.executable).lower() == "perfoverlay.exe":
        return sys.executable
    base = sys.base_prefix
    pythonw = os.path.join(os.path.dirname(sys.executable), "pythonw.exe")
    fallback = pythonw if os.path.exists(pythonw) else sys.executable
    if sys.prefix != base:  # started from a real venv: its packages aren't in base
        return fallback
    scripts = os.path.join(HERE, "runtime", "Scripts")
    exe = os.path.join(scripts, "PerfOverlay.exe")
    try:
        os.makedirs(scripts, exist_ok=True)
        for name in os.listdir(base):
            if re.fullmatch(r"python3\d*\.dll|vcruntime140(_1)?\.dll", name, re.I):
                shutil.copy2(os.path.join(base, name), scripts)
        with open(os.path.join(HERE, "runtime", "pyvenv.cfg"), "w", encoding="utf-8") as f:
            f.write(f"home = {base}\ninclude-system-site-packages = true\n"
                    f"version = {sys.version.split()[0]}\n")
        shutil.copy2(os.path.join(base, "pythonw.exe"), exe)
    except OSError as e:  # e.g. the files are in use by a running overlay
        print(time.strftime("%Y-%m-%d %H:%M:%S"), "PerfOverlay.exe not refreshed:", e,
              file=sys.stderr)
    return exe if os.path.exists(exe) else fallback


def startup_task_exists():
    return _run_hidden(["schtasks", "/Query", "/TN", TASK_NAME]).returncode == 0


def set_startup_task(enable):
    """Start with Windows via a per-user Task Scheduler logon task.

    A logon task doesn't need admin when it's limited to the current user, and
    unlike the Run key it isn't subject to the startup-app runner skipping it.
    The 15 s delay lets the taskbar come up so the tray icon can register.
    """
    if enable:
        exe = named_exe().replace("'", "''")
        script = os.path.abspath(__file__).replace("'", "''")
        directory = HERE.replace("'", "''")
        ps = f"""
$u = "$env:USERDOMAIN\\$env:USERNAME"
$a = New-ScheduledTaskAction -Execute '{exe}' -Argument '"{script}"' -WorkingDirectory '{directory}'
$t = New-ScheduledTaskTrigger -AtLogOn -User $u
$t.Delay = 'PT15S'
$p = New-ScheduledTaskPrincipal -UserId $u -LogonType Interactive -RunLevel Limited
$s = New-ScheduledTaskSettingsSet -AllowStartIfOnBatteries -DontStopIfGoingOnBatteries `
     -ExecutionTimeLimit ([TimeSpan]::Zero) -MultipleInstances IgnoreNew `
     -RestartCount 3 -RestartInterval (New-TimeSpan -Minutes 1)
Register-ScheduledTask -TaskName '{TASK_NAME}' -Action $a -Trigger $t -Principal $p -Settings $s -Force -ErrorAction Stop | Out-Null
"""
    else:
        ps = f"Unregister-ScheduledTask -TaskName '{TASK_NAME}' -Confirm:$false -ErrorAction SilentlyContinue"
    r = _run_hidden(["powershell", "-NoProfile", "-NonInteractive", "-Command", ps])
    if r.returncode != 0:
        print(time.strftime("%Y-%m-%d %H:%M:%S"), "startup task failed:", r.stderr.strip(),
              file=sys.stderr)
    return r.returncode == 0


# Store install folders whose executables count as games (matched lowercase).
GAME_DIRS = ("\\steamapps\\common\\", "\\riot games\\", "\\epic games\\",
             "\\gog games\\", "\\xboxgames\\")
# Launchers, clients and crash handlers living in those folders or in Windows'
# game list that shouldn't flip the overlay into game mode.
NOT_GAMES = {"steam.exe", "steamwebhelper.exe", "epicgameslauncher.exe",
             "riotclientservices.exe", "riotclientux.exe", "riotclientuxrender.exe",
             "leagueclient.exe", "leagueclientux.exe", "leagueclientuxrender.exe",
             "unitycrashhandler64.exe", "unitycrashhandler32.exe", "crashreportclient.exe"}


def foreground_pid():
    pid = wintypes.DWORD()
    u = ctypes.windll.user32
    u.GetWindowThreadProcessId(u.GetForegroundWindow(), ctypes.byref(pid))
    return pid.value


class GameDetector:
    """Decides whether a process is a game.

    A process counts if its exe is in Windows' own Game Bar list
    (HKCU\\System\\GameConfigStore), sits under a store install folder (Steam,
    Riot, Epic, GOG, Xbox), or is listed in the config's "extra_games".
    """

    def __init__(self, extra=(), ignore=()):
        self.extra = {e.lower() for e in extra}
        self.ignore = NOT_GAMES | {e.lower() for e in ignore}
        self.known, self.known_names, self.loaded_at = set(), set(), -1e9

    def _reload(self):
        known = set()
        try:
            with winreg.OpenKey(winreg.HKEY_CURRENT_USER,
                                r"System\GameConfigStore\Children") as k:
                i = 0
                while True:
                    try:
                        sub = winreg.EnumKey(k, i)
                    except OSError:
                        break
                    i += 1
                    try:
                        with winreg.OpenKey(k, sub) as sk:
                            exe, _ = winreg.QueryValueEx(sk, "MatchedExeFullPath")
                            known.add(os.path.normcase(exe))
                    except OSError:
                        pass
        except OSError:
            pass
        self.known = known
        self.known_names = {os.path.basename(p) for p in known}
        self.loaded_at = time.monotonic()

    def match(self, pid):
        """Returns (create_time, exe name) if pid is a game, else None."""
        if time.monotonic() - self.loaded_at > 300:  # Game Bar learns new games over time
            self._reload()
        try:
            p = psutil.Process(pid)
            created = p.create_time()
        except psutil.Error:
            return None
        try:
            exe = os.path.normcase(p.exe())  # lowercase on Windows
            name = os.path.basename(exe)
        except psutil.Error:  # e.g. an elevated game: only its name is readable
            exe = None
            try:
                name = p.name().lower()
            except psutil.Error:
                return None
        if name in self.ignore:
            return None
        if exe is None:
            hit = name in self.extra or name in self.known_names
        else:
            hit = (exe in self.known or exe in self.extra or name in self.extra
                   or any(d in exe for d in GAME_DIRS))
        return (created, name) if hit else None


def migrate_legacy_startup():
    """Move a Run-key registration from older versions over to the logon task."""
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY, 0,
                            winreg.KEY_QUERY_VALUE | winreg.KEY_SET_VALUE) as k:
            winreg.QueryValueEx(k, RUN_NAME)
            if set_startup_task(True):
                winreg.DeleteValue(k, RUN_NAME)
    except OSError:
        pass  # no legacy entry


def work_area():
    """Primary monitor's work area (excludes the taskbar) as (left, top, right, bottom)."""
    class RECT(ctypes.Structure):
        _fields_ = [("l", ctypes.c_long), ("t", ctypes.c_long),
                    ("r", ctypes.c_long), ("b", ctypes.c_long)]
    rc = RECT()
    ctypes.windll.user32.SystemParametersInfoW(48, 0, ctypes.byref(rc), 0)  # SPI_GETWORKAREA
    return rc.l, rc.t, rc.r, rc.b


def virtual_screen():
    """Bounding box of all monitors as (left, top, right, bottom)."""
    gsm = ctypes.windll.user32.GetSystemMetrics
    x, y = gsm(76), gsm(77)
    return x, y, x + gsm(78), y + gsm(79)


def round_corners(hwnd):
    try:  # Windows 11: DWMWA_WINDOW_CORNER_PREFERENCE = 33, DWMWCP_ROUND = 2
        pref = ctypes.c_int(2)
        ctypes.windll.dwmapi.DwmSetWindowAttribute(hwnd, 33, ctypes.byref(pref), 4)
    except Exception:
        pass


class Slider:
    """Flat horizontal slider drawn on a canvas; snaps to `step`."""

    def __init__(self, parent, s, lo, hi, step, value, on_change):
        self.lo, self.hi, self.step, self.value, self.on_change = lo, hi, step, value, on_change
        self.h, self.r = round(20 * s), round(7 * s)
        self.c = tk.Canvas(parent, height=self.h, bg=PANEL, highlightthickness=0, bd=0,
                           cursor="hand2")
        self.c.bind("<Configure>", lambda e: self._draw())
        self.c.bind("<Button-1>", self._drag)
        self.c.bind("<B1-Motion>", self._drag)

    def _draw(self):
        c, r, y = self.c, self.r, self.h / 2
        w = c.winfo_width()
        x = r + (w - 2 * r) * (self.value - self.lo) / (self.hi - self.lo)
        c.delete("all")
        c.create_line(r, y, w - r, y, fill=TRACK, width=r * 0.6, capstyle="round")
        c.create_line(r, y, x, y, fill=ACCENT, width=r * 0.6, capstyle="round")
        c.create_oval(x - r, y - r, x + r, y + r, fill=FG, outline="")

    def _drag(self, e):
        w, r = self.c.winfo_width(), self.r
        f = min(1.0, max(0.0, (e.x - r) / max(1, w - 2 * r)))
        v = round((self.lo + f * (self.hi - self.lo)) / self.step) * self.step
        if v != self.value:
            self.value = v
            self._draw()
            self.on_change(v)


class Toggle:
    """Windows-style on/off switch drawn on a canvas."""

    def __init__(self, parent, s, value, on_change):
        self.value, self.on_change = value, on_change
        self.enabled = True
        self.w, self.h = round(40 * s), round(20 * s)
        self.c = tk.Canvas(parent, width=self.w, height=self.h, bg=PANEL,
                           highlightthickness=0, bd=0, cursor="hand2")
        self.c.bind("<Button-1>", self._click)
        self._draw()

    def _draw(self):
        c, w, h = self.c, self.w, self.h
        r = h / 2
        col = ACCENT if self.value else TRACK
        c.delete("all")
        c.create_oval(0, 0, h, h, fill=col, outline="")
        c.create_oval(w - h, 0, w, h, fill=col, outline="")
        c.create_rectangle(r, 0, w - r, h, fill=col, outline="")
        kx, kr = (w - r if self.value else r), r - 4
        c.create_oval(kx - kr, r - kr, kx + kr, r + kr, fill=FG if self.value else DIM,
                      outline="")

    def _click(self, e):
        if not self.enabled:
            return
        self.value = not self.value
        self._draw()
        self.on_change(self.value)

    def set(self, value):
        if value != self.value:
            self.value = value
            self._draw()


class SettingsPopup:
    """Flyout-style settings window shown above the tray, like Windows' own flyouts.

    Closes on Esc, the ✕ button, or when it loses focus (except while in edit
    mode, so it can stay open as the Done button while the overlay is dragged).
    """

    def __init__(self, overlay):
        self.o = o = overlay
        s, t = o.s, o.t
        self.win = win = tk.Toplevel(o.root)
        win.withdraw()  # stay hidden until placed
        win.overrideredirect(True)
        win.attributes("-topmost", True)
        win.configure(bg=PANEL, highlightthickness=1, highlightbackground="#323843")

        pad = round(16 * s)
        body = tk.Frame(win, bg=PANEL, padx=pad, pady=round(12 * s))
        body.pack(fill="both", expand=True)

        head = tk.Frame(body, bg=PANEL)
        head.pack(fill="x")
        tk.Label(head, text="Perf Overlay", bg=PANEL, fg=FG,
                 font=("Segoe UI Semibold", 11)).pack(side="left")
        close = tk.Label(head, text="✕", bg=PANEL, fg=DIM, font=("Segoe UI", 10),
                         cursor="hand2")
        close.pack(side="right")
        close.bind("<Button-1>", lambda e: self.close())
        close.bind("<Enter>", lambda e: close.configure(fg=FG))
        close.bind("<Leave>", lambda e: close.configure(fg=DIM))

        self.show_toggle = self._toggle_row(body, t("show"), t("show_sub"),
                                            o.visible, o.set_visible)
        self.game_toggle = self._toggle_row(body, t("game"), t("game_sub"),
                                            o.cfg["game_mode"], o.set_game_mode)
        self.auto_toggle = self._toggle_row(body, t("auto_game"), t("auto_game_sub"),
                                            o.cfg["auto_game"], o.set_auto_game)
        self._toggle_row(body, t("hover_hide"), t("hover_hide_sub"),
                         o.cfg["hover_hide"], o.set_hover_hide)

        self._section(body, t("position"))
        self.pos_row = row = tk.Frame(body, bg=PANEL)
        row.pack(fill="x")
        row.columnconfigure((0, 1), weight=1, uniform="b")
        self.edit_btn = self._button(row, "", o.toggle_edit)
        self.edit_btn.grid(row=0, column=0, sticky="ew", padx=(0, round(4 * s)))
        self._button(row, t("top_right"), o.reset_position).grid(
            row=0, column=1, sticky="ew", padx=(round(4 * s), 0))
        self.hint = tk.Label(body, text=t("move_hint"), bg=PANEL, fg=DIM, font=("Segoe UI", 8),
                             anchor="w", justify="left", wraplength=round(255 * s))

        alpha_head = self._section(body, t("opacity"))
        self.alpha_lbl = tk.Label(alpha_head, text="", bg=PANEL, fg=FG, font=("Consolas", 9))
        self.alpha_lbl.pack(side="right")
        self.slider = Slider(body, s, 30, 100, 5, round(o.cfg["alpha"] * 100), self._alpha)
        self.slider.c.pack(fill="x")
        self._alpha_text()

        startup = tk.Frame(body, bg=PANEL)
        startup.pack(fill="x", pady=(round(14 * s), 0))
        self.startup_label = tk.Label(startup, text=t("startup"), bg=PANEL, fg=FG,
                                      font=("Segoe UI", 9))
        self.startup_label.pack(side="left")
        self.startup = Toggle(startup, s, bool(o._startup_state), o.set_startup)
        self.startup.c.pack(side="right")
        o.set_startup(None)  # query only; never wait for schtasks in a Tk callback
        self.startup_status()

        lang = tk.Frame(body, bg=PANEL)
        lang.pack(fill="x", pady=(round(12 * s), 0))
        tk.Label(lang, text=t("language"), bg=PANEL, fg=FG,
                 font=("Segoe UI", 9)).pack(side="left")
        seg = tk.Frame(lang, bg=PANEL)
        seg.pack(side="right")
        for code, name in LANGUAGES:
            b = self._button(seg, name, lambda c=code: o.set_language(c), padx=round(8 * s))
            if code == o.cfg["lang"]:
                b.base = ACCENT
                b.configure(bg=ACCENT, fg="#0b0d10")
            b.pack(side="left", padx=(round(4 * s), 0))

        tk.Frame(body, bg="#2a2f36", height=1).pack(fill="x", pady=round(12 * s))
        foot = tk.Frame(body, bg=PANEL)
        foot.pack(fill="x")
        self._button(foot, t("quit"), o.quit, padx=round(18 * s)).pack(side="right")

        self.refresh()
        round_corners(ctypes.windll.user32.GetParent(win.winfo_id()))

        win.bind("<Escape>", lambda e: self.close())
        self._focus_job = None
        win.bind("<FocusOut>", self._lost_focus)
        win.deiconify()
        win.lift()
        win.focus_force()

    def startup_status(self, failed=False):
        self.startup.enabled = not self.o._startup_busy
        self.startup.c.configure(cursor="hand2" if self.startup.enabled else "wait")
        label = self.o.t("startup")
        if not self.startup.enabled:
            label += " …"
        else:
            self.startup.set(bool(self.o._startup_state))
        if failed:
            label += " · " + self.o.t("startup_error")
        self.startup_label.configure(text=label, fg=load_color(100) if failed else FG)

    def _toggle_row(self, parent, title, subtitle, value, on_change):
        s = self.o.s
        row = tk.Frame(parent, bg=PANEL)
        row.pack(fill="x", pady=(round(14 * s), 0))
        text = tk.Frame(row, bg=PANEL)
        text.pack(side="left")
        tk.Label(text, text=title, bg=PANEL, fg=FG,
                 font=("Segoe UI Semibold", 10)).pack(anchor="w")
        sub = tk.Label(text, text=subtitle, bg=PANEL, fg=DIM, font=("Segoe UI", 8))
        sub.pack(anchor="w")
        toggle = Toggle(row, s, value, on_change)
        toggle.c.pack(side="right")
        toggle.subtitle, toggle.default_subtitle = sub, subtitle
        return toggle

    def _section(self, parent, text):
        f = tk.Frame(parent, bg=PANEL)
        f.pack(fill="x", pady=(round(14 * self.o.s), round(6 * self.o.s)))
        tk.Label(f, text=text, bg=PANEL, fg=DIM, font=("Segoe UI", 8)).pack(side="left")
        return f

    def _button(self, parent, text, command, padx=None):
        s = self.o.s
        b = tk.Label(parent, text=text, bg=BTN, fg=FG, font=("Segoe UI", 9), cursor="hand2",
                     padx=padx or round(10 * s), pady=round(5 * s))
        b.base = BTN
        b.bind("<Button-1>", lambda e: command())
        b.bind("<Enter>", lambda e: b.configure(bg=ACCENT_HOVER if b.base == ACCENT else BTN_HOVER))
        b.bind("<Leave>", lambda e: b.configure(bg=b.base))
        return b

    def refresh(self):
        """Sync the controls with state that may also change from the tray menu."""
        self.show_toggle.set(self.o.visible)
        self.game_toggle.set(self.o.cfg["game_mode"])
        a = self.auto_toggle
        a.set(self.o.cfg["auto_game"])
        if self.o.game:
            a.subtitle.configure(text=self.o.t("auto_game_on", name=self.o.game[2]), fg=ACCENT)
        else:
            a.subtitle.configure(text=a.default_subtitle, fg=DIM)
        b = self.edit_btn
        b.base = ACCENT if self.o.editing else BTN
        b.configure(text=self.o.t("done" if self.o.editing else "move"), bg=b.base,
                    fg="#0b0d10" if self.o.editing else FG)
        # Only take up space while moving.
        if self.o.editing:
            self.hint.pack(fill="x", pady=(round(4 * self.o.s), 0), after=self.pos_row)
        else:
            self.hint.pack_forget()
        self._place()

    def _place(self):
        """Anchor the bottom-right corner just above the taskbar; height follows content."""
        s, win = self.o.s, self.win
        win.update_idletasks()
        w, h = round(290 * s), win.winfo_reqheight()
        l, t, r, b = work_area()
        m = round(12 * s)
        win.geometry(f"{w}x{h}+{r - w - m}+{b - h - m}")

    def _alpha(self, pct):
        self.o.set_alpha(pct / 100)
        self._alpha_text()

    def _alpha_text(self):
        self.alpha_lbl.configure(text=f"{self.slider.value}%")

    def _lost_focus(self, event):
        if self._focus_job is None:
            self._focus_job = self.win.after(80, self._close_if_unfocused)

    def _close_if_unfocused(self):
        self._focus_job = None
        if self.o.editing or not self.win.winfo_exists():
            return
        try:
            focused = self.win.focus_get()
        except (KeyError, tk.TclError):
            focused = None
        if focused is None or focused.winfo_toplevel() is not self.win:
            self.close()

    def close(self):
        if self.win.winfo_exists():
            if self._focus_job is not None:
                self.win.after_cancel(self._focus_job)
                self._focus_job = None
            self.win.destroy()
        self.o.popup = None
        self.o.popup_closed_at = time.monotonic()


class Overlay:
    def __init__(self, start_hidden=False):
        self.cfg = load_config(CONFIG_PATH)
        self.gpu = Gpu()
        self.net = Net()
        self.pinger = Pinger(self.cfg["ping_host"])
        self.drives = list(self.cfg["drives"])
        self.disk_snapshot = self.gpu_value = self.vm = self.rates = None
        self.per_cpu = ()
        self.rescan = True
        self.editing = False
        self.visible = not start_hidden  # session only, never written to the config
        self.closing = False
        self._tick_job = self._save_job = None
        self._startup_busy = False
        self._startup_state = None
        self.popup = None
        self.popup_closed_at = 0.0
        self._proc_names = {}  # pid -> (name, expiry), for _keep_topmost()
        self.games = GameDetector(self.cfg["extra_games"], self.cfg["not_games"])
        self.game = None          # (pid, create_time, exe name) of the detected game
        self.auto_active = False  # game mode is on because of self.game, not by hand
        self.ticks = 0
        self.hover_hidden = False   # faded out because the cursor is over the overlay
        self._hover_box = None
        self._fade_job = None
        self.cur_alpha = self._target_alpha()

        self.root = root = tk.Tk()
        root.overrideredirect(True)
        root.attributes("-topmost", True)
        root.attributes("-alpha", self.cur_alpha)
        root.protocol("WM_DELETE_WINDOW", self.quit)
        root.configure(bg=BG)
        root.report_callback_exception = self._log_error

        s = root.winfo_fpixels("1i") / 96  # DPI scale factor
        self.s = s
        self.full_w, self.row_h, self.pad = round(230 * s), round(30 * s), round(10 * s)
        self.ncpu = psutil.cpu_count() or 1
        self.canvas = tk.Canvas(root, bg=BG, highlightthickness=0, bd=0)
        self.canvas.pack()
        self._build_rows()

        self._place_initial()
        root.update_idletasks()
        self.hwnd = ctypes.windll.user32.GetParent(root.winfo_id())
        round_corners(self.hwnd)
        self._apply_click_through()

        # Bound on the toplevel only: its bindtag also covers the canvas.
        root.bind("<ButtonPress-1>", self._drag_start)
        root.bind("<B1-Motion>", self._drag_move)
        root.bind("<ButtonRelease-1>", lambda e: self._save())
        root.bind("<Double-Button-1>", lambda e: self.editing and self.toggle_edit())

        self.tray = TrayIcon(root, self.toggle_settings, self._tray_menu, self._devices_changed)
        self.tray.set_state(self.cfg["game_mode"], not self.visible)
        self.gpu_sampler = Sampler(self.gpu, self.tray.post, self._on_gpu)
        self.disk_sampler = Sampler(Drives(self.cfg), self.tray.post, self._on_drives)
        root.bind("<Configure>", self._watch_cursor)
        self._tick()
        self._watch_cursor()

    @staticmethod
    def _log_error(exc, val, tb):
        """Tk callback errors, timestamped (stderr is perf_overlay.log under pythonw)."""
        print(time.strftime("%Y-%m-%d %H:%M:%S"), "error in callback:", file=sys.stderr)
        traceback.print_exception(exc, val, tb)

    # ---- language --------------------------------------------------------

    def t(self, key, **fmt):
        return STRINGS[self.cfg["lang"]][key].format(**fmt)

    def set_language(self, lang):
        if lang == self.cfg["lang"]:
            return
        self.cfg["lang"] = lang
        self._save()
        self._build_rows()  # the drive lines' 읽기 / 쓰기 labels are drawn once
        self._paint()
        self._update_tip()
        if self.popup:  # rebuild it in the new language
            self.popup.close()
            self.popup = SettingsPopup(self)

    # ---- drives ----------------------------------------------------------

    def _devices_changed(self):
        self.rescan = True
        self.net.reset()
        if self.visible and not self.cfg["game_mode"] and self.disk_sampler.request(True):
            self.rescan = False

    def _on_drives(self, snapshot):
        if not self.visible or self.cfg["game_mode"]:
            return
        self.disk_snapshot = snapshot
        if snapshot is not None and list(snapshot[0]) != self.drives:
            self.drives = list(snapshot[0])
            self._resize_rows()
            self._paint()
        else:
            self._paint_drives()

    def _resize_rows(self):
        """Redraw after a drive row came or went, growing away from the nearer screen edge."""
        x, y, h = self.root.winfo_x(), self.root.winfo_y(), self.h
        self._build_rows()
        _, top, _, bottom = virtual_screen()
        if y + h / 2 > (top + bottom) / 2:  # in the lower half: keep the bottom edge in place
            self.root.geometry(f"+{x}+{y + h - self.h}")

    # ---- layout ----------------------------------------------------------

    def _build_rows(self):
        """(Re)draw the layout for the current mode and resize the window to fit."""
        c = self.canvas
        c.delete("all")
        self.items, self.cores, self.compact, self.io_items = {}, [], {}, {}
        self.drawn = {}
        if self.cfg["game_mode"]:
            self._build_compact()
        else:
            self._build_full()
        c.configure(width=self.w, height=self.h)
        bw = max(3, round(3 * self.s))
        self.edit_border = c.create_rectangle(bw // 2, bw // 2, self.w - bw // 2 - 1,
                                              self.h - bw // 2 - 1, outline=ACCENT, width=bw,
                                              state="normal" if self.editing else "hidden")
        self.root.geometry(f"{self.w}x{self.h}")  # keeps the current position

    def _build_compact(self):
        """Game mode: one line of numbers, e.g.  RAM 65%  GPU 99%  ↓2.1M ↑5K  PING 15ms"""
        s, c = self.s, self.canvas
        self.h = round(22 * s)
        ty = self.h / 2
        label_font = ("Segoe UI Semibold", 7)
        value_font = ("Consolas", 9, "bold")
        x = round(8 * s)

        def label(text):
            nonlocal x
            i = c.create_text(x, ty, text=text, fill=DIM, font=label_font, anchor="w")
            x = c.bbox(i)[2] + round(2 * s)

        def value(key, widest, gap, align="e"):
            # The slot is sized for the widest text, so nothing shifts as values change.
            nonlocal x
            i = c.create_text(x, ty, text=widest, font=value_font, anchor="w")
            right = c.bbox(i)[2]
            if align == "e":
                c.coords(i, right, ty)
            c.itemconfigure(i, text="--", fill=FG, anchor=align)
            self.compact[key] = i
            x = right + round(gap * s)

        label("RAM")
        value("RAM", "100%", 8)
        label("GPU")
        value("GPU", "100%", 8)
        label("↓")
        value("down", "999M", 4, align="w")
        label("↑")
        value("up", "999M", 8, align="w")
        label("PING")
        value("ping", "999ms", 0)
        self.w = x + round(8 * s)

    def _build_full(self):
        s, c = self.s, self.canvas
        self.w = self.full_w
        rows = ["CPU", "RAM", "GPU"]
        if self.cfg["show_net"]:
            rows.append("NET")
        rows.extend(d.rstrip("\\") for d in self.drives)
        core_h, core_gap = round(18 * s), round(4 * s)
        strip_h = round(4 * s) + core_h + core_gap  # per-thread strip under the CPU row
        io_h = round(14 * s)  # read / write / active line under each drive row
        self.h = (self.pad * 2 + self.row_h * len(rows) - round(6 * s) + strip_h
                  + io_h * len(self.drives))

        label_font = ("Segoe UI Semibold", 9)
        detail_font = ("Segoe UI", 8)
        value_font = ("Consolas", 10, "bold")
        offset = 0
        for i, name in enumerate(rows):
            y = self.pad + i * self.row_h + offset
            ty = y + round(8 * s)
            by0, by1 = y + round(18 * s), y + round(22 * s)
            x0, x1 = self.pad, self.w - self.pad
            c.create_text(x0, ty, text=name, fill=FG, font=label_font, anchor="w")
            detail = c.create_text(x1 - round(48 * s), ty, text="", fill=DIM,
                                   font=detail_font, anchor="e")
            value = c.create_text(x1, ty, text="--", fill=FG, font=value_font, anchor="e")
            c.create_rectangle(x0, by0, x1, by1, fill=TRACK, width=0)
            bar = c.create_rectangle(x0, by0, x0, by1, fill=load_color(0), width=0)
            self.items[name] = (detail, value, bar, x0, x1, by0, by1, ty)
            if name == "CPU":
                top = by1 + round(4 * s)
                bottom = top + core_h
                gap = max(1, round(2 * s))
                cw = (x1 - x0 - gap * (self.ncpu - 1)) / self.ncpu
                for k in range(self.ncpu):
                    cx0 = x0 + k * (cw + gap)
                    c.create_rectangle(cx0, top, cx0 + cw, bottom, fill=TRACK, width=0)
                    cb = c.create_rectangle(cx0, bottom, cx0 + cw, bottom,
                                            fill=load_color(0), width=0)
                    self.cores.append((cb, cx0, cx0 + cw, top, bottom))
                offset = strip_h
            elif name.endswith(":"):
                self._build_io_line(name, x0, x1, by1 + round(9 * s))
                offset += io_h

    def _build_io_line(self, name, x0, x1, ty):
        """`읽기 54 MB/s  쓰기 1.2 MB/s      활성 23%` under a drive's space bar.

        Value slots are sized for their widest text so nothing shifts as numbers change.
        """
        s, c = self.s, self.canvas
        label_font, value_font = ("Segoe UI", 8), ("Consolas", 8)

        def slot(x, widest, anchor_left):
            i = c.create_text(x, ty, text=widest, font=value_font,
                              anchor="w" if anchor_left else "e")
            box = c.bbox(i)
            c.itemconfigure(i, text="--", fill=DIM)
            return i, box

        items, x = {}, x0
        for key in ("read", "write"):
            lbl = c.create_text(x, ty, text=self.t("disk_" + key), fill=DIM, font=label_font,
                                anchor="w")
            i, box = slot(c.bbox(lbl)[2] + round(3 * s), "999 MB/s", True)
            c.coords(i, box[2], ty)  # right-align within the slot
            c.itemconfigure(i, anchor="e")
            items[key] = i
            x = box[2] + round(10 * s)
        i, box = slot(x1, "100%", False)
        c.create_text(box[0] - round(3 * s), ty, text=self.t("disk_active"), fill=DIM,
                      font=label_font, anchor="e")
        items["active"] = i
        self.io_items[name] = items

    def set_game_mode(self, on, manual=True, refresh=True):
        """Keep the right edge fixed. Automatic switches never rewrite manual settings."""
        if manual:
            self.auto_active = False
        right, y = self.root.winfo_x() + self.w, self.root.winfo_y()
        self.cfg["game_mode"] = on
        if on:
            self.disk_sampler.pause()
            self.disk_snapshot, self.per_cpu = None, ()
        elif not self.cfg["show_net"]:
            self.net.reset()
            self.rates = None
        self.pinger.set_active(self.visible and on)
        self._build_rows()
        self.root.geometry(f"+{right - self.w}+{y}")
        self.root.update_idletasks()
        if manual:
            self._save()
        self.tray.set_state(on, not self.visible)
        if self.visible and refresh:
            self._update()
        if self.popup:
            self.popup.refresh()

    # ---- auto game mode --------------------------------------------------

    def set_auto_game(self, on):
        self.cfg["auto_game"] = on
        if not on:
            self.game = None
            if self.auto_active:
                self.auto_active = False
                self.set_game_mode(False, manual=False)
        self._save()
        if self.popup:
            self.popup.refresh()

    def _check_game(self):
        """Keep the detected game until that exact process exits, even after Alt+Tab."""
        if self.game:
            pid, created, _ = self.game
            try:
                alive = psutil.Process(pid).create_time() == created
            except psutil.AccessDenied:
                return  # a temporary permission failure is not an exit
            except psutil.Error:
                alive = False
            if not alive:
                self.game = None
                if self.auto_active:
                    self.auto_active = False
                    self.set_game_mode(False, manual=False, refresh=False)
                elif self.popup:
                    self.popup.refresh()
            return
        pid = foreground_pid()
        if not pid or pid == os.getpid():
            return
        found = self.games.match(pid)
        if found:
            self.game = (pid, *found)
            if not self.cfg["game_mode"]:
                self.auto_active = True
                self.set_game_mode(True, manual=False, refresh=False)
            elif self.popup:
                self.popup.refresh()

    # ---- placement -------------------------------------------------------

    def _top_right(self):
        l, t, r, b = work_area()
        m = round(12 * self.s)
        return r - self.w - m, t + m

    def _place_initial(self):
        x, y = self.cfg["x"], self.cfg["y"]
        vl, vt, vr, vb = virtual_screen()
        if x is None or y is None:
            x, y = self._top_right()
        # Keep the whole overlay on screen (e.g. after a monitor was unplugged).
        x = min(max(x, vl), vr - self.w)
        y = min(max(y, vt), vb - self.h)
        self.root.geometry(f"{self.w}x{self.h}+{x}+{y}")

    def reset_position(self):
        x, y = self._top_right()
        self.root.geometry(f"+{x}+{y}")
        self.root.update_idletasks()
        self._save()

    # ---- click-through / edit mode ---------------------------------------

    def _apply_click_through(self):
        """Outside edit mode the window is transparent to the mouse and never takes focus."""
        u = ctypes.windll.user32
        style = u.GetWindowLongW(self.hwnd, GWL_EXSTYLE) | WS_EX_LAYERED | WS_EX_TOOLWINDOW
        if self.editing:
            style &= ~(WS_EX_TRANSPARENT | WS_EX_NOACTIVATE)
        else:
            style |= WS_EX_TRANSPARENT | WS_EX_NOACTIVATE
        u.SetWindowLongW(self.hwnd, GWL_EXSTYLE, style)

    def set_visible(self, on):
        if self.visible == on:
            return
        if not on and self.editing:
            self.toggle_edit()
        self.visible = on
        if not on:
            self.pinger.set_active(False)
            self.disk_sampler.pause()
            self.gpu_sampler.pause()
            self.net.reset()
            self.gpu_value = self.disk_snapshot = self.rates = None
        self._watch_cursor()
        self._set_alpha_now(self._target_alpha())
        self.tray.set_state(self.cfg["game_mode"], not on)
        if self._tick_job is not None:
            self.root.after_cancel(self._tick_job)
        self._tick()
        if self.popup:
            self.popup.refresh()

    def toggle_edit(self):
        if not self.visible and not self.editing:
            return
        self.editing = not self.editing
        self.canvas.itemconfigure(self.edit_border,
                                  state="normal" if self.editing else "hidden")
        self._apply_click_through()
        if not self.editing:
            self._save()
        if self.popup:
            self.popup.refresh()
        self._watch_cursor()

    def _drag_start(self, e):
        self._dx = e.x_root - self.root.winfo_x()
        self._dy = e.y_root - self.root.winfo_y()

    def _drag_move(self, e):
        if self.editing:
            self.root.geometry(f"+{e.x_root - self._dx}+{e.y_root - self._dy}")

    # ---- tray ------------------------------------------------------------

    def _tray_menu(self):
        # The tray thread only reads state. Selected commands run on the Tk thread.
        return [
            (self.t("settings"), self.toggle_settings, False),
            (self.t("show"), lambda: self.set_visible(not self.visible), self.visible),
            (self.t("game"), lambda: self.set_game_mode(not self.cfg["game_mode"]),
             self.cfg["game_mode"]),
            (self.t("move_mode"), self.toggle_edit, self.editing),
            None,
            (self.t("quit"), self.quit, False),
        ]

    def toggle_settings(self):
        if self.popup:
            self.popup.close()
        # Clicking the tray icon steals focus first, which already closed the
        # popup; don't reopen it from that same click.
        elif time.monotonic() - self.popup_closed_at > 0.4:
            self.popup = SettingsPopup(self)

    def set_alpha(self, a):
        self.cfg["alpha"] = a
        self._set_alpha_now(self._target_alpha())
        if self._save_job is not None:
            self.root.after_cancel(self._save_job)
        self._save_job = self.root.after(350, self._save)

    def set_hover_hide(self, on):
        self.cfg["hover_hide"] = on
        self._watch_cursor()
        self._save()

    # ---- hover to hide ---------------------------------------------------

    def _target_alpha(self):
        return 0.0 if not self.visible or self.hover_hidden else self.cfg["alpha"]

    def _set_alpha_now(self, a):
        self.cur_alpha = a
        self.root.attributes("-alpha", a)
        self._apply_click_through()  # keep the click-through bits after Tk touches the style

    def _fade(self):
        """Step toward the target alpha; a full fade takes about 100 ms."""
        target, step = self._target_alpha(), 0.15
        a = self.cur_alpha
        a = target if abs(a - target) <= step else a + (step if target > a else -step)
        self._set_alpha_now(a)
        self._fade_job = self.root.after(15, self._fade) if a != target else None

    def _watch_cursor(self, event=None):
        """Tell the tray thread when the click-through area actually moves or changes."""
        if self.closing or (event is not None and event.widget is not self.root):
            return
        box = None
        if self.visible and not self.editing and self.cfg["hover_hide"]:
            box = (self.root.winfo_x(), self.root.winfo_y(), self.w, self.h,
                   round(4 * self.s), round(24 * self.s))
        if box == self._hover_box:
            return
        self._hover_box = box
        self.tray.watch_cursor(box, self.hover_hidden, self._hover_changed)
        if box is None:
            self._hover_changed(None, False)

    def _hover_changed(self, box, hide):
        # Ignore a late event from before a move, edit or mode switch.
        if box is self._hover_box and hide != self.hover_hidden:
            self.hover_hidden = hide
            if not self._fade_job:
                self._fade()

    def set_startup(self, enable):
        """Serialize startup changes and reconcile the toggle with the actual task."""
        if self._startup_busy:
            return
        self._startup_busy = True
        if self.popup:
            self.popup.startup_status()

        def worker():
            try:
                ok = enable is None or set_startup_task(enable)
                state = startup_task_exists()
                failed = not ok or (enable is not None and enable != state)
            except (OSError, subprocess.SubprocessError):
                traceback.print_exc()
                state, failed = self._startup_state, True
            self.tray.post(self._startup_done, state, failed)

        threading.Thread(target=worker, name="PerfOverlay-Startup", daemon=True).start()

    def _startup_done(self, state, failed):
        self._startup_state, self._startup_busy = state, False
        if self.popup:
            self.popup.startup_status(failed)

    def quit(self):
        if self.closing:
            return
        self.closing = True
        if self.popup:
            self.popup.close()
        for job in (self._tick_job, self._fade_job):
            if job is not None:
                self.root.after_cancel(job)
        if self._save_job is not None:
            self._save()
        self.pinger.set_active(False)
        self.disk_sampler.stop()
        self.gpu_sampler.stop()
        self.tray.stop()
        self._finish_close(time.monotonic() + 1.0)

    def _finish_close(self, deadline):
        # A virtual event may already be waiting to enter Tcl. Keep its event loop
        # alive until the tray returns, with a bound in case Explorer is unresponsive.
        if self.tray.running and time.monotonic() < deadline:
            self.root.after(10, self._finish_close, deadline)
        else:
            self.root.destroy()

    def _save(self):
        if self._save_job is not None:
            self.root.after_cancel(self._save_job)
            self._save_job = None
        x, y = self.root.winfo_x(), self.root.winfo_y()
        data = dict(self.cfg)
        if self.auto_active:
            # Store the position of the normal layout, not the temporary wider strip.
            x += self.w - self.full_w
            data["game_mode"] = False
        data["x"], data["y"] = x, y
        try:
            save_config(CONFIG_PATH, data)
            self.cfg["x"], self.cfg["y"] = x, y
        except (OSError, ValueError) as exc:
            print(time.strftime("%Y-%m-%d %H:%M:%S"), "settings not saved:", exc,
                  file=sys.stderr)

    # ---- update loop -----------------------------------------------------

    def _text(self, item, text, color):
        if self.drawn.get(item) == (text, color):
            return False
        self.canvas.itemconfigure(item, text=text, fill=color)
        self.drawn[item] = text, color
        return True

    def _bar(self, item, color, x0, y0, x1, y1):
        box = (round(x0), round(y0), round(x1), round(y1))
        old_box, old_color = self.drawn.get(item, (None, None))
        if box != old_box:
            self.canvas.coords(item, *box)
        if color != old_color:
            self.canvas.itemconfigure(item, fill=color)
        self.drawn[item] = box, color

    def _set_row(self, name, pct, detail="", value=None):
        d, v, bar, x0, x1, by0, by1, ty = self.items[name]
        if pct is None:
            text, color, pct = "N/A", DIM, 0.0
        else:
            pct = max(0.0, min(100.0, pct))
            text, color = value or f"{pct:3.0f}%", FG
        if self._text(v, text, color):
            self.canvas.coords(d, self.canvas.bbox(v)[0] - round(8 * self.s), ty)
        self._text(d, detail, DIM)
        self._bar(bar, load_color(pct), x0, by0, x0 + (x1 - x0) * pct / 100, by1)

    def _set_io(self, name, io):
        k = self.io_items[name]
        if io is None:
            for key in k:
                self._text(k[key], "N/A" if key == "active" else "--", DIM)
            return
        rd, wr, active = io
        for key, bps in (("read", rd), ("write", wr)):
            self._text(k[key], fmt_rate(bps), FG if bps >= 1024 else DIM)
        color = DIM if active < 1 else FG if active < 60 else load_color(active)
        self._text(k["active"], f"{active:.0f}%", color)

    def _paint_drives(self):
        if self.drawn.get("drives", False) is self.disk_snapshot:
            return
        self.drawn["drives"] = self.disk_snapshot
        usage, io = self.disk_snapshot or ({}, {})
        for drive in self.drives:
            name, u = drive.rstrip("\\"), usage.get(drive)
            if u is None:
                self._set_row(name, None)
            else:
                self._set_row(name, u.percent,
                              self.t("disk_used", pct=f"{u.percent:.0f}", total=fmt_size(u.total)),
                              self.t("disk_free", free=fmt_size(u.free)))
            self._set_io(name, io.get(drive))

    def _on_gpu(self, value):
        self.gpu_value = value
        if self.visible:
            self._paint_gpu()
            self._update_tip()

    def _paint_gpu(self):
        g = self.gpu_value
        if self.cfg["game_mode"]:
            self._text(self.compact["GPU"], "N/A" if g is None else f"{g[0]}%",
                       DIM if g is None else FG if g[0] < 60 else load_color(g[0]))
        elif g is None:
            self._set_row("GPU", None)
        else:
            util, used, total = g
            self._set_row("GPU", util, f"VRAM {used:.1f} / {total:.0f} GB")

    def _ping_text(self):
        rtt = self.pinger.rtt
        if rtt is None or rtt < 0:
            return "--", DIM if rtt is None else load_color(100)
        color = FG if rtt < 80 else load_color(60 if rtt < 150 else 100)
        return f"{min(rtt, 999)}ms", color

    def _paint(self):
        if not self.visible or self.vm is None:
            return
        vm = self.vm
        self._paint_gpu()
        if self.cfg["game_mode"]:
            k = self.compact
            self._text(k["RAM"], f"{vm.percent:.0f}%",
                       FG if vm.percent < 60 else load_color(vm.percent))
            down, up = self.rates or (0.0, 0.0)
            self._text(k["down"], fmt_rate_short(down), FG)
            self._text(k["up"], fmt_rate_short(up), FG)
            self._text(k["ping"], *self._ping_text())
            return
        per = self.per_cpu
        if per:
            self._set_row("CPU", sum(per) / len(per), self.t("threads", n=len(per)))
            for (cb, cx0, cx1, top, bottom), pct in zip(self.cores, per):
                self._bar(cb, load_color(pct), cx0, bottom - (bottom - top) * pct / 100, cx1, bottom)
        self._set_row("RAM", vm.percent,
                      f"{vm.used / 2**30:.1f} / {vm.total / 2**30:.1f} GB")
        if self.cfg["show_net"]:
            if self.rates is None:
                self._set_row("NET", None)
            else:
                down, up = self.rates
                rx, tx = self.net.row.rx_speed, self.net.row.tx_speed
                pct = 800 * max(down / rx if rx else 0, up / tx if tx else 0)
                self._set_row("NET", pct, f"↑ {fmt_rate(up)}", f"↓ {fmt_rate(down)}")
        self._paint_drives()

    def _update_tip(self):
        if not self.visible:
            self.tray.title = self.t("hidden_tip")
        elif self.vm is not None:
            gpu = "N/A" if self.gpu_value is None else f"{self.gpu_value[0]}%"
            stats = f"RAM {self.vm.percent:.0f}% · GPU {gpu}"
            if self.cfg["game_mode"]:
                tip = self.t("game_tip_auto" if self.auto_active else "game_tip")
                down, up = self.rates or (0.0, 0.0)
                self.tray.title = (f"{tip} {stats} · ↓ {fmt_rate(down)} ↑ {fmt_rate(up)} · "
                                   f"PING {self._ping_text()[0]}")
            elif self.per_cpu:
                self.tray.title = f"CPU {sum(self.per_cpu) / len(self.per_cpu):.0f}% · {stats}"

    def _tick(self):
        # Always schedule first. A failed measurement cannot stop future ticks.
        delay = INTERVAL_MS if self.visible else HIDDEN_INTERVAL_MS
        self._tick_job = self.root.after(delay, self._tick)
        self.tray.ensure_shown()
        if not self.visible:
            self._update_tip()
            return
        self.ticks += 1
        if self.cfg["auto_game"] and self.ticks % 2 == 0:
            self._check_game()
        self._update()
        self._keep_topmost()
        if self.gpu.crashed and not self._restarted_recently():
            self._restart()

    @staticmethod
    def _restarted_recently():
        """True within 10 minutes of a fault restart: then GPU just shows N/A
        instead of restarting in a loop if nvml keeps faulting."""
        try:
            at = float(sys.argv[sys.argv.index(RESTART_FLAG) + 1])
        except (ValueError, IndexError):
            return False
        return time.time() - at < 600

    def _restart(self):
        """Replace this process with a fresh one after nvml.dll faulted."""
        global _instance_mutex
        print(time.strftime("%Y-%m-%d %H:%M:%S"), "nvml.dll faulted; restarting", file=sys.stderr)
        k32 = ctypes.windll.kernel32
        if self._save_job is not None:
            self._save()
        exe = named_exe()
        if _instance_mutex:  # let the new process take the single-instance mutex
            k32.CloseHandle(wintypes.HANDLE(_instance_mutex))
            _instance_mutex = None
        try:
            subprocess.Popen([exe, os.path.abspath(__file__), RESTART_FLAG, str(time.time())],
                             cwd=HERE, creationflags=subprocess.DETACHED_PROCESS)
        except OSError:
            already_running()  # reclaim the mutex; keep working without GPU stats
            sys.argv.extend([RESTART_FLAG, str(time.time())])
            raise
        self.tray.stop()
        self.tray.join()
        # Skip normal shutdown: unloading the faulted nvml.dll can hang.
        k32.TerminateProcess(wintypes.HANDLE(-1), 0)  # -1 = this process

    def _keep_topmost(self):
        """Raise back to the top whenever another visible window overlaps us from above.

        The WS_EX_TOPMOST bit alone can't be trusted: ordinary maximized windows
        were seen stacked above the overlay while the bit stayed set. The one
        exception is a screen-capture tool (Win+Shift+S etc.), which must stay on
        top or screenshots look broken.
        """
        u = ctypes.windll.user32
        x0, y0 = self.root.winfo_x(), self.root.winfo_y()
        x1, y1 = x0 + self.w, y0 + self.h
        r, cloaked, pid = wintypes.RECT(), ctypes.c_int(), wintypes.DWORD()
        covered = False
        h = u.GetTopWindow(None)
        visited = set()
        while h and h != self.hwnd and h not in visited:
            visited.add(h)  # the z-order can change while walking it
            if u.IsWindowVisible(h) and not u.IsIconic(h):
                u.GetWindowRect(h, ctypes.byref(r))
                if r.left < x1 and r.right > x0 and r.top < y1 and r.bottom > y0:
                    ctypes.windll.dwmapi.DwmGetWindowAttribute(
                        h, DWMWA_CLOAKED, ctypes.byref(cloaked), 4)
                    u.GetWindowThreadProcessId(h, ctypes.byref(pid))
                    if not cloaked.value and pid.value != os.getpid():
                        if self._process_name(pid.value) in CAPTURE_TOOLS:
                            return
                        covered = True
            h = u.GetWindow(h, GW_HWNDNEXT)
        if covered:
            u.SetWindowPos(self.hwnd, ctypes.c_void_p(HWND_TOPMOST), 0, 0, 0, 0,
                           SWP_NOMOVE | SWP_NOSIZE | SWP_NOACTIVATE)

    def _process_name(self, pid):
        now = time.monotonic()
        name, expires = self._proc_names.get(pid, ("", 0))
        if now >= expires:
            try:
                name = psutil.Process(pid).name().lower()
            except psutil.Error:
                return ""
            if len(self._proc_names) >= 64:
                self._proc_names.clear()
            self._proc_names[pid] = name, now + 30
        return name

    def _update(self):
        game = self.cfg["game_mode"]
        self.pinger.set_active(game)
        if not game:
            if self.disk_sampler.request(self.rescan):
                self.rescan = False
            self.per_cpu = psutil.cpu_percent(None, percpu=True)
        self.vm = psutil.virtual_memory()
        if game or self.cfg["show_net"]:
            self.rates = self.net.read()
        self._paint()
        # An absent driver does not need a worker round trip on every tick.
        if self.gpu.crashed or (self.gpu.loaded and self.gpu.nvml is None):
            self._update_tip()
        elif not self.gpu_sampler.request():
            self._update_tip()

    def run(self):
        try:
            self.root.mainloop()
        finally:
            if not self.closing:
                self.quit()
            self.tray.join()


def setup_logging():
    """pythonw has no console, so errors would vanish; send them to perf_overlay.log."""
    if sys.stderr is not None:
        return
    try:
        if os.path.getsize(LOG_PATH) > 1_000_000:
            os.remove(LOG_PATH)
    except OSError:
        pass
    try:
        log = open(LOG_PATH, "a", encoding="utf-8", buffering=1)
    except OSError:
        log = open(os.devnull, "w", encoding="utf-8")
    sys.stdout = sys.stderr = log


def already_running():
    """Single instance: a named mutex stays held for as long as this process lives."""
    global _instance_mutex
    _k32.CreateMutexW.restype = wintypes.HANDLE
    _instance_mutex = _k32.CreateMutexW(None, False, "Local\\PerfOverlay")
    if not _instance_mutex:
        raise ctypes.WinError(ctypes.get_last_error())
    return ctypes.get_last_error() == 183  # ERROR_ALREADY_EXISTS


if __name__ == "__main__":
    if already_running():
        sys.exit(0)
    setup_logging()
    try:  # per-monitor DPI awareness for crisp text and correct coordinates
        ctypes.windll.shcore.SetProcessDpiAwareness(2)
    except Exception:
        pass
    # SEM_FAILCRITICALERRORS: no "insert a disk" dialog when an empty card reader is checked.
    ctypes.windll.kernel32.SetErrorMode(1)
    try:
        migrate_legacy_startup()
        Overlay(start_hidden="--start-hidden" in sys.argv).run()
    except Exception:
        print(time.strftime("%Y-%m-%d %H:%M:%S"), "crashed:", file=sys.stderr)
        traceback.print_exc()
        raise
