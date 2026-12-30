"""Native Windows tray. A dedicated message loop keeps Explorer calls out of Tk."""
import ctypes as c
import ctypes.wintypes as w
from collections import deque
import struct
import sys
import threading
import time
import traceback
from tkinter import TclError


_proc_type = c.WINFUNCTYPE(c.c_ssize_t, w.HWND, w.UINT, w.WPARAM, w.LPARAM)


class _WindowClass(c.Structure):
    _fields_ = [
        ("style", w.UINT), ("proc", _proc_type), ("class_extra", c.c_int),
        ("window_extra", c.c_int), ("instance", w.HINSTANCE), ("icon", w.HICON),
        ("cursor", w.HANDLE), ("background", w.HBRUSH), ("menu_name", w.LPCWSTR),
        ("class_name", w.LPCWSTR),
    ]


class _NotifyData(c.Structure):
    _fields_ = [
        ("size", w.DWORD), ("hwnd", w.HWND), ("id", w.UINT), ("flags", w.UINT),
        ("message", w.UINT), ("icon", w.HICON), ("tip", w.WCHAR * 128),
        ("state", w.DWORD), ("state_mask", w.DWORD), ("info", w.WCHAR * 256),
        ("version", w.UINT), ("info_title", w.WCHAR * 64), ("info_flags", w.DWORD),
        ("guid", w.DWORD * 4), ("balloon_icon", w.HICON),
    ]


def _api(func, result, *args):
    func.restype, func.argtypes = result, args
    return func


_user = c.WinDLL("user32", use_last_error=True)
_instance = _api(c.WinDLL("kernel32").GetModuleHandleW, w.HINSTANCE, w.LPCWSTR)(None)
_api(_user.RegisterClassW, w.ATOM, c.POINTER(_WindowClass))
_api(_user.UnregisterClassW, w.BOOL, w.LPCWSTR, w.HINSTANCE)
_api(_user.CreateWindowExW, w.HWND, w.DWORD, w.LPCWSTR, w.LPCWSTR, w.DWORD,
     c.c_int, c.c_int, c.c_int, c.c_int, w.HWND, w.HMENU, w.HINSTANCE, w.LPVOID)
_api(_user.DestroyWindow, w.BOOL, w.HWND)
_api(_user.DefWindowProcW, c.c_ssize_t, w.HWND, w.UINT, w.WPARAM, w.LPARAM)
_api(_user.PostMessageW, w.BOOL, w.HWND, w.UINT, w.WPARAM, w.LPARAM)
_api(_user.GetMessageW, c.c_int, c.POINTER(w.MSG), w.HWND, w.UINT, w.UINT)
_api(_user.DispatchMessageW, c.c_ssize_t, c.POINTER(w.MSG))
_api(_user.SetTimer, c.c_size_t, w.HWND, c.c_size_t, w.UINT, w.LPVOID)
_api(_user.KillTimer, w.BOOL, w.HWND, c.c_size_t)
_api(_user.CreateIconFromResourceEx, w.HICON, c.c_char_p, w.DWORD, w.BOOL, w.DWORD,
     c.c_int, c.c_int, w.UINT)
_api(_user.DestroyIcon, w.BOOL, w.HICON)
_api(_user.CreatePopupMenu, w.HMENU)
_api(_user.AppendMenuW, w.BOOL, w.HMENU, w.UINT, c.c_size_t, w.LPCWSTR)
_api(_user.SetMenuDefaultItem, w.BOOL, w.HMENU, w.UINT, w.UINT)
_api(_user.DestroyMenu, w.BOOL, w.HMENU)
_api(_user.SetForegroundWindow, w.BOOL, w.HWND)
_api(_user.TrackPopupMenuEx, w.UINT, w.HMENU, w.UINT, c.c_int, c.c_int, w.HWND, w.LPVOID)
_notify = _api(c.WinDLL("shell32").Shell_NotifyIconW, w.BOOL, w.DWORD, c.POINTER(_NotifyData))

WM_ICON, WM_WAKE = 0x8001, 0x8002
WM_TIMER, HOVER_TIMER = 0x113, 1
WM_TASKBAR = _user.RegisterWindowMessageW("TaskbarCreated")
WM_DISPLAYCHANGE, WM_POWERBROADCAST, WM_DEVICECHANGE = 0x7E, 0x218, 0x219
WM_LBUTTONUP, WM_RBUTTONUP = 0x202, 0x205
NIM_ADD, NIM_MODIFY, NIM_DELETE = 0, 1, 2
NIF_MESSAGE, NIF_ICON, NIF_TIP = 1, 2, 4
MF_CHECKED, MF_SEPARATOR = 8, 0x800
TPM_RIGHTALIGN, TPM_BOTTOMALIGN, TPM_RETURNCMD = 8, 0x20, 0x100


def _make_icon(state):
    """Build an in-memory 32-bit RT_ICON. The three handles are reused until exit."""
    colors = {"full": (0x4CD964, 0xFFB84D, 0xFF5C5C),
              "game": (0x4DA3FF,) * 3, "hidden": (0x8A9099,) * 3}[state]
    side, radius = 32, 6
    # BITMAPINFOHEADER followed by bottom-up BGRA pixels and a monochrome mask.
    header = struct.pack("<IiiHH6I", 40, side, side * 2, 1, 32, 0, 0, 0, 0, 0, 0)
    pixels = bytearray()
    for y in reversed(range(side)):
        for x in range(side):
            dx = max(0, radius - x - 0.5, x + 0.5 - side + radius)
            dy = max(0, radius - y - 0.5, y + 0.5 - side + radius)
            color = 0xFF111418 if dx * dx + dy * dy <= radius ** 2 else 0
            bar, offset = divmod(x - 5, 8)
            if 0 <= bar <= 2 and offset < 6 and 16 - 6 * bar <= y < 27:
                color = 0xFF000000 | colors[bar]
            pixels.extend(struct.pack("<I", color))
    data = header + pixels + bytes(side * 4)
    icon = _user.CreateIconFromResourceEx(data, len(data), True, 0x30000, 0, 0, 0)
    if not icon:
        raise c.WinError(c.get_last_error())
    return icon


class HoverWatch:
    """Use a wider exit margin and a short grace period to avoid edge flicker."""

    def __init__(self, box, hidden):
        self.box = box
        self.hidden = hidden
        self.left_at = None

    def moved(self, px, py, now):
        x, y, width, height, enter, leave = self.box
        m = leave if self.hidden else enter
        if x - m <= px < x + width + m and y - m <= py < y + height + m:
            self.left_at = None
            if not self.hidden:
                self.hidden = True
                return True
        elif self.hidden:
            if self.left_at is None:
                self.left_at = now
            elif now - self.left_at >= 0.3:
                self.hidden = False
                return True
        return False


class TrayIcon:
    """The tray owns its HWND. Only Tk consumes application callbacks."""

    def __init__(self, root, on_click, menu, on_devices):
        self.root, self.on_click, self.menu, self.on_devices = root, on_click, menu, on_devices
        self.icons, self.pending = {}, deque()
        self._title, self._state = "Perf Overlay", None
        self._commands = deque()
        self._wake_sent = False
        self._refresh_queued = False
        self._next_check = 0
        self._watch = self._hover_changed = None
        self._point = w.POINT()
        self._ready = threading.Event()
        self._error = self.hwnd = None
        self._closing = False
        self._name = f"PerfOverlayTray{id(self)}"
        root.bind("<<PerfOverlayReady>>", self._drain)
        self._thread = threading.Thread(target=self._run, name="PerfOverlay-Tray", daemon=True)
        self._thread.start()
        if not self._ready.wait(5):
            self.stop()
            raise RuntimeError("Tray did not start")
        if self._error:
            raise self._error

    def _create(self):
        self._proc = _proc_type(self._message)  # keep alive as long as Windows uses it
        wc = _WindowClass(proc=self._proc, instance=_instance, class_name=self._name)
        if not _user.RegisterClassW(c.byref(wc)):
            raise c.WinError(c.get_last_error())
        # A message-only window would miss Explorer restarts and device broadcasts.
        self.hwnd = _user.CreateWindowExW(0x80, self._name, None, 0x80000000,
                                          0, 0, 0, 0, None, None, _instance, None)
        if not self.hwnd:
            err = c.WinError(c.get_last_error())
            _user.UnregisterClassW(self._name, _instance)
            raise err

    def _run(self):
        try:
            self._create()
        except Exception as error:
            self._error = error
            return
        finally:
            self._ready.set()
        try:
            msg = w.MSG()
            while not self._closing and _user.GetMessageW(c.byref(msg), None, 0, 0) > 0:
                if msg.message == WM_TIMER and msg.hWnd == self.hwnd and msg.wParam == HOVER_TIMER:
                    self._cursor_tick()
                elif msg.message != WM_WAKE:
                    _user.TranslateMessage(c.byref(msg))
                    _user.DispatchMessageW(c.byref(msg))
                while self._commands and not self._closing:
                    fn, args = self._commands.popleft()
                    try:
                        fn(*args)
                    except Exception:
                        traceback.print_exc()
                if self.pending and not self._wake_sent and not self._closing:
                    # Tcl keeps a Windows event handle per calling thread. Only this
                    # long-lived thread ever wakes Tk, never a short-lived job.
                    self._wake_sent = True
                    try:
                        self.root.event_generate("<<PerfOverlayReady>>", when="tail")
                    except (RuntimeError, TclError):
                        self._wake_sent = False
        finally:
            self._destroy()

    def _queue(self, fn, *args):
        hwnd = self.hwnd
        if hwnd and not self._closing:
            self._commands.append((fn, args))
            _user.PostMessageW(hwnd, WM_WAKE, 0, 0)

    def _message(self, hwnd, msg, wp, lp):
        # Do not enter Tk or run a nested menu loop inside a Win32 callback.
        if msg == WM_ICON:
            if lp == WM_LBUTTONUP:
                self.post(self.on_click)
            elif lp == WM_RBUTTONUP:
                self._queue(self._popup)
            return 0
        if msg == WM_TASKBAR or msg == WM_DISPLAYCHANGE:
            self._queue(self._send)
        if msg == WM_DEVICECHANGE or (msg == WM_POWERBROADCAST and wp == 0x12):
            self.post(self.on_devices)
        return _user.DefWindowProcW(hwnd, msg, wp, lp)

    def post(self, fn, *args):
        """Deliver callbacks without entering Tk from the requesting thread."""
        hwnd = self.hwnd
        if hwnd and not self._closing:
            self.pending.append((fn, args))
            _user.PostMessageW(hwnd, WM_WAKE, 0, 0)

    def _drain(self, event=None):
        self._wake_sent = False
        while self.pending and not self._closing:
            fn, args = self.pending.popleft()
            try:
                fn(*args)
            except Exception:
                self.root.report_callback_exception(*sys.exc_info())

    def watch_cursor(self, box, hidden, changed):
        self._queue(self._set_watch, box, hidden, changed)

    def _set_watch(self, box, hidden, changed):
        # A Win32 timer avoids waking Tk or recreating a Tcl command every 100 ms.
        if box is None:
            if self._watch is not None:
                _user.KillTimer(self.hwnd, HOVER_TIMER)
            self._watch = self._hover_changed = None
            return
        if self._watch is None and not _user.SetTimer(self.hwnd, HOVER_TIMER, 100, None):
            self.post(changed, box, False)
            raise c.WinError(c.get_last_error())
        self._watch = HoverWatch(box, hidden)
        self._hover_changed = changed
        self._cursor_tick()

    def _cursor_tick(self):
        watch, pt = self._watch, self._point
        if watch is not None and _user.GetCursorPos(c.byref(pt)):
            if watch.moved(pt.x, pt.y, time.monotonic()):
                self.post(self._hover_changed, watch.box, watch.hidden)

    def _popup(self):
        menu = _user.CreatePopupMenu()
        if not menu:
            raise c.WinError(c.get_last_error())
        try:
            items = self.menu()
            for i, item in enumerate(items, 1):
                if item is None:
                    ok = _user.AppendMenuW(menu, MF_SEPARATOR, 0, None)
                else:
                    text, _, checked = item
                    ok = _user.AppendMenuW(menu, MF_CHECKED if checked else 0, i, text)
                if not ok:
                    raise c.WinError(c.get_last_error())
            _user.SetMenuDefaultItem(menu, 1, False)
            point = w.POINT()
            _user.GetCursorPos(c.byref(point))
            _user.SetForegroundWindow(self.hwnd)
            choice = _user.TrackPopupMenuEx(menu, TPM_RIGHTALIGN | TPM_BOTTOMALIGN | TPM_RETURNCMD,
                                            point.x, point.y, self.hwnd, None)
            _user.PostMessageW(self.hwnd, 0, 0, 0)
        finally:
            _user.DestroyMenu(menu)
        if choice:
            self.post(items[choice - 1][1])

    def _send(self, flags=NIF_MESSAGE | NIF_ICON | NIF_TIP):
        if not self.hwnd or not self._state:
            return
        data = _NotifyData(size=c.sizeof(_NotifyData), hwnd=self.hwnd, id=1,
                           flags=flags, message=WM_ICON, icon=self.icons[self._state],
                           tip=self._title[:127])
        ok = _notify(NIM_MODIFY, c.byref(data))
        if not ok:
            data.flags = NIF_MESSAGE | NIF_ICON | NIF_TIP
            ok = _notify(NIM_ADD, c.byref(data))
        self._next_check = time.monotonic() + (15 if ok else 2)

    def _schedule_refresh(self):
        # Coalesce changing readings while Explorer is busy or the menu is open.
        if not self._refresh_queued:
            self._refresh_queued = True
            self._queue(self._refresh)

    def _refresh(self):
        self._refresh_queued = False
        if self._state:
            self._send(NIF_TIP)

    def ensure_shown(self):
        # Fallback while Explorer is busy or a native context menu is open.
        if self.pending:
            self.root.after_idle(self._drain)
        if time.monotonic() >= self._next_check:
            self._schedule_refresh()

    def set_state(self, game_mode, hidden):
        state = "hidden" if hidden else "game" if game_mode else "full"
        self._queue(self._set_state, state)

    def _set_state(self, state):
        if state == self._state:
            return
        if state not in self.icons:
            self.icons[state] = _make_icon(state)
        self._state = state
        self._send()

    @property
    def title(self):
        return self._title

    @title.setter
    def title(self, value):
        if value != self._title:
            self._title = value
            self._schedule_refresh()

    @property
    def running(self):
        return self._thread.is_alive()

    def stop(self):
        self._closing = True
        if self.hwnd:
            _user.PostMessageW(self.hwnd, WM_WAKE, 0, 0)

    def join(self):
        # Only wait after Tk's main loop has exited. A worker may still be in event_generate.
        self._thread.join(timeout=1.2)
        if not self._thread.is_alive():
            # Drop the native callback cycle and all Tk references on the GUI thread.
            self._proc = None
            self.root = self.on_click = self.menu = self.on_devices = None

    def _destroy(self):
        hwnd, self.hwnd = self.hwnd, None
        if self._watch is not None:
            _user.KillTimer(hwnd, HOVER_TIMER)
            self._watch = self._hover_changed = None
        self._commands.clear()
        self.pending.clear()
        data = _NotifyData(size=c.sizeof(_NotifyData), hwnd=hwnd, id=1)
        _notify(NIM_DELETE, c.byref(data))
        _user.DestroyWindow(hwnd)
        _user.UnregisterClassW(self._name, _instance)
        for icon in self.icons.values():
            _user.DestroyIcon(icon)
        self.icons.clear()
