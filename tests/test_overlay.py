"""Windows regression checks. No live tray icon, scheduler changes, pings or real settings."""
import ctypes
import gc
import json
from pathlib import Path
import queue
import runpy
import sys
import tempfile
import threading
import time
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

if sys.platform != "win32":
    raise unittest.SkipTest("Windows desktop APIs required")

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import win_tray as tray

Overlay = runpy.run_path(str(ROOT / "perf_overlay.pyw"), run_name="test_app")["Overlay"]
app = Overlay.__init__.__globals__
psutil = app["psutil"]
tk = app["tk"]


class ConfigTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "config.json"

    def load(self, data):
        self.path.write_text(json.dumps(data), encoding="utf-8-sig")
        return app["load_config"](self.path)

    def test_missing_and_corrupt_are_read_only(self):
        defaults = app["load_config"](self.path)
        self.assertFalse(self.path.exists())
        self.assertFalse(defaults["show_net"])
        for raw in (b"\xff", b"{", b"42", b"null", b"[1]"):
            self.path.write_bytes(raw)
            self.assertEqual(defaults, app["load_config"](self.path))
            self.assertEqual(raw, self.path.read_bytes())

    def test_invalid_field_types_and_duplicate_drives(self):
        cfg = self.load({"x": True, "y": {}, "alpha": float("nan"), "lang": [],
                         "drives": ["c:", "C:\\", "d:/", 7, "relative", "\\\\share"],
                         "ping_host": [1], "auto_game": "false", "hover_hide": 0,
                         "extra_games": [None, 1, [], "game.exe"], "not_games": "x.exe",
                         "other": {"future": True}})
        self.assertEqual([cfg[k] for k in ("x", "y", "alpha")], [None, None, 0.85])
        self.assertEqual(cfg["drives"], ["C:\\", "D:\\"])
        self.assertEqual(cfg["ping_host"], "1.1.1.1")
        self.assertTrue(cfg["auto_game"] and cfg["hover_hide"])
        self.assertEqual(cfg["extra_games"], ["game.exe"])
        self.assertEqual(cfg["not_games"], [])
        self.assertEqual(cfg["other"], {"future": True})
        self.assertEqual(self.load({"drives": []})["drives"], [])

    def test_old_net_row_and_explicit_choice(self):
        old = {"drives": ["C:\\"], "auto_game": True, "lang": "ko", "hover_hide": True}
        self.assertTrue(self.load(old)["show_net"])
        self.assertFalse(self.load({**old, "show_net": False})["show_net"])
        self.assertFalse(self.load({**old, "usb_drives": True})["show_net"])
        self.assertTrue(self.load({**old, "ping_host": "localhost", "show_net": True})["show_net"])

    def test_save_failures_preserve_previous_file(self):
        app["save_config"](self.path, {"alpha": 0.4})
        before = self.path.read_bytes()
        with patch.object(app["os"], "replace", side_effect=PermissionError("busy")):
            with self.assertRaises(PermissionError):
                app["save_config"](self.path, {"alpha": 1.0})
        self.assertEqual(before, self.path.read_bytes())
        self.assertEqual(list(self.path.parent.iterdir()), [self.path])
        app["save_config"](self.path, {"alpha": 1.0})
        self.assertEqual(1, app["load_config"](self.path)["alpha"])

    def test_automatic_mode_saves_the_normal_right_edge(self):
        overlay = Overlay.__new__(Overlay)
        overlay.cfg = {"game_mode": True}
        overlay.auto_active = True
        overlay._save_job = None
        overlay.w, overlay.full_w = 300, 230
        overlay.root = Mock()
        overlay.root.winfo_x.return_value = 700
        overlay.root.winfo_y.return_value = 7
        with patch.dict(app, CONFIG_PATH=self.path):
            overlay._save()
        self.assertEqual(json.loads(self.path.read_text()), {"x": 770, "y": 7, "game_mode": False})
        self.assertTrue(overlay.cfg["game_mode"])


class DeviceTests(unittest.TestCase):
    def test_disk_rates_idle_time_and_pause(self):
        k = Mock()
        snapshots = iter([(1, 0, 0, 0), (10_000_001, 100, 300, 4_000_000),
                          (90_000_000, 200, 500, 7_000_000), (100_000_000, 1, 1, 100)])
        def ioctl(h, code, buf, size, target, *args):
            out = target._obj
            out.query_time, out.bytes_read, out.bytes_written, out.idle_time = next(snapshots)
            return True
        k.DeviceIoControl.side_effect = ioctl
        with patch.dict(app, _k32=k, open_volume=lambda d: 55):
            disk = app["DiskIO"]("C:\\", False)
            self.assertEqual(disk.read(), (0, 0, 0))
            self.assertEqual(disk.read(), (100, 300, 60))
            self.assertEqual(disk.read(), (0, 0, 0))
            self.assertEqual(disk.read(), (0, 0, 100))
            self.assertEqual(disk.handle, 55)
            disk.close()
            disk.close()
            k.CloseHandle.assert_called_once_with(55)

    def test_usb_is_released_after_each_read_including_error(self):
        k = Mock()
        k.DeviceIoControl.side_effect = [True, False]
        with patch.dict(app, _k32=k, open_volume=lambda d: 7):
            disk = app["DiskIO"]("E:\\", True)
            self.assertEqual(disk.read(), (0, 0, 0))
            self.assertIsNone(disk.handle)
            self.assertIsNone(disk.read())
            self.assertIsNone(disk.read())  # retry back-off
            self.assertEqual(k.CloseHandle.call_count, 2)
            self.assertEqual(k.DeviceIoControl.call_count, 2)

    def test_capacity_cache_usb_changes_and_sleep(self):
        clock, k = Mock(), Mock()
        clock.monotonic.return_value = 40
        k.GetLogicalDrives.return_value = 4
        storage = app["Drives"]({"drives": ["C:\\"], "usb_drives": True})
        with patch.dict(app, _k32=k, time=clock, is_plug_in=lambda d: d == "E:\\",
                        DiskIO=Mock()), patch.object(psutil, "disk_usage", return_value=123) as usage:
            for _ in range(10):
                self.assertEqual(list(storage.read()[0]), ["C:\\"])
            self.assertEqual(usage.call_count, 1)
            clock.monotonic.return_value += storage.RESCAN_S
            storage.read()
            self.assertEqual(usage.call_count, 2)
            k.GetLogicalDrives.return_value = 4 | 16
            self.assertEqual(list(storage.read()[0]), ["C:\\", "E:\\"])
            k.GetLogicalDrives.return_value = 4
            self.assertEqual(list(storage.read()[0]), ["C:\\"])
            storage.close()
            self.assertFalse(storage.readers)
            self.assertIsNone(storage.mask)

    def test_no_nvml_stays_available_as_na(self):
        gpu = app["Gpu"]()
        with patch.object(ctypes, "WinDLL", side_effect=OSError("no GPU")) as load:
            self.assertIsNone(gpu.read())
            self.assertIsNone(gpu.read())
            self.assertFalse(gpu.crashed)
            load.assert_called_once_with("nvml.dll")

    def test_stale_gpu_and_driver_fault(self):
        gpu = app["Gpu"]()
        gpu.loaded, gpu.handle, gpu.nvml = True, 12, Mock()
        gpu.nvml.nvmlDeviceGetUtilizationRates.side_effect = [1, OSError("driver error")]
        self.assertIsNone(gpu.read())
        self.assertIsNone(gpu.read())
        gpu.nvml.nvmlInit_v2.assert_not_called()
        gpu.handle = 14
        self.assertIsNone(gpu.read())
        self.assertTrue(gpu.crashed)
        self.assertIsNone(gpu.read())
        gpu.close()
        self.assertEqual(gpu.nvml.nvmlDeviceGetUtilizationRates.call_count, 2)
        with patch.object(sys, "argv", ["app", app["RESTART_FLAG"], str(time.time())]):
            self.assertTrue(Overlay._restarted_recently())
        with patch.object(sys, "argv", ["app", app["RESTART_FLAG"], str(time.time() - 700)]):
            self.assertFalse(Overlay._restarted_recently())

    def test_network_switch_and_counter_reset(self):
        t, api = Mock(), Mock()
        now = 100
        t.monotonic.side_effect = lambda: now
        idx = 1
        def pick(dest, result):
            result._obj.value = idx
            return 0
        api.GetBestInterface.side_effect = pick
        counters = iter([(10, 70), (35, 80), (0, 0), (99, 100)])
        def query(row):
            r = row._obj
            self.assertEqual(r.index, idx)
            self.assertIn(r.luid, (0, idx + 100))
            r.luid = idx + 100
            r.in_octets, r.out_octets = next(counters)
            return 0
        api.GetIfEntry2.side_effect = query
        with patch.dict(app, time=t, _iphlp=api):
            net = app["Net"]()
            self.assertEqual(net.read(), (0, 0))
            now += 1
            self.assertEqual(net.read(), (25, 10))
            now += 1
            self.assertEqual(net.read(), (0, 0))
            idx = 2
            now += 31
            self.assertEqual(net.read(), (0, 0))
            api.GetIfEntry2.side_effect = None
            api.GetIfEntry2.return_value = 3
            self.assertIsNone(net.read())
            self.assertEqual(net.row.index, 0)

    def test_unreachable_is_not_zero_latency(self):
        api = Mock()
        api.IcmpSendEcho.return_value = 1
        buf = ctypes.create_string_buffer(64)
        ping = app["Pinger"]("localhost")
        self.assertIsNone(ping.thread)
        with patch.dict(app, _iphlp=api):
            buf[8] = b"\x0e"
            self.assertEqual(ping._ping(1, 2, buf), 14)
            buf[4] = b"\x01"
            self.assertEqual(ping._ping(1, 2, buf), -1)
            self.assertEqual(ping._ping(app["INVALID_HANDLE"], 2, buf), -1)


class WorkerTests(unittest.TestCase):
    def test_blocked_driver_no_backlog_no_late_paint(self):
        started = threading.Event()
        unblock = threading.Event()
        posted = queue.Queue()
        received = []
        def read():
            started.set()
            unblock.wait(3)
            return 22
        driver = Mock()
        driver.read.side_effect = read
        probe = app["Sampler"](driver, lambda *a: posted.put(a), received.append)
        try:
            self.assertTrue(probe.request())
            self.assertTrue(started.wait(2))
            probe.started -= 4
            for _ in range(500):
                self.assertFalse(probe.request())
            self.assertEqual(received, [None])
            self.assertEqual(driver.read.call_count, 1)
            self.assertTrue(probe.jobs.empty())
            probe.pause()
            unblock.set()
            fn, *args = posted.get(timeout=2)
            fn(*args)
            self.assertEqual(received, [None])
            self.assertTrue(probe.request())
            fn, *args = posted.get(timeout=2)
            fn(*args)
            self.assertEqual(received, [None, 22])
        finally:
            unblock.set()
            probe.stop()
            probe.thread.join(2)
        self.assertFalse(probe.thread.is_alive())
        self.assertEqual(driver.close.call_count, 2)

    def test_failed_read_recovers_on_next_request(self):
        driver = Mock()
        driver.read.side_effect = [OSError("transient"), 33]
        posted, received = queue.Queue(), []
        probe = app["Sampler"](driver, lambda *a: posted.put(a), received.append)
        with patch.object(app["traceback"], "print_exc") as log:
            for _ in range(2):
                probe.request()
                fn, *args = posted.get(timeout=2)
                fn(*args)
            probe.stop()
            probe.thread.join(2)
            log.assert_called_once()
        self.assertEqual(received, [None, 33])


class ControllerTests(unittest.TestCase):
    def test_game_entry_tab_out_and_exit_sample_once(self):
        o = Overlay.__new__(Overlay)
        o.cfg = {"game_mode": False, "auto_game": True, "show_net": False}
        o.visible, o.game, o.auto_active, o.popup = True, None, False, None
        o.ticks, o.w = 1, 230
        o.games, o.root, o.tray = Mock(), Mock(), Mock()
        o.net, o.disk_sampler, o.pinger, o.gpu = Mock(), Mock(), Mock(), Mock(crashed=False)
        o._build_rows, o._save, o._update, o._keep_topmost = Mock(), Mock(), Mock(), Mock()
        o.games.match.return_value = (3, "test.exe")
        o.root.winfo_x.return_value = 500
        proc = Mock()
        proc.create_time.side_effect = [3, psutil.AccessDenied(), 5]
        with patch.dict(app, foreground_pid=lambda: 23), patch.object(psutil, "Process", return_value=proc):
            o._tick()
            self.assertTrue(o.auto_active and o.cfg["game_mode"])
            o.pinger.set_active.assert_called_once_with(True)
            o._update.assert_called_once()
            with patch.dict(app, foreground_pid=lambda: 99):
                o._check_game()
                self.assertEqual(o.game[0], 23)
            o._check_game()
            self.assertTrue(o.auto_active)
            o.ticks = 3
            o._tick()
            self.assertFalse(o.auto_active or o.cfg["game_mode"])
            self.assertIsNone(o.game)
            self.assertEqual(o._update.call_count, 2)
            o.pinger.set_active.assert_called_with(False)
            o._save.assert_not_called()

    def test_hidden_tick_does_no_sampling_or_cursor_work(self):
        o = Overlay.__new__(Overlay)
        o.closing = False
        o.visible, o._hover_box, o.hover_hidden = False, (0, 0, 10, 20, 4, 24), False
        o.root, o.tray, o._update, o._update_tip = Mock(), Mock(), Mock(), Mock()
        o._watch_cursor()
        o._tick()
        o.tray.watch_cursor.assert_called_once_with(None, False, o._hover_changed)
        self.assertIsNone(o._hover_box)
        o.root.after.assert_called_once_with(app["HIDDEN_INTERVAL_MS"], o._tick)
        o._update.assert_not_called()
        o.tray.ensure_shown.assert_called_once()

    def test_hover_edges_and_late_messages(self):
        watch = tray.HoverWatch((100, 40, 300, 100, 4, 24), False)
        self.assertFalse(watch.moved(95, 50, 0))
        self.assertTrue(watch.moved(96, 50, 1))
        self.assertTrue(watch.hidden)
        self.assertFalse(watch.moved(80, 50, 2))
        self.assertFalse(watch.moved(40, 50, 3))
        self.assertFalse(watch.moved(40, 50, 3.2))
        self.assertFalse(watch.moved(100, 50, 3.25))
        self.assertFalse(watch.moved(40, 50, 4))
        self.assertTrue(watch.moved(40, 50, 4.31))
        self.assertFalse(watch.hidden)
        o = Overlay.__new__(Overlay)
        o._hover_box = None
        o.hover_hidden = False
        o._hover_changed(watch.box, True)
        self.assertFalse(o.hover_hidden)

    def test_unchanged_text_and_same_pixel_cost_no_redraw(self):
        o = Overlay.__new__(Overlay)
        o.canvas, o.drawn = Mock(), {}
        for i in range(100):
            o._text(1, "30%", "white")
            o._bar(2, "blue", 0, 0, 100 + i / 1000, 5)
        self.assertEqual(o.canvas.itemconfigure.call_count, 2)
        self.assertEqual(o.canvas.coords.call_count, 1)
        o._text(1, "31%", "white")
        o._bar(2, "blue", 0, 0, 101, 5)
        self.assertEqual(o.canvas.itemconfigure.call_count, 3)
        self.assertEqual(o.canvas.coords.call_count, 2)

    def test_startup_toggle_is_serial_and_verifies_actual_state(self):
        o = Overlay.__new__(Overlay)
        o._startup_busy, o._startup_state, o.popup = False, True, Mock()
        posted = queue.Queue()
        o.tray = SimpleNamespace(post=lambda *a: posted.put(a))
        change = Mock(return_value=False)
        with patch.dict(app, set_startup_task=change, startup_task_exists=lambda: True):
            o.set_startup(False)
            o.set_startup(True)
            fn, *args = posted.get(timeout=2)
            fn(*args)
        self.assertFalse(o._startup_busy)
        self.assertTrue(o._startup_state)
        change.assert_called_once_with(False)
        o.popup.startup_status.assert_called_with(True)

    def test_game_list_and_exclusions(self):
        games = app["GameDetector"](["Other.exe"], ["skip.exe"])
        games.loaded_at = time.monotonic()
        for path, expected in [(r"C:\Steam\steamapps\common\Test\Game.exe", True),
                               (r"C:\Steam\steamapps\common\Test\skip.exe", False),
                               (r"C:\Riot Games\RiotClientServices.exe", False),
                               (r"C:\Other.exe", True), (r"C:\Tools\Editor.exe", False)]:
            with patch.object(psutil, "Process") as proc:
                proc.return_value.exe.return_value = path
                proc.return_value.create_time.return_value = 1
                self.assertEqual(bool(games.match(123)), expected, path)


class TkAndTrayTests(unittest.TestCase):
    def setUp(self):
        # Each test creates an independent Tcl interpreter. Collect the preceding
        # test's cycles on the Tk owner thread, prior to starting any workers.
        self.addCleanup(gc.collect)

    def test_native_dispatch_menu_recovery_and_shutdown(self):
        root = tk.Tk()
        root.withdraw()
        root.update_idletasks()
        self.addCleanup(root.destroy)
        errors, events, calls = [], [], []
        current = threading.get_ident()
        root.report_callback_exception = lambda *a: errors.append(a)
        def record(name):
            events.append((name, threading.get_ident()))
            if {"click", "quick", "device", "worker"} <= {e[0] for e in events}:
                root.after(20, root.quit)
        def notify(action, data):
            calls.append((action, data._obj.flags))
            return action != tray.NIM_MODIFY
        def menu():
            return [("Settings", lambda: record("menu"), False),
                    ("Toggle", lambda: record("quick"), True), None]
        with patch.object(tray, "_notify", notify), \
                patch.object(tray._user, "SetForegroundWindow", return_value=True), \
                patch.object(tray._user, "TrackPopupMenuEx", return_value=2):
            icon = tray.TrayIcon(root, lambda: record("click"), menu, lambda: record("device"))
            try:
                for i in range(30):
                    icon.set_state(i % 3 == 1, i % 3 == 2)
                for msg, lp in [(tray.WM_TASKBAR, 0), (tray.WM_ICON, tray.WM_LBUTTONUP),
                                (tray.WM_ICON, tray.WM_RBUTTONUP), (tray.WM_DEVICECHANGE, 0)]:
                    self.assertTrue(tray._user.PostMessageW(icon.hwnd, msg, 1, lp))
                worker = threading.Thread(target=icon.post, args=(record, "worker"), daemon=True)
                worker.start()
                timeout = root.after(4000, root.quit)
                root.mainloop()
                root.after_cancel(timeout)
                worker.join(2)
                self.assertEqual(len(icon.icons), 3)
            finally:
                icon.stop()
                icon.join()
        self.assertFalse(errors, errors)
        self.assertFalse(icon._thread.is_alive())
        self.assertFalse(icon.icons)
        self.assertIsNone(icon.hwnd)
        self.assertEqual({e[0] for e in events}, {"click", "quick", "device", "worker"})
        self.assertEqual({e[1] for e in events}, {current})
        self.assertIn((tray.NIM_ADD, tray.NIF_MESSAGE | tray.NIF_ICON | tray.NIF_TIP), calls)
        self.assertEqual(calls[-1][0], tray.NIM_DELETE)

    def test_one_wake_thread_and_bounded_tray_backlog(self):
        # No short-lived scheduler worker should ever call into Tcl.
        root, callers = Mock(), []
        root.event_generate.side_effect = lambda *a, **kw: callers.append(threading.get_ident())
        with patch.object(tray, "_notify", return_value=True):
            icon = tray.TrayIcon(root, None, None, None)
            blocked, release = threading.Event(), threading.Event()
            try:
                icon._queue(lambda: (blocked.set(), release.wait(3)))
                self.assertTrue(blocked.wait(2))
                for n in range(500):
                    icon.title = str(n)
                    icon.ensure_shown()
                self.assertEqual(len(icon._commands), 1)
                for _ in range(25):
                    worker = threading.Thread(target=icon.post, args=(lambda: None,))
                    worker.start()
                    worker.join(2)
                release.set()
                processed = threading.Event()
                icon._queue(processed.set)
                self.assertTrue(processed.wait(2))
                # A second queue barrier runs after the virtual event is posted.
                done = threading.Event()
                icon._queue(done.set)
                self.assertTrue(done.wait(2))
                self.assertEqual(callers, [icon._thread.ident])
                icon._drain()
                self.assertFalse(icon.pending)
            finally:
                release.set()
                icon.stop()
                icon.join()

    def test_native_hover_timer_only_signals_transitions(self):
        root = tk.Tk()
        root.withdraw()
        root.update_idletasks()
        self.addCleanup(root.destroy)
        points, events = [], []
        def cursor(ptr):
            points.append(1)
            ptr._obj.x, ptr._obj.y = (5, 5) if len(points) < 4 else (1000, 1000)
            return True
        with patch.object(tray._user, "GetCursorPos", cursor), patch.object(tray, "_notify"):
            icon = tray.TrayIcon(root, None, None, lambda: None)
            def on_hover(box, hide):
                events.append(hide)
                if not hide:
                    icon.watch_cursor(None, False, on_hover)
                    root.after(150, root.quit)
            try:
                timeout = root.after(4000, root.quit)
                icon.watch_cursor((0, 0, 20, 20, 4, 24), False, on_hover)
                root.mainloop()
                root.after_cancel(timeout)
                self.assertIsNone(icon._watch)
            finally:
                icon.stop()
                icon.join()
        self.assertEqual(events, [True, False])
        self.assertGreaterEqual(len(points), 6)

    def test_quit_while_tray_notification_enters_tk(self):
        original_tk = tk.Tk
        def hidden_tk():
            root = original_tk()
            root.withdraw()
            return root
        with tempfile.TemporaryDirectory() as folder, patch.object(tk, "Tk", hidden_tk), \
                patch.object(tray, "_notify", return_value=True), \
                patch.dict(app, CONFIG_PATH=Path(folder) / "missing.json"):
            o = Overlay(start_hidden=True)
            real_event = o.root.event_generate
            entered, release = threading.Event(), threading.Event()
            calls = []
            def delayed_event(*args, **kwargs):
                entered.set()
                release.wait(2)
                real_event(*args, **kwargs)
            o.root.event_generate = delayed_event
            def close_when_posting():
                o.tray.post(calls.append, "late")
                entered.wait(1)
                o.quit()
                release.set()
            o.root.after(20, close_when_posting)
            o.run()
            self.assertTrue(entered.is_set())
            self.assertFalse(o.tray.running)
            self.assertEqual(calls, [])

    def test_hidden_start_game_return_language_edit_and_quit(self):
        original_tk = tk.Tk
        errors, results = [], []
        def hidden_tk():
            root = original_tk()
            root.withdraw()
            return root
        class FakeGpu:
            crashed = loaded = False
            nvml = True
            def read(self):
                return (66, 3.5, 8)
            def close(self):
                pass
        class FakeDrives:
            def __init__(self, cfg):
                pass
            def read(self, force):
                usage = SimpleNamespace(total=200 * 2**30, percent=10, free=180 * 2**30)
                return {"C:\\": usage}, {"C:\\": (1000, 2000, 15)}
            def close(self):
                pass
        with tempfile.TemporaryDirectory() as folder, \
                patch.object(tk, "Tk", hidden_tk), patch.object(tray, "_notify", return_value=True), \
                patch.object(Overlay, "_keep_topmost"), patch.object(Overlay, "_check_game"), \
                patch.dict(app, CONFIG_PATH=Path(folder) / "config.json", INTERVAL_MS=100,
                           Gpu=FakeGpu, Drives=FakeDrives):
            o = Overlay(start_hidden=True)
            o.root.report_callback_exception = lambda *a: errors.append(a)
            o.pinger.set_active = Mock()
            o.net.read = Mock(return_value=(10000, 5000))
            self.assertIsNone(o.gpu_sampler.thread)
            self.assertIsNone(o.disk_sampler.thread)
            self.assertIsNone(o._hover_box)
            def first():
                results.append((o.drives, o.gpu_value, o.tray.title))
                o.toggle_edit()
                self.assertIsNone(o._hover_box)
                o.toggle_edit()
                o.set_game_mode(True)
                self.assertEqual(set(o.compact), {"GPU", "RAM", "ping", "up", "down"})
                self.assertFalse(o.disk_sampler.active)
                self.assertEqual(o.canvas.itemcget(o.compact["GPU"], "text"), "66%")
                o.set_visible(False)
                self.assertFalse(o.gpu_sampler.active)
                o.set_game_mode(False)
                o.set_language("en" if o.cfg["lang"] == "ko" else "ko")
                o.set_hover_hide(False)
                o.set_visible(True)
                self.assertIsNone(o._hover_box)
                o.set_alpha(0.55)
                o.set_alpha(0.6)
                o.root.after_cancel(timeout)
                o.root.after(250, o.quit)
            o.root.after(10, o.set_visible, True)
            o.root.after(500, first)
            timeout = o.root.after(3500, o.quit)
            o.run()
            for sampler in (o.disk_sampler, o.gpu_sampler):
                sampler.thread.join(2)
                self.assertFalse(sampler.thread.is_alive())
            self.assertFalse(errors, errors)
            self.assertEqual(results[0][0], ["C:\\"])
            self.assertEqual(results[0][1][0], 66)
            self.assertIn("66%", results[0][2])
            persisted = app["load_config"](app["CONFIG_PATH"])
            self.assertEqual(persisted["alpha"], 0.6)
            self.assertFalse(persisted["game_mode"])
            self.assertFalse(persisted["hover_hide"])


if __name__ == "__main__":
    unittest.main()
