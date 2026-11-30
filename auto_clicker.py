# -*- coding: utf-8 -*-
"""
连点器（Windows 桌面版） · 版本 1.1
=====================================
在屏幕固定坐标上自动点击。只依赖 Python 标准库（tkinter + ctypes），
无需安装 pywin32、pynput 等第三方包。

运行环境：Windows 7/10/11，Python 3.8+（python.org 官方安装包自带 tkinter）。

主要功能（1.1）：
  * 固定坐标连点，间隔 1 ms ~ 5000 ms 可调（最快约 1000 次/秒），
    实时显示“约 N 次/秒”
  * 坐标默认主显示器中心（高 DPI 下为物理像素）
  * 捕获坐标：倒计时可选（立即 / 1 / 2 / 3 / 5 秒，默认 3 秒），
    F2 立即捕获，F3 按当前倒计时捕获
  * 全局热键：F6 开始/停止、F7 紧急停止（RegisterHotKey 独立消息线程，
    即使 Tk 界面卡住也能响应）；F2/F3 仍由原有轮询线程处理；
    连按 3 次 ESC 作为兜底紧急停止
  * 防烧屏黑屏三选一：不清屏（默认）/ 全屏黑窗（纯软件，安全）/
    关闭显示器（进阶，带 F7 硬退出、看门狗、退出自动唤醒等保险）
  * 黑屏模式自动把点击间隔下限提到 10 ms；黑屏超过 5 分钟（可调）
    看门狗自动唤醒并停止点击
  * 左键 / 右键 / 中键，单击 / 双击
  * 鼠标真实移动到目标点后，用 SendInput 发送点击（mouse_event 备用）
  * 配置自动保存到程序同目录 config.json（旧版 monitor_off 布尔值自动迁移）
"""

import atexit
import ctypes
import json
import math
import os
import queue
import sys
import threading
import time
import tkinter as tk
import traceback
from ctypes import wintypes
from pathlib import Path
from tkinter import messagebox, ttk

if os.name != "nt":
    raise SystemExit("本程序仅支持 Windows。")


# ---------------------------------------------------------------------------
# 常量与程序路径
# ---------------------------------------------------------------------------
APP_VERSION = "1.1"
APP_TITLE = "连点器 1.1 · 固定坐标自动点击"
APP_DIR = (
    Path(sys.executable).resolve().parent
    if getattr(sys, "frozen", False)
    else Path(__file__).resolve().parent
)
CONFIG_PATH = APP_DIR / "config.json"

FONT_FAMILY = "Microsoft YaHei UI"
INTERVAL_MIN = 1
INTERVAL_MAX = 5000

# 关闭显示器（防烧屏）用的 Win32 常量
HWND_BROADCAST = 0xFFFF
WM_SYSCOMMAND = 0x0112
SC_MONITORPOWER = 0xF170
MONITOR_ON = -1
MONITOR_OFF = 2
# SendMessageTimeoutW 的选项：遇到无响应的窗口就直接返回，避免卡死
SMTO_BLOCK = 0x0001
SMTO_ABORTIFHUNG = 0x0002

# 主显示器 / 虚拟桌面尺寸（GetSystemMetrics 参数）
SM_CXSCREEN = 0
SM_CYSCREEN = 1
SM_XVIRTUALSCREEN = 76
SM_YVIRTUALSCREEN = 77
SM_CXVIRTUALSCREEN = 78
SM_CYVIRTUALSCREEN = 79

# 深色主题配色
COLOR_BG = "#0e131b"
COLOR_PANEL = "#161e2b"
COLOR_PANEL_ALT = "#1b2534"
COLOR_FIELD = "#0b1119"
COLOR_FG = "#e8eef7"
COLOR_MUTED = "#8492a6"
COLOR_BORDER = "#293548"
COLOR_ACCENT = "#4c8dff"
COLOR_ACCENT_HOVER = "#2f72e8"
COLOR_GREEN = "#35d07f"
COLOR_RED = "#f15b64"
COLOR_AMBER = "#e8a33d"

VK_F2 = 0x71
VK_F3 = 0x72
VK_F6 = 0x75
VK_F7 = 0x76
VK_ESCAPE = 0x1B

# RegisterHotKey 相关（F6/F7 走独立消息线程，Tk 卡住也能响应）
WM_HOTKEY = 0x0312
WM_QUIT = 0x0012
MOD_NOREPEAT = 0x4000
HOTKEY_ID_F6 = 1
HOTKEY_ID_F7 = 2

# 防烧屏黑屏模式三选一（默认第一项：不清屏，最安全）
SCREEN_MODE_NONE = "none"
SCREEN_MODE_BLACK = "black_window"
SCREEN_MODE_MONITOR = "monitor_off"
SCREEN_MODE_CHOICES = (
    (SCREEN_MODE_NONE, "不清屏（推荐，最安全）"),
    (SCREEN_MODE_BLACK, "全屏黑窗（安全，推荐）"),
    (SCREEN_MODE_MONITOR, "关闭显示器（会改用全屏黑窗）"),
)
SCREEN_MODE_KEYS = tuple(key for key, _ in SCREEN_MODE_CHOICES)
SCREEN_MODE_LABEL_BY_KEY = {key: label for key, label in SCREEN_MODE_CHOICES}

# 黑屏模式下的点击间隔下限：1 ms 连点会疯狂抢 GIL，界面可能卡死
BLACK_SCREEN_MIN_INTERVAL_MS = 10

# 看门狗：黑屏超过这么多分钟就自动唤醒并停止点击（可配置）
SCREEN_WATCHDOG_DEFAULT_MIN = 5
SCREEN_WATCHDOG_MIN_MIN = 1
SCREEN_WATCHDOG_MIN_MAX = 120

# 捕获倒计时可选项（存 config.json 时用毫秒）
CAPTURE_DELAY_CHOICES = (
    ("立即", 0),
    ("1 秒", 1000),
    ("2 秒", 2000),
    ("3 秒", 3000),
    ("5 秒", 5000),
)
CAPTURE_DELAY_DEFAULT_MS = 3000
CAPTURE_DELAY_LABELS = [label for label, _ in CAPTURE_DELAY_CHOICES]
CAPTURE_DELAY_MS_BY_LABEL = dict(CAPTURE_DELAY_CHOICES)
CAPTURE_DELAY_LABEL_BY_MS = {ms: label for label, ms in CAPTURE_DELAY_CHOICES}
CAPTURE_DELAY_MS_SET = {ms for _, ms in CAPTURE_DELAY_CHOICES}

# 连按 3 次 ESC = 备用紧急停止（没有热键权限 / F7 被占用时用）
ESC_TRIPLE_PRESSES = 3
ESC_TRIPLE_WINDOW_S = 1.5

# 全屏黑窗：让窗口“看得见但不吃鼠标”，点击继续落到下面的目标窗口
GWL_EXSTYLE = -20
WS_EX_LAYERED = 0x00080000
WS_EX_TRANSPARENT = 0x00000020
WS_EX_TOOLWINDOW = 0x00000080
LWA_ALPHA = 0x00000002
SW_HIDE = 0
GA_ROOT = 2

INPUT_MOUSE = 0
MOUSE_BUTTONS = {
    "left": {"label": "左键", "down": 0x0002, "up": 0x0004},
    "right": {"label": "右键", "down": 0x0008, "up": 0x0010},
    "middle": {"label": "中键", "down": 0x0020, "up": 0x0040},
}

DEFAULT_HINT = (
    "把鼠标移到目标位置 → 点「捕获坐标」按所选倒计时记录；"
    "F2 立即捕获，F3 按当前倒计时捕获。"
)


# ---------------------------------------------------------------------------
# Windows API：鼠标坐标、SendInput 点击、全局热键轮询
# ---------------------------------------------------------------------------
user32 = ctypes.windll.user32

ULONG_PTR = (
    ctypes.c_ulonglong
    if ctypes.sizeof(ctypes.c_void_p) == 8
    else ctypes.c_ulong
)


class MOUSEINPUT(ctypes.Structure):
    _fields_ = [
        ("dx", wintypes.LONG),
        ("dy", wintypes.LONG),
        ("mouseData", wintypes.DWORD),
        ("dwFlags", wintypes.DWORD),
        ("time", wintypes.DWORD),
        ("dwExtraInfo", ULONG_PTR),
    ]


class _INPUTUNION(ctypes.Union):
    _fields_ = [("mi", MOUSEINPUT)]


class INPUT(ctypes.Structure):
    _anonymous_ = ("u",)
    _fields_ = [
        ("type", wintypes.DWORD),
        ("u", _INPUTUNION),
    ]


INPUT_SIZE = ctypes.sizeof(INPUT)  # 64 位下为 40，32 位下为 28

user32.GetCursorPos.argtypes = [ctypes.POINTER(wintypes.POINT)]
user32.GetCursorPos.restype = wintypes.BOOL

user32.SetCursorPos.argtypes = [ctypes.c_int, ctypes.c_int]
user32.SetCursorPos.restype = wintypes.BOOL

user32.SendInput.argtypes = [
    wintypes.UINT,
    ctypes.POINTER(INPUT),
    ctypes.c_int,
]
user32.SendInput.restype = wintypes.UINT

user32.mouse_event.argtypes = [
    wintypes.DWORD,
    wintypes.DWORD,
    wintypes.DWORD,
    wintypes.DWORD,
    ULONG_PTR,
]
user32.mouse_event.restype = None

user32.GetAsyncKeyState.argtypes = [ctypes.c_int]
user32.GetAsyncKeyState.restype = ctypes.c_short

# 全局热键（RegisterHotKey）：独立线程 + GetMessage 收 WM_HOTKEY，
# 不依赖 Tk 主循环，界面卡住时 F6/F7 依然能响应。
user32.RegisterHotKey.argtypes = [
    wintypes.HWND,
    ctypes.c_int,
    wintypes.UINT,
    wintypes.UINT,
]
user32.RegisterHotKey.restype = wintypes.BOOL
user32.UnregisterHotKey.argtypes = [wintypes.HWND, ctypes.c_int]
user32.UnregisterHotKey.restype = wintypes.BOOL
user32.GetMessageW.argtypes = [
    ctypes.POINTER(wintypes.MSG),
    wintypes.HWND,
    wintypes.UINT,
    wintypes.UINT,
]
user32.GetMessageW.restype = ctypes.c_int
user32.TranslateMessage.argtypes = [ctypes.POINTER(wintypes.MSG)]
user32.DispatchMessageW.argtypes = [ctypes.POINTER(wintypes.MSG)]
user32.DispatchMessageW.restype = ctypes.c_ssize_t
user32.PostThreadMessageW.argtypes = [
    wintypes.DWORD,
    wintypes.UINT,
    wintypes.WPARAM,
    wintypes.LPARAM,
]
user32.PostThreadMessageW.restype = wintypes.BOOL

# 屏幕尺寸 / 全屏黑窗
user32.GetSystemMetrics.argtypes = [ctypes.c_int]
user32.GetSystemMetrics.restype = ctypes.c_int
_user32_set_window_long = getattr(user32, "SetWindowLongPtrW", None)
if _user32_set_window_long is None:  # 32 位系统没有 SetWindowLongPtrW
    _user32_set_window_long = user32.SetWindowLongW
_user32_set_window_long.argtypes = [
    wintypes.HWND,
    ctypes.c_int,
    ctypes.c_ssize_t,
]
_user32_set_window_long.restype = ctypes.c_ssize_t
user32.SetLayeredWindowAttributes.argtypes = [
    wintypes.HWND,
    wintypes.DWORD,
    ctypes.c_ubyte,
    wintypes.DWORD,
]
user32.SetLayeredWindowAttributes.restype = wintypes.BOOL
user32.ShowWindow.argtypes = [wintypes.HWND, ctypes.c_int]
user32.ShowWindow.restype = wintypes.BOOL
user32.ShowWindowAsync.argtypes = [wintypes.HWND, ctypes.c_int]
user32.ShowWindowAsync.restype = wintypes.BOOL
user32.SetWindowPos.argtypes = [
    wintypes.HWND,
    wintypes.HWND,
    ctypes.c_int,
    ctypes.c_int,
    ctypes.c_int,
    ctypes.c_int,
    wintypes.UINT,
]
user32.SetWindowPos.restype = wintypes.BOOL
user32.GetAncestor.argtypes = [wintypes.HWND, wintypes.UINT]
user32.GetAncestor.restype = wintypes.HWND
user32.WindowFromPoint.argtypes = [wintypes.POINT]
user32.WindowFromPoint.restype = wintypes.HWND
_user32_get_window_long = getattr(user32, "GetWindowLongPtrW", None)
if _user32_get_window_long is None:  # 32 位系统没有 GetWindowLongPtrW
    _user32_get_window_long = user32.GetWindowLongW
_user32_get_window_long.argtypes = [wintypes.HWND, ctypes.c_int]
_user32_get_window_long.restype = ctypes.c_ssize_t


def set_window_exstyle(hwnd, extra_bits):
    """在窗口原有扩展样式上追加样式（读不到原样式时直接设置）。"""
    hwnd = int(hwnd)
    try:
        current = int(_user32_get_window_long(hwnd, GWL_EXSTYLE))
    except Exception:
        current = 0
    try:
        return int(_user32_set_window_long(hwnd, GWL_EXSTYLE, current | extra_bits))
    except Exception:
        return 0

# 关闭/唤醒显示器：向所有顶层窗口广播 WM_SYSCOMMAND / SC_MONITORPOWER。
# 注意这里用 SendMessageTimeoutW 而不是 SendMessageW：广播是同步的，
# 桌面会话里只要有一个窗口不响应消息，SendMessageW 就会永久阻塞
# （本机实测会直接卡住），用带超时的版本可以避免整个程序卡死。
user32.SendMessageTimeoutW.argtypes = [
    wintypes.HWND,
    wintypes.UINT,
    wintypes.WPARAM,
    wintypes.LPARAM,
    wintypes.UINT,
    wintypes.UINT,
    ctypes.POINTER(ctypes.c_size_t),
]
user32.SendMessageTimeoutW.restype = wintypes.LPARAM

k32 = ctypes.windll.kernel32
k32.CreateFileW.argtypes = [
    wintypes.LPCWSTR,
    wintypes.DWORD,
    wintypes.DWORD,
    ctypes.c_void_p,
    wintypes.DWORD,
    wintypes.DWORD,
    wintypes.HANDLE,
]
k32.CreateFileW.restype = wintypes.HANDLE
k32.GetDevicePowerState.argtypes = [
    wintypes.HANDLE,
    ctypes.POINTER(wintypes.BOOL),
]
k32.GetDevicePowerState.restype = wintypes.BOOL
k32.CloseHandle.argtypes = [wintypes.HANDLE]
k32.GetCurrentThreadId.restype = wintypes.DWORD


def enable_dpi_awareness():
    """开启 DPI 感知，避免高缩放比例下捕获/移动坐标发生偏移。"""
    try:
        # PROCESS_PER_MONITOR_DPI_AWARE = 2
        ctypes.windll.shcore.SetProcessDpiAwareness(2)
        return
    except Exception:
        pass
    try:
        user32.SetProcessDPIAware()
    except Exception:
        pass


def get_cursor_pos():
    """返回当前鼠标全局坐标 (x, y)，失败返回 None。"""
    point = wintypes.POINT()
    if user32.GetCursorPos(ctypes.byref(point)):
        return int(point.x), int(point.y)
    return None


def set_cursor_pos(x, y):
    """把鼠标移动到屏幕绝对坐标，成功返回 True。"""
    return bool(user32.SetCursorPos(int(x), int(y)))


def _send_mouse_flag(flag):
    """发送一个鼠标事件。优先 SendInput，失败时退回 mouse_event。"""
    inp = INPUT()
    inp.type = INPUT_MOUSE
    inp.mi.dx = 0
    inp.mi.dy = 0
    inp.mi.mouseData = 0
    inp.mi.dwFlags = flag
    inp.mi.time = 0
    inp.mi.dwExtraInfo = 0

    try:
        sent = user32.SendInput(1, ctypes.byref(inp), INPUT_SIZE)
    except Exception:
        sent = 0

    if sent == 1:
        return True

    try:
        user32.mouse_event(flag, 0, 0, 0, 0)
        return True
    except Exception:
        return False


def send_click_sequence(button, double_click, stop_event):
    """
    发送一次点击。double_click=True 时发送两次“按下/抬起”。
    返回 (是否全部成功, 实际完成的单击次数)。
    """
    info = MOUSE_BUTTONS[button]
    clicks_done = 0
    repeat = 2 if double_click else 1

    for index in range(repeat):
        if stop_event.is_set() and index > 0:
            break
        if not _send_mouse_flag(info["down"]):
            return False, clicks_done
        if not _send_mouse_flag(info["up"]):
            return False, clicks_done
        clicks_done += 1
        if index == 0 and repeat == 2:
            # 两次点击之间留约 35 ms，让系统识别为双击
            if stop_event.wait(0.035):
                break

    return True, clicks_done


def interval_to_rate_text(interval_ms):
    """把间隔换算成“约 N 次/秒”。1 ms 显示 1000，避免出现 1000.0。"""
    rate = 1000.0 / float(interval_ms)
    if interval_ms < 10:
        # 1~9 ms 时取整显示，例如 1 ms → 约 1000 次/秒，9 ms → 约 111 次/秒
        return "约 %d 次/秒" % int(round(rate))
    return "约 %.1f 次/秒" % rate


def interval_to_slider_ratio(interval_ms):
    """间隔 → 滑块位置比例（0~1），使用对数刻度，让 1/5/10/50 ms 都分布得开。"""
    interval_ms = max(INTERVAL_MIN, min(INTERVAL_MAX, float(interval_ms)))
    return math.log(interval_ms / INTERVAL_MIN) / math.log(
        INTERVAL_MAX / float(INTERVAL_MIN)
    )


def slider_ratio_to_interval(ratio):
    """滑块位置比例（0~1）→ 间隔毫秒，使用对数刻度（exp/ln 互为反函数）。"""
    ratio = max(0.0, min(1.0, float(ratio)))
    value = INTERVAL_MIN * math.exp(
        ratio * math.log(INTERVAL_MAX / float(INTERVAL_MIN))
    )
    return int(max(INTERVAL_MIN, min(INTERVAL_MAX, round(value))))


def append_log_line(text):
    """向程序目录 error.log 追加一行普通日志（没有异常栈）。"""
    try:
        with (APP_DIR / "error.log").open("a", encoding="utf-8") as fh:
            fh.write(
                "\n[%s] %s\n"
                % (time.strftime("%Y-%m-%d %H:%M:%S"), text)
            )
    except Exception:
        pass


def write_error_log(prefix=""):
    """pythonw 没有控制台，把异常追加到程序目录 error.log 便于排查。"""
    try:
        with (APP_DIR / "error.log").open("a", encoding="utf-8") as fh:
            fh.write("\n[%s] %s\n" % (time.strftime("%Y-%m-%d %H:%M:%S"), prefix))
            fh.write(traceback.format_exc())
    except Exception:
        pass


def set_monitor_power(turn_on):
    """
    关闭 / 唤醒显示器（“关闭显示器”模式专用，进阶选项）。

    等价于经典的
        SendMessageW(HWND_BROADCAST, WM_SYSCOMMAND, SC_MONITORPOWER, 2 / -1)
    但使用带超时的 SendMessageTimeoutW：广播会同步等待所有顶层窗口，
    只要有一个窗口卡住，普通 SendMessageW 就会让调用线程永久阻塞。
    返回 True 表示消息已成功广播；失败会被记录到 error.log，不抛异常。
    """
    lparam = MONITOR_ON if turn_on else MONITOR_OFF
    action = "唤醒" if turn_on else "关闭"
    try:
        ok = _broadcast_syscommand(lparam)
    except Exception:
        write_error_log("广播 %s 显示器消息时出错" % action)
        return False

    if not ok:
        error_code = ctypes.get_last_error()
        append_log_line(
            "%s显示器失败（SendMessageTimeoutW 返回 0，错误码 %d），"
            "已忽略，程序继续运行。"
            % (action, error_code)
        )
        return False
    # 记录“显示器可能仍处于关闭状态”，供进程退出时的 atexit 兜底唤醒
    _mark_monitor_state(not turn_on)
    return True


def _broadcast_syscommand(lparam):
    """向所有顶层窗口广播 WM_SYSCOMMAND / SC_MONITORPOWER（带超时）。"""
    result = ctypes.c_size_t(0)
    return bool(
        user32.SendMessageTimeoutW(
            HWND_BROADCAST,
            WM_SYSCOMMAND,
            SC_MONITORPOWER,
            lparam,
            SMTO_ABORTIFHUNG | SMTO_BLOCK,
            1000,
            ctypes.byref(result),
        )
    )


# 显示器状态标记 + 退出兜底唤醒（正常关闭 / 未捕获异常 / 进程退出都会尝试唤醒）
_monitor_state_lock = threading.Lock()
_monitor_turned_off = False


def _mark_monitor_state(turned_off):
    global _monitor_turned_off
    with _monitor_state_lock:
        _monitor_turned_off = bool(turned_off)


def monitor_may_be_off():
    with _monitor_state_lock:
        return _monitor_turned_off


def ensure_monitor_on():
    """退出兜底：只要本进程关过屏，就一定要广播唤醒，绝不把黑屏留给用户。"""
    if not monitor_may_be_off():
        return
    try:
        set_monitor_power(True)
    except Exception:
        write_error_log("退出时唤醒显示器异常")


atexit.register(ensure_monitor_on)


def wake_monitor():
    """
    唤醒显示器：广播 -1；再轻微移动鼠标 1 px 后还原，作为兜底。
    远程桌面 / 显卡驱动不支持时也不会抛异常。
    """
    try:
        set_monitor_power(True)
    except Exception:
        write_error_log("唤醒显示器异常")
    # 兜底：移动 1 px 再还原，确保物理显示器被输入事件唤醒
    try:
        pos = get_cursor_pos()
        if pos is not None:
            set_cursor_pos(pos[0] + 1, pos[1])
            time.sleep(0.01)
            set_cursor_pos(pos[0], pos[1])
    except Exception:
        write_error_log("移动鼠标唤醒显示器异常")


def monitor_is_on():
    r"""
    查询物理显示器是否亮着。成功返回 True/False，无法查询返回 None。
    Windows 允许通过打开 \\.\LCD 设备后调用 GetDevicePowerState 读取。
    """
    handle = None
    try:
        handle = k32.CreateFileW(
            "\\\\.\\LCD",
            0x80000000 | 0x40000000,  # GENERIC_READ | GENERIC_WRITE
            0x00000001 | 0x00000002,  # FILE_SHARE_READ | FILE_SHARE_WRITE
            None,
            3,  # OPEN_EXISTING
            0,
            None,
        )
        if not handle or handle == ctypes.c_void_p(-1).value:
            return None
        power_on = wintypes.BOOL()
        if not k32.GetDevicePowerState(handle, ctypes.byref(power_on)):
            return None
        return bool(power_on.value)
    except Exception:
        return None
    finally:
        if handle and handle != ctypes.c_void_p(-1).value:
            try:
                k32.CloseHandle(handle)
            except Exception:
                pass


def get_primary_screen_size():
    """
    返回主显示器尺寸（物理像素）。必须在 enable_dpi_awareness() 之后调用，
    否则高 DPI 缩放下拿到的是被 Windows 虚拟化过的逻辑像素。
    """
    try:
        width = int(user32.GetSystemMetrics(SM_CXSCREEN))
        height = int(user32.GetSystemMetrics(SM_CYSCREEN))
        if width > 0 and height > 0:
            return width, height
    except Exception:
        pass
    return None


def get_virtual_screen_rect():
    """整个虚拟桌面（含多显示器）的 (x, y, width, height)，用于全屏黑窗。"""
    try:
        x = int(user32.GetSystemMetrics(SM_XVIRTUALSCREEN))
        y = int(user32.GetSystemMetrics(SM_YVIRTUALSCREEN))
        width = int(user32.GetSystemMetrics(SM_CXVIRTUALSCREEN))
        height = int(user32.GetSystemMetrics(SM_CYVIRTUALSCREEN))
        if width > 0 and height > 0:
            return x, y, width, height
    except Exception:
        pass
    return 0, 0, 1920, 1080


def format_geometry(width, height, x, y):
    """拼 Tk geometry，支持负坐标（副屏在主屏左侧/上侧时 x/y 可能为负）。"""
    return "%dx%d%s%d%s%d" % (
        int(width),
        int(height),
        "+" if int(x) >= 0 else "-",
        abs(int(x)),
        "+" if int(y) >= 0 else "-",
        abs(int(y)),
    )


def nearest_capture_delay_ms(value):
    """把配置里的倒计时毫秒值归一到下拉框可选项。"""
    try:
        value = int(value)
    except (TypeError, ValueError):
        return CAPTURE_DELAY_DEFAULT_MS
    if value in CAPTURE_DELAY_MS_SET:
        return value
    return min(CAPTURE_DELAY_MS_SET, key=lambda ms: abs(ms - value))


def safe_destroy_widget(widget):
    """销毁控件，忽略“已经销毁 / Tcl 已关闭”之类的异常。"""
    try:
        widget.destroy()
    except Exception:
        pass


def show_window_native(hwnd, visible):
    """
    不经过 Tk 的窗口显示/隐藏调用，可从任意线程安全调用。

    隐藏必须用 ShowWindowAsync：ShowWindow 是同步调用，当窗口属于另一个
    线程（Tk 主线程）且该线程没在处理消息时，会阻塞热键线程——正是要修的
    “卡死”场景。异步版本只投递请求，绝不阻塞。
    """
    if not hwnd:
        return
    try:
        user32.ShowWindowAsync(int(hwnd), 5 if visible else SW_HIDE)
    except Exception:
        pass


# ---------------------------------------------------------------------------
# 主界面
# ---------------------------------------------------------------------------
class AutoClickerApp:
    def __init__(self, root):
        self.root = root
        self._closing = False
        self._running = False
        self._worker = None
        self._stop_event = threading.Event()
        self._state_lock = threading.Lock()
        self._click_count = 0
        self._worker_error = None
        self._last_count_shown = -1
        self._last_count_refresh = 0.0

        self._capture_deadline = None
        self._last_capture_ui = 0.0
        self._save_job = None
        self._syncing_interval = False
        self._inputs_enabled = True
        self._slider_value = 100

        # 关闭显示器 / 黑屏（防烧屏）相关状态
        self._monitor_off_active = False  # 本轮运行启用了“关闭显示器”
        self._monitor_dimmed = False  # 本轮运行确实关掉了显示器
        self._dim_hint_shown = False
        self._last_monitor_check = 0.0
        self._first_click_event = None

        # 1.1 新增：黑屏三选一 + 看门狗 + 硬退出通道
        self._screen_mode_running = SCREEN_MODE_NONE  # 本轮运行选的黑屏模式
        self._screen_active = False  # 本轮黑屏是否已真正生效
        self._black_win = None  # 全屏黑窗（Tk Toplevel）
        self._black_hwnd = 0  # 黑窗子窗口句柄（热键线程用它直接隐藏）
        self._black_root_hwnd = 0  # 黑窗顶层窗口句柄
        self._screen_guard_thread = None
        self._watchdog_seconds = 0.0
        self._ui_actions = queue.Queue(maxsize=256)
        self._monitor_warned = False

        # F2/F3/ESC 仍走 GetAsyncKeyState 轮询；
        # F6/F7 改为 RegisterHotKey 独立消息线程（见 _native_hotkey_loop）。
        self._hotkey_prev = {
            VK_F2: False,
            VK_F3: False,
            VK_F6: False,
            VK_F7: False,
            VK_ESCAPE: False,
        }
        self._hotkey_queue = queue.Queue(maxsize=64)
        self._hotkey_stop_event = threading.Event()
        self._hotkey_thread = None
        self._esc_press_times = []
        self._hotkey_registered = {VK_F6: False, VK_F7: False}
        self._native_hotkey_thread = None
        self._native_hotkey_ready = threading.Event()
        self._native_hotkey_stop = threading.Event()
        self._native_thread_id = 0
        self._hotkey_warning = ""
        self._capture_countdown_total = 0.0

        try:
            self.scale = max(
                1.0, min(3.0, self.root.winfo_fpixels("1i") / 96.0)
            )
        except Exception:
            self.scale = 1.0

        self._load_config()
        self._setup_window()
        self._build_styles()
        self._build_ui()
        self._apply_initial_values()

        self.root.protocol("WM_DELETE_WINDOW", self._on_close)

        # F2/F3/ESC 用轮询：子线程只入队，所有 Tk 操作仍由主线程执行。
        self._hotkey_thread = threading.Thread(
            target=self._hotkey_loop,
            name="global-hotkey-poll",
            daemon=True,
        )
        self._hotkey_thread.start()

        # F6/F7 用 RegisterHotKey + 独立 GetMessage 线程：即使 Tk 主循环
        # 被卡住，这条线程仍能收到 WM_HOTKEY 并立刻停点击 / 唤醒屏幕。
        self._native_hotkey_thread = threading.Thread(
            target=self._native_hotkey_loop,
            name="native-hotkey",
            daemon=True,
        )
        self._native_hotkey_thread.start()

        self.root.after(15, self._drain_hotkey_events)
        self.root.after(20, self._tick)

    # ------------------------------------------------------------------
    # 尺寸 / 配置
    # ------------------------------------------------------------------
    def _s(self, value):
        """按屏幕缩放比例换算像素。"""
        return max(1, int(round(value * self.scale)))

    def _setup_window(self):
        self.root.title(APP_TITLE)
        self.root.configure(bg=COLOR_BG)
        self.root.resizable(False, False)
        self.root.option_add("*tearOff", False)

    def _load_config(self):
        # 首次启动（没有 config.json）时坐标默认取主显示器中心。
        # 必须用 GetSystemMetrics 的物理像素：main() 已经先调用过
        # enable_dpi_awareness()，所以在 125% / 150% 缩放下也不会偏。
        screen_size = get_primary_screen_size()
        if screen_size:
            default_x = screen_size[0] // 2
            default_y = screen_size[1] // 2
        else:  # 极少数情况下 GetSystemMetrics 失败，退回 Tk 的屏幕尺寸
            default_x = max(0, self.root.winfo_screenwidth() // 2)
            default_y = max(0, self.root.winfo_screenheight() // 2)

        self.cfg = {
            "x": default_x,
            "y": default_y,
            "interval_ms": 100,
            "button": "left",
            "click_type": "single",
            "capture_delay_ms": CAPTURE_DELAY_DEFAULT_MS,
            "screen_mode": SCREEN_MODE_NONE,
            "screen_watchdog_min": SCREEN_WATCHDOG_DEFAULT_MIN,
        }
        self.config_load_warning = ""

        if not CONFIG_PATH.exists():
            return

        try:
            raw = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
            if not isinstance(raw, dict):
                raise ValueError("配置文件格式不正确")

            def to_int(value, fallback):
                try:
                    return int(value)
                except (TypeError, ValueError):
                    return fallback

            x = to_int(raw.get("x"), self.cfg["x"])
            y = to_int(raw.get("y"), self.cfg["y"])
            interval = to_int(
                raw.get("interval_ms"), self.cfg["interval_ms"]
            )
            button = str(raw.get("button", self.cfg["button"]))
            click_type = str(raw.get("click_type", self.cfg["click_type"]))

            if -100000 <= x <= 100000:
                self.cfg["x"] = x
            if -100000 <= y <= 100000:
                self.cfg["y"] = y
            self.cfg["interval_ms"] = max(
                INTERVAL_MIN, min(INTERVAL_MAX, interval)
            )
            if button in MOUSE_BUTTONS:
                self.cfg["button"] = button
            if click_type in ("single", "double"):
                self.cfg["click_type"] = click_type

            # 捕获倒计时：默认 3 秒，只接受下拉框里的可选值
            self.cfg["capture_delay_ms"] = nearest_capture_delay_ms(
                raw.get("capture_delay_ms", CAPTURE_DELAY_DEFAULT_MS)
            )

            # 黑屏模式：新配置读 screen_mode；旧配置只有 monitor_off 布尔值，
            # true 迁移到“关闭显示器”，false 迁移到“不清屏”。
            screen_mode = str(raw.get("screen_mode", "")).strip()
            if screen_mode not in SCREEN_MODE_KEYS:
                legacy_monitor_off = raw.get("monitor_off", False)
                if isinstance(legacy_monitor_off, str):
                    legacy_monitor_off = legacy_monitor_off.strip().lower() in (
                        "1",
                        "true",
                        "yes",
                        "on",
                    )
                screen_mode = (
                    SCREEN_MODE_MONITOR
                    if legacy_monitor_off
                    else SCREEN_MODE_NONE
                )
                if raw.get("monitor_off") is not None:
                    append_log_line(
                        "旧版配置 monitor_off=%r 已迁移为 screen_mode=%r。"
                        % (raw.get("monitor_off"), screen_mode)
                    )
            self.cfg["screen_mode"] = screen_mode

            # 看门狗时长（分钟）
            self.cfg["screen_watchdog_min"] = max(
                SCREEN_WATCHDOG_MIN_MIN,
                min(
                    SCREEN_WATCHDOG_MIN_MAX,
                    to_int(
                        raw.get("screen_watchdog_min"),
                        SCREEN_WATCHDOG_DEFAULT_MIN,
                    ),
                ),
            )
        except Exception as exc:
            self.config_load_warning = "配置读取失败，已使用默认值"
            write_error_log("读取配置失败：%s" % exc)

    def _collect_config(self):
        def safe_int(text, fallback):
            try:
                return int(str(text).strip())
            except Exception:
                return fallback

        x = safe_int(self.x_var.get(), self.cfg["x"])
        y = safe_int(self.y_var.get(), self.cfg["y"])
        if not -100000 <= x <= 100000:
            x = self.cfg["x"]
        if not -100000 <= y <= 100000:
            y = self.cfg["y"]

        try:
            interval = int(self.interval_entry_var.get().strip())
        except Exception:
            interval = self._last_valid_interval
        interval = max(INTERVAL_MIN, min(INTERVAL_MAX, interval))

        button = self.button_var.get()
        if button not in MOUSE_BUTTONS:
            button = "left"
        click_type = self.click_type_var.get()
        if click_type not in ("single", "double"):
            click_type = "single"

        screen_mode = getattr(self, "screen_mode_var", None)
        screen_mode = screen_mode.get() if screen_mode is not None else ""
        if screen_mode not in SCREEN_MODE_KEYS:
            screen_mode = SCREEN_MODE_NONE

        return {
            "x": x,
            "y": y,
            "interval_ms": interval,
            "button": button,
            "click_type": click_type,
            "capture_delay_ms": self._selected_capture_delay_ms(),
            "screen_mode": screen_mode,
            "screen_watchdog_min": self._selected_watchdog_minutes(),
        }

    def _save_config(self):
        if not hasattr(self, "_config_status_label"):
            return
        data = self._collect_config()
        try:
            tmp_path = CONFIG_PATH.with_name(CONFIG_PATH.name + ".tmp")
            tmp_path.write_text(
                json.dumps(data, ensure_ascii=False, indent=2) + "\n",
                encoding="utf-8",
            )
            os.replace(str(tmp_path), str(CONFIG_PATH))
            if self._hotkey_warning:
                self.config_status_var.set(self._hotkey_warning)
                self._config_status_label.configure(fg=COLOR_AMBER)
            else:
                self.config_status_var.set("配置已保存：config.json")
                self._config_status_label.configure(fg=COLOR_MUTED)
        except Exception as exc:
            self.config_status_var.set("配置保存失败：%s" % exc)
            self._config_status_label.configure(fg=COLOR_RED)

    def _schedule_save(self):
        if self._closing:
            return
        if self._save_job is not None:
            try:
                self.root.after_cancel(self._save_job)
            except Exception:
                pass
        self._save_job = self.root.after(900, self._save_config)

    # ------------------------------------------------------------------
    # 样式
    # ------------------------------------------------------------------
    def _build_styles(self):
        style = ttk.Style(self.root)
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass

        style.configure(
            ".",
            background=COLOR_BG,
            foreground=COLOR_FG,
            font=(FONT_FAMILY, 9),
        )

        style.configure("App.TFrame", background=COLOR_BG)
        style.configure("Card.TFrame", background=COLOR_PANEL)
        style.configure(
            "Title.TLabel",
            background=COLOR_BG,
            foreground=COLOR_FG,
            font=(FONT_FAMILY, 15, "bold"),
        )
        style.configure(
            "Sub.TLabel",
            background=COLOR_BG,
            foreground=COLOR_MUTED,
            font=(FONT_FAMILY, 8),
        )
        style.configure(
            "Count.TLabel",
            background=COLOR_BG,
            foreground=COLOR_ACCENT,
            font=(FONT_FAMILY, 9, "bold"),
        )
        style.configure(
            "Card.TLabel", background=COLOR_PANEL, foreground=COLOR_FG
        )
        style.configure(
            "CardMuted.TLabel",
            background=COLOR_PANEL,
            foreground=COLOR_MUTED,
            font=(FONT_FAMILY, 8),
        )
        style.configure(
            "Rate.TLabel",
            background=COLOR_PANEL,
            foreground=COLOR_GREEN,
            font=(FONT_FAMILY, 9, "bold"),
        )
        style.configure(
            "Card.TLabelframe",
            background=COLOR_PANEL,
            bordercolor=COLOR_BORDER,
            lightcolor=COLOR_BORDER,
            darkcolor=COLOR_BORDER,
            relief="solid",
            borderwidth=1,
        )
        style.configure(
            "Card.TLabelframe.Label",
            background=COLOR_PANEL,
            foreground=COLOR_ACCENT,
            font=(FONT_FAMILY, 9, "bold"),
        )

        style.configure(
            "Dark.TEntry",
            fieldbackground=COLOR_FIELD,
            foreground=COLOR_FG,
            insertcolor=COLOR_FG,
            bordercolor=COLOR_BORDER,
            lightcolor=COLOR_BORDER,
            darkcolor=COLOR_BORDER,
            padding=(self._s(5), self._s(3)),
            relief="flat",
        )
        style.map(
            "Dark.TEntry",
            fieldbackground=[("disabled", COLOR_PANEL_ALT)],
            foreground=[("disabled", COLOR_MUTED)],
            bordercolor=[("focus", COLOR_ACCENT)],
        )

        # 捕获倒计时下拉框（readonly 状态也要保持深色）
        style.configure(
            "Dark.TCombobox",
            fieldbackground=COLOR_FIELD,
            background=COLOR_PANEL_ALT,
            foreground=COLOR_FG,
            arrowcolor=COLOR_FG,
            bordercolor=COLOR_BORDER,
            lightcolor=COLOR_BORDER,
            darkcolor=COLOR_BORDER,
            padding=(self._s(4), self._s(2)),
            relief="flat",
        )
        style.map(
            "Dark.TCombobox",
            fieldbackground=[
                ("readonly", COLOR_FIELD),
                ("disabled", COLOR_PANEL_ALT),
            ],
            foreground=[
                ("readonly", COLOR_FG),
                ("disabled", COLOR_MUTED),
            ],
            selectbackground=[("readonly", COLOR_FIELD)],
            selectforeground=[("readonly", COLOR_FG)],
            arrowcolor=[("disabled", COLOR_MUTED)],
        )
        self.root.option_add("*TCombobox*Listbox.background", COLOR_FIELD)
        self.root.option_add("*TCombobox*Listbox.foreground", COLOR_FG)
        self.root.option_add(
            "*TCombobox*Listbox.selectBackground", COLOR_ACCENT
        )
        self.root.option_add(
            "*TCombobox*Listbox.selectForeground", "#ffffff"
        )

        button_pad = (self._s(10), self._s(7))
        style.configure(
            "Accent.TButton",
            background=COLOR_ACCENT,
            foreground="#ffffff",
            bordercolor=COLOR_ACCENT,
            lightcolor=COLOR_ACCENT,
            darkcolor=COLOR_ACCENT,
            focuscolor=COLOR_ACCENT,
            padding=button_pad,
            font=(FONT_FAMILY, 9, "bold"),
            relief="flat",
        )
        style.map(
            "Accent.TButton",
            background=[
                ("pressed", COLOR_ACCENT_HOVER),
                ("active", COLOR_ACCENT_HOVER),
                ("disabled", "#33415c"),
            ],
            foreground=[("disabled", "#96a1b3")],
        )
        style.configure(
            "Stop.TButton",
            background="#b45309",
            foreground="#ffffff",
            bordercolor="#b45309",
            lightcolor="#b45309",
            darkcolor="#b45309",
            focuscolor="#b45309",
            padding=button_pad,
            font=(FONT_FAMILY, 9, "bold"),
            relief="flat",
        )
        style.map(
            "Stop.TButton",
            background=[
                ("pressed", "#92400e"),
                ("active", "#92400e"),
            ],
        )
        style.configure(
            "Danger.TButton",
            background="#7f1d1d",
            foreground="#ffe4e6",
            bordercolor="#9f2b2b",
            lightcolor="#7f1d1d",
            darkcolor="#7f1d1d",
            focuscolor="#7f1d1d",
            padding=button_pad,
            font=(FONT_FAMILY, 9),
            relief="flat",
        )
        style.map(
            "Danger.TButton",
            background=[
                ("pressed", "#991b1b"),
                ("active", "#991b1b"),
            ],
        )
        style.configure(
            "Ghost.TButton",
            background=COLOR_PANEL_ALT,
            foreground=COLOR_FG,
            bordercolor=COLOR_BORDER,
            lightcolor=COLOR_PANEL_ALT,
            darkcolor=COLOR_PANEL_ALT,
            focuscolor=COLOR_PANEL_ALT,
            padding=(self._s(8), self._s(5)),
            relief="flat",
        )
        style.map(
            "Ghost.TButton",
            background=[
                ("pressed", "#253247"),
                ("active", "#253247"),
                ("disabled", COLOR_PANEL_ALT),
            ],
            foreground=[("disabled", COLOR_MUTED)],
        )

    # ------------------------------------------------------------------
    # 界面
    # ------------------------------------------------------------------
    def _build_ui(self):
        s = self._s
        self.root.configure(bg=COLOR_BG)

        container = tk.Frame(
            self.root,
            bg=COLOR_BG,
            padx=s(14),
            pady=s(11),
        )
        container.pack(fill="both", expand=True)

        # 标题行
        header = tk.Frame(container, bg=COLOR_BG)
        header.pack(fill="x")

        tk.Label(
            header,
            text="连点器",
            bg=COLOR_BG,
            fg=COLOR_FG,
            font=(FONT_FAMILY, 15, "bold"),
        ).pack(side="left")

        tk.Label(
            header,
            text="固定坐标 · 自动点击",
            bg=COLOR_BG,
            fg=COLOR_MUTED,
            font=(FONT_FAMILY, 8),
        ).pack(side="left", padx=(s(8), 0), pady=(s(5), 0))

        self.count_var = tk.StringVar(value="已点击 0 次")
        tk.Label(
            header,
            textvariable=self.count_var,
            bg=COLOR_BG,
            fg=COLOR_ACCENT,
            font=(FONT_FAMILY, 9, "bold"),
        ).pack(side="right", pady=(s(3), 0))

        # 状态卡片
        status_card = tk.Frame(
            container,
            bg=COLOR_PANEL,
            highlightbackground=COLOR_BORDER,
            highlightthickness=1,
        )
        status_card.pack(fill="x", pady=(s(8), s(7)))

        status_inner = tk.Frame(
            status_card, bg=COLOR_PANEL, padx=s(10), pady=s(7)
        )
        status_inner.pack(fill="x")

        self.dot_label = tk.Label(
            status_inner,
            text="●",
            bg=COLOR_PANEL,
            fg=COLOR_MUTED,
            font=(FONT_FAMILY, 9),
        )
        self.dot_label.pack(side="left")

        self.status_label = tk.Label(
            status_inner,
            text="已停止",
            bg=COLOR_PANEL,
            fg=COLOR_FG,
            font=(FONT_FAMILY, 9, "bold"),
        )
        self.status_label.pack(side="left", padx=(s(6), 0))

        self.target_info_var = tk.StringVar(value="目标  X —   Y —")
        tk.Label(
            status_inner,
            textvariable=self.target_info_var,
            bg=COLOR_PANEL,
            fg=COLOR_MUTED,
            font=(FONT_FAMILY, 8),
        ).pack(side="right")

        # 目标坐标
        coord_frame = ttk.LabelFrame(
            container,
            text=" 目标坐标 ",
            style="Card.TLabelframe",
            padding=(s(10), s(4), s(10), s(6)),
        )
        coord_frame.pack(fill="x", pady=(0, s(6)))

        coord_row = ttk.Frame(coord_frame, style="Card.TFrame")
        coord_row.pack(fill="x")

        ttk.Label(
            coord_row, text="X", style="Card.TLabel"
        ).pack(side="left")

        self.x_var = tk.StringVar()
        self.x_entry = ttk.Entry(
            coord_row,
            textvariable=self.x_var,
            width=7,
            justify="center",
            style="Dark.TEntry",
            font=(FONT_FAMILY, 10),
        )
        self.x_entry.pack(side="left", padx=(s(5), s(10)))

        ttk.Label(
            coord_row, text="Y", style="Card.TLabel"
        ).pack(side="left")

        self.y_var = tk.StringVar()
        self.y_entry = ttk.Entry(
            coord_row,
            textvariable=self.y_var,
            width=7,
            justify="center",
            style="Dark.TEntry",
            font=(FONT_FAMILY, 10),
        )
        self.y_entry.pack(side="left", padx=(s(5), s(6)))

        self.capture_btn = ttk.Button(
            coord_row,
            text="捕获坐标",
            style="Ghost.TButton",
            command=self._begin_capture,
        )
        self.capture_btn.pack(side="right")

        # 捕获倒计时下拉框：立即 / 1 / 2 / 3 / 5 秒，默认 3 秒
        capture_row = ttk.Frame(coord_frame, style="Card.TFrame")
        capture_row.pack(fill="x", pady=(s(4), 0))
        ttk.Label(
            capture_row, text="捕获倒计时", style="Card.TLabel"
        ).pack(side="left")
        self.capture_delay_var = tk.StringVar(
            value=CAPTURE_DELAY_LABEL_BY_MS[self.cfg["capture_delay_ms"]]
        )
        self.capture_delay_box = ttk.Combobox(
            capture_row,
            textvariable=self.capture_delay_var,
            values=CAPTURE_DELAY_LABELS,
            state="readonly",
            width=6,
            style="Dark.TCombobox",
            font=(FONT_FAMILY, 9),
        )
        self.capture_delay_box.pack(side="left", padx=(s(5), s(6)))
        self.capture_delay_box.bind(
            "<<ComboboxSelected>>", self._on_capture_delay_changed
        )
        ttk.Label(
            capture_row,
            text="（F2 立即捕获 · F3 按倒计时捕获）",
            style="CardMuted.TLabel",
        ).pack(side="left")

        self.hint_var = tk.StringVar(value=DEFAULT_HINT)
        tk.Label(
            coord_frame,
            textvariable=self.hint_var,
            bg=COLOR_PANEL,
            fg=COLOR_MUTED,
            font=(FONT_FAMILY, 8),
            justify="left",
            anchor="w",
            wraplength=s(392),
        ).pack(fill="x", pady=(s(4), 0))

        # 点击间隔
        timing_frame = ttk.LabelFrame(
            container,
            text=" 点击间隔 ",
            style="Card.TLabelframe",
            padding=(s(10), s(4), s(10), s(6)),
        )
        timing_frame.pack(fill="x", pady=(0, s(6)))

        timing_row = ttk.Frame(timing_frame, style="Card.TFrame")
        timing_row.pack(fill="x")

        ttk.Label(
            timing_row, text="间隔", style="Card.TLabel"
        ).pack(side="left")

        self.interval_entry_var = tk.StringVar()
        self.interval_entry = ttk.Entry(
            timing_row,
            textvariable=self.interval_entry_var,
            width=6,
            justify="center",
            style="Dark.TEntry",
            font=(FONT_FAMILY, 10),
        )
        self.interval_entry.pack(side="left", padx=(s(5), s(4)))
        self.interval_entry.bind("<Return>", self._on_interval_commit)
        self.interval_entry.bind("<FocusOut>", self._on_interval_commit)

        ttk.Label(
            timing_row, text="ms", style="Card.TLabel"
        ).pack(side="left")

        self.rate_var = tk.StringVar(value="约 10.0 次/秒")
        ttk.Label(
            timing_row, textvariable=self.rate_var, style="Rate.TLabel"
        ).pack(side="right")

        self.interval_slider = tk.Canvas(
            timing_frame,
            height=s(22),
            bg=COLOR_PANEL,
            highlightthickness=0,
            bd=0,
            takefocus=1,
            cursor="hand2",
        )
        self.interval_slider.pack(fill="x", pady=(s(4), 0))
        self.interval_slider.bind("<Configure>", self._on_slider_configure)
        self.interval_slider.bind("<Button-1>", self._on_slider_click)
        self.interval_slider.bind("<B1-Motion>", self._on_slider_drag)
        self.interval_slider.bind("<ButtonRelease-1>", self._on_slider_release)
        self.interval_slider.bind("<Left>", self._on_slider_key)
        self.interval_slider.bind("<Right>", self._on_slider_key)
        self.interval_slider.bind("<Home>", self._on_slider_key)
        self.interval_slider.bind("<End>", self._on_slider_key)

        range_row = ttk.Frame(timing_frame, style="Card.TFrame")
        range_row.pack(fill="x")
        ttk.Label(
            range_row, text="1 ms · 最快", style="CardMuted.TLabel"
        ).pack(side="left")
        ttk.Label(
            range_row, text="5000 ms · 最慢（对数刻度）", style="CardMuted.TLabel"
        ).pack(side="right")

        # 常用间隔快捷按钮
        quick_row = ttk.Frame(timing_frame, style="Card.TFrame")
        quick_row.pack(fill="x", pady=(s(4), 0))
        ttk.Label(
            quick_row, text="快捷间隔", style="CardMuted.TLabel"
        ).pack(side="left")
        self.quick_buttons = []
        for quick_value in (1, 5, 10, 100):
            quick_btn = ttk.Button(
                quick_row,
                text="%d ms" % quick_value,
                style="Ghost.TButton",
                width=6,
                command=lambda value=quick_value: self._apply_quick_interval(
                    value
                ),
            )
            quick_btn.pack(side="left", padx=(s(5), 0))
            self.quick_buttons.append(quick_btn)

        # 点击选项
        option_frame = ttk.LabelFrame(
            container,
            text=" 点击选项 ",
            style="Card.TLabelframe",
            padding=(s(10), s(4), s(10), s(4)),
        )
        option_frame.pack(fill="x", pady=(0, s(6)))

        self.button_var = tk.StringVar(value=self.cfg["button"])
        row_btn = ttk.Frame(option_frame, style="Card.TFrame")
        row_btn.pack(fill="x")
        ttk.Label(
            row_btn, text="鼠标按键", style="Card.TLabel"
        ).pack(side="left")
        self.button_radios = []
        for key in ("left", "right", "middle"):
            radio = tk.Radiobutton(
                row_btn,
                text=MOUSE_BUTTONS[key]["label"],
                value=key,
                variable=self.button_var,
                command=self._on_option_changed,
                bg=COLOR_PANEL,
                fg=COLOR_FG,
                activebackground=COLOR_PANEL,
                activeforeground=COLOR_FG,
                selectcolor=COLOR_FIELD,
                disabledforeground=COLOR_MUTED,
                highlightthickness=0,
                bd=0,
                font=(FONT_FAMILY, 9),
                cursor="hand2",
            )
            radio.pack(side="left", padx=(s(8), 0))
            self.button_radios.append(radio)

        self.click_type_var = tk.StringVar(value=self.cfg["click_type"])
        row_type = ttk.Frame(option_frame, style="Card.TFrame")
        row_type.pack(fill="x", pady=(s(2), 0))
        ttk.Label(
            row_type, text="点击方式", style="Card.TLabel"
        ).pack(side="left")
        self.click_type_radios = []
        for value, label in (("single", "单击"), ("double", "双击")):
            radio = tk.Radiobutton(
                row_type,
                text=label,
                value=value,
                variable=self.click_type_var,
                command=self._on_option_changed,
                bg=COLOR_PANEL,
                fg=COLOR_FG,
                activebackground=COLOR_PANEL,
                activeforeground=COLOR_FG,
                selectcolor=COLOR_FIELD,
                disabledforeground=COLOR_MUTED,
                highlightthickness=0,
                bd=0,
                font=(FONT_FAMILY, 9),
                cursor="hand2",
            )
            radio.pack(side="left", padx=(s(8), 0))
            self.click_type_radios.append(radio)

        # 防烧屏：黑屏模式三选一（默认“不清屏”，最安全）
        screen_frame = ttk.LabelFrame(
            container,
            text=" 防烧屏（黑屏模式） ",
            style="Card.TLabelframe",
            padding=(s(10), s(4), s(10), s(4)),
        )
        screen_frame.pack(fill="x", pady=(0, s(6)))

        self.screen_mode_var = tk.StringVar(value=self.cfg["screen_mode"])
        self.screen_mode_radios = []
        self.screen_mode_radio_by_value = {}
        for mode_key, mode_label in SCREEN_MODE_CHOICES:
            radio = tk.Radiobutton(
                screen_frame,
                text=mode_label,
                value=mode_key,
                variable=self.screen_mode_var,
                command=self._on_screen_mode_changed,
                bg=COLOR_PANEL,
                fg=COLOR_FG,
                activebackground=COLOR_PANEL,
                activeforeground=COLOR_FG,
                selectcolor=COLOR_FIELD,
                disabledforeground=COLOR_MUTED,
                highlightthickness=0,
                bd=0,
                anchor="w",
                font=(FONT_FAMILY, 9),
                cursor="hand2",
            )
            radio.pack(anchor="w")
            self.screen_mode_radios.append(radio)
            self.screen_mode_radio_by_value[mode_key] = radio

        self.screen_note_holder = tk.Frame(screen_frame, bg=COLOR_PANEL)
        self.screen_note_holder.pack(fill="x")
        self.screen_note_var = tk.StringVar(value="")
        self.screen_note_label = tk.Label(
            self.screen_note_holder,
            textvariable=self.screen_note_var,
            bg=COLOR_PANEL,
            fg=COLOR_RED,
            font=(FONT_FAMILY, 8),
            justify="left",
            anchor="w",
            wraplength=s(392),
        )

        watchdog_row = ttk.Frame(screen_frame, style="Card.TFrame")
        watchdog_row.pack(fill="x", pady=(s(2), 0))
        ttk.Label(
            watchdog_row, text="黑屏最长", style="Card.TLabel"
        ).pack(side="left")
        self.watchdog_var = tk.StringVar(
            value=str(self.cfg["screen_watchdog_min"])
        )
        self.watchdog_spin = tk.Spinbox(
            watchdog_row,
            from_=SCREEN_WATCHDOG_MIN_MIN,
            to=SCREEN_WATCHDOG_MIN_MAX,
            textvariable=self.watchdog_var,
            width=4,
            justify="center",
            bg=COLOR_FIELD,
            fg=COLOR_FG,
            insertbackground=COLOR_FG,
            buttonbackground=COLOR_PANEL_ALT,
            relief="flat",
            bd=0,
            highlightthickness=1,
            highlightbackground=COLOR_BORDER,
            highlightcolor=COLOR_ACCENT,
            font=(FONT_FAMILY, 9),
            command=self._on_option_changed,
            repeatdelay=300,
            repeatinterval=80,
        )
        self.watchdog_spin.pack(side="left", padx=(s(5), s(4)))
        self.watchdog_spin.bind("<FocusOut>", lambda event: self._on_option_changed())
        self.watchdog_spin.bind("<Return>", lambda event: self._on_option_changed())
        ttk.Label(
            watchdog_row,
            text="分钟（到时自动唤醒并停止点击）",
            style="CardMuted.TLabel",
        ).pack(side="left")

        ttk.Label(
            screen_frame,
            text="黑屏模式会把实际点击间隔下限提到 10 ms，防止 1 ms 连点拖慢界面。",
            style="CardMuted.TLabel",
        ).pack(fill="x", pady=(s(3), 0))

        # 操作按钮
        actions = tk.Frame(container, bg=COLOR_BG)
        actions.pack(fill="x", pady=(s(2), s(6)))

        self.start_btn = ttk.Button(
            actions,
            text="开始点击 (F6)",
            style="Accent.TButton",
            command=self._toggle_clicking,
        )
        self.start_btn.pack(side="left", fill="x", expand=True)

        self.emergency_btn = ttk.Button(
            actions,
            text="紧急停止 (F7)",
            style="Danger.TButton",
            command=self._emergency_stop,
            width=13,
        )
        self.emergency_btn.pack(side="left", padx=(s(8), 0))

        # 使用说明
        help_card = tk.Frame(
            container,
            bg=COLOR_PANEL_ALT,
            highlightbackground=COLOR_BORDER,
            highlightthickness=1,
        )
        help_card.pack(fill="x")

        help_text = (
            "1. 鼠标移到目标位置 → 点「捕获坐标」按所选倒计时记录；"
            "F2 立即捕获，F3 按倒计时捕获。\n"
            "2. 设置间隔和选项 → 点「开始点击」或按 F6；再按 F6 停止，"
            "F7 紧急停止，连按 3 次 ESC 也可紧急停止。\n"
            "3. 防烧屏黑屏默认“不清屏”；“全屏黑窗”为纯软件黑屏、最安全。\n"
            "4. 黑屏模式下间隔自动限速 10 ms；黑屏超过设定分钟数会自动唤醒并停止。\n"
            "5. 游戏/管理员窗口如无效：右键「启动连点器.bat」以管理员身份运行。"
        )
        tk.Label(
            help_card,
            text=help_text,
            bg=COLOR_PANEL_ALT,
            fg="#aab7c9",
            font=(FONT_FAMILY, 8),
            justify="left",
            anchor="w",
            wraplength=s(398),
            padx=s(9),
            pady=s(6),
        ).pack(fill="x")

        # 配置状态
        self.config_status_var = tk.StringVar(
            value=(
                self.config_load_warning
                if self.config_load_warning
                else "配置自动保存到程序目录 config.json"
            )
        )
        self._config_status_label = tk.Label(
            container,
            textvariable=self.config_status_var,
            bg=COLOR_BG,
            fg=COLOR_RED if self.config_load_warning else COLOR_MUTED,
            font=(FONT_FAMILY, 8),
            anchor="e",
        )
        self._config_status_label.pack(fill="x", pady=(s(4), 0))

        # 变量联动
        self.x_var.trace_add("write", self._on_xy_changed)
        self.y_var.trace_add("write", self._on_xy_changed)
        self.interval_entry_var.trace_add(
            "write", self._on_interval_text_changed
        )

        self._ttk_controls = [
            self.x_entry,
            self.y_entry,
            self.capture_btn,
            self.interval_entry,
        ] + self.quick_buttons
        self._tk_controls = (
            self.button_radios
            + self.click_type_radios
            + self.screen_mode_radios
            + [self.watchdog_spin]
        )

        # 根据实际内容确定窗口大小
        self.root.update_idletasks()
        base_w = self._s(430)
        base_h = self._s(560)
        width = max(base_w, self.root.winfo_reqwidth())
        height = max(base_h, self.root.winfo_reqheight())
        screen_w = self.root.winfo_screenwidth()
        screen_h = self.root.winfo_screenheight()
        # 窗口高度不能超过屏幕（小屏 / 高缩放时留出任务栏空间）
        height = min(height, max(self._s(400), screen_h - self._s(60)))
        pos_x = max(0, (screen_w - width) // 2)
        pos_y = max(0, (screen_h - height) // 2)
        self.root.geometry("%dx%d+%d+%d" % (width, height, pos_x, pos_y))

    def _apply_initial_values(self):
        self.x_var.set(str(self.cfg["x"]))
        self.y_var.set(str(self.cfg["y"]))
        self._last_valid_interval = self.cfg["interval_ms"]
        self._slider_value = self.cfg["interval_ms"]
        self.interval_entry_var.set(str(self.cfg["interval_ms"]))
        self._update_rate_label(self.cfg["interval_ms"])
        self.capture_delay_var.set(
            CAPTURE_DELAY_LABEL_BY_MS[self.cfg["capture_delay_ms"]]
        )
        self.screen_mode_var.set(self.cfg["screen_mode"])
        self.watchdog_var.set(str(self.cfg["screen_watchdog_min"]))
        self._update_screen_mode_note()
        self._on_xy_changed()
        self._set_status("已停止", COLOR_MUTED)
        self.root.after(30, self._draw_slider)

    # ------------------------------------------------------------------
    # 间隔输入 / 滑块联动
    # ------------------------------------------------------------------
    def _set_slider_value(self, value, update_entry=True):
        value = max(INTERVAL_MIN, min(INTERVAL_MAX, int(value)))
        self._slider_value = value
        self._last_valid_interval = value
        if update_entry and self.interval_entry_var.get() != str(value):
            self._syncing_interval = True
            self.interval_entry_var.set(str(value))
            self._syncing_interval = False
        self._update_rate_label(value)
        self._draw_slider()

    def _draw_slider(self):
        if not hasattr(self, "interval_slider"):
            return
        canvas = self.interval_slider
        width = canvas.winfo_width()
        height = canvas.winfo_height()
        if width <= 1:
            width = self._s(390)
        if height <= 1:
            height = self._s(22)

        pad = self._s(9)
        y = height // 2
        usable = max(1, width - pad * 2)
        # 对数刻度：1 ms 在左端，5000 ms 在右端，低间隔区间被拉开
        ratio = interval_to_slider_ratio(self._slider_value)
        knob_x = pad + ratio * usable
        accent = COLOR_ACCENT if self._inputs_enabled else COLOR_MUTED

        canvas.delete("all")
        canvas.create_line(
            pad,
            y,
            width - pad,
            y,
            fill=COLOR_FIELD,
            width=self._s(6),
            capstyle="round",
        )
        # 在 1 / 5 / 10 / 50 / 100 ms 处画小刻度，方便对准
        for tick_value in (1, 5, 10, 50, 100):
            tick_x = pad + interval_to_slider_ratio(tick_value) * usable
            canvas.create_line(
                tick_x,
                y - self._s(6),
                tick_x,
                y + self._s(6),
                fill=COLOR_BORDER,
                width=1,
            )
        canvas.create_line(
            pad,
            y,
            knob_x,
            y,
            fill=accent,
            width=self._s(6),
            capstyle="round",
        )
        radius = self._s(7)
        canvas.create_oval(
            knob_x - radius,
            y - radius,
            knob_x + radius,
            y + radius,
            fill=accent,
            outline=COLOR_PANEL,
            width=self._s(2),
        )

    def _on_slider_configure(self, event):
        self._draw_slider()

    def _slider_x_to_value(self, x):
        canvas = self.interval_slider
        width = canvas.winfo_width()
        if width <= 1:
            width = self._s(390)
        pad = self._s(9)
        usable = max(1, width - pad * 2)
        ratio = min(1.0, max(0.0, (float(x) - pad) / usable))
        return slider_ratio_to_interval(ratio)

    def _apply_slider_value(self, value):
        if not self._inputs_enabled:
            return
        self._set_slider_value(value, update_entry=True)

    def _apply_quick_interval(self, value):
        """快捷按钮：1 / 5 / 10 / 100 ms 直接设值。"""
        if not self._inputs_enabled:
            return
        self._set_slider_value(value, update_entry=True)
        self._schedule_save()

    def _on_slider_click(self, event):
        self.interval_slider.focus_set()
        self._apply_slider_value(self._slider_x_to_value(event.x))
        return "break"

    def _on_slider_drag(self, event):
        self._apply_slider_value(self._slider_x_to_value(event.x))
        return "break"

    def _on_slider_release(self, event):
        self._apply_slider_value(self._slider_x_to_value(event.x))
        self._schedule_save()
        return "break"

    def _on_slider_key(self, event):
        if not self._inputs_enabled:
            return "break"
        value = self._slider_value
        if event.keysym == "Left":
            # 对数刻度下用乘法步进，1 ms 附近不会一下跳到十几毫秒
            value = min(value - 1, int(round(value / 1.25)))
        elif event.keysym == "Right":
            value = max(value + 1, int(round(value * 1.25)))
        elif event.keysym == "Home":
            value = INTERVAL_MIN
        elif event.keysym == "End":
            value = INTERVAL_MAX
        self._set_slider_value(value, update_entry=True)
        self._schedule_save()
        return "break"

    def _on_interval_text_changed(self, *args):
        if self._syncing_interval:
            return
        text = self.interval_entry_var.get().strip()
        if text.isdigit():
            value = int(text)
            if INTERVAL_MIN <= value <= INTERVAL_MAX:
                self._slider_value = value
                self._last_valid_interval = value
                self._update_rate_label(value)
                self._draw_slider()
                return
            self.rate_var.set("超出范围 1–5000 ms")
            return
        if text == "":
            self.rate_var.set("请输入间隔")
        else:
            self.rate_var.set("请输入整数 ms")

    def _commit_interval(self, show_error=False):
        """校验并规范化间隔输入，返回整数毫秒；无效且要求提示时返回 None。"""
        text = self.interval_entry_var.get().strip()
        try:
            value = int(text)
        except ValueError:
            if show_error:
                messagebox.showwarning(
                    "间隔无效",
                    "请输入 1 到 5000 之间的整数（单位：毫秒）。",
                    parent=self.root,
                )
                self.interval_entry.focus_set()
                return None
            value = self._last_valid_interval

        if not INTERVAL_MIN <= value <= INTERVAL_MAX:
            if show_error:
                messagebox.showwarning(
                    "间隔无效",
                    "点击间隔必须在 1 到 5000 毫秒之间。",
                    parent=self.root,
                )
                self.interval_entry.focus_set()
                return None
            value = max(INTERVAL_MIN, min(INTERVAL_MAX, value))

        self._set_slider_value(value, update_entry=True)
        return value

    def _on_interval_commit(self, event=None):
        self._commit_interval(show_error=False)
        self._schedule_save()
        return "break" if event is not None else None

    def _update_rate_label(self, interval):
        self.rate_var.set(interval_to_rate_text(interval))

    # ------------------------------------------------------------------
    # 坐标与捕获
    # ------------------------------------------------------------------
    def _on_xy_changed(self, *args):
        x_text = self.x_var.get().strip()
        y_text = self.y_var.get().strip()
        try:
            x = int(x_text)
            y = int(y_text)
            self.target_info_var.set("目标  X %d   Y %d" % (x, y))
        except ValueError:
            self.target_info_var.set("目标  X %s   Y %s" % (x_text or "—", y_text or "—"))
        self._schedule_save()

    def _set_xy_entry_state(self, enabled):
        state = ["!disabled"] if enabled else ["disabled"]
        self.x_entry.state(state)
        self.y_entry.state(state)

    def _on_capture_delay_changed(self, event=None):
        self._schedule_save()

    def _selected_capture_delay_ms(self):
        label = getattr(self, "capture_delay_var", None)
        label = label.get() if label is not None else ""
        return CAPTURE_DELAY_MS_BY_LABEL.get(label, CAPTURE_DELAY_DEFAULT_MS)

    def _begin_capture(self):
        """「捕获坐标」按钮：按所选倒计时抓取鼠标位置。"""
        self._capture_with_countdown()

    def _capture_with_countdown(self):
        """按下拉框选择的倒计时捕获；倒计时期间只跟随鼠标，不关屏、不点击。"""
        if self._running:
            self.hint_var.set("运行中不能捕获坐标，请先按 F6 停止。")
            return

        # 已在倒计时中再按一次（按钮 / F3）= 重新计时
        if self._capture_deadline is not None:
            self.capture_btn.configure(text="捕获坐标")
            self._capture_deadline = None

        delay_ms = self._selected_capture_delay_ms()
        if delay_ms <= 0:
            self._finish_capture(source="立即")
            return

        pos = get_cursor_pos()
        if pos is None:
            self.hint_var.set("无法读取鼠标坐标，请重试。")
            return

        self.x_var.set(str(pos[0]))
        self.y_var.set(str(pos[1]))
        self._capture_countdown_total = delay_ms / 1000.0
        self._capture_deadline = (
            time.monotonic() + self._capture_countdown_total
        )
        self._last_capture_ui = 0.0
        self._set_xy_entry_state(False)
        self.capture_btn.configure(
            text="捕获中 %.0fs" % self._capture_countdown_total
        )
        self.hint_var.set(
            "正在跟随鼠标，还有 %.1f 秒…（F2 立即捕获，F3 重新计时）"
            % self._capture_countdown_total
        )

    def _poll_capture(self):
        if self._capture_deadline is None:
            return

        now = time.monotonic()
        if now - self._last_capture_ui >= 0.04:
            self._last_capture_ui = now
            pos = get_cursor_pos()
            if pos is not None:
                self.x_var.set(str(pos[0]))
                self.y_var.set(str(pos[1]))

        remaining = self._capture_deadline - now
        if remaining <= 0:
            self._finish_capture(source="倒计时结束，")
            return
        self.capture_btn.configure(text="捕获中 %.1fs" % remaining)
        self.hint_var.set(
            "正在跟随鼠标，还有 %.1f 秒…（F2 立即捕获，F3 重新计时）"
            % remaining
        )

    def _finish_capture(self, source="F2"):
        self._capture_deadline = None
        self._capture_countdown_total = 0.0
        self.capture_btn.configure(text="捕获坐标")
        self._set_xy_entry_state(True)

        pos = get_cursor_pos()
        if pos is not None:
            self.x_var.set(str(pos[0]))
            self.y_var.set(str(pos[1]))
            self.hint_var.set(
                "%s已捕获坐标：X=%d, Y=%d。"
                % (source, pos[0], pos[1])
            )
        else:
            self.hint_var.set("无法读取鼠标坐标，请重试。")
        self._schedule_save()

    def _capture_immediately(self):
        """F2：不等待，立即记录鼠标当前位置。"""
        if self._running:
            self.hint_var.set("运行中不能捕获坐标，请先按 F6 停止。")
            return
        self._finish_capture(source="F2 ")

    # ------------------------------------------------------------------
    # 运行控制
    # ------------------------------------------------------------------
    def _parse_coordinate(self, var, name):
        text = var.get().strip()
        try:
            value = int(text)
        except ValueError:
            messagebox.showwarning(
                "输入有误",
                "%s 坐标必须是整数（可输入负数，用于左侧/上侧副屏）。" % name,
                parent=self.root,
            )
            return None
        if not -100000 <= value <= 100000:
            messagebox.showwarning(
                "输入有误",
                "%s 坐标超出合理范围（-100000 ~ 100000）。" % name,
                parent=self.root,
            )
            return None
        return value

    def _selected_screen_mode(self):
        var = getattr(self, "screen_mode_var", None)
        mode = var.get() if var is not None else SCREEN_MODE_NONE
        return mode if mode in SCREEN_MODE_KEYS else SCREEN_MODE_NONE

    def _selected_watchdog_minutes(self):
        var = getattr(self, "watchdog_var", None)
        try:
            value = (
                int(str(var.get()).strip())
                if var is not None
                else SCREEN_WATCHDOG_DEFAULT_MIN
            )
        except Exception:
            value = SCREEN_WATCHDOG_DEFAULT_MIN
        return max(SCREEN_WATCHDOG_MIN_MIN, min(SCREEN_WATCHDOG_MIN_MAX, value))

    def _on_screen_mode_changed(self):
        self._update_screen_mode_note()
        self._on_option_changed()

    def _update_screen_mode_note(self):
        """根据所选黑屏模式更新界面上的安全提示。"""
        if not hasattr(self, "screen_note_label"):
            return
        mode = self._selected_screen_mode()
        if mode == SCREEN_MODE_MONITOR:
            text = (
                "⚠ 已选“关闭显示器”：屏幕断电后无法继续点击，开始时会自动改用“全屏黑窗”（同样全黑、不发光，但能继续点）。"
                "看门狗和退出自动唤醒，但仍建议优先用“全屏黑窗”。"
            )
            color = COLOR_RED
        elif mode == SCREEN_MODE_BLACK:
            text = (
                "全屏黑窗是纯软件窗口，不调用系统关屏；"
                "按 F7 或连按 3 次 ESC 立即退出。"
            )
            color = COLOR_MUTED
        else:
            text = ""
            color = COLOR_MUTED
        self.screen_note_var.set(text)
        self.screen_note_label.configure(fg=color)
        if text:
            self.screen_note_label.pack(fill="x")
        else:
            self.screen_note_label.pack_forget()

    def _start_clicking(self):
        if self._running:
            return

        # 捕获倒计时期间不开始点击：先取消倒计时，提示用户重新开始
        if self._capture_deadline is not None:
            self._finish_capture(source="已取消倒计时，")
            self.hint_var.set("已取消坐标倒计时，请再按 F6 / 点「开始点击」。")
            return

        x = self._parse_coordinate(self.x_var, "X")
        if x is None:
            return
        y = self._parse_coordinate(self.y_var, "Y")
        if y is None:
            return

        interval = self._commit_interval(show_error=True)
        if interval is None:
            return
        interval = int(interval)

        button = self.button_var.get()
        if button not in MOUSE_BUTTONS:
            button = "left"
        click_type = self.click_type_var.get()
        if click_type not in ("single", "double"):
            click_type = "single"

        screen_mode = self._selected_screen_mode()

        # “关闭显示器”在 1.1.1 起改为自动降级：
        # 实测（Windows 11 + 独显）显示器断电后 SetCursorPos 必然失败，
        # 连点会在 7 次左右中断并报“无法把鼠标移动到目标坐标”，
        # 也就是“关屏”和“连点”物理上不共存。
        # 与其报错停摆，不如自动改用“全屏黑窗”继续点，最终效果一致且不中断。
        if screen_mode == SCREEN_MODE_MONITOR:
            if not self._monitor_warned:
                messagebox.showinfo(
                    "已自动改用“全屏黑窗”",
                    "“关闭显示器”无法与连点同时使用：屏幕断电后 Windows 会\n"
                    "拒绝该程序移动鼠标，实测连点几次就会中断。\n\n"
                    "为保证继续点击，本次已自动切换为“全屏黑窗”模式：\n"
                    "屏幕变全黑（不发光、防烧屏），但点击照常进行。\n\n"
                    "停止方式不变：F7，或连按 3 次 ESC。",
                    parent=self.root,
                )
                self._monitor_warned = True
            screen_mode = SCREEN_MODE_BLACK
            try:
                if getattr(self, "screen_mode_var", None) is not None:
                    self.screen_mode_var.set(SCREEN_MODE_BLACK)
                self._update_screen_mode_note()
            except Exception:
                pass

        # 黑屏模式下强制把实际点击间隔下限提到 10 ms，避免 1 ms 连点拖垮界面
        effective_interval = int(interval)
        floor_applied = False
        if (
            screen_mode != SCREEN_MODE_NONE
            and effective_interval < BLACK_SCREEN_MIN_INTERVAL_MS
        ):
            effective_interval = BLACK_SCREEN_MIN_INTERVAL_MS
            floor_applied = True

        if self._worker is not None and self._worker.is_alive():
            self._worker.join(timeout=0.3)

        with self._state_lock:
            self._click_count = 0
            self._worker_error = None
        self._last_count_shown = -1
        self._refresh_count(force=True)

        self._save_config()

        # 清掉上一轮可能残留的黑窗 / 关屏状态，再进入本轮
        self._deactivate_screen_protection(wake=True)

        stop_event = threading.Event()
        self._stop_event = stop_event
        self._running = True
        self._screen_mode_running = screen_mode
        self._screen_active = False
        self._watchdog_seconds = self._selected_watchdog_minutes() * 60.0
        self._monitor_off_active = screen_mode == SCREEN_MODE_MONITOR
        self._monitor_dimmed = False
        self._dim_hint_shown = False
        self._last_monitor_check = 0.0
        self._hard_stop_reason = ""

        self._set_status("运行中", COLOR_GREEN)
        self.start_btn.configure(
            text="停止点击 (F6)", style="Stop.TButton"
        )
        self._set_controls_enabled(False)

        if floor_applied:
            self.hint_var.set(
                "黑屏模式下已自动限速到 10 ms 以防卡顿。"
                "按 F6 停止，F7 紧急停止。"
            )
        elif screen_mode == SCREEN_MODE_MONITOR:
            self.hint_var.set(
                "正在自动点击… 马上关闭显示器：按 F7 或连按 3 次 ESC 可立即恢复。"
            )
        elif screen_mode == SCREEN_MODE_BLACK:
            self.hint_var.set(
                "正在自动点击… 马上进入全屏黑窗：按 F7 或连按 3 次 ESC 可立即退出。"
            )
        else:
            self.hint_var.set("正在自动点击… 按 F6 停止，F7 紧急停止。")

        first_click_event = threading.Event()
        self._first_click_event = first_click_event
        cfg = {
            "x": x,
            "y": y,
            "interval_s": effective_interval / 1000.0,
            "button": button,
            "double_click": click_type == "double",
            "screen_mode": screen_mode,
            "first_click_event": first_click_event,
        }
        self._worker = threading.Thread(
            target=self._click_loop,
            args=(cfg, stop_event),
            name="auto-clicker-worker",
            daemon=True,
        )
        self._worker.start()

        # 黑屏（黑窗 / 关屏）交给独立守护线程：等点击线程确实发出第一下点击后
        # 再进入黑屏，然后运行看门狗；点击没真正开始就一直保持亮屏。
        if screen_mode != SCREEN_MODE_NONE:
            self._screen_guard_thread = threading.Thread(
                target=self._screen_guard_loop,
                args=(screen_mode, stop_event),
                name="screen-guard",
                daemon=True,
            )
            self._screen_guard_thread.start()

    def _screen_guard_loop(self, screen_mode, stop_event):
        """等第一次点击成功后再进入黑屏；黑屏期间负责看门狗。"""
        first_click_event = self._first_click_event
        if first_click_event is not None and not first_click_event.wait(3.0):
            return  # 点击线程没真正发出点击：保持亮屏
        if stop_event.is_set() or self._closing:
            return
        if self._worker is None or not self._worker.is_alive():
            return

        if screen_mode == SCREEN_MODE_MONITOR:
            if not set_monitor_power(False):
                self._ui_actions.put(
                    (
                        "notify",
                        "关闭显示器失败（系统不支持或被拦截），本次保持亮屏。",
                    )
                )
                return
            # 关屏瞬间用户可能刚好按了停止/别的线程已结束本轮：立刻补唤醒，
            # 绝不留下一块没人负责的黑屏。
            if (
                stop_event.is_set()
                or self._closing
                or self._screen_mode_running != SCREEN_MODE_MONITOR
                or not self._running
            ):
                self._monitor_dimmed = False
                self._screen_active = False
                wake_monitor()
                return
            self._monitor_dimmed = True
            self._screen_active = True
            append_log_line("已关闭显示器（进阶模式）。")
        elif screen_mode == SCREEN_MODE_BLACK:
            # Tk 控件只能在主线程创建：这里入队，并等主线程确认黑窗已生效
            self._ui_actions.put(("show_black_window",))
            deadline = time.monotonic() + 2.0
            while time.monotonic() < deadline:
                if stop_event.is_set() or self._closing:
                    return
                if self._screen_active:
                    break
                time.sleep(0.02)
            if not self._screen_active:
                self._ui_actions.put(
                    (
                        "notify",
                        "全屏黑窗创建失败，本次保持亮屏，点击继续。",
                    )
                )
                return

        # 看门狗：黑屏超过设定分钟数仍没停止 → 自动唤醒 + 停止点击
        if self._watchdog_seconds > 0:
            if stop_event.wait(self._watchdog_seconds):
                return
            if stop_event.is_set() or self._closing:
                return
            if not self._screen_active:
                return  # 用户已手动恢复屏幕
            append_log_line(
                "看门狗触发：黑屏已超过 %d 分钟，自动唤醒并停止点击。"
                % self._selected_watchdog_minutes()
            )
            self._hard_stop_from_thread("看门狗")

    def _show_black_window(self):
        """主线程创建无边框、置顶、全屏的纯黑 Toplevel（纯用户态，不关屏）。"""
        if self._closing:
            return
        # 如果已经停止 / 切换了模式，忽略排队中的旧任务，绝不在停止后再黑屏
        if (
            not self._running
            or self._screen_mode_running != SCREEN_MODE_BLACK
        ):
            self._screen_active = False
            return
        if self._black_win is not None:
            self._screen_active = True
            return
        win = None
        try:
            rect_x, rect_y, rect_w, rect_h = get_virtual_screen_rect()
            win = tk.Toplevel(self.root)
            win.withdraw()
            win.overrideredirect(True)
            win.configure(bg="#000000")
            win.attributes("-topmost", True)
            win.geometry(
                format_geometry(rect_w, rect_h, rect_x, rect_y)
            )
            win.update_idletasks()

            child_hwnd = int(win.winfo_id())
            root_hwnd = int(user32.GetAncestor(child_hwnd, GA_ROOT) or 0)
            # WS_EX_LAYERED + WS_EX_TRANSPARENT：黑窗看得见，但鼠标事件穿透，
            # 点击仍然落到下面的目标窗口，不会挡住连点。
            extra = WS_EX_LAYERED | WS_EX_TRANSPARENT | WS_EX_TOOLWINDOW
            set_window_exstyle(child_hwnd, extra)
            try:
                user32.SetLayeredWindowAttributes(
                    child_hwnd, 0, 255, LWA_ALPHA
                )
            except Exception:
                write_error_log("设置黑窗透明度失败")
            if root_hwnd:
                set_window_exstyle(root_hwnd, extra)
                try:
                    user32.SetLayeredWindowAttributes(
                        root_hwnd, 0, 255, LWA_ALPHA
                    )
                except Exception:
                    pass

            # 前 2.5 秒显示一行很暗的提示，之后隐藏，避免长期静态像素
            hint = tk.Label(
                win,
                text="防烧屏黑屏中 · 按 F7 或连按 3 次 ESC 立即停止并恢复",
                bg="#000000",
                fg="#242424",
                font=(FONT_FAMILY, 10),
            )
            hint.pack(side="bottom", pady=self._s(28))
            win.after(2500, lambda widget=hint: safe_destroy_widget(widget))
            win.bind(
                "<Button-1>",
                lambda event: self._on_black_window_click(),
            )
            # 万一鼠标穿透失效，点到提示文字也当作紧急停止，不会“点不动”
            hint.bind(
                "<Button-1>",
                lambda event: self._on_black_window_click(),
            )
            win.deiconify()
            win.lift()
            win.update_idletasks()

            # deiconify 后 Tk 可能重置样式，再补一次
            set_window_exstyle(child_hwnd, extra)
            try:
                user32.SetWindowPos(
                    root_hwnd or child_hwnd,
                    wintypes.HWND(-1),  # HWND_TOPMOST
                    0,
                    0,
                    0,
                    0,
                    0x0001 | 0x0002 | 0x0010,  # NOSIZE|NOMOVE|NOACTIVATE
                )
            except Exception:
                pass

            # 验证“鼠标穿透”生效：目标点命中的窗口不应该是黑窗，否则点击会被黑窗吃掉
            if self._black_window_blocks_clicks(child_hwnd, root_hwnd):
                write_error_log("全屏黑窗未能穿透鼠标，已自动放弃黑窗")
                safe_destroy_widget(win)
                self._screen_active = False
                self._black_win = None
                self._black_hwnd = 0
                self._black_root_hwnd = 0
                self._ui_actions.put(
                    (
                        "notify",
                        "全屏黑窗未能穿透鼠标（系统限制），已放弃黑窗并保持亮屏。",
                    )
                )
                return

            self._black_win = win
            self._black_hwnd = child_hwnd
            self._black_root_hwnd = root_hwnd
            self._screen_active = True
            self._monitor_dimmed = False
            self._dim_hint_shown = True
            self._set_status("运行中（黑屏）", COLOR_GREEN)
            append_log_line("已进入全屏黑窗（纯软件，不关屏）。")
        except Exception:
            write_error_log("创建全屏黑窗失败")
            if win is not None:
                safe_destroy_widget(win)
            self._black_win = None
            self._black_hwnd = 0
            self._black_root_hwnd = 0
            self._screen_active = False
            self._ui_actions.put(
                ("notify", "全屏黑窗创建失败，本次保持亮屏，点击继续。")
            )

    def _black_window_blocks_clicks(self, child_hwnd, root_hwnd):
        """检查黑窗是否真的鼠标穿透（不穿透会导致点击全打在黑窗上）。"""
        try:
            point = wintypes.POINT(
                int(self.x_var.get().strip()),
                int(self.y_var.get().strip()),
            )
        except Exception:
            return False
        try:
            hit = int(user32.WindowFromPoint(point) or 0)
            if not hit:
                return False
            hit_root = int(user32.GetAncestor(hit, GA_ROOT) or 0)
            return hit in (child_hwnd, root_hwnd) or hit_root == root_hwnd
        except Exception:
            return False

    def _on_black_window_click(self):
        """万一黑窗没穿透鼠标，用户/模拟点击落在黑窗上时立即安全退出。"""
        self._on_hard_stop_ui("黑窗点击")

    def _hide_black_window(self):
        """主线程：销毁全屏黑窗。"""
        win = self._black_win
        self._black_win = None
        self._black_hwnd = 0
        self._black_root_hwnd = 0
        if win is not None:
            safe_destroy_widget(win)

    def _hide_black_window_now(self):
        """
        任意线程：异步请求隐藏黑窗（ShowWindowAsync 不阻塞）。

        注意：窗口属于 Tk 主线程，若 Tk 完全卡死，隐藏请求要等主线程恢复后
        才会真正生效；但此时点击线程已被停掉，主线程会很快恢复并处理请求。
        """
        for hwnd in (self._black_hwnd, self._black_root_hwnd):
            show_window_native(hwnd, False)

    def _deactivate_screen_protection(self, wake=True):
        """结束黑屏保护：关闭黑窗 / 唤醒显示器（只允许主线程调用）。"""
        mode = self._screen_mode_running
        was_active = self._screen_active
        dimmed = self._monitor_dimmed
        self._screen_active = False
        self._screen_mode_running = SCREEN_MODE_NONE
        self._monitor_dimmed = False
        self._monitor_off_active = False
        self._dim_hint_shown = False
        self._last_monitor_check = 0.0
        self._hide_black_window()
        if wake and (
            dimmed or (mode == SCREEN_MODE_MONITOR and was_active)
        ):
            wake_monitor()

    def _hard_stop_from_thread(self, reason):
        """
        硬退出通道（可从任意线程调用，F7 / F6 / ESC×3 / 看门狗共用）。

        只做线程安全、绝不阻塞的操作：Event、带超时的 Win32 广播、队列。
        绝不直接操作 Tk 控件，也绝不同步等待 Tk 主线程。

        顺序：先停点击线程（停止高频输入后 Tk 才能恢复），再唤醒显示器，
        最后异步隐藏黑窗并把界面恢复交给主线程。因为这里可能运行在
        “Tk 已卡住”的场景，任何会同步等待 Tk 线程的调用（如 ShowWindow、
        DestroyWindow）都不能用，否则热键线程自己也会被卡住。
        """
        self._hard_stop_reason = reason
        # 1) 停点击线程：线程安全的 Event，永不阻塞
        try:
            self._stop_event.set()
        except Exception:
            pass
        # 2) 唤醒显示器：SendMessageTimeoutW 自带超时，不依赖 Tk 主循环
        if (
            self._monitor_dimmed
            or self._screen_mode_running == SCREEN_MODE_MONITOR
        ):
            try:
                wake_monitor()
            except Exception:
                write_error_log("硬退出时唤醒显示器异常")
        # 3) 异步隐藏黑窗：只投递 SW_HIDE，不阻塞热键线程
        self._hide_black_window_now()
        # 4) 把界面恢复交给 Tk 主线程（入队，主线程 tick 里处理）
        try:
            self._ui_actions.put_nowait(("hard_stop_ui", reason))
        except queue.Full:
            pass

    def _on_hard_stop_ui(self, reason):
        """主线程：执行硬退出后的界面恢复。"""
        if self._closing:
            return
        self._stop_event.set()
        if self._running or self._screen_active or self._black_win is not None:
            self._stop_clicking(
                "已紧急停止（%s）" % reason, emergency=True
            )
        else:
            self._deactivate_screen_protection(wake=True)
            self._restore_idle_ui()
            self._set_status("已停止", COLOR_MUTED)
        if "看门狗" in reason:
            try:
                messagebox.showinfo(
                    "已自动恢复",
                    "黑屏时间超过设定值，已自动唤醒显示器并停止点击。\n"
                    "如果屏幕仍然黑着，请按 F7 或连按 3 次 ESC。",
                    parent=self.root,
                )
            except Exception:
                write_error_log("看门狗提示框异常")

    def _stop_clicking(self, status_text="已停止", emergency=False):
        # 关键顺序：先恢复屏幕（关黑窗 / 唤屏），再停点击线程
        self._deactivate_screen_protection(wake=True)
        if not self._running:
            if emergency:
                self._set_status("已停止", COLOR_MUTED)
            self._restore_idle_ui()
            return

        self._stop_event.set()
        self._running = False
        worker = self._worker
        if worker is not None and worker.is_alive():
            worker.join(timeout=0.3)

        with self._state_lock:
            self._worker_error = None

        self._restore_idle_ui()
        self._set_status(status_text, COLOR_RED if emergency else COLOR_MUTED)
        self.hint_var.set(DEFAULT_HINT)
        self._refresh_count(force=True)
        self._save_config()

    def _restore_idle_ui(self):
        """把按钮、输入框和捕获按钮恢复到“已停止”状态。"""
        if self._closing:
            return
        try:
            self.start_btn.configure(
                text="开始点击 (F6)", style="Accent.TButton"
            )
            self._set_controls_enabled(True)
            self._set_xy_entry_state(True)
            if self._capture_deadline is None:
                self.capture_btn.configure(text="捕获坐标")
        except Exception:
            write_error_log("恢复界面状态失败")

    def _toggle_clicking(self):
        if self._running:
            self._stop_clicking("已停止", emergency=False)
        else:
            self._start_clicking()

    def _emergency_stop(self):
        if self._running:
            self._stop_clicking("已紧急停止", emergency=True)
        else:
            self._deactivate_screen_protection(wake=True)
            self._restore_idle_ui()
            self._set_status("已停止", COLOR_MUTED)

    def _set_controls_enabled(self, enabled):
        self._inputs_enabled = enabled
        state = ["!disabled"] if enabled else ["disabled"]
        for widget in self._ttk_controls:
            try:
                widget.state(state)
            except Exception:
                pass
        radio_state = "normal" if enabled else "disabled"
        for widget in self._tk_controls:
            try:
                widget.configure(state=radio_state)
            except Exception:
                pass
        if hasattr(self, "capture_delay_box"):
            try:
                self.capture_delay_box.configure(
                    state="readonly" if enabled else "disabled"
                )
            except Exception:
                pass
        self._draw_slider()

    def _set_status(self, text, color):
        self.status_label.configure(text=text)
        self.dot_label.configure(fg=color)
        if text.startswith("运行中"):
            self.status_label.configure(fg=COLOR_FG)

    def _report_worker_error(self, message):
        with self._state_lock:
            self._worker_error = message

    @staticmethod
    def _wait_until(deadline, stop_event):
        """
        精确等待到 perf_counter() 时间点 deadline。
        Windows 的 sleep/Event.wait 定时器粒度约 1 ms，1 ms 间隔下会累积漂移，
        所以最后 2 ms 改为自旋等待；自旋时每圈 time.sleep(0) 主动让出 GIL，
        避免 1 ms 连点把 Tk 主线程饿死。返回 False 表示期间收到了停止信号。
        """
        while True:
            remaining = deadline - time.perf_counter()
            if remaining <= 0:
                return not stop_event.is_set()
            if stop_event.is_set():
                return False
            if remaining > 0.002:
                # 预留 1 ms 余量，避免 Event.wait 过冲后白白自旋
                stop_event.wait(min(remaining - 0.001, 0.02))
            else:
                while time.perf_counter() < deadline:
                    if stop_event.is_set():
                        return False
                    time.sleep(0)  # 让出 GIL，界面保持响应
                return True

    def _click_loop(self, cfg, stop_event):
        double_click = cfg["double_click"]
        interval = cfg["interval_s"]
        first_click_event = cfg.get("first_click_event")
        x = cfg["x"]
        y = cfg["y"]

        # 以 perf_counter() 的绝对时间点为基准：目标时间 = 起点 + n * interval，
        # 每次只 sleep 剩余时间。这样单个点击耗时波动不会逐次累积成漂移。
        base = time.perf_counter()
        index = 0

        while not stop_event.is_set():
            target = base + index * interval
            if not self._wait_until(target, stop_event):
                break

            if not set_cursor_pos(x, y):
                self._report_worker_error(
                    "无法把鼠标移动到目标坐标 (%d, %d)。\n"
                    "目标可能是管理员权限窗口，请右键启动脚本，"
                    "选择“以管理员身份运行”后重试。"
                    % (x, y)
                )
                return

            try:
                ok, clicks_done = send_click_sequence(
                    cfg["button"], double_click, stop_event
                )
            except Exception as exc:
                self._report_worker_error("发送鼠标点击时出错：%s" % exc)
                return

            if not ok:
                self._report_worker_error(
                    "鼠标点击发送失败。\n"
                    "请尝试以管理员身份运行；某些受保护窗口会拦截模拟输入。"
                )
                return

            if clicks_done:
                with self._state_lock:
                    self._click_count += clicks_done
                if (
                    first_click_event is not None
                    and not first_click_event.is_set()
                ):
                    # 只有真正发出第一下点击后，防烧屏线程才会关屏
                    first_click_event.set()

            index += 1

            # 系统卡顿导致严重落后时重新对齐基准，避免随后连续补点
            lag = time.perf_counter() - target
            if lag > max(0.25, interval * 2):
                base = time.perf_counter()
                index = 0

            # 主动让出 GIL：即使间隔是 1 ms，Tk 主线程也能及时刷新界面
            time.sleep(0)

    # ------------------------------------------------------------------
    # 全局热键 / 定时刷新
    # ------------------------------------------------------------------
    def _hotkey_loop(self):
        """后台线程：轮询 F2/F3/ESC（以及注册失败时的 F6/F7），只入队不碰 Tk。"""
        while not self._hotkey_stop_event.is_set():
            self._poll_hotkeys()
            self._hotkey_stop_event.wait(0.001)

    def _poll_hotkeys(self):
        actions = [
            (VK_F2, "capture_now"),
            (VK_F3, "capture_countdown"),
        ]
        # F6/F7 正常由 RegisterHotKey 线程处理；注册失败（被别的程序占用）
        # 时才退回这里的轮询，避免同一个键被处理两次。
        if not self._hotkey_registered.get(VK_F6, False):
            actions.append((VK_F6, "toggle"))
        if not self._hotkey_registered.get(VK_F7, False):
            actions.append((VK_F7, "emergency"))

        for vk, action_name in actions:
            try:
                state = user32.GetAsyncKeyState(vk)
            except Exception:
                state = 0
            currently_down = bool(state & 0x8000)
            # 0x0001：自上一次 GetAsyncKeyState 调用以来是否按下过。
            # 两次轮询之间完成“按下 + 抬起”的极短敲击，0x8000 已经是 0，
            # 但 0x0001 为 1，因此不会漏掉。
            pressed_since_last = bool(state & 0x0001)
            pressed = currently_down or pressed_since_last
            was_down = self._hotkey_prev.get(vk, False)
            # 0x0001 本身是一次性“新按下”标志，直接参与判定，
            # 这样即使上一轮漏看了抬起、_hotkey_prev 仍为 True，
            # 短促的再次按下也不会被边沿逻辑吞掉。
            new_press = pressed_since_last or (pressed and not was_down)
            if new_press:
                try:
                    self._hotkey_queue.put_nowait(action_name)
                except queue.Full:
                    pass
            self._hotkey_prev[vk] = currently_down

        self._poll_escape_triple()

    def _poll_escape_triple(self):
        """兜底：连续快速按 3 次 ESC = 紧急停止（没有热键权限时尤其有用）。"""
        try:
            state = user32.GetAsyncKeyState(VK_ESCAPE)
        except Exception:
            state = 0
        currently_down = bool(state & 0x8000)
        pressed_since_last = bool(state & 0x0001)
        new_press = pressed_since_last or (
            currently_down and not self._hotkey_prev.get(VK_ESCAPE, False)
        )
        self._hotkey_prev[VK_ESCAPE] = currently_down
        if not new_press:
            return

        now = time.monotonic()
        self._esc_press_times = [
            stamp
            for stamp in self._esc_press_times
            if now - stamp <= ESC_TRIPLE_WINDOW_S
        ]
        self._esc_press_times.append(now)
        if len(self._esc_press_times) < ESC_TRIPLE_PRESSES:
            return
        self._esc_press_times = []
        if self._running or self._screen_active:
            append_log_line(
                "检测到连续 %d 次 ESC，触发紧急停止。" % ESC_TRIPLE_PRESSES
            )
            self._hard_stop_from_thread("ESC×3")

    def _native_hotkey_loop(self):
        """
        独立消息线程：用 RegisterHotKey + GetMessage 收 WM_HOTKEY。

        即使 Tk 主循环被高频点击拖慢/卡住，这条线程也能收到 F6/F7：
        · F7：紧急停止 + 唤醒屏幕 + 关闭黑窗
        · F6：运行中→立即停止；已停止→通知主线程开始点击
        线程里只做 Event / Win32 / 入队，绝不直接操作 Tk 控件。
        """
        self._native_thread_id = int(k32.GetCurrentThreadId())
        registered = {}
        try:
            try:
                for vk, hotkey_id in (
                    (VK_F6, HOTKEY_ID_F6),
                    (VK_F7, HOTKEY_ID_F7),
                ):
                    ok = bool(
                        user32.RegisterHotKey(
                            None, hotkey_id, MOD_NOREPEAT, vk
                        )
                    )
                    registered[hotkey_id] = ok
                    self._hotkey_registered[vk] = ok
                    if not ok:
                        append_log_line(
                            "RegisterHotKey F%d 失败，已退回 GetAsyncKeyState 轮询。"
                            % (6 if vk == VK_F6 else 7)
                        )
            finally:
                self._native_hotkey_ready.set()

            failed = [
                vk
                for vk in (VK_F6, VK_F7)
                if not self._hotkey_registered.get(vk, False)
            ]
            if failed:
                self._ui_actions.put(("hotkey_fallback", failed))

            message = wintypes.MSG()
            while not self._native_hotkey_stop.is_set():
                result = user32.GetMessageW(
                    ctypes.byref(message), None, 0, 0
                )
                if result <= 0:  # WM_QUIT（0）或出错（-1）
                    break
                if message.message != WM_HOTKEY:
                    continue
                hotkey_id = int(message.wParam)
                if hotkey_id == HOTKEY_ID_F7:
                    if self._running or self._screen_active:
                        append_log_line("F7 硬退出通道触发。")
                        self._hard_stop_from_thread("F7")
                elif hotkey_id == HOTKEY_ID_F6:
                    if self._running or self._screen_active:
                        # 运行中按 F6：直接走硬退出，不依赖 Tk 主循环
                        append_log_line("F6 硬退出通道触发（运行中）。")
                        self._hard_stop_from_thread("F6")
                    else:
                        try:
                            self._hotkey_queue.put_nowait("toggle")
                        except queue.Full:
                            pass
        except Exception:
            write_error_log("原生热键线程异常")
        finally:
            for hotkey_id, ok in registered.items():
                if ok:
                    try:
                        user32.UnregisterHotKey(None, hotkey_id)
                    except Exception:
                        pass

    def _drain_hotkey_events(self):
        """主线程 after() 回调：安全地执行热键对应的 Tk/点击操作。"""
        if self._closing:
            return
        while True:
            try:
                action_name = self._hotkey_queue.get_nowait()
            except queue.Empty:
                break

            try:
                if action_name == "capture_now":
                    self._capture_immediately()
                elif action_name == "capture_countdown":
                    self._capture_with_countdown()
                elif action_name == "toggle":
                    self._toggle_clicking()
                elif action_name == "emergency":
                    self._emergency_stop()
            except Exception:
                write_error_log("热键处理异常")

        self._drain_ui_actions()
        if not self._closing:
            self.root.after(15, self._drain_hotkey_events)

    def _drain_ui_actions(self):
        """主线程：处理后台线程（热键 / 黑屏守护 / 看门狗）投递的界面任务。"""
        while True:
            try:
                action = self._ui_actions.get_nowait()
            except queue.Empty:
                return
            try:
                kind = action[0]
                if kind == "show_black_window":
                    self._show_black_window()
                elif kind == "hide_black_window":
                    self._hide_black_window()
                elif kind == "hard_stop_ui":
                    self._on_hard_stop_ui(action[1])
                elif kind == "notify":
                    self.hint_var.set(action[1])
                elif kind == "hotkey_fallback":
                    self._on_hotkey_fallback(action[1])
            except Exception:
                write_error_log("处理界面任务异常")

    def _on_hotkey_fallback(self, failed_vks):
        names = " / ".join(
            "F%d" % (6 if vk == VK_F6 else 7) for vk in failed_vks
        )
        append_log_line("全局热键 %s 注册失败，已退回轮询。" % names)
        self._hotkey_warning = (
            "提示：%s 全局热键被其它程序占用，已改用轮询；"
            "关闭占用该热键的软件后重启即可恢复。" % names
        )
        try:
            self.config_status_var.set(self._hotkey_warning)
            self._config_status_label.configure(fg=COLOR_AMBER)
        except Exception:
            pass

    def _poll_worker_error(self):
        with self._state_lock:
            error = self._worker_error
            if error is not None:
                self._worker_error = None
        if error and self._running:
            self._stop_clicking("已停止（发生错误）", emergency=True)
            messagebox.showerror("连点失败", error, parent=self.root)

    def _refresh_count(self, force=False):
        with self._state_lock:
            count = self._click_count
        if force or count != self._last_count_shown:
            self._last_count_shown = count
            self.count_var.set("已点击 %s 次" % format(count, ","))

    def _tick(self):
        if self._closing:
            return
        try:
            self._poll_capture()
            self._poll_worker_error()
            self._drain_ui_actions()

            now = time.monotonic()

            # 关屏后的提示行：只在主线程里改 Tk 控件
            if self._monitor_dimmed and not self._dim_hint_shown:
                self._dim_hint_shown = True
                self.hint_var.set(
                    "已关闭显示器：按 F7 或连按 3 次 ESC 立即恢复。"
                )

            # 用户移动鼠标会唤醒显示器，这里同步状态，点击继续
            if (
                self._screen_active
                and self._screen_mode_running == SCREEN_MODE_MONITOR
                and self._running
                and now - self._last_monitor_check >= 0.5
            ):
                self._last_monitor_check = now
                if monitor_is_on() is True:
                    # 用户手动唤醒了屏幕：结束看门狗计时（但保留 _monitor_dimmed，
                    # 停止时仍会广播一次唤醒，防止“状态查询误判”把屏幕留在黑屏）
                    self._screen_active = False
                    self._dim_hint_shown = False
                    self.hint_var.set(
                        "显示器已恢复（手动唤醒），点击继续中… "
                        "按 F6 停止，F7 紧急停止。"
                    )

            # 计数刷新节流：约每 100 ms 更新一次，1 ms 间隔下界面也不卡
            if now - self._last_count_refresh >= 0.1:
                self._last_count_refresh = now
                self._refresh_count()
        except Exception:
            write_error_log("界面刷新异常")
        finally:
            if not self._closing:
                self.root.after(20, self._tick)

    # ------------------------------------------------------------------
    # 其他
    # ------------------------------------------------------------------
    def _on_option_changed(self):
        self._schedule_save()

    def force_cleanup(self):
        """main() 的 try/finally 中调用：退出/异常时尽最大努力唤醒屏幕。"""
        try:
            self._hide_black_window_now()
        except Exception:
            pass
        try:
            self._stop_event.set()
            self._running = False
            self._hotkey_stop_event.set()
            self._native_hotkey_stop.set()
        except Exception:
            pass
        try:
            ensure_monitor_on()
        except Exception:
            write_error_log("退出兜底唤醒异常")

    def _on_close(self):
        if self._closing:
            return
        self._closing = True
        if self._save_job is not None:
            try:
                self.root.after_cancel(self._save_job)
            except Exception:
                pass
        self._capture_deadline = None

        # 先恢复屏幕（关闭黑窗 / 唤醒显示器），再停线程
        try:
            self._deactivate_screen_protection(wake=True)
        except Exception:
            write_error_log("关闭窗口时恢复屏幕异常")

        self._stop_event.set()
        self._running = False

        # 停轮询热键线程
        self._hotkey_stop_event.set()
        # 停原生热键线程：PostThreadMessage WM_QUIT 唤醒阻塞中的 GetMessage
        self._native_hotkey_stop.set()
        try:
            self._native_hotkey_ready.wait(0.2)
            if self._native_thread_id:
                user32.PostThreadMessageW(
                    self._native_thread_id, WM_QUIT, 0, 0
                )
        except Exception:
            write_error_log("停止原生热键线程异常")

        for thread in (self._hotkey_thread, self._native_hotkey_thread):
            if thread is not None and thread.is_alive():
                thread.join(timeout=0.3)
        if self._screen_guard_thread is not None and self._screen_guard_thread.is_alive():
            self._screen_guard_thread.join(timeout=0.2)
        if self._worker is not None and self._worker.is_alive():
            self._worker.join(timeout=0.3)

        self._save_config()
        # 退出兜底：只要关过屏就唤醒
        try:
            ensure_monitor_on()
        except Exception:
            write_error_log("退出时唤醒显示器异常")
        try:
            self.root.destroy()
        except Exception:
            pass


def main():
    enable_dpi_awareness()
    root = tk.Tk()
    app = None
    try:
        app = AutoClickerApp(root)
        root.mainloop()
    finally:
        try:
            if app is not None:
                app.force_cleanup()
            else:
                ensure_monitor_on()
        except Exception:
            write_error_log("程序退出清理异常")
        # atexit 之外再保一层：异常退出也一定唤醒显示器
        try:
            ensure_monitor_on()
        except Exception:
            pass


if __name__ == "__main__":
    try:
        main()
    except Exception:
        try:
            (APP_DIR / "error.log").write_text(
                traceback.format_exc(), encoding="utf-8"
            )
        except Exception:
            pass
        raise



