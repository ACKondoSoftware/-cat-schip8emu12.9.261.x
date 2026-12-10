#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
cat's chip 8 emu 0.1.1
A.C Holdings / Team Flames
Single-file CHIP-8 emulator - Python + tkinter, 600x400 window centred on screen.

Keys:
    CHIP-8 keypad      Keyboard
    1 2 3 C            1 2 3 4
    4 5 6 D            Q W E R
    7 8 9 E            A S D F
    A 0 B F            Z X C V

    Ctrl+O  open ROM     F5  reset     P / Space  pause     M  mute     Esc  quit

Audio:
    Sound timer drives a square-wave tone (CHIP-8 / SUPER-CHIP ROMs).
    XO-CHIP audio is also played: F002 loads the 16-byte 1-bit pattern,
    FX3A sets pitch (rate = 4000 * 2^((pitch-64)/48) Hz).
    Backend is the first that works: sounddevice, pyaudio, winsound,
    pacat / aplay, afplay - otherwise the old terminal bell.
"""

import os
import random
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import tkinter as tk
import wave
from array import array
from tkinter import filedialog, messagebox

APP_NAME = "cat's chip 8 emu 0.1.1"
WIN_W, WIN_H = 600, 400
SCR_W, SCR_H = 64, 32
SCALE = 9                      # 64*9 = 576, 32*9 = 288
CPU_HZ = 700
FPS = 60
FG = "#33ff66"
BG = "#000000"
SND_RATE = 22050               # output sample rate
SND_CHUNK = 256                # frames per audio block (~11.6 ms)
SND_TONE = 440                 # plain beep frequency
SND_AMP = 5000                 # square-wave amplitude (int16)

FONT = [
    0xF0, 0x90, 0x90, 0x90, 0xF0,  # 0
    0x20, 0x60, 0x20, 0x20, 0x70,  # 1
    0xF0, 0x10, 0xF0, 0x80, 0xF0,  # 2
    0xF0, 0x10, 0xF0, 0x10, 0xF0,  # 3
    0x90, 0x90, 0xF0, 0x10, 0x10,  # 4
    0xF0, 0x80, 0xF0, 0x10, 0xF0,  # 5
    0xF0, 0x80, 0xF0, 0x90, 0xF0,  # 6
    0xF0, 0x10, 0x20, 0x40, 0x40,  # 7
    0xF0, 0x90, 0xF0, 0x90, 0xF0,  # 8
    0xF0, 0x90, 0xF0, 0x10, 0xF0,  # 9
    0xF0, 0x90, 0xF0, 0x90, 0x90,  # A
    0xE0, 0x90, 0xE0, 0x90, 0xE0,  # B
    0xF0, 0x80, 0x80, 0x80, 0xF0,  # C
    0xE0, 0x90, 0x90, 0x90, 0xE0,  # D
    0xF0, 0x80, 0xF0, 0x80, 0xF0,  # E
    0xF0, 0x80, 0xF0, 0x80, 0x80,  # F
]
FONT_ADDR = 0x050

# Built-in demo: prints 0-F with the font, then bounces a pixel ball.
DEMO_ROM = bytes([
    0x00, 0xE0,              # 200 CLS
    0x60, 0x00,              # 202 V0 = 0
    0x61, 0x02,              # 204 V1 = 2
    0x62, 0x02,              # 206 V2 = 2
    0xF0, 0x29,              # 208 I = font(V0)
    0xD1, 0x25,              # 20A DRW V1,V2,5
    0x70, 0x01,              # 20C V0 += 1
    0x71, 0x08,              # 20E V1 += 8
    0x30, 0x08,              # 210 SE V0, 8
    0x12, 0x08,              # 212 JP 208
    0x61, 0x02,              # 214 V1 = 2
    0x62, 0x0A,              # 216 V2 = 10
    0xF0, 0x29,              # 218 I = font(V0)
    0xD1, 0x25,              # 21A DRW V1,V2,5
    0x70, 0x01,              # 21C V0 += 1
    0x71, 0x08,              # 21E V1 += 8
    0x30, 0x10,              # 220 SE V0, 16
    0x12, 0x18,              # 222 JP 218
    0x63, 0x20,              # 224 V3 = 32  (ball x)
    0x64, 0x14,              # 226 V4 = 20  (ball y)
    0x65, 0x01,              # 228 V5 = 1   (dx)
    0x66, 0x01,              # 22A V6 = 1   (dy)
    0xA2, 0x54,              # 22C I = 254 (ball sprite)
    0xD3, 0x41,              # 22E DRW V3,V4,1
    0x67, 0x02,              # 230 V7 = 2
    0xF7, 0x15,              # 232 DT = V7
    0xF7, 0x07,              # 234 V7 = DT
    0x37, 0x00,              # 236 SE V7, 0
    0x12, 0x34,              # 238 JP 234
    0xD3, 0x41,              # 23A DRW (erase)
    0x83, 0x54,              # 23C V3 += V5
    0x84, 0x64,              # 23E V4 += V6
    0x43, 0x00,              # 240 SNE V3, 0
    0x65, 0x01,              # 242 V5 = 1
    0x43, 0x3F,              # 244 SNE V3, 63
    0x65, 0xFF,              # 246 V5 = -1
    0x44, 0x12,              # 248 SNE V4, 18
    0x66, 0x01,              # 24A V6 = 1
    0x44, 0x1F,              # 24C SNE V4, 31
    0x66, 0xFF,              # 24E V6 = -1
    0xD3, 0x41,              # 250 DRW V3,V4,1
    0x12, 0x30,              # 252 JP 230
    0x80,                    # 254 ball sprite
])

KEYMAP = {
    "1": 0x1, "2": 0x2, "3": 0x3, "4": 0xC,
    "q": 0x4, "w": 0x5, "e": 0x6, "r": 0xD,
    "a": 0x7, "s": 0x8, "d": 0x9, "f": 0xE,
    "z": 0xA, "x": 0x0, "c": 0xB, "v": 0xF,
}


class Chip8:
    def __init__(self):
        self.rom = b""
        self.reset()

    def reset(self):
        self.mem = bytearray(4096)
        self.mem[FONT_ADDR:FONT_ADDR + len(FONT)] = bytes(FONT)
        self.v = [0] * 16
        self.i = 0
        self.pc = 0x200
        self.stack = []
        self.dt = 0
        self.st = 0
        self.keys = [False] * 16
        self.gfx = bytearray(SCR_W * SCR_H)
        self.draw_flag = True
        self.wait_reg = -1          # FX0A waiting register
        self.halted = False
        self.audio_pattern = None   # XO-CHIP F002 16-byte pattern
        self.audio_pitch = 64       # XO-CHIP FX3A pitch
        if self.rom:
            self.mem[0x200:0x200 + len(self.rom)] = self.rom

    def load(self, data):
        data = bytes(data)[:4096 - 0x200]
        self.rom = data
        self.reset()

    def key_down(self, k):
        self.keys[k] = True

    def key_up(self, k):
        self.keys[k] = False
        if self.wait_reg >= 0:
            self.v[self.wait_reg] = k
            self.wait_reg = -1

    def tick_timers(self):
        if self.dt > 0:
            self.dt -= 1
        if self.st > 0:
            self.st -= 1

    def step(self):
        if self.halted or self.wait_reg >= 0:
            return
        pc = self.pc
        op = (self.mem[pc & 0xFFF] << 8) | self.mem[(pc + 1) & 0xFFF]
        self.pc = (pc + 2) & 0xFFF

        x = (op >> 8) & 0xF
        y = (op >> 4) & 0xF
        n = op & 0xF
        nn = op & 0xFF
        nnn = op & 0xFFF
        v = self.v
        top = op >> 12

        if top == 0x0:
            if op == 0x00E0:
                for k in range(len(self.gfx)):
                    self.gfx[k] = 0
                self.draw_flag = True
            elif op == 0x00EE:
                if self.stack:
                    self.pc = self.stack.pop()
                else:
                    self.halted = True
            # 0NNN (machine routine) ignored
        elif top == 0x1:
            if nnn == pc:            # jump-to-self = program finished
                self.halted = True
            self.pc = nnn
        elif top == 0x2:
            if len(self.stack) >= 16:
                self.halted = True
                return
            self.stack.append(self.pc)
            self.pc = nnn
        elif top == 0x3:
            if v[x] == nn:
                self.pc = (self.pc + 2) & 0xFFF
        elif top == 0x4:
            if v[x] != nn:
                self.pc = (self.pc + 2) & 0xFFF
        elif top == 0x5:
            if n == 0 and v[x] == v[y]:
                self.pc = (self.pc + 2) & 0xFFF
        elif top == 0x6:
            v[x] = nn
        elif top == 0x7:
            v[x] = (v[x] + nn) & 0xFF
        elif top == 0x8:
            if n == 0x0:
                v[x] = v[y]
            elif n == 0x1:
                v[x] |= v[y]; v[0xF] = 0
            elif n == 0x2:
                v[x] &= v[y]; v[0xF] = 0
            elif n == 0x3:
                v[x] ^= v[y]; v[0xF] = 0
            elif n == 0x4:
                r = v[x] + v[y]
                v[x] = r & 0xFF
                v[0xF] = 1 if r > 0xFF else 0
            elif n == 0x5:
                f = 1 if v[x] >= v[y] else 0
                v[x] = (v[x] - v[y]) & 0xFF
                v[0xF] = f
            elif n == 0x6:
                src = v[y]
                f = src & 1
                v[x] = src >> 1
                v[0xF] = f
            elif n == 0x7:
                f = 1 if v[y] >= v[x] else 0
                v[x] = (v[y] - v[x]) & 0xFF
                v[0xF] = f
            elif n == 0xE:
                src = v[y]
                f = (src >> 7) & 1
                v[x] = (src << 1) & 0xFF
                v[0xF] = f
        elif top == 0x9:
            if n == 0 and v[x] != v[y]:
                self.pc = (self.pc + 2) & 0xFFF
        elif top == 0xA:
            self.i = nnn
        elif top == 0xB:
            self.pc = (nnn + v[0]) & 0xFFF
        elif top == 0xC:
            v[x] = random.randint(0, 255) & nn
        elif top == 0xD:
            self._draw(v[x], v[y], n)
        elif top == 0xE:
            if nn == 0x9E:
                if self.keys[v[x] & 0xF]:
                    self.pc = (self.pc + 2) & 0xFFF
            elif nn == 0xA1:
                if not self.keys[v[x] & 0xF]:
                    self.pc = (self.pc + 2) & 0xFFF
        elif top == 0xF:
            if nn == 0x02 and x == 0:
                self.audio_pattern = bytes(
                    self.mem[(self.i + k) & 0xFFF] for k in range(16))
            elif nn == 0x3A:
                self.audio_pitch = v[x]
            elif nn == 0x07:
                v[x] = self.dt
            elif nn == 0x0A:
                self.wait_reg = x
            elif nn == 0x15:
                self.dt = v[x]
            elif nn == 0x18:
                self.st = v[x]
            elif nn == 0x1E:
                self.i = (self.i + v[x]) & 0xFFFF
            elif nn == 0x29:
                self.i = FONT_ADDR + (v[x] & 0xF) * 5
            elif nn == 0x33:
                val = v[x]
                self.mem[self.i & 0xFFF] = val // 100
                self.mem[(self.i + 1) & 0xFFF] = (val // 10) % 10
                self.mem[(self.i + 2) & 0xFFF] = val % 10
            elif nn == 0x55:
                for r in range(x + 1):
                    self.mem[(self.i + r) & 0xFFF] = v[r]
                self.i = (self.i + x + 1) & 0xFFFF
            elif nn == 0x65:
                for r in range(x + 1):
                    v[r] = self.mem[(self.i + r) & 0xFFF]
                self.i = (self.i + x + 1) & 0xFFFF

    def _draw(self, vx, vy, n):
        x0 = vx % SCR_W
        y0 = vy % SCR_H
        self.v[0xF] = 0
        gfx = self.gfx
        for row in range(n):
            py = y0 + row
            if py >= SCR_H:
                break
            sprite = self.mem[(self.i + row) & 0xFFF]
            for bit in range(8):
                px = x0 + bit
                if px >= SCR_W:
                    break
                if sprite & (0x80 >> bit):
                    idx = py * SCR_W + px
                    if gfx[idx]:
                        self.v[0xF] = 1
                    gfx[idx] ^= 1
        self.draw_flag = True


class AudioEngine:
    """Sound-timer tone generator, phase-continuous across blocks."""

    def __init__(self):
        self.on = False
        self.muted = False
        self.pattern = None
        self.pitch = 64
        self.backend = "bell"
        self._phase = 0.0
        self._alive = True
        self._closer = None
        self._pipe = None
        self._player = None
        self._ws = None
        self._wavs = {}
        for opener in (self._open_sounddevice, self._open_pyaudio,
                       self._open_winsound, self._open_pipe, self._open_afplay):
            try:
                if opener():
                    break
            except Exception:
                self._closer = None
                self.backend = "bell"

    # ---- sample generation -------------------------------------------------
    def _render(self, frames):
        buf = array("h", bytes(frames * 2))
        if not self.on:
            return buf.tobytes()
        amp = SND_AMP
        pat = self.pattern
        ph = self._phase
        if pat is None:
            ph %= 1.0
            step = SND_TONE / SND_RATE
            for k in range(frames):
                buf[k] = amp if ph < 0.5 else -amp
                ph += step
                if ph >= 1.0:
                    ph -= 1.0
        else:
            ph %= 128.0
            step = 4000.0 * 2.0 ** ((self.pitch - 64) / 48.0) / SND_RATE
            for k in range(frames):
                b = int(ph)
                buf[k] = amp if (pat[(b >> 3) & 15] >> (7 - (b & 7))) & 1 else -amp
                ph += step
                if ph >= 128.0:
                    ph -= 128.0
        self._phase = ph
        return buf.tobytes()

    # ---- streaming backends ------------------------------------------------
    def _open_sounddevice(self):
        import sounddevice as sd

        def cb(outdata, frames, t, status):
            outdata[:] = self._render(frames)

        st = sd.RawOutputStream(samplerate=SND_RATE, channels=1, dtype="int16",
                                blocksize=SND_CHUNK, callback=cb)
        st.start()
        self._closer = lambda: (st.stop(), st.close())
        self.backend = "sounddevice"
        return True

    def _open_pyaudio(self):
        import pyaudio
        pa = pyaudio.PyAudio()

        def cb(in_data, frames, info, status):
            return (self._render(frames), pyaudio.paContinue)

        try:
            st = pa.open(format=pyaudio.paInt16, channels=1, rate=SND_RATE,
                         output=True, frames_per_buffer=SND_CHUNK, stream_callback=cb)
        except Exception:
            pa.terminate()
            raise
        st.start_stream()
        self._closer = lambda: (st.stop_stream(), st.close(), pa.terminate())
        self.backend = "pyaudio"
        return True

    def _open_pipe(self):
        if not sys.platform.startswith("linux"):
            return False
        r = str(SND_RATE)
        for cmd in (["pacat", "--playback", "--raw", "--format=s16le", "--rate=" + r,
                     "--channels=1", "--latency-msec=40"],
                    ["aplay", "-q", "-t", "raw", "-f", "S16_LE", "-r", r, "-c", "1",
                     "--buffer-time=60000"]):
            if not shutil.which(cmd[0]):
                continue
            proc = subprocess.Popen(cmd, stdin=subprocess.PIPE,
                                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            time.sleep(0.05)
            if proc.poll() is not None:
                continue
            self._pipe = proc
            threading.Thread(target=self._pump, daemon=True).start()
            self.backend = cmd[0]
            return True
        return False

    def _pump(self):
        out = self._pipe.stdin
        lead = int(SND_RATE * 0.05)          # stay ~50 ms ahead of the player
        t0 = time.perf_counter()
        sent = 0
        while self._alive:
            target = int((time.perf_counter() - t0) * SND_RATE) + lead
            if target - sent > SND_RATE // 5:  # fell behind: drop, don't pile up
                sent = target - lead
            if sent < target:
                try:
                    out.write(self._render(SND_CHUNK))
                    out.flush()
                except (OSError, ValueError):
                    break
                sent += SND_CHUNK
            else:
                time.sleep(SND_CHUNK / SND_RATE / 2)

    # ---- one-shot file backends --------------------------------------------
    def _open_winsound(self):
        if sys.platform != "win32":
            return False
        import winsound
        self._ws = winsound
        self.backend = "winsound"
        return True

    def _open_afplay(self):
        if sys.platform != "darwin" or not shutil.which("afplay"):
            return False
        self.backend = "afplay"
        return True

    def _wav_for(self, seconds):
        key = (self.pattern, self.pitch if self.pattern else 0)
        path = self._wavs.get(key)
        if path and os.path.exists(path):
            return path
        self._phase = 0.0
        data = self._render(int(SND_RATE * seconds))
        fd, path = tempfile.mkstemp(prefix="cats_chip8_", suffix=".wav")
        os.close(fd)
        with wave.open(path, "wb") as w:
            w.setnchannels(1)
            w.setsampwidth(2)
            w.setframerate(SND_RATE)
            w.writeframes(data)
        self._wavs[key] = path
        return path

    def _static_stop(self):
        if self._ws is not None:
            try:
                self._ws.PlaySound(None, self._ws.SND_PURGE)
            except Exception:
                pass
        if self._player is not None:
            try:
                self._player.terminate()
            except Exception:
                pass
            self._player = None

    def _static(self, was_on, changed):
        if not self.on:
            if was_on:
                self._static_stop()
            return
        if was_on and not changed:
            if self._player is None or self._player.poll() is None:
                return
        self._static_stop()
        if self._ws is not None:
            ws = self._ws
            ws.PlaySound(self._wav_for(2.0),
                         ws.SND_FILENAME | ws.SND_ASYNC | ws.SND_LOOP | ws.SND_NODEFAULT)
        else:
            self._player = subprocess.Popen(["afplay", self._wav_for(10.0)],
                                            stdout=subprocess.DEVNULL,
                                            stderr=subprocess.DEVNULL)

    # ---- public ------------------------------------------------------------
    def update(self, gate, pattern, pitch):
        changed = pattern != self.pattern or (pattern is not None and pitch != self.pitch)
        if pattern != self.pattern:
            self._phase = 0.0
        self.pattern = pattern
        self.pitch = pitch
        was_on = self.on
        self.on = bool(gate) and not self.muted
        if self.backend in ("winsound", "afplay"):
            try:
                self._static(was_on, changed)
            except Exception:
                pass

    def close(self):
        self._alive = False
        self.on = False
        if self._closer is not None:
            try:
                self._closer()
            except Exception:
                pass
            self._closer = None
        if self._pipe is not None:
            try:
                self._pipe.stdin.close()
            except Exception:
                pass
            try:
                self._pipe.terminate()
            except Exception:
                pass
            self._pipe = None
        self._static_stop()
        for path in self._wavs.values():
            try:
                os.remove(path)
            except OSError:
                pass
        self._wavs.clear()


class App:
    def __init__(self, root):
        self.root = root
        self.cpu = Chip8()
        self.cpu.load(DEMO_ROM)
        self.rom_name = "built-in demo"
        self.paused = False
        self.beeping = False
        self.audio = AudioEngine()

        root.title(APP_NAME)
        root.configure(bg="#111111")
        root.resizable(False, False)
        self._centre(WIN_W, WIN_H)

        self._build_menu()

        top = tk.Label(root, text=APP_NAME, fg=FG, bg="#111111",
                       font=("Courier", 12, "bold"))
        top.pack(pady=(8, 4))

        cw, ch = SCR_W * SCALE, SCR_H * SCALE
        self.canvas = tk.Canvas(root, width=cw, height=ch, bg=BG,
                                highlightthickness=2, highlightbackground="#225533")
        self.canvas.pack()

        self.pixels = []
        for yy in range(SCR_H):
            for xx in range(SCR_W):
                r = self.canvas.create_rectangle(
                    xx * SCALE, yy * SCALE, xx * SCALE + SCALE, yy * SCALE + SCALE,
                    fill=BG, outline="")
                self.pixels.append(r)
        self.shown = bytearray(SCR_W * SCR_H)

        self.status = tk.Label(root, text="", fg="#88ccaa", bg="#111111",
                               font=("Courier", 10), anchor="w")
        self.status.pack(fill="x", padx=12, pady=(6, 0))

        root.bind("<KeyPress>", self._kd)
        root.bind("<KeyRelease>", self._ku)
        root.bind("<Control-o>", lambda e: self.open_rom())
        root.bind("<F5>", lambda e: self.reset())
        root.bind("<Escape>", lambda e: root.destroy())

        self.cycle_acc = 0.0
        self.last = time.perf_counter()
        self.fps_count = 0
        self.fps_time = self.last
        self.fps = 0
        self._update_status()
        self.root.after(1, self.loop)

    def _centre(self, w, h):
        self.root.update_idletasks()
        sw = self.root.winfo_screenwidth()
        sh = self.root.winfo_screenheight()
        x = (sw - w) // 2
        y = (sh - h) // 2
        self.root.geometry(f"{w}x{h}+{x}+{y}")

    def _build_menu(self):
        m = tk.Menu(self.root)
        f = tk.Menu(m, tearoff=0)
        f.add_command(label="Open ROM...    Ctrl+O", command=self.open_rom)
        f.add_command(label="Load demo", command=self.load_demo)
        f.add_separator()
        f.add_command(label="Exit", command=self.root.destroy)
        m.add_cascade(label="File", menu=f)
        e = tk.Menu(m, tearoff=0)
        e.add_command(label="Pause / Resume   P", command=self.toggle_pause)
        e.add_command(label="Reset            F5", command=self.reset)
        e.add_command(label="Mute / Unmute    M", command=self.toggle_mute)
        m.add_cascade(label="Emulation", menu=e)
        h = tk.Menu(m, tearoff=0)
        h.add_command(label="Controls", command=self.show_help)
        m.add_cascade(label="Help", menu=h)
        self.root.config(menu=m)

    def show_help(self):
        messagebox.showinfo(APP_NAME,
            "Keypad mapping:\n\n"
            "1 2 3 4  ->  1 2 3 C\n"
            "Q W E R  ->  4 5 6 D\n"
            "A S D F  ->  7 8 9 E\n"
            "Z X C V  ->  A 0 B F\n\n"
            "Ctrl+O open ROM, F5 reset, P/Space pause, M mute, Esc quit\n\n"
            f"Audio backend: {self.audio.backend}")

    def open_rom(self):
        path = filedialog.askopenfilename(
            title="Open CHIP-8 ROM",
            filetypes=[("CHIP-8 ROMs", "*.ch8 *.c8 *.rom *.bin"), ("All files", "*.*")])
        if not path:
            return
        try:
            with open(path, "rb") as fh:
                data = fh.read()
        except OSError as ex:
            messagebox.showerror(APP_NAME, f"Could not open ROM:\n{ex}")
            return
        self.cpu.load(data)
        self.rom_name = os.path.basename(path)
        self.paused = False
        self._update_status()

    def load_demo(self):
        self.cpu.load(DEMO_ROM)
        self.rom_name = "built-in demo"
        self.paused = False
        self._update_status()

    def reset(self):
        self.cpu.reset()
        self.paused = False
        self._update_status()

    def toggle_pause(self):
        self.paused = not self.paused
        self._update_status()

    def toggle_mute(self):
        self.audio.muted = not self.audio.muted
        self._update_status()

    def _kd(self, e):
        ks = e.keysym.lower()
        if ks in ("p", "space"):
            self.toggle_pause()
            return
        if ks == "m":
            self.toggle_mute()
            return
        k = KEYMAP.get(ks)
        if k is not None:
            self.cpu.key_down(k)

    def _ku(self, e):
        k = KEYMAP.get(e.keysym.lower())
        if k is not None:
            self.cpu.key_up(k)

    def _update_status(self):
        state = "PAUSED" if self.paused else ("HALTED" if self.cpu.halted else "RUNNING")
        self.status.config(
            text=f" ROM: {self.rom_name}   |   {state}   |   {CPU_HZ} Hz   |   {self.fps} FPS"
                 f"   |   SND {'OFF' if self.audio.muted else 'ON'}")

    def render(self):
        gfx = self.cpu.gfx
        shown = self.shown
        cfg = self.canvas.itemconfigure
        px = self.pixels
        for idx in range(SCR_W * SCR_H):
            p = gfx[idx]
            if p != shown[idx]:
                shown[idx] = p
                cfg(px[idx], fill=FG if p else BG)
        self.cpu.draw_flag = False

    def loop(self):
        now = time.perf_counter()
        dt = min(now - self.last, 0.1)
        self.last = now

        if not self.paused:
            self.cycle_acc += dt * CPU_HZ
            steps = int(self.cycle_acc)
            self.cycle_acc -= steps
            cpu = self.cpu
            for _ in range(steps):
                cpu.step()
            cpu.tick_timers()
            self.audio.update(cpu.st > 0, cpu.audio_pattern, cpu.audio_pitch)
            if self.audio.backend == "bell":
                if cpu.st > 0 and not self.beeping and not self.audio.muted:
                    self.root.bell()
                    self.beeping = True
                elif cpu.st == 0:
                    self.beeping = False
        else:
            self.audio.update(False, self.cpu.audio_pattern, self.cpu.audio_pitch)

        if self.cpu.draw_flag:
            self.render()

        self.fps_count += 1
        if now - self.fps_time >= 1.0:
            self.fps = self.fps_count
            self.fps_count = 0
            self.fps_time = now
            self._update_status()

        elapsed = time.perf_counter() - now
        delay = max(1, int((1.0 / FPS - elapsed) * 1000))
        self.root.after(delay, self.loop)


def main():
    root = tk.Tk()
    app = App(root)
    try:
        root.mainloop()
    finally:
        app.audio.close()


if __name__ == "__main__":
    main()
