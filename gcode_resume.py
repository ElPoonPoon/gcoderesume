#!/usr/bin/env python3
"""
G-code Resume - rescue a print that failed part-way through.

Run it with:   python gcode_resume.py  [optional_file.gcode]

Needs Python 3.8+ and tkinter (included with Python on Windows and macOS; on
Debian/Ubuntu: sudo apt install python3-tk). Nothing else to install.

To build your logo into the program, run this once with logo.png beside this file:
    python gcode_resume.py --embed-logo

The original file is never modified. The file is organised as:
    1. parsing        - reads moves, layers and retractions (uses all CPU cores)
    2. settings       - works out which settings were active at a given line
    3. retractions    - grouping, trimming and spacing out
    4. writer         - builds the new file
    5. hand edits     - carries edits of the start block over when it is rebuilt
    6. window         - the tkinter interface
"""
import atexit
import base64
import bisect
import difflib
import functools
import heapq
import json
import math
import multiprocessing
import os
import queue
import re
import struct
import sys
import threading
import time
import webbrowser
import zlib
from collections import OrderedDict
from concurrent.futures import ProcessPoolExecutor, as_completed

APP = "G-code Resume"
VERSION = "2.7"

# =============================================================================
# 1. PARSING
# =============================================================================
EPS = 1e-6
N = rb"([-+]?(?:\d+\.?\d*|\.\d+))"

# Layer markers written by the common slicers. (display name, literal, regex)
MARKERS = [
    (";LAYER_CHANGE", (b"\n;LAYER_CHANGE", b"\n; LAYER_CHANGE"), rb"; ?LAYER_CHANGE[ \t]*(?=[\r\n]|\Z)"),
    ("; CHANGE_LAYER", (b"\n; CHANGE_LAYER",), rb"; CHANGE_LAYER[ \t]*(?=[\r\n]|\Z)"),
    (";LAYER:n", (b"\n;LAYER:",), rb";LAYER:-?\d+"),
    ("; layer n, Z = h", (b"\n; layer ",), rb"; layer \d+, Z ?= ?[\d.]+"),
    ("; BEGIN_LAYER", (b"\n; BEGIN_LAYER",), rb"; BEGIN_LAYER[^\r\n]*"),
]
NEVER = rb"(?!)"

FAST_MOVE = (rb"G([0-3])(?: F" + N + rb")?(?: X" + N + rb")?(?: Y" + N + rb")?(?: Z" + N +
             rb")?(?: E" + N + rb")?(?: F" + N + rb")?[ \t]*(?=[;\r\n]|\Z)")
SLOW_CMD = rb"((?:G0*[0-3](?![\d.])|G9[0-2](?![\d.])|M8[23](?!\d)|G1[01](?!\d)|T\d+(?![\w.])|M600(?!\d))[^\r\n;]*)"
WORD = re.compile(rb"([A-Z])\s*" + N)
PRESCAN = re.compile(rb"^[ \t]*(G9[01]|M8[23]|G2[01]|M600|PAUSE|T\d+)(?![\w.])", re.M)
BOUNDARY = re.compile(rb"^G1 X" + N + rb" Y" + N + rb" E" + N + rb"[^\r\n]*\r?\n", re.M)
COMMAND = re.compile(rb"^[ \t]*(?!G0*[0-3](?![\d.]))([A-Za-z][^\r\n]*)", re.M)
ANY_COMMAND = re.compile(rb"^[ \t]*[A-Za-z]", re.M)

NEG, PRIME, PRINT, FW_RETRACT, FW_PRIME, FILAMENT = range(6)


class GcodeError(Exception):
    """A problem worth explaining to the user in plain words."""


def scan_regex(marker):
    return re.compile(rb"^[ \t]*(?:" + FAST_MOVE + rb"|" + SLOW_CMD + rb"|(" + marker + rb"))", re.M)


def arc_points(x0, y0, x1, y1, words, clockwise):
    """Points along a G2/G3 arc, including both ends."""
    if "I" in words or "J" in words:
        cx, cy = x0 + words.get("I", 0.0), y0 + words.get("J", 0.0)
    elif words.get("R"):
        r, dx, dy = words["R"], x1 - x0, y1 - y0
        d = math.hypot(dx, dy)
        if d < EPS or abs(r) < d / 2:
            return [(x0, y0), (x1, y1)]
        h = math.sqrt(max(0.0, r * r - d * d / 4))
        if clockwise == (r > 0):
            h = -h
        cx, cy = (x0 + x1) / 2 - dy / d * h, (y0 + y1) / 2 + dx / d * h
    else:
        return [(x0, y0), (x1, y1)]
    r = math.hypot(x0 - cx, y0 - cy)
    a0, a1 = math.atan2(y0 - cy, x0 - cx), math.atan2(y1 - cy, x1 - cx)
    sweep = a1 - a0
    if clockwise:
        while sweep >= -1e-9:
            sweep -= 2 * math.pi
    else:
        while sweep <= 1e-9:
            sweep += 2 * math.pi
    n = max(2, min(180, int(abs(sweep) * r / 0.5) + 2))
    pts = [(cx + r * math.cos(a0 + sweep * i / n), cy + r * math.sin(a0 + sweep * i / n)) for i in range(n)]
    pts[0] = (x0, y0)
    return pts + [(x1, y1)]


def path_length(pts):
    return sum(math.hypot(b[0] - a[0], b[1] - a[1]) for a, b in zip(pts, pts[1:]))


def analyse_chunk(path, start, end, x, y, e, abs_xyz, abs_e, marker):
    """Read one slice of the file. Runs in a separate process for big files.

    Returns the layers that start in the slice and a condensed list of
    extruder events. Z may be unknown until the first absolute Z in the
    slice, so heights are returned as (value, is_absolute) pairs and are
    completed by the caller.
    """
    with open(path, "rb") as fh:
        fh.seek(start)
        buf = fh.read(end - start)
    by_height = marker is None
    regex = scan_regex(NEVER if by_height else marker)
    z, z_abs = 0.0, False
    cum = 0.0                   # XY distance covered
    net = 0.0                   # filament fed, with retractions counted as negative
    layers, events = [], []
    pending = None              # a layer marker waiting for its first extrusion
    first_print = None
    want_print = True           # record only the first extrusion after an event
    last_print_z = None
    hyp = math.hypot
    add = events.append

    for m in regex.finditer(buf):
        g, f1, xs, ys, zs, es, f2, slow, mark = m.groups()
        pts = None
        if g is None:
            if mark is not None:
                pending = start + m.start()
                continue
            if slow[:1] == b"T" or slow[:4] == b"M600":     # another tool, or a fresh filament
                tool = int(re.match(rb"T(\d+)", slow).group(1)) if slow[:1] == b"T" else -1
                if tool < 100:
                    add((start + m.start(), FILAMENT, tool, cum, e, net))
                continue
            words = {k.decode(): float(v) for k, v in WORD.findall(slow)}
            if "M" in words:
                abs_e = words["M"] == 82
                continue
            code = words.get("G")
            if code == 90:
                abs_xyz = True
                continue
            if code == 91:
                abs_xyz = False
                continue
            if code == 92:
                x, y = words.get("X", x), words.get("Y", y)
                if "Z" in words:
                    z, z_abs = words["Z"], True
                e = words.get("E", e)
                continue
            if code in (10, 11):
                if len(words) == 1 or "S" in words and len(words) == 2 and code == 10:
                    add((start + m.start(), FW_RETRACT if code == 10 else FW_PRIME, 0.0, cum, e, net))
                    want_print = True
                continue
            nx, ny, nz, ne = (words.get(k) for k in "XYZE")
            if code in (2, 3) and x is not None and y is not None:
                tx = x if nx is None else (nx if abs_xyz else x + nx)
                ty = y if ny is None else (ny if abs_xyz else y + ny)
                pts = arc_points(x, y, tx, ty, words, code == 2)
        else:
            nx = float(xs) if xs is not None else None
            ny = float(ys) if ys is not None else None
            nz = float(zs) if zs is not None else None
            ne = float(es) if es is not None else None

        dist = 0.0
        if nx is not None or ny is not None:
            if abs_xyz:
                tx = x if nx is None else nx
                ty = y if ny is None else ny
            else:
                tx = nx if x is None else x + (nx or 0.0)
                ty = ny if y is None else y + (ny or 0.0)
            if x is not None and y is not None and tx is not None and ty is not None:
                dist = hyp(tx - x, ty - y)
            x, y = tx, ty
        if pts is not None:
            dist = path_length(pts)
        if nz is not None:
            if abs_xyz:
                z, z_abs = nz, True
            else:
                z += nz
        if ne is not None:
            if abs_e:
                de, e = ne - e, ne
            else:
                de = ne
                e += ne
            if de < -EPS:
                add((start + m.start(), NEG, de, cum, e, net))
                want_print = True
            elif de > EPS:
                if dist <= 0.0:
                    add((start + m.start(), PRIME, de, cum, e, net))
                    want_print = True
                else:
                    if want_print:
                        add((start + m.start(), PRINT, de, cum, e, net))
                        want_print = False
                    if first_print is None:
                        first_print = (start + m.start(), z, z_abs, cum)
                    if by_height:
                        if last_print_z != (z, z_abs):
                            last_print_z = (z, z_abs)
                            layers.append((start + m.start(), start + m.start(), z, z_abs, cum))
                    elif pending is not None:
                        layers.append((pending, start + m.start(), z, z_abs, cum))
                        pending = None
            net += de
        cum += dist
    return dict(start=start, layers=layers, events=events, first_print=first_print,
                pending=pending, end_z=(z, z_abs), cum=cum, net=net)


class Layer:
    __slots__ = ("off", "end", "print_off", "z", "slicer_z", "cum", "run", "max_z")

    def __init__(self, off, print_off, z, cum):
        self.off, self.print_off, self.z, self.cum = off, print_off, z, cum
        self.end, self.slicer_z, self.run, self.max_z = 0, None, 1, z


class Retraction:
    """One retract / travel / re-prime cycle."""
    __slots__ = ("off", "end_off", "cum", "travel", "length", "neg", "primes", "firmware", "filament", "pos")

    def __init__(self, off, cum, firmware, filament, pos):
        self.off, self.cum, self.firmware = off, cum, firmware
        self.filament, self.pos = filament, pos     # which filament, and how much of it had been fed
        self.end_off, self.travel, self.length = off, 0.0, 0.0
        self.neg, self.primes = [], []


class GcodeFile:
    PARALLEL_FROM = 8 * 1024 * 1024

    def __init__(self, path, progress=lambda fraction, text: None, workers=None):
        self.path = path
        progress(0.0, "Reading file")
        with open(path, "rb") as fh:
            self.data = fh.read()
        data = self.data
        if data[:4] == b"GCDE":
            raise GcodeError("This is a binary G-code file (.bgcode). Turn off binary G-code in "
                             "PrusaSlicer, or convert the file to plain .gcode, then load it again.")
        if data[:2] == b"PK":
            raise GcodeError("This is a zipped project (.3mf), not plain G-code. Export plain "
                             ".gcode from your slicer, or unzip it and load the .gcode inside.")
        self.eol = b"\r\n" if data[:20000].count(b"\r\n") > 2 else b"\n"

        # Mode changes and tool changes, with their positions in the file.
        self.modes, self.stops, tools = [], [], set()
        abs_xyz, abs_e = True, True
        for m in PRESCAN.finditer(data):
            word = m.group(1)
            if word == b"G20":
                raise GcodeError("This file is in inches (G20). Only millimetre files are supported.")
            if word in (b"G90", b"G91", b"M82", b"M83"):
                if word[:1] == b"G":
                    abs_xyz = word == b"G90"
                else:
                    abs_e = word == b"M82"
                self.modes.append((m.start(1), abs_xyz, abs_e))
            elif word[:1] == b"T" and int(word[1:]) < 100:
                self.stops.append(m.start(1))
                tools.add(int(word[1:]))
            elif word in (b"M600", b"PAUSE"):
                self.stops.append(m.start(1))
        self.mode_offsets = [m[0] for m in self.modes]
        self.tools = sorted(tools)

        counts = [sum(data.count(lit) for lit in lits) for _, lits, _ in MARKERS]
        best = max(range(len(MARKERS)), key=lambda i: (counts[i], -i))
        self.marker_name, marker = "height changes", None
        if counts[best]:
            self.marker_name, marker = MARKERS[best][0], MARKERS[best][2]

        results = self._analyse(marker, workers or os.cpu_count() or 1, progress)
        progress(0.95, "Sorting layers and retractions")
        self._merge(results, marker is None)
        self._read_config()
        progress(1.0, "Ready")

    def mode_at(self, off):
        i = bisect.bisect_right(self.mode_offsets, off) - 1
        return self.modes[i][1:] if i >= 0 else (True, True)

    def _analyse(self, marker, workers, progress):
        size = len(self.data)
        jobs = [(self.path, 0, size, None, None, 0.0, True, True, marker)]
        if size >= self.PARALLEL_FROM and workers > 1:
            # Cut only just after a move that states X, Y and E outright, so
            # every slice starts from a known position.
            pieces = min(workers * 4, size // (2 * 1024 * 1024))
            jobs, prev = [], (0, None, None, 0.0)
            for i in range(1, pieces):
                target = size * i // pieces
                if target <= prev[0]:
                    continue
                for m in BOUNDARY.finditer(self.data, self.data.find(b"\n", target) + 1, min(size, target + 2000000)):
                    if self.mode_at(m.start())[0]:
                        jobs.append((prev, m.end()))
                        prev = (m.end(), float(m.group(1)), float(m.group(2)), float(m.group(3)))
                        break
            jobs.append((prev, size))
            jobs = [(self.path, p[0], stop, p[1], p[2], p[3]) + self.mode_at(p[0] - 1) + (marker,)
                    for p, stop in jobs]
        if len(jobs) == 1:
            progress(0.15, "Reading moves")
            return [analyse_chunk(*jobs[0])]
        try:
            out = [None] * len(jobs)
            ctx = multiprocessing.get_context("spawn")
            with ProcessPoolExecutor(min(workers, len(jobs)), mp_context=ctx) as pool:
                futures = {pool.submit(analyse_chunk, *job): i for i, job in enumerate(jobs)}
                for done, fut in enumerate(as_completed(futures), 1):
                    out[futures[fut]] = fut.result()
                    progress(0.05 + 0.9 * done / len(jobs), "Reading moves on %d cores" % min(workers, len(jobs)))
            return out
        except Exception:  # process pool unavailable: do the same work here, just slower
            out = []
            for i, job in enumerate(jobs):
                progress(0.05 + 0.9 * i / len(jobs), "Reading moves")
                out.append(analyse_chunk(*job))
            return out

    def _merge(self, results, by_height):
        raw, events = [], []
        z_base, cum_base, net_base, pending = 0.0, 0.0, 0.0, None

        def real(z, known):
            return z if known else z_base + z

        for r in results:
            fp = r["first_print"]
            if pending is not None and fp and not (r["layers"] and r["layers"][0][0] < fp[0]):
                raw.append((pending, fp[0], real(fp[1], fp[2]), cum_base + fp[3]))
                pending = None
            for off, poff, z, known, cum in r["layers"]:
                raw.append((off, poff, real(z, known), cum_base + cum))
                pending = None
            if r["pending"] is not None:
                pending = r["pending"]
            events.extend((o, k, d, cum_base + c, e, net_base + n) for o, k, d, c, e, n in r["events"])
            z_base = real(*r["end_z"])
            cum_base += r["cum"]
            net_base += r["net"]
        self.total_cum = cum_base

        # A marker repeated at the same height belongs to the layer that is
        # already open: the first one is the real layer change.
        self.layers = []
        run, top = 1, -1e9
        for off, poff, z, cum in raw:
            if self.layers and abs(self.layers[-1].z - z) < 1e-4:
                continue
            if self.layers and z < self.layers[-1].z - 1.0:
                run += 1
            layer = Layer(off, poff, round(z, 4), cum)
            top = max(top, z)
            layer.run, layer.max_z = run, top
            m = re.search(rb"\n; ?(?:Z|Z_HEIGHT): ?([\d.]+)", self.data[off:off + 400])
            if m and not by_height:
                layer.slicer_z = float(m.group(1))
            self.layers.append(layer)
        if not self.layers:
            raise GcodeError("No printed layers were found in this file. Is it a 3D-printing G-code file?")
        for a, b in zip(self.layers, self.layers[1:]):
            a.end = b.off
        stop = self.data.find(b"; EXECUTABLE_BLOCK_END", self.layers[-1].off)
        self.layers[-1].end = stop if stop > 0 else len(self.data)
        self.runs = run
        self.has_offset = any(l.slicer_z is not None and abs(l.slicer_z - l.z) > 0.0011 for l in self.layers)

        self.retractions, self.skipped = [], 0
        cyc, owed = None, 0.0
        first = self.layers[0].off

        def close(cum, off):
            cyc.travel, cyc.end_off = cum - cyc.cum, off
            i = bisect.bisect_left(self.stops, cyc.off)
            if cyc.off < first:
                pass                                    # part of the start routine
            elif i < len(self.stops) and self.stops[i] < off:
                self.skipped += 1                       # filament change: leave alone
            else:
                self.retractions.append(cyc)

        # Each filament keeps its own running length, so that printing with one
        # tool does not count as feeding the filament in another.
        tool, spool, spools, stored, since = None, 0, 0, {}, 0.0
        self.filament_start = {}

        for off, kind, de, cum, e, net in events:
            if kind == FILAMENT:
                if de == tool:
                    continue
                stored[tool, spool] = stored.get((tool, spool), 0.0) + net - since
                since = net
                if de < 0:
                    spools += 1
                    spool = spools
                else:
                    tool = de
                continue
            pos = stored.get((tool, spool), 0.0) + net - since
            if off >= first:
                self.filament_start.setdefault((tool, spool), pos)
            if kind == NEG or kind == FW_RETRACT:
                if cyc is None:
                    cyc, owed = Retraction(off, cum, kind == FW_RETRACT, (tool, spool), pos), 0.0
                cyc.neg.append(off)
                cyc.length -= de
                owed -= de
            elif cyc is None:
                continue
            elif kind == PRIME or kind == FW_PRIME:
                cyc.primes.append((off, e))
                owed -= de
                if kind == FW_PRIME or owed <= 1e-4:
                    close(cum, off)
                    cyc = None
            else:                                       # printing again
                if cyc.primes:
                    close(cum, cyc.primes[-1][0])
                else:
                    self.skipped += 1
                cyc = None

    def _read_config(self):
        """Slicer settings stored as '; key = value' comments."""
        self.config = {}
        head = self.data[:self.layers[0].off][:3000000]
        for part in (head, self.data[max(0, len(self.data) - 400000):]):
            for k, v in re.findall(rb"^; ([a-z][a-z0-9_ ]*?) = ([^\r\n]*)", part, re.M):
                self.config[k.decode()] = v.decode("utf-8", "replace").strip()

    def nearest_layer(self, z):
        return min(range(len(self.layers)), key=lambda i: (abs(self.layers[i].z - z), i))

    def layer_after(self, z):
        """The first layer still to print when the print is z mm high; len(layers) if there is none."""
        if abs(z) < abs(self.layers[0].z - z):          # nearer the bed than the first layer
            return 0
        return self.nearest_layer(z) + 1

    def layer_height_near(self, i):
        for a, b in ((i - 1, i), (i, i + 1)):
            if 0 <= a and b < len(self.layers) and self.layers[b].z > self.layers[a].z:
                return self.layers[b].z - self.layers[a].z
        return 0.2


class Extrusion:
    """One extruding move of a layer, with the machine state just before it."""
    __slots__ = ("off", "pts", "z", "e", "f", "kind")

    def __init__(self, off, pts, z, e, f, kind):
        self.off, self.pts, self.z, self.e, self.f, self.kind = off, pts, z, e, f, kind


WALK = re.compile(rb"^[ \t]*(?:((?:G0*[0-3](?![\d.])|G9[0-2](?![\d.])|M8[23](?!\d))[^\r\n;]*)|"
                  rb"; ?(?:TYPE|FEATURE): ?([^\r\n]*))", re.M)


def layer_extrusions(gf, index):
    """Every extruding move of one layer, in print order."""
    layer = gf.layers[index]

    def walk(start):
        abs_xyz, abs_e = gf.mode_at(start - 1)
        x = y = z = e = f = None
        kind, out = "", []
        for m in WALK.finditer(gf.data, start, layer.end):
            if m.group(1) is None:
                kind = m.group(2).decode("utf-8", "replace").strip()
                continue
            w = {k.decode(): float(v) for k, v in WORD.findall(m.group(1))}
            if "M" in w:
                abs_e = w["M"] == 82
                continue
            code = w["G"]
            if code in (90, 91):
                abs_xyz = code == 90
                continue
            if code == 92:
                x, y, z, e = w.get("X", x), w.get("Y", y), w.get("Z", z), w.get("E", e)
                continue

            def target(cur, key):
                if key not in w:
                    return cur
                return w[key] if abs_xyz else (None if cur is None else cur + w[key])

            nx, ny, nz = target(x, "X"), target(y, "Y"), target(z, "Z")
            de, ne = 0.0, e
            if "E" in w:
                if abs_e:
                    ne = w["E"]
                    de = 0.0 if e is None else ne - e
                else:
                    de, ne = w["E"], (e or 0.0) + w["E"]
            if de > EPS and m.start() >= layer.off and ("X" in w or "Y" in w or code > 1):
                if None in (x, y, nx, ny):
                    if start > 0:
                        return None
                else:
                    pts = [(x, y), (nx, ny)]
                    if code > 1:
                        pts = arc_points(x, y, nx, ny, w, code == 2)
                    if path_length(pts) > 0:
                        if start > 0 and (z is None or f is None):
                            return None
                        out.append(Extrusion(m.start(), pts, z, e or 0.0, f or 1800.0, kind))
            x, y, z, e = nx, ny, nz, ne
            f = w.get("F", f)
        return out

    # Start one layer early so position, height and feedrate are all known.
    # Read from the top of the file only in the rare case where they are not.
    start = gf.layers[index - 1].off if index else 0
    result = walk(start)
    if result is None or (not result and start):
        result = walk(0)
    if not result:
        raise GcodeError("No extrusion moves were found in this layer.")
    return result


# =============================================================================
# 2. SETTINGS
# =============================================================================
PAIR = re.compile(r"""([A-Za-z_]\w*)\s*=\s*("[^"]*"|'[^']*'|[^\s;]+)""")
LETTER = re.compile(r"([A-Za-z])\s*([-+]?(?:\d+\.?\d*|\.\d+))?")

# Settings that carry on from where they were set. The value is the parameter
# that tells separate copies apart (fan number, extruder name...).
STICKY = {
    "M106": "P", "M201": None, "M203": None, "M204": None, "M205": None, "M566": None, "M207": None,
    "M208": None, "M220": None, "M221": "T", "M572": "D", "M593": None, "M900": "T", "M200": "T",
    "M413": None, "M420": None, "M73": None, "M141": None, "M412": None, "G17": None,
    "SET_VELOCITY_LIMIT": None, "SET_PRESSURE_ADVANCE": "EXTRUDER", "SET_RETRACTION": None,
    "SET_GCODE_OFFSET": None, "SET_FAN_SPEED": "FAN", "SET_INPUT_SHAPER": None,
    "SET_TMC_CURRENT": "STEPPER", "SET_PRINT_STATS_INFO": None, "BED_MESH_PROFILE": None,
    "SKEW_PROFILE": None, "SET_SKEW": None, "SET_FILAMENT_SENSOR": "SENSOR",
    "SET_EXTRUDER_ROTATION_DISTANCE": "EXTRUDER", "ACTIVATE_EXTRUDER": None,
    "SET_HEATER_TEMPERATURE": "HEATER",
}
FANS = ("M106", "SET_FAN_SPEED")
MODES = {"G90", "G91", "M82", "M83", "G21", "G92", "G10", "G11", "M117", "M118", "M105", "M400", "G4", "M115"}
LEVELLING = ("G29", "BED_MESH_CALIBRATE", "G32", "QUAD_GANTRY_LEVEL", "Z_TILT_ADJUST")


def number(text):
    try:
        return float(text)
    except (TypeError, ValueError):
        return None


def fmt(v, places=3):
    s = ("%.*f" % (places, v)).rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


class Settings:
    """Replays the non-movement commands and remembers what is in force."""

    def __init__(self):
        self.sticky = OrderedDict()     # (command, id) -> {param: value}, oldest change first
        self.nozzle = {}                # tool number, or None when not stated -> (temp, source)
        self.bed = self.chamber = None  # (temp, source)
        self.tool = None
        self.defines = []
        self.object = None
        self.m486_t = self.m486_s = None
        self.heated_by = {"nozzle": set(), "bed": set()}    # commands the file uses to set temperatures
        self.probed = self.mesh_hint = None     # probing command; mesh named in a start macro
        self.removed = OrderedDict()
        self.notes = OrderedDict()

    def copy(self):
        new = Settings()
        new.sticky = OrderedDict((k, dict(v)) for k, v in self.sticky.items())
        new.nozzle, new.defines = dict(self.nozzle), list(self.defines)
        new.heated_by = {k: set(v) for k, v in self.heated_by.items()}
        new.removed, new.notes = OrderedDict(self.removed), OrderedDict(self.notes)
        for k in ("bed", "chamber", "tool", "object", "m486_t", "m486_s", "probed", "mesh_hint"):
            setattr(new, k, getattr(self, k))
        return new

    def feed(self, data, start, end, startup_end=0):
        for m in COMMAND.finditer(data, start, end):
            line = m.group(1).decode("utf-8", "replace").split(";", 1)[0].strip()
            if line:
                self.command(line, m.start() < startup_end)
        return self

    def _keep(self, name, ident, params, replace=False):
        key = (name, params.get(ident) if ident else None)
        old = {} if replace else self.sticky.pop(key, {})
        self.sticky.pop(key, None)
        old.update(params)
        self.sticky[key] = old          # newest last, so conflicting commands replay in order

    def command(self, line, startup=False):
        word = re.match(r"[GMTgmt]\d+(?:\.\d+)?|\S+", line).group(0)
        name, rest = word.upper(), line[len(word):]
        if re.match(r"^[GMT]\d", name):
            letters = OrderedDict((k.upper(), v) for k, v in LETTER.findall(rest))
            num = {k: number(v) for k, v in letters.items() if v}
            if name[0] == "T":
                if int(float(name[1:])) < 100:
                    self.tool = int(float(name[1:]))
                return
            if name in ("M104", "M109"):
                self.heated_by["nozzle"].add(name)
                t = num.get("S", num.get("R"))
                tool = int(num["T"]) if "T" in num else None
                if t is not None and (t > 0 or tool is not None):
                    self.nozzle[tool] = (t, line)
                return
            if name in ("M140", "M190"):
                self.heated_by["bed"].add(name)
                t = num.get("S", num.get("R"))
                if t is not None:
                    self.bed = (t, line)
                return
            if name in ("M141", "M191"):
                if num.get("S") is not None:
                    self._keep("M141", None, OrderedDict(S=letters["S"]), True)
                return
            if name == "M107":
                name, letters["S"] = "M106", "0"
            if name == "M486":
                self.m486_t = letters.get("T") or self.m486_t
                self.m486_s = letters.get("S") or self.m486_s
                return
            if name in STICKY:
                if name == "M204":
                    old = self.sticky.get((name, None))
                    if old:
                        for k in (("P", "T", "R") if "S" in letters else ("S",)):
                            old.pop(k, None)
                self._keep(name, STICKY[name], letters, name in ("M106", "M73", "M420"))
                return
            if name == "G92" and any(num.get(k) for k in "XYZ"):
                self.notes["g92"] = ("The original file shifts its coordinates with '%s'. That shift is not "
                                     "repeated here, so check the resume position carefully." % line)
            if name in LEVELLING:
                self._probed(name, line)
            if startup and name not in MODES:
                self.removed[name] = line
            return

        params = OrderedDict((k.upper(), v) for k, v in PAIR.findall(rest))
        if name == "EXCLUDE_OBJECT_DEFINE":
            self.defines.append(line)
        elif name == "EXCLUDE_OBJECT_START":
            self.object = line
        elif name == "EXCLUDE_OBJECT_END":
            self.object = None
        elif name == "BED_MESH_CLEAR":
            self.sticky.pop(("BED_MESH_PROFILE", None), None)
            self.probed = None
        elif name == "SET_HEATER_TEMPERATURE" and params.get("HEATER", "").lower() in ("extruder", "heater_bed"):
            t = number(params.get("TARGET"))
            self.heated_by["bed" if params["HEATER"].lower() == "heater_bed" else "nozzle"].add(name)
            if t and params["HEATER"].lower() == "extruder":
                self.nozzle[None] = (t, line)
            elif t is not None and params["HEATER"].lower() == "heater_bed":
                self.bed = (t, line)
        elif name == "TEMPERATURE_WAIT":
            pass
        elif name in STICKY:
            if name in ("BED_MESH_PROFILE", "SKEW_PROFILE") and "LOAD" not in params:
                return
            if name == "SET_GCODE_OFFSET":
                if any(k.endswith("_ADJUST") for k in params):
                    self.notes["adjust"] = ("The original file nudges its offset with '%s'. Relative nudges are not "
                                            "repeated, because the printer may still be holding them." % line)
                params = OrderedDict((k, v) for k, v in params.items() if k in ("X", "Y", "Z", "E"))
                if not params:
                    return
            self._keep(name, STICKY[name], params)
        else:
            self._macro_temperatures(name, params)
            if name in LEVELLING:
                self._probed(name, line)
            if startup:
                self.removed[name] = line

    def _probed(self, name, line):
        """The file levels or probes the bed itself, replacing any mesh loaded earlier."""
        if name in ("G29", "BED_MESH_CALIBRATE"):
            self.sticky.pop(("BED_MESH_PROFILE", None), None)
            self.probed = line

    def _macro_temperatures(self, name, params):
        """START_PRINT EXTRUDER_TEMP=245 BED_TEMP=40 and its many variants."""
        for key, value in params.items():
            if re.search(r"^(BED_?)?MESH(_?(NAME|PROFILE))?$", key) and re.search(r"[A-Za-z]", value):
                self.mesh_hint = value.strip("\"'")
            t = number(value.strip("\"'"))
            if t is None or re.search(r"SOAK|TIME|WAIT|MESH|TYPE|SIZE|DIAM|STANDBY|PROBE|PREHEAT", key):
                continue
            source = "%s %s=%s" % (name, key, value)
            if "CHAMBER" in key:
                if t > 0:
                    self.chamber = (t, source)
            elif "BED" in key:
                if 0 <= t <= 200:
                    self.bed = (t, source)
            elif re.search(r"EXTRUDER|HOTEND|NOZZLE|^TOOL_?TEMP|^TEMP$|^PRINT_TEMP", key) and 150 <= t <= 550:
                self.nozzle[None] = (t, source)

    # --- answers -------------------------------------------------------------
    def nozzle_temp(self, config=None):
        """(temperature, source, tool number or None) for the active tool."""
        if self.tool in self.nozzle:
            return self.nozzle[self.tool] + (self.tool,)
        if None in self.nozzle:
            return self.nozzle[None] + (None,)
        if self.nozzle:
            tool = sorted(self.nozzle)[0]
            return self.nozzle[tool] + (tool,)
        for key in ("nozzle_temperature", "temperature", "first_layer_temperature"):
            t = number((config or {}).get(key, "").split(",")[0])
            if t:
                return t, "slicer setting '%s'" % key, None
        return None, "not found", None

    def bed_temp(self, config=None):
        if self.bed:
            return self.bed
        config = config or {}
        plate = {"Cool Plate": "cool_plate_temp", "Engineering Plate": "eng_plate_temp",
                 "High Temp Plate": "hot_plate_temp", "Textured PEI Plate": "textured_plate_temp"}
        for key in (plate.get(config.get("curr_bed_type")), "bed_temperature", "hot_plate_temp",
                    "first_layer_bed_temperature"):
            t = number(config.get(key, "").split(",")[0]) if key else None
            if t is not None:
                return t, "slicer setting '%s'" % key
        return None, "not found"

    def fan_percent(self):
        p = self.sticky.get(("M106", None)) or self.sticky.get(("M106", "0"))
        s = number((p or {}).get("S"))
        return None if s is None else s / 2.55 if s > 1 or s == 0 else s * 100

    def lines(self, fans):
        out = []
        for (name, _), params in self.sticky.items():
            if (name in FANS) != fans:
                continue
            if re.match(r"^[GM]\d", name):
                out.append(" ".join([name] + [k + (v or "") for k, v in params.items()]))
            else:
                out.append(" ".join([name] + ["%s=%s" % kv for kv in params.items()]))
        return out


# =============================================================================
# 3. RETRACTIONS
# =============================================================================
# Travel distance in 10 mm groups, ten to a page, up to 1 m. Longer ones are only counted.
BUCKETS = ["Under 10mm"] + ["%d-%dmm" % (a, a + 10) for a in range(10, 1000, 10)]
PAGE_SIZE = 10


def bucket_of(travel):
    return min(len(BUCKETS), int(travel // 10))


class RetractionPlan:
    """Which retractions stay in the file and which are taken out."""
    MARGIN = 0.1            # extra filament, in mm, before a section counts as fresh

    def __init__(self, gf):
        self.items = gf.retractions
        self.start = gf.filament_start
        self.removed = set()
        self._cache = {}

    def _cached(self, key, func):
        if key not in self._cache:
            self._cache[key] = func()
        return self._cache[key]

    def remove(self, numbers):
        self.removed.update(numbers)
        self._cache.clear()

    def restore(self):
        self.removed.clear()
        self._cache.clear()

    def kept(self):
        return self._cached("kept", lambda: [i for i in range(len(self.items)) if i not in self.removed])

    # --- by travel distance --------------------------------------------------
    def bucket_counts(self):
        def count():
            counts = [0] * (len(BUCKETS) + 1)      # the last one is "further than 1 m"
            for i in self.kept():
                counts[bucket_of(self.items[i].travel)] += 1
            return counts
        return self._cached("buckets", count)

    def trim(self, buckets):
        gone = [i for i in self.kept() if bucket_of(self.items[i].travel) in buckets]
        self.remove(gone)
        return len(gone)

    # --- by filament extruded ------------------------------------------------
    def gaps(self, kept=None):
        """Filament extruded since the previous retraction, for each one still in place."""
        out, last = [], dict(self.start)
        for i in (self.kept() if kept is None else kept):
            r = self.items[i]
            out.append(max(0.0, r.pos - last.get(r.filament, r.pos)))
            last[r.filament] = r.pos
        return out

    def average(self, kept=None):
        if kept is None:
            return self._cached("average", lambda: self.average(self.kept()))
        g = self.gaps(kept)
        return sum(g) / len(g) if g else 0.0

    def plan_average(self, desired):
        """Retractions to remove so the average gap gets as close as possible to `desired`.

        Always takes the retraction with the least extrusion before it, then
        adds its gap to the next one. Places where many retractions share very
        little extrusion are therefore thinned out first.
        """
        kept = self.kept()
        if len(kept) < 2 or desired <= 0:
            return []
        gaps = self.gaps(kept)
        n = len(kept)
        surplus = n - max(1, min(n, int(round(sum(gaps) / desired))))
        nxt, prv, last = [-1] * n, [-1] * n, {}
        for i, number_ in enumerate(kept):
            key = self.items[number_].filament
            if key in last:
                nxt[last[key]], prv[i] = i, last[key]
            last[key] = i
        alive = [True] * n
        # The last retraction of each filament stays, so the total is unchanged.
        heap = [(g, i) for i, g in enumerate(gaps) if nxt[i] >= 0]
        heapq.heapify(heap)
        gone = []
        while surplus > 0 and heap:
            g, i = heapq.heappop(heap)
            if not alive[i] or g != gaps[i]:
                continue                                    # outdated entry
            alive[i] = False
            gone.append(kept[i])
            surplus -= 1
            j = nxt[i]
            gaps[j] += g
            prv[j] = prv[i]
            if prv[i] >= 0:
                nxt[prv[i]] = j
            if nxt[j] >= 0:
                heapq.heappush(heap, (gaps[j], j))
        return gone

    # --- AUTO-FIX ------------------------------------------------------------
    def section(self, i, at_least):
        """Length of filament that retraction i drags back through the gear."""
        return max(self.items[i].length, at_least)

    def worst(self, at_least=0.0):
        """The most times any one section of filament is retracted."""
        def count():
            seen, worst = {}, 0
            for i in self.kept():
                r = self.items[i]
                line = seen.setdefault(r.filament, [])
                line.append(max(r.pos, line[-1]) if line else r.pos)
                worst = max(worst, len(line) - bisect.bisect_right(line, line[-1] - self.section(i, at_least) + EPS))
            return worst
        return self._cached(("worst", at_least), count)

    def plan_autofix(self, limit, at_least=0.0):
        """Retractions to remove so no section of filament is retracted more than `limit` times.

        A retraction of length L works the last L mm of filament. It may stay
        only if fewer than `limit` earlier ones reached into that same section;
        otherwise it goes, until L + 0.1 mm has been extruded since the oldest.
        Works from the retractions still in the file; planning removes nothing.
        """
        return self._cached(("autofix", limit, at_least), lambda: self._plan_autofix(limit, at_least))

    def _plan_autofix(self, limit, at_least):
        seen, gone = {}, []
        for i in self.kept():
            r = self.items[i]
            line = seen.setdefault(r.filament, [])
            if len(line) >= limit and r.pos - line[-limit] < self.section(i, at_least) + self.MARGIN - EPS:
                gone.append(i)
            else:
                line.append(r.pos)
        return gone


# --- analysis ----------------------------------------------------------------
def find_sections(gf, plan, at_least, fewest):
    """The most worked stretches of filament, layer by layer, worst layer first.

    A section is a run of retractions that all pull the same bit of filament
    back past the gear. It belongs to the layer where its last retraction is.
    Returns [(layer number, highest count, [[retraction numbers], ...])], with
    each layer's sections in print order. No retraction is in two sections of
    the same layer.
    """
    offs = [layer.off for layer in gf.layers]
    order, fed, layers = {}, {}, {}
    for i in plan.kept():
        item = plan.items[i]
        numbers, line = order.setdefault(item.filament, []), fed.setdefault(item.filament, [])
        numbers.append(i)
        line.append(max(item.pos, line[-1]) if line else item.pos)
        first = bisect.bisect_right(line, line[-1] - plan.section(i, at_least) + EPS)
        count = len(line) - first
        if count >= fewest:
            layers.setdefault(bisect.bisect_right(offs, item.off) - 1, []).append((-count, first, len(line), item.filament))
    out = []
    for layer, found in layers.items():
        found.sort(key=lambda f: f[:3])
        used, sections = set(), []
        for _, first, stop, filament in found:
            numbers = order[filament]
            # Longer runs were taken first, so a clash always shows at one of the ends.
            if numbers[first] in used or numbers[stop - 1] in used:
                continue
            run = numbers[first:stop]
            used.update(run)
            sections.append(run)
        sections.sort()
        out.append((layer, -found[0][0], sections))
    out.sort(key=lambda row: (-row[1], row[0]))
    return out


class Move:
    """One XY move, for playback."""
    __slots__ = ("off", "pts", "prints", "length")

    def __init__(self, off, pts, prints):
        self.off, self.pts, self.prints, self.length = off, pts, prints, path_length(pts)


def nozzle_path(gf, start, end):
    """Every XY move between two places in the file, printing or not, in order."""
    before = max(0, bisect.bisect_right([l.off for l in gf.layers], start) - 2)
    begin = gf.layers[before].off if start > gf.layers[0].off else 0
    abs_xyz, abs_e = gf.mode_at(begin - 1)
    x = y = e = None
    out = []
    for m in WALK.finditer(gf.data, begin, end):
        if m.group(1) is None:
            continue
        w = {k.decode(): float(v) for k, v in WORD.findall(m.group(1))}
        if "M" in w:
            abs_e = w["M"] == 82
            continue
        code = w["G"]
        if code in (90, 91):
            abs_xyz = code == 90
            continue
        if code == 92:
            x, y, e = w.get("X", x), w.get("Y", y), w.get("E", e)
            continue
        de = 0.0
        if "E" in w:
            de = w["E"] if not abs_e else 0.0 if e is None else w["E"] - e
            e = w["E"] if abs_e else e
        if "X" not in w and "Y" not in w and code < 2:
            continue
        if abs_xyz:
            nx, ny = w.get("X", x), w.get("Y", y)
        else:
            nx = None if x is None else x + w.get("X", 0.0)
            ny = None if y is None else y + w.get("Y", 0.0)
        if None not in (x, y, nx, ny) and m.start() >= start:
            pts = arc_points(x, y, nx, ny, w, code == 2) if code > 1 else [(x, y), (nx, ny)]
            move = Move(m.start(), pts, de > EPS)
            if move.length > 0:
                out.append(move)
        x, y = nx, ny
    return out


def pick_layers(found, heights, near=None, reach=1.0, within=5, sort="retractions"):
    """Filter and order the rows from find_sections.

    With a height, only layers within `reach` mm of it are kept, and of those
    only the ones whose highest count is within `within` of the highest there.
    sort is "retractions", "sections" or "closest"; closeness settles ties.
    """
    rows = list(found)
    if near is not None:
        rows = [row for row in rows if abs(heights[row[0]] - near) <= reach + 1e-6]
        top = max([row[1] for row in rows], default=0)
        rows = [row for row in rows if row[1] >= top - within]

    def order(row):
        away = abs(heights[row[0]] - near) if near is not None else 0.0
        away = round(away, 4)
        return {"retractions": (-row[1], away, -len(row[2]), row[0]), "sections": (-len(row[2]), away, -row[1], row[0]),
                "closest": (away, -row[1], row[0])}[sort]
    return sorted(rows, key=order)


# --- saved adjustments -------------------------------------------------------
def program_folder():
    """The folder holding the .exe, or this script when it isn't built."""
    return os.path.dirname(os.path.abspath(sys.executable if getattr(sys, "frozen", False) else __file__))


def recipe_path():
    return os.path.join(program_folder(), "retraction_settings.json")


def save_recipe(recipe):
    """recipe: groups (list of group numbers), average, maximum and length (numbers or None)."""
    try:
        with open(recipe_path(), "w", encoding="utf-8") as fh:
            json.dump({"about": "Retraction adjustments saved by %s. Applied in this order." % APP,
                       "1_remove_travel_groups_starting_at_mm": [g * 10 for g in sorted(recipe["groups"])],
                       "2_desired_average_extrusion_mm": recipe["average"],
                       "3_maximum_retractions_per_section": recipe["maximum"],
                       "retraction_length_mm": recipe["length"]}, fh, indent=2)
    except OSError as err:
        raise GcodeError("The settings could not be saved in %s (%s). Move the program to a folder you can write to, "
                         "such as Documents." % (program_folder(), err.strerror))


def load_recipe():
    try:
        with open(recipe_path(), encoding="utf-8") as fh:
            d = json.load(fh)

        def positive(key, kind):
            v = d.get(key)
            if v is None:
                return None
            v = kind(v)
            if not 0 < v < 1e6:
                raise ValueError(key)
            return v
        groups = {int(mm) // 10 for mm in d.get("1_remove_travel_groups_starting_at_mm") or []}
        if not groups <= set(range(len(BUCKETS))):
            raise ValueError("groups")
        return dict(groups=groups, average=positive("2_desired_average_extrusion_mm", float),
                    maximum=positive("3_maximum_retractions_per_section", int),
                    length=positive("retraction_length_mm", float))
    except (OSError, ValueError, TypeError, AttributeError):
        raise GcodeError("The saved retraction settings (%s) can't be read. Save them again from RETRACTION ADJUST."
                         % os.path.basename(recipe_path()))


def describe_recipe(recipe):
    """The saved steps in words, in the order they are applied."""
    out, groups = [], sorted(recipe["groups"])
    if groups:
        spans, start = [], groups[0]
        for g, following in zip(groups, groups[1:] + [None]):
            if following != g + 1:
                spans.append("%d-%dmm" % (start * 10, g * 10 + 10))
                start = following
        out.append("Remove retractions that travel " + ", ".join(spans))
    if recipe["average"]:
        out.append("Raise the average extrusion between retractions to %s mm" % fmt(recipe["average"]))
    if recipe["maximum"]:
        out.append("AUTO-FIX to at most %d retractions over a filament section" % recipe["maximum"])
    return ["%d. %s" % (n, text) for n, text in enumerate(out, 1)]


def apply_recipe(gf, plan, recipe):
    """Work the saved steps through a plan, each on what the one before left. Returns the count removed."""
    plan.restore()
    if recipe["groups"]:
        plan.trim(recipe["groups"])
    if recipe["average"]:
        plan.remove(plan.plan_average(recipe["average"]))
    if recipe["maximum"] and plan.kept():
        length = recipe["length"] or number(fmt(typical_retraction(gf), 2))
        if not length and any(r.firmware for r in gf.retractions):
            raise GcodeError("This file uses firmware retraction, so AUTO-FIX needs a retraction length. Enter it under "
                             "Advanced Retraction Reduction and save the settings again.")
        plan.remove(list(plan.plan_autofix(recipe["maximum"], length)))
    return len(plan.removed)


def adjusted_path(source):
    """<name>_adj.gcode beside the program, numbered if that name is taken."""
    stem, ext = os.path.splitext(os.path.basename(source))
    path, n = os.path.join(program_folder(), stem + "_adj" + ext), 2
    while os.path.exists(path):
        path, n = os.path.join(program_folder(), "%s_adj_%d%s" % (stem, n, ext)), n + 1
    return path


def adjust_and_save(gf, recipe):
    """Apply saved settings to a loaded file and save the result. Returns (plan, path)."""
    plan = RetractionPlan(gf)
    apply_recipe(gf, plan, recipe)
    path = adjusted_path(gf.path)
    try:
        write_trimmed(gf, path, plan.removed)
    except OSError as err:
        raise GcodeError("%s could not be saved in %s (%s)." % (os.path.basename(path), program_folder(), err.strerror))
    return plan, path


MOVE_LINE = re.compile(rb"^[ \t]*(G0*[0-3](?![\d.])[^\r\n;]*)", re.M)


def describe_retraction(gf, item):
    """The moves made during one retraction, re-read from the file for checking by eye."""
    data, off = gf.data, item.off
    stop = data.find(b"\n", item.end_off)
    stop = len(data) if stop < 0 else stop
    x = y = None
    if gf.mode_at(off)[0]:
        for m in reversed(list(MOVE_LINE.finditer(data, data.rfind(b"\n", 0, max(0, off - 20000)) + 1, off))):
            w = dict(WORD.findall(m.group(1)))
            x = float(w[b"X"]) if x is None and b"X" in w else x
            y = float(w[b"Y"]) if y is None and b"Y" in w else y
            if x is not None and y is not None:
                break
    x0, y0, moves = x, y, 0
    for m in MOVE_LINE.finditer(data, off, stop):
        w = {k.decode(): float(v) for k, v in WORD.findall(m.group(1))}
        if "X" in w or "Y" in w:
            absolute = gf.mode_at(m.start())[0]
            nx = w.get("X", x) if absolute else (None if x is None else x + w.get("X", 0))
            ny = w.get("Y", y) if absolute else (None if y is None else y + w.get("Y", 0))
            moves += (nx, ny) != (x, y) or w["G"] > 1
            x, y = nx, ny
        elif w["G"] > 1:
            moves += 1
    straight = None if None in (x0, y0, x, y) else math.hypot(x - x0, y - y0)
    return dict(off=off, layer=bisect.bisect_right([l.off for l in gf.layers], off), travel=item.travel,
                straight=straight, moves=moves, code=data[off:stop].decode("utf-8", "replace").replace("\r", ""))


def edits_for(gf, removed, from_off=0):
    """Line edits, as sorted (offset, what, E value), that take the retractions out."""
    edits = []
    for i in removed:
        r = gf.retractions[i]
        if r.off < from_off:
            continue
        if r.firmware:
            edits += [(o, "drop", None) for o in r.neg] + [(o, "drop", None) for o, _ in r.primes]
            continue
        edits += [(o, "strip", None) for o in r.neg]
        for o, e in r.primes:
            # With absolute extrusion the counter still has to end up where the
            # original left it, or the next move would push the whole difference.
            edits.append((o, "prime", e if gf.mode_at(o)[1] else None))
    edits.sort()
    return edits


E_WORD = re.compile(rb"\s*E\s*[-+]?(?:\d+\.?\d*|\.\d+)")


def apply_edits(data, start, end, edits, eol):
    out, pos = [], start
    for off, what, e in edits:
        stop = data.find(b"\n", off, end)
        stop = end if stop < 0 else stop + 1
        out.append(data[pos:off])
        pos = stop
        if what != "drop":
            code = E_WORD.sub(b"", data[off:stop].split(b";", 1)[0].strip())
            if re.search(rb"[XYZF]\s*[-+.\d]", code):       # a move or a feedrate is left: keep that
                out.append(code + eol)
            if e is not None:
                out.append(b"G92 E" + fmt(e, 5).encode() + eol)
    out.append(data[pos:end])
    return b"".join(out)


# =============================================================================
# 4. WRITER
# =============================================================================
class Options:
    def __init__(self, nozzle, bed, fan=None, lift=5.0, purge=2.0):
        self.nozzle, self.bed, self.fan = nozzle, bed, fan      # fan: percent, None = as in the file
        self.lift, self.purge = lift, purge


def typical_retraction(gf):
    lengths = sorted(r.length for r in gf.retractions if not r.firmware)
    return min(lengths[len(lengths) // 2], 10.0) if lengths else 0.0


def copy_of_retraction(gf):
    """(retract line, re-prime line) in the style of this file's own retractions."""
    length = typical_retraction(gf)
    if not length:
        if gf.retractions:
            return "G10 ; firmware retraction, as in the original", "G11"
        return "G1 E-2 F1800", "G1 E2 F1800"

    def speed(offsets):
        for off in offsets:
            code = gf.data[off:gf.data.find(b"\n", off)].split(b";", 1)[0]
            m = re.search(rb"F\s*" + N, code)
            if m and not re.search(rb"[XY]", code):
                return float(m.group(1))
        return None

    out = back = None
    for r in sorted((r for r in gf.retractions if not r.firmware), key=lambda r: abs(r.length - length))[:50]:
        out = out or speed(r.neg)
        back = back or speed(o for o, _ in r.primes)
    out = out or back or 1800.0
    return ("G1 E-%s F%s ; same retraction as the rest of the file" % (fmt(length, 4), fmt(out)),
            "G1 E%s F%s" % (fmt(length, 4), fmt(back or out)))


def heat_lines(st, heater, target, tool=""):
    """Set one heater and wait for it, with a single command in the file's own style.

    M109 and M190 already set the temperature, so M104 and M140 are not needed
    as well. A file that only ever uses Klipper's SET_HEATER_TEMPERATURE gets
    that, plus the separate wait which that command needs.
    """
    wait, plain, name = (("M109", "M104", "extruder") if heater == "nozzle" else ("M190", "M140", "heater_bed"))
    if st.heated_by[heater] == {"SET_HEATER_TEMPERATURE"}:
        out = ["SET_HEATER_TEMPERATURE HEATER=%s TARGET=%s" % (name, fmt(target))]
        if target:
            out.append("TEMPERATURE_WAIT SENSOR=%s MINIMUM=%s" % (name, fmt(target - 2)))
        return out
    return ["%s%s S%s" % (wait if target else plain, tool, fmt(target))]


def start_block(gf, index, k, extrusion, count, st, opt):
    """The replacement for everything between the header and the resume point."""
    layer, x = gf.layers[index], extrusion
    abs_xyz, abs_e = gf.mode_at(x.off)
    px, py = x.pts[0]
    limit = max([number(gf.config.get(key)) or 0 for key in ("printable_height", "max_print_height")])
    clear = max(layer.max_z, x.z) + opt.lift
    if limit > x.z:
        clear = min(clear, limit)
    pull, push = copy_of_retraction(gf)
    _, _, heat_tool = st.nozzle_temp(gf.config)
    tool_arg = "" if heat_tool is None else " T%d" % heat_tool

    out = ["; ===== RESUME BLOCK START - written by %s %s =====" % (APP, VERSION),
           "; Original file: %s" % os.path.basename(gf.path).encode("ascii", "replace").decode(),
           "; Resumes at layer %d of %d, nozzle Z %s, extrusion %d of %d"
           % (index + 1, len(gf.layers), fmt(x.z), k + 1, count),
           "; There is no homing here: the printer must already know where it is.",
           "; Before starting: heat the extruder to %s and the bed to %s, prime the filament, and put the"
           % (fmt(opt.nozzle), fmt(opt.bed)),
           "; nozzle 5-10 mm above the top of the print, near the start point but not over the print."]
    out += st.defines
    if st.m486_t:
        out.append("M486 T%s" % st.m486_t)
    out += ["G21 ; millimetres", "G90 ; absolute positions", "M83 ; relative extrusion while priming",
            "", "; --- stay clear of the print; no wait here if already hot ---",
            "G1 Z%s F600" % fmt(clear)]
    if opt.bed is not None:
        out += heat_lines(st, "bed", opt.bed)
    for tool, (t, _) in sorted(((k_, v) for k_, v in st.nozzle.items() if k_ is not None)):
        if tool != heat_tool:
            out.append("M104 T%d S%s" % (tool, fmt(t)))
    out += heat_lines(st, "nozzle", opt.nozzle, tool_arg)
    if st.tool is not None:
        out.append("T%d" % st.tool)
    keep = st.lines(fans=False)
    if keep:
        out += ["", "; --- settings in force at the resume point ---"] + keep
    if ("SET_TMC_CURRENT", "extruder") not in st.sticky:        # the file's own value is kept if it sets one
        out += ["", "; --- extruder motor current (optional, Klipper with TMC drivers) ---",
                "; Pausing before cancelling can leave the extruder motor on a reduced current. To set it",
                "; back, delete the ; before SET_TMC_CURRENT below and replace 0.55 with your own printer's",
                "; value: run_current in the extruder's TMC section of printer.cfg.",
                ";SET_TMC_CURRENT STEPPER=extruder CURRENT=0.55"]
    out += ["", "; --- small prime, one retraction, then move to where the print stopped ---", "G92 E0"]
    if opt.purge > 0:
        out.append("G1 E%s F150" % fmt(opt.purge))
    out.append(pull)
    out += ["G1 X%s Y%s F6000" % (fmt(px), fmt(py)), "G1 Z%s F600" % fmt(x.z)]
    out += ["", "; --- re-prime and carry on ---", push]
    fans = st.lines(fans=True)
    if opt.fan is not None:
        fans = [l for l in fans if not re.match(r"M106(?! P[1-9])", l)] + ["M106 S%d" % round(opt.fan * 2.55)]
    out += fans
    out += ["G92 E%s ; extruder counter as in the original" % fmt(x.e, 5) if abs_e else "G92 E0",
            "M82 ; absolute extrusion" if abs_e else "M83 ; relative extrusion"]
    if not abs_xyz:
        out.append("G91")

    # Labels that previews and the printer screen rely on.
    data = gf.data
    line_end = data.find(b"\n", layer.off)
    first = data[layer.off:line_end].decode("utf-8", "replace").strip()
    if first.startswith(";"):
        out.append(first)
    back = data[gf.layers[max(0, index - 1)].off:x.off]
    for tag in (rb"Z|Z_HEIGHT", rb"HEIGHT|LAYER_HEIGHT"):
        found = re.findall(rb"^; ?(?:" + tag + rb"):[^\r\n]*", back, re.M)
        if found:
            out.append(found[-1].decode("utf-8", "replace"))
    if st.object:
        out.append(st.object)
    if st.m486_s:
        out.append("M486 S%s" % st.m486_s)
    for tag in (rb"TYPE|FEATURE", rb"WIDTH|LINE_WIDTH"):
        found = re.findall(rb"^; ?(?:" + tag + rb"):[^\r\n]*", back, re.M)
        if found:
            out.append(found[-1].decode("utf-8", "replace"))
    out += ["G1 F%s" % fmt(x.f), "; ===== RESUME BLOCK END - the original file continues below ====="]
    return "\n".join(out)


def header_end(data):
    """Where the comment header stops and the original start routine begins."""
    m = re.search(rb"^; EXECUTABLE_BLOCK_START[^\n]*\n", data, re.M)
    if m:
        return m.end()
    m = ANY_COMMAND.search(data)
    return m.start() if m else 0


def write_resume(gf, path, block, extrusion, removed=()):
    head = gf.data[:header_end(gf.data)]
    edits = edits_for(gf, removed, extrusion.off)
    body = apply_edits(gf.data, extrusion.off, len(gf.data), edits, gf.eol)
    with open(path, "wb") as fh:
        fh.write(head)
        fh.write(block.replace("\n", gf.eol.decode()).encode("utf-8") + gf.eol)
        fh.write(body)
    return sum(1 for i in removed if gf.retractions[i].off >= extrusion.off)


def write_trimmed(gf, path, removed):
    with open(path, "wb") as fh:
        fh.write(apply_edits(gf.data, 0, len(gf.data), edits_for(gf, removed), gf.eol))
    return len(removed)


def mesh_note(st):
    """What happens to the bed mesh, or None when the file gives no reason to mention it."""
    profile, m420 = st.sticky.get(("BED_MESH_PROFILE", None)), st.sticky.get(("M420", None))
    same = "The same command is already in the new start block. Load that mesh before you measure the height, too."
    if profile:
        return "Bed mesh found: the original loads '%s'. %s" % (profile["LOAD"].strip("\"'"), same)
    if m420 and m420.get("S") != "0":
        return "Bed mesh found: the original turns it on with M420. " + same
    if st.probed:
        text = ("The original probes a new bed mesh (%s). That can't be repeated with a print on the bed, so it is "
                "left out. " % st.probed)
        if "MESH" not in st.probed.upper():
            return text + "Turn the existing mesh back on in the start block, for example M420 S1 on Marlin."
        params = {k.upper(): v.strip("\"'") for k, v in PAIR.findall(st.probed)}
        if params.get("ADAPTIVE", "0") != "0":
            return text + ("If the mesh was cleared, load it again in the start block with BED_MESH_PROFILE LOAD=. "
                           "Its name starts with 'adaptive-' and is listed in Fluidd or Mainsail.")
        return text + ("If the mesh was cleared, load it again in the start block, for example BED_MESH_PROFILE "
                       "LOAD=%s." % params.get("PROFILE", "default"))
    macros = [n for n in st.removed if not re.match(r"^[GM]\d", n)]
    if macros:
        return ("The original start routine (%s) is gone. If it loaded or probed a bed mesh, add the command that loads "
                "it to the start block, for example BED_MESH_PROFILE LOAD=%s."
                % (", ".join(macros[:3]), st.mesh_hint or "default"))
    return None


def checks(gf, index, st):
    """Things the user should look at before printing. Only what applies."""
    out = []
    if st.nozzle_temp(gf.config)[0] is None:
        out.append("No nozzle temperature was found in the file. Enter it on the left.")
    if st.bed_temp(gf.config)[0] is None:
        out.append("No bed temperature was found in the file. Enter it on the left.")
    out += [text for text in st.notes.values() if text]
    out.append(mesh_note(st))
    if st.chamber and ("M141", None) not in st.sticky:
        out.append("The start macro asked for a %s°C chamber. Add your printer's chamber command to the "
                   "start block if you need it." % fmt(st.chamber[0]))
    if gf.runs > 1:
        out.append("This file prints objects one after another, so heights repeat. This is pass %d of %d. "
                   "Use the arrows to reach the same height in another pass." % (gf.layers[index].run, gf.runs))
    if len(gf.tools) > 1:
        out.append("This file uses several tools or filaments. Make sure T%s is loaded before you start."
                   % (st.tool if st.tool is not None else "0"))
    return [text for text in out if text]


# =============================================================================
# 5. HAND EDITS
# =============================================================================
# The start block is rebuilt whenever a setting changes. These functions work out
# what the user changed by hand and put it back into the rebuilt block.
#
# "old" is the block as the program built it, "text" the same block after editing,
# and "new" the rebuilt one. All are lists of lines.

FIELD_COMMANDS = {"nozzle": ("M104", "M109"), "bed": ("M140", "M190"), "fan": ("M106",)}
HEATERS = {"extruder": "nozzle", "heater_bed": "bed"}
TOKEN = re.compile(r"\s*(;.*|[^\s;]+)")


def tokens(line):
    """[(name, text, start, end)] for each word of a line; a comment is one word named ';'."""
    out, seen = [], {}
    for m in TOKEN.finditer(line):
        text = m.group(1)
        if text[0] == ";":
            name = ";"
        elif not out:
            name = "command"
        elif "=" in text:
            name = text.split("=", 1)[0].upper()
        else:
            name = text[0].upper() if re.match(r"[A-Za-z][-+.\d]*$", text) else text
        seen[name] = seen.get(name, 0) + 1
        out.append((name if seen[name] == 1 else "%s#%d" % (name, seen[name]), text, m.start(1), m.end(1)))
    return out


def field_of(words):
    """The setting on the left that a line gets its value from, or None."""
    command = words[0][1].upper() if words else ""
    if command in ("SET_HEATER_TEMPERATURE", "TEMPERATURE_WAIT"):
        for name, text, _, _ in words:
            if name in ("HEATER", "SENSOR"):
                return HEATERS.get(text.split("=", 1)[1].lower())
    return next((f for f, commands in FIELD_COMMANDS.items() if command in commands), None)


def line_keys(lines):
    """A name for each built line that stays the same from one rebuild to the next."""
    keys, seen, section = [], {}, ""
    for line in lines:
        if line.startswith("; ---"):
            section = line
        words = tokens(line)
        if not words:
            name = ""
        elif words[0][0] == ";":
            name = " ".join(line.split(":")[0].split()[:2])
        else:
            ident = [w[1] for w in words[1:] if w[0] in ("FAN", "STEPPER", "HEATER", "SENSOR", "NAME", "EXTRUDER") or
                     (w[0] in "PT" and words[0][1] in ("M106", "M104", "M109", "M221"))]
            letters = ""                        # tells the prime, retract, travel and Z moves apart
            if words[0][1] in ("G0", "G1"):
                letters = "".join(w[0] + ("-" if w[1][:2] == "E-" else "") for w in words[1:] if w[0] in "XYZE")
            name = " ".join([words[0][1], letters] + ident)
        n = seen[section, name] = seen.get((section, name), 0) + 1
        keys.append((section, name, n))
    return keys


def _likeness(a, b):
    """0 if two lines can't be versions of each other, otherwise 1 to 2."""
    if not a or not b:
        return 0
    if a[0][0] != b[0][0] or (a[0][0] != ";" and a[0][1].upper() != b[0][1].upper()):
        return 0
    one, two = {t[0]: t[1] for t in a}, {t[0]: t[1] for t in b}
    if a[0][0] == ";":
        score = difflib.SequenceMatcher(None, a[0][1][:200], b[0][1][:200]).ratio()
        return 1 + score if score > 0.6 else 0
    names = set(one) | set(two)
    names.discard("command")
    if not names:
        return 2
    shared = sum(1 for n in names if n in one and n in two) + sum(1 for n in names if one.get(n) == two.get(n))
    return 1 + shared / (2.0 * len(names)) if shared else 0


def match_lines(old, text):
    """For every line of text, the number of the built line it came from, or None if the user added it."""
    origin = [None] * len(text)
    for op, a0, a1, b0, b1 in difflib.SequenceMatcher(None, old, text, autojunk=False).get_opcodes():
        if op == "equal":
            for d in range(a1 - a0):
                origin[b0 + d] = a0 + d
        elif op == "replace":
            # Pair up changed lines, in order, so the total likeness is highest.
            A, B = [tokens(l) for l in old[a0:a1]], [tokens(l) for l in text[b0:b1]]
            best = [[0.0] * (len(B) + 1) for _ in range(len(A) + 1)]
            like = [[_likeness(x, y) for y in B] for x in A]
            for i in range(len(A) - 1, -1, -1):
                for j in range(len(B) - 1, -1, -1):
                    pair = like[i][j] + best[i + 1][j + 1] if like[i][j] else 0
                    best[i][j] = max(pair, best[i + 1][j], best[i][j + 1])
            i = j = 0
            while i < len(A) and j < len(B):
                if like[i][j] and best[i][j] == like[i][j] + best[i + 1][j + 1]:
                    origin[b0 + j] = a0 + i
                    i, j = i + 1, j + 1
                elif best[i][j] == best[i + 1][j]:
                    i += 1
                else:
                    j += 1
    return origin


def edited_spans(built, line):
    """[(start, end)] of the words in line that differ from the built line."""
    before = {t[0]: t[1] for t in tokens(built)}
    return [(a, b) for name, text, a, b in tokens(line) if before.get(name) != text]


def merge_line(old, line, new, touched):
    """Put the words the user changed in a line into its rebuilt version.

    Returns (line, lost). lost is True if some change could not be kept, because
    the rebuilt value is a position or was itself just changed in the settings.
    """
    was, now = {t[0]: t[1] for t in tokens(old)}, {t[0]: t[1] for t in tokens(line)}
    fresh = tokens(new)
    command = fresh[0][1].upper() if fresh else ""
    from_field = field_of(fresh) in touched

    def must_follow(name):
        """True where an out-of-date value would be wrong or dangerous."""
        return (from_field or command.startswith(";") or
                (re.match(r"G[0-3]$|G92$", command) is not None and name in ("X", "Y", "Z", "E")))

    out, lost, names = [], False, set()
    for name, text, _, _ in fresh:
        names.add(name)
        mine, base = now.get(name), was.get(name)
        if mine == base or mine == text:
            out.append(text)
        elif text != base and must_follow(name):
            out.append(text)
            lost = True
        elif mine is not None:
            out.append(mine)
    added = [t[1] for t in tokens(line) if t[0] not in names and t[0] not in was]
    comment = [t for t in out + added if t.startswith(";")]
    return " ".join([t for t in out + added if not t.startswith(";")] + comment), lost


def merge_edits(old, text, new, touched=()):
    """Carry hand edits over to a rebuilt block.

    Returns (lines, added, check, lost): the merged lines; {line number: line
    number in text} for the lines the user added; which of those may now be in
    the wrong place; and the lines in text whose edits can't be kept.
    """
    origin = match_lines(old, text)
    old_keys, new_keys = line_keys(old), line_keys(new)
    place = {key: j for j, key in enumerate(new_keys)}
    came_from = {i: n for n, i in enumerate(origin) if i is not None}
    result, lost = {}, []           # new line number -> merged text, None if the user deleted it
    for i, key in enumerate(old_keys):
        j = place.get(key)
        if i not in came_from:
            if j is not None and old[i].strip():
                result[j] = None
            continue
        row = came_from[i]
        if text[row] == old[i]:
            continue
        if j is None:
            lost.append(row)
            continue
        result[j], gone = merge_line(old[i], text[row], new[j], touched)
        if gone:
            lost.append(row)

    # Added lines go back after the line they followed. If that line is gone,
    # they go back to the same row number.
    after, by_row, last = {}, [], -1
    for row, i in enumerate(origin):
        if i is not None:
            last = i
        elif text[row].strip():
            if last < 0:
                after.setdefault(-1, []).append(row)
            elif old_keys[last] in place:
                after.setdefault(place[old_keys[last]], []).append(row)
            else:
                by_row.append(row)
    merged = [("added", row) for row in after.get(-1, [])]
    for j, line in enumerate(new):
        if result.get(j, line) is not None:
            merged.append(("built", j))
        merged += [("added", row) for row in after.get(j, [])]
    for row in by_row:
        merged.insert(min(row, len(merged)), ("added", row))
    lines = [text[n] if kind == "added" else result.get(n, new[n]) for kind, n in merged]
    added = {m: n for m, (kind, n) in enumerate(merged) if kind == "added"}

    # If the rebuild only changed values, an added line can only be affected
    # when a command right beside it changed. Otherwise check them all.
    check = set(added)
    if old_keys == new_keys:
        def changed_beside(m, step):
            while m in added:
                m += step
            if not 0 <= m < len(merged):
                return False
            j = merged[m][1]
            return new[j] != old[j] and not new[j].startswith(";")
        check = {m for m in added if changed_beside(m, -1) or changed_beside(m, 1)}
    return lines, added, check, lost


# =============================================================================
# 6. WINDOW
# =============================================================================
try:
    import tkinter as tk
    from tkinter import filedialog, font as tkfont, ttk
except ImportError:             # still usable as a module without a display
    tk = None

INK, SOFT, FAINT = "#1b2a33", "#566670", "#94a2ab"
PAGE, CARD, EDGE, TINT = "#e6ecef", "#ffffff", "#ccd6dc", "#f4f7f8"
HEAD, HEAD_END, ACCENT = "#16242e", "#2b7f86", "#23727a"     # title bar, its far end, and the theme colour
BLACK, GREEN, RED = "#15181c", "#1a9e4b", "#e02424"          # these three have meanings, so the theme leaves them alone
AMBER_BG, AMBER = "#fff6e0", "#7a5200"
ORANGE, QUIET, DONE = "#f27a0a", "#d3dbdf", "#7d8d96"         # retraction dots; lines not reached yet; lines printed

AUTHOR = "Thomas Cahill"
DONATE_URL = "https://ko-fi.com/tomcahill91"

INSTRUCTIONS = [
    ("h", "What this does"),
    ("p", "It writes a new G-code file that carries on from the layer where your print failed. The original homing, "
          "levelling, purge and start macro are left out. Temperatures, fans, acceleration, pressure advance and the "
          "other settings in force at that point are put back. Your original file is never changed."),
    ("h", "1.  Leave the print where it is"),
    ("b", "Don't remove the part, and keep the bed hot if you can. A part that has come loose can't be resumed."),
    ("b", "Cancel the print on the printer without clearing the bed mesh, if you can. Many cancel macros run "
          "BED_MESH_CLEAR. If yours does, you will need to load the mesh again (step 3)."),
    ("b", "Don't switch the motors off. Once they are off, the head can move without the printer knowing."),
    ("h", "2.  If the printer has forgotten its position (Klipper)"),
    ("p", "Some printers clear their home position when a print is cancelled, then insist on homing again. Fluidd and "
          "Mainsail usually still show the last position. Note the Z value before you do anything else:"),
    ("img", ""),
    ("p", "Then type this in the console, using your own number:"),
    ("c", "SET_KINEMATIC_POSITION Z=56.890"),
    ("p", "This keeps the original home calibration, so it is the most accurate way back. Setting Z normally restores "
          "X and Y too. If it doesn't, do the same for them, for example SET_KINEMATIC_POSITION X=21.46 Y=191.90."),
    ("b", "The number must be where the head is right now. If it has been moved by hand, or the motors have been off, "
          "the value is no longer true and the head could crash."),
    ("b", "If Klipper says the command is unknown, add a [force_move] section containing "
          "enable_force_move: True to printer.cfg. Restarting Klipper clears the position, so write it down first."),
    ("b", "Only home the printer if you can't restore the position this way, and only if it can home without touching "
          "the print. Marlin printers have no such command: re-home only X and Y if Z is still known."),
    ("h", "3.  Load the bed mesh, then measure the height of the print"),
    ("b", "If your printer uses a bed mesh, the one from the failed print must be active before you measure and while "
          "you resume. It stays active until it is cleared or Klipper restarts."),
    ("b", "If your prints handle their own mesh and it has been cleared, load it again now, before you measure and before "
          "you start the new print. {mesh}"),
    ("b", "Never probe a new mesh with a print on the bed. A mesh that was never saved is lost when Klipper restarts."),
    ("b", "Clean the nozzle so nothing hangs from it. If it is stuck to the print, heat it before you move it."),
    ("b", "Use the printer's own controls to move the head over a flat, finished part of the print."),
    ("b", "Lower it in small steps until it is just touching. Write down the Z value."),
    ("b", "Or stop when you think it is about one layer away from touching, and take one layer height off the reading. "
          "With 0.2 mm layers, a reading of 40.3 means the print is 40.1 high."),
    ("b", "If the printer's controls don't move in small enough steps, send exact heights from the Fluidd or Mainsail "
          "console. Start above the print and come down a little at a time, for example:"),
    ("c", "G90\nG1 Z40.50 F300\nG1 Z40.40 F300\nG1 Z40.35 F300"),
    ("h", "4.  Choose the layer"),
    ("b", "Load the original G-code file, or drop it onto the window, and type the height you measured under "
          "Last printed layer height. The program finds it in the file and adds one layer height for you, so printing starts on the "
          "next layer. If you measured 69.9 with 0.2 mm layers, it resumes at 70.1. Don't add it yourself."),
    ("b", "Type the height exactly as the printer shows it. If your slicer applies a Z offset, it is already allowed "
          "for: with an offset of -0.1, the layer the slicer calls 40.2 is listed here as 40.1."),
    ("b", "If the layer you measured is only partly printed, press \u25bc once so the new file goes back to that layer, then "
          "use ACCURATE START to pick where it stopped."),
    ("h", "5.  ACCURATE START (optional)"),
    ("p", "This shows every extrusion in the layer. Drag the dot, type a number, use the arrow keys, or click a line. "
          "Green lines are treated as already printed. The red line is the first one the new file will print. Black "
          "lines follow it. Hold Shift with an arrow key to move 10 at a time, or use Page Up and Page Down for 100. "
          "Press Done to go back to the start block and keep your start point. Turn off goes back to the start of the layer."),
    ("h", "6.  RETRACTION ADJUST (optional)"),
    ("p", "Use this when a print failed because too many retractions made the extruder gear grind through the "
          "filament. Each retraction is grouped by how far the head travels while the filament is pulled back. "
          "The distance is the whole path travelled, not a straight line, so it can be longer than the bed is wide. Click "
          "a number to list those retractions with their G-code. Each page covers 100 mm of travel, up to 1 m, with a box at the top to select the whole page. "
          "Tick the groups you don't need and press Trim Retractions: the retraction and the matching re-prime are "
          "removed, and the travel move stays. Short travels are the safest to trim. Trimming long ones leaves more "
          "stringing."),
    ("p", "Advanced Retraction Reduction looks at how much filament is extruded between retractions. Many retractions "
          "with very little extrusion between them are what wear through the filament. Enter a larger average, press "
          "Calculate to see how many would go, then Remove Retractions. Nothing changes until you press that. The places with the most retractions and the "
          "least extrusion are thinned out first."),
    ("p", "AUTO-FIX works from the retraction length. A 4 mm retraction drags the last 4 mm of filament back past the "
          "gear. If you allow 3 retractions over a filament section, then after 3 the rest are removed until 4.1 mm has "
          "been extruded since the first of them. The limit holds everywhere in the file, not just in the worst "
          "places."),
    ("p", "Retraction Analysis shows where the filament is worked hardest. The list has the worst layers first. Pick one "
          "and press Play to watch the nozzle print the layer. Each orange dot is where a retraction was commanded, and the "
          "strip underneath shows the same bit of filament being pulled back again and again. The arrows step through the "
          "layer's sections. Near height lists only layers close to a height, such as where a print failed. It looks at the "
          "retractions still in the file, so open it again after trimming to see what changed."),
    ("p", "Save adjustments keeps your ticked groups, desired average and maximum in a settings file next to the program "
          "(retraction_settings.json), for use on other files. There is one active settings file: saving again replaces "
          "the old one."),
    ("p", "Once it exists, you can just drop G-code files onto the program's icon. The saved adjustments are applied at "
          "once and the whole print is saved next to the program with _adj added to its name. Apply saved adjustments does "
          "the same for the file that is already loaded. Without a settings file, dropping a file on the icon simply "
          "opens it."),
    ("h", "7.  Get the printer ready"),
    ("p", "Do all of this by hand before you start the new file:"),
    ("b", "Check the printer knows its position (step 2) and that the bed mesh is loaded (step 3)."),
    ("b", "Heat the extruder and the bed to the temperatures shown in green and red under the Save button. They are the "
          "ones your print was using at the resume point. The file sets them too, but it shouldn't have to wait."),
    ("b", "Prime the filament: once hot, extrude until it flows cleanly, then wipe the nozzle. The file only adds a "
          "small 2 mm prime, which is not enough to refill an empty nozzle. After a jam or ground filament, clean the "
          "drive gear and cut off the damaged piece first."),
    ("b", "Place the nozzle 5-10 mm above the top of the print. Put it close in X and Y to where printing will start, but "
          "not directly over the print, because the 2 mm prime comes out right there. ACCURATE START shows the X and Y "
          "of the start point."),
    ("h", "8.  Print the new file"),
    ("b", "Read through the new start block. You can edit it directly, and what you see is what gets saved."),
    ("b", "If you paused the print before cancelling it, check the extruder motor current. Some printers lower it during a "
          "pause so the motor doesn't heat the filament. The part of the start routine that would put it back is gone from "
          "the new file, so the repair could print with a weak extruder. The start block has a line for this, switched off "
          "by the ; in front of it:"),
    ("c", ";SET_TMC_CURRENT STEPPER=extruder CURRENT=0.55"),
    ("b", "To use it, delete that ; and replace 0.55 with your own printer's value. It is run_current in the extruder's TMC "
          "section of printer.cfg, for example [tmc2209 extruder]. Too high a value can overheat the motor."),
    ("b", "If you change a setting afterwards, your edits are put back into the new block. Lines you added turn light red "
          "only if they may need moving, because rows were added or removed or the command beside them changed. Drag them "
          "by the line number, or click the number if the line is fine where it is. Values you changed are in red text."),
    ("b", "If a change would remove something you edited, that row turns red and nothing changes until you press Apply "
          "beside the setting. To keep your edit, put the setting back."),
    ("b", "The file primes 2 mm, makes one retraction like the others in your file (2 mm if it has none), moves to the "
          "start point, re-primes and carries on printing."),
    ("b", "Lift is how far above the new layer the nozzle travels to the start point. Prime is the length of the "
          "small prime."),
    ("b", "Stay with the printer, ready to stop it, until the first resumed layer is down."),
]


# Filled in by "python gcode_resume.py --embed-logo". Holds the logo as text, so
# the script and any .exe built from it need no separate picture file.
EMBEDDED_LOGO = ""


def explain_picture(path):
    """Why Tk could not read a picture, in plain words."""
    with open(path, "rb") as fh:
        head = fh.read(16)
    kind = ("JPEG" if head[:2] == b"\xff\xd8" else "WebP" if head[8:12] == b"WEBP" else
            "Windows icon" if head[:4] == b"\0\0\1\0" else None)
    if kind:
        return "logo.png is really a %s picture with a .png name. Open it in Paint and save it as PNG." % kind
    return "logo.png could not be read. Open it in Paint and save it again as PNG."


def embed_logo():
    """Write logo.png into this script's own EMBEDDED_LOGO line."""
    path, script = find_logo(), os.path.abspath(__file__)
    if not path:
        sys.exit("No logo.png was found in " + os.path.dirname(script))
    root = tk.Tk()
    root.withdraw()
    try:
        png = Logo(tk.PhotoImage(file=path)).png(256)
    except tk.TclError:
        sys.exit(explain_picture(path))
    root.destroy()
    with open(script, "rb") as fh:
        text = fh.read()
    line = b'EMBEDDED_LOGO = "' + base64.b64encode(png) + b'"'
    text, count = re.subn(rb'^EMBEDDED_LOGO = "[^"\r\n]*"', lambda m: line, text, count=1, flags=re.M)
    if not count:
        sys.exit("The EMBEDDED_LOGO line is missing from this script.")
    with open(script, "wb") as fh:
        fh.write(text)
    print("Done. The logo is now part of %s." % os.path.basename(script))


def accept_drops(root, dropped):
    """Call dropped([paths]) when files are dropped on the window. False if unsupported.

    Uses tkinterdnd2 when it is installed (needed on macOS and Linux). Otherwise,
    on Windows, asks Windows directly, which needs nothing extra.
    """
    try:
        from tkinterdnd2 import DND_FILES, TkinterDnD
        TkinterDnD._require(root)
        root.drop_target_register(DND_FILES)
        root.dnd_bind("<<Drop>>", lambda e: dropped(list(root.tk.splitlist(e.data))))
        return True
    except Exception:
        pass
    if sys.platform != "win32":
        return False
    try:
        return _windows_drops(root, dropped)
    except Exception:
        return False


def _windows_drops(root, dropped):
    import ctypes
    from ctypes import wintypes as wt
    WM_DROPFILES, WH_GETMESSAGE, PM_REMOVE = 0x0233, 3, 1
    user32 = ctypes.WinDLL("user32", use_last_error=True)
    shell32, kernel32 = ctypes.WinDLL("shell32"), ctypes.WinDLL("kernel32")
    result = ctypes.c_ssize_t
    hook_type = ctypes.WINFUNCTYPE(result, ctypes.c_int, wt.WPARAM, wt.LPARAM)
    user32.SetWindowsHookExW.argtypes = [ctypes.c_int, hook_type, wt.HINSTANCE, wt.DWORD]
    user32.SetWindowsHookExW.restype = wt.HANDLE
    user32.CallNextHookEx.argtypes = [wt.HANDLE, ctypes.c_int, wt.WPARAM, wt.LPARAM]
    user32.CallNextHookEx.restype = result
    user32.UnhookWindowsHookEx.argtypes = [wt.HANDLE]
    kernel32.GetCurrentThreadId.restype = wt.DWORD
    shell32.DragAcceptFiles.argtypes = [wt.HWND, wt.BOOL]
    shell32.DragQueryFileW.argtypes = [wt.HANDLE, wt.UINT, wt.LPWSTR, wt.UINT]
    shell32.DragQueryFileW.restype = wt.UINT
    shell32.DragFinish.argtypes = [wt.HANDLE]

    # Tk ignores dropped files, so read the message just before Tk collects it.
    # Nothing here may call Tk: `dropped` must only pass the paths on.
    def on_message(code, wparam, lparam):
        try:
            if code == 0 and wparam == PM_REMOVE:
                msg = ctypes.cast(lparam, ctypes.POINTER(wt.MSG)).contents
                if msg.message == WM_DROPFILES:
                    handle, paths = msg.wParam, []
                    for i in range(shell32.DragQueryFileW(handle, 0xFFFFFFFF, None, 0)):
                        size = shell32.DragQueryFileW(handle, i, None, 0) + 1
                        text = ctypes.create_unicode_buffer(size)
                        shell32.DragQueryFileW(handle, i, text, size)
                        paths.append(text.value)
                    shell32.DragFinish(handle)
                    msg.message = 0
                    dropped(paths)
        except Exception:
            pass
        return user32.CallNextHookEx(None, code, wparam, lparam)

    callback = hook_type(on_message)
    hook = user32.SetWindowsHookExW(WH_GETMESSAGE, callback, None, kernel32.GetCurrentThreadId())
    if not hook:
        return False
    root._drop_callback = callback              # must outlive this function
    atexit.register(user32.UnhookWindowsHookEx, hook)
    shell32.DragAcceptFiles(int(root.wm_frame(), 16), True)
    return True


def find_logo():
    """logo.png beside the script or .exe, or packed inside the .exe."""
    folders = [program_folder(),
               getattr(sys, "_MEIPASS", None)]
    for folder in folders:
        if folder and os.path.isfile(os.path.join(folder, "logo.png")):
            return os.path.join(folder, "logo.png")
    return None


class Logo(object):
    """A picture, smoothly resized to whatever sizes the windows need."""

    def __init__(self, image):
        self.image = image
        # Tk re-saves the picture as simple 8-bit pixels, whatever the original was.
        png = self.image.tk.call(self.image, "data", "-format", "png")
        png = png.encode("latin-1") if isinstance(png, str) else bytes(png)
        self.w, self.h, depth, colour = struct.unpack(">IIBB", png[16:26])
        self.step = {0: 1, 2: 3, 4: 2, 6: 4}[colour]     # grey, RGB, grey + alpha, RGBA
        pos, packed = 8, b""
        while pos < len(png):
            size, kind = struct.unpack(">I4s", png[pos:pos + 8])
            if kind == b"IDAT":
                packed += png[pos + 8:pos + 8 + size]
            pos += size + 12
        raw, line = zlib.decompress(packed), self.w * self.step + 1
        self.rows = [raw[y * line + 1:(y + 1) * line] for y in range(self.h)]
        if depth != 8 or any(raw[::line]):
            raise ValueError("unexpected PNG layout")

    def at(self, size):
        return tk.PhotoImage(data=base64.b64encode(self.png(size)))

    def png(self, size):
        """The logo as a size x size PNG. Logos that aren't square are centred."""
        side, step, out = max(self.w, self.h), self.step, bytearray()
        dx, dy = (side - self.w) // 2, (side - self.h) // 2

        def spots(i):           # up to 6 source positions covered by output pixel i
            a, b = i * side / size, (i + 1) * side / size
            n = max(1, min(6, int(b - a)))
            return [int(a + (b - a) * (k + 0.5) / n) for k in range(n)]

        has_alpha = step in (2, 4)
        g, b_ = (1, 2) if step > 2 else (0, 0)
        cols = [[x - dx for x in spots(i)] for i in range(size)]
        for j in range(size):
            out.append(0)
            lines = [self.rows[y - dy] if 0 <= y - dy < self.h else None for y in spots(j)]
            for xs in cols:
                red = green = blue = alpha = 0
                for row in lines:
                    for x in xs:
                        if row is not None and 0 <= x < self.w:
                            p = x * step
                            a = row[p + step - 1] if has_alpha else 255
                            red, green, blue = red + row[p] * a, green + row[p + g] * a, blue + row[p + b_] * a
                            alpha += a
                if alpha:
                    out += bytes((red // alpha, green // alpha, blue // alpha, alpha // (len(lines) * len(xs))))
                else:
                    out += b"\0\0\0\0"

        return encode_png(size, size, out)


def rgb(colour):
    return tuple(int(colour[i:i + 2], 16) for i in (1, 3, 5))


def blend(a, b, t):
    """The colour a fraction t of the way from a to b."""
    return "#%02x%02x%02x" % tuple(int(round(p + (q - p) * t)) for p, q in zip(rgb(a), rgb(b)))


def encode_png(width, height, pixels):
    """RGBA bytes to PNG. Each row of pixels must start with a zero byte."""
    def chunk(kind, body):
        return struct.pack(">I", len(body)) + kind + body + struct.pack(">I", zlib.crc32(kind + body))
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", width, height, 8, 6, 0, 0, 0)) +
            chunk(b"IDAT", zlib.compress(bytes(pixels))) + chunk(b"IEND", b""))


@functools.lru_cache(maxsize=None)
def box_shape(size, radius, line, shadow):
    """For each pixel of a rounded box: how much of it is box, how much is fill, how much is shadow (0 to 1)."""
    h = size - shadow

    def inside(x, y, inset, drop=0):
        r = max(0.0, radius - inset)
        dx = max(inset + r - x, x - (size - inset - r), 0.0)
        dy = max(inset + r - (y - drop), (y - drop) - (h - inset - r), 0.0)
        return max(0.0, min(1.0, r - math.hypot(dx, dy) + 0.5))

    rows = []
    for j in range(size):
        half = [(inside(i + .5, j + .5, 0), inside(i + .5, j + .5, line),
                 inside(i + .5, j + .5, 0, shadow) * 0.13 if shadow else 0.0) for i in range((size + 1) // 2)]
        rows.append(half + half[:size // 2][::-1])      # the right half mirrors the left
    return rows


def rounded(size, radius, top, bottom, edge, ground, line=1.0, shadow=0, tick=None):
    """A smooth-edged rounded box, shaded from top to bottom, as rows of solid RGB colours.

    It is mixed with the ground colour here, once. Transparent pictures would
    make Tk do that mixing again every time anything is redrawn, which is slow.
    """
    rows, edge, ground = [], rgb(edge), rgb(ground)
    for j, shape in enumerate(box_shape(size, radius, line, shadow)):
        fill = rgb(blend(top, bottom, min(1.0, j / max(1.0, size - shadow - 1.0))))
        row = []
        for i, (whole, body, under) in enumerate(shape):
            colour = [e + (f - e) * body for e, f in zip(edge, fill)]
            if tick:                        # a check mark: two strokes
                far, x, y = 1e9, i + .5, j + .5
                for (ax, ay), (bx, by) in (((.24, .52), (.43, .70)), ((.43, .70), (.77, .31))):
                    ax, ay, bx, by = ax * size, ay * size, bx * size, by * size
                    t = max(0, min(1, ((x - ax) * (bx - ax) + (y - ay) * (by - ay)) / ((bx - ax) ** 2 + (by - ay) ** 2)))
                    far = min(far, math.hypot(ax + t * (bx - ax) - x, ay + t * (by - ay) - y))
                ink = max(0.0, min(1.0, size * 0.065 - far + 0.5))
                colour = [c + (t - c) * ink for c, t in zip(colour, rgb(tick))]
            row.append(tuple(int(round(g * (1 - under) * (1 - whole) + c * whole)) for g, c in zip(ground, colour)))
        rows.append(row)
    return rows


def picture(rows, wider=0, taller=0):
    """Rows of colours as a PhotoImage, with the middle column and row repeated to make it bigger.

    Stretchable widgets get pictures larger than they will ever be. Tk fills a
    widget by repeating a picture's middle, so a small one means thousands of
    separate drawing steps and a large one means a single step.
    """
    out, mid = bytearray(), len(rows[0]) // 2
    for j, row in enumerate(rows):
        flat = [bytes(c) + b"\xff" for c in row]
        line = b"\0" + b"".join(flat[:mid]) + flat[mid] * wider + b"".join(flat[mid:])
        out += line * (1 + (taller if j == len(rows) // 2 else 0))
    return tk.PhotoImage(data=base64.b64encode(encode_png(len(rows[0]) + wider, len(rows) + taller, out)))


class Fade(object):
    """A strip shaded from one colour to another, left to right or top to bottom."""

    def __init__(self, parent, start, end, height, hold=0.0, down=False):
        self.start, self.end, self.hold, self.down, self.size = start, end, hold, down, None
        self.w = tk.Canvas(parent, height=height, bg=start, highlightthickness=0, bd=0)
        self.w.bind("<Configure>", lambda e: self.draw(), add="+")

    def draw(self):
        c = self.w
        size = c.winfo_width(), c.winfo_height()
        if size == self.size:
            return
        self.size = size
        c.delete("fade")
        length = size[1] if self.down else size[0]
        first = int(length * self.hold)             # plain colour up to here
        steps = max(1, min(96, length - first))
        for n in range(steps):
            a = first + (length - first) * n // steps
            b = first + (length - first) * (n + 1) // steps
            box = (0, a, size[0], b) if self.down else (a, 0, b, size[1])
            c.create_rectangle(*box, fill=blend(self.start, self.end, (n + 1) / steps), outline="", tags="fade")
        c.tag_lower("fade")


def gif_frames(data):
    """Every frame of an animated GIF as a complete picture.

    Most frames of a GIF only hold the pixels that changed and are see-through
    elsewhere, so each one has to be laid over the frame before it.
    """
    frames = []
    while True:
        try:
            change = tk.PhotoImage(data=data, format="gif -index %d" % len(frames))
        except tk.TclError:                     # no more frames
            return frames
        full = tk.PhotoImage(width=change.width(), height=change.height())
        if frames:
            full.tk.call(full, "copy", frames[-1])
        full.tk.call(full, "copy", change, "-compositingrule", "overlay")
        frames.append(full)


class HeadText(object):
    """Text drawn straight onto the title bar, so the shading shows through behind it."""

    def __init__(self, canvas, font, colour, anchor="w"):
        self.c, self.item = canvas, canvas.create_text(0, 0, anchor=anchor, font=font, fill=colour)
        self.font, self.text, self.room = tkfont.Font(font=font), "", None

    def configure(self, text):
        self.text = text
        self._draw()

    def fit(self, room):
        """Cut the text short if it is wider than this."""
        if room != self.room:
            self.room = room
            self._draw()

    def _draw(self):
        text = self.text
        if self.room is not None and self.font.measure(text) > self.room:
            low, high = 0, len(text)
            while low < high:
                mid = (low + high + 1) // 2
                low, high = (mid, high) if self.font.measure(text[:mid] + "...") <= self.room else (low, mid - 1)
            text = text[:low] + "..."
        self.c.itemconfigure(self.item, text=text)

    def cget(self, _):
        return self.text

    __getitem__ = cget


class Dot(object):
    """Slider with a dot: green behind it, black ahead of it, red where you are."""

    def __init__(self, parent, scale, command):
        self.s, self.command = scale, command
        self.count, self.value = 1, 1
        self.w = tk.Canvas(parent, height=scale(30), bg=CARD, highlightthickness=0, takefocus=1, cursor="hand2")
        self.w.bind("<Configure>", lambda e: self.draw())
        self.w.bind("<Button-1>", self._mouse)
        self.w.bind("<B1-Motion>", self._mouse)
        self.w.bind("<FocusIn>", lambda e: self.draw())
        self.w.bind("<FocusOut>", lambda e: self.draw())

    def _mouse(self, event):
        self.w.focus_set()
        pad = self.s(12)
        span = max(1, self.w.winfo_width() - 2 * pad)
        t = min(1.0, max(0.0, (event.x - pad) / span))
        self.command(1 + int(round(t * (self.count - 1))))

    def set(self, value, count=None):
        self.count = count or self.count
        self.value = value
        self.draw()

    def draw(self):
        c, pad, y = self.w, self.s(12), self.s(15)
        c.delete("all")
        x1 = c.winfo_width() - pad
        x = pad + (x1 - pad) * (self.value - 1) / max(1, self.count - 1)
        c.create_line(pad, y, x1, y, fill=BLACK, width=self.s(4), capstyle="round")
        if x > pad:
            c.create_line(pad, y, x, y, fill=GREEN, width=self.s(4), capstyle="round")
        r = self.s(8)
        if c.focus_get() is c:
            c.create_oval(x - r - 3, y - r - 3, x + r + 3, y + r + 3, outline=RED, width=1)
        c.create_oval(x - r, y - r, x + r, y + r, fill=RED, outline=CARD, width=2)


class Preview(object):
    """Top view of one layer. Scroll to zoom, drag to pan, click to pick."""

    def __init__(self, parent, scale, on_pick):
        self.s, self.on_pick = scale, on_pick
        self.c = tk.Canvas(parent, bg="#fcfcfd", highlightthickness=1, highlightbackground=EDGE,
                           highlightcolor=EDGE)
        self.items, self.ext, self.k = [], [], 0
        self.zoom, self.ox, self.oy = 1.0, 0.0, 0.0
        self.press, self.moved, self.resize_job = None, False, None
        c = self.c
        c.bind("<Configure>", self._resized)
        c.bind("<Button-1>", self._down)
        c.bind("<B1-Motion>", self._drag)
        c.bind("<ButtonRelease-1>", self._up)
        c.bind("<MouseWheel>", lambda e: self._wheel(e, 1.2 if e.delta > 0 else 1 / 1.2))
        c.bind("<Button-4>", lambda e: self._wheel(e, 1.2))
        c.bind("<Button-5>", lambda e: self._wheel(e, 1 / 1.2))

    def show(self, ext, k):
        self.ext, self.k = ext, k
        self.fit()

    def colour(self, i):
        return GREEN if i < self.k else BLACK

    def _resized(self, _):
        if self.resize_job:
            self.c.after_cancel(self.resize_job)
        self.resize_job = self.c.after(120, self.fit)

    def fit(self):
        self.resize_job = None
        c = self.c
        c.delete("all")
        self.items = []
        if not self.ext or c.winfo_width() < 20:
            return
        xs = [p[0] for e in self.ext for p in e.pts]
        ys = [p[1] for e in self.ext for p in e.pts]
        w, h, pad = c.winfo_width(), c.winfo_height(), self.s(24)
        self.zoom = min((w - 2 * pad) / max(1.0, max(xs) - min(xs)), (h - 2 * pad) / max(1.0, max(ys) - min(ys)))
        self.ox = w / 2 - self.zoom * (max(xs) + min(xs)) / 2
        self.oy = h / 2 + self.zoom * (max(ys) + min(ys)) / 2
        z, ox, oy, line = self.zoom, self.ox, self.oy, c.create_line
        for i, e in enumerate(self.ext):
            flat = [v for x, y in e.pts for v in (ox + z * x, oy - z * y)]
            self.items.append(line(flat, fill=self.colour(i), width=1, tags="ext"))
        c.create_oval(0, 0, 0, 0, fill=RED, outline="#ffffff", width=1, tags="dot")
        self._mark()

    def _mark(self):
        c = self.c
        if not self.items:
            return
        item = self.items[self.k]
        c.itemconfigure(item, fill=RED, width=self.s(4))
        c.tag_raise(item)
        x, y = self.ext[self.k].pts[0]
        x, y, r = self.ox + self.zoom * x, self.oy - self.zoom * y, self.s(5)
        c.coords("dot", x - r, y - r, x + r, y + r)
        c.tag_raise("dot")

    def set(self, k):
        if self.items and k != self.k:
            conf = self.c.itemconfigure
            conf(self.items[self.k], width=1, fill=GREEN if self.k < k else BLACK)
            for i in range(self.k, k):
                conf(self.items[i], fill=GREEN)
            for i in range(k, self.k):
                conf(self.items[i], fill=BLACK)
        self.k = k
        self._mark()

    def _wheel(self, event, factor):
        self.c.scale("ext", event.x, event.y, factor, factor)
        self.ox = event.x + (self.ox - event.x) * factor
        self.oy = event.y + (self.oy - event.y) * factor
        self.zoom *= factor
        self._mark()
        return "break"

    def _down(self, event):
        self.press, self.moved = (event.x, event.y), False

    def _drag(self, event):
        if not self.press:
            return
        dx, dy = event.x - self.press[0], event.y - self.press[1]
        if self.moved or abs(dx) + abs(dy) > 4:
            self.moved = True
            self.c.move("all", dx, dy)
            self.ox, self.oy, self.press = self.ox + dx, self.oy + dy, (event.x, event.y)

    def _up(self, event):
        if self.press and not self.moved and self.items:
            near = self.c.find_overlapping(event.x - 6, event.y - 6, event.x + 6, event.y + 6)
            near = [i for i in near if "ext" in self.c.gettags(i)]
            if near:
                px, py = (event.x - self.ox) / self.zoom, (self.oy - event.y) / self.zoom
                first = self.items[0]
                self.on_pick(1 + min((i - first for i in near), key=lambda n: self._distance(n, px, py)))
        self.press = None

    def _distance(self, n, px, py):
        best = 1e18
        pts = self.ext[n].pts
        for (ax, ay), (bx, by) in zip(pts, pts[1:]):
            dx, dy = bx - ax, by - ay
            d = dx * dx + dy * dy
            t = 0 if d == 0 else max(0, min(1, ((px - ax) * dx + (py - ay) * dy) / d))
            best = min(best, math.hypot(ax + t * dx - px, ay + t * dy - py))
        return best


class SectionView(Preview):
    """Plays back the nozzle's path over a layer, marking the retractions of one worked section after another.

    Everything is placed by distance along the path: `spot` is how far the
    nozzle has got, and each retraction has the distance at which it happens.
    """

    def __init__(self, parent, scale, font):
        self.sections, self.at, self.step, self.font = [], 0, 0, font
        self.moves, self.ends, self.spot, self.done, self.first = [], [], 0.0, 0, 0
        Preview.__init__(self, parent, scale, lambda n: None)

    def load(self, moves, sections):
        """sections: for each, a list of (x, y, distance along the path, True if on this layer)."""
        self.moves, self.sections, self.at, self.step = moves, sections, 0, 0
        self.ends, total = [], 0.0
        for move in moves:
            total += move.length
            self.ends.append(total)
        self.spot, self.done, self.first = 0.0, 0, 0
        self.ext = moves                        # what the shared zoom and fit code works on
        self.fit()

    def fit(self):
        self.resize_job = None
        c = self.c
        c.delete("all")
        self.items = []
        prints = [m for m in self.moves if m.prints] or self.moves
        if not prints or c.winfo_width() < 20:
            return
        xs, ys = [p[0] for m in prints for p in m.pts], [p[1] for m in prints for p in m.pts]
        w, h, pad = c.winfo_width(), c.winfo_height(), self.s(24)
        self.zoom = min((w - 2 * pad) / max(1.0, max(xs) - min(xs)), (h - 2 * pad) / max(1.0, max(ys) - min(ys)))
        self.ox = w / 2 - self.zoom * (max(xs) + min(xs)) / 2
        self.oy = h / 2 + self.zoom * (max(ys) + min(ys)) / 2
        for m in self.moves:
            if m.prints:
                self.items.append(c.create_line(self._flat(m.pts), fill=QUIET, width=1, tags="ext"))
            else:                               # travel: only shown while its section plays
                self.items.append(c.create_line(self._flat(m.pts), fill=ORANGE, width=1, dash=(3, 3), state="hidden",
                                                tags="ext"))
        spot, self.spot, self.done = self.spot, 0.0, 0
        self.go(self.at, self.step, spot)

    def _flat(self, pts):
        return [v for x, y in pts for v in (self.ox + self.zoom * x, self.oy - self.zoom * y)]

    def _paint(self, n, active):
        """Colour move n as printed: strong in the section being shown, plain otherwise."""
        if self.moves[n].prints:
            self.c.itemconfigure(self.items[n], fill=ACCENT if active else DONE, width=self.s(2) if active else 1)
            self.c.tag_raise(self.items[n])
        else:
            self.c.itemconfigure(self.items[n], state="normal" if active else "hidden")

    def go(self, at, step, spot):
        """Show section `at` with `step` retractions marked and the nozzle at distance `spot`."""
        changed = (at, step) != (self.at, self.step)
        self.at, self.step = at, step
        if not self.items or not self.sections:
            self.spot = spot
            return
        done = bisect.bisect_right(self.ends, spot + 1e-6)
        first = bisect.bisect_right(self.ends, self.sections[at][0][2] + 1e-6)      # moves in this section start here
        if done < self.done:                    # back to an earlier point: start from a clean layer
            for n in range(self.done):
                self.c.itemconfigure(self.items[n], **(dict(fill=QUIET, width=1) if self.moves[n].prints else
                                                       dict(state="hidden")))
            self.done = 0
        elif first != self.first:               # on to the next section: the last one is finished with
            for n in range(self.first, self.done):
                self._paint(n, n >= first)
        for n in range(self.done, done):
            self._paint(n, n >= first)
        self.done, self.first, self.spot = done, first, spot
        self._head()
        if changed or not self.c.find_withtag("mark"):
            self._mark()

    def _head(self):
        """The nozzle, and the part of its current move already covered."""
        c = self.c
        c.delete("head")
        if not self.moves:
            return
        n = min(self.done, len(self.moves) - 1)
        move, left = self.moves[n], self.spot - (self.ends[n - 1] if n else 0.0)
        pts, so_far = move.pts, [move.pts[0]]
        for (ax, ay), (bx, by) in zip(pts, pts[1:]):
            d = math.hypot(bx - ax, by - ay)
            t = 1.0 if d <= left else max(0.0, left / d)
            so_far.append((ax + (bx - ax) * t, ay + (by - ay) * t))
            left -= d
            if left <= 0:
                break
        flat = self._flat(so_far)
        active = self.done >= self.first
        if self.done < len(self.moves) and self.spot > 0:
            if move.prints:
                c.create_line(flat, fill=ACCENT if active else DONE, width=self.s(2) if active else 1, tags="head")
            elif active:
                c.create_line(flat, fill=ORANGE, dash=(3, 3), tags="head")
        x, y, q = flat[-2], flat[-1], self.s(4)
        c.create_polygon(x, y, x - q, y - 2 * q, x + q, y - 2 * q, fill=INK, outline="#ffffff", tags="head")

    def _mark(self):
        c, s = self.c, self.s
        c.delete("mark")
        if not self.items or not self.sections:
            return
        now = self.sections[self.at][:self.step]
        place = lambda p: (self.ox + self.zoom * p[0], self.oy - self.zoom * p[1])

        def dot(p, radius, edge):
            x, y = place(p)
            c.create_oval(x - radius, y - radius, x + radius, y + radius, outline=edge, tags="mark",
                          fill=ORANGE if p[3] else "#ffffff", width=1 if p[3] else 2)
        for section in self.sections[:self.at]:
            for p in section:
                dot(p, s(3), ORANGE)
        for p in now:
            dot(p, s(5), "#ffffff" if p[3] else ORANGE)
        if now:                                 # ring and running count at the newest one
            x, y = place(now[-1])
            q = s(11)
            c.create_oval(x - q, y - q, x + q, y + q, outline=ORANGE, width=s(2), tags="mark")
            right = x < c.winfo_width() - s(60)
            number_ = c.create_text(x + (s(18) if right else -s(18)), y - s(14), text=str(self.step), font=self.font,
                                    fill="#ffffff", anchor="w" if right else "e", tags="mark")
            a, b, d, e = c.bbox(number_)
            c.create_rectangle(a - s(4), b - 1, d + s(4), e + 1, fill=INK, outline="", tags="mark")
            c.tag_raise(number_)
        c.tag_raise("head")

    def _wheel(self, event, factor):
        Preview._wheel(self, event, factor)
        self._head()
        return "break"


class App(object):
    def __init__(self, root, paths=()):
        self.root = root
        root.title(APP)
        self.k_scale = max(1.0, root.winfo_fpixels("1i") / 96.0) if sys.platform == "win32" else 1.0
        self.gf = self.plan = self.base = None
        self.base_cache = None
        self.index, self.ext, self.k = None, [], 0
        self.accurate = False
        self.view = "block"
        self.job_id, self.update_job, self.busy = 0, None, 0
        self.planned, self.trimmed = None, set()    # trimmed: groups removed since the last restore
        self.auto = {}                  # values filled in by the program, to spot user edits
        self.queue = queue.Queue()
        self._styles()
        self._load_logo()
        self._build()
        root.geometry("%dx%d" % (self.s(1180), min(self.s(820), root.winfo_screenheight() - 80)))
        root.minsize(self.s(960), self.s(680))
        self._refresh()
        root.after(40, self._poll)
        root.after(200, lambda: accept_drops(root, lambda paths: self.queue.put(("drop", paths, None))))
        if paths:
            root.after(100, lambda: self.opened_with(list(paths)))

    def s(self, px):
        return int(round(px * self.k_scale))

    def _load_logo(self):
        """Use the logo for every window: logo.png if there is one, else the built-in copy."""
        self.icons, self.badge = [], None
        path, image, problem = find_logo(), None, None
        if path:
            try:
                image = tk.PhotoImage(file=path)
            except tk.TclError:
                problem = explain_picture(path)
        if image is None and EMBEDDED_LOGO:
            image, problem = tk.PhotoImage(data=EMBEDDED_LOGO), None
        if image is not None:
            try:
                logo = Logo(image)
                self.icons = [logo.at(n) for n in (64, 48, 32, 24, 16)]
                self.badge = logo.at(self.s(36))
            except Exception:           # unusual picture: use it with Tk's rougher resizing
                n = max(1, -(-max(image.width(), image.height()) // self.s(36)))
                self.icons, self.badge = [image], image.subsample(n)
            self.root.iconphoto(True, *self.icons)      # True: also for windows opened later
        elif sys.platform == "win32" and getattr(sys, "frozen", False):
            try:                        # no picture: at least use the .exe file's own icon
                self.root.iconbitmap(default=sys.executable)
            except tk.TclError:
                pass
        if problem:
            self.root.after(300, lambda: self.notice(problem, True))

    def popup(self, title):
        w = tk.Toplevel(self.root, bg=CARD)
        w.title(title)
        if self.icons:
            w.iconphoto(False, *self.icons)
        w.bind("<Escape>", lambda e: w.destroy())
        Fade(w, HEAD, HEAD_END, self.s(6)).w.pack(fill="x")
        return w

    def notice(self, text, error=False):
        """A message window. Windows' own message boxes can't show the program's icon."""
        s, w = self.s, self.popup(APP)
        w.withdraw()
        w.resizable(False, False)
        box = tk.Frame(w, bg=CARD, padx=s(22), pady=s(18))
        box.pack()
        head, _, rest = text.partition("\n\n")
        self.label(box, head, "bold" if rest or error else "body", RED if error else INK,
                   wraplength=s(430)).pack(fill="x")
        if rest:
            self.label(box, rest, wraplength=s(430)).pack(fill="x", pady=(s(10), 0))
        b = ttk.Button(box, text="OK", style="Main.TButton", command=w.destroy)
        b.pack(anchor="e", pady=(s(16), 0))
        b.bind("<Return>", lambda e: w.destroy())
        self._centre(w)
        if sys.platform == "win32":
            w.attributes("-topmost", True)          # "transient" would hide the icon on Windows
        else:
            w.transient(self.root)
        w.deiconify()
        w.wait_visibility()
        w.grab_set()
        b.focus_set()

    # --- look ----------------------------------------------------------------
    def _styles(self):
        base = tkfont.nametofont("TkDefaultFont").actual("family")
        if sys.platform == "win32":
            base = "Segoe UI"
        mono = tkfont.nametofont("TkFixedFont").actual("family")
        if sys.platform == "win32":
            mono = "Consolas"
        size = 13 if sys.platform == "darwin" else 10
        self.f = {"body": (base, size), "bold": (base, size, "bold"), "small": (base, size - 1),
                  "h": (base, size + 1, "bold"), "link": (base, size, "underline"), "title": (base, size + 5, "bold"), "big": (base, size + 10, "bold"),
                  "mono": (mono, size - 1 if sys.platform != "darwin" else 12)}
        self.root.configure(bg=PAGE)
        st = ttk.Style(self.root)
        st.theme_use("clam")
        st.configure(".", font=self.f["body"], background=CARD, foreground=INK)
        self._skin(st)
        st.configure("Treeview", background="#ffffff", fieldbackground="#ffffff", rowheight=self.s(24), bordercolor=EDGE)
        st.map("Treeview", background=[("selected", ACCENT)], foreground=[("selected", "#ffffff")])
        st.configure("Treeview.Heading", background=TINT, font=self.f["small"])
        st.configure("TProgressbar", background="#7fd0cf", troughcolor=blend(HEAD, HEAD_END, .6), bordercolor=HEAD_END,
                     lightcolor="#7fd0cf", darkcolor="#7fd0cf", thickness=self.s(5))

    def _skin(self, st):
        """Rounded, shaded widgets. Tk has none, so they are drawn here as small stretchable pictures."""
        s, keep = self.s, []
        self.skin = keep                                    # Tk needs the pictures kept alive

        made = {}

        def box(ground, top, bottom, edge, size=22, radius=7, wider=420, taller=40, **kw):
            key = (ground, top, bottom, edge, size, radius, wider, taller, tuple(kw.items()))
            if key not in made:
                made[key] = picture(rounded(s(size), s(radius), top, bottom, edge, ground, **kw), s(wider), s(taller))
                keep.append(made[key])
            return made[key]

        stretch = dict(border=s(9), padding=0, width=s(18), height=s(18), sticky="nsew")

        def button(name, normal, hover, down, off, text, off_text, grounds, font=None, padding=(12, 6)):
            ring = normal[2] if text == "#ffffff" else ACCENT
            for prefix, ground in grounds.items():          # the corners show what is behind the button
                style = prefix + name
                element = style + ".face"
                st.element_create(element, "image", box(ground, *normal), ("disabled", box(ground, *off)),
                                  ("pressed", box(ground, *down)), ("active", box(ground, *hover)),
                                  ("focus", box(ground, normal[0], normal[1], ring, line=1.6)), **stretch)
                st.layout(style, [(element, {"sticky": "nsew", "children": [
                    ("Button.padding", {"sticky": "nsew", "children": [("Button.label", {"sticky": "nsew"})]})]})])
                st.configure(style, background=ground, foreground=text, anchor="center", font=font or self.f["body"],
                             padding=tuple(s(p) for p in padding), borderwidth=0)
                st.map(style, foreground=[("disabled", off_text), ("!disabled", text)],
                       background=[("disabled", ground), ("active", ground), ("!disabled", ground)])

        plain = (("#ffffff", "#e9eff1", EDGE), ("#ffffff", "#f6fafa", ACCENT), ("#dde6e8", "#e9eff1", ACCENT),
                 ("#f7f9fa", "#f3f6f7", "#e0e6e9"))
        strong = (("#2f8b93", "#1f666e", "#1b5a61"), ("#3a9ca4", "#26757d", "#1b5a61"), ("#1b5a61", "#23727a", "#164c52"),
                  ("#c3d0d4", "#b9c7cc", "#b3c2c7"))
        dark = (("#34495a", "#1f2f3b", "#1a2833"), ("#40586b", "#283b49", "#1a2833"), ("#1a2833", "#263744", "#121d25"),
                ("#c3d0d4", "#b9c7cc", "#b3c2c7"))
        alert = (("#ee4a4a", "#cf1f1f", "#b51a1a"), ("#f46060", "#d92a2a", "#b51a1a"), ("#a81818", "#bf1d1d", "#8f1414"),
                 plain[3])
        cards, narrow = {"": CARD}, (3, 3)
        button("TButton", *plain, INK, FAINT, {"": CARD, "Save.": PAGE, "Head.": HEAD})
        button("Main.TButton", *strong, "#ffffff", "#f4f7f8", {"": CARD, "Save.": PAGE, "Head.": HEAD})
        button("On.TButton", *dark, "#ffffff", "#f4f7f8", cards)
        button("Step.TButton", *plain, INK, FAINT, cards, padding=(6, 4))
        button("Page.TButton", *plain, INK, FAINT, cards, padding=narrow)
        button("PageOn.TButton", *strong, "#ffffff", "#f4f7f8", cards, padding=narrow)
        button("Small.TButton", *alert, "#ffffff", FAINT, cards, font=self.f["small"], padding=(4, 3))
        far = blend(HEAD, HEAD_END, .93)                    # the title bar's colour behind the Donate button
        warm = (("#ff9a3c", "#ea7410", "#c9610a"), ("#ffab5c", "#f2811f", "#c9610a"), ("#d9690c", "#e67816", "#b45508"), plain[3])
        button("Small.TButton", *warm, "#ffffff", FAINT, {"Far.": far}, font=self.f["small"], padding=(10, 4))

        st.element_create("Round.field", "image", box(CARD, "#f3f6f7", "#ffffff", "#bccad1"),
                          ("disabled", box(CARD, "#f0f3f4", "#f0f3f4", "#dde4e7")),
                          ("focus", box(CARD, "#ffffff", "#ffffff", ACCENT, line=1.6)), **stretch)
        st.layout("TEntry", [("Round.field", {"sticky": "nsew", "children": [
            ("Entry.padding", {"sticky": "nsew", "children": [("Entry.textarea", {"sticky": "nsew"})]})]})])
        st.configure("TEntry", padding=(s(7), s(5)), background=CARD, foreground=INK, insertcolor=INK,
                     selectbackground=ACCENT, selectforeground="#ffffff")
        st.map("TEntry", foreground=[("disabled", FAINT)], background=[("disabled", CARD), ("!disabled", CARD)])

        st.element_create("Round.check", "image", box(CARD, "#ffffff", "#eef3f4", "#aebdc5", 17, 5, 0, 0),
                          ("selected", box(CARD, "#2f8b93", "#1f666e", "#1b5a61", 17, 5, 0, 0, tick="#ffffff")),
                          ("active", box(CARD, "#ffffff", "#ffffff", ACCENT, 17, 5, 0, 0)), sticky="")
        st.layout("TCheckbutton", [("Checkbutton.padding", {"sticky": "nsew", "children": [
            ("Round.check", {"side": "left", "sticky": ""}), ("Checkbutton.label", {"side": "left", "sticky": "nsew"})]})])
        st.configure("TCheckbutton", background=CARD, foreground=INK, padding=(0, s(1)))
        st.map("TCheckbutton", background=[("active", CARD), ("disabled", CARD)])
        st.element_create("Round.thumb", "image", box(TINT, "#c3cfd5", "#c3cfd5", "#c3cfd5", 10, 5, 4, 900),
                          ("active", box(TINT, "#9fb0b8", "#9fb0b8", "#9fb0b8", 10, 5, 4, 900)), border=s(4), padding=0, width=s(10), height=s(24), sticky="nsew")
        st.layout("Vertical.TScrollbar", [("Vertical.Scrollbar.trough", {"sticky": "ns", "children": [
            ("Round.thumb", {"expand": "1", "sticky": "nsew"})]})])
        st.configure("Vertical.TScrollbar", troughcolor=TINT, background=TINT, bordercolor=TINT, lightcolor=TINT,
                     darkcolor=TINT, borderwidth=0, relief="flat", width=s(12))

    def label(self, parent, text="", font="body", fg=INK, **kw):
        return tk.Label(parent, text=text, font=self.f[font], fg=fg, bg=kw.pop("bg", CARD), anchor=kw.pop("anchor", "w"),
                        justify="left", **kw)

    def panel(self, parent, padx, pady):
        """A white frame with rounded corners. Only the corners are pictures; the edges are thin lines."""
        s, f = self.s, tk.Frame(parent, bg=CARD, padx=padx, pady=pady)
        size, cut = s(32), s(13)
        if not hasattr(self, "corners"):
            rows = rounded(size, s(11), CARD, CARD, EDGE, PAGE, shadow=s(2))
            self.corners = [picture([row[a:b] for row in rows[c:d]]) for a, b, c, d in (
                (0, cut, 0, cut), (size - cut, size, 0, cut),
                (0, cut, size - cut, size), (size - cut, size, size - cut, size))]
            self.panel_lines = ["#%02x%02x%02x" % row[size // 2] for row in rows[size - s(2) - 2:]]
        put = dict(bordermode="outside")
        tk.Frame(f, bg=EDGE).place(x=0, y=0, relwidth=1, height=1, **put)
        tk.Frame(f, bg=EDGE).place(x=0, y=0, relheight=1, width=1, **put)
        tk.Frame(f, bg=EDGE).place(relx=1, x=-1, y=0, relheight=1, width=1, **put)
        for n, colour in enumerate(reversed(self.panel_lines), 1):      # bottom edge and its shadow
            tk.Frame(f, bg=colour).place(x=0, rely=1, y=-n, relwidth=1, height=1, **put)
        for image, (x, y, anchor) in zip(self.corners, ((0, 0, "nw"), (1, 0, "ne"), (0, 1, "sw"), (1, 1, "se"))):
            tk.Label(f, image=image, bd=0, highlightthickness=0).place(relx=x, rely=y, anchor=anchor, **put)
        return f

    def card(self, parent, title):
        s = self.s
        box = self.panel(parent, s(14), s(10))
        box.pack(fill="x", pady=(0, s(8)))
        self.label(box, title, "h").pack(fill="x")
        Fade(box, ACCENT, CARD, s(2)).w.pack(fill="x", pady=(s(3), s(7)))
        return box

    def _build(self):
        s, root = self.s, self.root
        # The bar stays plain behind the buttons and shades off to the right.
        self.head = Fade(root, HEAD, HEAD_END, s(66), hold=0.42)
        top = self.head.w
        top.pack(fill="x")
        top.pack_propagate(False)
        if self.badge:
            tk.Label(top, image=self.badge, bg=HEAD).pack(side="left", padx=(s(16), 0))
        self.b_load = ttk.Button(top, text="Load G-code", style="Head.Main.TButton", command=self.ask_load)
        self.b_load.pack(side="left", padx=(s(14), s(8)))
        b = ttk.Button(top, text="Instructions", style="Head.TButton", command=self.show_instructions)
        b.pack(side="left")
        self.l_file, self.l_info = HeadText(top, self.f["h"], "#ffffff"), HeadText(top, self.f["small"], "#b9ced5")
        self.l_file.configure(text="No file loaded")
        self.l_info.configure(text="Load the original file of the failed print.")

        self.b_donate = ttk.Button(top, text="Donate", style="Far.Small.TButton", command=self.donate)
        self.b_donate.pack(side="right", padx=(s(10), s(16)))
        made_by = HeadText(top, self.f["small"], "#e3f0f1", "e")
        made_by.configure(text="Made by " + AUTHOR)
        self.made_width = tkfont.Font(font=self.f["small"]).measure("Made by " + AUTHOR)

        def place(_=None):
            x = b.winfo_x() + b.winfo_width() + s(18)
            right = self.b_donate.winfo_x() - s(10)
            top.coords(made_by.item, right, s(33))
            top.coords(self.l_file.item, x, s(24))
            top.coords(self.l_info.item, x, s(44))
            room = right - self.made_width - s(16) - x      # long names are cut short, not drawn over the right side
            self.l_file.fit(room - (s(200) if self.bar.winfo_manager() else 0))
            self.l_info.fit(room - (s(200) if self.bar.winfo_manager() else 0))
        self.place_head = place
        self.bar = ttk.Progressbar(top, length=s(180), maximum=1.0)
        for w in (top, b, self.b_donate):
            w.bind("<Configure>", place, add="+")
        Fade(root, blend(PAGE, HEAD, .22), PAGE, s(12), down=True).w.pack(fill="x")

        body = tk.Frame(root, bg=PAGE, padx=s(16))
        body.pack(fill="both", expand=True, pady=(0, s(12)))
        side = tk.Frame(body, bg=PAGE, width=s(356))
        side.pack(side="left", fill="y")
        side.pack_propagate(False)
        self.right = self.panel(body, s(18), s(14))
        self.right.pack(side="left", fill="both", expand=True, padx=(s(12), 0))

        # Saving stays pinned to the bottom so it is never pushed off a small screen.
        save = tk.Frame(side, bg=PAGE)
        save.pack(side="bottom", fill="x", pady=(s(6), 0))
        left = self._scrolling(side)
        row = tk.Frame(save, bg=PAGE)
        row.pack(fill="x")
        self.b_save = ttk.Button(row, text="Save G-CODE", style="Save.Main.TButton", command=self.save_resume)
        self.b_save.pack(side="left", fill="x", expand=True)
        self.b_full = ttk.Button(row, text="Save whole print", style="Save.TButton", command=self.save_trimmed)
        self.t_heat = tk.Text(save, height=2, width=1, font=self.f["bold"], bg=PAGE, fg=GREEN, relief="flat", bd=0,
                              highlightthickness=0, wrap="word", cursor="arrow", state="disabled", takefocus=0)
        self.t_heat.tag_configure("hot", foreground=RED)
        self.t_heat.tag_configure("all", justify="center")

        self.b_apply = {}

        # Resume point
        c = self.card(left, "Last printed layer height")
        row = tk.Frame(c, bg=CARD)
        row.pack(fill="x")
        self.v_z = tk.StringVar()
        self.e_z = ttk.Entry(row, textvariable=self.v_z, width=10, font=self.f["h"])
        self.e_z.pack(side="left")
        self.label(row, "mm").pack(side="left", padx=s(6))
        self.b_down = ttk.Button(row, text="▼", width=3, style="Step.TButton", command=lambda: self.step_layer(-1))
        self.b_up = ttk.Button(row, text="▲", width=3, style="Step.TButton", command=lambda: self.step_layer(1))
        self._apply_button(row, "height").pack(side="right", padx=(s(6), 0))
        self.b_up.pack(side="right")
        self.b_down.pack(side="right", padx=s(4))
        self.l_match = self.label(c, "", "bold", wraplength=s(308))
        self.l_match.pack(fill="x", pady=(s(6), 0))
        self.l_match2 = self.label(c, "", "small", SOFT, wraplength=s(308))
        self.l_match2.pack(fill="x")
        self.b_acc = ttk.Button(c, text="ACCURATE START", command=self.toggle_accurate)
        self.b_acc.pack(fill="x", pady=(s(8), 0))
        self.v_z.trace_add("write", lambda *a: self._typed_height())
        self.e_z.bind("<Up>", lambda e: self.step_layer(1))
        self.e_z.bind("<Down>", lambda e: self.step_layer(-1))
        self.typing_job, self.quiet, self.finished = None, False, False

        # Settings
        c = self.card(left, "Settings to restore")
        grid = tk.Frame(c, bg=CARD)
        grid.pack(fill="x")
        self.vars, self.entries, self.notes = {}, {}, {}
        for i, (key, text, unit, value) in enumerate((
                ("nozzle", "Nozzle", "°C", ""), ("bed", "Bed", "°C", ""), ("fan", "Cooling fan", "%", ""),
                ("lift", "Lift above print", "mm", "5"), ("purge", "Prime length", "mm", "2"))):
            self.label(grid, text).grid(row=i, column=0, sticky="w", pady=s(1))
            v = self.vars[key] = tk.StringVar(value=value)
            self.entries[key] = ttk.Entry(grid, textvariable=v, width=7, justify="right")
            self.entries[key].grid(row=i, column=1, padx=s(5))
            self.label(grid, unit, fg=SOFT).grid(row=i, column=2, sticky="w")
            self._apply_button(grid, key).grid(row=i, column=3, padx=(s(14), 0))
            v.trace_add("write", lambda *a: self.schedule_update())
        grid.columnconfigure(0, weight=1)
        self.l_source = self.label(c, "", "small", SOFT, wraplength=s(308))
        self.l_source.pack(fill="x", pady=(s(2), 0))

        # Retractions
        c = self.card(left, "Retractions")
        self.l_retr = self.label(c, "", "small", SOFT, wraplength=s(308))
        self.l_retr.pack(fill="x")
        self.b_retr = ttk.Button(c, text="RETRACTION ADJUST", command=self.toggle_retractions)
        self.b_retr.pack(fill="x", pady=(s(6), 0))
        self.b_recipe = ttk.Button(c, text="Apply saved adjustments", command=self.apply_saved)

        self.views = {"block": self._view_block(), "accurate": self._view_accurate(),
                      "groups": self._view_groups(), "advanced": self._view_advanced(),
                      "analysis": self._view_analysis()}

    def _scrolling(self, parent):
        """A column that scrolls only when the window is too short for it."""
        c = tk.Canvas(parent, bg=PAGE, highlightthickness=0, bd=0)
        bar = ttk.Scrollbar(parent, orient="vertical", command=c.yview)
        c.configure(yscrollcommand=bar.set)
        inner = tk.Frame(c, bg=PAGE)
        item = c.create_window(0, 0, window=inner, anchor="nw")
        c.pack(side="left", fill="both", expand=True)

        def fit(_=None):
            short = inner.winfo_reqheight() > c.winfo_height() + 1
            c.configure(scrollregion=(0, 0, 1, max(inner.winfo_reqheight(), c.winfo_height())))
            c.itemconfigure(item, width=c.winfo_width())
            if short and not bar.winfo_manager():
                bar.pack(side="right", fill="y", before=c)
            elif not short and bar.winfo_manager():
                bar.pack_forget()
                c.yview_moveto(0)

        def wheel(event, step=None):
            if bar.winfo_manager() and str(event.widget).startswith(str(parent)):
                c.yview_scroll(step or (-1 if event.delta > 0 else 1), "units")
        c.configure(yscrollincrement=self.s(24))
        c.bind("<Configure>", fit)
        inner.bind("<Configure>", fit)
        self.root.bind_all("<MouseWheel>", wheel, add="+")
        self.root.bind_all("<Button-4>", lambda e: wheel(e, -1), add="+")
        self.root.bind_all("<Button-5>", lambda e: wheel(e, 1), add="+")
        return inner

    def _apply_button(self, parent, key):
        b = self.b_apply[key] = ttk.Button(parent, text="Apply", style="Small.TButton", width=6,
                                           command=lambda: self.update(force=True))
        b.state(["disabled"])
        return b

    def _view_frame(self, title):
        f = tk.Frame(self.right, bg=CARD)
        head = tk.Frame(f, bg=CARD)
        head.pack(fill="x", pady=(0, self.s(6)))
        self.label(head, title, "title").pack(side="left")
        Fade(f, ACCENT, CARD, self.s(2)).w.pack(fill="x", pady=(0, self.s(8)))
        return f, head

    def _view_block(self):
        s = self.s
        f, head = self._view_frame("New start block")
        self.b_reset = ttk.Button(head, text="Undo my edits", command=self.reset_block)
        self.l_edit = self.label(f, "", "small", SOFT)
        self.l_edit.pack(fill="x")
        self.warn = tk.Label(f, bg=AMBER_BG, fg=AMBER, font=self.f["small"], justify="left", anchor="w",
                             padx=s(10), pady=s(8))
        self.warn.bind("<Configure>", lambda e: self.warn.configure(wraplength=max(200, e.width - s(24))))
        self.block_box = tk.Frame(f, bg=CARD)
        self.block_box.pack(fill="both", expand=True, pady=(s(8), 0))
        self.rows = tk.Canvas(self.block_box, width=s(46), bg=TINT, highlightthickness=0)
        self.rows.pack(side="left", fill="y")
        self.t_block = self._scroll_text(self.block_box, self.f["mono"], wrap="none")
        self.t_block.tag_configure("note", foreground="#7b8794")
        t = self.t_block
        t.tag_configure("changed", foreground=RED, font=self.f["mono"] + ("bold",))
        t.tag_configure("check", background="#fde4e4")
        t.tag_configure("doomed", background="#f59a9a")
        t.tag_raise("sel")
        t.configure(undo=True, insertbackground=INK)
        t.bind("<<Modified>>", self._block_modified)
        t.bind("<Configure>", lambda e: self._draw_rows(), add="+")
        bar = t.cget("yscrollcommand")
        t.configure(yscrollcommand=lambda a, b: (self.root.tk.call(bar, a, b), self._draw_rows()))
        self.drop_line = tk.Frame(t, bg=RED, height=s(2))
        self.rows.bind("<Button-1>", self._row_press)
        self.rows.bind("<B1-Motion>", self._row_drag)
        self.rows.bind("<ButtonRelease-1>", self._row_release)
        self.rows.bind("<Motion>", self._row_hover)
        self.generated, self.origin, self.editable = None, [], False
        self.applied, self.doomed, self.row_drag, self.row_note = None, [], None, ""
        return f

    def _scroll_text(self, parent, font, wrap):
        t = tk.Text(parent, font=font, wrap=wrap, relief="flat", bg=TINT, fg=INK, padx=self.s(12), pady=self.s(10),
                    highlightthickness=0, state="disabled", cursor="arrow")
        bar = ttk.Scrollbar(parent, orient="vertical", command=t.yview)
        t.configure(yscrollcommand=bar.set)
        bar.pack(side="right", fill="y")
        t.pack(side="left", fill="both", expand=True)
        return t

    def _view_accurate(self):
        s = self.s
        f, head = self._view_frame("ACCURATE START")
        self.b_done = ttk.Button(head, text="Done", style="Main.TButton", command=self.accurate_done)
        self.b_done.pack(side="right")
        ttk.Button(head, text="Turn off", command=self.accurate_off).pack(side="right", padx=(s(6), s(6)))
        ttk.Button(head, text="Fit view", command=lambda: self.preview.fit()).pack(side="right")
        self.l_acclayer = self.label(f, "", "small", SOFT)
        self.l_acclayer.pack(fill="x", pady=(0, s(6)))
        key = tk.Frame(f, bg=CARD)
        key.pack(fill="x", pady=(0, s(6)))
        for colour, text in ((GREEN, "already printed"), (RED, "new file starts here"), (BLACK, "still to print")):
            tk.Frame(key, bg=colour, width=s(18), height=s(4)).pack(side="left", padx=(0, s(6)))
            self.label(key, text, "small", SOFT).pack(side="left", padx=(0, s(16)))
        self.label(key, "Scroll to zoom, drag to pan, click a line to pick it", "small", FAINT).pack(side="right")
        # Bottom controls are packed first so the drawing takes whatever is left.
        low = tk.Frame(f, bg=CARD)
        low.pack(side="bottom", fill="x")
        row = tk.Frame(low, bg=CARD)
        row.pack(fill="x", pady=(s(8), 0))
        self.label(row, "1", "bold").pack(side="left")
        self.l_last = self.label(row, "1", "bold")
        self.l_last.pack(side="right")
        self.dot = Dot(row, s, self.set_k)
        self.dot.w.pack(side="left", fill="x", expand=True, padx=s(4))
        row = tk.Frame(low, bg=CARD)
        row.pack(fill="x", pady=(s(4), 0))
        self.label(row, "Start from extrusion").pack(side="left")
        self.v_k = tk.StringVar(value="1")
        self.e_k = ttk.Entry(row, textvariable=self.v_k, width=9, justify="center", font=self.f["bold"])
        self.e_k.pack(side="left", padx=s(8))
        self._apply_button(row, "accurate").pack(side="right")
        self.l_k = self.label(row, "", "small", SOFT)
        self.l_k.pack(side="left")
        self.v_k.trace_add("write", lambda *a: self._typed_k())
        self.e_k.bind("<FocusOut>", lambda e: self._show_k())
        self.e_k.bind("<Return>", lambda e: self._show_k())
        for w in (self.dot.w, self.e_k):
            for keys, step in ((("Left", "Down"), -1), (("Right", "Up"), 1)):
                for name in keys:
                    w.bind("<%s>" % name, lambda e, d=step: self.nudge(d))
                    w.bind("<Shift-%s>" % name, lambda e, d=step * 10: self.nudge(d))
            w.bind("<Next>", lambda e: self.nudge(-100))
            w.bind("<Prior>", lambda e: self.nudge(100))
        self.dot.w.bind("<Home>", lambda e: self.set_k(1))
        self.dot.w.bind("<End>", lambda e: self.set_k(len(self.ext)))
        self.preview = Preview(f, s, self.set_k)
        self.preview.c.pack(fill="both", expand=True)
        return f

    def _recipe_buttons(self, head):
        ttk.Button(head, text="Save adjustments", command=self.save_adjustments).pack(side="right", padx=self.s(6))

    def _view_groups(self):
        s = self.s
        f, head = self._view_frame("RETRACTION ADJUST")
        ttk.Button(head, text="Close", command=lambda: self.show("block")).pack(side="right")
        self._recipe_buttons(head)
        self.label(f, "Grouped by the total distance the head travels while the filament is pulled back. That is the "
                      "whole path, so detours and there-and-back moves can add up to more than the width of the bed. Click a "
                      "number to see those retractions. Tick the groups to remove; the travel moves stay in the file.", "small", SOFT, wraplength=s(640)).pack(fill="x")
        nav = tk.Frame(f, bg=CARD)
        nav.pack(fill="x", pady=(s(10), 0))
        self.label(nav, "Page").pack(side="left", padx=(0, s(6)))
        self.page, self.b_page = 0, []
        for p in range(len(BUCKETS) // PAGE_SIZE):
            b = ttk.Button(nav, text=str(p + 1), width=3, style="Page.TButton", command=lambda p=p: self.set_page(p))
            b.pack(side="left", padx=(0, s(3)))
            self.b_page.append(b)
        self.l_page = self.label(nav, "", "bold")
        self.l_page.pack(side="left", padx=s(8))
        grid = tk.Frame(f, bg=CARD)
        grid.pack(fill="x", pady=(s(10), 0))
        self.label(grid, "Total Retractions:", "bold").grid(row=0, column=0, sticky="w")
        self.l_total = self.label(grid, "0", "bold", anchor="e", width=10)
        self.l_total.grid(row=0, column=1, sticky="e")
        self.l_onpage = self.label(grid, "On this page:")
        self.l_onpage.grid(row=1, column=0, sticky="w", pady=s(4))
        self.l_pagesum = self.label(grid, "0", anchor="e", width=10)
        self.l_pagesum.grid(row=1, column=1, sticky="e")
        self.v_all = tk.BooleanVar()
        self.c_all = ttk.Checkbutton(grid, variable=self.v_all, text="  Select all", command=self._select_page)
        self.c_all.grid(row=1, column=2, sticky="w", padx=(s(18), s(8)))
        self.v_bucket = [tk.BooleanVar() for _ in BUCKETS]
        self.n_bucket, self.l_bucket, self.c_bucket = [], [], []
        for i in range(PAGE_SIZE):
            r = 2 * i + 2
            tk.Frame(grid, bg=EDGE, height=1).grid(row=r, column=0, columnspan=3, sticky="ew")
            name = self.label(grid, "", width=26)
            name.grid(row=r + 1, column=0, sticky="w", pady=s(3))
            n = self.label(grid, "0", anchor="e", width=10)
            n.grid(row=r + 1, column=1, sticky="e")
            n.bind("<Button-1>", lambda e, row=i: self.inspect_group(self.page * PAGE_SIZE + row))
            box = ttk.Checkbutton(grid, command=self._groups_changed)
            box.grid(row=r + 1, column=2, sticky="w", padx=(s(18), s(8)))
            self.n_bucket.append(name)
            self.l_bucket.append(n)
            self.c_bucket.append(box)
        row = tk.Frame(f, bg=CARD)
        row.pack(fill="x", pady=(s(12), 0))
        self.b_trim = ttk.Button(row, text="Trim Retractions", style="Main.TButton", command=self.trim)
        self.b_trim.pack(side="left", anchor="n")
        self.b_undo = ttk.Button(row, text="Restore all", command=self.restore)
        self.b_undo.pack(side="left", anchor="n", padx=s(8))
        side = tk.Frame(row, bg=CARD)
        side.pack(side="right")
        ttk.Button(side, text="Advanced Retraction Reduction", command=lambda: self.show("advanced")).pack(fill="x")
        ttk.Button(side, text="Retraction Analysis", command=self.open_analysis).pack(fill="x", pady=(s(6), 0))
        self.l_groups = self.label(f, "", "small", SOFT, wraplength=s(640))
        self.l_groups.pack(fill="x", pady=(s(10), 0))
        return f

    def _view_advanced(self):
        s = self.s
        f, head = self._view_frame("Advanced Retraction Reduction")
        ttk.Button(head, text="Back to groups", command=lambda: self.show("groups")).pack(side="right")
        self._recipe_buttons(head)
        self.label(f, "Many retractions with little extrusion between them make the gear grind through the filament. "
                      "All lengths here are millimetres of filament.",
                   "small", SOFT, wraplength=s(640)).pack(fill="x")
        self.label(f, "Average extrusion between retractions").pack(fill="x", pady=(s(14), 0))
        self.l_avg = self.label(f, "", "big")
        self.l_avg.pack(fill="x")
        self.l_avg2 = self.label(f, "", "small", SOFT)
        self.l_avg2.pack(fill="x")
        self.label(f, "Desired Average Extrusion Between Retractions:", "bold").pack(fill="x", pady=(s(14), s(4)))
        row = tk.Frame(f, bg=CARD)
        row.pack(fill="x")
        self.v_want = tk.StringVar()
        e = ttk.Entry(row, textvariable=self.v_want, width=8, justify="right")
        e.pack(side="left")
        e.bind("<Return>", lambda ev: self.calculate())
        self.v_want.trace_add("write", lambda *a: self._want_changed())
        self.label(row, "mm").pack(side="left", padx=(s(6), s(14)))
        ttk.Button(row, text="Calculate", command=self.calculate).pack(side="left")
        self.b_remove = ttk.Button(row, text="Remove Retractions", style="Main.TButton", command=self.remove_planned)
        self.b_remove.pack(side="left", padx=s(8))
        self.l_plan = self.label(f, "", wraplength=s(640))
        self.l_plan.pack(fill="x", pady=(s(8), 0))

        self.label(f, "AUTO-FIX", "title").pack(fill="x", pady=(s(18), s(6)))
        Fade(f, ACCENT, CARD, s(2)).w.pack(fill="x", pady=(0, s(8)))
        self.label(f, "Limits how often the same section of filament is pulled back past the gear. Once the limit is "
                      "reached, retractions are removed until fresh filament has moved into place.",
                   "small", SOFT, wraplength=s(640)).pack(fill="x", pady=(s(2), 0))
        self.l_worst = self.label(f, "")
        self.l_worst.pack(fill="x", pady=(s(8), s(6)))
        grid = tk.Frame(f, bg=CARD)
        grid.pack(fill="x")
        self.v_max, self.v_len = tk.StringVar(), tk.StringVar()
        for i, (text, var, unit) in enumerate((("Maximum Retractions Over a Filament Section:", self.v_max, ""),
                                               ("Retraction length:", self.v_len, "mm"))):
            self.label(grid, text, "body" if i else "bold").grid(row=i, column=0, sticky="w", pady=s(2))
            e = ttk.Entry(grid, textvariable=var, width=8, justify="right")
            e.grid(row=i, column=1, padx=s(8))
            self.label(grid, unit).grid(row=i, column=2, sticky="w")
        self.auto_job = None
        self.v_max.trace_add("write", lambda *a: self._autofix_changed())
        self.v_len.trace_add("write", lambda *a: self._autofix_changed())
        row = tk.Frame(f, bg=CARD)
        row.pack(fill="x", pady=(s(8), 0))
        self.b_auto = ttk.Button(row, text="AUTO-FIX", style="Main.TButton", command=self.autofix)
        self.b_auto.pack(side="left")
        self.b_undo2 = ttk.Button(row, text="Restore all", command=self.restore)
        self.b_undo2.pack(side="left", padx=s(8))
        self.l_auto = self.label(f, "", wraplength=s(640))
        self.l_auto.pack(fill="x", pady=(s(8), 0))
        return f

    # --- analysis ------------------------------------------------------------
    LIST_ROWS = 12
    SPEEDS = (1.0, 2.0, 4.0, 0.25, 0.5)

    def _view_analysis(self):
        s = self.s
        f, head = self._view_frame("Retraction Analysis")
        ttk.Button(head, text="Back to groups", command=lambda: self.show("groups")).pack(side="right")
        left = tk.Frame(f, bg=CARD)
        left.pack(side="left", fill="y", padx=(0, s(14)))
        row = tk.Frame(left, bg=CARD)
        row.pack(fill="x")
        self.label(row, "Retracted at least").pack(side="left")
        self.v_few = tk.StringVar(value="2")
        ttk.Entry(row, textvariable=self.v_few, width=4, justify="center").pack(side="left", padx=s(6))
        self.label(row, "times").pack(side="left")
        row = tk.Frame(left, bg=CARD)
        row.pack(fill="x", pady=(s(4), 0))
        self.v_near, self.v_reach, self.v_within = tk.StringVar(), tk.StringVar(value="1"), tk.StringVar(value="5")
        self.label(row, "Near height").pack(side="left")
        ttk.Entry(row, textvariable=self.v_near, width=6, justify="center").pack(side="left", padx=s(5))
        self.label(row, "\u00b1").pack(side="left")
        ttk.Entry(row, textvariable=self.v_reach, width=4, justify="center").pack(side="left", padx=s(5))
        self.label(row, "mm").pack(side="left")
        row = tk.Frame(left, bg=CARD)
        row.pack(fill="x", pady=(s(4), 0))
        self.label(row, "and within").pack(side="left")
        self.e_within = ttk.Entry(row, textvariable=self.v_within, width=4, justify="center")
        self.e_within.pack(side="left", padx=s(5))
        self.label(row, "of the most found there").pack(side="left")
        row = tk.Frame(left, bg=CARD)
        row.pack(fill="x", pady=(s(6), 0))
        self.label(row, "Sort").pack(side="left", padx=(0, s(5)))
        self.sort, self.b_sort = "retractions", {}
        for key, text in (("retractions", "Retractions"), ("sections", "Sections"), ("closest", "Closest")):
            b = self.b_sort[key] = ttk.Button(row, text=text, style="Page.TButton", command=lambda k=key: self.sort_list(k))
            b.pack(side="left", padx=(0, s(3)))
        self.l_found = self.label(left, "", "small", SOFT, wraplength=s(236))
        self.l_found.pack(fill="x", pady=s(6))
        columns = (("Layer", 48), ("Z mm", 54), ("Retractions", 74), ("Sections", 62))
        self.tree = ttk.Treeview(left, columns=[n for n, _ in columns], show="headings", height=self.LIST_ROWS,
                                 selectmode="browse")
        for name, width in columns:
            self.tree.heading(name, text=name)
            self.tree.column(name, width=s(width), anchor="center")
        self.tree.pack(fill="x")
        self.tree.bind("<<TreeviewSelect>>", self._layer_picked)
        row = tk.Frame(left, bg=CARD)
        row.pack(fill="x", pady=(s(8), 0))
        self.b_back = ttk.Button(row, text="Previous", style="Step.TButton", command=lambda: self.turn_list(-1))
        self.b_back.pack(side="left")
        self.b_next = ttk.Button(row, text="Next", style="Step.TButton", command=lambda: self.turn_list(1))
        self.b_next.pack(side="right")
        self.l_list = self.label(row, "", "small", SOFT, anchor="center")
        self.l_list.pack(fill="x", expand=True)

        right = tk.Frame(f, bg=CARD)
        right.pack(side="left", fill="both", expand=True)
        self.l_section = self.label(right, "", "small", SOFT)
        self.l_section.pack(fill="x", pady=(0, s(6)))
        low = tk.Frame(right, bg=CARD)
        low.pack(side="bottom", fill="x", pady=(s(8), 0))
        self.b_play = ttk.Button(low, text="Play", style="Main.TButton", width=8, command=self.play)
        self.b_play.pack(side="left")
        ttk.Button(low, text="\u25c0", style="Step.TButton", width=3, command=lambda: self.turn_section(-1)).pack(
            side="left", padx=(s(14), s(4)))
        self.l_count = self.label(low, "", "h", anchor="center", width=12)
        self.l_count.pack(side="left")
        ttk.Button(low, text="\u25b6", style="Step.TButton", width=3, command=lambda: self.turn_section(1)).pack(
            side="left", padx=s(4))
        self.speed = self.SPEEDS[0]
        self.b_speed = ttk.Button(low, text="Speed 1x", style="Step.TButton", width=10, command=self.next_speed)
        self.b_speed.pack(side="right")
        key = tk.Frame(right, bg=CARD)
        key.pack(side="bottom", fill="x", pady=(s(6), 0))
        for colour, text in ((ORANGE, "retraction, travel"), (ACCENT, "this section"),
                             (DONE, "printed before"), (QUIET, "still to print")):
            tk.Frame(key, bg=colour, width=s(14), height=s(4)).pack(side="left", padx=(0, s(5)))
            self.label(key, text, "small", SOFT).pack(side="left", padx=(0, s(10)))
        self.strip = tk.Canvas(right, height=s(76), bg=TINT, highlightthickness=0)
        self.strip.pack(side="bottom", fill="x", pady=(s(8), 0))
        self.strip.bind("<Configure>", lambda e: self._draw_strip())
        self.sview = SectionView(right, s, self.f["h"])
        self.sview.c.pack(fill="both", expand=True)
        for w in (self.sview.c, self.tree):
            w.bind("<Left>", lambda e: self.turn_section(-1))
            w.bind("<Right>", lambda e: self.turn_section(1))
            w.bind("<space>", lambda e: self.play())
        self.sview.c.configure(takefocus=1)
        self.sview.c.bind("<Button-1>", lambda e: self.sview.c.focus_set(), add="+")
        self.found, self.listed, self.list_page, self.shown, self.play_job, self.few_job = [], [], 0, None, None, None
        self.near_job = None
        self.found_for = None
        self.v_few.trace_add("write", lambda *a: self._few_changed())
        for v in (self.v_near, self.v_reach, self.v_within):
            v.trace_add("write", lambda *a: self._near_changed())
        return f

    def open_analysis(self):
        limit = self.v_max.get().strip()
        if limit.isdigit() and 0 < int(limit) < 1000:
            self.v_few.set(str(int(limit) + 1))         # everything over the AUTO-FIX limit
        self.show("analysis")
        self.analyse()

    def _few_changed(self):
        if self.few_job:
            self.root.after_cancel(self.few_job)
        self.few_job = self.root.after(300, self.analyse)

    def analyse(self):
        """Find the worked sections among the retractions still in the file."""
        if self.few_job:
            self.root.after_cancel(self.few_job)
            self.few_job = None
        if self.view != "analysis" or not self.plan:
            return
        self.pause()
        text, length = self.v_few.get().strip(), self._length()
        if not text.isdigit() or int(text) < 2 or length is None:
            self._show_found(None, [], "Enter 2 or more." if length is not None else
                             "Enter the retraction length under Advanced Retraction Reduction first.")
            return
        gf, plan, few, asked = self.gf, self.plan, int(text), object()
        self.found_for = asked
        self.work(lambda: find_sections(gf, plan, length, few),
                  lambda found: self._show_found(plan, found, None) if self.found_for is asked else None, "Analysing")

    def _show_found(self, plan, found, problem):
        self.found, self.shown = found, None
        self.sview.load([], [])
        self.arrange(problem)

    def _near_changed(self):
        if self.near_job:
            self.root.after_cancel(self.near_job)
        self.near_job = self.root.after(300, self.arrange)

    def sort_list(self, key):
        self.sort = key
        self.arrange()

    def arrange(self, problem=None):
        """Apply the height filter and the sort order to what the analysis found."""
        if self.near_job:
            self.root.after_cancel(self.near_job)
            self.near_job = None
        for key, b in self.b_sort.items():
            b.configure(style="PageOn.TButton" if key == self.sort else "Page.TButton")
        if not self.gf:
            return
        value = lambda v: number(v.get().strip().replace(",", ".").rstrip("m "))
        near, reach, within = value(self.v_near), value(self.v_reach), value(self.v_within)
        if self.v_near.get().strip() and (near is None or reach is None or within is None or reach < 0 or within < 0):
            problem = problem or "Check the three numbers for Near height."
            near = None
        self.listed = pick_layers(self.found, [l.z for l in self.gf.layers], near, reach or 0.0, within or 0.0, self.sort)
        total, n = sum(len(sections) for _, _, sections in self.listed), len(self.listed)
        text = "{:,} section{} on {:,} layer{}".format(total, "" if total == 1 else "s", n, "" if n == 1 else "s")
        if near is not None:
            text = (text + " from Z {} to {} mm. Most: {}.".format(fmt(near - reach), fmt(near + reach),
                                                                   max(top for _, top, _ in self.listed))
                    if n else "None of these within %s mm of Z %s." % (fmt(reach), fmt(near)))
        elif not n:
            text = "No filament section is retracted that often."
        self.l_found.configure(fg=RED if problem else SOFT, text=problem or text)
        self.list_page = 0
        still = self.shown and self._row_of(self.shown["layer"]) is not None
        if still:
            self.list_page = self._row_of(self.shown["layer"]) // self.LIST_ROWS
        else:
            self.pause()
            self.shown = None
            self.sview.load([], [])
        self._list_page(select=not still)
        self._show_section()

    def _row_of(self, layer):
        return next((n for n, row in enumerate(self.listed) if row[0] == layer), None)

    def turn_list(self, d):
        self.list_page += d
        self._list_page()

    def _list_page(self, select=False):
        pages = max(1, -(-len(self.listed) // self.LIST_ROWS))
        self.list_page = max(0, min(pages - 1, self.list_page))
        self.tree.delete(*self.tree.get_children())
        first = self.list_page * self.LIST_ROWS
        for n, (layer, top, sections) in enumerate(self.listed[first:first + self.LIST_ROWS], first):
            self.tree.insert("", "end", iid=str(n), values=(layer + 1, fmt(self.gf.layers[layer].z, 2), top, len(sections)))
        self.l_list.configure(text="Page %d of %d" % (self.list_page + 1, pages))
        self.b_back.state(["!disabled" if self.list_page else "disabled"])
        self.b_next.state(["!disabled" if self.list_page < pages - 1 else "disabled"])
        current = str(self._row_of(self.shown["layer"])) if self.shown else "0" if select else None
        if current is not None and self.tree.exists(current):
            self.tree.selection_set(current)
            self.tree.focus(current)

    def _layer_picked(self, _=None):
        chosen = self.tree.selection()
        if not chosen or self.shown and self.shown["layer"] == self.listed[int(chosen[0])][0]:
            return
        self.pause()
        row, gf, plan, length = int(chosen[0]), self.gf, self.plan, self._length() or 0.0
        layer, top, sections = self.listed[row]
        self.shown = shown = dict(layer=layer, sections=sections, ready=False)

        def read():
            items = [[plan.items[i] for i in section] for section in sections]
            begin = min(gf.layers[layer].off, items[0][0].off)      # a section can start on the layer below
            moves = nozzle_path(gf, begin, gf.layers[layer].end)
            offs, reached = [m.off for m in moves], [0.0]
            for m in moves:
                reached.append(reached[-1] + m.length)

            def mark(t):
                n = bisect.bisect_left(offs, t.off)                 # moves made before this retraction
                x, y = moves[n - 1].pts[-1] if n else moves[0].pts[0] if moves else (0.0, 0.0)
                return x, y, reached[n], t.off >= gf.layers[layer].off
            marks = [[mark(t) for t in section] for section in items]
            bars = [[(t.pos - max(t.length, length), t.pos) for t in section] for section in items]
            return moves, marks, bars

        def done(result):
            if self.shown is not shown:
                return                          # another layer was picked meanwhile
            moves, marks, bars = result
            shown.update(ready=True, bars=bars, marks=marks, at=0, step=len(bars[0]), spot=marks[0][-1][2], fresh=True)
            self.sview.load(moves, marks)
            self._show_section()
        self._show_section()
        self.work(read, done, "Reading the layer")

    def _show_section(self):
        """Bring the drawing, the counter and the filament strip in line with the current step."""
        d = self.shown
        ready = bool(d and d["ready"])
        self.b_play.state(["!disabled" if ready else "disabled"])
        if not ready:
            self.l_count.configure(text="")
            self.l_section.configure(text="Reading the layer" if d else "Pick a layer on the left." if self.listed else "")
            self._draw_strip()
            return
        section = [self.plan.items[i] for i in d["sections"][d["at"]]]
        self.l_count.configure(text="%d of %d" % (d["at"] + 1, len(d["sections"])))
        fed, below = section[-1].pos - section[0].pos, sum(t.off < self.gf.layers[d["layer"]].off for t in section)
        self.l_section.configure(text="Layer {:,}: {} of {} retractions, with {} mm of filament extruded between the first "
                                 "and the last.{}".format(d["layer"] + 1, d["step"], len(section), fmt(fed, 2),
                                                          " Hollow dots: %d on the layer below." % below if below else ""))
        self.sview.go(d["at"], d["step"], d["spot"])
        self._draw_strip()

    def _draw_strip(self):
        """The bit of filament itself: one bar for each time it was pulled back."""
        c, s, d = self.strip, self.s, self.shown
        c.delete("all")
        if not (d and d["ready"]):
            return
        bars = d["bars"][d["at"]]
        low, high = min(a for a, _ in bars), max(b for _, b in bars)
        left, right, top, bottom = s(12), c.winfo_width() - s(12), s(20), c.winfo_height() - s(6)
        place = lambda v: left + (right - left) * (v - low) / max(1e-6, high - low)
        a, b = max(a for a, _ in bars), min(b for _, b in bars)
        if b > a:                               # pulled back every time
            c.create_rectangle(place(a), top - s(2), place(b), bottom, fill="#fbd9b8", outline="")
        c.create_text(left, s(10), anchor="w", font=self.f["small"], fill=SOFT,
                      text="Filament, %s mm. One bar per retraction; the shaded part is pulled back every time." % fmt(high - low, 1))
        tall = (bottom - top) / len(bars)
        for n, (a, b) in enumerate(bars[:d["step"]]):
            y = top + n * tall
            c.create_rectangle(place(a), y, max(place(a) + 1, place(b)), y + max(1, tall * .7), outline="",
                               fill=RED if n == d["step"] - 1 else ORANGE)

    def turn_section(self, d):
        """Step to the next or previous section, and carry on from there if it is playing."""
        shown = self.shown
        if not (shown and shown["ready"]):
            return "break"
        playing = self.play_job is not None
        self.pause()
        shown["at"] = (shown["at"] + d) % len(shown["sections"])
        marks = shown["marks"][shown["at"]]
        shown["step"], shown["fresh"] = 0 if playing else len(marks), False
        shown["spot"] = marks[0 if playing else -1][2]
        self._show_section()
        if playing:
            self._keep_playing()
        return "break"

    def play(self):
        shown = self.shown
        if self.play_job is not None:
            self.pause()
            return "break"
        if not (shown and shown["ready"]):
            return "break"
        last = shown["at"] == len(shown["sections"]) - 1 and shown["step"] == len(shown["bars"][-1])
        if shown["fresh"] or last:              # from the beginning of the layer
            shown.update(at=0, step=0, spot=0.0, fresh=False)
            self._show_section()
        self._keep_playing()
        return "break"

    def pause(self):
        if getattr(self, "play_job", None) is not None:
            self.root.after_cancel(self.play_job)
            self.play_job = None
            self.b_play.configure(text="Play")

    def next_speed(self):
        self.speed = self.SPEEDS[(self.SPEEDS.index(self.speed) + 1) % len(self.SPEEDS)]
        self.b_speed.configure(text="Speed %sx" % fmt(self.speed))
        if self.play_job is not None:
            self._plan_leg()

    def _keep_playing(self):
        self.b_play.configure(text="Pause")
        self._plan_leg()
        self.play_job = self.root.after(20, self._tick)

    def _plan_leg(self):
        """Work out how fast to cover the path to the next retraction.

        Short stretches take long enough to follow by eye, and long ones are
        sped up, so a leg lasts between 0.2 and 2 seconds at normal speed.
        """
        shown = self.shown
        marks = shown["marks"][shown["at"]]
        self.leg_from, self.leg_start = shown["spot"], time.monotonic()
        if shown["step"] < len(marks):
            self.leg_to = max(shown["spot"], marks[shown["step"]][2])
            self.leg_time = max(0.2, min(2.0, (self.leg_to - self.leg_from) / 80.0)) / self.speed
        else:                                   # section finished: hold it for a moment
            self.leg_to, self.leg_time = shown["spot"], 0.8 / self.speed

    def _tick(self):
        """Move the nozzle on. At a retraction, mark it; after a section's last, go on to the next section."""
        shown = self.shown
        part = min(1.0, (time.monotonic() - self.leg_start) / self.leg_time)
        shown["spot"] = self.leg_from + (self.leg_to - self.leg_from) * part
        if part < 1.0:
            self.sview.go(shown["at"], shown["step"], shown["spot"])
        else:
            if shown["step"] < len(shown["bars"][shown["at"]]):
                shown["step"] += 1
            elif shown["at"] < len(shown["sections"]) - 1:
                shown.update(at=shown["at"] + 1, step=0)
            else:
                self.play_job = None
                self.b_play.configure(text="Play")
                return
            self._show_section()
            self._plan_leg()
        self.play_job = self.root.after(20, self._tick)

    # --- background work -----------------------------------------------------
    def work(self, func, done, text):
        """Run func off the window thread, then done(result) back on it."""
        self.busy += 1
        self.bar["value"] = 0
        self.bar.pack(side="right", padx=(0, self.made_width + self.s(20)))
        self.place_head()

        def run():
            try:
                self.queue.put(("done", done, func()))
            except GcodeError as err:
                self.queue.put(("fail", None, str(err)))
            except MemoryError:
                self.queue.put(("fail", None, "There isn't enough memory to open this file."))
            except Exception as err:
                self.queue.put(("fail", None, "%s failed: %s: %s" % (text, type(err).__name__, err)))
        threading.Thread(target=run, daemon=True).start()

    def _poll(self):
        try:
            while True:
                kind, a, b = self.queue.get_nowait()
                if kind == "progress":
                    self.bar["value"] = a
                    self.l_info.configure(text=b)
                    continue
                if kind == "drop":
                    self.root.after(1, lambda paths=a: self.drop(paths))
                    continue
                self.busy -= 1
                if not self.busy:
                    self.bar.pack_forget()
                    self.place_head()
                if kind == "done":
                    a(b)
                else:
                    self._refresh()
                    self.notice(b, True)
        except queue.Empty:
            pass
        self.root.after(40, self._poll)

    # --- loading -------------------------------------------------------------
    def ask_load(self):
        path = filedialog.askopenfilename(parent=self.root, title="Open the original G-code file",
                                          filetypes=[("G-code", "*.gcode *.gco *.g *.gc *.nc"), ("All files", "*.*")])
        if path:
            self.load(path)

    def drop(self, paths):
        """Load a dropped file; if something is still running, wait for it."""
        paths = [p for p in paths if os.path.isfile(p)]
        if not paths:
            self.notice("Drop a G-code file here, not a folder.", True)
        elif self.busy:
            self.root.after(200, lambda: self.drop(paths))
        else:
            self.load(next((p for p in paths if p.lower().endswith((".gcode", ".gco", ".g", ".gc", ".nc"))), paths[0]))

    def load(self, path):
        if self.busy:
            return
        self.b_load.state(["disabled"])
        tell = lambda frac, text: self.queue.put(("progress", frac, text))
        self.work(lambda: GcodeFile(path, tell), self._loaded, "Loading")

    def _loaded(self, gf):
        self.gf, self.plan = gf, RetractionPlan(gf)
        self.index, self.ext, self.k, self.base, self.base_cache = None, [], 0, None, None
        self.finished = False
        self.accurate, self.planned, self.trimmed = False, None, set()
        self.generated, self.applied, self.doomed, self.row_note = None, None, [], ""    # edits belonged to the old file
        for key in ("nozzle", "bed", "fan"):
            self.vars[key].set("")
        self.auto, self.page = {}, 0
        for v in self.v_bucket:
            v.set(False)
        self.v_want.set("")
        self.v_max.set("")
        length = typical_retraction(gf)
        self.auto_length = fmt(length, 2) if length else ""
        self.v_len.set(self.auto_length)
        self.l_auto.configure(text="")
        self.found, self.listed, self.shown, self.found_for = [], [], None, None
        self.v_few.set("2")
        self.v_near.set("")
        self.quiet = True
        self.v_z.set("")
        self.quiet = False
        self.show("block")
        self.e_z.focus_set()

    # --- choosing the layer --------------------------------------------------
    def _typed_height(self):
        if self.quiet or not self.gf:
            return
        if self.typing_job:
            self.root.after_cancel(self.typing_job)
        self.typing_job = self.root.after(300, self._match_height)

    def _match_height(self):
        self.typing_job = None
        z = number(self.v_z.get().strip().replace(",", ".").rstrip("m "))
        if z is None or not math.isfinite(z):
            self._no_layer()
            return
        i = self.gf.layer_after(z)
        if i == len(self.gf.layers):
            self._no_layer(finished=True)
            return
        self.finished = False
        if i != self.index:
            self.select(i)
        else:
            self._refresh()

    def _no_layer(self, finished=False):
        """Nothing to resume from: no height yet, or the whole print is already there."""
        self.job_id += 1
        self.index, self.ext, self.base, self.finished = None, [], None, finished
        self._refresh()

    def _printed_height(self, i):
        """Z of the layer below layer i, as text; 0 is the bare bed."""
        return fmt(self.gf.layers[i - 1].z) if i else "0"

    def step_layer(self, d):
        if not self.gf:
            return "break"
        now = len(self.gf.layers) if self.finished else -1 if self.index is None else self.index
        i = max(0, min(len(self.gf.layers) - 1, now + d))
        self.finished = False
        self.quiet = True
        self.v_z.set(self._printed_height(i))           # the box always holds the last printed layer
        self.quiet = False
        if i != self.index:
            self.select(i)
        return "break"

    def select(self, i):
        self.index, self.ext, self.base, self.k = i, [], None, 0
        self.job_id += 1
        self._lock_block(True)              # until the new layer has been read
        self._refresh()
        if self.update_job:
            self.root.after_cancel(self.update_job)
            self.update_job = None
        job = self.job_id
        self.root.after(150, lambda: self._read_layer(job))

    def _read_layer(self, job):
        if job != self.job_id:
            return                          # another layer was chosen meanwhile
        gf, i, cache = self.gf, self.index, self.base_cache

        def read():
            off = gf.layers[i].off
            if cache and cache[0] <= off:
                st = cache[1].copy().feed(gf.data, cache[0], off, gf.layers[0].off)
            else:
                st = Settings().feed(gf.data, 0, off, gf.layers[0].off)
            return job, off, st, layer_extrusions(gf, i)
        self.work(read, self._layer_read, "Reading the layer")

    def _layer_read(self, result):
        job, off, st, ext = result
        if job != self.job_id:
            return
        self.base_cache = (off, st)
        self.base, self.ext, self.k = st, ext, 0
        self._show_k()
        self.dot.set(1, len(ext))
        self.l_last.configure(text="{:,}".format(len(ext)))
        self.preview.show(ext, 0)
        self.update()

    # --- accurate start ------------------------------------------------------
    def toggle_accurate(self):
        self.accurate = True
        self.show("accurate")
        self.dot.w.focus_set()

    def accurate_done(self):
        """Back to the start block, keeping the chosen start point."""
        self._show_k()                  # tidy up a half-typed number
        if self.update_job:             # bring the block up to date before it is shown
            self.root.after_cancel(self.update_job)
            self.update()
        self.show("block")

    def accurate_off(self):
        self.accurate = False
        self.set_k(1)
        self.show("block")

    def nudge(self, d):
        self.set_k(self.k + 1 + d)
        return "break"

    def set_k(self, n):
        if not self.ext:
            return
        self.k = max(1, min(len(self.ext), n)) - 1
        self._show_k()
        self._k_changed()

    def _k_changed(self):
        self.dot.set(self.k + 1)
        self.preview.set(self.k)
        self._describe_k()
        self.schedule_update()

    def _describe_k(self):
        if self.ext:
            e = self.ext[self.k]
            x, y = e.pts[0]
            self.l_k.configure(text="of {:,}     {}starts at X{:.2f}  Y{:.2f}".format(
                len(self.ext), e.kind + ", " if e.kind else "", x, y))
        else:
            self.l_k.configure(text="")

    def _show_k(self):
        self.quiet = True
        self.v_k.set(str(self.k + 1))
        self.quiet = False
        self._describe_k()

    def _typed_k(self):
        if self.quiet or not self.ext:
            return
        try:
            n = int(self.v_k.get().strip().replace(",", ""))
        except ValueError:
            return
        k = max(1, min(len(self.ext), n)) - 1
        if k != self.k:
            self.k = k
            self._k_changed()

    # --- settings and start block --------------------------------------------
    def schedule_update(self):
        if self.quiet:
            return
        if self.update_job:
            self.root.after_cancel(self.update_job)
        self.update_job = self.root.after(150, self.update)

    def current_settings(self):
        layer = self.gf.layers[self.index]
        return self.base.copy().feed(self.gf.data, layer.off, self.ext[self.k].off, self.gf.layers[0].off)

    def _autofill(self, key, value):
        text = "" if value is None else fmt(value, 1)
        if self.vars[key].get() == self.auto.get(key, ""):      # untouched by the user
            self.vars[key].set(text)
        self.auto[key] = text

    def options(self, strict):
        """Read the fields. With strict, raise GcodeError on anything unusable."""
        limits = {"nozzle": (0, 550, "nozzle temperature"), "bed": (0, 200, "bed temperature"),
                  "fan": (0, 100, "fan speed"), "lift": (0.5, 100, "lift height"),
                  "purge": (0, 50, "prime length")}
        got = {}
        for key, (low, high, name) in limits.items():
            text = self.vars[key].get().strip().replace(",", ".")
            v = number(text)
            if v is None and key == "fan" and not text:
                got[key] = None
                continue
            if v is None or not low <= v <= high:
                if strict:
                    raise GcodeError("Enter the %s: a number from %s to %s.%s" % (
                        name, fmt(low), fmt(high), " Use 0 if the bed isn't heated." if key == "bed" else ""))
                v = {"lift": 5.0, "purge": 2.0}.get(key, 0.0)
            got[key] = v
        if strict and got["nozzle"] < 150:
            raise GcodeError("A nozzle temperature of %s°C is too low to print with. Enter the printing temperature."
                             % fmt(got["nozzle"]))
        fan = got["fan"]
        if self.vars["fan"].get() == self.auto.get("fan", ""):
            fan = None                      # unchanged: keep the file's own fan commands
        return Options(got["nozzle"], got["bed"], fan, got["lift"], got["purge"])

    def update(self, force=False):
        self.update_job = None
        if self.gf and self.ext and self.base:
            st = self.current_settings()
            self.quiet = True
            nozzle, src_n, _ = st.nozzle_temp(self.gf.config)
            bed, src_b = st.bed_temp(self.gf.config)
            self._autofill("nozzle", nozzle)
            self._autofill("bed", bed)
            self._autofill("fan", st.fan_percent())
            self.quiet = False
            self.l_source.configure(text="Nozzle from: %s\nBed from: %s" % (src_n, src_b))
            new = start_block(self.gf, self.index, self.k, self.ext[self.k], len(self.ext), st, self.options(False))
            self._rebuild(new.split("\n"), force)
            notes = checks(self.gf, self.index, st)
            if notes:
                self.warn.configure(text="Check before printing\n" + "\n".join("•  " + n for n in notes))
                self.warn.pack(fill="x", pady=(self.s(8), 0), before=self.block_box)
            else:
                self.warn.pack_forget()
        self._refresh()

    def _show_heat(self, ready):
        """The reminder under the Save button."""
        nozzle, bed = self.final_temperatures()
        if ready and self.doomed:
            parts = [("Press Apply to use your change. It removes edits, shown in red in the start block.", "hot")]
        elif not ready or not nozzle or bed is None:
            self.t_heat.pack_forget()
            return
        else:
            parts = [("Heat the extruder to ", ""), (fmt(nozzle) + "°C", "hot")]
            if bed:
                parts += [(" and the bed to ", ""), (fmt(bed) + "°C", "hot")]
            parts.append((" before starting the print!", ""))
        t = self.t_heat
        t.configure(state="normal")
        t.delete("1.0", "end")
        for text, tag in parts:
            t.insert("end", text, ("all", tag) if tag else "all")
        t.configure(state="disabled")
        t.pack(fill="x", pady=(self.s(6), 0))

    # The block as the program built it is kept in self.generated. What is on
    # screen may differ from it; self.origin says where each row came from.
    def block_lines(self):
        return self.t_block.get("1.0", "end-1c").split("\n")

    @property
    def edited(self):
        return self.generated is not None and self.block_lines() != self.generated

    def _field_values(self):
        values = {key: v.get().strip() for key, v in self.vars.items()}
        values.update(height=self.index, accurate=self.k)
        return values

    def _changed_settings(self):
        """Settings the user has changed since the block on screen was built."""
        if not self.applied:
            return set()
        now, was = self._field_values(), self.applied
        moved = now["height"] != was["height"]
        changed = {key for key in now if now[key] != was[key]}
        if moved or "accurate" in changed:      # values that simply follow the layer are not the user's doing
            changed -= {key for key in ("nozzle", "bed", "fan") if now[key] == self.auto.get(key, "")}
        if moved and not self.k:
            changed.discard("accurate")
        return changed

    def _rebuild(self, new, force=False):
        """Show a newly built block with the user's edits carried over.

        If an edit would be lost, nothing changes until the user presses Apply.
        """
        self.doomed = []
        if self.generated is None:
            self._show_lines(new, new)
        elif new != self.generated:
            text = self.block_lines()
            if text == self.generated:
                self._show_lines(new, new)
            else:
                lines, added, check, lost = merge_edits(self.generated, text, new, self._changed_settings())
                if lost and not force:
                    self.doomed = lost
                else:
                    # A line still waiting to be checked stays marked.
                    waiting = {n for n in range(len(text)) if "check" in self.t_block.tag_names("%d.0" % (n + 1))}
                    self._show_lines(lines, new, check | {m for m, n in added.items() if n in waiting})
        if not self.doomed:
            self.applied = self._field_values()
        self._lock_block(False)
        self._annotate()

    def _show_lines(self, lines, generated, check=()):
        t = self.t_block
        top = t.yview()[0]
        t.configure(state="normal")
        t.delete("1.0", "end")
        t.insert("1.0", "\n".join(lines))
        for row in check:
            t.tag_add("check", "%d.0" % (row + 1), "%d.0" % (row + 2))
        t.edit_reset()
        t.edit_modified(False)
        self.generated = list(generated)
        t.yview_moveto(top)

    def _placeholder(self, text):
        """No block yet. A block that is already there stays, so edits are not lost."""
        if self.generated is None:
            t = self.t_block
            t.configure(state="normal")
            t.delete("1.0", "end")
            t.insert("1.0", text)
            t.edit_reset()
            t.edit_modified(False)
            self.origin = []
        self._lock_block(True)
        self._annotate()

    def _lock_block(self, locked):
        self.editable = not locked
        self.t_block.configure(state="disabled" if locked else "normal", cursor="arrow" if locked else "xterm",
                               bg=TINT if locked else "#ffffff")

    def _annotate(self):
        """Colour comments and edits, number the rows, and update the notes around the block."""
        t, lines = self.t_block, self.block_lines()
        built = self.generated
        self.origin = match_lines(built, lines) if built is not None else [0] * len(lines)
        for tag in ("note", "changed", "doomed"):
            t.tag_remove(tag, "1.0", "end")
        for n, (line, i) in enumerate(zip(lines, self.origin), 1):
            if ";" in line:
                t.tag_add("note", "%d.%d" % (n, line.index(";")), "%d.end" % n)
            if i is None:
                continue
            t.tag_remove("check", "%d.0" % n, "%d.0" % (n + 1))
            if built is not None and line != built[i]:
                for a, b in edited_spans(built[i], line):
                    t.tag_add("changed", "%d.%d" % (n, a), "%d.%d" % (n, b))
        for row in self.doomed:
            t.tag_add("doomed", "%d.0" % (row + 1), "%d.0" % (row + 2))
        self._draw_rows()
        self._edit_note()

    def _edit_note(self):
        edited, count = self.edited, len(self.doomed)
        colour = SOFT
        if count:
            colour, text = RED, ("Your change would remove %s, shown in red. Press Apply beside the setting to go ahead, "
                                 "or put the setting back." % ("an edit" if count == 1 else "%d edits" % count))
        elif self.row_note:
            text = self.row_note
        elif self.t_block.tag_ranges("check") and edited:
            colour, text = RED, ("Light red rows are lines you added. Check they are in the right place: drag the line "
                                 "number to move one, or click it if it is fine.")
        elif edited:
            text = "Edited by hand. Your edits are kept when you change a setting. Drag a line number to move a line you added."
        else:
            text = "This replaces the original start routine in the new file." + (
                " You can edit it here." if self.editable else "")
        self.l_edit.configure(text=text, fg=colour)
        if edited and self.editable:
            self.b_reset.pack(side="right")
        else:
            self.b_reset.pack_forget()

    def _block_modified(self, _=None):
        if not self.t_block.edit_modified():
            return
        self.t_block.edit_modified(False)
        self.row_note = ""
        if self.doomed:                 # the edit may have settled it, so look again
            self.doomed = []
            self.schedule_update()
        self._annotate()
        self._show_heat(bool(self.ext and self.base))

    def reset_block(self):
        self._show_lines(self.generated, self.generated)
        self.update()

    # --- line numbers --------------------------------------------------------
    def _draw_rows(self):
        c, t = self.rows, self.t_block
        c.delete("all")
        n = int(t.index("@0,0").split(".")[0])
        total = len(self.origin)
        while n <= total:
            box = t.dlineinfo("%d.0" % n)
            if not box:
                break
            mine = self.origin[n - 1] is None
            if mine:
                c.create_rectangle(0, box[1], self.s(46), box[1] + box[3], fill="#dfe4ea", outline="")
            c.create_text(self.s(38), box[1] + box[3] // 2, text=str(n), anchor="e", fill=INK if mine else FAINT,
                          font=self.f["mono"])
            n += 1

    def _row_at(self, y):
        return int(self.t_block.index("@0,%d" % y).split(".")[0])

    def _row_hover(self, event):
        n = self._row_at(event.y)
        mine = self.editable and n <= len(self.origin) and self.origin[n - 1] is None
        self.rows.configure(cursor="sb_v_double_arrow" if mine else "arrow")

    def _row_press(self, event):
        n = self._row_at(event.y)
        self.row_drag = None
        if not self.editable or n > len(self.origin):
            return
        if self.origin[n - 1] is not None:
            self.row_note = "Only lines you added can be moved. The program's own lines have to stay in order."
            self._edit_note()
            return
        self.row_note = ""
        self.row_drag = [n, None]

    def _row_drag(self, event):
        if not self.row_drag:
            return
        t = self.t_block
        y = max(0, min(t.winfo_height() - 2, event.y))
        if event.y < self.s(14):
            t.yview_scroll(-1, "units")
        elif event.y > t.winfo_height() - self.s(14):
            t.yview_scroll(1, "units")
        n = self._row_at(y)
        box = t.dlineinfo("%d.0" % n)
        if not box:
            return
        below = y > box[1] + box[3] / 2
        self.row_drag[1] = n if below else n - 1        # rows above the drop point
        self.drop_line.place(x=0, y=box[1] + (box[3] if below else 0) - 1, relwidth=1, bordermode="outside")

    def _row_release(self, _):
        self.drop_line.place_forget()
        if not self.row_drag:
            return
        (n, gap), self.row_drag = self.row_drag, None
        t = self.t_block
        if gap is None or gap in (n - 1, n):            # a click: the line is fine where it is
            t.tag_remove("check", "%d.0" % n, "%d.0" % (n + 1))
            self._edit_note()
            return
        self.move_row(n, gap)

    def move_row(self, n, gap):
        """Move row n so that it follows the first `gap` rows. One step for undo."""
        t = self.t_block
        text, last = t.get("%d.0" % n, "%d.end" % n), len(self.block_lines())
        t.configure(autoseparators=False)
        t.edit_separator()
        if n < last:
            t.delete("%d.0" % n, "%d.0" % (n + 1))
        else:
            t.delete("%d.end" % (n - 1), "%d.end" % n)
        if gap > n:
            gap -= 1
        if gap >= last - 1:
            t.insert("end-1c", "\n" + text, "")
        else:
            t.insert("%d.0" % (gap + 1), text + "\n", "")
        t.edit_separator()
        t.configure(autoseparators=True)
        self._block_modified()

    def final_temperatures(self):
        """(nozzle, bed) as they will be saved, including any hand edits."""
        nozzle, bed = (number(self.vars[k].get().strip().replace(",", ".")) for k in ("nozzle", "bed"))
        if self.edited:
            st = Settings()
            for line in self.block_lines():
                line = line.split(";", 1)[0].strip()
                if line:
                    st.command(line)
            nozzle, bed = st.nozzle_temp()[0], st.bed_temp()[0] or 0
        return nozzle, bed

    # --- retractions ---------------------------------------------------------
    def toggle_retractions(self):
        self.show("block" if self.view in ("groups", "advanced", "analysis") else "groups")

    def _groups_changed(self):
        self._refresh()

    def set_page(self, page):
        self.page = page
        self._refresh()

    # --- saved adjustments ---------------------------------------------------
    def save_adjustments(self):
        """Keep the ticked groups and the two advanced values for use on other files."""
        def value(var, name, whole=False):
            text = var.get().strip().replace(",", ".")
            v = number(text)
            if not text:
                return None
            if v is None or not 0 < v < 1e6 or whole and v != int(v):
                raise GcodeError("Check the %s, or leave it empty." % name)
            return int(v) if whole else v
        try:
            recipe = dict(groups=self.trimmed | {i for i, v in enumerate(self.v_bucket) if v.get()},
                          average=value(self.v_want, "desired average extrusion"),
                          maximum=value(self.v_max, "maximum retractions over a filament section", True),
                          length=None if self.v_len.get().strip() == self.auto_length else
                          value(self.v_len, "retraction length"))
            if not (recipe["groups"] or recipe["average"] or recipe["maximum"]):
                raise GcodeError("There is nothing to save yet. Tick some groups, or enter a desired average or a maximum "
                                 "under Advanced Retraction Reduction.")
            save_recipe(recipe)
        except GcodeError as err:
            self.notice(str(err), True)
            return
        self._refresh()
        self.notice("Adjustments saved\n\n" + "\n".join(describe_recipe(recipe)) +
                    "\n\nThey are applied in this order. To use them, press Apply saved adjustments, or drop a G-code file "
                    "onto the program's icon. The new file is saved next to the program with _adj added to its name.\n\nOnly one "
                    "set is kept, so saving again replaces this one.")

    def apply_saved(self):
        """Apply the saved adjustments to the loaded file and save it straight away."""
        if self.busy or not self.gf:
            return
        gf = self.gf
        self.work(lambda: (gf, load_recipe()) , lambda got: self.work(
            lambda: got + adjust_and_save(*got), self._adjusted, "Applying saved adjustments"), "Reading saved adjustments")

    def _adjusted(self, result):
        gf, recipe, plan, path = result
        if gf is self.gf:
            self._use_plan(plan, recipe)
        self.notice(self._adjust_report([(gf, plan, path)], recipe, []))

    def _use_plan(self, plan, recipe):
        """Show the outcome in the retraction panels too."""
        self.plan, self.trimmed = plan, set(recipe["groups"])
        for v in self.v_bucket:
            v.set(False)
        self.v_want.set(fmt(recipe["average"]) if recipe["average"] else "")
        self.v_max.set(str(recipe["maximum"] or ""))
        if recipe["length"]:
            self.v_len.set(fmt(recipe["length"]))
        self._retractions_changed()

    def _adjust_report(self, done, recipe, failed):
        lines = ["{}: {:,} of {:,} retractions removed".format(os.path.basename(path), len(plan.removed), len(plan.items))
                 for _, plan, path in done]
        text = ""
        if done:
            text = "Saved adjusted file%s\n\n%s\n\nApplied:\n%s\n\n%s the whole print, saved in:\n%s" % (
                "" if len(done) == 1 else "s", "\n".join(lines), "\n".join(describe_recipe(recipe)),
                "This is" if len(done) == 1 else "Each is", program_folder())
        if failed:
            text += ("\n\n" if text else "") + "Not done:\n" + "\n".join(failed)
        return text

    def opened_with(self, paths):
        """Files dropped onto the program's icon. With saved adjustments, apply them and save at once."""
        if not os.path.isfile(recipe_path()):
            self.load(paths[0])
            return
        self.b_load.state(["disabled"])

        def run():
            recipe, done, failed = load_recipe(), [], []
            for n, path in enumerate(paths):
                name = os.path.basename(path)
                tell = lambda frac, text: self.queue.put(("progress", (n + frac) / len(paths), "%s: %s" % (name, text)))
                try:
                    gf = GcodeFile(path, tell)
                    done[:] = [(None, p, out) for _, p, out in done]        # keep only the last file in memory
                    done.append((gf,) + adjust_and_save(gf, recipe))
                except (GcodeError, OSError) as err:
                    failed.append("%s: %s" % (name, err))
            return recipe, done, failed

        def finish(result):
            recipe, done, failed = result
            if done and done[-1][0]:
                self._loaded(done[-1][0])
                self._use_plan(done[-1][1], recipe)
            self._refresh()
            self.notice(self._adjust_report(done, recipe, failed), not done)
        self.work(run, finish, "Applying saved adjustments")

    def inspect_group(self, bucket):
        """List the retractions in one group, with their G-code, so the distances can be checked."""
        gf, plan, limit = self.gf, self.plan, 500
        found = [i for i in plan.kept() if bucket_of(plan.items[i].travel) == bucket]
        if not found:
            return

        def read():
            out, line, last = [], 1, 0
            for i in found[:limit]:
                d = describe_retraction(gf, plan.items[i])
                line += gf.data.count(b"\n", last, d["off"])
                last = d["off"]
                d["line"] = line
                out.append(d)
            return out
        self.work(read, lambda rows: self._show_group(bucket, len(found), rows), "Reading retractions")

    def _show_group(self, bucket, total, rows):
        s = self.s
        w = self.popup("Retractions %s" % BUCKETS[bucket])
        w.geometry("%dx%d" % (s(760), s(600)))
        note = "{:,} retractions".format(total) + (", first {:,} shown".format(len(rows)) if total > len(rows) else "")
        self.label(w, note + ". Travelled is the whole path. Straight line is from where the retraction starts to where "
                   "it ends. Click a row to see its G-code.", "small", SOFT, wraplength=s(720)).pack(fill="x", padx=s(14), pady=s(10))
        top = tk.Frame(w, bg=CARD)
        top.pack(fill="both", expand=True, padx=s(14))
        names = ("Line in file", "Layer", "Travelled", "Straight line", "XY moves")
        tree = ttk.Treeview(top, columns=names, show="headings", height=8, selectmode="browse")
        for name in names:
            tree.heading(name, text=name, anchor="e")
            tree.column(name, anchor="e", width=s(130))
        bar = ttk.Scrollbar(top, orient="vertical", command=tree.yview)
        tree.configure(yscrollcommand=bar.set)
        bar.pack(side="right", fill="y")
        tree.pack(side="left", fill="both", expand=True)
        for n, d in enumerate(rows):
            tree.insert("", "end", iid=str(n), values=(
                "{:,}".format(d["line"]), d["layer"], "%.1f mm" % d["travel"],
                "?" if d["straight"] is None else "%.1f mm" % d["straight"], d["moves"]))
        low = tk.Frame(w, bg=CARD)
        low.pack(fill="both", expand=True, padx=s(14), pady=s(12))
        t = self._scroll_text(low, self.f["mono"], "none")

        def pick(_=None):
            if tree.selection():
                code = rows[int(tree.selection()[0])]["code"].split("\n")
                if len(code) > 300:
                    code = code[:300] + ["... %d more lines" % (len(code) - 300)]
                t.configure(state="normal")
                t.delete("1.0", "end")
                t.insert("1.0", "\n".join(code))
                t.configure(state="disabled")
        tree.bind("<<TreeviewSelect>>", pick)
        tree.selection_set("0")
        tree.focus("0")

    def _select_page(self):
        first = self.page * PAGE_SIZE
        for i in range(first, first + PAGE_SIZE):
            self.v_bucket[i].set(self.v_all.get())
        self._refresh()

    def _show_page(self, counts):
        first = self.page * PAGE_SIZE
        shown = counts[first:first + PAGE_SIZE]
        for p, b in enumerate(self.b_page):
            b.configure(style="PageOn.TButton" if p == self.page else "Page.TButton")
        self.l_page.configure(text="%d-%dmm" % (first * 10, (first + PAGE_SIZE) * 10))
        self.l_pagesum.configure(text="{:,}".format(sum(shown)))
        for row, n in enumerate(shown):
            i, box = first + row, self.c_bucket[row]
            self.n_bucket[row].configure(text="Retractions %s:" % BUCKETS[i])
            self.l_bucket[row].configure(text="{:,}".format(n), fg=INK if n else FAINT, cursor="hand2" if n else "",
                                          font=self.f["link" if n else "body"])
            box.configure(variable=self.v_bucket[i])
            box.state(["!alternate"])
        self.v_all.set(all(v.get() for v in self.v_bucket[first:first + PAGE_SIZE]))
        self.c_all.state(["!alternate"])

    def trim(self):
        ticked = {i for i, v in enumerate(self.v_bucket) if v.get()}
        self.plan.trim(ticked)
        self.trimmed |= ticked              # remembered for Save adjustments
        for v in self.v_bucket:
            v.set(False)
        self._retractions_changed()

    def restore(self):
        self.trimmed = set()
        self.plan.restore()
        self._retractions_changed()

    def _retractions_changed(self, preview=True):
        self.planned = None
        self.l_plan.configure(text="")
        self.l_auto.configure(text="")
        if preview:
            self._autofix_changed()
        self._refresh()

    def _want_changed(self):
        self.planned = None
        self.l_plan.configure(text="")
        self.b_remove.state(["disabled"])

    def calculate(self):
        want = number(self.v_want.get().strip().replace(",", "."))
        if not self.plan or not self.plan.kept():
            return
        now = self.plan.average()
        if want is None or not math.isfinite(want) or want <= now:
            self.planned = None
            self.b_remove.state(["disabled"])
            self.l_plan.configure(text="Enter a number larger than the current average of %.2f mm." % now, fg=RED)
            return
        plan, before = self.plan, set(self.plan.removed)

        def compute():
            gone = plan.plan_average(want)
            out = before.union(gone)
            kept = [i for i in range(len(plan.items)) if i not in out]
            return want, before, gone, len(kept), plan.average(kept), min(plan.gaps(kept))
        self.work(compute, self._calculated, "Calculating")

    def _calculated(self, result):
        want, before, gone, left, average, smallest = result
        if number(self.v_want.get().strip().replace(",", ".")) != want or before != self.plan.removed:
            return
        self.planned = gone
        self.l_plan.configure(fg=INK, text="Press Remove Retractions to remove {:,}, leaving {:,}. Nothing is removed yet.\nNew average: {:.2f} mm. "
                              "Least extrusion between two retractions: {:.2f} mm.".format(len(gone), left, average, smallest))
        self.b_remove.state(["!disabled"] if gone else ["disabled"])

    def remove_planned(self):
        if self.planned:
            n = len(self.planned)
            self.plan.remove(self.planned)
            self._retractions_changed()
            self.l_plan.configure(text="{:,} retractions removed. Save a file to keep the change.".format(n), fg=INK)

    def _length(self):
        """The retraction length field, or None if it can't be used."""
        text = self.v_len.get().strip().replace(",", ".")
        v = number(text)
        if v is not None and 0 < v <= 200:
            return v
        return 0.0 if not text and self.gf and not any(r.firmware for r in self.gf.retractions) else None

    def _show_worst(self):
        if not self.plan or not self.plan.items:
            self.l_worst.configure(text="")
            return
        length = self._length()
        self.l_worst.configure(text="Enter the retraction length set in your printer's firmware." if length is None else
                               "Right now, some sections are retracted up to {:,} time{}.".format(
                                   self.plan.worst(length), "" if self.plan.worst(length) == 1 else "s"))

    def _autofix_inputs(self):
        """(limit, length), or raises GcodeError saying what to enter."""
        text, length = self.v_max.get().strip(), self._length()
        if not text.isdigit() or int(text) < 1:
            raise GcodeError("Enter the maximum as a whole number, 1 or more.")
        if length is None:
            raise GcodeError("Enter the retraction length in mm.")
        return int(text), length

    def _autofix_changed(self):
        """Keep the text under AUTO-FIX in step with the fields."""
        self._show_worst()
        self.l_auto.configure(text="")
        if self.auto_job:
            self.root.after_cancel(self.auto_job)
        self.auto_job = self.root.after(200, self._preview_autofix)

    def _preview_autofix(self):
        self.auto_job = None
        if not self.plan or not self.plan.kept() or not self.v_max.get().strip():
            return
        try:
            limit, length = self._autofix_inputs()
        except GcodeError as err:
            self.l_auto.configure(text=str(err), fg=RED)
            return
        plan, count = self.plan, len(self.plan.removed)

        def done(gone):
            if plan is not self.plan or count != len(plan.removed):
                return
            try:
                if self._autofix_inputs() != (limit, length):
                    return
            except GcodeError:
                return
            self.l_auto.configure(fg=INK, text="This will remove {:,} retractions, leaving {:,}.".format(
                len(gone), len(plan.kept()) - len(gone)) if gone else
                "This will remove 0 retractions: no section goes over that limit.")
        self.work(lambda: plan.plan_autofix(limit, length), done, "AUTO-FIX")

    def autofix(self):
        if not self.plan or not self.plan.kept():
            return
        try:
            limit, length = self._autofix_inputs()
        except GcodeError as err:
            self.l_auto.configure(text=str(err), fg=RED)
            return
        if self.auto_job:
            self.root.after_cancel(self.auto_job)
            self.auto_job = None
        plan, count = self.plan, len(self.plan.removed)

        def done(gone):
            if plan is not self.plan or count != len(plan.removed):
                return
            if not gone:                    # keep the message from a removal just made
                if not self.l_auto.cget("text"):
                    self._preview_autofix()
                return
            gone = list(gone)
            plan.remove(gone)
            self._retractions_changed(preview=False)
            self.l_auto.configure(fg=INK, text="{:,} retractions removed, leaving {:,}. Save a file to keep the change."
                                  .format(len(gone), len(plan.kept())))
        self.work(lambda: plan.plan_autofix(limit, length), done, "AUTO-FIX")

    # --- showing state -------------------------------------------------------
    def show(self, view):
        if view != "analysis":
            self.pause()
        self.view = view
        for name, f in self.views.items():
            if name != view:
                f.pack_forget()
        self.views[view].pack(fill="both", expand=True)
        self._refresh()

    def _refresh(self):
        gf, ready = self.gf, bool(self.ext and self.base)
        on = lambda w, yes: w.state(["!disabled"] if yes else ["disabled"])
        if not any(f.winfo_manager() for f in self.views.values()):
            self.views[self.view].pack(fill="both", expand=True)
        on(self.b_load, not (self.busy and not gf))
        for w in (self.e_z, self.b_up, self.b_down):
            on(w, gf)
        on(self.b_acc, ready)
        on(self.b_retr, gf and gf.retractions)
        saved = os.path.isfile(recipe_path())
        if saved != bool(self.b_recipe.winfo_manager()):        # only when it changes: packing redoes the layout
            if saved:
                self.b_recipe.pack(fill="x", pady=(self.s(6), 0))
            else:
                self.b_recipe.pack_forget()
        on(self.b_recipe, gf and gf.retractions and not self.busy)
        on(self.b_save, ready and not self.doomed)
        changed = (self._changed_settings() or self.b_apply) if self.doomed else ()
        for key, b in self.b_apply.items():
            on(b, key in changed)
        self._show_heat(ready)
        self.b_acc.configure(style="On.TButton" if self.accurate else "TButton",
                             text="ACCURATE START: from %s" % "{:,}".format(self.k + 1) if self.accurate and ready
                             else "ACCURATE START")
        self.b_retr.configure(style="On.TButton" if self.view in ("groups", "advanced", "analysis") else "TButton")
        if not gf:
            self._placeholder("; Load a G-code file, or drop one on this window, then enter the height to resume from.")
            on(self.b_full, False)
            self.l_retr.configure(text="Load a file to count its retractions.")
            if not self.busy:
                self.l_info.configure(text="Load the original file of the failed print.")
            return
        self.l_file.configure(text=os.path.basename(gf.path))
        slicer = re.search(rb"(?i)generated (?:by|with) ([A-Za-z]+[ _]?[\w.]*)", gf.data[:4000])
        if not self.busy:
            self.l_info.configure(text="{}{:,} layer{}, nozzle Z {} to {} mm, {} extrusion".format(
                slicer.group(1).decode() + ", " if slicer else "", len(gf.layers), "" if len(gf.layers) == 1 else "s", fmt(gf.layers[0].z),
                fmt(max(l.z for l in gf.layers)), "absolute" if gf.mode_at(gf.layers[0].print_off)[1] else "relative"))

        # Layer
        if self.index is None:
            self.l_match.configure(fg=RED if self.finished else INK, text="That is the last layer of the print" if
                                   self.finished else "Enter the height you measured")
            self.l_match2.configure(text="There is nothing left to print above it. If it is only partly printed, press "
                                    "\u25bc." if self.finished else "One layer height is added for you, so printing starts on "
                                    "the next layer.")
            self._placeholder("; Enter the height to resume from.")
            self.warn.pack_forget()
        else:
            layer = gf.layers[self.index]
            below = gf.layers[self.index - 1].z if self.index else 0.0
            typed = number(self.v_z.get().strip().replace(",", ".").rstrip("m "))
            off = abs((typed if typed is not None else below) - below)
            far = off > gf.layer_height_near(self.index)
            self.l_match.configure(fg=RED if far else INK, text="Resumes at layer {:,} of {:,}, Z {} mm".format(
                self.index + 1, len(gf.layers), fmt(layer.z)))
            if not self.index:
                text = "Starts from the first layer. "
            elif layer.z > below:
                text = "Last printed layer: %s mm%s. Its next layer is %s mm higher, and that is added for you. " % (
                    fmt(below), "" if off < 0.0005 else " (closest to %s)" % fmt(typed), fmt(layer.z - below))
            else:                           # objects printed one after another
                text = "Last printed layer: %s mm, the top of an object. Next is the start of another one. " % fmt(below)
            if layer.slicer_z is not None and abs(layer.slicer_z - layer.z) > 0.0011:
                text += "The slicer calls the new layer %s mm. " % fmt(layer.slicer_z)
            if far:
                text += "The height you entered is more than one layer away, so check it."
            elif self.index:
                text += "If %s is only partly printed, press \u25bc and use ACCURATE START." % fmt(below)
            self.l_match2.configure(text=text)
            self.l_acclayer.configure(text="Layer {:,}, Z {} mm. If the print stopped partway through the layer below, press "
                                      "\u25bc beside Last printed layer height.".format(self.index + 1, fmt(layer.z)))

        # Retractions
        plan = self.plan
        counts = plan.bucket_counts()
        left, gone = sum(counts), len(plan.removed)
        self.l_retr.configure(text="{:,} in the file{}".format(
            left, ", {:,} removed".format(gone) if gone else ""))
        self.l_total.configure(text="{:,}".format(left))
        ticked = sum(n for v, n in zip(self.v_bucket, counts) if v.get())
        pages = sorted({i // PAGE_SIZE + 1 for i, v in enumerate(self.v_bucket) if v.get()})
        self._show_page(counts)
        on(self.b_trim, ticked)
        self.b_trim.configure(text="Trim Retractions")
        on(self.b_undo, gone)
        on(self.b_undo2, gone)
        on(self.b_remove, self.planned)
        on(self.b_full, gone)
        if gone:                            # only offered once there is something trimmed
            self.b_full.pack(side="left", padx=(self.s(6), 0))
        else:
            self.b_full.pack_forget()
        text = ("{:,} selected, on page{} {}. ".format(ticked, "" if len(pages) == 1 else "s", ", ".join(map(str, pages)))
                if pages else "") + ("{:,} removed so far. ".format(gone) if gone else "")
        length = typical_retraction(gf)
        if length:
            text += "Typical retraction length in this file: %s mm. " % fmt(length, 2)
        if counts[-1]:
            text += "{:,} travel further than 1 m and are not listed. ".format(counts[-1])
        if gf.skipped:
            text += "{:,} left alone and not counted: filament changes, or no matching re-prime.".format(gf.skipped)
        self.l_groups.configure(text=text)
        self._show_worst()
        on(self.b_auto, left)
        self.l_avg.configure(text="%.2f mm" % plan.average() if left else "No retractions left")
        self.l_avg2.configure(text="{:,} retractions".format(left))

    # --- saving --------------------------------------------------------------
    def _ask_save(self, name):
        path = filedialog.asksaveasfilename(parent=self.root, title="Save new G-code file", initialfile=name,
                                            initialdir=os.path.dirname(os.path.abspath(self.gf.path)),
                                            defaultextension=".gcode", filetypes=[("G-code", "*.gcode")])
        if path and os.path.exists(path) and os.path.samefile(path, self.gf.path):
            self.notice("That is the original file. Choose another name so you keep it.", True)
            return None
        return path

    def save_resume(self):
        if not (self.ext and self.base) or self.busy:
            return
        try:
            opt = self.options(True)
        except GcodeError as err:
            self.notice(str(err), True)
            return
        if self.update_job:                 # a change is still on its way into the block
            self.root.after_cancel(self.update_job)
            self.update()
        if self.doomed:
            self.show("block")
            self.notice("Your last change would remove lines you edited. Press Apply beside the setting, or put the "
                        "setting back, then save again.", True)
            return
        gf, i, k, x = self.gf, self.index, self.k, self.ext[self.k]
        if self.edited:
            block = "\n".join(self.block_lines()).rstrip()
        else:
            block = start_block(gf, i, k, x, len(self.ext), self.current_settings(), opt)
        nozzle, bed = self.final_temperatures()
        stem = os.path.splitext(os.path.basename(gf.path))[0]
        path = self._ask_save("%s_resume_Z%s%s.gcode" % (stem, fmt(x.z), "_E%d" % (k + 1) if k else ""))
        if not path:
            return
        removed = set(self.plan.removed)

        def done(trimmed):
            self._refresh()
            self.notice("Saved %s\n\nStarts at layer %d, Z %s mm, extrusion %d.%s\n\nBefore you print it:\n"
                                "•  Heat the extruder to %s°C and the bed to %s°C, then prime the filament.\n"
                                "•  Check the printer knows its position. The file does not home.\n"
                                "•  Put the nozzle 5-10 mm above the top of the print, near X%s Y%s but not over the "
                                "print.\n"
                                "•  Stay with the printer until the first layer is down."
                                % (os.path.basename(path), i + 1, fmt(x.z), k + 1,
                                   " {:,} retractions removed.".format(trimmed) if trimmed else "",
                                   fmt(nozzle or 0), fmt(bed or 0), fmt(x.pts[0][0], 1), fmt(x.pts[0][1], 1)))
        self.work(lambda: write_resume(gf, path, block, x, removed), done, "Saving")

    def save_trimmed(self):
        if self.busy:
            return
        gf, removed = self.gf, set(self.plan.removed)
        stem = os.path.splitext(os.path.basename(gf.path))[0]
        path = self._ask_save(stem + "_trimmed.gcode")
        if not path:
            return

        def done(n):
            self._refresh()
            self.notice("Saved %s\n\nThis is the whole print from the start, with %s retractions removed."
                                % (os.path.basename(path), "{:,}".format(n)))
        self.work(lambda: write_trimmed(gf, path, removed), done, "Saving")

    # --- donations -----------------------------------------------------------
    def donate(self):
        """Say thanks first, then open the Ko-fi page if they carry on."""
        if getattr(self, "thanks", None) and self.thanks.winfo_exists():
            self.thanks.lift()
            return
        s = self.s
        w = self.thanks = self.popup("Donate")
        w.resizable(False, False)
        box = tk.Frame(w, bg=CARD, padx=s(26), pady=s(18))
        box.pack()
        self.label(box, "Thanks for supporting the program!", "title", anchor="center").pack(fill="x")
        picture_ = tk.Label(box, bg=CARD, bd=0)
        picture_.pack(pady=s(14))
        frames = gif_frames(THANKS_GIF)

        def turn(n=0):
            if w.winfo_exists() and frames:
                picture_.configure(image=frames[n])
                w.after(100, turn, (n + 1) % len(frames))
        turn()

        def carry_on():
            w.destroy()
            if not webbrowser.open(DONATE_URL):
                self.notice("Your browser could not be opened. The page is:\n\n" + DONATE_URL)
        b = ttk.Button(box, text="Continue to Ko-fi", style="Main.TButton", command=carry_on)
        b.pack()
        b.bind("<Return>", lambda e: carry_on())
        self._centre(w)
        b.focus_set()

    def _centre(self, w):
        w.update_idletasks()
        x = self.root.winfo_rootx() + (self.root.winfo_width() - w.winfo_reqwidth()) // 2
        y = self.root.winfo_rooty() + (self.root.winfo_height() - w.winfo_reqheight()) // 3
        w.geometry("+%d+%d" % (max(0, x), max(0, y)))

    # --- instructions --------------------------------------------------------
    def _mesh_help(self):
        """Which mesh to load again, from the loaded file if it says."""
        default = "Usually that is BED_MESH_PROFILE LOAD=default."
        if not self.gf:
            return default + " Load your G-code file first and this will name its own mesh, if it has one."
        st = self.base or Settings().feed(self.gf.data, 0, self.gf.layers[0].off, self.gf.layers[0].off)
        profile = st.sticky.get(("BED_MESH_PROFILE", None))
        name = profile["LOAD"].strip("\"'") if profile else st.mesh_hint
        if name:
            return "Your file uses the mesh '%s', so send BED_MESH_PROFILE LOAD=%s." % (name, name)
        if st.sticky.get(("M420", None)):
            return "Your file turns its mesh on with M420, so send M420 S1."
        if st.probed and "ADAPTIVE=" in st.probed.upper() and "ADAPTIVE=0" not in st.probed.upper():
            return ("Your file makes an adaptive mesh. Send BED_MESH_PROFILE LOAD= with its name, which starts with "
                    "'adaptive-' and is listed in Fluidd or Mainsail.")
        return default + " No mesh of its own was found in your file."

    def show_instructions(self):
        s = self.s
        if getattr(self, "help", None) and self.help.winfo_exists():
            self.help.destroy()
        w = self.help = self.popup("Instructions - " + APP)
        w.geometry("%dx%d" % (s(700), min(s(760), self.root.winfo_screenheight() - 100)))
        t = self._scroll_text(w, self.f["body"], "word")
        t.configure(bg=CARD, padx=s(28), pady=s(18), state="normal", spacing2=s(3))
        t.tag_configure("h", font=self.f["h"], spacing1=s(16), spacing3=s(4))
        t.tag_configure("p", spacing3=s(6))
        t.tag_configure("b", lmargin1=s(8), lmargin2=s(22), spacing3=s(4))
        t.tag_configure("c", font=self.f["mono"], background=TINT, lmargin1=s(8), spacing1=s(4), spacing3=s(8))
        for kind, text in INSTRUCTIONS:
            text = text.replace("{mesh}", self._mesh_help())
            if kind == "img":
                self.shot = tk.PhotoImage(data=SCREENSHOT)
                t.image_create("end", image=self.shot, padx=s(8), pady=s(6))
                t.insert("end", "\n")
            else:
                t.insert("end", ("•  " if kind == "b" else "") + text + "\n", kind)
        t.configure(state="disabled")


# Fluidd's position readout, used in the instructions.
SCREENSHOT = """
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
I="""


# The animation shown before the donation page opens.
THANKS_GIF = """
R0lGODlh3AB8APf9ACgkBS0aAzAiBjEuDzo6FjsiBz1CGj4pDD4uEEExFEJFHUM8GkRHIERLIkVMI0VMJEhMI0lTJkpOJUpPJUsuEUs0F0tFIU
w6HUxHJUxNJkxUKE5JKU5MKE5UKU9XLFBWK1BYLlNXLFRRK1RYLVRdMVU9H1VKKFVYLVVZL1VbL1VfMlY1FFY4HFZBJlZXL1dZMVdbMVhWMVhY
M1hbM1heMlhhM1lUL1lXLVlaNFtML1tTM1tfMltgNFtiNFtiOFxQMVxXNl0+Hl1JKF1NLF1jNV1mOF5CJV5WOF5fNV5iO15kPF9XOl9hOF9kOF
9mPV9nPF9oO2BlO2BmOWBnPmBoPGBoP2BpPWNpPGNrPWRkOWRlO2RmPGRqQWVDIWVGKGVSLmVpPWVrPmVtQGZILGZMLWZVNWZbNGZcOmZuQWdP
NGlqQWlvQmtkQWtvQ21IJm1NL21cQm1lPG1wRW5PMm5VNG9OK29QNW9aN29fOnBbO3BpQ3FSOHFVN3JWOnRkQ3VcQnVvR3dRLHdUNHdVOHdWO3
dZO3dfPHhbPHhwTXplRHtXOntZPXtcQXtfQ3xVMnxcPX9nTIBaOIBbPYFWLoFeQYFfPIFfQ4JhRIJoRoJvToNkRYRzV4dhPIdiRIdnR4dqTYhb
MotlRotoS4xqR4xtTox1WJBiOZBsTpFeMZF2WJJxUJNqRJdwR5d1VphoPJh8W5lyT515T52FZ598WaBxRad6T6eKa6iAV6iFXKp2R6uIY6uScr
B+T7GGWrGVdLKQaLmFVLqLXLqRZ7qXcb6PX8GgfMOedMWYbMeSX8iWZc2fb82le86rh9Wmdterety1jd6yhE5IKyUXAyQWBCAbApaAZb6jhuG7
klpUNKaQcq6Yf9ahbLKbgcCpkcu2n8+ykta9ouCveuPCouq9jezDlt7GrejPs/DKouHLs/DTtPPdw41/aE5JOaCUg8i7rKukmScnGUFAOL2woY
mHhJqYlrGuqLy3ss7Fu4GAfggICFtXSm9ubF5iUgAAAAsGARgYGCH/C05FVFNDQVBFMi4wAwEAAAAh+QQECgD/ACwAAAAA3AB8AAAI/wCpKMEC
RuDAgwh9JCSRgmEPNAXjqJFohQiPJhEzWgmjcYuWKx1DihyZpaTCIlEQkszIkKPLlCpT1rBI0yRGkT1O6lzTpidPliEa2vxIVIXRo0dRwvS4cs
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
ja1+iQHZp+MIgyeHADtysCtV3UCmAA+M0DDhDkhWCNbzloBf7SSeb8q6kJotD8A8mJPKnWnkDgR3QJa338PKlga30Jl3AJq7maQ1cK9dAP/dAP
/dAP/HAP8dAP/dAP/dAP/dAP8aAO+9AP/dAP/dAP+jBM8pAP/dAP/dAP9KAO/9AP/dAP/fAOsyAL9NAP/dAP/dAP/dAP/dAP/dAP/dAP/RAPIf
8O/dAP/dAP/dAP8/8gD/PQD/3QD/3QD//wDvSwD/3QD/3QD/0AD/VQD+zQD/3QD/3QD/rwDl7gluv3CA5kjUNQAQmwhppTBsdvjdLIB0PHB5pj
BJ5tVgWJAQpQubabmHceGJ6iYI/Q/HzwlqWQZMn/0suv0UXE8EW0CHbAk5agmotgBwmpkIuwCDw5B5nIk4zAmpzIB3xw/JdACZpgD/nQD/3QD/
3ADvcAD/3QD/0AD/nQD/3wD+rAD/3QD/3QD/2wD8NUD/nQD/3QD/9gD/cQD/3QD/3QD/OgKPTQD/3QD/3QD/3QD/3QD/3QD/3QD/0QD/IgC+/Q
D/3QD/3QD/1AD/IwD/3QD/3QD/3/8A/v0A770A/90A/90A/w8A7vwA790A/90A/9oA/vYAfHzwfW+AWNAI3m/dkQhJMhaI18oNYKNpCLsAhvUA
GpvdqQS922y2scIAJZwNGa2AeHMAYswJBzIAjJz/BJLwp0yZrIz5qyyZOMwAiLcJcKqYmFwAfTrZDXuAfVeJfWWEQDaQ/x0A/90A/9EA/38A/9
0A/9gA//0A/90A/3wA/90A/90A/9MA+ZTA/90A/90A/wYA/goA/90A/90A/7MEz00A/90A/90A/90A/90A/90A/90A/9EA/yUA3v0A/90A/90A
/9MA/1MA/90A/90A/98A/v0A770A/90A/90A/w//AO78AO/dAP/dAP/aAP8rDWfNAHjMAH1D2Ji3+XOLk5B1AABXAAoL3ajJCQPMmTjLAI1jgG
djAIrXkJqwm5X2AC+WYB5PICExAZbCnh05iTg8+Jl6BgklAHCcmTqx2NDSmNfKCQhZCQfNAHf6CJx2+N0jgHOWAH1nj8RcSag9AN+tAP/dAP/Q
AP9dAP/dAP+VAP/9AP/dAP9hAP/dAP/dAP+fAO4r8P/dAP/dAP8WAP3cAP/dAP/dAP8eAOr0AP/dAP/dAP/dAP/dAP/dAP/dAP/dAP8SAP1fAO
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"""


def main():
    if tk is None:
        sys.exit("tkinter is missing. On Debian/Ubuntu install it with: sudo apt install python3-tk")
    if sys.platform == "win32":             # sharp text on high-DPI screens
        try:
            import ctypes
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            pass
        try:                                # own taskbar button, not grouped under Python's icon
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("GcodeResume.App")
        except Exception:
            pass
    if "--embed-logo" in sys.argv[1:]:
        return embed_logo()
    root = tk.Tk()
    App(root, sys.argv[1:])
    root.mainloop()


if __name__ == "__main__":
    multiprocessing.freeze_support()
    main()
