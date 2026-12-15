#!/usr/bin/env python3
"""timecmp.py HL_OUT LANE_OUT...: compare the per-file times of HOL Light on this machine (hl_make.sh: each file's own
time, without the files it loads; or the TIMING lines of the older hl_time.sh) with those
of the Candle lane (cdriver's 'OK file time' lines; with several lane logs the later ones win), on the files present
in both: totals, by directory, the ratio's spread over the files of 10 s or more, and the highest ratios."""
import re, sys, statistics
hl, ca = {}, {}
ROOTS = ("/project/repos/Fermat/", "/project/work/hl18/", "/project/work/hl18z/")
stack = []  # HLBEGIN/HLEND of hl_make.sh: [file, cpu0, wall0, children's cpu, children's wall]
for l in open(sys.argv[1], errors="replace"):
    if l.startswith("TIMING\t"):
        _, f, cpu, wall = l.rstrip("\n").split("\t"); hl[f] = (float(cpu), float(wall))
    elif l.startswith("HLBEGIN\t"):
        _, f, cpu, wall = l.rstrip("\n").split("\t")[:4]
        stack.append([f, float(cpu), float(wall), 0.0, 0.0])
    elif l.startswith("HLEND\t") and stack:
        _, f, cpu, wall = l.rstrip("\n").split("\t")[:4]
        g, c0, w0, cc, cw = stack.pop()
        dc, dw = float(cpu) - c0, float(wall) - w0
        if stack:
            stack[-1][3] += dc; stack[-1][4] += dw
        for r in ROOTS:
            if g.startswith(r): g = g[len(r):]
        # a file's own time, without the files that it loads; a file loaded twice counts twice
        a = hl.get(g, (0.0, 0.0)); hl[g] = (a[0] + dc - cc, a[1] + dw - cw)
seg = {}
try:
    for l in open("/project/work/fm/seg/index.tsv"):
        r = l.split("\t"); seg[r[0]] = r[1]
except OSError:
    pass
for lane in sys.argv[2:]:
    segt = {}
    for l in open(lane, errors="replace"):
        m = re.match(r"OK\s+(\S+\.ml)\s+([\d.]+)s", l)
        if m: ca[m.group(1)] = float(m.group(2))
        m = re.match(r'OK\s+cmd loads "\S*/(s\d+)\.ml";;\s+([\d.]+)s', l)
        if m: segt[m.group(1)] = float(m.group(2))
    # a file's time is the sum of its segments' (only files whose segments have all been loaded)
    files = {}
    for sid, f in seg.items():
        files.setdefault(f, []).append(sid)
    for f, sids in files.items():
        if all(x in segt for x in sids):
            ca[f] = sum(segt[x] for x in sids)
both = [f for f in ca if f in hl]
if not both:
    print("no files in both"); sys.exit(0)
h = sum(hl[f][1] for f in both); c = sum(ca[f] for f in both)
print("%d files in both: HOL Light %.0f s (CPU %.0f), Candle %.0f s, Candle / HOL Light %.2f"
      % (len(both), h, sum(hl[f][0] for f in both), c, c / max(h, 1e-9)))
d = {}
for f in both:
    k = f.split("/")[0]
    a = d.setdefault(k, [0, 0.0, 0.0]); a[0] += 1; a[1] += hl[f][1]; a[2] += ca[f]
print("  by directory: " + ", ".join("%s %d files %.0f/%.0f s (%.2f)" % (k, v[0], v[2], v[1], v[2] / max(v[1], 1e-9))
                                     for k, v in sorted(d.items(), key=lambda kv: -kv[1][1])))
big = [f for f in both if hl[f][1] >= 10]
if big:
    r = sorted(ca[f] / hl[f][1] for f in big)
    print("  files of 10 s or more in HOL Light: %d; ratio median %.2f, quartiles %.2f to %.2f, range %.2f to %.2f"
          % (len(big), statistics.median(r), r[len(r) // 4], r[3 * len(r) // 4], r[0], r[-1]))
    print("  highest ratios: " + ", ".join("%s %.1f/%.1f" % (f, ca[f], hl[f][1])
                                           for f in sorted(big, key=lambda f: -ca[f] / hl[f][1])[:8]))
