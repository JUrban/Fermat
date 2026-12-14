#!/usr/bin/env python3
"""fm_slane.py [--restore CK] [--from N] [--heap MB] [--dry]: load Fermat on Candle segment by segment, in HOL Light's
order of execution (fm/seg, made by fm_seg.py from the fm-run worktree set up by candle/setup.sh), from the
checkpoint CK (default fm_base: hol.ml loaded in fm-run).  Each segment is a driver item 'loads "fm/seg/sNNNNN.ml"'.
A checkpoint (alternately fm_s_a and fm_s_b) follows about every SEG s of HOL Light time (a file's time from
logs/fm/hltime/out where known, else 60 s per MB, shared among its segments by size).  Then
candle/check_results.ml and the checkpoint fm_s_done.  Items are numbered (logs/fm/slane_items.txt);
--from N resumes at item N of that list (as it was written by the run from item 0)."""
import os, subprocess, sys
SEGDIR = "/project/work/fm/seg/"
SEG = float(os.environ.get("SEG", "1800"))
t = {}
if os.path.exists("/project/work/logs/fm/hltime/out"):
    for l in open("/project/work/logs/fm/hltime/out", errors="replace"):
        if l.startswith("TIMING\t"):
            p = l.rstrip("\n").split("\t")
            t[p[1]] = float(p[2])
items, acc, k = [], 0.0, 0
for l in open(SEGDIR + "index.tsv"):
    sid, name, part, line, nb, fb = l.rstrip("\n").split("\t")
    items.append('cmd:loads "%s%s.ml"' % (SEGDIR, sid))
    ft = t.get(name, int(fb) / 1e6 * 60)
    acc += ft * int(nb) / max(int(fb), 1)
    if acc >= SEG:
        items.append("ckpt:fm_s_%s" % "ab"[k % 2]); k += 1; acc = 0.0
items += ["ckpt:fm_s_src", 'cmd:loads "fm/candle/check_results.ml"', "ckpt:fm_s_done"]
args = sys.argv[1:]
restore = args[args.index("--restore") + 1] if "--restore" in args else "fm_base"
start = int(args[args.index("--from") + 1]) if "--from" in args else 0
heap = args[args.index("--heap") + 1] if "--heap" in args else "56000"
ITEMS = "/project/work/logs/fm/slane_items.txt"
if start > 0:
    # resuming: the numbering of the run that made the checkpoint (newer timings would move the checkpoints)
    items = [l.rstrip("\n")[6:] for l in open(ITEMS)]
else:
    with open(ITEMS, "w") as f:
        for i, it in enumerate(items):
            f.write("%5d %s\n" % (i, it))
if "--dry" in args:
    print(len(items), "items;", sum(i.startswith("ckpt:") for i in items), "checkpoints"); sys.exit(0)
os.chdir("/project/work")
env = dict(os.environ, CANDLE_ROOT="/project/work/wt/fm-run")
tag = "slane_from%d" % start
with open("logs/fm/%s.out" % tag, "w") as out:
    sys.exit(subprocess.run(["python3", "fm/tools/cdriver.py", "--restore", restore, "--heap", heap,
                             "--log", "logs/fm/%s.log" % tag] + items[start:],
                            stdout=out, stderr=subprocess.STDOUT, env=env).returncode)
