#!/usr/bin/env python3
"""fm_lane.py [--restore CK] [--from N] [--heap MB] [--dry]: load Fermat on Candle file by file, in the order in which
HOL Light ends loading them (fm/fm_post_forget.txt: loadorder.py with POSTORDER=1 and the FORGET of ecdensity.ml),
from the checkpoint CK (default fm_base: hol.ml loaded in the fm-run worktree, set up by candle/setup.sh).

Each file is a driver item 'needs "F"'.  Entries marked '*' (a loads/loadt inside the file that comes next) are
skipped; an entry of a file that was loaded before and is not marked (the reload of Library/agm.ml after
Elliptic/ecdensity.ml) becomes 'loads "F"'.  A checkpoint (alternately fm_m_a and fm_m_b) follows about every
SEG s of HOL Light time (logs/fm/hltime/out where known, else 60 s per MB of source).  Then candle/check_results.ml
and the checkpoint fm_m_done.  Items are numbered (logs/fm/lane_items.txt); --from N resumes at item N."""
import os, subprocess, sys
FM, HL = "/project/repos/Fermat/", "/project/work/hl18/"
SEG = float(os.environ.get("SEG", "1800"))
t = {}
if os.path.exists("/project/work/logs/fm/hltime/out"):
    for l in open("/project/work/logs/fm/hltime/out", errors="replace"):
        if l.startswith("TIMING\t"):
            p = l.rstrip("\n").split("\t")
            t[p[1]] = float(p[2])
items, acc, k, seen = [], 0.0, 0, set()
for l in open("/project/work/fm/fm_post_forget.txt"):
    tag, name = l.rstrip("\n").split("|")
    if name == "make.ml" or name.endswith(" *"):
        continue
    path = (FM if tag == "ROOT" else HL) + name
    items.append(('cmd:loads "%s"' % name) if name in seen else name)
    seen.add(name)
    acc += t.get(name, os.path.getsize(path) / 1e6 * 60)
    if acc >= SEG:
        items.append("ckpt:fm_m_%s" % "ab"[k % 2]); k += 1; acc = 0.0
items += ["ckpt:fm_m_src", 'cmd:loads "fm/candle/check_results.ml"', "ckpt:fm_m_done"]
args = sys.argv[1:]
restore = args[args.index("--restore") + 1] if "--restore" in args else "fm_base"
start = int(args[args.index("--from") + 1]) if "--from" in args else 0
heap = args[args.index("--heap") + 1] if "--heap" in args else "56000"
with open("/project/work/logs/fm/lane_items.txt", "w") as f:
    for i, it in enumerate(items):
        f.write("%5d %s\n" % (i, it))
if "--dry" in args:
    print(len(items), "items;", sum(i.startswith("ckpt:") for i in items), "checkpoints;",
          sum(i.startswith("cmd:") for i in items), "commands"); sys.exit(0)
os.chdir("/project/work")
env = dict(os.environ, CANDLE_ROOT="/project/work/wt/fm-run")
tag = "lane_from%d" % start
with open("logs/fm/%s.out" % tag, "w") as out:
    sys.exit(subprocess.run(["python3", "fm/tools/cdriver.py", "--restore", restore, "--heap", heap,
                             "--log", "logs/fm/%s.log" % tag] + items[start:],
                            stdout=out, stderr=subprocess.STDOUT, env=env).returncode)
