#!/usr/bin/env python3
"""fm_slane.py [--restore CK] [--every SEC] [--heap MB] [--dry]: load Fermat on Candle segment by segment, in HOL
Light's order of execution (fm/seg, made by fm_seg.py from the fm-run worktree set up by candle/setup.sh), from the
checkpoint CK (default fm_base: hol.ml loaded in fm-run).  Each segment is a driver item 'loads "fm/seg/sNNNNN.ml"'.
The driver checkpoints after an item when SEC seconds (default 1200) have passed since the last checkpoint,
alternately as fm_s_a and fm_s_b (cdriver.py --ckpt-every), and records the item done last in the checkpoint's
LAST_ITEM; a run from such a checkpoint starts after that item.  Then candle/check_results.ml, with the
checkpoints fm_s_src before it and fm_s_done after it.  Log: logs/fm/slane_<first segment>.{out,log}."""
import os, subprocess, sys
SEGDIR = "/project/work/fm/seg/"
CKROOT = "/project/work/ckpt/"
args = sys.argv[1:]
restore = args[args.index("--restore") + 1] if "--restore" in args else "fm_base"
every = args[args.index("--every") + 1] if "--every" in args else "1200"
heap = args[args.index("--heap") + 1] if "--heap" in args else "56000"
items = ['cmd:loads "%s%s.ml"' % (SEGDIR, l.split("\t")[0]) for l in open(SEGDIR + "index.tsv")]
items += ["ckpt:fm_s_src", 'cmd:loads "fm/candle/check_results.ml"', "ckpt:fm_s_done"]
last = os.path.join(CKROOT, restore, "LAST_ITEM")
if os.path.exists(last):
    start = items.index(open(last).read().strip()) + 1
elif restore == "fm_base":
    start = 0
else:
    sys.exit("no LAST_ITEM in checkpoint " + restore)
tag = "slane_" + (items[start].split("/")[-1].split(".")[0] if items[start].startswith("cmd:loads \"/") else "end")
if "--dry" in args:
    print("restore %s, start at item %d of %d (%s), log %s" % (restore, start, len(items), items[start], tag))
    sys.exit(0)
os.chdir("/project/work")
env = dict(os.environ, CANDLE_ROOT="/project/work/wt/fm-run")
with open("logs/fm/%s.out" % tag, "w") as out:
    sys.exit(subprocess.run(["python3", "fm/tools/cdriver.py", "--restore", restore, "--heap", heap,
                             "--ckpt-every", every, "--ckpt-names", "fm_s_a,fm_s_b",
                             "--log", "logs/fm/%s.log" % tag] + items[start:],
                            stdout=out, stderr=subprocess.STDOUT, env=env).returncode)
