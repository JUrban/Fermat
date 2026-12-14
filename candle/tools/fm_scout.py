#!/usr/bin/env python3
"""fm_scout.py [--from SID] [--heap MB]: a quick run over the segments of fm/seg (see fm_slane.py) to find parse and
type errors ahead of the lane.  A fresh Candle in the fm-run worktree loads hol.ml, then prove is redefined to make
its goal an axiom (so no proof runs; every phrase is still parsed, typed and run), then the segments are loaded from
SID (default the first), going on after errors (cdriver --keep-going).  Not a check of anything: a failure here may
come from the axioms (a prove that should fail, say), and must be confirmed.  Log: logs/fm/scout.{out,log}."""
import os, subprocess, sys
SEGDIR = "/project/work/fm/seg/"
args = sys.argv[1:]
first = args[args.index("--from") + 1] if "--from" in args else None
heap = args[args.index("--heap") + 1] if "--heap" in args else "16000"
segs = [l.split("\t")[0] for l in open(SEGDIR + "index.tsv")]
if first:
    segs = segs[segs.index(first):]
items = ['cmd:let prove(t,(tac:tactic)) = new_axiom t;;'] + ['cmd:loads "%s%s.ml"' % (SEGDIR, s) for s in segs]
os.chdir("/project/work")
env = dict(os.environ, CANDLE_ROOT="/project/work/wt/fm-run")
with open("logs/fm/scout.out", "w") as out:
    sys.exit(subprocess.run(["python3", "fm/tools/cdriver.py", "--nodmtcp", "--keep-going", "--heap", heap,
                             "--log", "logs/fm/scout.log"] + items,
                            stdout=out, stderr=subprocess.STDOUT, env=env).returncode)
