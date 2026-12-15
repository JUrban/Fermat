#!/bin/bash
# fm_final.sh: the final check, as candle/README.md says: a new Candle (heap 56000 MB) in the worktree
# /project/work/wt/fm-final (Candle branch hol-light-18bf208 with all parser fixes; candle/setup.sh done), then
# #use "hol.ml";; (cdriver does that) and loads "fm/candle/check.ml";; reading Fermat's files themselves (no
# pieces, no lane fixes).  A checkpoint fm_f_done at the end.  Log logs/fm/final.{out,log}; pid logs/fm/final.pid.
cd /project/work
CANDLE_ROOT=/project/work/wt/fm-final nohup python3 fm/tools/cdriver.py --heap 56000 --log logs/fm/final.log \
  'cmd:loads "fm/candle/check.ml"' ckpt:fm_f_done > logs/fm/final.out 2>&1 &
echo $! > logs/fm/final.pid
