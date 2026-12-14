#!/bin/bash
# holtry.sh N: load hol.ml in the fm-merge Candle, log to logs/fm/holN.log; print the last file and the first error
cd /project/work
CANDLE_ROOT=/project/work/wt/fm-merge timeout 3000 python3 fm/tools/cdriver.py --nodmtcp --heap 8000 --log logs/fm/hol$1.log > logs/fm/hol$1.out 2>&1
tail -2 logs/fm/hol$1.out | head -1
grep -n -E "^- Loading" logs/fm/hol$1.log | tail -1
grep -n -B6 -E "^(ERROR|Type error|EXCEPTION|Parsing failed)" logs/fm/hol$1.log | head -14 | cut -c1-220
