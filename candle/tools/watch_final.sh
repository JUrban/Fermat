#!/bin/bash
# watch_final.sh: events of the final run (logs/fm/final.out, pid in logs/fm/final.pid) and of the HOL Light reference
cd /project/work
FP=$(cat logs/fm/final.pid)
echo "watching final run $FP"
(tail -n +1 -f logs/fm/final.out | grep --line-buffered -E "^(OK|FAIL|CKPT)|FAILED|Traceback|IDLE|computing" | sed -u 's/^/FINAL /') & P1=$!
(tail -n 0 -f logs/fm/hlmake/out | grep -a --line-buffered -E "^Error in included|^Exception|HL_RUN_DONE|^FERMAT_LAST_THEOREM|^axioms" | sed -u 's/^/HL /') & P2=$!
while kill -0 $FP 2>/dev/null; do sleep 15; done
sleep 3; echo "FINAL PROCESS ENDED: $(tail -3 logs/fm/final.out | tr '\n' ' ' | cut -c1-250)"
kill $P1 $P2
