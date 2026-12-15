#!/bin/bash
# watch.sh: events for the Fermat runs: the lane (pid in logs/fm/slane.pid, its newest log), the scout, HOL Light
cd /project/work
LP=$(cat logs/fm/slane.pid); SP=82466
LOG=$(ls -t logs/fm/slane_s*.out | grep -v '\.run[0-9]*\.out$' | head -1)
echo "watching lane $LP ($LOG)"
(tail -n 0 -f "$LOG" | grep --line-buffered -E "^(FAIL|CKPT|restored)|FAILED|Traceback|no checkpoint|CHECKPOINT|Error|DONE" | sed -u 's/^/LANE /') & P1=$!
(tail -n 0 -f logs/fm/scout.out | grep --line-buffered -E "^FAIL|Traceback|EOF|IDLE|TIMEOUT" | sed -u 's/^/SCOUT /') & P2=$!
(tail -n 0 -f logs/fm/hlmake/out | grep -a --line-buffered -E "^Error in included|^Exception|HL_RUN_DONE|^FERMAT_LAST_THEOREM|^axioms" | sed -u 's/^/HL /') & P3=$!
L=1; S=1; kill -0 $LP 2>/dev/null || L=0; kill -0 $SP 2>/dev/null || S=0
while [ $L = 1 ] || [ $S = 1 ]; do
  sleep 10
  if [ $L = 1 ] && ! kill -0 $LP 2>/dev/null; then sleep 2; echo "LANE PROCESS ENDED: $(tail -2 "$LOG" | tr '\n' ' ' | cut -c1-200)"; L=0; fi
  if [ $S = 1 ] && ! kill -0 $SP 2>/dev/null; then sleep 2; echo "SCOUT PROCESS ENDED ($(grep -c '^OK' logs/fm/scout.out) OK, $(grep -c '^FAIL' logs/fm/scout.out) FAIL)"; S=0; fi
done
sleep 3; kill $P1 $P2 $P3
