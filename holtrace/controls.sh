#!/bin/bash
# Four controls on the segments of a finished run of run_holtrace.sh: changed copies of
# segments (make_controls.py says which) that the C checker accepts and that the replay and the
# link check must refuse.
#
# usage (from the repository root):   holtrace/controls.sh WORK_DIR
#   WORK_DIR   the work directory of a run of holtrace/run_holtrace.sh that had its good end
# The controls and the logs are written to WORK_DIR/controls. Four replay sessions run at the
# same time; each restores the segments up to its control.
# Exit status 0 and the line CONTROLS REFUSED: all four were refused by both.
set -e -o pipefail
[ $# -eq 1 ] || { echo "usage: $0 WORK_DIR" >&2; exit 2; }
REPO=$(pwd -P)
[ -f "$REPO/holtrace/make_controls.py" ] ||
  { echo "run this from the repository root" >&2; exit 2; }
WORK=$(cd "$1" && pwd -P); RUN="$WORK/run"; CTL="$WORK/controls"
HT="$WORK/holtrace-20261122"; HLR="$WORK/hol-light-replay"
grep -aq '@@REPLAY-DONE ok=true ' "$RUN/replay.log" 2> /dev/null ||
  { echo "$RUN has no finished run with a good replay" >&2; exit 2; }
[ ! -e "$CTL" ] || { echo "$CTL exists: remove it and run again" >&2; exit 1; }
if [ -d "$HLR/_opam" ]; then eval $(opam env --switch "$HLR/" --set-switch); fi
mkdir -p "$CTL/empty"
python3 -I "$REPO/holtrace/make_controls.py" "$RUN/seg.manifest" "$RUN/replay.log" \
  "$RUN/links.txt" "$CTL"
SEGS=($(awk '$1 == "SEG" {print $3}' "$RUN/seg.manifest"))
PIDS=
trap '[ -z "$PIDS" ] || kill $PIDS 2> /dev/null || true' EXIT
trap 'exit 130' INT TERM
for C in a b c c2; do
  # the list of the control: the segments 1 .. LAST with the control in the place of segment K
  K=$(awk -v c=$C '$1 == c {print $2}' "$CTL/controls.txt")
  LAST=$(awk -v c=$C '$1 == c {print $3}' "$CTL/controls.txt")
  LIST=
  for ((i = 1; i <= LAST; i++)); do
    if [ "$i" = "$K" ]; then LIST="$LIST $CTL/$C.50"; else LIST="$LIST ${SEGS[$((i - 1))]}"; fi
  done
  echo "$LIST" > "$CTL/$C.list"
  ( cd "$CTL/empty" && exec env -u HOLLIGHT_USE_MODULE HOLLIGHT_DIR="$HLR" HOLLIGHT_DEBUG_INFO=0 \
      HT_TRACES="$LIST" "$HLR/ocaml-hol" -init "$RUN/replay_init.ml" -I "$HLR" \
      < /dev/null > "$CTL/$C.replay.log" 2>&1 ) &
  PIDS="$PIDS $!"
done
for C in a b c c2; do
  "$HT/holtrace-verify" < "$CTL/$C.50" > "$CTL/$C.verify" 2>&1 || true
  python3 -I "$REPO/holtrace/seglink.py" --jobs 4 $(cat "$CTL/$C.list") \
    > "$CTL/$C.link.log" 2>&1 || true
done
wait $PIDS || true
PIDS=
N=0
for C in a b c c2; do
  echo "== control $C: $(grep "^$C " "$CTL/controls.txt" | cut -d: -f2- | cut -c1-300)"
  echo "   C checker:  $(cut -c1-60 "$CTL/$C.verify" | head -n 1)"
  R=$(grep -a '@@REPLAY-REFUSED' "$CTL/$C.replay.log" | head -n 1 | cut -c1-200 || true)
  D=$(grep -a '@@REPLAY-DONE ok=false ' "$CTL/$C.replay.log" | head -n 1 | cut -c1-40 || true)
  L=$(grep '^LINK-REFUSED' "$CTL/$C.link.log" | head -n 1 | cut -c1-200 || true)
  echo "   replay:     ${R:-NOT REFUSED} ${D}"
  echo "   link check: ${L:-NOT REFUSED}"
  if grep -q '^verified' "$CTL/$C.verify" && [ -n "$R" ] && [ -n "$D" ] && [ -n "$L" ]; then
    N=$((N + 1))
  fi
done
if [ "$N" = 4 ]; then
  echo "CONTROLS REFUSED: the C checker accepts all four files;" \
    "the replay and the link check refuse all four"
else
  echo "CONTROLS: only $N of 4 behave as expected"; exit 1
fi
