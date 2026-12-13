#!/bin/bash
# Re-check the proof with HOLTrace (https://holtrace.cr.yp.to/): trace ONE session that loads the
# whole proof, with the trace cut into segments; check every segment with HOLTrace's C checker;
# replay all segments through HOL Light's kernel in one session; check the links between the
# segments without HOL Light.
#
# usage (from the repository root):   holtrace/run_holtrace.sh HOL_LIGHT_DIR WORK_DIR
#   HOL_LIGHT_DIR  a built HOL Light (it must contain ocaml-hol); it is NOT modified
#   WORK_DIR       a new directory for HOLTrace, two copies of HOL Light, a copy of the files of
#                  this repository, the segments and the logs
# Run it in the environment in which your HOL Light runs (the opam switch that built it).
# Environment:
#   HOLTRACE_TARBALL  a local copy of holtrace-20261122.tar.gz (otherwise it is downloaded)
#   HT_SEGMENT_MB     the size in MB at which a segment is cut between two phrases (default 300)
#   HT_HARD_MB        the size in MB at which a segment is cut inside a phrase (default: 3 times
#                     HT_SEGMENT_MB)
#   HT_FILES          a short trial: the load ends after this number of files behind HOL Light's
#                     core; the replay then compares every named theorem of the session with the
#                     restored one, since the top theorem is not reached
#   HT_JOBS           the number of processes of the link check (default 4)
#   SETUP_ONLY        if set, stop after setting up WORK_DIR
# The traced load, the C checker and the replay run at the same time: the checker and the replay
# follow the tracer segment by segment. See holtrace/README.md for time and memory.
# Exit status 0 and the line GOOD END: every check accepted. Logs and segments: WORK_DIR/run.
set -e -o pipefail
[ $# -eq 2 ] || { echo "usage: $0 HOL_LIGHT_DIR WORK_DIR" >&2; exit 2; }
REPO=$(pwd -P)
[ -f "$REPO/holtrace/trace_fermat.ml" ] && [ -f "$REPO/FLT/fermat_last_theorem.ml" ] ||
  { echo "run this from the repository root" >&2; exit 2; }
HOL=$(cd "$1" && pwd -P)
[ -x "$HOL/ocaml-hol" ] || { echo "$HOL has no ocaml-hol: build HOL Light first" >&2; exit 2; }
TARBALL=
[ -z "$HOLTRACE_TARBALL" ] ||
  TARBALL=$(cd "$(dirname "$HOLTRACE_TARBALL")" && pwd -P)/$(basename "$HOLTRACE_TARBALL")
mkdir -p "$2"; WORK=$(cd "$2" && pwd -P)
case "$REPO$HOL$WORK" in
  *[!A-Za-z0-9_./+=,@:-]*) echo "a path has a blank or an unusual character" >&2; exit 2;;
esac
V=20261122
SHA=7e6cf89f7482cfebbd405d5e87fd26e14771872c17eb3707f87fdfa02ea8c878
HT="$WORK/holtrace-$V"; HTC="$WORK/holtrace-$V-cut"
HLT="$WORK/hol-light-trace"; HLR="$WORK/hol-light-replay"
TREE="$WORK/tree"; RUN="$WORK/run"
SEG_MB=${HT_SEGMENT_MB:-300}; HARD_MB=${HT_HARD_MB:-$((3 * SEG_MB))}; JOBS=${HT_JOBS:-4}
# If HOL Light has its own opam switch, use it, as hol.sh does.
if [ -d "$HOL/_opam" ]; then eval $(opam env --switch "$HOL/" --set-switch); fi

echo "== 1. HOLTrace $V"
cd "$WORK"
if [ ! -f "holtrace-$V.tar.gz" ]; then
  if [ -n "$TARBALL" ]; then cp "$TARBALL" "holtrace-$V.tar.gz"
  else curl -sSLO "https://holtrace.cr.yp.to/holtrace-$V.tar.gz"; fi
fi
if command -v sha256sum > /dev/null; then echo "$SHA  holtrace-$V.tar.gz" | sha256sum -c -
else echo "$SHA  holtrace-$V.tar.gz" | shasum -a 256 -c -; fi
[ -d "$HT" ] || tar -xzf "holtrace-$V.tar.gz"
# The C checker. Newer compilers need -std=gnu17 (the sources have a variable named bool);
# without libseccomp the checker is built without its sandbox, which changes no verdict.
FLAGS="gcc -std=gnu17 -O3 -fwrapv -g -march=native -mtune=native"
build_checker () {
  (cd "$HT" && make holtrace-verify) && return 0
  (cd "$HT" && make holtrace-verify CC="$FLAGS") && return 0
  echo "== building without the seccomp sandbox"
  (cd "$HT" && rm -f maybesandbox.o && make holtrace-verify CC="$FLAGS" DSECCOMP= LIBSECCOMP=)
}
if [ ! -x "$HT/holtrace-verify" ]; then
  build_checker > "$WORK/build.log" 2>&1 ||
    { echo "the C checker did not build: see $WORK/build.log" >&2; exit 1; }
  grep "^== building without" "$WORK/build.log" || true
fi

echo "== 2. two copies of HOL Light with HOLTrace (the original is left alone)"
OV=$("$HOL/ocaml-hol" -version | sed 's/.* //') ||
  { echo "ocaml-hol does not start: run this in the environment of your HOL Light" >&2; exit 2; }
case "$OV" in
  5.[2-9]*|5.[1-9][0-9]*|[6-9].*) ;;
  *) echo "OCaml $OV: the tracer with cuts needs OCaml 5.2 or later" >&2; exit 2;;
esac
copy_hol () {
  [ ! -e "$1" ] || { echo "$1 is incomplete: remove it and run again" >&2; exit 1; }
  mkdir "$1" && tar -C "$HOL" --exclude=./.git --exclude=./_opam -cf - . | tar -C "$1" -xf -
}
# HOLTrace's installer, run from the package directory $1 with the command $2 on the copy $3. It
# starts a pool of processes and needs the start method "fork", which newer versions of Python
# no longer take by default; so it is started this way, and the package is not changed.
run_installer () {
  (cd "$1" && OCAML_VERSION="$OV" python3 -I -c 'import multiprocessing, sys
multiprocessing.set_start_method("fork")
exec(compile(open("install-worker").read(), "install-worker", "exec"))' "$2" "$3")
}
if [ ! -f "$HLT/.ht-ready" ]; then
  # For tracing: HOLTrace with its hashtt patch (a hash in every type, term and theorem; it
  # changes the kernel file), with the tracer with cuts in the place of HOLTrace's tracer
  # (the installer treats it as its own: a copy of the package holds it under that name),
  # and the loader, loaded right behind the tracer.
  copy_hol "$HLT"
  [ -d "$HTC" ] || cp -R "$HT" "$HTC"
  cp "$REPO/holtrace/holtrace_save_cut.ml" "$HTC/holtrace_save.ml"
  run_installer "$HTC" install+hashtt "$HLT"
  cp "$REPO/holtrace/holtrace_loader.ml" "$HLT/holtrace_loader.ml"
  awk '{print} $0 == "loads \"holtrace_save.ml\";;" {print "loads \"holtrace_loader.ml\";;"}' \
    "$HLT/hol_lib.ml" > "$HLT/hol_lib.ml.new"
  mv "$HLT/hol_lib.ml.new" "$HLT/hol_lib.ml"
  grep -q '^loads "holtrace_loader.ml";;$' "$HLT/hol_lib.ml" ||
    { echo "the loader was not installed in $HLT/hol_lib.ml" >&2; exit 1; }
  touch "$HLT/.ht-ready"
fi
if [ ! -f "$HLR/.ht-ready" ]; then
  # For the replay: HOLTrace's plain install, which leaves the kernel file unchanged.
  copy_hol "$HLR"; run_installer "$HT" install "$HLR"; touch "$HLR/.ht-ready"
fi

echo "== 3. a copy of the files of this repository with the pattern rewrite of install+hashtt"
if [ ! -f "$TREE/.ht-ready" ]; then
  [ ! -e "$TREE" ] || { echo "$TREE is incomplete: remove it and run again" >&2; exit 1; }
  SKIP=
  case "$WORK/" in "$REPO"/*) SKIP=${WORK#"$REPO"/}; SKIP=${SKIP%%/*};; esac
  python3 -I "$REPO/holtrace/hashtt_copy.py" "$HT/install-worker" "$REPO" "$TREE" \
    "$WORK/tree-changes.txt" $SKIP
  touch "$TREE/.ht-ready"
fi
[ -z "$SETUP_ONLY" ] || { echo "setup done (SETUP_ONLY is set)"; exit 0; }

echo "== 4. the traced load in segments; the C checker and the replay follow it"
[ ! -e "$RUN" ] ||
  { echo "$RUN exists: a run was made here (remove it or take another WORK_DIR)" >&2; exit 1; }
mkdir -p "$RUN/empty" "$RUN/sum"
NAMES=FERMAT_LAST_THEOREM; [ -z "$HT_FILES" ] || NAMES=all
# Each session reads hol.ml and then its script from the file that -init names, as init.ml of
# this repository does: a load made there is no phrase of the toplevel's loop and needs much
# less memory. HOLLIGHT_USE_MODULE must not be set, so that the sources of the copy are loaded.
for S in trace replay; do
  if [ $S = trace ]; then H=$HLT; F=trace_fermat.ml; else H=$HLR; F=replay_segments.ml; fi
  printf '#use "%s";;\n#use "%s";;\n#use "%s";;\n' "$H/hol.ml" \
    "$REPO/holtrace/thm_digest.ml" "$REPO/holtrace/$F" > "$RUN/${S}_init.ml"
done
PIDS=
trap '[ -z "$PIDS" ] || kill $PIDS 2> /dev/null || true' EXIT
trap 'exit 130' INT TERM
( cd "$TREE" && exec env -u HOLLIGHT_USE_MODULE HOLLIGHT_DIR="$HLT" HOLLIGHT_DEBUG_INFO=0 \
    HOLTRACE_SAVE="$RUN/seg" HOLTRACE_CUT_MB="$SEG_MB" HOLTRACE_CUT_HARD_MB="$HARD_MB" \
    HT_NAMES="$NAMES" HT_THMS="$RUN/thms.tsv" HT_MAX_FILES="${HT_FILES:-0}" \
    "$HLT/ocaml-hol" -init "$RUN/trace_init.ml" -I "$HLT" < /dev/null > "$RUN/trace.log" 2>&1 ) &
TRACE_PID=$!; PIDS="$PIDS $TRACE_PID"
( cd "$RUN/empty" && exec env -u HOLLIGHT_USE_MODULE HOLLIGHT_DIR="$HLR" HOLLIGHT_DEBUG_INFO=0 \
    HT_MANIFEST="$RUN/seg.manifest" HT_FOLLOW=1 HT_STOP="$RUN/trace.ended" \
    HT_THMS="$RUN/thms.tsv" HT_LINKS="$RUN/links.txt" \
    "$HLR/ocaml-hol" -init "$RUN/replay_init.ml" -I "$HLR" < /dev/null > "$RUN/replay.log" 2>&1 ) &
REPLAY_PID=$!; PIDS="$PIDS $REPLAY_PID"
# The C checker on every segment as it is closed: a line CHECK k file <the checker's line> in
# ccheck.txt, with the time and, where GNU time is at hand, the peak memory.
GTIME=; if /usr/bin/time -f %M true > /dev/null 2>&1; then GTIME=1; fi
check_follow () {
  local k=0 n line f r t0 ended
  while :; do
    ended=0; [ ! -e "$RUN/trace.ended" ] || ended=1      # read before the manifest
    n=$(grep -c 'redecl=' "$RUN/seg.manifest" 2> /dev/null || true); n=${n:-0}
    if [ "$n" -gt "$k" ]; then
      k=$((k + 1)); line=$(grep 'redecl=' "$RUN/seg.manifest" | sed -n "${k}p")
      f=$(echo "$line" | awk '{print $3}'); t0=$(date +%s)
      if [ -n "$GTIME" ]; then
        r=$( { /usr/bin/time -f "time=%es maxrss=%MkB" "$HT/holtrace-verify" < "$f"; } 2>&1 |
             tr '\n' ' ') || true
      else
        r=$("$HT/holtrace-verify" < "$f" 2>&1 | tr '\n' ' ') || true
        r="$r time=$(( $(date +%s) - t0 ))s"
      fi
      echo "CHECK $k $f $r" >> "$RUN/ccheck.txt"
      case "$line" in *" last") break;; esac
    elif [ "$ended" = 1 ]; then
      echo "CHECK gave up: the tracing session ended without a last segment" >> "$RUN/ccheck.txt"
      break
    else sleep 20; fi
  done
}
check_follow &
CHECK_PID=$!; PIDS="$PIDS $CHECK_PID"
echo "trace $TRACE_PID replay $REPLAY_PID checker $CHECK_PID" > "$RUN/pids"
echo "   running: $RUN/trace.log (tracing), replay.log (replay), ccheck.txt (C checker)"
wait "$TRACE_PID" || true
touch "$RUN/trace.ended"
wait "$CHECK_PID" || true
wait "$REPLAY_PID" || true
PIDS=

echo "== 5. the link check of the segments (without HOL Light)"
TOP=; [ -n "$HT_FILES" ] || TOP="--top FERMAT_LAST_THEOREM --top-file $RUN/top.txt"
python3 -I "$REPO/holtrace/seglink.py" --manifest "$RUN/seg.manifest" $TOP --jobs "$JOBS" \
  --sum "$RUN/sum" > "$RUN/link.log" 2>&1 || true

echo "== 6. results"
OK=1
bad () { echo "NOT GOOD: $1"; OK=0; }
NSEG=$(grep -c 'redecl=' "$RUN/seg.manifest" 2> /dev/null || true); NSEG=${NSEG:-0}
NVER=$(grep -c '^CHECK [0-9]* [^ ]* verified ' "$RUN/ccheck.txt" 2> /dev/null || true)
grep -a '@@TRACE-END load_ok=true ' "$RUN/trace.log" | cut -c1-300 ||
  bad "the traced load did not reach its end (see $RUN/trace.log)"
tail -n 1 "$RUN/seg.manifest" 2> /dev/null | grep -q ' last$' || bad "the trace has no last segment"
echo "C checker: ${NVER:-0} of $NSEG segments verified"
[ "$NSEG" -gt 0 ] && [ "${NVER:-0}" = "$NSEG" ] ||
  bad "a segment is not verified (see $RUN/ccheck.txt)"
grep -a '@@REPLAY-REFUSED\|@@LINK-FAILED\|@@FOLLOW-GAVE-UP\|@@NAME-\|@@NAMES-CHECK' \
  "$RUN/replay.log" | cut -c1-400 || true
grep -a '@@FLT \|@@FLTTHM\|@@AXIOM\|@@REPLAY-DONE' "$RUN/replay.log" | cut -c1-400 || true
grep -aq "@@REPLAY-DONE ok=true segments=$NSEG axioms=3 " "$RUN/replay.log" ||
  bad "the replay did not restore every segment with three axioms (see $RUN/replay.log)"
if [ -n "$HT_FILES" ]; then
  grep -aq '@@NAMES-CHECK listed=\([0-9]*\) same=\1 different=0 missing=0@@' "$RUN/replay.log" ||
    bad "a named theorem of the traced session was not restored with its statement"
else
  grep -aq '@@FLT hypotheses=0 statement_equal=true ' "$RUN/replay.log" ||
    bad "the replay did not restore FERMAT_LAST_THEOREM with the expected statement"
fi
grep '^TOP \|^|- \|^LINK-' "$RUN/link.log" | cut -c1-400 || true
grep -q '^LINK-OK ' "$RUN/link.log" || bad "the link check did not accept (see $RUN/link.log)"
echo "segments and logs: $RUN"
if [ "$OK" = 1 ]; then
  if [ -n "$HT_FILES" ]; then
    echo "GOOD END of the trial (the first $HT_FILES files): $NSEG segments"
  else echo "GOOD END: FERMAT_LAST_THEOREM re-checked in $NSEG segments"; fi
else
  echo "NO GOOD END"; exit 1
fi
