#!/bin/bash
# hl_make.sh HLDIR OUTDIR: the reference run: HOL Light (bytecode toplevel) loads Fermat as its README says
# (loadt "check.ml" in the root of the repository: make.ml, then the theorem, its hypotheses and the axioms),
# with file_loader wrapped to print HLBEGIN/HLEND, file, CPU time and wall time at each start and end of a file
# (so the time of each file, without the files it loads, follows).  Output OUTDIR/out.
set -u
cd /project/repos/Fermat
ulimit -s unlimited
cat > $2/in.ml <<'EOI'
#load "unix.cma";;
let () =
  let old = !file_loader in
  file_loader := (fun s ->
    Printf.printf "HLBEGIN\t%s\t%.3f\t%.3f\n%!" s (Sys.time()) (Unix.gettimeofday());
    let r = old s in
    Printf.printf "HLEND\t%s\t%.3f\t%.3f\t%b\n%!" s (Sys.time()) (Unix.gettimeofday()) r;
    r);;
loadt "check.ml";;
EOI
LINE_EDITOR=env $1/hol.sh < $2/in.ml > $2/out 2>&1
echo HL_RUN_DONE rc=$? >> $2/out
