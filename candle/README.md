# Fermat's Last Theorem on Candle

This directory runs the proof on [Candle](https://github.com/CakeML/candle) (HOL Light on CakeML).
The proof's files are not changed and still load in HOL Light: the files that Candle needs changed
have Candle versions under `candle/` (`candle/FLT/`, `candle/Elliptic/`), made from the originals by
`tools/mkoverlays.py`, and `candle/make.ml` and `candle/check.ml` are `make.ml` and `check.ml` for
Candle.  `REPORT.md` describes the changes, the results and how they were checked.

Work in progress: see the status at the top of `REPORT.md`.

## Set-up

The proof needs HOL Light `18bf208` or later (its SAT and SMT provers among others); Candle
`master` carries an older HOL Light.  Use the Candle branch `hol-light-18bf208` (HOL Light
`18bf208` merged into Candle `master` `1ce3c40` and made to run, with the additions to Candle's
OCaml parser and library listed in `REPORT.md`).  Build it with Candle's `build-instructions.sh`,
but with a larger code buffer: set `CODE_BUFFER_SIZE=1887436800` (1800 MiB) in that script first
(the code buffer of the default build is too small for the proof; see `REPORT.md`).  The OCaml
parser is read when Candle starts, from `candle/build/candle_boot.cml`; after a change to
`candle/boot/*.cml`, remake it in `candle/build` with
`python3 ../boot/prepend_parser.py ../boot/repl_glue.cml candle_boot.cml`.

Candle's `needs` and `loads` look for files in the current directory only, so make this
repository visible from the Candle root (`CANDLE_ROOT`, the directory of `candle.sh`):

```
candle/setup.sh CANDLE_ROOT
```

This creates there a symlink `fm` to this repository, directories `FLT/`, `Elliptic/`,
`Algebra/` and `Modular/` of symlinks to this repository's files (the Candle versions in place
of the originals), and symlinks to this repository's files of `Library/`, `ANT/`,
`Multivariate/` and `100/` in HOL Light's directories of these names (listed in
`CANDLE_ROOT/.fermat_candle_links`; no name is in both).  Run it again after changing the set
of files.

## Running

Start Candle with a large heap (Candle's heap is fixed at start-up):

```
CML_HEAP_SIZE=56000 ./candle.sh
```

Then:

```
#use "hol.ml";;
loads "fm/candle/check.ml";;
```

`check.ml` loads the proof and prints `FERMAT_LAST_THEOREM`, the number of its hypotheses and
the axioms of the session, as `check.ml` of the root directory does in HOL Light.  To load the
proof without that output, use `loads "fm/candle/make.ml";;`.

## Files

| file | purpose |
|---|---|
| `setup.sh` | makes this repository visible from the Candle root, with the Candle versions of files |
| `FLT/`, `Elliptic/` | Candle versions of files, made by `tools/mkoverlays.py`; see `REPORT.md` |
| `make.ml`, `check.ml`, `check_results.ml` | `make.ml` and `check.ml` of the root directory, for Candle (no `Printf`) |
| `REPORT.md` | what was changed and why, the results, and how they were checked |
| `tools/` | the scripts behind the work in `REPORT.md`; paths are those of the machine they ran on |
| `notes/native-stt.md` | not part of the port: does this proof use simple type theory directly, or emulate the Lean proof? (from reading the sources) |
