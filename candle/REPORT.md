# Fermat on Candle: report

Status (2026-12-15, 15:40): **Fermat's Last Theorem is proved in Candle**, twice; done.  Loaded piece by piece in HOL
Light's order from a checkpoint of `hol.ml` (`tools/fm_slane.py`, below), all 4,808 pieces of the 3,012 files
pass, and `check_results.ml` prints what Fermat's `README.md` says HOL Light prints:

```
FERMAT_LAST_THEOREM =
  |- forall n x y z.
       3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n)
hypotheses of the theorem: 0
axioms of the session: 3
  |- exists f. ONE_ONE f /\ ~ONTO f
  |- forall P x. P x ==> P ((@) P)
  |- forall t. (\x. t x) = t
```

The pieces took 24,069 s (6.7 hours) of Candle time in all, with a heap of 56,000 MB (HOL Light: "about four
hours and 12 GB" in Fermat's `README.md`; 12.9 hours on this machine, "Time" below).  The Candle branch is `hol-light-18bf208` (Candle `master`
`1ce3c40`, HOL Light `18bf208`, parser back-ports and fixes below); 39 of Fermat's files have Candle versions
(`candle/<dir>/<file>`, made by `tools/mkoverlays.py`).  Eight fixes were found by loading (below; four of
them in the parser), and one more by testing the parser.  Every top-level phrase of the 3,012 files parses
with the branch's parser (`tools/parsecheck.py`), and all 82,600 theorems that the files print have the same
statements as in HOL Light (below).

**Final check done.**  In a new Candle on the branch at `3ef8f29`, so with the branch's parser and on the real
files (the lane's pieces were read by the parser of its first checkpoint, with lane-only fixes for five files;
the branch is now at `9ec9d4e`, which reads Fermat the same, below), the commands of `README.md`,
`#use "hol.ml";;` (116 s) and `loads "fm/candle/check.ml";;` (21,622 s = 6.0 hours, in one go, heap 56,000 MB),
print the same lines as above, with no error in the log (`tools/fm_final.sh`; the session is kept as a
checkpoint).

**Same theorems as HOL Light.**  The HOL Light reference run (`18bf208` built with `zarith`, below; 12.9 hours
here) loads all 3,012 files without an error and prints the same lines.  In all 3,012 files, each of the two
Candle loads prints the same 82,600 theorems as HOL Light (`tools/thmcmp.py`, by place): 82,162 the same, 437
the same up to white space, 1 the same up to HOL Light's elision of deep terms (below), none different, none
printed by one side only.

## Plan

1. Candle: the latest `master` (`1ce3c40`, 2026-12-10, with the OCaml parser in "user space", `candle/boot/`, and
   CakeML's polymorphic `compare`) carries HOL Light `31fe213`.  Fermat needs HOL Light `18bf208` or later:
   almost all of the 180 library files that it loads changed since `31fe213`, and the core gained a SAT solver
   and an SMT prover (`sat.ml`, `smt.ml`), which Fermat calls about 25,000 times (`ASM_SMT_TAC`, `SMT_TAC`,
   and `SET_TAC`, which tries SMT first).  So the first step is a Candle branch `hol-light-18bf208` in the
   Candle repository with HOL Light `18bf208` merged in and made to run on Candle.
2. Survey Fermat's 2,834 files and the 180 library files for what Candle's OCaml dialect lacks
   (`tools/codescan.py`, the phrase check of the Poincare port), and adapt only that, in `candle/` of this
   repository, as for Poincare.
3. Load the whole proof file by file from a checkpoint of the library, fixing what fails; measure the code
   buffer (Fermat has 201 MB of source, twice Poincare's, which needed a 1000 MiB code buffer).
4. Check `FERMAT_LAST_THEOREM` (no hypotheses, the statement of `README.md`) and the axioms; compare the
   statement and its definitions with HOL Light `18bf208`.
5. Reproduce everything in a fresh session with the commands of `candle/README.md`.

## Candle

The parser has moved into Candle's repository (`candle/boot/*.cml`), which makes it easy to change.  It parses
`while`, `for`, `a.(i) <- e` and `lazy e` but lowers them to calls of functions `while`, `for`, `<-` and `lazy`
that are not defined (or, for `while`, the CakeML basis's combinator), with their arguments evaluated first, so
none of them works.  The new HOL Light core uses all four (`sat.ml`, `smt.ml`, and new code in `meson.ml`,
`grobner.ml`, `calc_rat.ml`, `simp.ml`, `ind_types.ml`), as well as OCaml records with mutable fields, which
Candle has only inside datatypes, and `Hashtbl` with OCaml's interface (`Hashtbl.create n`, `add` that shadows,
`find_all`), where Candle's tables need a hash function and an order.

The `hol-light-18bf208` branch therefore (all done; commits on the branch):
* merges HOL Light `18bf208`, re-applying Candle's changes to the 15 files with conflicts (`a17e9b2`);
* parser (`candle/boot/`, the "user space" parser, which is where Magnus asked for our parser changes to go:
  our earlier ports changed no parser and worked around it in the sources): lowers `while`, `for`, array
  assignment and `lazy` to small runtime functions (`568883d`); lexes `[|`/`|]` and reads array literals
  (`b14fe37`); takes `if` as the last component of a tuple, as OCaml does (`10c460d`); reads float literals,
  which it lexed but then rejected (`4e9b359`).  Each has cases in `candle/boot/test-ocaml-features.ml`;
* runtime (`candle/ocaml.ml`): `Hashtbl` with OCaml's interface on top of CakeML's balanced maps ordered by
  the polymorphic `compare` (Candle has no polymorphic hash), `Lazy`, more of `Array`, `incr`/`decr`;
  `compare` is no longer rebound to `Num.compare` in `candle/nums.ml` (that is `compare_num` now);
* ports `sat.ml` and `smt.ml` (`5f3df61`): their records become Candle's datatype records with `ref` for
  each mutable field, by `tools/conv_mutable.py` of this repository, and a few things by hand;
* adapts the other new core code (`d5c53f3`, `d50115b`): orders for `setify`, `undefined`, `|=>` and `graph`;
  local functions used at two types moved to top level (CakeML does not generalize local `let`s: `within`
  in `simp.ml`, `share` in `ind_types.ml`, `mix`, `memo` and `fresh` in `calc_rat.ml`, `add` in `smt.ml`);
  a plain record in `meson.ml` made a datatype; `Div`/`Bind` for `Division_by_zero`/`Match_failure`.

For Fermat itself the branch further (`a0d84e9`, `36d092c`, `b7cbfe3`):
* reads `loadt` as `loads` (`candle/boot/repl_glue.cml`; HOL Light's name, used by Fermat's top files and by
  `Elliptic/ecdensity.ml`);
* lexes a backslash at the end of a line in a string as OCaml does, skipping the newline and the blanks that
  begin the next line (`candle/boot/lexer.cml`; Fermat does this 343 times in 64 files);
* adds `String.index`, `String.contains`, a `Buffer` module, `Stdlib.sqrt`/`string_of_int`/`float_of_int` and
  `string_of_bool` to `candle/ocaml.ml`;
* gives the new `setify` of `Multivariate/complex_algebra.ml` an order.

Parser limits met on the way and not (yet) changed: constructor names with digits (`R1`) are rejected, type
variables are not allowed in type annotations, chains of record projections need parentheses, `;|]` is
lexed as one symbol, `e <- if ...` needs parentheses around the `if`, and there are no quoted strings
`{|...|}` (the `;|]` limit was removed later, below).  Only the last occurs in Fermat's sources (one file, converted in its Candle version).

## Survey (first results, 2026-12-14)

Counted outside comments, strings and quotations (`tools/codescan.py`):

* Fermat's own 2,834 files: `for` loops in 1 file, `while` in 1, `Printf` in 9, `Hashtbl` in 2, `setify` in
  19, sorting in 16, `compare` in 3, `loadt` in 4.  No records, arrays, `lazy` or floats to speak of.
* The 180 HOL Light library files: `setify` in 3, sorting in 3, finite functions (`|->`) in 1
  (`Multivariate/vectors.ml`).

How the survey was done: every identifier that Fermat's files and the 180 library files use and do not bind
at top level (1,857) was evaluated in a Candle session after `hol.ml` and in HOL Light `18bf208`; 14 were
defined in HOL Light only (`Printf.*`, `Buffer.*`, `String.index`/`contains`, `Stdlib.*`, `loaded_files`,
and the directives `needs`/`loadt`).  Order-dependent calls (`setify`, `sort`, `max`/`min`, `compare`,
finite functions) were listed with `tools/sites.py` and read one by one: all of Fermat's `setify` calls are on
terms, its `sort (<)` calls on lists of variables, and `<` on strings occurs in five sorts (made `compare`,
whose order on strings is OCaml's).  Lexer and parser gaps were looked for in the same way.  What a static
survey cannot see (types: a local function used at two types, `<` on other types than `int`) shows when
the files are loaded.

## Candle versions of Fermat's files

`candle/setup.sh CANDLE_ROOT` makes this repository visible from a Candle root, since Candle looks for files
in the current directory only: `FLT/`, `Elliptic/`, `Algebra/` and `Modular/` there become directories of links
to this repository's files, and this repository's files of `Library/`, `ANT/`, `Multivariate/` and `100/` are
linked next to HOL Light's (no name is in both).  A file with a Candle version `candle/<dir>/<file>` is linked in
place of the original; the originals are not changed.  `tools/mkoverlays.py` makes the Candle versions from the
originals by the edits it lists, each with the number of places where it must apply (`--check` compares):

| What | Files | Candle version |
| --- | --- | --- |
| `setify l` (Candle's takes an order) | 18 | `setify Term.(<=) l` (all these lists are of terms) |
| `sort (<) (frees t)` | 3 | `sort Term.(<)` (`Term.compare` orders variables as OCaml's `compare`) |
| `sort (fun a b -> fst(dest_var a) < fst(dest_var b))` (`<` is on `int` only) | 5 | `compare ... < 0` |
| `Printf.printf`/`sprintf` with `%d`, `%s`, `%b` | 8 | `print_string (... ^ string_of_int (a) ^ ...)` |
| `{|...|}` strings | 1 | ordinary strings |
| `loaded_files := filter ...` (`Elliptic/ecdensity.ml`, so that the next `needs` of `Library/agm.ml` loads it again) | 2 | removed, and the next such `needs` in the order of loading (`FLT/modcurve_cuspmap.ml`, found by `tools/loadorder.py` with `FORGET`) is a `loads` |

`candle/make.ml` and `candle/check.ml` are `make.ml` and `check.ml` for Candle (`loads "fm/candle/check.ml"`
from the Candle root).

## Loading piece by piece (step 3)

A load of the whole proof takes hours, and stops at the first error; so, as for Poincare, the proof is
loaded in a Candle session driven item by item (`tools/cdriver.py` of the Poincare port), with checkpoints of
the session (DMTCP) every half hour or so of HOL Light time, from which the load resumes after a fix.  For
Poincare the items were the files of its flat `make.ml`.  Fermat's files load one another (`needs`), and 1,539
of them change the state of the session (`type_invention_error`, the interface, hidden constants, ...)
before their `needs`, to restore it at their end: loading the files one by one at top level, even in the
order in which HOL Light finishes them, runs many of them in another state than HOL Light does (pointed out
by an independent review, which also found the `needs` inside an expression in `Elliptic/qheight.ml`).

So `tools/fm_seg.py` cuts every file at the statements that load another file, and lists the pieces in the
order in which HOL Light executes them (a piece, then the file loaded, recursively, then the next piece): 4,808
pieces of 3,014 files.  A `needs` of a file loaded before does nothing in HOL Light and is blanked out of its
piece.  `tools/fm_slane.py` loads the pieces one after the other (`loads`), from a checkpoint of `hol.ml`
(heap 56,000 MB); each phrase then runs in the state in which HOL Light runs it.  The checkpoints were first
placed by the HOL Light time of the pieces (about every 1,800 s), but Candle's time per piece varies too much
for that (for pieces 797 to 1,375, 2,323 s estimated, 3,263 s taken), and a failure cost up to an hour of
reloading; now `cdriver.py --ckpt-every 1200` checkpoints after the first piece that ends 1,200 s after the
last checkpoint, alternately to two checkpoints (each about 57 GB on disk, written in 1.5 to 3 minutes,
restored in one to two), and writes in each the last piece done, from which `fm_slane.py --restore` goes on.  The final check is a load of `candle/make.ml` itself.

Fixed by loading:
* Candle branch: the order for `SEMIRING_NORMALIZERS_CONV` in the new `Multivariate/complex_algebra.ml` (`(<)`
  passed as an argument; Candle's `Multivariate/complexes.ml` had the same fix, `6272acf`); the lexer read `;`
  followed by an operator character as one operator, so `[1;-1]` did not parse (`FLT/cyclotomic_class.ml`, 91
  times; `acb7add`, which also removes the `;|]` limit above); a sequence could not end with `;` (OCaml allows
  `e; in`, `e; )`, ...; `FLT/ectorsred.ml` and `FLT/tatelocal_fourier.ml`, 35 times; `808824c`); a `let rec`
  could not bind a name with a type in parentheses (`let rec (f:tactic) = fun g -> ...`, `FLT/cbd_bad_slice.ml`,
  twice; also in HOL Light's `IsabelleLight/` and `Jordan/`; `d6498b6`); `if` could not follow an infix
  operator (`e THEN if c then ALL_TAC else failwith "next"`, `FLT/cbd_lp_partner.ml`, twice; `1 + if c then 1
  else 2` in general, as OCaml allows; `let`, `match` and `fun` could already; `3ef8f29`);
* Candle versions: `FLT/mg_x0moduli_base.ml`, `fun (asl,w) as gl -> ...`: HOL Light's camlp5 reads it as
  `fun ((asl,w) as gl) -> ...`, OCaml and Candle reject it (the only such site; found by the scout);
  `Elliptic/ectors.ml`, a local function that only fails (`term -> 'a` in OCaml) used for a
  string and for a theorem (CakeML does not generalize local `let`s); `Elliptic/ecmultred.ml`, a top-level
  value whose type has a variable that OCaml leaves weak and CakeML rejects (the value restriction): the
  assumption list `asl` is given its type.

Found by testing (while checking the parser, below), not by loading: Candle's phrase scanner (which finds
the `;;` that ends a phrase) read brackets and commas as part of a symbol, so a comment that starts right
after one (`[(*`, `[|(*`, `,(*`) was not seen as a comment, and a comment end in it made the scanner wait
for a `;;` that never came: inside a `loads`, the rest of the file was dropped without a message.  And
neither the scanner nor the lexer read strings inside comments as OCaml does, so `(* "*)" *)` ended early.
None of Fermat's 3,014 files is affected (checked with `tools/prelex.py`, a model of the scanner, and a
comparison of comment ends with OCaml's); fixed in `4013599`, with tests.

A restored session keeps the parser that it was started with, and the lane's checkpoints were made before
`acb7add` and `808824c`; for the lane only, `tools/fm_seg.py` writes `; -` for `;-` in the pieces of
`FLT/cyclotomic_class.ml` drops the `;` of `e; in` in the two files above, writes `let rec f g = ...` for `let rec (f:tactic) =
fun g -> ...` and puts the `if` after `THEN` in parentheses (`LANE_FIXES`).  The final load,
in a new session, reads the files themselves.

The lane reads each piece when it reaches it, so a fix to a later file needs only `fm_seg.py` again (with
the same cuts), not a restart.  `fm_seg.py` removed all pieces before writing them again, and the lane once
reached a piece in that moment (No such file); it now replaces a changed piece at once (written aside, then
renamed) and leaves the others alone.

## Checking the parser

Magnus warns that the new lexer and parser "might have plenty of minor bugs".  The kernel decides what is a
theorem, so a parser bug cannot make a false theorem; what it can do is change which ML code runs.  A
rejection (a parse or type error) shows at once and is fixed as above.  A silent misparse (OCaml read as
other code that still type-checks) matters only if it changes a theorem, so the check is at the output:

* `tools/thmcmp.py` compares every theorem that the two systems print at top level (`val NAME : thm = ...`),
  after normalizing colours, white space and the numbers of generated type variables (the printers also
  differ in where they break lines).  HOL Light's printer has `set_max_boxes 100`: what is nested deeper is printed as
  `.` (Candle's printer prints all of it); a `.` of HOL Light's then matches a non-empty balanced run of
  Candle's tokens, and the rest must agree exactly (first seen in `EC_RESULTANT_CERT_X`,
  `Elliptic/ecqheight.ml`; two altered copies of it, a changed variable and `48` -> `49` next to a `.`, are
  both reported as different).  Against the faithful HOL Light run below, each binding is compared with
  the one at the same place (the same file, the k-th binding of that name in it), on the files that both
  runs have finished.  On the first 357 files (to 2026-12-15, 00:30): 34,569 bindings, 34,546 the same, 22
  the same up to white space (a line break after an infix such as `$`), none different, none printed by one
  system only.  A copy of HOL Light's output with one statement changed (`m + n` to `n + m` in
  `GROUP_POW_ADD`) gives exactly that difference.  (A first comparison, by name only and against the
  unfaithful run, gave 4 and then 6 differences: all names bound in several files, compared with a binding
  from another file.)
* The HOL Light run used first, for this and for the timings (`tools/hl_time.sh`), loaded whole files in
  the order in which HOL Light finishes them: like the first lane, it is not faithful, and it reports 1,185
  errors (`100/dirichlet.ml`, `EC/misc.ml`, `Multivariate/gamma.ml`, ... fail in type inference, and the
  files after them cascade).  Its timings are therefore too low where files failed.  It is replaced by
  `tools/hl_make.sh`: HOL Light loads `check.ml` as Fermat's `README.md` says, with HOL Light's `file_loader`
  wrapped to print the start and end of every file (so each file's own time follows).
* That run stopped being a reference at `Library/dedekind_sums.ml` (HOL Light's own file, about a fifth of
  the way through): `RADEMACHER_PHI_CONG_3` failed (`Failure "tryfind"`), and the files that need it after
  it.  Candle had proved it.  The cause was the HOL Light build here: `zarith` was not installed, and HOL
  Light had been built with the older `num` library, which HOL Light's `Makefile` keeps for OCaml before
  4.14 only.  With it, HOL Light's `INTEGER_RULE` fails on `!x:int. x = &1 ==> (x == &1) (mod &3)` (on
  HOL Light `31fe213` too), and the file fails in a HOL Light that loads nothing else.  Built with `zarith`
  (1.14, installed under `/project/work/ext`), HOL Light `18bf208` proves it and loads the file; the
  reference run was repeated with that build, and all of Fermat loads in it (above).
* `tools/fm_scout.py` runs ahead of the lane to find rejections early: a fresh Candle loads `hol.ml`, then
  `prove` is redefined to make its goal an axiom (no proof runs, but every phrase is parsed, typed and run),
  then all pieces are loaded, going on after errors (`cdriver.py --keep-going`).  Its failures must be
  confirmed (an axiom can make a `prove` succeed that should fail).  It is only about twice as fast as the
  lane (Candle compiles every phrase, tactic proofs included, before it runs it); it found one failure
  (`FLT/mg_x0moduli_base.ml`, above) in the 2,315 pieces it checked, and then stopped on a driver bug (an
  extra prompt after a parse error, fixed in `cdriver.py`); it was not restarted, as the lane had nearly
  caught up with it, and `tools/parsecheck.py` later did its main job (parse errors) for all files in minutes.
* The driver already catches the silent hang found in the Poincare port (Candle's phrase scanner not seeing
  the end of a phrase): after each item it runs a marker phrase, and an idle Candle is an error.
* The final check compares `FERMAT_LAST_THEOREM`, its hypotheses and the axioms with HOL Light's.

A check of the parser itself, against OCaml's parser on all of Fermat's and HOL Light's code (Candle's
`candle/boot/candle_to_sexp.cml` prints what Candle parses), would find misparses that change no theorem
too; that is useful for Candle, but not needed for the result.  Two cheaper checks were run on all of
Fermat's 3,014 files: `tools/prelex.py` models Candle's phrase scanner and OCaml's, and finds no file where
they split phrases differently or where a load statement is read differently (689 comments that the scanner
before `4013599` did not see as comments, none of which changes where a phrase ends); and a comparison of
where Candle's lexer and OCaml's end each comment finds no difference.

`tools/parsecheck.py` puts every top-level phrase of the 3,012 files through a Candle's parser without HOL Light:
bare Candles read the phrases on standard input (where an error does not stop the REPL), and only "Parsing
failed" counts (load directives are left out, so 128,038 of 201,636 phrases).  With the Candle branch's parser
(`3ef8f29`) no phrase fails.  With the parser that the lane's checkpoints have (before `acb7add`), 10 phrases
fail, all in the five files with lane fixes above (`FLT/tatelocal_fourier.ml` 3, `FLT/cyclotomic_class.ml` 2,
`FLT/cbd_lp_partner.ml` 2, `FLT/cbd_bad_slice.ml` 2, `FLT/ectorsred.ml` 1): so the check finds what it should,
and no other file has a phrase that either parser rejects.  (It checks parsing only; type errors, such as the
value restriction in `Elliptic/ecmultred.ml`, show only when the phrases run.)

An independent review of the five parser commits of this port (`acb7add`, `808824c`, `4013599`, `d6498b6`,
`3ef8f29`), done by an agent that got only the commits and a way to run Candle and OCaml 4.14 side by side,
compared about 100 inputs.  All valid OCaml it tried got the same values as in OCaml, except for the first
finding below.  Its findings:

* Fixed (`9ec9d4e`): in a comment, `'\"'` (an escaped double quote as a character literal, which OCaml and
  camlp5 skip) opened a string, so the rest of the input was silently lost; `4013599` skipped only `'"'`.
* Fixed (`9ec9d4e`): since `3ef8f29` an `if` was parsed in two rules, so an `if` that fails to parse was tried
  twice at each level of nesting (a syntax error under 16 nested `if`s took 71 s; now 7 s, startup included).
  Valid code was not affected.
* Not fixed: `{|(*|}` now opens a comment and swallows the rest of the input (before, a lexer error); Candle
  has no quoted strings `{|...|}` anyway.
* Not fixed: some invalid OCaml is accepted since `808824c`: `let a = 1; let b = 2;;` defines both (OCaml: a
  syntax error).  No valid OCaml changes meaning: a `let ... in` after `;` is still part of the sequence.
* Not regressions (rejected before and after): `let rec (f) = ...` and `let rec ((f : t)) = ...`.

With `9ec9d4e`, `hol.ml` loads (67 s), the parser tests give the same values, and all 128,038 phrases of
Fermat parse (`tools/parsecheck.py`).  No `.ml` file of the Candle root (HOL Light and Fermat) contains `'\"'`,
and the `if` change gives the same parses, so the final check at `3ef8f29` (above) holds for `9ec9d4e` too.

## Time

On this machine, for `check.ml`: Candle 21,622 s (6.0 hours, in one go); HOL Light 46,557 s wall and 45,883 s
CPU (12.9 hours; `tools/hl_make.sh`, OCaml 4.14.1, bytecode, `zarith`; Fermat's `README.md` says about four
hours with OCaml 5.4.0, on another machine).  File by file (`tools/timecmp.py`, each file's own time without
the files it loads, against the sum of its pieces in the lane), on the 2,952 files timed in both: Candle
23,776 s, HOL Light 45,998 s, Candle / HOL Light 0.52 (`FLT/` 0.47, `Elliptic/` 0.82, `Library/` 0.78,
`Multivariate/` 0.83).  For the 869 files of 10 s or more in HOL Light the ratio has median 0.48, quartiles
0.35 and 0.63, and ranges from 0.08 to 16.1; the files where Candle is much slower are few
(`Elliptic/ecaddlocal.ml` 549 s against 34 s, `EC/weierstrass.ml` 263 s against 42 s,
`Library/dedekind_sums.ml` 144 s against 51 s, `FLT/cyclotomic_class.ml` 578 s against 208 s).  Candle compiles
each phrase to machine code; HOL Light here runs in the bytecode toplevel.  Memory: Candle ran with a heap of
56,000 MB (about 58 GB resident); HOL Light was at 25 GB resident when last looked at (its peak was not
recorded; Fermat's `README.md`: 12 GB).
