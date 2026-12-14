# Fermat on Candle: interim report

Status (2026-12-14, evening): step 1 done: on the Candle branch `hol-light-18bf208`, `#use "hol.ml"` of HOL
Light `18bf208` (with `sat.ml` and `smt.ml`) loads completely, in 73 s (HOL Light `18bf208`, OCaml 4.14
bytecode: 55 s).  Next: the library files, then Fermat's own (steps 2 and 3).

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

Parser limits met on the way and not (yet) changed: constructor names with digits (`R1`) are rejected, type
variables are not allowed in type annotations, chains of record projections need parentheses, `;|]` is
lexed as one symbol, and `e <- if ...` needs parentheses around the `if`.  None of these occurs in Fermat's
sources as far as the survey goes, except as fixed above.

## Survey (first results, 2026-12-14)

Counted outside comments, strings and quotations (`tools/codescan.py`):

* Fermat's own 2,834 files: `for` loops in 1 file, `while` in 1, `Printf` in 9, `Hashtbl` in 2, `setify` in
  19, sorting in 16, `compare` in 3, `loadt` in 4.  No records, arrays, `lazy` or floats to speak of.
* The 180 HOL Light library files: `setify` in 3, sorting in 3, finite functions (`|->`) in 1
  (`Multivariate/vectors.ml`).
