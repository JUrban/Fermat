# Re-checking the proof with HOLTrace

[HOLTrace](https://holtrace.cr.yp.to/) (D. J. Bernstein) records a trace of every primitive
inference of a HOL Light session and checks traces independently. This directory re-checks the
whole proof, from HOL Light's core through the 180 files of its library that the proof reads to
`FLT/fermat_last_theorem.ml`, with three tools:

1. **HOLTrace's C checker** (`holtrace-verify`). It is written independently of HOL Light and
   verifies every inference of a trace.
2. **A replay through HOL Light's own kernel**, in one fresh session that has loaded HOL
   Light's core and nothing else. Before it reads a trace, the session parses the statement

   ```
   !n x y z. 3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0) ==> ~(x EXP n + y EXP n = z EXP n)
   ```

   whose constants are the core's own. The replay *matches* every constant of a trace that the
   session has: the kernel checks that the trace's definition is alpha-equivalent to the
   session's. At the end the restored theorem `FERMAT_LAST_THEOREM` must have no hypotheses
   and exactly this statement, and the session must hold the three axioms of HOL Light and no
   other.
3. **A link check without HOL Light** (`seglink.py`). With the C checker it makes a second
   complete route, which uses neither HOL Light's kernel nor OCaml.

The proof is traced in ONE session of HOL Light whose trace is *cut into segments*. Every
segment is a HOLTrace file. The C checker judges each segment by itself; the replay restores
all segments in order in one session; the link check reads what joins them.

## Why segments

HOLTrace's tracer keeps every type, term and theorem of a session in its tables until the
session ends, and so do the C checker and the replay while they read a trace: memory grows
with the trace. The load of the proof applies the primitive rules of the kernel 1,805 million
times, in 3,016 file loads. We also traced it once with HOLTrace's own tracer, unchanged, into
one file: 6.27 GB, 188,873,424 inferences, in 11 hours, with a peak of 129 GiB of memory.
HOLTrace's C checker verified that file with 38 GiB; the trace pruned to the top theorem
(3.66 GB) was replayed through the kernel with 35 GiB and gave `FERMAT_LAST_THEOREM` with no
hypotheses, on the three axioms. So HOLTrace as it is checks this proof on a machine of that
size; the segments below need about 13 GiB.

The repository of the proof of the Poincare conjecture in this family splits its load into
eleven parts and traces each part in a session of its own, in which the files of the earlier
parts are loaded in a stub mode. That fits a flat list of files. Here the files load one
another to a depth of 51, and 1,357 files load others between their own proofs. So here one
session is traced, and its trace is cut.

## What a cut does

The tracer `holtrace_save_cut.ml` is HOLTrace's `holtrace_save.ml` with one addition, the cut.
A cut falls between two phrases of a file: the loader `holtrace_loader.ml` asks behind every
phrase whether the open segment has reached its size (`HT_SEGMENT_MB`, 300 MB). A segment that
reaches three times that size inside one phrase is cut there, at the entry of a rule
(`HT_HARD_MB`). A cut closes the file of the segment, opens the next and empties the tables of
the tracer, so the memory of the tracing session is bounded by one segment and by what the
session itself holds. Every segment is a HOLTrace file of its own:

1. **Types and terms again.** Behind a cut a type or a term is written again when it is met:
   the numbers in a HOLTrace file count from its start.
2. **Definitions again.** A constant or a type is defined again, by the line of its first
   definition, before its first use in a segment: a checker of one file knows the definitions
   of that file only. That all segments define a name in the same way is checked by the replay
   and by the link check.
3. **Theorems of earlier segments.** A theorem of an earlier segment that a rule is given
   enters the segment as an *axiom line* with its statement. So that such a line can be
   answered, every theorem of a segment that is still alive in the session at its cut (a weak
   array and a full garbage collection tell which) gets a name `HTL_1`, `HTL_2`, ... in the
   segment before its file is closed. A closed segment is final, so the C checker and the
   replay can run behind the tracer.
4. **Hypotheses.** An axiom line has no hypotheses. A theorem `a1, ..., an |- c` that is alive
   at a cut is named in a discharged form that is built from equality and lambda alone,

   ```
   D(a, c) = (((\f. f a c) = (\f. f TT TT)) = a)      TT = ((\x:bool. x) = (\x:bool. x))
   ```

   derived in the segment by the primitive rules. A later segment that needs the theorem gets
   the axiom line of that form and takes it apart again by the primitive rules. No defined
   constant is used, so a cut may fall anywhere, also in the files that define the logical
   constants.

The tracer is not trusted, and neither is the session that it runs in: no check takes
anything from them but the segments.

## Who checks what, and what each cannot see

- **`holtrace-verify`** (HOLTrace's C checker, unchanged) reads ONE segment and checks every
  inference in it, given the axiom lines and the definitions of that segment. It cannot see
  what joins the segments: it takes an axiom line as given, whether it states an axiom of HOL
  Light, a theorem of an earlier segment or anything else, and it does not know how another
  segment defines a name. It accepts all four controls below.
- **The replay** (`replay_segments.ml`, with HOLTrace's restore function `holtrace_restore.ml`,
  unchanged, in a copy of HOL Light whose kernel file is unchanged) restores all segments in
  order in ONE session: every inference is made again by the kernel of HOL Light, and every
  theorem line is compared with the theorem that the kernel made. New axioms are forbidden. An
  axiom line that is not an axiom of the session is answered only by a theorem that an EARLIER
  segment named `HTL_n` and that has exactly the statement of the line; otherwise the restore
  fails. A definition of a constant or a type that the session has, from HOL Light's core or
  from an earlier segment, must agree with the session's, or the restore fails (for a constant
  the kernel compares the two definitions up to the names of bound variables; for a type the
  two theorems of the definition must be the session's); what the session does not have is
  defined. At the end the theorem that the last segment names `FERMAT_LAST_THEOREM` is
  compared with the statement parsed at the start, and the axioms of the session are printed.
  This route is complete by itself. It trusts the kernel of HOL Light, OCaml, and the restore
  function and the replay script for what they do with the kernel's answers. It reads no file
  of the proof: what it shows is that the statement has a derivation from the three axioms by
  the rules of the kernel.
- **The link check** (`seglink.py`, Python, without HOL Light) reads all segments in order
  and checks only what joins them: (1) every axiom line states one of the three axioms of HOL
  Light, which are built into the script, or the statement of a theorem without hypotheses
  that an EARLIER segment names (statements are compared for equality, by SHA-256 of their
  structure); (2) a constant has one definition over all segments, and so has a type; (3) the
  last segment names `FERMAT_LAST_THEOREM`, without hypotheses. With `holtrace-verify`
  accepting every segment, the segments are then one proof from the three axioms. What it
  cannot see: it checks no inference; it trusts SHA-256; and it does not compare the top
  statement or the definitions under it with HOL Light's own: it writes them out for reading
  (`top.txt`: the statement and the definitions of every constant and type that it rests on).
  The replay does compare them.

## Files

- `run_holtrace.sh HOL_LIGHT_DIR WORK_DIR` (run from the repository root) does everything:
  1. downloads HOLTrace 20261122, checks its SHA-256 and builds the C checker;
  2. makes two copies of your HOL Light under `WORK_DIR` and installs HOLTrace into them: one
     with the `hashtt` speed-up, the tracer with cuts and the loader, for tracing; one plain,
     for the replay (your HOL Light is not modified);
  3. makes a copy of the `.ml` files of this repository in which the patterns on the
     constructors of types, terms and theorems are rewritten as `hashtt` rewrites them in HOL
     Light (400 lines in 73 files; the repository is not modified);
  4. starts the traced load, and beside it the C checker and the replay, which follow the
     tracer segment by segment;
  5. runs the link check;
  6. prints the results and ends with the line `GOOD END` and exit status 0 if every check
     accepted.

  Segments and logs are in `WORK_DIR/run`. Variables: `HT_SEGMENT_MB` (300), `HT_HARD_MB`
  (three times that), `HT_JOBS` (processes of the link check, 4), `HOLTRACE_TARBALL` (a local
  copy of the HOLTrace package), `SETUP_ONLY`, and for a short trial `HT_FILES=N`: the load
  ends when N files behind HOL Light's core are done. A trial does not reach the top theorem;
  its replay compares every named theorem of the traced session with the restored one.
- `holtrace_save_cut.ml`: the tracer with cuts. Its head lists what is changed in HOLTrace's
  tracer and why. Without a cut it writes the bytes that HOLTrace's tracer writes (checked on
  HOL Light's core).
- `holtrace_loader.ml`: the file loader of the tracing session, with the cut check behind
  every phrase.
- `trace_fermat.ml`: the tracing session; `thm_digest.ml`: a digest of a statement, for the
  comparison of the named theorems of the two sessions.
- `replay_segments.ml`: the replay session, with the check of `FERMAT_LAST_THEOREM`.
- `seglink.py`: the link check. `hashtt_copy.py`: the copy of step 3.
- `results_table.py RUN_DIR`: the tables below, for any run.
- `controls.sh WORK_DIR`, `make_controls.py`: the four controls (below) on the segments of a
  finished run.

The replay, the C checker and the link check can also be run by hand on any list of segments,
in order:

```
cd WORK_DIR/run/empty
HOLLIGHT_DIR=WORK_DIR/hol-light-replay HT_TRACES="SEGMENT1 SEGMENT2 ..." \
  WORK_DIR/hol-light-replay/ocaml-hol -init WORK_DIR/run/replay_init.ml \
  -I WORK_DIR/hol-light-replay < /dev/null
WORK_DIR/holtrace-20261122/holtrace-verify < SEGMENT
python3 -I holtrace/seglink.py --top FERMAT_LAST_THEOREM SEGMENT1 SEGMENT2 ...
```

## Requirements and resources

- A built HOL Light at commit `18bf2086` or later, with its toplevel `ocaml-hol`, and OCaml
  5.2 or later (the tracer with cuts uses `Dynarray` and `Weak` of its standard library). We
  used HOL Light `18bf2086` with OCaml 5.4.0. Run the script in the environment in which your
  HOL Light runs (its opam switch).
- gcc, make, python3, tar, curl and sha256sum (we used gcc 15.2 and Python 3.14). The scripts
  read `/proc` for their memory figures and for a compaction alarm of the tracing session; we
  ran them on Linux only.
- If the C checker does not build as it is, the script builds it with `-std=gnu17` (newer
  compilers), and without libseccomp it builds it without its sandbox; the sandbox changes no
  verdict.
- Each session starts HOL Light with `ocaml-hol -init`, not through `hol.sh`: the file that
  `-init` names reads `hol.ml` and then the script of the session, as `init.ml` of this
  repository does, so the load is no phrase of the toplevel's loop and needs much less memory.
  `HOLLIGHT_USE_MODULE` is unset for the sessions, so that the sources of the copies are
  loaded.
- Tracing cannot be combined with checkpointing: the tracing session starts from HOL Light's
  sources and must run to its end. A run cannot be resumed.
- Measured in our run (each session uses one core; the traced load, the replay and the C
  checker ran at the same time; the load without tracing takes about four hours):

  | step | cpu time | peak memory |
  |---|---|---|
  | traced load (one session) | 8 h 17 min | 13.4 GiB |
  | replay of the segments (one session) | 4 h 24 min | 10.3 GiB |
  | C checker, a segment | 1 to 12 s | 0.3 to 5.1 GiB |
  | link check, a segment of 300 MB | 36 s | 0.7 GiB |

  The sum of the three peaks is 28.9 GiB. The traced load took 8 h 17 min from its start to its end,
  and the replay ended 8 h 22 min after that start. The segments take 6.4 GB of disk; the two copies
  of HOL Light, HOLTrace and the copy of the files of this repository take 0.5 GB.
- A trial before the whole run, HOL Light's core and the first 150 files in segments of 150 MB,
  `HT_FILES=150 HT_SEGMENT_MB=150 holtrace/run_holtrace.sh HOL_LIGHT_DIR WORK_DIR`,
  took 46 minutes here and wrote 9 segments (1.35 GB); the peaks of its three processes were
  4.2 GiB (traced load), 3.2 GiB (replay) and 1.0 GiB (C checker).

## Results of our run

HOL Light commit `18bf2086`, OCaml 5.4.0, HOLTrace 20261122, on 2026-12-13 to 2026-12-14; segments
of 300 MB, a cut inside a phrase at 900 MB. The traced session made 3,016 file loads behind HOL
Light's core and wrote 20 segments: 6.42 GB, 207,528,356 inferences in the count of the C checker.

Each line of the C checker reads `verified B bytes, L lines, T types, M terms, I infs, I thms, K
typedefs`; the first table has its numbers for each segment.

| segment | bytes | lines | types | terms | inferences | type definitions | C checker |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 303,846,857 | 42,552,965 | 97,531 | 20,114,456 | 11,161,282 | 25 | verified |
| 2 | 303,775,041 | 42,449,908 | 113,729 | 19,967,815 | 11,178,040 | 23 | verified |
| 3 | 303,634,442 | 42,323,167 | 93,186 | 20,525,678 | 10,846,010 | 21 | verified |
| 4 | 301,096,572 | 40,039,300 | 121,311 | 19,008,770 | 10,451,431 | 20 | verified |
| 5 | 301,402,542 | 39,364,175 | 146,948 | 18,935,683 | 10,137,537 | 21 | verified |
| 6 | 300,534,668 | 39,600,275 | 112,610 | 18,812,619 | 10,335,474 | 25 | verified |
| 7 | 301,331,367 | 37,926,294 | 148,217 | 18,802,549 | 9,485,535 | 22 | verified |
| 8 | 318,344,620 | 40,317,940 | 83,209 | 19,345,519 | 10,441,424 | 24 | verified |
| 9 | 302,062,622 | 38,887,537 | 77,716 | 18,957,928 | 9,923,094 | 26 | verified |
| 10 | 332,497,160 | 38,359,015 | 29,966 | 19,354,331 | 9,485,449 | 20 | verified |
| 11 | 900,601,949 | 104,578,227 | 29,577 | 57,936,716 | 23,304,509 | 25 | verified |
| 12 | 301,269,963 | 37,802,951 | 47,672 | 18,635,556 | 9,557,928 | 22 | verified |
| 13 | 301,588,846 | 38,236,711 | 68,143 | 19,389,656 | 9,387,612 | 21 | verified |
| 14 | 300,786,481 | 38,356,285 | 490,304 | 18,881,136 | 9,490,249 | 21 | verified |
| 15 | 301,403,430 | 38,240,183 | 98,457 | 18,140,832 | 9,997,161 | 21 | verified |
| 16 | 301,217,103 | 37,361,910 | 126,590 | 17,722,779 | 9,753,193 | 21 | verified |
| 17 | 301,364,370 | 39,915,481 | 86,545 | 19,076,312 | 10,373,477 | 24 | verified |
| 18 | 301,835,462 | 39,690,506 | 93,731 | 18,879,896 | 10,354,551 | 23 | verified |
| 19 | 300,866,402 | 39,291,846 | 84,640 | 18,475,009 | 10,362,186 | 24 | verified |
| 20 | 43,694,845 | 5,745,114 | 25,253 | 2,715,431 | 1,502,214 | 23 | verified |
| all | 6,423,154,742 | 821,039,790 | 2,175,335 | 403,678,671 | 207,528,356 | 452 | 20 of 20 |

The C checker accepted every segment (20 of 20). Segment 11 was cut inside a phrase, at 900 MB.

The replay restored the 20 segments in order, in one session of the replay copy that had loaded HOL
Light's core. In the second table, *alive* counts the theorems of a segment that were alive in the
traced session at its cut, and *named* those of them that got a name `HTL_n` (the others had entered
the segment as axiom lines or by definitions); *linked* counts the axiom lines that the replay
answered by a named theorem of an earlier segment, and *axioms* those that it matched with an axiom
of the session; constants and types are *matched* when the session has them and *new* when it has
not; the last column is the cpu time of the restore.

| segment | alive | named | linked | axioms | constants matched | new | types matched | new | cpu |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 19,073 | 18,413 | 0 | 3 | 263 | 347 | 19 | 6 | 112 s |
| 2 | 15,862 | 12,283 | 2,973 | 1 | 400 | 159 | 23 | 0 | 281 s |
| 3 | 19,394 | 12,282 | 6,379 | 2 | 454 | 236 | 20 | 1 | 141 s |
| 4 | 10,946 | 6,356 | 3,793 | 2 | 475 | 280 | 20 | 0 | 164 s |
| 5 | 14,014 | 6,469 | 6,088 | 2 | 1,129 | 284 | 21 | 0 | 298 s |
| 6 | 13,804 | 4,097 | 8,776 | 2 | 932 | 160 | 23 | 2 | 200 s |
| 7 | 13,212 | 4,457 | 7,673 | 2 | 961 | 75 | 22 | 0 | 372 s |
| 8 | 14,955 | 6,363 | 7,016 | 2 | 1,198 | 328 | 24 | 0 | 1,766 s |
| 9 | 14,800 | 5,704 | 7,323 | 1 | 1,444 | 276 | 24 | 2 | 270 s |
| 10 | 10,371 | 3,819 | 5,589 | 1 | 721 | 201 | 19 | 1 | 2,945 s |
| 11 | 9,440 | 2,915 | 5,548 | 1 | 770 | 156 | 23 | 2 | 3,439 s |
| 12 | 12,201 | 3,866 | 7,542 | 2 | 914 | 145 | 22 | 0 | 1,964 s |
| 13 | 12,241 | 3,687 | 7,420 | 1 | 990 | 101 | 21 | 0 | 300 s |
| 14 | 12,007 | 4,346 | 6,290 | 2 | 1,140 | 187 | 21 | 0 | 263 s |
| 15 | 16,445 | 6,571 | 8,427 | 2 | 1,306 | 97 | 21 | 0 | 282 s |
| 16 | 15,102 | 6,154 | 7,398 | 2 | 1,356 | 150 | 21 | 0 | 1,603 s |
| 17 | 15,272 | 5,669 | 7,849 | 2 | 1,276 | 428 | 24 | 0 | 358 s |
| 18 | 15,730 | 7,776 | 6,617 | 2 | 1,173 | 116 | 22 | 1 | 548 s |
| 19 | 16,702 | 7,824 | 7,393 | 1 | 1,379 | 57 | 24 | 0 | 391 s |
| 20 | 0 | 0 | 2,106 | 1 | 818 | 32 | 23 | 0 | 28 s |
| all | 271,571 | 129,051 | 122,200 | 34 | 19,099 | 3,815 | 437 | 15 | 15,728 s |

No axiom was created. Every axiom line was matched with one of the three axioms of HOL Light or
answered by a theorem restored from an earlier segment: the segments named 129,051 theorems for
later segments, and 33,441 of them were used. At the end the replay printed

```
FLT hypotheses=0 statement_equal=true statement_aconv=true
FLTTHM |- forall n x y z. 3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
       ==> ~(x EXP n + y EXP n = z EXP n)
AXIOM exists f. ONE_ONE f /\ ~ONTO f
AXIOM forall P x. P x ==> P ((@) P)
AXIOM forall t. (\x. t x) = t
REPLAY-DONE ok=true segments=20 axioms=3 definitions=4078 typedef_thms=68 cpu=15861.8 rss_kb=1862864
```

The link check accepted the 20 segments. It found the top theorem without hypotheses, with the
statement below in its own notation, and wrote out the 24 definitions of constants and types under
that statement (`top.txt` of a run):

```
TOP FERMAT_LAST_THEOREM hypotheses=0
    sha256=4d34760c29cd17491341688dcf1252acbb6642cc930536f106009f0baee8637b
|- (! (\n. (! (\x. (! (\y. (! (\z. ((==> ((/\ ((<= (NUMERAL (BIT1 (BIT1 _0)))) n)) ((/\ (~ ((= x)
    (NUMERAL _0)))) ((/\ (~ ((= y) (NUMERAL _0)))) (~ ((= z) (NUMERAL _0))))))) (~ ((= ((+ ((EXP x)
    n)) ((EXP y) n))) ((EXP z) n))))))))))))
LINK-OK segments=20 constants=4078 types=34 statements_named=127118
    axioms_of_HOL_Light_met=ETA_AX,INFINITY_AX,SELECT_AX
```

This run was made with the scripts of this directory as they are, from a fresh clone of the
repository at commit `8bfa16f`, the commit that added them (the files of the proof have since
changed in two comment lines of `FLT/fermat_last_theorem.ml`). An earlier run of ours, made with
an earlier form of the scripts (its two sessions read their scripts from standard input, the
traced one behind a prelude that kept its memory low), had written the same 20 segments, byte
for byte. Without a cut the tracer writes for HOL Light's core the bytes that HOLTrace's own
tracer writes.

## The controls that are refused

Four changed copies of segments say something false about what joins the segments. We made
them from the segments of a trial (HOL Light's core and the first 150 files of the load, in
segments of 150 MB):

- **a**, an axiom: a segment with one more axiom line at its end. Its statement is `S = v`,
  where `S` is the statement of an axiom line that the replay had answered by a theorem of an
  earlier segment, and `v` is a variable.
- **b**, a missing name: a segment without one of its name lines `HTL_n` that the next segment
  uses.
- **c**, another definition: a segment with one more definition at its end, of a constant that
  the first segment defines and this one does not use, as a term of another type.
- **c2**, another definition of the same type: a segment in which its definition of the
  constant `F` is changed to `F = T`.

`holtrace-verify` accepts all four files: each is a correct trace by itself. The replay
refuses each of them: for **a** and **b** no theorem of an earlier segment states the axiom
line (`LINK-FAILED`), and the replay makes no axiom; for **c** and **c2** the kernel does not
accept the definition beside the session's (`mk_const`, `EQ_MP`). The link check refuses each
of them (`LINK-REFUSED`) and prints the segment, the line and the statement.
`holtrace/controls.sh WORK_DIR` makes these four controls from the segments of any finished run
and prints the three verdicts for each.

## What is not proved

- The checks show that the statement has a derivation from the three axioms of HOL Light by
  the ten rules of inference and the two rules of definition of its kernel. Whether that
  statement says what Fermat's Last Theorem says is for the reader of the statement and of
  the definitions under it (`<=`, `EXP`, `+`, the numerals): they are in `top.txt` of a run
  and in HOL Light's core.
- The replay rests on the kernel of HOL Light, on OCaml and on HOLTrace's restore function.
  The second route rests on `holtrace-verify`, which HOLTrace's documentation calls
  experimental and less reviewed than the kernel, on `seglink.py` and on SHA-256. No part of
  either route is itself verified.
- Nothing is proved about the tracer with cuts or about the traced session, and nothing needs
  to be: a wrong segment is refused, or it is the trace of another correct derivation.
- The controls show that four falsifications of the links are refused, not that every one is.
- Not tried: OCaml 5.2 and 5.3 (before 5.2 the script stops: the tracer with cuts needs the
  `Dynarray` of 5.2), other commits of HOL Light, other releases of HOLTrace, systems other
  than Linux.
- A trial (`HT_FILES`) checks the scripts, not the proof.
