# The layout of the repository

## 1. The top level

- `README.md`, `LICENSE`, `doc/` (this text, `PROOF.md`, `DIFFERENCES.md` and their tables).
- `make.ml` loads the proof; `check.ml` loads it and prints the theorem, the number of its
  hypotheses and the axioms of the session; `init.ml` does the same while HOL Light starts,
  which needs less memory (the heads of the three files say how they are used). HOL Light
  is started in the root of the repository: it finds a file first here and then in its own
  directory.
- `FLT/`: the files of the proof itself. A file here is cut down to what the top theorem
  `FERMAT_LAST_THEOREM` (`FLT/fermat_last_theorem.ml`) depends on: 1,229 of the 2,589 files
  are cut down, the others are whole. In 1,128 of the 1,229 a theorem was taken out, and
  a line under the head comment says how many are kept (`Pruned for this repository: ..`);
  27 of the 1,128 keep no theorem, and their notice says that they stay for what they load
  and for the state of the parser that they set. The head comments are those of the whole
  files: in 776 of the 1,229 the head names a theorem that the file no longer holds.
  Comments also name files that this repository does not hold (344 places in 235 files):
  files of the larger development that lie outside what the top theorem depends on.
- The library directories `Elliptic/`, `Library/`, `Algebra/`, `Modular/`, `ANT/`,
  `Multivariate/` and `100/`: whole files, and only the files that the top file loads.

| directory | files | lines | reached | what it holds |
|---|---:|---:|---:|---|
| `FLT/` | 2,589 | 3,411,130 | 3,016,377 | the proof itself: section 2 |
| `Elliptic/` | 125 | 315,108 | 186,817 | elliptic curves, isogenies, reduction, the Tate curve |
| `Library/` | 35 | 141,533 | 97,498 | modules, representations, group cohomology, `SL2` |
| `Algebra/` | 23 | 88,189 | 53,057 | commutative algebra, Hopf algebras, Galois cohomology |
| `Modular/` | 34 | 76,879 | 38,923 | modular forms, Hecke operators, newforms, Maass forms |
| `ANT/` | 17 | 20,231 | 15,396 | local fields and local class field theory |
| `Multivariate/` | 10 | 4,095 | 2,691 | lemmas of analysis, exponential sums |
| `100/` | 1 | 49 | 41 | lemmas on Dirichlet characters |
| all | 2,834 | 4,057,214 | 3,410,800 | |

"Lines" are the lines of the files as they stand here, comments and blank lines included.
"Reached" are the lines of the definitions and proofs that the top theorem depends on. In
`FLT/` the rest is comments, blank lines, the lines that load files and set the parser, and
19 definitions and theorems that are kept though the top theorem does not depend on them
(`DIFFERENCES.md`, section 3, has one).
The library directories hold more than the proof reads, because their files are whole: of
24 of the 125 files of `Elliptic/` the top theorem reaches nothing (among them the files
on the theorem of Mordell and Weil over number fields and on Diophantine sets); they are
loaded because files that are read load them.

The top file loads 180 more files, of HOL Light's own library (627,277 lines; the larger
parts: 33 files of its `Multivariate/` with 341,795 lines, 32 of its `Library/` with
144,657, 96 of its `ANT/` with 109,782). They are read from HOL Light and are not in this
repository; the top theorem reaches 300,775 of their lines.

The order of the load: every file names the files that it needs at its head, so the top
file `FLT/fermat_last_theorem.ml` brings the whole proof. Its head comment is an outline of
the proof; the file under it, `FLT/fermat_reduction_sqf.ml`, orders the files of the large
theorems and holds the reduction to them.

## 2. The files of `FLT/` by groups

The files are flat in one directory; the first part of a name is its group. The table goes
by the sections of `PROOF.md` (the number in parentheses). "Lines" are the lines of the
files as they stand here. The groups follow the names of the files; the table in section
10 of `PROOF.md` counts by subject, so the counts of the two tables differ (class field
theory, for one, is two rows here, with 63 and 33 files, and one block of 113 files
there).

| group (the main names) | files | lines | what it holds (section) |
|---|---:|---:|---|
| `fermat_*`, `frey*`, `ecswitch` | 7 | 1,783 | the top, the Frey curve, the switch (0-3, 7) |
| `flt_regular*`, `kummer_lemma` | 10 | 10,743 | Kummer's theorem for regular primes (1, 7) |
| `ecnotions`, `mfnotions`, `qbar*`, `zbar` | 9 | 8,317 | the notions; the algebraic closure (2) |
| `mg_s_*`, `gl2_torus_*` | 30 | 60,125 | the types of the form of weight one (step 6) (4) |
| `lt*` | 22 | 27,777 | Galois side, form of weight one (steps 1, 4) (4) |
| `theta*`, `weil*` | 28 | 68,717 | the theta series (step 2) (4) |
| `cbd_*` | 179 | 531,912 | the two cyclic descents (step 3) (4) |
| `ds*`, `artin*`, `tateglobal_*`, `rds_*` | 23 | 47,254 | the level, L-series (steps 4, 5) (4) |
| `adel*`, `arch*`, `spectral*`, `cusp*`, `tatelocal_*` | 105 | 205,182 | adelic analysis (4) |
| `ml_aut_*` | 101 | 170,217 | modularity lifting: the Hecke side (5) |
| `ml_rt_*`, `tracelifts*`, `rungbound_*` | 59 | 54,636 | rings of traces, the ladder (5) |
| `ml_p_*`, `ml_q_*`, `ml_frame_*`, other `ml_*` | 54 | 85,583 | at `p`, at `q`, the top (5, 8) |
| `tw*`, `iatw*`, `ihara*`, `patching`, `numcrit` | 30 | 56,181 | Taylor-Wiles, patching (5, 8) |
| `gs*`, `cont*`, `galrep*`, `def*` | 28 | 177,328 | Galois cohomology, deformations (5) |
| `localfield_*`, `idel*`, `sunit_*`, `cft_*`, `brauer_*` | 63 | 203,774 | class field theory (5) |
| `flat*`, `hopf*` | 23 | 78,423 | Hopf algebras and the flat condition (5, 6) |
| `mg_cover*` | 63 | 80,277 | the reduction with two components: the theory (6) |
| `mg_x0*` | 165 | 107,608 | `X_0` at a prime: models, nodes, instances (6) |
| `mg_g6*`, `mg_ig_*`, `mg_lift_*`, `mg_jone_*` | 137 | 105,104 | the ramified character (6) |
| `mg_ip_*` | 33 | 13,989 | the residue prime in the level (6, 8) |
| `mg_eisenstein_*`, `mg_frey_*`, `mg_selmer_*` | 47 | 33,117 | the third step and the bound (7) |
| `mg_ribet_*`, `mg_rb_*`, `mg_g8_*` | 13 | 5,759 | level lowering (8) |
| other `mg_*` | 309 | 251,349 | existence, lattices, eigenplanes, flat models (6) |
| `curve*` | 126 | 204,274 | curves as function fields, class groups (6) |
| `modcurve_*`, `jzero*`, `jone*`, `level_*` | 274 | 189,225 | modular curves (6) |
| `mf_*`, `coh*`, `hecke*` | 248 | 186,529 | modular forms, Hecke algebras (5, 6, 9) |
| `ec*`, `tatelaw`, `tateseries` | 36 | 29,387 | elliptic curves and the Tate curve (2, 6) |
| every other name | 339 | 410,811 | single names: the table below |
| `*_state` | 28 | 5,749 | no theorem: they set the state of the parser |
| all | 2,589 | 3,411,130 | |

The names in the first column are the main ones of each group; a group also takes the
few files with other names that belong to its subject (the regular primes take
`FLT/cyclotomic_class.ml` and `FLT/hermite_class.ml`). The files with single names, by
subject:

| subject | files | lines | the two largest files |
|---|---:|---:|---|
| analysis on the adeles, Haar measures | 57 | 114,884 | `localgl2`, `siegelsets` |
| commutative algebra and valuations | 90 | 60,133 | `zsigmondy`, `valuation_finite` |
| Galois representations, local conditions | 61 | 59,469 | `tatereduction`, `ordinary` |
| class field theory, the two inequalities | 33 | 55,926 | `second_inequality`, `dirichletidele` |
| Hopf algebras and the flat condition | 9 | 36,648 | `finflat`, `unitkummerflat` |
| modularity lifting | 9 | 21,597 | `manin_form`, `manin_pairing` |
| modular forms and the modular group | 20 | 19,599 | `fundomain`, `sl2transferexact` |
| modular curves | 37 | 17,000 | `xhhecke`, `xhdiamondcomm` |
| Langlands and Tunnell | 7 | 13,023 | `localgl2iwahori`, `heckecharartin` |
| curves | 10 | 9,446 | `ratfuncplaces`, `twochartfibre` |
| elliptic curves | 2 | 2,012 | `velu_reduction`, `tatemodulefree` |
| the irreducibility | 4 | 1,074 | `eisquotient`, `eiskernelkills` |
