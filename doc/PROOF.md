# The structure of the proof

This text goes through the proof of Fermat's Last Theorem in this repository from the top
theorem down. For each block it says what is proved (the names of the main theorems and their
files), how the proof goes, which source the route follows, and how large the block is.

## How to read this text

- **Names and files.** A theorem is cited by its HOL Light name and the file that binds it, as
  in `FERMAT_LAST_THEOREM` (`FLT/fermat_last_theorem.ml`). Every theorem cited here is read by
  the proof of the top theorem: none is a by-product.
- **HOL Light's own library.** The top file loads 3,014 files. 2,834 of them are in this
  repository; 180 are files of HOL Light's library (analysis in `Multivariate/`, algebra in
  `Library/`, algebraic number theory in `ANT/`) and are read from HOL Light itself. A theorem
  of such a file is cited as HOL Light's.
- **Statements.** The main statements are given as HOL terms, copied from the files. The
  elliptic curve of a statement is an integral Weierstrass model `w = (A1,A2,A3,A4,A6)`, a
  tuple of integers; `k` is an algebraic closure of the rationals: a field with the property
  `qbar_setting` (`FLT/qbarclosure.ml`). One exists: `QBAR_SETTING_EXISTS`
  (`FLT/qbarclosure.ml`).
- **The Lean proof.** Part of this proof was ported from "Fermat's Last Theorem in Lean 4",
  a complete proof of the theorem in Lean 4 on Mathlib; it is called the Lean proof below.
  The files of this repository do not name it. Where a statement here is that of a Lean
  theorem, this text says so, and the paragraph on the source of each section says which
  part was written against the Lean proof and which is this proof's own, by a count of
  files that `DIFFERENCES.md` explains (section 2); that text compares the two proofs step
  by step.
- **Sizes.** "Files" and "lines" count the files that the top file loads: the files of `FLT/`
  as they stand here (each cut down to what the top theorem depends on), the other files
  whole. "Reached" counts the lines of the definitions and proofs that a theorem depends on,
  through the names in its proof and the constants in its statement. Section 10 has the table.

## 0. The statement

```hol
(* FERMAT_LAST_THEOREM *)
`!n x y z. 3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
           ==> ~(x EXP n + y EXP n = z EXP n)`
```

for natural numbers `n`, `x`, `y`, `z` (`FLT/fermat_last_theorem.ml`). The theorem has no
hypothesis, and the proof assumes nothing: it rests on the three axioms of HOL Light
(extensionality `ETA_AX`, choice `SELECT_AX`, infinity `INFINITY_AX`) and on definitions.

The top file proves the theorem in fourteen lines from five theorems: two lemmas that reduce
every exponent to 4, to 3 or to a prime from 5 on, and the theorem for each of these three
cases (section 1). The prime exponents from 5 on are the subject of sections 2 to 9.

## 1. The reduction to the exponents 4 and 3 and to the primes from 5 on

**What is proved.** Every `n >= 3` is divisible by 4, by 3 or by a prime `p >= 5`
(`DIVIDES_FOUR_THREE_OR_PRIME_GE_FIVE`), and the statement for a divisor of `n`, over the
integers, gives the statement for `n` (`FERMAT_EXPONENT_DIVISOR`); both are in
`FLT/fermat_reduction.ml`. The three cases:

- **The exponent 4:** `FLT4_INT`, a theorem of HOL Light's `Library/pythagorean.ml`: the
  equation `x^4 + y^4 = z^4` in integers forces `x = 0` or `y = 0`. It is Fermat's descent on
  `x^4 + y^4 = z^2` (`FERMAT_QUARTIC_DESCENT_STEP`, HOL Light's `Library/pythagorean.ml`), by
  the parametrization of the primitive Pythagorean triples.
- **The exponent 3:** `FLT_3_REGULAR` (`FLT/flt_regular_three.ml`), from Kummer's theorem for
  an odd prime `p` such that the integers of the field of the `p`-th roots of unity are a
  principal ideal domain, `FLT_CYCLOTOMIC_PID` (`FLT/flt_regular.ml`). That theorem is the
  case of class number one of `FLT_REGULAR` (`FLT/flt_regular.ml`): the two cases of Kummer's
  proof for a regular prime, `CYCLOTOMIC_FIELD_FLT_CASE_I` (`FLT/flt_regular_case_i.ml`) and
  `CYCLOTOMIC_FIELD_FLT_CASE_II` (`FLT/flt_regular_case_ii.ml`; the descent on the power of
  `1 - z` in the equation), with Kummer's lemma that a unit congruent to an integer modulo
  `p` is a `p`-th power, `CYCLOTOMIC_FIELD_KUMMER_LEMMA` (`FLT/kummer_lemma.ml`). For
  `p = 3` the class number is one because the Hermite bound for the discriminant -3 leaves
  no prime ideal to examine (`NUMBER_FIELD_PID_HERMITE`, `FLT/hermite_class.ml`).
- **A prime exponent `p >= 5`:** `FERMAT_PRIME_EXPONENT_SQF` (`FLT/fermat_reduction_sqf.ml`),
  the subject of the sections 2 to 9:

```hol
(* FERMAT_PRIME_EXPONENT_SQF *)
`!p. prime p /\ 5 <= p
      ==> !a b c:int. a pow p + b pow p = c pow p
                      ==> a = &0 \/ b = &0 \/ c = &0`
```

**The source.** The exponent 4 is Fermat's own descent. The exponent 3 follows Kummer's
theorem on regular primes; the same files give the exponents 5, 7, 11 and 13, which section 7
uses. The elliptic curve plays no part in the exponents 3 and 4.

**Size.** The route to `FLT_3_REGULAR` reads 10 files of `FLT/` with 10,743 lines on top
of HOL Light's algebraic number theory; `FLT4_INT` reads HOL Light's library only.

## 2. The Frey curve

**What is proved.** A solution of `a^p + b^p = c^p` in nonzero integers, `p >= 5` prime, can
be normalized to a Frey package: `frey_package` (`Elliptic/freypkg.ml`) asks in addition that
`a` and `b` are coprime, `a = 3 mod 4` and `b` is even
(`FREY_PACKAGE_OF_COUNTEREXAMPLE`, `Elliptic/freypkg.ml`). Its curve is
`y^2 = x (x - a^p) (x + b^p)`, taken in the integral model `frey_curve_int`
(`Elliptic/freypkg.ml`) with the coefficients `(1, (b^p - 1 - a^p)/4, 0, -a^p b^p/16, 0)`.
Of this model the proof uses:

- the discriminant `D`: `256 D = (a b c)^(2p)`, not zero (`FREY_CURVE_INT_DISC`), so the bad
  primes are the primes dividing `a b c` (`FREY_CURVE_INT_DISC_DIVIDES`); the exponent of an
  odd prime in `D` is divisible by `p`, the exponent of 2 is not
  (`FREY_CURVE_INT_DISC_INDEX_P`); all three in `Elliptic/freypkg.ml`;
- the model is semistable: no prime divides both `D` and the invariant `c4`
  (`FREY_CURVE_INT_SEMISTABLE`, `Elliptic/freypkg.ml`);
- the traces of Frobenius at 3 and 5: `a_3 = 0` where 3 is good (`FREY_TRACE_THREE`,
  `Elliptic/freypkg.ml`: the reduction has its full 2-torsion rational, so 4 divides the
  number of its points) and `a_5 = 2` or `-2` where 5 is good (`FREY_TRACE_FIVE`,
  `FLT/ecswitch.ml`); in the notation of the top file `FREY_AP_THREE` and `FREY_AP_FIVE`
  (`FLT/frey_notions_bridges.ml`);
- the `p`-torsion is unramified at every prime other than 2 and `p`
  (`FREY_GALOIS_UNRAMIFIED`, `Elliptic/ecmultred.ml`): at a prime `q` of multiplicative
  reduction the inertia group fixes the `l`-torsion as soon as `l` divides the exponent of
  `q` in `D` (`EC_GALOIS_UNRAMIFIED_MULTIPLICATIVE`, `Elliptic/ecmultred.ml`).

The top of the argument is `FREY_PACKAGE_IMPOSSIBLE_SQF` (`FLT/fermat_reduction_sqf.ml`):
there is no Frey package. Its proof is the chain of the sections 3 to 9: the Frey curve is
modular, so its `p`-torsion is residually modular of a squarefree level made of primes that
divide `a b c` (`FREY_CURVE_MODULAR_REP_SQF`, `FLT/fermat_reduction_sqf.ml`); the `p`-torsion
is irreducible; level lowering gives a nonzero cusp form of weight 2 on `Gamma_0(2)`; and
there is none.

**The vocabulary.** The statements between the blocks speak of the integral model and of
classical modular forms only. The notions of the curve are `ec_good_prime_for`,
`ec_semistable_model`, the trace `ec_ap` of the reduction, and `ec_mod_rep_irreducible`: the
Galois representation on the `n`-torsion over `k` is irreducible (`FLT/ecnotions.ml`). The
notions of modularity are `ec_modular_model_of_level` (a normalized eigenform of weight 2 on
`Gamma_0(N)` has the traces of the curve as its coefficients at the good primes not dividing
`N`), `ec_modular_exact_conductor` (the same for a squarefree `N` whose primes are the bad
primes of the model) and `ec_residually_modular_of_level` (the coefficients are congruent to
the traces modulo a maximal ideal over `p` of the ring of the algebraic integers); they are
defined in `FLT/mfnotions.ml`.

**The source.** The Frey package and its integral model are those of the Lean proof
(`FreyPackage`, `freyCurveInt`); the statements on the discriminant, the semistability and
the ramification of the `p`-torsion are the classical properties of the curve of Frey. The
proof of `EC_GALOIS_UNRAMIFIED_MULTIPLICATIVE` works on the Weierstrass equation near the
node of the reduction (levels and branches of the points near the node); it does not use
the Tate curve.

**Size.** `Elliptic/freypkg.ml` (1,146 lines) and `Elliptic/ecmultred.ml` (9,094 lines) on
top of the elliptic curve library `Elliptic/`; the top files `FLT/fermat_reduction_sqf.ml`
(496 lines), `FLT/fermat_reduction.ml` and `FLT/frey_notions_bridges.ml`; the two files of
notions (133 lines).

## 3. Modularity of the semistable curve, and the switch between 3 and 5

**What is proved.**

```hol
(* EC_SEMISTABLE_MODULAR_SQF *)
`!(k:(real#num)ring) w.
       qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
       ec_semistable_model w /\
       (ec_good_prime_for w 3 ==> ec_ap w 3 = &0) /\
       (ec_good_prime_for w 5 ==> ec_ap w 5 = &2 \/ ec_ap w 5 = --(&2))
       ==> ec_modular_exact_conductor w`
```

(`FLT/fermat_reduction_sqf.ml`): a semistable integral model with `a_3 = 0` where 3 is good
and `a_5 = 2` or `-2` where 5 is good is modular, of a squarefree level whose primes are its
bad primes. This is less than the modularity of every semistable curve: the two conditions on
the traces are those of the Frey curve (section 2), and they are what the lifting theorems of
section 5 ask at the residue prime.

**The route** is the one of Wiles, with the switch between 3 and 5:

1. The 3-torsion or the 5-torsion of a semistable curve is irreducible:
   `EC_MOD_THREE_OR_FIVE_IRREDUCIBLE` (`Elliptic/ecthreefive.ml`). If both were reducible the
   curve would have a rational isogeny of degree 15; the rational points of `X_0(15)` leave
   four values of `j` (`EC_FIFTEEN_ISOGENY_CLASSIFICATION`, `Elliptic/ecthreefive.ml`), and
   no semistable model has one of them.
2. If the 3-torsion is irreducible, the curve is residually modular at 3 of a level without
   squares away from 3 (section 4) and modular by modularity lifting at 3 (section 5).
3. If not, the 5-torsion is irreducible, and there is a second semistable model `w'` with
   irreducible 3-torsion, with `a_q(w') = a_q(w)` modulo 5 at the common good primes
   `q <> 5`, and bad wherever `w` is bad: `EC_THREE_FIVE_SWITCH_CURVE_MULT`
   (`FLT/ecswitch.ml`). The curve `w'` is a member of the family of Rubin and Silverberg of
   the curves with the 5-torsion of `w`: `RS_MEMBER_TORSION_GALOIS_ISO`
   (`Elliptic/rsgeneric.ml`), semistable by `RS_MEMBER_SEMISTABLE_MODEL`
   (`Elliptic/rsintegral.ml`), with irreducible 3-torsion for a suitable parameter by a
   specialization argument on the 3-division polynomial, `PSI3_SPECIALIZATION_NO_ROOT`
   (`Elliptic/rshilbert.ml`).
4. The curve `w'` again has `a_3 = 0` where 3 is good (`EC_SWITCH_AP_THREE`,
   `FLT/frey_notions_bridges.ml`: the trace is 0 modulo 5 and at most 3 in absolute value),
   so it is modular by step 2. Then `w` is residually modular at 5 of the level of `w'`
   (`EC_RESIDUALLY_MODULAR_OF_SWITCH`, `FLT/fermat_reduction.ml`), a squarefree level, and
   modularity lifting at 5 applies.

In both cases the third hypothesis of the lifting theorems, on the trace at the residue
prime, holds by `EC_AP_THREE_NOT_PLUS_MINUS_ONE` and `EC_AP_FIVE_NOT_PLUS_MINUS_ONE`
(`FLT/frey_notions_bridges.ml`).

**The source.** The argument is that of Wiles. The statements of the steps 1 and 3 are
those of the Lean proof (its theorems `WeierstrassCurve.modThreeOrFiveIrreducible` and
`WeierstrassCurve.threeFiveSwitchCurve`); the family is that of Rubin and Silverberg. The
clause "bad wherever `w` is bad" of step 3, the step 4 for the trace at 3 and the form of
the statement with the two conditions on the traces are this proof's own. Of the 31 files
of the sections 1 to 3, 18 were written against the Lean proof (the count of
`DIFFERENCES.md`, section 2).

**Size.** Seven files of `Elliptic/` for the family and the switch (`rs*.ml`: 19,957 lines),
`Elliptic/ecthreefive.ml` (2,612 lines) and `FLT/ecswitch.ml` (700 lines). Step 1 also
reads two library files on the curves with a rational point of small order,
`Elliptic/mazur.ml` (3,087 lines) and `Elliptic/mazur2.ml` (2,602 lines).

## 4. Langlands and Tunnell at 3

**What is proved.**

```hol
(* ML_H_LT_SQF_JOIN *)
`!(k:A ring) w.
    qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\ ec_semistable_model w
      /\ ec_mod_rep_irreducible k w 3
    ==> ?M. 0 < M /\ ec_residually_modular_of_level w 3 M /\
            (!q. prime q /\ ~(q = 3) ==> ~(q EXP 2 divides M)) /\
            (3 EXP 2 divides M ==> ec_no_inertia_fixed_torsion k w 3)`
```

(`FLT/ml_q_rmtype.ml`): a semistable curve with irreducible 3-torsion is congruent modulo a
prime over 3 to an eigenform of weight 2 on `Gamma_0(M)`, for a level `M` that no square of a
prime other than 3 divides; and if 9 divides `M`, no inertia group at 3 fixes a nonzero point
of order 3. The theorem of Langlands and Tunnell is used in this form only: for the
representation on the 3-torsion of such a curve, which is onto `GL2(Z/3)`, and with the
conclusion in weight 2.

**The route**, in six steps.

1. *The representation and its lift.* The Galois representation on the 3-torsion is onto
   `GL2(Z/3)` (`EC_GALOIS_REP_MOD_3_ONTO`, `FLT/lte3rep.ml`: its restriction to every
   subgroup of index 2 is absolutely irreducible, and a subgroup of `GL2(Z/3)` with that
   property and a determinant other than 1 is the whole group,
   `GL2_MOD_3_EQ_INDEX_2_NONABELIAN`, `Library/linear_groups_mod_3.ml`). An explicit section
   lifts `GL2(Z/3)` into the matrices over the integers of the field of the square root of
   -2 (the traces of the lift: `LT_SECTION_TRACE_EXPLICIT`, `FLT/ltlift.ml`). `L` is
   the field cut out by the representation, `K6` the fixed field of the quaternion group
   (of degree 6 over the rationals) and `K` the field of the cube roots of unity inside it.
2. *The form over `K6`.* Over `K6` the lifted representation is induced from a character of
   a quadratic extension (`LT_DIHEDRAL_GALOIS`, `FLT/ltdihedralgalois.ml`), which is a Hecke
   character (`HECKE_CHARACTER_OF_ABELIAN_GALOIS_CHARACTER_TOWER`, `FLT/heckecharartin.ml`).
   The theta series of that character, built with the Weil representation and the Poisson
   summation formula on the adeles, is a cusp form on `GL2` of the adeles of `K6` with the
   Hecke eigenvalues of the representation: `DIHEDRAL_THETA_CUSP_REALIZABLE`
   (`FLT/thetadihedral.ml`) and `LT_DIHEDRAL_FORM` (`FLT/ltdihedralform.ml`).
3. *The two cyclic descents, from `K6` to `K` and from `K` to the rationals.*
   `LT_DESCENT_STAR` (`FLT/cbd_descent_star.ml`): there is a system of Hecke eigenvalues
   over the rationals whose base change to `K6` is the system of step 2, realized by cusp
   forms on `GL2` of the adeles of the rationals of weight 0, 1 or -1 at the real place,
   smooth there, with the eigenvalue 1/4 of the Casimir operator; and the same for its twist
   by the character of `K`. Each descent compares two trace formulas on the cusp forms: the
   test functions carry a factor that annihilates everything outside the cusp forms and a
   factor at one auxiliary place that leaves only the regular elliptic terms
   (`STF_UNTWISTED`, `FLT/cbd_stf_trace.ml`; `STF_TWISTED`,
   `FLT/cbd_stf_twisted_spectral.ml`; the comparison of the elliptic terms `ORB_ELLIPTIC`,
   `FLT/cbd_orb_elliptic.ml`). The identity between the twisted traces over the larger field
   and the traces over the smaller one is separated into single systems of eigenvalues
   (`CMP_STAR` and `CMP_CLASS`, `FLT/cbd_descent_star.ml`), which gives the descent of a
   system that is fixed by the Galois group (`D12_DESCENT`, `FLT/cbd_descent_star.ml`). That
   the system over `K` can be chosen fixed by the Galois group of `K` rests on the fibres of
   base change (`FIB_SIMPLE_K6`, `FLT/cbd_fib_fibre.ml`).
4. *The form of weight one.* The descended system belongs to a holomorphic cusp form of
   weight one with the character of `K`.
   - Its central character is that of `K` and not the trivial one
     (`LT_CENTRAL_CHARACTER_OF_DESCENT_STAR`, `FLT/ltlinesproof.ml`): with the trivial
     character the squares of the absolute values of the eigenvalues would have mean at
     least 13/12 over the primes (`LTCC_SECOND_MOMENT_BOUND`, `FLT/ltcentralchar.ml`, by
     Frobenius's density theorem for `L`: HOL Light's `NUMBER_FIELD_FROBENIUS_DENSITY_LOG`,
     `ANT/frobenius_density.ml`), and a bounded Hecke eigenfunction has mean at most 1
     (`RANKIN_ESTIMATE_GEN`,
     `Modular/hecke_mean_square.ml`: Rankin's estimate from Bessel's inequality on the
     horocycles; `LT_WEIGHT_ZERO_LINE`, `FLT/ltlinesproof.ml`).
   - The function on the upper half-plane that the adelic form gives is a Maass cusp form of
     weight 1 or -1 with the eigenvalue 1/4 (`LTCF_PHI_MAASS_CUSP_FORM`,
     `FLT/ltclassicalform.ml`), and such a form is a power of the imaginary part times a
     holomorphic cusp form (`MAASS_CUSP_FORMS_LOWEST_EIGENVALUE`,
     `Modular/maass_holomorphic.ml`, by Green's theorem on a fundamental domain):
     `LT_WEIGHT_ONE_LINE` and `LT_WEIGHT_ONE_FORM_PAIR_OF_DESCENT_STAR`
     (`FLT/ltlinesproof.ml`).
   - The eigenvalues of the form are the traces of the lift at almost all primes, and not
     those of another system with the same base change to `K6`
     (`LT_PINNING_OF_WEIGHT_ONE_FORM`, `FLT/mg_s_ltjoin.ml`): the form has a representation
     modulo a prime over 3 (`LTWF_G3_RESIDUAL`, `FLT/mg_s_ltjoin.ml`, from the Galois
     representations of the eigenforms of weight 2 of section 6, after multiplication by a
     form of weight one that is 1 modulo 3), and that representation is compared with the
     one of the curve. The result is `MG_S_LT_WT1` (`FLT/mg_s_ltjoin.ml`).
5. *The level of the form.* The newform `f1` of the weight one form has the Euler factors of
   the lifted representation, and at a prime with tame inertia the exponent of its level is
   2 minus the dimension of the inertia invariants (`MG_S_DS_TAME_NEW`,
   `FLT/mg_s_ltjoin.ml`; `DS_EULER_FACTOR_TAME_LEVEL_LIFT48`, `FLT/dstamelevel.ml`). The
   proof compares two Dirichlet series with functional equations and Euler products, that of
   the form and that of the representation; the trace of the lift is a difference of two
   characters induced from abelian characters, and the functional equation of an abelian
   Artin series is proved by Tate's zeta integral on the ideles
   (`ARTIN_ABELIAN_COMPLETED_LSERIES_FE_TOTALLY_COMPLEX`, `FLT/artinfe.ml`;
   `TATE_GLOBAL_ZETA_FE`, `FLT/tateglobal_zeta.ml`). For a semistable curve this gives: a
   prime `q <> 3` divides the level of `f1` exactly when the 3-torsion is ramified at `q`,
   and then exactly `q^2` divides it (`MGSL_LEVEL_AT_Q`, `FLT/mg_s_ltdata.ml`). The data
   are collected in `MG_S_LT_DATA` (`FLT/mg_s_ltjoin.ml`).
6. *From weight one to weight two, with a level without squares.* The product of the weight
   one form with a dilate of the Eisenstein series of weight one of the character of `K`,
   which is 1 modulo 3, is a cusp form of weight 2 that is an eigenform modulo 3 with the
   eigenvalues of the curve (`MG_S_F0_FORM`, `FLT/mg_s_f0.ml`); its level has the squares
   `q^2`.
   To come to the level `q` the proof looks at the type of `f1` at `q`: the module of
   `GL2(Z/q)` spanned by the translates of `f1`, inside the functions on the pairs of lines
   modulo `q`. The type is irreducible (`MG_S_PROP_A`, `FLT/mg_s_typea.ml`, by multiplicity
   one) and its character has rational values (`MG_S_PROP_C`, `FLT/mg_s_rational.ml`, by the
   periods of forms of weight 2). An irreducible module with these properties reduces in one
   of three ways (`MG_S_PROP_D`, `FLT/mg_s_propd.ml`); two are excluded by congruences
   modulo 2 and modulo 3 (`MG_S_EXCL_2`, `FLT/mg_s_excl2.ml`; `MG_S_EXCL_3`,
   `FLT/mg_s_excl3.ml`), and what is left is: modulo 3 the type is a subquotient of the
   functions on the projective line over `Z/q` (`MG_S_THEOREM_T`, `FLT/mg_s_theoremt.ml`).
   A cusp form that is an eigenform modulo 3 gives a class in the cohomology of
   `Gamma_0` with coefficients in the reduction of its type (`MG_S_LEMMA_AN`,
   `FLT/mg_s_an.ml`); for all the primes `q` together, the system of the curve occurs in the
   first cohomology of `Gamma_0(N0)`, `N0` a power of 3, with coefficients in a subquotient
   of the functions on a product of projective lines (`MG_S_RM`, `FLT/mg_s_rmjoin.ml`). By
   the exactness of the cohomology at a system that is not Eisenstein (`ML_COEFF_QUOT`,
   `FLT/ml_aut_coeffquot.ml`) and Shapiro's lemma (`MLSHAP_COEFF_SHAPIRO_LINES_TOP`,
   `FLT/ml_aut_shapiro_prod.ml`) it occurs in the forms of weight 2 on `Gamma_0(N0 m)`, `m`
   the product of the primes `q` (`ML_RM_OF_TYPES`, `FLT/ml_q_rmtype.ml`).

**The source.** The theorem is due to Langlands (Base change for GL(2)) and Tunnell (Artin's
conjecture for representations of octahedral type); the statement on the tame level of
step 5 is that of Deligne and Serre (Formes modulaires de poids 1). The proof here keeps
the frame (a form over `K6`, two cyclic descents, a form of weight one, weight two modulo
3) and takes its own way inside each step:

- step 2 builds the form over `K6` as a theta series (the Weil representation and the
  Poisson summation formula), not by a converse theorem: no L-function of a Hecke character
  is needed for it;
- step 3 uses a trace formula restricted to the cusp forms: the annihilating operator is
  that of Lindenstrauss and Venkatesh (Existence and Weyl's law for spherical cusp forms),
  the regular functions at the auxiliary place are those of Flicker (Regular trace formula
  and base change lifting); the formula has no Eisenstein series, no continuous spectrum
  and no truncation. The fibres of base change rest on one inequality for a product of
  Rankin and Selberg at real arguments greater than 1, without analytic continuation;
- step 4 has no base change to the cubic field that is not Galois, and so no form on `GL3`
  and no converse theorem: what that step gives in Tunnell's argument (the central
  character, the type at the real place, the right system among those with the same base
  change) is proved by the second moment, by the Maass forms of the lowest eigenvalue, and
  by the comparison of residual representations;
- step 5 follows Deligne and Serre; the functional equation is Tate's;
- step 6 is new in this proof: it gives a level without squares, where the classical
  statement and the Lean proof have a level without cubes, and with it the lifting theorems
  of section 5 never meet the square of a prime other than the residue prime.

Of the 279 files of the six steps, 8 were written against the Lean proof; of the 157
files of the analysis on the adeles under them, 105 were.

**Size.** 436 files of `FLT/` with 1,037,000 lines: the adelic analysis under the steps 2
and 3 (measures on the adeles, Fourier analysis, the local groups: 157 files, 317,000
lines), the theta series (28 files, 69,000), the descents (179 files, 532,000), the steps 1,
4 and 5 (49 files, 83,000) and the types of step 6 (23 files, 37,000). The theorem reaches
2.34 million lines of definitions and proofs in all, with the libraries and section 6; 1.09
million of them are reached by no other block, more than any other block has of its own.

## 5. Modularity lifting at 3 and at 5

**What is proved.** Two theorems of `FLT/ml_frame_top2.ml`:

```hol
(* ML_H_ML_SQF *)
`!(k:(real#num)ring) p w M.
       qbar_setting k /\ (p = 3 \/ p = 5) /\
       ~(ec_disc(integer_ring,w) = &0) /\ ec_semistable_model w /\
       ec_mod_rep_irreducible k w p /\
       0 < M /\ ec_residually_modular_of_level w p M /\
       ~(p EXP 2 divides M) /\
       (!q. prime q /\ ~(q = p) ==> ~(q EXP 2 divides M)) /\
       ~(ec_good_prime_for w p /\
         ((&p:int) divides (ec_ap w p - &1) \/
          (&p:int) divides (ec_ap w p + &1)) /\
         p divides M)
       ==> ec_modular_exact_conductor w`
```

and `ML_H_ML3_SQF` (`FLT/ml_frame_top2.ml`), the same at `p = 3` with 9 allowed to divide
`M` when no inertia group at 3 fixes a nonzero point of order 3
(`ec_no_inertia_fixed_torsion`, `FLT/ecnotions.ml`). In words: a semistable curve with
irreducible `p`-torsion that is residually modular of a level without squares is modular,
unless it is good at `p` with trace 1 or -1 modulo `p` and `p` divides the level. Both
theorems are instances of `ML_MAIN_SQF` and `ML_MAIN3_SQF` (`FLT/ml_frame_top2.ml`), which
hold for every odd prime `p`.

**The route** is that of Wiles and of Taylor and Wiles: the level is lowered to a minimal
one, the Hecke ring of the minimal level is shown to be the ring of the deformations by
patching, and the levels are raised again one prime at a time by the numerical criterion.

1. *The minimal level.* The primes other than `p` at which the `p`-torsion is unramified
   leave the level (`ML_LL_Q`, `FLT/ml_q_llq.ml`: section 8), and the primes outside the
   level at which it is ramified do not occur (`ML_LL_UNR`, `FLT/ml_frame_resrep.ml`). At
   `p`: a curve that is good at `p` is residually modular of a level prime to `p`
   (`ML_ATP_GOOD_LEVEL`, `FLT/ml_frame_atpgood.ml`; here the hypothesis on the trace at
   `p` is used),
   and a level divisible by 9 comes down to one divisible by 3 only, by a devissage of the
   cohomology at the powers of 3 (`ML_ATP_LEVEL3`, `FLT/ml_p_level3_join.ml`).
2. *The three cases at `p`* (`ML_MAIN_SQF`). If the curve is good at `p`, the lifts are flat
   at `p`: `ML_LIFT_GOOD2` (`FLT/ml_frame_lift2.ml`). If it is multiplicative at `p` and
   residually modular of a squarefree level prime to `p`: the flat case first, then one
   step to the ordinary condition at `p`: `ML_LIFT_MULT_OLD2` (`FLT/ml_frame_lift2.ml`). If
   it is multiplicative at `p` and there is no such level, the minimal level is `N0 p` and
   the lifts are strictly ordinary: `ML_LIFT_MULT_NEW2` (`FLT/ml_frame_lift2_new.ml`). In
   each case the Tate module of the curve is a lift of the residual representation of the
   kind in question, and the theorem of step 4 gives a point of a Hecke ring with its
   traces, hence an eigenform with the coefficients of the curve.
3. *The minimal level.* `ML_RT_MIN` (`FLT/ml_rt_min.ml`): the Hecke module is free over the
   Hecke ring, the Hecke ring is a complete intersection, and every lift of the minimal kind
   over a finite local algebra has the traces of a point of the Hecke ring. The proof is the
   patching argument of Taylor and Wiles
   (`PATCHING_DATUM_BIJECTIVE_AND_FREE_OF_SURJECTIVE_FIN`, `FLT/patching.ml`), run on rings
   generated by the traces of lifts in the place of universal deformation rings. Its
   inputs: the number of generators of such a ring at a level with auxiliary primes
   (`TAYLOR_WILES_BLOC_GENERATORS_GW`, `FLT/twcountgw.ml`), from the formula of Greenberg
   and Wiles as an inequality (`GALOIS_GROUP_UNRAMIFIED_OUTSIDE_SELMER_BOUND`,
   `FLT/gsbound.ml`: Tate's global Euler characteristic, local duality, the reciprocity
   law and the end of the sequence of Poitou and Tate, without the duality between the two
   groups of classes that are trivial at every place); the bound for the lifts to the dual
   numbers that are flat at `p` (`FLAT_TANGENT_BOUND_QBAR`, `FLT/unipotentflat.ml`; its
   unipotent case by Fontaine's bound on the ramification and a count,
   `PADIC_UNIPOTENT_FLAT_TANGENT_CLASSES_BOUND_DET`, `FLT/flat_unipotent_count.ml`); and the
   freeness of the Hecke modules over the group rings of the diamond operators at the
   auxiliary levels (`IA_TW_FREE_HYP_DISCHARGE`, `FLT/iatwfreedirect.ml`).
4. *The ladder.* `ML_RT2` (`FLT/ml_rt_top.ml`), with its instances `ML_RT2_FLAT`,
   `ML_RT2_STRICT` and `ML_RT2_ORD` (`FLT/ml_rt_top.ml`): the three properties of step 3 at
   the top level. They go from a level to the next by the numerical criterion (`ML_RT_RUNG`,
   `FLT/ml_rt_rung_common.ml`), for three kinds of steps that differ in one inequality of
   lengths: a prime `q = 1` modulo `p` at which nothing is asked any more
   (`ML_RT_RUNG_INSERT`, `FLT/ml_rt_rung_insert.ml`; level `N q^2`), a prime `t` at which the
   lift keeps a line with unramified quotient (`ML_RT_RUNG_LINE`, `FLT/ml_rt_rung_line.ml`;
   level `N t`), and the passage from flat to ordinary at `p` (`ML_RT_RUNG_P`,
   `FLT/ml_rt_rung_atp.ml`). On the Hecke side the steps rest on Ihara's lemma on the
   kernel of the two degeneracy maps (`ML_IHARA_KERNEL_PAIR`, `FLT/ml_a0_ihara.ml`; in
   group form `IHARA_KERNEL_PAIR_CONGRUENCE`, `Library/sl2_congruence_property.ml`).
5. *The conductor.* The eigenform of the point has a squarefree level whose primes are bad
   for the curve (at an inserted prime the Tate module is unipotent on inertia, so the point
   has trace 2 there and comes from the level without the square: `ML_LIFT2_HINGE`,
   `FLT/ml_frame_lift2.ml`), and then its level is the product of the bad primes and its
   coefficients are those of the curve at every good prime: `ML_EXACT_SQF`
   (`FLT/ml_frame_exact.ml`).

The theorems on the Galois representations of eigenforms that the steps read (existence,
flatness at `p`, the line at a prime that divides the level once, the relations at a prime
with a ramified character) are those of section 6.

**The source.** The theorems are due to Wiles (Modular elliptic curves and Fermat's Last
Theorem) and to Taylor and Wiles (Ring-theoretic properties of certain Hecke algebras); the
form with patching that also gives the freeness of the Hecke module is Diamond's. Of the
257 files of modularity lifting, 31 were written against the Lean proof: 27 of the 34
files of patching, of the Taylor-Wiles primes, of the numerical criterion and of the
descent at a prime that is 1 modulo `p` (among them `FLT/patching.ml`, `FLT/numcrit.ml`
and `FLT/twprimes.ml`), and 4 of the 223 other files (the Hecke side, the rings of traces,
the ladder, the files at `p` and at `q`, the files that put the steps together). These
other files hold what is different here:

- the rings are rings of traces of lifts; no universal deformation ring is constructed;
- the count of generators reads an inequality, for which the end of the sequence of Poitou
  and Tate is enough; the duality at the head of that sequence is not used;
- the flat condition at `p` is a statement on Hopf algebras over the `p`-adic integers
  (`flat_galois_module`, `FLT/finflat.ml`: the Galois module is the group of points of a
  finite flat cocommutative Hopf algebra), and its bound in the unipotent case comes from
  the ramification of the points, in the place of Dieudonne modules and Honda systems;
- the ladder has a step with a line at the primes that are not 1 modulo `p`, so that the
  level never gets a square there; with the level without squares of section 4 the theorem
  on the forms whose level is divisible by the square of a prime is not needed;
- Ihara's lemma is proved in group form, by the amalgam structure of the congruence
  subgroups of `SL2(Z[1/q])` and the centrality of the congruence kernel after Mennicke (On
  Ihara's modular group) and Serre (Le probleme des groupes de congruence pour SL2).

**Size.** The files of modularity lifting itself: 257 files of `FLT/` with 402,000 lines
(the Hecke side 102 files and 172,000 lines; the rings of traces and the ladder 60 files and
57,000; patching, the Taylor-Wiles primes and the numerical criterion 34 files and 62,000;
the other 61 files have 112,000 lines).
Under them, shared with section 8 and in part with section 4: Galois representations,
deformation conditions and Galois cohomology (95 files, 248,000 lines), class field theory
(113 files, 290,000) and the Hopf algebras of the flat condition (31 files, 115,000). The
two theorems reach 2.45 million lines in all.

## 6. The Galois representations of the eigenforms of weight 2

The sections 4, 5 and 8 read a small number of statements on the Galois representation of an
eigenform of weight 2: that it exists, and how the decomposition groups act at the primes
of the level and at the residue prime. Classically these come from the Jacobians of the
modular curves and their reductions. This section says what is proved and on which objects.

**The objects.** No scheme occurs. The curve `X_0(n)` over a field `k` is its function
field: the subfield of the field of the Laurent series in `q` over `k` generated by the
constants and the series of `j` at `q^d`, for the divisors `d` of `n`
(`x0_function_field_full`, `FLT/modcurve_x0.ml`; over a field that contains the rationals,
`modular_function_field_bar`, `FLT/jzerohecke.ml`). A point is a place of the function
field. The Jacobian `J_0(n)` is the group of the divisor classes of degree 0 of that field:
`jzero` (`FLT/jzerohecke.ml`), an instance of `curve_pic0` (`FLT/curvedivisor.ml`: the
divisors of degree 0 on the places modulo the principal ones). The Hecke operators are
correspondences of function fields, and the Galois group acts through the coefficients of
the series. `J_1(M)` is `jone` (`FLT/jonehecke.ml`). The reduction of a curve at a prime is
a valuation ring of the function field over a valuation ring of the constants whose residue
field is again a function field (`regular_prolongation`, `FLT/curveprolong.ml`), with a map
from the places of the curve to the places of the residue curve. A finite flat group scheme
is a commutative Hopf algebra, finite and flat over the base ring, with its group of
points: `hopf_algebra` (`Algebra/hopf.ml`) and `flat_galois_module` (`FLT/finflat.ml`).

**What is proved.**

1. *Existence.* `JONE_EIGENFORM_GALOIS_REP` (`FLT/mg_top_g1.ml`): for an eigenform of weight
   2 on `Gamma_1(M)` with character and a complete discrete valuation ring `o1` of residue
   characteristic `p`, there are a finite extension `o2` of `o1` and a continuous
   representation of the Galois group in `GL2(o2)`, unramified outside `M p`, with the
   characteristic polynomial `X^2 - a_l X + chi(l) l` at the Frobenius elements. The proof:
   the `p`-adic Tate module of `J_1(M)`, tensored with the rationals, is free of rank two
   over the Hecke algebra (`RATIONAL_TATE_MODULE_JONE_RANK_TWO_NONTRIVIAL`,
   `FLT/mg_lat_rank.ml`: over the complex numbers `J_1(M)` is a real torus on which the
   Hecke algebra acts by integer matrices, by the theorem of Abel and Jacobi and the period
   lattice); the inertia groups at the primes `l` outside `M p` act trivially on it
   (`REP_TATE_MODULE_JONE_EQ_SELF_OF_MEM_INERTIA_SUBGROUP`, `FLT/mg_red_tate.ml`: the
   reduction is injective on the torsion prime to `l`); and a Frobenius element satisfies
   the quadratic relation with `T_l` (`FROBENIUS_QUADRATIC_TATE_MODULE_JONE_OF_HECKE_REDUCTION`,
   `FLT/mg_red_frobquad.ml`, from the congruence relation of Eichler and Shimura in
   characteristic `l`). For a newform on `Gamma_0(M)` the representation is taken over the
   ring of the coefficients itself, with a lattice in a power of the Tate module of
   `J_0(M)`: `MG_EIGENPLANE_REP` (`FLT/mg_eigenplane_rep.ml`).
2. *A prime `p` outside the level.* `MG_PA_FLAT` (`FLT/mg_pa_flat.ml`): a representation
   over a complete discrete valuation ring with the traces of a point of the Hecke algebra
   of level `N` and absolutely irreducible residual representation is flat at `p` when `p`
   does not divide `N`. Behind it: the group `J_0(N)[l^n]`, for a prime `l` not dividing
   `N`, is the group of points of a finite flat Hopf algebra over the integers localized at
   `l`, compatibly with the Galois group (`MG_ACL_SA_FLAT_MODEL`, `FLT/mg_acl_joins.ml`).
   The Hopf algebra is built as a ring of functions on the torsion points, from the fibres
   of the reduction map (`JZERO_TORSION_ORDER_INERTIA`, `FLT/mg_acl_order.ml`); it is not
   the kernel of multiplication on a model of the Jacobian. `MG_PA_G4` (`FLT/mg_pa_g4.ml`):
   if the decomposition group at `p` keeps a line with unramified quotient, the Frobenius
   elements act on the quotient by a root of `X^2 - a_p X + p`; no hypothesis that the
   coefficient is a unit.
3. *A prime `q` that divides the level once, other than the residue prime.*
   `MG_G5_ORDQ_SELF` (`FLT/mg_g5_ordq.ml`): the representation of a newform is ramified at
   `q` and has a line that the decomposition group keeps and the inertia group fixes, which
   holds the displacements `s x - x` under inertia, with a Frobenius element acting by
   `e q` on it and by `e` modulo it, `e = 1` or `-1` the coefficient at `q`. The geometry
   behind it is the reduction of `X_0(N q)` at `q` with two components that cross at the
   supersingular points. Here it is a covering of the places of the function field
   (`curve_two_component_covering`, `FLT/mg_cover_defs.ml`): two valuation rings with the
   same residue curve and, for each crossing, an annulus of places between them. The
   classes with a representative away from the annuli specialize onto the class group of
   the residue curve with the crossing places glued in pairs (`curve_glued_pic0`,
   `FLT/curvegluedpic0.ml`; `CURVE_COVER_SP_EPIMORPHISM`, `FLT/mg_cover_onto.ml`). The
   structure that the consumers read (the nodes, the map to the characters of the component
   group, the specialization to the glued class group, with the action of a Frobenius
   element) is `jzero_semistable_specialization` (`FLT/toricdichotomy.ml`); its instance at
   `X_0(N q)` is `X0NQ_SS_INST` (`FLT/mg_x0inst_ssfrob.ml`), and the line is
   `MG_G5_TORIC_LINE` (`FLT/mg_g5_toric.ml`).
4. *The residue prime `p` dividing the level once.* `MG_G3_ODD_SELF`
   (`FLT/mg_ip_g3line.ml`): for an odd prime `p` that divides the level of a newform once,
   the representation has a line that the decomposition group at `p` keeps, with the
   inertia group trivial on the quotient and the Frobenius elements acting there by the
   coefficient at `p`, which is 1 or -1. The proof works on the torsion of `J_0(N p)` at a
   place over `p` with the same covering by two components: the finite part (the classes
   with a good representative) and the toric part (the classes of the finite part
   orthogonal to it for the Weil pairing), defined on the torsion points themselves
   (`MG_IP_P1`, `FLT/mg_ip_cover.ml`; `MG_IP_P3`, `FLT/mg_ip_dual.ml`; `MG_IP_P4`,
   `FLT/mg_ip_dual_up.ml`; `MG_IP_P8`, `FLT/mg_ip_count.ml`). No model of the Jacobian over
   the `p`-adic integers is used.
5. *A prime `q` that divides the level once, with a character ramified at `q`.* `ML_G6`
   (`FLT/mg_g6.ml`): the representation of an eigenform on `Gamma_1(M)` satisfies two
   relations between an element of the inertia group at `q`, a Frobenius element and the
   values of the character; this is what the auxiliary primes of Taylor and Wiles need.
   Behind it are two facts on the Tate module of `J_1(M)` (`G6_I_A` and `G6_I_B`,
   `FLT/mg_g6_end.ml`): in the part on which the diamond operators at `q` have no
   invariants, the classes fixed by inertia at `q` have at least half the rank, and a
   Frobenius element composed with `T_q` is multiplication by `q` on them. They are proved
   with one component of the reduction of `X_1(M)` at `q`, an Igusa curve, and a lifting
   theorem for line bundles of finite order on a model given by two subrings of the
   function field (`LIFT_BUNDLE_CORE`, `FLT/mg_lift_bundle3.ml`); the other half of the
   count is linear algebra over the Hecke algebra (`JONE_FIXED_HALF_LE`,
   `FLT/mg_jone_fixed_half.ml`).

**The source.** The statements are the classical ones on the representations attached to
eigenforms of weight 2 (Eichler and Shimura; at the primes of the level, the reduction of
the modular curves after Deligne and Rapoport). The definitions of the objects are those of
the Lean proof: its `JZero` is the class group of degree 0 of the same function field in
Laurent series, and its `JZeroSemistableSpecialization` and `JZeroNeronAtPDataCore` are the
structures behind `jzero_semistable_specialization` and the three parts of item 4
(`DIFFERENCES.md`, section 3, has the Lean files). The proofs divide, by the count of the
files that were written against the Lean proof:

- existence: 54 of 104 files; the rank two is this proof's own (the period lattice);
- the reduction at a good prime follows Deuring's theory of the reduction of a function
  field (`GOOD_REDUCTION_PLACE_MAP`, `FLT/curvegoodplace.ml`), applied to `X_0(N)` in
  `X0N_GOOD_REDUCTION_SETTING` (`FLT/mg_x0n_reduction.ml`);
- `p` outside the level: 3 of 24 files; `q` once in the level: 102 of 334 (of the 63 files
  on the theory of the coverings, 1 is counted); `p` once in the level: 3 of 42; the
  ramified character: 29 of 151;
- under them: curves 117 of 136 files, modular curves 290 of 310, modular forms and Hecke
  algebras 169 of 263.

**Size.** 659 files of `FLT/` with 516,000 lines: existence (104 files, 77,000 lines), `p`
outside the level (24 files, 33,000), `q` once in the level with the theory of the coverings
(334 files, 255,000), `p` once in the level (42 files, 32,000), the ramified character (151
files, 116,000), and four files that these parts share (4,000 lines). Under them: curves as
function fields with their class groups (136 files,
214,000 lines), the modular curves (310 files, 204,000), modular forms, Hecke algebras and
the cohomology of the modular groups (263 files, 191,000), and elliptic curves with the Tate
curve (109 files, 233,000, most of them the library `Elliptic/`). The larger part of these
lines is reached by all of the sections 4, 5, 7 and 8.

## 7. The irreducibility of the `p`-torsion of the Frey curve

**What is proved.** For a Frey package and `k` an algebraic closure of the rationals the
Galois representation on the `p`-torsion of the Frey curve is irreducible:
`MAZUR_FREY_SMALL` (`FLT/mazur_frey_small.ml`) for `p <= 13`, and for `13 < p`

```hol
(* MAZUR_FREY_LARGE_OF_STEP_THREE *)
`!(k:A ring) a b c p.
       qbar_setting k /\ frey_package(a,b,c,p) /\ 13 < p
       ==> ec_mod_rep_irreducible k (frey_curve_int(a,b,c,p)) p`
```

(`FLT/mg_mazur_of_step_three.ml`; the top file reads its instance at the type of its
field, `MAZUR_FREY_OF_STEP_THREE`, `FLT/mg_mazur_of_step_three.ml`). This is not Mazur's
theorem on the rational isogenies of prime degree: it is the statement for the Frey curve
alone.

**The route.**

- *The primes up to 13.* There is no Frey package with `p = 5, 7, 11, 13`, because Fermat's
  Last Theorem holds for these exponents by Kummer's theorem: `FLT_5`, `FLT_7`, `FLT_11`,
  `FLT_13` (`FLT/flt_regular.ml`), with the rings of integers of the four cyclotomic fields
  principal (`CYCLOTOMIC_FIELD_PID_5` to `CYCLOTOMIC_FIELD_PID_13`,
  `FLT/cyclotomic_class.ml`: the Hermite bound, and for each prime below it an element of
  that norm, checked by computation in the proof).
- *The primes from 17 on.* If the representation were reducible, there would be a line
  stable under the Galois group with trivial action on the quotient
  (`FREY_REDUCIBLE_HAS_COFIXED_LINE`, `FLT/freycofix.ml`). The quotient of the curve by the
  line has an integral model with a rational point `Q` of order `p`
  (`EC_QUOTIENT_DATUM_PRIME_J`, `FLT/mg_ec_quotient_datum_j.ml`). It is multiplicative at 2
  and at 3 (3 divides `a b c`: `FREY_COFIXED_THREE_DIVIDES`, `FLT/mg_frey_cofixed_zc.ml`),
  and `Q` lies off the zero component there
  (`EC_ZERO_COMPONENT_RATIONAL_TORSION_BOUND`, `FLT/mg_frey_cofixed_zc.ml`). By the third
  step of Mazur's argument, `ST3_STEP_THREE` (`FLT/mg_step_three.ml`), `Q` then lies off the
  zero component at every multiplicative prime other than `p`. So the quotient curve is
  again of the shape of a Frey curve, with three coprime numbers that add up to 0 and are,
  up to powers of `p` and of 2, the `p^2`-th powers of `a`, `b` and `c`
  (`FREY_COFIXED_QUOTIENT_TRIPLE`, `FLT/mg_frey_cofixed_triple.ml`); which of them `p` can
  divide is settled at a place over `p` (`FREY_LABEL_P`, `FLT/mg_frey_label_p.ml`), and an
  elementary argument on sizes excludes such a triple (`FREY_TRIPLE_ENDGAME`,
  `FLT/mg_frey_cofixed_endgame.ml`).
- *The third step.* `ST3_STEP_THREE`: let `W` be an integral model with a rational point
  `Q` of prime order `p` other than 2, 3, 5, 7, 13; if `W` is multiplicative at 2 and 3 and
  `Q` is off the zero component there, then `Q` is off the zero component at every
  multiplicative prime `l` other than `p`. The pair `(W,Q)` is a rational place `x` of
  `X_0(p)`, and its classes against the two cusps are rational classes of `J_0(p)`; `c` is
  the class of the difference of the cusps and `q` a prime dividing its order. The two
  inputs: the rational classes of `J_0(p)` fall into boundedly many classes modulo the
  `q^m`-th multiples, up to the part of the Hecke algebra away from the Eisenstein ideal
  (`ST3_BQ_COVERING`, `FLT/mg_step_three_bridge.ml`, from `MG_EISENSTEIN_BOUND_JOIN`,
  `FLT/mg_eisenstein_bound_join.ml`); and the kernels of the specialization at a place over
  2 or 3 and at a place over `l` have no `q`-power torsion and are `q`-divisible. If `Q`
  were in the zero component at `l`, the two kernels would hold the classes of `x` against
  the one and against the other cusp, and `TWO_KERNELS_PRIME_TO_ORDER`
  (`FLT/mg_bounded_quotients.ml`) would make the order of `c` prime to `q`.
- *The bound.* `MG_EISENSTEIN_BOUND_JOIN` is a count in Galois cohomology of pairs of a
  cocycle with values in the `q^m`-torsion of `J_0(p)` and a point, with conditions at the
  inertia groups (`JZERO_CYCLOTOMIC_CHAIN_COUNT`, `FLT/mg_eisenstein_count.ml`). It rests on
  the flat model of the torsion of section 6 (`MG_ACL_SA_FLAT_MODEL`), on the flatness of
  the extension of the torsion by a rational class (`JZERO_KUMMER_FLAT_GALOIS_MODULE`,
  `FLT/mg_acl_kummer.ml`) and on the triviality of the inertia groups away from `p` and `q`
  on the classes of `q`-power order (`X0_DOOR_UNRAMIFIED`, `FLT/mg_x0door_end.ml`).

**The source.** The irreducibility is a case of Mazur's theorem on rational isogenies of
prime degree, and the argument on `X_0(p)` with the cuspidal class and the Eisenstein ideal
is Mazur's. Two statements are those of the Lean proof: `FREY_REDUCIBLE_HAS_COFIXED_LINE`
(its theorem `FreyPackage.frey_reducible_hasCofixedLine`) and `ST3_STEP_THREE` (its theorem
`WeierstrassCurve.mazurStepThree_not_inZeroComponentAt`). The proofs of the third step, of
the labelling at `p` and of the end-game are this proof's own, and the route is shorter
than the classical one in three ways: it needs boundedly many classes modulo `q^m` for one
prime `q`, not the finiteness of the rational points of the Eisenstein quotient, so no
theorem of Mordell and Weil and no height on rational points; the third step is used once,
with an elementary end-game; and the bound is a count in Galois cohomology on the torsion
points, with the Hopf algebras of section 6, in the place of the Neron model and of flat
cohomology. Of the 80 files of this block, 8 were written against the Lean proof.

**Size.** 80 files of `FLT/` with 52,000 lines belong to this block alone (among them the
15 files `mg_frey_*.ml` on the Frey curve and its quotient and the 15 files
`mg_eisenstein_*.ml` on the bound); the theorem for `13 < p` reaches 1.17 million lines,
most of them the curves, the modular curves and the reductions of section 6.

## 8. Level lowering

**What is proved.**

```hol
(* MG_H_RIBET *)
`!(k:(real#num)ring) a b c p N.
     qbar_setting k /\ frey_package(a,b,c,p) /\
     ec_mod_rep_irreducible k (frey_curve_int(a,b,c,p)) p /\
     frey_conductor_level (a,b,c,p) N /\
     frey_modular_rep_of_level (a,b,c,p) N
     ==> ?f. cusp_form 2 (congruence_subgroup_0 2) f /\
             ~(!z. z IN upper_halfplane ==> f z = Cx(&0))`
```

(`FLT/mg_ribet_join.ml`): if the `p`-torsion of the Frey curve is irreducible and residually
modular of a squarefree level `N` whose primes divide `a b c` (`frey_conductor_level`,
`FLT/ecnotions.ml`; `frey_modular_rep_of_level`, `FLT/mfnotions.ml`), there is a nonzero
cusp form of weight 2 on `Gamma_0(2)`. This is Ribet's theorem for the Frey curve, as a
congruence of traces; not level lowering for a general representation.

**The route.** The primes of the level are removed one at a time.

1. *A prime `q` other than 2 and `p`.* The `p`-torsion is unramified at `q` (section 2), and
   `ML_LL_Q` (`FLT/ml_q_llq.ml`) takes `q` out of a squarefree level, for any semistable
   curve with irreducible `p`-torsion. It has two cases.
   - *Mazur's principle*, `MG_G8` (`FLT/mg_g8_close.ml`): the level `M` goes down to `M / q`
     unless `q = 1` modulo `p` and a Frobenius element at `q` acts on the `p`-torsion as a
     scalar. The proof realizes the `p`-torsion inside the torsion of `J_0(M)` at a maximal
     ideal of the Hecke algebra (`MG_RB_REAL`, `FLT/mg_rb_real.ml`) and uses the toric part
     of `J_0(N q)` at `q` (`MG_TORIC`, `FLT/mg_g8_close.ml`, from the reduction with two
     components of section 6): a class fixed by inertia lies in the toric part, where a
     Frobenius element acts by `q T_q`, or comes from the level `N` (and then
     `MG_RB_BACK`, `FLT/mg_rb_back.ml`, returns to the residual modularity of level `N`).
   - *The remaining case*, `ML_IA_CURVE` (`FLT/ml_q_llq.ml`): when every prime of the level
     at which the `p`-torsion is unramified is 1 modulo `p` with a scalar Frobenius element,
     the level goes down by a patching argument of Taylor and Wiles with a local condition
     at these primes that is not smooth (`ML_IA_CURVE_FLAT` and `ML_IA_CURVE_STRICT`,
     `FLT/ml_q_iacurve.ml`; the patching argument is `ML_IA_HEAD`, `FLT/ml_q_iahead.ml`).
     The descent of `ML_LL_Q` first removes by Mazur's principle the primes that are not of
     this kind.
2. *The prime `p`.* After step 1 the level divides `2 p`. If `p` divides it, then `p`
   divides `a b c`, and the step at `p` applies: `MG_SPF` (`FLT/mg_g8_close.ml`), from
   `MG_NOT_RM_2P` (`FLT/mg_g8_close.ml`): a semistable model whose discriminant has an
   exponent divisible by `p` at `p`, with irreducible `p`-torsion, is not residually modular
   of the level `2 p`. The `p`-torsion of such a curve is a flat Galois module at `p`
   (`MG_EC_FLAT_QBAR`, `FLT/mg_ribet_stepp.ml`), so inside the torsion of `J_0(2 p)` it lies
   in the part of the classes that differ from a class fixed by inertia by a good class
   (`MG_IP_P11`, `FLT/mg_ip_rayk.ml`) and, the maximal ideal not being Eisenstein, in the
   finite part. An inertia element that squares the `p`-th roots of unity squares the toric
   part but not every point of the `p`-torsion (`MG_STEPP_ENGINE`,
   `FLT/mg_ribet_stepp.ml`). And at the level `2 p` the finite part of the `p`-torsion lies
   in the toric part (`MG_IP_P10`, `FLT/mg_ip_fintoric.ml`), because `X_0(2)` has genus 0
   over the residue field. The three parts with their laws are collected in `MG_IP_CORE2`
   (`FLT/mg_ip_core2.ml`).
3. *The level 2.* An eigenform of level 1 or 2 is a nonzero cusp form on `Gamma_0(2)`
   (`GAMMA0_NORMALIZED_EIGENFORM_NONZERO`, `FLT/mf_heckealgeigen.ml`).

**The source.** The theorem is Ribet's (level lowering for the representations of the Frey
curve), with Mazur's principle as its first case. The frame and the steps 2 and 3 follow
the Lean proof (its theorems `FreyPackage.level_lowering_to_two_of_conductorLevel` and
`FreyPackage.level_lowering_at_p_of_conductorLevel`). Two things are different:

- at a prime `q = 1` modulo `p` the printed proofs and the Lean proof pass to a Shimura
  curve (Ribet; in the Lean proof the uniformization of Cerednik and Drinfeld). Here that
  case is divided once more: Mazur's principle, read with its exact conclusion, leaves only
  the primes with a scalar Frobenius element, and for those the argument of Taylor known as
  Ihara avoidance lowers the level on the modular curves themselves (after the exposition
  of Gee, Modularity lifting theorems). No Shimura curve and no theorem of Cerednik and
  Drinfeld occur in the proof, and level lowering reaches no quaternion algebra;
- the facts on `J_0(N q)` at `q` and on `J_0(2 p)` at `p` are those of section 6, stated
  on the torsion points and proved on the covering of the function field with two
  components; the Neron model of the Jacobian does not occur.

Of the 32 files of level lowering, 6 were written against the Lean proof.

**Size.** 32 files of `FLT/` with 30,000 lines are level lowering alone (the step at `p`,
the realization and the ways back, Mazur's principle, the files that put them together).
The descent at `q` shares with section 5 the files of the patching argument and of the
primes `q` (17 files, 48,000 lines) and with section 6 the two reductions. The theorem
reaches 2.20 million lines in all.

## 9. No cusp forms of weight 2 on `Gamma_0(2)`

**What is proved.**

```hol
(* S2_GAMMA0_2 *)
`!f. cusp_form 2 (congruence_subgroup_0 2) f ==> !z. z IN upper_halfplane
 ==> f z = Cx(&0)`
```

(`FLT/mf_gamma0.ml`).

**The route.** The Sturm bound for `Gamma_0(N)`, `STURM_GAMMA0` (`FLT/mf_gamma0.ml`): a
modular form of weight `k` on `Gamma_0(N)` whose coefficients vanish up to the index of the
group times `k / 12` is zero. The product of the translates of the form over the cosets of
`Gamma_0(N)` is a modular form of level one whose weight is the index times `k`; it vanishes
at infinity to the order of the form at least, so the bound for level one makes it zero, and
a product of holomorphic functions on the upper half-plane is zero only if a factor is. For
`N = 2` the index is 3 (`GAMMA0_INDEX_PRIME`, `FLT/mf_group.ml`) and `3 * 2 < 12`, so the
vanishing of the constant coefficient of a cusp form is enough
(`CUSP_FORM_GAMMA0_STURM_SMALL`, `FLT/mf_gamma0.ml`).

**The source.** The classical argument by the bound of Sturm, in this project's own
development of modular forms. The Lean proof has the same statement
(`ModularForm.S2_Gamma0_2_eq_zero`), proved from the modular forms of its library.

**Size.** `FLT/mf_gamma0.ml` (672 lines) on five files of `FLT/` on the modular group and
the forms of level one; the theorem reaches 6 files of `FLT/` with 1,995 lines of
definitions and proofs, beside the analysis of HOL Light's library.

## 10. The sizes

**The files that the top file loads**, by part. For the files of `FLT/` the lines are those
of the files as they stand in this repository, where each file holds only what the top
theorem depends on; the files of the other directories are whole. The parts follow the
names of the files (`LAYOUT.md` has the groups); a file that several sections read is counted
in the part that it belongs to by its subject.

| part | files | lines |
|---|---:|---:|
| The reduction, the Frey curve, the switch, the regular primes (sections 1 to 3) | 31 | 44,802 |
| Langlands and Tunnell: the six steps (section 4) | 279 | 720,524 |
| Analysis on the adeles and automorphic forms (under section 4) | 157 | 316,506 |
| Modularity lifting (section 5) | 257 | 401,838 |
| Galois representations, deformation conditions, Galois cohomology | 95 | 248,081 |
| Class field theory, local fields, ideles | 113 | 290,272 |
| Hopf algebras and the flat condition | 31 | 114,925 |
| The Galois representations of eigenforms (section 6) | 659 | 516,482 |
| Curves as function fields and their class groups | 136 | 213,720 |
| Modular curves | 310 | 203,873 |
| Modular forms, Hecke algebras, cohomology of the modular groups | 263 | 190,998 |
| Elliptic curves and the Tate curve | 151 | 314,799 |
| The irreducibility of the p-torsion (section 7) | 80 | 52,006 |
| Level lowering (section 8) | 32 | 30,256 |
| Commutative algebra and general lemmas | 92 | 61,407 |
| Files that only set the state of the parser | 28 | 5,749 |
| Library files of this repository (algebra, number theory, analysis, forms) | 120 | 330,976 |
| HOL Light's library | 180 | 627,277 |
| all | 3,014 | 4,684,491 |

**What the top theorem reaches.** `FERMAT_LAST_THEOREM` depends, through the names in the
proofs and the constants in the statements, on 3.71 million lines of definitions and proofs
outside the core of HOL Light. The four large theorems under it are `ML_H_LT_SQF_JOIN`
(`FLT/ml_q_rmtype.ml`, section 4), `ML_H_ML3_SQF` with `ML_H_ML_SQF`
(`FLT/ml_frame_top2.ml`, section 5), `MAZUR_FREY_OF_STEP_THREE`
(`FLT/mg_mazur_of_step_three.ml`, section 7) and `MG_H_RIBET` (`FLT/mg_ribet_join.ml`,
section 8). The lines by the theorems that reach them:

| reached by | lines |
|---|---:|
| Langlands and Tunnell only | 1,093,125 |
| all four | 907,499 |
| modularity lifting and level lowering | 744,843 |
| Langlands and Tunnell, modularity lifting and level lowering | 327,680 |
| modularity lifting only | 275,525 |
| modularity lifting, irreducibility and level lowering | 176,650 |
| irreducibility only | 78,122 |
| level lowering only | 37,846 |
| other combinations of the four | 26,824 |
| none of the four (sections 1 to 3 and 9, the exponents up to 13) | 43,461 |
| all | 3,711,575 |

So level lowering has little text of its own: it stands on the theorems of modularity
lifting (the descent at `q`) and on the geometry of section 6. What all four share is that
geometry and the libraries.

**What is counted.** The first table counts the lines of the files, comments and blank
lines included. The second counts the lines of the phrases (definitions and proofs) that a
theorem reaches, without the comments between the phrases.
