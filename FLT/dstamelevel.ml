(* ========================================================================= *)
(* The Deligne-Serre Euler factors and tame level for the lift of a residual *)
(* GL2(F3) representation: for a weight-one newform g of level M with        *)
(* character eps whose Frobenius traces and determinants agree with the      *)
(* complex lift r = iota o psi o rho of rho away from N0, r is unramified at *)
(* every prime p not dividing M with the Euler factor of g there, and at     *)
(* every prime l with inertia image of order prime to l the l-part of M is 2 *)
(* minus the dimension of the inertia invariants of r, with a_l(g) the trace *)
(* of a Frobenius on them (DS_EULER_FACTOR_TAME_LEVEL_LIFT48).               *)
(*                                                                           *)
(* Proof: a twist by a nonprincipal Dirichlet character eta of an odd prime  *)
(* level q with trivial inertia (DIRICHLET_CHARACTER_NONPRINCIPAL_EXISTS,    *)
(* RESIDUAL_LIFT_UNRAMIFIED_PRIME_EXISTS) gives a pair of L-series with a    *)
(* functional equation on both sides (DS_EQ_OF_EULER_PRODUCT_FE_RAT_LEVEL    *)
(* of FLT/dseulerfe.ml for the form, RESIDUAL_GL2_F3_TWISTED_ARTIN_          *)
(* LSERIES_FE of FLT/artinltwist.ml for the Galois side); comparing the      *)
(* Euler factors prime by prime (DS_TWIST_TRANSFER_AT_PRIME, with            *)
(* ARTIN_EULER_FACTOR_DEGREE and ARTIN_EULER_FACTOR_UNIT_ROOTS) gives the    *)
(* three clauses. Every general step is a top-level theorem.                 *)
(* ========================================================================= *)

needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complexes.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Library/matroids.ml";;
needs "Library/permutations.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/integer.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/primitive.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Probability/measure.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/minkowski_theory.ml";;
needs "Library/dickson.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/complex_conjugation.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/product_formula.ml";;
needs "Algebra/integral.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/sunits.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/regulator.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/hermite.ml";;
needs "ANT/different.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/power_basis_extension.ml";;
needs "ANT/integral_primes.ml";;
needs "Library/rational_field.ml";;
needs "Library/sl2z.ml";;
needs "ANT/different_exponent.ml";;
needs "FLT/mf_nebentypus.ml";;
needs "FLT/mf_sixsq.ml";;
needs "FLT/mf_newform_level.ml";;
needs "FLT/mf_newform_late.ml";;
needs "FLT/mf_w1cards.ml";;
needs "FLT/galrep.ml";;
needs "FLT/artincoeff.ml";;
needs "FLT/dseulerfe.ml";;
needs "FLT/dsgalimage.ml";;
needs "FLT/ltcond.ml";;
needs "FLT/artinltwist.ml";;

let dstamelevel_saved_interface = !the_interface;;
prioritize_real();;
prioritize_num();;

let CUSP_FORM_CHAR_OF_GAMMA0_TRANSFORM = prove
 (`!(M:num) (eps:num->complex) (g:complex->complex).
     cusp_form 1 (congruence_subgroup_1 M) g /\
     (!A z. A IN congruence_subgroup_0 M /\ z IN upper_halfplane
            ==> g(fractional_linear A z) =
                eps (num_of_int ((A$2$2) rem &M)) *
                    (automorphy_factor A z * g z))
     ==> cusp_form_char 1 M eps g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CUSP_FORM_ALT; CUSP_FORM_CHAR_MULT; cusp_form_mult] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
  REWRITE_TAC[SLASH_APPLY; COMPLEX_POW_1] THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `~(automorphy_factor A z = Cx(&0))` MP_TAC THENL
   [MATCH_MP_TAC JFAC_NONZERO_UHP THEN ASM_MESON_TAC[GAMMA0_DET_POS];
    CONV_TAC COMPLEX_FIELD]);;

let CONJFORM_EQ_OF_QCOEFF_CNJ = prove
 (`!(M:num) (g:complex->complex) (g':complex->complex).
     cusp_form 1 (congruence_subgroup_1 M) g /\
         cusp_form 1 (congruence_subgroup_1 M) g' /\
     (!n. qcoefficient (&1) g' n = cnj(qcoefficient (&1) g n))
     ==> !z. z IN upper_halfplane ==> g' z = conjform g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `qexp1 g /\ qexp1 g'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`1`; `congruence_subgroup_1 M`] THEN
    ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION;
                 CUSP_FORM_IMP_MODULAR_FORM];
    ALL_TAC] THEN
  MP_TAC(SPEC `g:complex->complex` QEXP1_CONJFORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`\n. cnj(qcoefficient (&1) (g:complex->complex) n) * nome (&1) z pow n`;
    `from 0`] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `qexp1 g'` THEN REWRITE_TAC[qexp1] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_SIMP_TAC[];
    UNDISCH_TAC `qexp1 (conjform g)` THEN REWRITE_TAC[qexp1] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_SIMP_TAC[]]);;

let WFRICKE_EQ_SCALAR_CONJFORM = prove
 (`!(M:num) (g:complex->complex) (g':complex->complex) (c:complex).
     ~(M = 0) /\
     (!z. z IN upper_halfplane ==> g' z = conjform g z) /\
     (!z z'. z IN upper_halfplane /\ z' IN upper_halfplane /\
      z' * (Cx(&M) * z) = --Cx(&1)
             ==> g z' = c * z * g' z)
     ==> !z. z IN upper_halfplane
             ==> fricke_involution M (&1) g z =
                 (c * inv(Cx(sqrt(&M)))) * conjform g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[FRICKE_INVOLUTION_NUM; SLASH_FRICKE; COMPLEX_POW_1] THEN
  SUBGOAL_THEN `~(Cx(&M) * z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_OF_NUM_EQ;
                 UPPER_HALFPLANE_NONZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `--inv(Cx(&M) * z) IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC UHP_NEG_INV THEN MATCH_MP_TAC UHP_CMUL_NUM THEN
    ASM_SIMP_TAC[LE_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`z:complex`; `--inv(Cx(&M) * z)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(Cx(&M) * z = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPEC `M:num` SQRT_NUM_SQUARE) THEN
  SUBGOAL_THEN `~(Cx(sqrt(&M)) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; SQRT_EQ_0; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  UNDISCH_TAC `~(Cx(&M) * z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let QCOEFF_UHP_CMUL_QEXP1 = prove
 (`!(ff:complex->complex) (hh:complex->complex) (w0:complex).
     qexp1 hh /\ (!z. z IN upper_halfplane ==> ff z = w0 * hh z)
     ==> qcoefficient (&1) ff = \n. w0 * qcoefficient (&1) hh n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qexp1] THEN STRIP_TAC THEN
  MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01] THEN BETA_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[]);;

let WFRICKE_TWIST_EQ_SCALAR_CONJFORM = prove
 (`!(M:num) (eps:num->complex) (g:complex->complex) (c:complex) (r:num)
    (chr:num->complex).
     ~(M = 0) /\ ~(r = 0) /\ coprime(M,r) /\ dirichlet_character M eps /\
     primchar r chr /\ cusp_form_char 1 M eps g /\
     (!z. z IN upper_halfplane
      ==> fricke_involution M (&1) g z = c * conjform g z)
     ==> !z. z IN upper_halfplane
             ==> fricke_involution (M * r EXP 2) (&1) (twist r chr g) z =
                 ((eps r * chr M * gsum r chr 1 pow 2 / Cx(&r)) * c) *
                 conjform (twist r chr g) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `qexp1 (g:complex->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_CHAR THEN
    MAP_EVERY EXISTS_TAC [`1`; `M:num`; `eps:num->complex`] THEN
    ASM_SIMP_TAC[CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `r:num`; `eps:num->complex`; `chr:num->complex`;
                 `1`; `g:complex->complex`; `z:complex`] TWIST_WFRICKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `twist r (\n. cnj(chr n)) (fricke_involution M (&1) g) z =
    c * conjform (twist r chr g) z`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `twist r (\n. cnj(chr n)) (\w. c * conjform g w) (z:complex)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TWIST_UHP_EQ THEN ASM_SIMP_TAC[];
      REWRITE_TAC[TWIST_CMUL; ETA_AX] THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[TWIST_CONJFORM]];
    CONV_TAC COMPLEX_RING]);;

let TWIST_ROOT_NUMBER_NONZERO = prove
 (`!(M:num) (eps:num->complex) (c:complex) (r:num) (chr:num->complex).
     ~(M = 0) /\ ~(r = 0) /\ coprime(M,r) /\ dirichlet_character M eps /\
     primchar r chr /\ ~(c = Cx(&0))
     ==> ~((eps r * chr M * gsum r chr 1 pow 2 / Cx(&r)) * c = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `dirichlet_character r (chr:num->complex)` ASSUME_TAC THENL
   [ASM_MESON_TAC[primchar]; ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`; `chr:num->complex`] GSUM_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_ENTIRE; complex_div; COMPLEX_INV_EQ_0;
              COMPLEX_POW_EQ_0; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0; COPRIME_SYM];
    ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0];
    DISCH_THEN(fun th ->
      UNDISCH_TAC `gsum r chr 1 * cnj(gsum r chr 1) = Cx(&r)` THEN
      REWRITE_TAC[th]) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; CX_INJ; REAL_OF_NUM_EQ] THEN
    ASM_ARITH_TAC]);;

let TWIST_FRICKE_LSERIES_SUMS = prove
 (`!(M:num) (eps:num->complex) (g:complex->complex) (c:complex) (r:num)
    (chr:num->complex) (s:complex).
     ~(M = 0) /\ ~(r = 0) /\ coprime(M,r) /\ dirichlet_character M eps /\
     primchar r chr /\ cusp_form_char 1 M eps g /\
     (!z. z IN upper_halfplane
      ==> fricke_involution M (&1) g z = c * conjform g z) /\
     ~((eps r * chr M * gsum r chr 1 pow 2 / Cx(&r)) * c = Cx(&0)) /\
     &1 / &2 + &1 < Re s
     ==> ((\n. cnj(chr n * qcoefficient (&1) g n) / Cx(&n) cpow s) sums
          (inv((eps r * chr M * gsum r chr 1 pow 2 / Cx(&r)) * c) *
           lseries (fricke_involution (M * r EXP 2) (&1) (twist r chr g)) s))
               (from 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `qexp1 (g:complex->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_CHAR THEN
    MAP_EVERY EXISTS_TAC [`1`; `M:num`; `eps:num->complex`] THEN
    ASM_SIMP_TAC[CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `dirichlet_character r (chr:num->complex)` ASSUME_TAC THENL
   [ASM_SMT_TAC[primchar]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(M * r EXP 2 = 0) /\
    dirichlet_character (M * r EXP 2) (\n. eps n * chr n pow 2) /\
    cusp_form_char 1 (M * r EXP 2) (\n. eps n * chr n pow 2)
      (twist r chr g)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MULT_EQ_0; EXP_EQ_0; DIRICHLET_CHARACTER_TWIST;
                 CUSP_FORM_CHAR_TWIST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M * r EXP 2`; `\n. (eps:num->complex) n * chr n pow 2`;
                 `twist r chr (g:complex->complex)`]
         WEIGHT_ONE_FUNCTIONAL_EQUATION_FRICKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`r:num`; `chr:num->complex`; `g:complex->complex`]
         QEXP1_TWIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `twist r chr (g:complex->complex)` QEXP1_CONJFORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `w0 = (eps r * chr M * gsum r chr 1 pow 2 / Cx(&r)) * (c:complex)` THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (fricke_involution (M * r EXP 2) (&1) (twist r chr g)) =
    \n. w0 * qcoefficient (&1) (conjform (twist r chr g)) n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFF_UHP_CMUL_QEXP1 THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "w0" THEN MATCH_MP_TAC WFRICKE_TWIST_EQ_SCALAR_CONJFORM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M * r EXP 2`; `1`;
                 `\n. cnj((\n. (eps:num->complex) n * chr n pow 2) n)`;
                 `fricke_involution (M * r EXP 2) (&1)
                     (twist r chr (g:complex->complex))`;
                 `s:complex`] LSERIES_SUMS_CHAR) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CNJ] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(w0:complex)` o MATCH_MP SERIES_COMPLEX_LMUL)
    THEN
  MATCH_MP_TAC(MESON[] `(f:num->complex) = f' ==> (f sums l) k ==> (f' sums l)
    k`) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  UNDISCH_TAC `~(w0:complex = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let TWIST_LSERIES_FUNCTIONAL_EQUATION = prove
 (`!(M:num) (eps:num->complex) (g:complex->complex) (c:complex) (r:num)
    (chr:num->complex).
     ~(M = 0) /\ ~(r = 0) /\ coprime(M,r) /\ dirichlet_character M eps /\
     primchar r chr /\ cusp_form_char 1 M eps g /\ ~(c = Cx(&0)) /\
     (!z. z IN upper_halfplane
      ==> fricke_involution M (&1) g z = c * conjform g z)
     ==> ?L L' w.
           ~(w = Cx(&0)) /\
           L holomorphic_on (:complex) /\ L' holomorphic_on (:complex) /\
           (!s. &1 / &2 + &1 < Re s
                ==> L s =
                    cgamma s / Cx(&2 * pi / sqrt(&(M * r EXP 2))) cpow s *
                    infsum (from 1)
                      (\n. (chr n * qcoefficient (&1) g n) / Cx(&n) cpow s) /\
                    L' s =
                    cgamma s / Cx(&2 * pi / sqrt(&(M * r EXP 2))) cpow s *
                    infsum (from 1)
                      (\n. cnj(chr n * qcoefficient (&1) g n) / Cx(&n) cpow s))
                          /\
           (!s. L s = w * L'(Cx(&1) - s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `qexp1 (g:complex->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_CHAR THEN
    MAP_EVERY EXISTS_TAC [`1`; `M:num`; `eps:num->complex`] THEN
    ASM_SIMP_TAC[CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `dirichlet_character r (chr:num->complex)` ASSUME_TAC THENL
   [ASM_MESON_TAC[primchar]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(M * r EXP 2 = 0) /\
    dirichlet_character (M * r EXP 2) (\n. eps n * chr n pow 2) /\
    cusp_form_char 1 (M * r EXP 2) (\n. eps n * chr n pow 2)
      (twist r chr g)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MULT_EQ_0; EXP_EQ_0; DIRICHLET_CHARACTER_TWIST;
                 CUSP_FORM_CHAR_TWIST];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`; `chr:num->complex`; `g:complex->complex`]
         QEXP1_TWIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `eps:num->complex`; `c:complex`; `r:num`;
                `chr:num->complex`] TWIST_ROOT_NUMBER_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`M * r EXP 2`; `\n. (eps:num->complex) n * chr n pow 2`;
                 `twist r chr (g:complex->complex)`]
         WEIGHT_ONE_FUNCTIONAL_EQUATION_FRICKE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:complex->complex`
   (X_CHOOSE_THEN `LW:complex->complex` STRIP_ASSUME_TAC) o CONJUNCT2) THEN
  ABBREV_TAC
   `w0 = (eps r * chr M * gsum r chr 1 pow 2 / Cx(&r)) * (c:complex)` THEN
  MAP_EVERY EXISTS_TAC
   [`L:complex->complex`; `\s. inv(w0) * (LW:complex->complex) s`;
    `ii * w0`] THEN
  REWRITE_TAC[COMPLEX_ENTIRE; II_NZ] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:complex` THEN DISCH_TAC THEN BETA_TAC THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(MATCH_MP th (ASSUME `&1 / &2 + &1 < Re s`))) THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN CONJ_TAC THENL
     [REWRITE_TAC[lseries] THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`M:num`; `eps:num->complex`; `g:complex->complex`;
                    `c:complex`; `r:num`; `chr:num->complex`; `s:complex`]
             TWIST_FRICKE_LSERIES_SUMS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP INFSUM_UNIQUE) THEN
      CONV_TAC COMPLEX_RING];
    X_GEN_TAC `s:complex` THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(w0:complex = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]);;

let TWIST_LSERIES_FUNCTIONAL_EQUATION_CONJ = prove
 (`!(M:num) (eps:num->complex) (g:complex->complex) (g':complex->complex)
    (c:complex) (r:num) (chr:num->complex).
     ~(M = 0) /\ dirichlet_character M eps /\
     cusp_form 1 (congruence_subgroup_1 M) g /\
         cusp_form 1 (congruence_subgroup_1 M) g' /\
     (!A z. A IN congruence_subgroup_0 M /\ z IN upper_halfplane
            ==> g(fractional_linear A z) =
                eps (num_of_int ((A$2$2) rem &M)) *
                    (automorphy_factor A z * g z)) /\
     (!n. qcoefficient (&1) g' n = cnj(qcoefficient (&1) g n)) /\
     ~(c = Cx(&0)) /\
     (!z z'. z IN upper_halfplane /\ z' IN upper_halfplane /\
      z' * (Cx(&M) * z) = --Cx(&1)
             ==> g z' = c * z * g' z) /\
     ~(r = 0) /\ coprime(M,r) /\ primchar r chr
     ==> ?L L' w.
           ~(w = Cx(&0)) /\
           L holomorphic_on (:complex) /\ L' holomorphic_on (:complex) /\
           (!s. &1 / &2 + &1 < Re s
                ==> L s =
                    cgamma s / Cx(&2 * pi / sqrt(&(M * r EXP 2))) cpow s *
                    infsum (from 1)
                      (\n. (chr n * qcoefficient (&1) g n) / Cx(&n) cpow s) /\
                    L' s =
                    cgamma s / Cx(&2 * pi / sqrt(&(M * r EXP 2))) cpow s *
                    infsum (from 1)
                      (\n. cnj(chr n * qcoefficient (&1) g n) / Cx(&n) cpow s))
                          /\
           (!s. L s = w * L'(Cx(&1) - s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TWIST_LSERIES_FUNCTIONAL_EQUATION THEN
  MAP_EVERY EXISTS_TAC [`eps:num->complex`; `c * inv(Cx(sqrt(&M)))`] THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_INV_EQ_0; CX_INJ; SQRT_EQ_0;
                  REAL_OF_NUM_EQ] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_CHAR_OF_GAMMA0_TRANSFORM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC WFRICKE_EQ_SCALAR_CONJFORM THEN EXISTS_TAC
      `g':complex->complex` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONJFORM_EQ_OF_QCOEFF_CNJ THEN
    EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[]]);;

let HECKE_EIGEN_PRIME_RECURSION = prove
 (`!(M:num) (eps:num->complex) (a:num->complex).
     dirichlet_character M eps /\
     (!p n. prime p /\ ~(p divides M)
            ==> a(p * n) +
                eps p * (if p divides n then a(n DIV p) else Cx(&0)) =
                a p * a n) /\
     (!l n. prime l /\ l divides M ==> a(l * n) = a l * a n)
     ==> !p n. prime p
               ==> a(p * n) +
                   eps p * (if p divides n then a(n DIV p) else Cx(&0)) =
                   a p * a n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `(p:num) divides M` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(eps:num->complex) p = Cx(&0)` SUBST1_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0; PRIME_COPRIME_EQ];
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]]);;

let HECKE_EIGEN_PRIME_POW_MUL = prove
 (`!(eps:num->complex) (a:num->complex) (p:num).
     prime p /\ a 1 = Cx(&1) /\
     (!n. a(p * n) +
          eps p * (if p divides n then a(n DIV p) else Cx(&0)) =
          a p * a n)
     ==> !r m. ~(p divides m) ==> a(p EXP r * m) = a(p EXP r) * a m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rec"))) THEN
  SUBGOAL_THEN
   `!y. (a:num->complex)(p * p * y) =
        a p * a(p * y) - (eps:num->complex) p * a y`
  ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "rec" (MP_TAC o SPEC `p * y:num`) THEN
    SUBGOAL_THEN `(p:num) divides p * y /\ (p * y) DIV p = y`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT; PRIME_IMP_NZ];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ~((p:num) divides m) ==> (a:num->complex)(p * m) = a p * a m`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "rec" (MP_TAC o SPEC `m:num`) THEN
    UNDISCH_TAC `~((p:num) divides m)` THEN
    SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r m. ~((p:num) divides m)
          ==> (a:num->complex)(p EXP r * m) = a(p EXP r) * a m /\
              a(p EXP SUC r * m) = a(p EXP SUC r) * a m`
   (fun th -> SIMP_TAC[th]) THEN
  INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[EXP; MULT_CLAUSES; COMPLEX_MUL_LID];
    FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXP; GSYM MULT_ASSOC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;

let HECKE_EIGEN_MULTIPLICATIVE = prove
 (`!(eps:num->complex) (a:num->complex).
     a 1 = Cx(&1) /\
     (!p n. prime p
            ==> a(p * n) +
                eps p * (if p divides n then a(n DIV p) else Cx(&0)) =
                a p * a n)
     ==> !m n. coprime(m,n) ==> a(m * n) = a m * a n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `m = 0` THENL
   [UNDISCH_TAC `coprime(m:num,n)` THEN ASM_REWRITE_TAC[COPRIME_0] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  ASM_CASES_TAC `m = 1` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; COMPLEX_MUL_LID]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `p:num`] INDEX_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m':num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`eps:num->complex`; `a:num->complex`; `p:num`]
         HECKE_EIGEN_PRIME_POW_MUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((p:num) divides n)` ASSUME_TAC THENL
   [ASM_MESON_TAC[COPRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `m' < (m:num)` ASSUME_TAC THENL
   [SUBGOAL_THEN `m' divides (m:num)` MP_TAC THENL
     [EXPAND_TAC "m" THEN MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `m':num = m` THENL [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `r = index p m` THEN
  UNDISCH_THEN `p EXP r * m' = m` (SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[GSYM MULT_ASSOC] THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN
  USE_THEN "ih" (MP_TAC o SPEC `m':num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[COPRIME_LMUL]; ALL_TAC] THEN
  SIMP_TAC[COMPLEX_MUL_ASSOC]);;

let TWISTED_QCOEFF_LSERIES_ABS_SUMMABLE = prove
 (`!(M:num) (eps:num->complex) (g:complex->complex) (r:num)
    (chr:num->complex) (s:real).
     ~(M = 0) /\ dirichlet_character M eps /\ cusp_form_char 1 M eps g /\
     dirichlet_character r chr /\ &1 / &2 + &1 < s
     ==> real_summable (from 1)
          (\n. norm((chr n * qcoefficient (&1) g n) / Cx(&n) cpow Cx s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `1`; `eps:num->complex`; `g:complex->complex`;
                `Cx s`] LSERIES_ABSCONV_CHAR) THEN
  ASM_REWRITE_TAC[RE_CX] THEN DISCH_TAC THEN MATCH_MP_TAC
    REAL_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\n.
      norm(qcoefficient (&1) (g:complex->complex) n / Cx(&n) cpow Cx s)`
    THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_SUMMABLE; o_DEF] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_NORM; complex_div; GSYM COMPLEX_MUL_ASSOC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN SIMP_TAC[REAL_LE_MUL; NORM_POS_LE] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_NORM th]) THEN
  COND_CASES_TAC THEN REAL_ARITH_TAC);;

let CGAMMA_DIV_CPOW_SPLIT = prove
 (`!(x:real) (s:complex).
     &0 < x
     ==> cgamma s / Cx(&2 * pi / x) cpow s =
         Cx x cpow s * (Cx(inv(&2 * pi)) cpow s * cgamma s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < inv(&2 * pi) /\ &0 < &2 * pi / (x:real)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC PI_POS THEN UNDISCH_TAC `&0 < (x:real)` THEN
    SIMP_TAC[REAL_LT_INV_EQ; REAL_LT_DIV; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. &0 <= a /\ &0 <= b
          ==> Cx(a * b) cpow s = Cx a cpow s * Cx b cpow s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[CX_MUL] THEN
    MATCH_MP_TAC CPOW_MUL_REAL THEN ASM_REWRITE_TAC[REAL_CX; RE_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&2 * pi / x) cpow s * (Cx x cpow s * Cx(inv(&2 * pi)) cpow s) =
    Cx(&1)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `Cx(&1) = Cx((&2 * pi / x) * (x * inv(&2 * pi))) cpow s`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(&2 * pi / x) * (x * inv(&2 * pi)) = &1` SUBST1_TAC THENL
       [MP_TAC PI_POS THEN UNDISCH_TAC `&0 < (x:real)` THEN
        CONV_TAC REAL_FIELD;
        REWRITE_TAC[cpow; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ; CLOG_1;
                    COMPLEX_MUL_RZERO; CEXP_0]];
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]];
    CONV_TAC COMPLEX_FIELD]);;

let COMPLETED_LSERIES_FE_SHAPE = prove
 (`!(Mb:num) (b:num->complex) (L:complex->complex) (L':complex->complex)
    (w:complex).
     ~(Mb = 0) /\
     (!s. &1 / &2 + &1 < Re s
          ==> L s = cgamma s / Cx(&2 * pi / sqrt(&Mb)) cpow s *
                    infsum (from 1) (\n. b n / Cx(&n) cpow s) /\
              L' s = cgamma s / Cx(&2 * pi / sqrt(&Mb)) cpow s *
                     infsum (from 1) (\n. cnj(b n) / Cx(&n) cpow s)) /\
     (!s. L s = w * L'(Cx(&1) - s))
     ==> (!s. &1 / &2 + &1 < s
              ==> L(Cx s) =
                  Cx(&1) *
                  (Cx(sqrt(&Mb)) cpow Cx s *
                   (Cx(inv(&2 * pi)) cpow Cx s * cgamma(Cx s)) *
                   infsum (from 1) (\n. b n / Cx(&n) cpow Cx s)) /\
                  L'(Cx s) =
                  Cx(&1) *
                  (Cx(sqrt(&Mb)) cpow Cx s *
                   (Cx(inv(&2 * pi)) cpow Cx s * cgamma(Cx s)) *
                   infsum (from 1) (\n. cnj(b n) / Cx(&n) cpow Cx s))) /\
         (!s. L(Cx(&1) - s) = w * L' s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Cx s` o check (is_imp o snd o dest_forall o
      concl)) THEN
    ASM_REWRITE_TAC[RE_CX] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < sqrt(&Mb)` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN
      REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[CGAMMA_DIV_CPOW_SPLIT] THEN CONV_TAC COMPLEX_RING;
    X_GEN_TAC `s:complex` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&1) - s` o check (not o is_imp o snd o
      dest_forall o concl)) THEN
    REWRITE_TAC[COMPLEX_RING `Cx(&1) - (Cx(&1) - s) = s`]]);;

let TWISTED_COEFF_MULTIPLICATIVE = prove
 (`!(r:num) (chr:num->complex) (a:num->complex).
     dirichlet_character r chr /\
     (!m n. coprime(m,n) ==> a(m * n) = a m * a n)
     ==> !m n. coprime(m,n)
               ==> chr(m * n) * a(m * n) = (chr m * a m) * (chr n * a n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL th]) THEN
  ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING);;

let TWISTED_COEFF_PRIME_POW_RECURSION = prove
 (`!(eps:num->complex) (a:num->complex) (chr:num->complex) (r:num) (p:num).
     dirichlet_character r chr /\ prime p /\ a 1 = Cx(&1) /\
     (!n. a(p * n) +
          eps p * (if p divides n then a(n DIV p) else Cx(&0)) =
          a p * a n)
     ==> chr(p EXP 0) * a(p EXP 0) = Cx(&1) /\
         chr(p EXP 1) * a(p EXP 1) = chr p * a p /\
         !m. chr(p EXP (m + 2)) * a(p EXP (m + 2)) =
             (chr p * a p) * (chr(p EXP (m + 1)) * a(p EXP (m + 1))) -
             (chr p pow 2 * eps p) * (chr(p EXP m) * a(p EXP m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "hrec" o check (is_forall o concl)) THEN
  SUBGOAL_THEN `!k. (chr:num->complex)((p:num) EXP k) = chr p pow k`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[EXP; complex_pow] THENL
     [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1];
      ASM_MESON_TAC[DIRICHLET_CHARACTER_MUL]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[EXP; EXP_1; complex_pow; COMPLEX_POW_1;
                  COMPLEX_MUL_LID] THEN
  X_GEN_TAC `m:num` THEN
  USE_THEN "hrec" (MP_TAC o SPEC `(p:num) EXP (m + 1)`) THEN
  SUBGOAL_THEN `~((p:num) = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:num) * p EXP (m + 1) = p EXP (m + 2) /\ p divides p EXP (m + 1) /\
    p EXP (m + 1) DIV p = p EXP m`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ARITH_RULE `(m:num) + 2 = SUC(m + 1)`; GSYM ADD1; EXP] THEN
    REPEAT CONJ_TAC THEN
    (MESON_TAC[DIVIDES_RMUL; DIVIDES_LMUL; DIVIDES_REFL] ORELSE
     ASM_SIMP_TAC[DIV_MULT]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `(m:num) + 2 = SUC(m + 1)`; GSYM ADD1; EXP;
              complex_pow] THEN
  CONV_TAC COMPLEX_RING);;

let POWSER_EULER_QUADRATIC_INVERSE = prove
 (`!(u:complex) (v:complex) (c:num->complex).
     c 0 = Cx(&1) /\ c 1 = u /\ (!m. c(m + 2) = u * c(m + 1) - v * c m)
     ==> poly_add complex_ring (poly_const complex_ring (Cx(&1)))
          (poly_add complex_ring
            (poly_mul complex_ring (poly_const complex_ring (--u))
               (poly_var complex_ring one))
            (poly_mul complex_ring (poly_const complex_ring v)
               (poly_pow complex_ring (poly_var complex_ring one) 2)))
         IN ring_carrier(poly_ring complex_ring (:1)) /\
         ring_mul (powser_ring complex_ring (:1))
          (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
           (poly_add complex_ring
             (poly_mul complex_ring (poly_const complex_ring (--u))
                (poly_var complex_ring one))
             (poly_mul complex_ring (poly_const complex_ring v)
                (poly_pow complex_ring (poly_var complex_ring one) 2))))
          (\m:1->num. c(m one)) =
         ring_1(powser_ring complex_ring (:1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `QQ = poly_add complex_ring (poly_const complex_ring (Cx(&1)))
          (poly_add complex_ring
            (poly_mul complex_ring (poly_const complex_ring (--u))
               (poly_var complex_ring one))
            (poly_mul complex_ring (poly_const complex_ring v)
               (poly_pow complex_ring (poly_var complex_ring one) 2)))
         :(1->num)->complex` THEN
  SUBGOAL_THEN
   `!d. coeff d (QQ:(1->num)->complex) =
        if d = 0 then Cx(&1) else if d = 1 then --u
        else if d = 2 then v else Cx(&0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "QQ" THEN
    REWRITE_TAC[COEFF_POLY_ADD; COEFF_POLY_CONST] THEN
    SIMP_TAC[COEFF_POLY_LMUL; RING_POWERSERIES_VAR; RING_POWERSERIES_POW;
             COMPLEX_RING_CLAUSES; IN_UNIV; COEFF_POLY_VAR;
             COEFF_POLY_VARPOW] THEN
    MAP_EVERY ASM_CASES_TAC [`d = 0`; `d = 1`; `d = 2`] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "QQ" THEN
    REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
    REPEAT((MATCH_MP_TAC RING_POLYNOMIAL_ADD ORELSE
            MATCH_MP_TAC RING_POLYNOMIAL_MUL ORELSE
            MATCH_MP_TAC RING_POLYNOMIAL_POW) THEN REPEAT CONJ_TAC) THEN
    REWRITE_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR;
                COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q:(1->num)->complex. (!d. coeff d p = coeff d q) ==> p = q`
  MATCH_MP_TAC THENL
   [REWRITE_TAC[coeff; FUN_EQ_THM] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `x = (\v:1. (x:1->num) one)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `d:num` THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_MUL; COEFF_POLY_1;
              COMPLEX_RING_CLAUSES] THEN
  SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG] THEN
  SUBGOAL_THEN `!i. coeff i (\m:1->num. (c:num->complex)(m one)) = c i`
   (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[coeff]; ALL_TAC] THEN
  ASM_CASES_TAC `(d:num) = 0` THENL
   [ASM_REWRITE_TAC[VSUM_SING_NUMSEG; SUB_REFL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `(d:num) = 1` THENL
   [ASM_REWRITE_TAC[] THEN
    SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ARITH; VSUM_TRIV_NUMSEG;
             COMPLEX_VEC_0] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `?m:num. d = m + 2` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
  THENL [EXISTS_TAC `(d:num) - 2` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ARITH_RULE `1 <= (m:num) + 2 /\ 2 <= m + 2`;
           ARITH] THEN
  SUBGOAL_THEN
   `vsum(3..m + 2) (\a. coeff a (QQ:(1->num)->complex) *
                          (c:num->complex)((m + 2) - a)) = Cx(&0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `3 <= (a:num) ==> ~(a = 0) /\ ~(a = 1) /\ ~(a = 2)`;
                 COMPLEX_VEC_0; COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH; ARITH_RULE `(m:num) + 2 = 0 <=> F`;
                  ARITH_RULE `((m:num) + 2) - 1 = m + 1`; ARITH_RULE `((m:num) +
                    2) - 2 = m`;
                  ADD_SUB; SUB_0] THEN
  CONV_TAC COMPLEX_RING);;

let TWISTED_COEFF_EULER_FACTOR = prove
 (`!(eps:num->complex) (a:num->complex) (chr:num->complex) (r:num) (p:num).
     dirichlet_character r chr /\ prime p /\ a 1 = Cx(&1) /\
     (!n. a(p * n) +
          eps p * (if p divides n then a(n DIV p) else Cx(&0)) =
          a p * a n)
     ==> poly_add complex_ring (poly_const complex_ring (Cx(&1)))
          (poly_add complex_ring
            (poly_mul complex_ring (poly_const complex_ring (--(chr p * a p)))
               (poly_var complex_ring one))
            (poly_mul complex_ring (poly_const complex_ring
                                      (chr p pow 2 * eps p))
               (poly_pow complex_ring (poly_var complex_ring one) 2)))
         IN ring_carrier(poly_ring complex_ring (:1)) /\
         ring_mul (powser_ring complex_ring (:1))
          (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
           (poly_add complex_ring
             (poly_mul complex_ring
                (poly_const complex_ring (--(chr p * a p)))
                (poly_var complex_ring one))
             (poly_mul complex_ring (poly_const complex_ring
                                       (chr p pow 2 * eps p))
                (poly_pow complex_ring (poly_var complex_ring one) 2))))
          (\m:1->num. chr(p EXP m one) * a(p EXP m one)) =
         ring_1(powser_ring complex_ring (:1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(chr:num->complex) p * (a:num->complex) p`;
                 `(chr:num->complex) p pow 2 * (eps:num->complex) p`;
                 `\m. (chr:num->complex)((p:num) EXP m) *
                      (a:num->complex)(p EXP m)`]
                        POWSER_EULER_QUADRATIC_INVERSE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`eps:num->complex`; `a:num->complex`; `chr:num->complex`;
                 `r:num`; `p:num`] TWISTED_COEFF_PRIME_POW_RECURSION) THEN
  ASM_REWRITE_TAC[]);;

let LSERIES_ABS_SUMMABLE_RIGHT_SHIFT = prove
 (`!(a:num->complex) (s:real).
     summable (from 1) (\n. a n / Cx(&n) cpow Cx(&3 / &2)) /\ &3 < s
     ==> real_summable (from 1) (\n. norm(a n / Cx(&n) cpow Cx s))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!(n:num) (t:real). 1 <= n ==> norm(Cx(&n) cpow Cx t) = &n rpow
    t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (&n:real)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; rpow];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SUMMABLE_IMP_TOZERO) THEN
  DISCH_THEN(MP_TAC o MATCH_MP CONVERGENT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\n:num. B * inv(&n rpow (s - &3 / &2))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN MATCH_MP_TAC REAL_SUMMABLE_ZETA THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[IN_FROM] THEN
  ASM_SIMP_TAC[REAL_ABS_NORM; COMPLEX_NORM_DIV] THEN
  SUBGOAL_THEN `&0 < (&n:real)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&n rpow s = &n rpow (&3 / &2) * &n rpow (s - &3 / &2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &n rpow (&3 / &2) /\ &0 < &n rpow (s - &3 / &2)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_ASSOC] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; RPOW_POS_LE; REAL_LT_IMP_LE]);;

let NEWTON_IDENTITY_QUADRATIC = prove
 (`!(u:complex) (v:complex) (t:num->complex) (c:num->complex).
     t 0 = Cx(&2) /\ t 1 = u /\ (!i. t(i + 2) = u * t(i + 1) - v * t i) /\
     c 0 = Cx(&1) /\ c 1 = u /\ (!m. c(m + 2) = u * c(m + 1) - v * c m)
     ==> !n. Cx(&n) * c n = vsum (1..n) (\i. t i * c(n - i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "T") (CONJUNCTS_THEN2 (LABEL_TAC "C0")
      (CONJUNCTS_THEN2 (LABEL_TAC "C1") (LABEL_TAC "C")))))) THEN
  SUBGOAL_THEN `!k. (t:num->complex)(k + 2) = (c:num->complex)(k + 2) -
    (v:complex) * c k /\
                    t(k + 3) = c(k + 3) - v * c(k + 1)` (LABEL_TAC "A") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN
      USE_THEN "T" (fun th ->
        REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV (SPEC `1` th)]) THEN
      USE_THEN "T" (fun th ->
        REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV (SPEC `0` th)]) THEN
      USE_THEN "C" (fun th ->
        REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV (SPEC `1` th)]) THEN
      USE_THEN "C" (fun th ->
        REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV (SPEC `0` th)]) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "I2") (LABEL_TAC "I3")) THEN
      REWRITE_TAC[ARITH_RULE `SUC k + 2 = k + 3 /\ SUC k + 3 = (k + 2) + 2 /\
                              SUC k + 1 = k + 2 /\ SUC k = k + 1`] THEN
      CONJ_TAC THENL [USE_THEN "I3" ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "T" (fun th -> REWRITE_TAC[SPEC `k + 2` th]) THEN
      USE_THEN "C" (fun th -> REWRITE_TAC[SPEC `k + 2` th]) THEN
      REWRITE_TAC[ARITH_RULE `((k:num) + 2) + 1 = k + 3`] THEN
      USE_THEN "I3" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "I2" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "C" (fun th -> MP_TAC(SPEC `k:num` th)) THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. Cx(&n) * (c:num->complex) n =
        vsum (1..n) (\i. (t:num->complex) i * c(n - i)) /\
        Cx(&(n + 1)) * c(n + 1) = vsum (1..n + 1) (\i. t i * c((n + 1) - i))`
   (fun th -> MESON_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; VSUM_SING_NUMSEG; VSUM_CLAUSES_NUMSEG; ARITH_EQ;
                COMPLEX_VEC_0; SUB_REFL; COMPLEX_MUL_LZERO] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "Q0") (LABEL_TAC "Q1")) THEN
  REWRITE_TAC[ARITH_RULE `SUC n + 1 = n + 2`; ADD1] THEN
  CONJ_TAC THENL [USE_THEN "Q1" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:num->complex. vsum(1..n + 2) f = vsum(1..n) f + f(n + 1) + f(n + 2)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    REWRITE_TAC[ARITH_RULE `n + 2 = SUC(SUC n)`; ARITH_RULE `n + 1 = SUC n`;
                VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`;
                ARITH_RULE `1 <= SUC(SUC n)`] THEN
    REWRITE_TAC[COMPLEX_ADD_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum(1..n) (\i. (t:num->complex) i * (c:num->complex)((n + 2) - i)) =
    (u:complex) * vsum(1..n) (\i. t i * c((n + 1) - i)) -
    (v:complex) * vsum(1..n) (\i. t i * c(n - i))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG; GSYM VSUM_SUB_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `((n:num) + 2) - (i:num) = (n - i) + 2 /\ (n + 1) - i = (n - i)
      + 1`
    (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "C" (fun th -> REWRITE_TAC[th]) THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum(1..n + 1) (\i. (t:num->complex) i * (c:num->complex)((n + 1) - i)) =
    vsum(1..n) (\i. t i * c((n + 1) - i)) + t(n + 1) * c 0`
  MP_TAC THENL
   [REWRITE_TAC[GSYM ADD1; VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`;
                SUB_REFL];
    ALL_TAC] THEN
  USE_THEN "Q1" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "Q0" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "A" (fun th -> REWRITE_TAC[CONJUNCT1(SPEC `n:num` th)]) THEN
  USE_THEN "C" (fun th -> MP_TAC(SPEC `n:num` th)) THEN
  REWRITE_TAC[ARITH_RULE `((n:num) + 2) - (n + 1) = 1 /\
                          (n + 2) - (n + 2) = 0`;
              GSYM REAL_OF_NUM_ADD; CX_ADD] THEN
  USE_THEN "C0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "C1" (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC COMPLEX_RING);;

let EULER_QUADRATIC_ROOTS_NORM = prove
 (`!(u:complex) (v:complex) (p:num).
     prime p /\ ((v = Cx(&0) /\ norm u <= &1) \/ norm v = &1)
     ==> (!z. poly_eval complex_ring
               (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
                (poly_add complex_ring
                  (poly_mul complex_ring (poly_const complex_ring (--u))
                     (poly_var complex_ring one))
                  (poly_mul complex_ring (poly_const complex_ring v)
                     (poly_pow complex_ring (poly_var complex_ring one) 2))))
               z = Cx(&0)
              ==> &1 < norm z pow 2 * &p) \/
         poly_deg complex_ring
          (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
           (poly_add complex_ring
             (poly_mul complex_ring (poly_const complex_ring (--u))
                (poly_var complex_ring one))
             (poly_mul complex_ring (poly_const complex_ring v)
                (poly_pow complex_ring (poly_var complex_ring one) 2)))) <= 2 /\
         norm(coeff 2
          (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
           (poly_add complex_ring
             (poly_mul complex_ring (poly_const complex_ring (--u))
                (poly_var complex_ring one))
             (poly_mul complex_ring (poly_const complex_ring v)
                (poly_pow complex_ring (poly_var complex_ring one) 2))))) =
         &1`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ABBREV_TAC
   `QQ = poly_add complex_ring (poly_const complex_ring (Cx(&1)))
          (poly_add complex_ring
            (poly_mul complex_ring (poly_const complex_ring (--u))
               (poly_var complex_ring one))
            (poly_mul complex_ring (poly_const complex_ring (v:complex))
               (poly_pow complex_ring (poly_var complex_ring one) 2)))
         :(1->num)->complex` THEN
  SUBGOAL_THEN
   `!d. coeff d (QQ:(1->num)->complex) =
        if d = 0 then Cx(&1) else if d = 1 then --(u:complex)
        else if d = 2 then (v:complex) else Cx(&0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "QQ" THEN
    REWRITE_TAC[COEFF_POLY_ADD; COEFF_POLY_CONST] THEN
    SIMP_TAC[COEFF_POLY_LMUL; RING_POWERSERIES_VAR; RING_POWERSERIES_POW;
             COMPLEX_RING_CLAUSES; IN_UNIV; COEFF_POLY_VAR;
             COEFF_POLY_VARPOW] THEN
    MAP_EVERY ASM_CASES_TAC [`d = 0`; `d = 1`; `d = 2`] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_polynomial complex_ring
      (poly_const complex_ring (Cx(&1)):(1->num)->complex) /\
    ring_polynomial complex_ring
      (poly_const complex_ring (--(u:complex)):(1->num)->complex) /\
    ring_polynomial complex_ring
      (poly_const complex_ring (v:complex):(1->num)->complex) /\
    ring_polynomial complex_ring (poly_var complex_ring (one:1)) /\
    ring_polynomial complex_ring
      (poly_pow complex_ring (poly_var complex_ring (one:1)) 2) /\
    ring_polynomial complex_ring
      (poly_mul complex_ring (poly_const complex_ring (--(u:complex)))
         (poly_var complex_ring (one:1))) /\
    ring_polynomial complex_ring
      (poly_mul complex_ring (poly_const complex_ring (v:complex))
         (poly_pow complex_ring (poly_var complex_ring (one:1)) 2)) /\
    ring_polynomial complex_ring
      (poly_add complex_ring
        (poly_mul complex_ring (poly_const complex_ring (--(u:complex)))
           (poly_var complex_ring (one:1)))
        (poly_mul complex_ring (poly_const complex_ring (v:complex))
           (poly_pow complex_ring (poly_var complex_ring (one:1)) 2))) /\
    ring_polynomial complex_ring (QQ:(1->num)->complex)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "QQ" THEN REPEAT CONJ_TAC THEN
    REPEAT((MATCH_MP_TAC RING_POLYNOMIAL_ADD ORELSE
            MATCH_MP_TAC RING_POLYNOMIAL_MUL ORELSE
            MATCH_MP_TAC RING_POLYNOMIAL_POW) THEN REPEAT CONJ_TAC) THEN
    REWRITE_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR;
                COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [DISJ1_TAC THEN X_GEN_TAC `z:complex` THEN EXPAND_TAC "QQ" THEN
    ASM_SIMP_TAC[POLY_EVAL_ADD; POLY_EVAL_MUL; POLY_EVAL_POW;
                 POLY_EVAL_CONST; POLY_EVAL_VAR; COMPLEX_RING_CLAUSES;
                 IN_UNIV] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(u:complex) * z = Cx(&1)` MP_TAC THENL
     [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&1 <= norm(z:complex)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm(u:complex) * norm(z:complex)` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[REAL_LE_REFL];
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 <= (&p:real)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= norm(z:complex) pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&1 * (&p:real)` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    DISJ2_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
    ASM_SIMP_TAC[POLY_DEG_LE_COEFF_EQ; COMPLEX_RING_CLAUSES] THEN
    X_GEN_TAC `d:num` THEN
    MAP_EVERY ASM_CASES_TAC [`d = 0`; `d = 1`; `d = 2`] THEN
    ASM_REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC]);;

let NEWTON_RECURSION_UNIQUE = prove
 (`!(t:num->complex) (h:num->complex) (c:num->complex).
     h 0 = Cx(&1) /\
     (!j. Cx(&(SUC j)) * h(SUC j) = vsum (1..SUC j) (\i. t i * h(SUC j - i))) /\
     c 0 = Cx(&1) /\
     (!n. Cx(&n) * c n = vsum (1..n) (\i. t i * c(n - i)))
     ==> !n. h n = c n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC `m:num` THEN
  STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THEN DISCH_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&(SUC n)) * (h:num->complex)(SUC n) =
    Cx(&(SUC n)) * (c:num->complex)(SUC n)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL; CX_INJ; REAL_OF_NUM_EQ; NOT_SUC]]);;

let MATRIX2_TRACE_POW_RECURSION = prove
 (`!(f:complex^2^2).
     ring_matrix complex_ring f
     ==> ring_matrix_trace complex_ring
           (group_pow (general_linear_group complex_ring) f 0) = Cx(&2) /\
         ring_matrix_trace complex_ring
           (group_pow (general_linear_group complex_ring) f 1) =
         ring_matrix_trace complex_ring f /\
         !i. ring_matrix_trace complex_ring
               (group_pow (general_linear_group complex_ring) f (i + 2)) =
             ring_matrix_trace complex_ring f *
             ring_matrix_trace complex_ring
               (group_pow (general_linear_group complex_ring) f (i + 1)) -
             ring_matrix_det complex_ring f *
             ring_matrix_trace complex_ring
               (group_pow (general_linear_group complex_ring) f i)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. ring_matrix complex_ring
          (group_pow (general_linear_group complex_ring) (f:complex^2^2) n)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_SIMP_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1;
                 RING_MATRIX_MUL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP] THEN
    SIMP_TAC[RING_MATRIX_TRACE_DET_2; RING_MATRIX_1] THEN
    SIMP_TAC[RING_MATRIX_1_COMPONENT; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[num_CONV `1`; group_pow; GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_RID];
    GEN_TAC THEN
    REWRITE_TAC[ARITH_RULE `(i:num) + 2 = SUC(SUC i)`;
                ARITH_RULE `(i:num) + 1 = SUC i`] THEN
    REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_CAYLEY_HAMILTON_2] THEN
    REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES] THEN CONV_TAC COMPLEX_RING]);;

let ARTIN_COEFF_PRIME_POW_OF_FROBENIUS = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (p:num) (u:complex) (w:complex)
    (c:num->complex).
     qbar_setting k /\
     group_homomorphism
       (galois_group(subfield_generated k {},k) I,
        general_linear_group complex_ring) r /\
     prime p /\
     (!v m. valuation_lies_over k (v,m) p
            ==> (!s. s IN group_carrier
                        (inertia_group (subfield_generated k {},k) I
                           (subring_generated k v) m)
                     ==> r s = group_id(general_linear_group complex_ring)) /\
                (!s. is_frobenius_at (subfield_generated k {},k) I
                       (v,m) p s
                     ==> ring_matrix_trace complex_ring (r s) = u /\
                         ring_matrix_det complex_ring (r s) = w)) /\
     c 0 = Cx(&1) /\ c 1 = u /\ (!m. c(m + 2) = u * c(m + 1) - w * c m)
     ==> !e. artin_coeff k r (p EXP e) = c e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "LOC") MP_TAC))))
  THEN
  SUBGOAL_THEN
   `?vm:(A->bool)#(A->bool). ?s. valuation_lies_over k vm p /\
        is_frobenius_at (subfield_generated k {},k) I vm p s`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`]
      QBAR_VALUATION_LIES_OVER_FROBENIUS_EXISTS) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[qbar_setting]; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  ABBREV_TAC
   `vm0 = @(vm:(A->bool)#(A->bool)). ?s. valuation_lies_over k vm p /\
        is_frobenius_at (subfield_generated k {},k) I vm p s` THEN
  MP_TAC(ISPEC `vm0:(A->bool)#(A->bool)` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:A->bool`
    (X_CHOOSE_THEN `m0:A->bool` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SELECT_RULE)) THEN
  ABBREV_TAC
   `s0 = @s. is_frobenius_at (subfield_generated k {},k) I
               (v0:A->bool,m0:A->bool) p s` THEN
  DISCH_TAC THEN
  USE_THEN "LOC" (MP_TAC o SPECL [`v0:A->bool`; `m0:A->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `s0:A->A`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s0:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I
        (v0:A->bool,m0:A->bool) p (s0:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix complex_ring ((r:(A->A)->complex^2^2) s0)`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `group_homomorphism
       (galois_group(subfield_generated k {},k) I,
        general_linear_group complex_ring) (r:(A->A)->complex^2^2)`) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ds_invariants_trace complex_ring
          (inertia_group (subfield_generated k {},k) I
             (subring_generated k v0) m0) (r:(A->A)->complex^2^2)
          (group_pow (galois_group(subfield_generated k {},k) I)
             s0 i) =
        ring_matrix_trace complex_ring
          (group_pow (general_linear_group complex_ring) (r s0) i)`
  (LABEL_TAC "TR") THENL
   [X_GEN_TAC `i:num` THEN
    MP_TAC(ISPECL
     [`complex_ring`;
      `galois_group(subfield_generated (k:A ring) {},k) I`;
      `inertia_group (subfield_generated (k:A ring) {},k) I
         (subring_generated k v0) (m0:A->bool)`;
      `r:(A->A)->complex^2^2`;
      `group_pow (galois_group(subfield_generated (k:A ring) {},k) I)
         (s0:A->A) i`] DS_INVARIANTS_TRACE_TRIVIAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW; COMPLEX_RING_CLAUSES; CX_INJ; REAL_OF_NUM_EQ;
                   ARITH_EQ];
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `(r:(A->A)->complex^2^2) s0` MATRIX2_TRACE_POW_RECURSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`u:complex`; `w:complex`;
    `\i. ring_matrix_trace complex_ring
           (group_pow (general_linear_group complex_ring)
              ((r:(A->A)->complex^2^2) s0) i)`;
    `c:num->complex`] NEWTON_IDENTITY_QUADRATIC) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `e:num` THEN ASM_CASES_TAC `e = 0` THENL
   [ASM_REWRITE_TAC[EXP; ARTIN_COEFF_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[ARTIN_COEFF_PRIME_POW] THEN
  SPEC_TAC(`e:num`,`e:num`) THEN MATCH_MP_TAC NEWTON_RECURSION_UNIQUE THEN
  EXISTS_TAC
   `\i. ring_matrix_trace complex_ring
          (group_pow (general_linear_group complex_ring)
             ((r:(A->A)->complex^2^2) s0) i)` THEN
  REWRITE_TAC[ARTIN_COEFF_PRIME_POW_0] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `j:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `p:num`; `j:num`]
    ARTIN_COEFF_PRIME_POW_SUC) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[FST; SND]);;

let CYCLOTOMIC_CHARACTER_FROBENIUS = prove
 (`!(k:A ring) n p v m f.
     qbar_setting k /\ prime p /\ ~(n = 0) /\ ~(p divides n) /\
     valuation_lies_over k (v,m) p /\
     is_frobenius_at (subfield_generated k {},k) I (v,m) p f
     ==> cyclotomic_character k n f = &p rem &n`,
  REWRITE_TAC[qbar_setting] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `n:num`;
                 `z:A`; `f:A->A`] QBAR_CYCLOTOMIC_FROBENIUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(f:A->A) IN group_carrier
        (decomposition_group(subfield_generated (k:A ring) {},k) I
          (m INTER ring_carrier(ring_of_integers k)))` THEN
    REWRITE_TAC[decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    SIMP_TAC[]]);;

let TWIST_FROBENIUS_TRACE_DET = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (rt:(A->A)->complex^2^2) (q:num)
    (dchi:num->complex) (p:num) (a:complex) (d:complex).
     qbar_setting k /\ prime p /\ prime q /\ ~(p = q) /\
     dirichlet_character q dchi /\
     rt = (\g. ring_matrix_mul complex_ring
                 (ring_matrix_scalar complex_ring
                    (dchi(num_of_int(cyclotomic_character k q g))))
                 (r g)) /\
     (!v m. valuation_lies_over k (v,m) p
            ==> (!s. s IN group_carrier
                        (inertia_group (subfield_generated k {},k) I
                           (subring_generated k v) m)
                     ==> r s = group_id(general_linear_group complex_ring)) /\
                (!s. is_frobenius_at (subfield_generated k {},k) I
                       (v,m) p s
                     ==> a = ring_matrix_trace complex_ring (r s) /\
                         d = ring_matrix_det complex_ring (r s)))
     ==> (!v m. valuation_lies_over k (v,m) p
            ==> (!s. s IN group_carrier
                        (inertia_group (subfield_generated k {},k) I
                           (subring_generated k v) m)
                     ==> rt s = group_id(general_linear_group complex_ring)) /\
                (!s. is_frobenius_at (subfield_generated k {},k) I
                       (v,m) p s
                     ==> ring_matrix_trace complex_ring (rt s) = dchi p * a /\
                         ring_matrix_det complex_ring (rt s) =
                         dchi p pow 2 * d))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC
     (LABEL_TAC "LOC"))))))) THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(p divides q) /\ 2 <= q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME; PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `!m:complex^2^2. ring_matrix complex_ring m` ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
  USE_THEN "LOC" (MP_TAC o SPECL [`v:A->bool`; `m:A->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IN") (LABEL_TAC "FR")) THEN
  CONJ_TAC THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN BETA_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`; `p:num`; `v:A->bool`; `m:A->bool`;
                   `s:A->A`] CYCLOTOMIC_CHARACTER_INERTIA_TRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `num_of_int(ring_1(integer_mod_ring q)) = 1` SUBST1_TAC THENL
     [ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; INT_OF_NUM_REM;
                   NUM_OF_INT_OF_NUM] THEN
      MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_1 th]) THEN
    USE_THEN "IN" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    REWRITE_TAC[REWRITE_RULE[COMPLEX_RING_CLAUSES]
      (ISPEC `complex_ring` RING_MATRIX_SCALAR_1)] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_LID];
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `p:num`; `v:A->bool`; `m:A->bool`;
                   `s:A->A`] CYCLOTOMIC_CHARACTER_FROBENIUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN
    SUBGOAL_THEN `(dchi:num->complex)(p MOD q) = dchi p` SUBST1_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `q:num` THEN
      ASM_REWRITE_TAC[CONG_LMOD; CONG_REFL];
      ALL_TAC] THEN
    USE_THEN "FR" (MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_SCALAR_MUL; COMPLEX_RING_CLAUSES;
                 COMPLEX_RING_POW;
                 IN_UNIV; DIMINDEX_2]]);;

let TWIST_ARTIN_COEFF_PRIME_POW = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (rt:(A->A)->complex^2^2) (q:num)
    (dchi:num->complex) (p:num) (a:complex) (d:complex) (c:num->complex).
     qbar_setting k /\
     group_homomorphism
       (galois_group(subfield_generated k {},k) I,
        general_linear_group complex_ring) rt /\
     prime p /\ prime q /\ ~(p = q) /\ dirichlet_character q dchi /\
     rt = (\g. ring_matrix_mul complex_ring
                 (ring_matrix_scalar complex_ring
                    (dchi(num_of_int(cyclotomic_character k q g))))
                 (r g)) /\
     (!v m. valuation_lies_over k (v,m) p
            ==> (!s. s IN group_carrier
                        (inertia_group (subfield_generated k {},k) I
                           (subring_generated k v) m)
                     ==> r s = group_id(general_linear_group complex_ring)) /\
                (!s. is_frobenius_at (subfield_generated k {},k) I
                       (v,m) p s
                     ==> a = ring_matrix_trace complex_ring (r s) /\
                         d = ring_matrix_det complex_ring (r s))) /\
     c 0 = Cx(&1) /\ c 1 = dchi p * a /\
     (!m. c(m + 2) = (dchi p * a) * c(m + 1) - (dchi p pow 2 * d) * c m)
     ==> !e. artin_coeff k rt (p EXP e) = c e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC
    ARTIN_COEFF_PRIME_POW_OF_FROBENIUS THEN
  MAP_EVERY EXISTS_TAC [`(dchi:num->complex) p * a`;
                        `(dchi:num->complex) p pow 2 * d`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TWIST_FROBENIUS_TRACE_DET THEN
  MAP_EVERY EXISTS_TAC [`r:(A->A)->complex^2^2`; `q:num`] THEN
  ASM_REWRITE_TAC[]);;

let LSERIES_PAIR_FUNCTIONAL_EQUATION_SHAPE = prove
 (`!(a:num->complex) (A1:num) (A2:num) (lam1:complex->complex)
    (lam2:complex->complex) (lam1':complex->complex)
    (lam2':complex->complex).
     (!s. &1 < Re s
          ==> summable (from 1) (\n. a n / Cx(&n) cpow s) /\
              ~(lam2 s = Cx(&0)) /\ ~(lam2' s = Cx(&0)) /\
              lam1 s =
              lam2 s *
              (Cx(sqrt(&A1 / &A2) / (&2 * pi)) cpow s * cgamma s *
               infsum (from 1) (\n. a n / Cx(&n) cpow s)) /\
              lam1' s =
              lam2' s *
              (Cx(sqrt(&A1 / &A2) / (&2 * pi)) cpow s * cgamma s *
               infsum (from 1) (\n. cnj(a n) / Cx(&n) cpow s)))
     ==> !s. &1 < s
             ==> ~(lam2(Cx s) = Cx(&0)) /\ ~(lam2'(Cx s) = Cx(&0)) /\
                 lam1(Cx s) =
                 lam2(Cx s) *
                 (Cx(sqrt(&A1 / &A2)) cpow Cx s *
                  (Cx(inv(&2 * pi)) cpow Cx s * cgamma(Cx s)) *
                  infsum (from 1) (\n. a n / Cx(&n) cpow Cx s)) /\
                 lam1'(Cx s) =
                 lam2'(Cx s) *
                 (Cx(sqrt(&A1 / &A2)) cpow Cx s *
                  (Cx(inv(&2 * pi)) cpow Cx s * cgamma(Cx s)) *
                  infsum (from 1) (\n. cnj(a n) / Cx(&n) cpow Cx s))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx s`) THEN ASM_REWRITE_TAC[RE_CX] THEN
  SUBGOAL_THEN
   `Cx(sqrt(&A1 / &A2) / (&2 * pi)) cpow Cx s =
    Cx(sqrt(&A1 / &A2)) cpow Cx s * Cx(inv(&2 * pi)) cpow Cx s`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div; CX_MUL] THEN MATCH_MP_TAC CPOW_MUL_REAL THEN
    REWRITE_TAC[REAL_CX; RE_CX] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN
      SIMP_TAC[REAL_LE_MUL; REAL_LE_INV_EQ; REAL_POS];
      REWRITE_TAC[REAL_LE_INV_EQ] THEN MP_TAC PI_POS THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

let DIRICHLET_CYCLOTOMIC_MULTIPLICATIVE = prove
 (`!(k:A ring) (q:num) (dchi:num->complex).
     qbar_setting k /\ prime q /\ dirichlet_character q dchi
     ==> (!g. g IN group_carrier
                    (galois_group(subfield_generated k {},k) I)
              ==> ~(dchi(num_of_int(cyclotomic_character k q g)) = Cx(&0))) /\
         (!g h. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I) /\
                h IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                ==> dchi(num_of_int(cyclotomic_character k q
                      (group_mul
                        (galois_group(subfield_generated k {},k) I)
                        g h))) =
                    dchi(num_of_int(cyclotomic_character k q g)) *
                    dchi(num_of_int(cyclotomic_character k q h)))`,
  REWRITE_TAC[qbar_setting] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ 0 < q` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. &0 <= x /\ &0 <= y
          ==> (dchi:num->complex)(num_of_int((x * y) rem &q)) =
              dchi(num_of_int x) * dchi(num_of_int y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL th)]) THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
    SUBGOAL_THEN `&0 <= (x * y) rem &q` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_REM_POS THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
      ALL_TAC] THEN
    MP_TAC(SPEC `x:int` INT_OF_NUM_OF_INT) THEN
    MP_TAC(SPEC `y:int` INT_OF_NUM_OF_INT) THEN
    MP_TAC(SPEC `(x * y) rem &q` INT_OF_NUM_OF_INT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A
    ring`;
                 `q:num`; `z:A`] CYCLOTOMIC_CHARACTER_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
              IN_ELIM_THM; INTEGER_MOD_RING_UNIT] THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; IN_ELIM_THM] THEN STRIP_TAC THEN
  TRY(CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`g:A->A`; `h:A->A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]) THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:A->A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2
    (REWRITE_RULE[dirichlet_character] th))]) THEN
  ASM_SIMP_TAC[num_coprime; INT_OF_NUM_OF_INT]);;

let CYCLOTOMIC_TWIST_HOMOMORPHISM = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (q:num) (dchi:num->complex).
     qbar_setting k /\ prime q /\ dirichlet_character q dchi /\
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group complex_ring) r
     ==> group_homomorphism
          (galois_group(subfield_generated k {},k) I,
           general_linear_group complex_ring)
          (\g. ring_matrix_mul complex_ring
                 (ring_matrix_scalar complex_ring
                    (dchi(num_of_int(cyclotomic_character k q g))))
                 (r g))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `dchi:num->complex`]
    DIRICHLET_CYCLOTOMIC_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`galois_group(subfield_generated (k:A ring) {},k) I`;
    `r:(A->A)->complex^2^2`;
    `\g. (dchi:num->complex)(num_of_int(cyclotomic_character (k:A ring) q g))`]
   GROUP_HOMOMORPHISM_SCALAR_TWIST)) THEN
  ASM_REWRITE_TAC[]);;

let CYCLOTOMIC_TWIST_FINITE_IMAGE = prove
 (`!(G:K group) (r:K->complex^N^N) (c:K->int) (q:num) (dchi:num->complex).
     dirichlet_character q dchi /\ ~(q = 0) /\
     FINITE(IMAGE r (group_carrier G))
     ==> FINITE(IMAGE (\g. ring_matrix_mul complex_ring
                             (ring_matrix_scalar complex_ring
                                (dchi(num_of_int(c g))))
                             (r g))
                      (group_carrier G))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\(e,m). ring_matrix_mul complex_ring
                     (ring_matrix_scalar complex_ring e) m)
          (IMAGE (dchi:num->complex) {n | n < q} CROSS
           IMAGE (r:K->complex^N^N) (group_carrier G))` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`(dchi:num->complex)(num_of_int((c:K->int) g) MOD q)`;
    `(r:K->complex^N^N) g`] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN REPEAT CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[CONG_RMOD; CONG_REFL];
    EXISTS_TAC `num_of_int((c:K->int) g) MOD q` THEN
    ASM_REWRITE_TAC[MOD_LT_EQ];
    EXISTS_TAC `g:K` THEN ASM_REWRITE_TAC[]]);;

let LIFT_FINITE_IMAGE = prove
 (`!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
    (iota:int#int->complex).
     IMAGE rho (group_carrier
                 (galois_group(subfield_generated k {},k) I)) =
     group_carrier(general_linear_group(integer_mod_ring 3))
     ==> FINITE(IMAGE (\s. ring_matrix_map iota (psi(rho s)))
                (group_carrier
                  (galois_group(subfield_generated k {},k) I)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\s. ring_matrix_map (iota:int#int->complex)
                 ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) s)))
          (group_carrier
            (galois_group(subfield_generated k {},k) I)) =
    IMAGE (\x. ring_matrix_map iota (psi x))
          (IMAGE rho (group_carrier
            (galois_group(subfield_generated k {},k) I)))`
  SUBST1_TAC THENL [REWRITE_TAC[GSYM IMAGE_o; o_DEF]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IMAGE THEN
  MATCH_MP_TAC FINITE_GENERAL_LINEAR_GROUP THEN
  REWRITE_TAC[FINITE_INTEGER_MOD_RING; ARITH_EQ]);;

let CARD_IMAGE_SUBGROUP_DIVIDES = prove
 (`!(G:K group) (f:K->complex^N^N) (h:K->bool).
     group_homomorphism(G,general_linear_group complex_ring) f /\
     h subgroup_of G /\ FINITE(IMAGE f (group_carrier G))
     ==> CARD(IMAGE f h) divides CARD(IMAGE f (group_carrier G))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (f:K->complex^N^N) (group_carrier G) subgroup_of
    general_linear_group complex_ring /\
    IMAGE f h subgroup_of general_linear_group complex_ring`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:K group` THEN ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (general_linear_group complex_ring)
       (IMAGE (f:K->complex^N^N) (group_carrier G))`;
    `IMAGE (f:K->complex^N^N) h`] LAGRANGE_THEOREM) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC IMAGE_SUBSET THEN
  ASM_SMT_TAC[subgroup_of]);;

let UNTWIST_INERTIA_TRIVIAL = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (q:num) (dchi:num->complex)
    (p:num) (v:A->bool) (m:A->bool).
     qbar_setting k /\ prime p /\ prime q /\ ~(p = q) /\
     dirichlet_character q dchi /\ valuation_lies_over k (v,m) p /\
     (!s. s IN group_carrier
                (inertia_group (subfield_generated k {},k) I
                   (subring_generated k v) m)
          ==> ring_matrix_mul complex_ring
                (ring_matrix_scalar complex_ring
                   (dchi(num_of_int(cyclotomic_character k q s))))
                (r s) = ring_matrix_1 complex_ring)
     ==> !s. s IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> r s = group_id(general_linear_group complex_ring)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A->A`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `s:A->A`] CYCLOTOMIC_CHARACTER_INERTIA_TRIVIAL) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `&1 rem &q = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_REM_LT THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_1 th]) THEN
  SUBGOAL_THEN
   `ring_matrix_scalar complex_ring (Cx(&1)):complex^2^2 =
    ring_matrix_1 complex_ring`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_MATRIX_SCALAR_1; COMPLEX_RING_CLAUSES]; ALL_TAC] THEN
  SIMP_TAC[RING_MATRIX_MUL_LID; ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV;
           GENERAL_LINEAR_GROUP]);;

let TWIST_EULER_FACTOR_OFF_TWIST_PRIME = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (q:num) (dchi:num->complex)
    (p:num) (aq:num->complex) (eps:num->complex).
     qbar_setting k /\ prime p /\ prime q /\ ~(p = q) /\
     dirichlet_character q dchi /\
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group complex_ring)
      (\g. ring_matrix_mul complex_ring
             (ring_matrix_scalar complex_ring
                (dchi(num_of_int(cyclotomic_character k q g))))
             (r g)) /\
     aq 1 = Cx(&1) /\
     (!n. aq(p * n) +
          eps p * (if p divides n then aq(n DIV p) else Cx(&0)) =
          aq p * aq n) /\
     (!v m. valuation_lies_over k (v,m) p
            ==> (!s. s IN group_carrier
                        (inertia_group (subfield_generated k {},k) I
                           (subring_generated k v) m)
                     ==> r s = group_id(general_linear_group complex_ring)) /\
                (!s. is_frobenius_at (subfield_generated k {},k) I
                       (v,m) p s
                     ==> aq p = ring_matrix_trace complex_ring (r s) /\
                         eps p = ring_matrix_det complex_ring (r s)))
     ==> ring_mul (powser_ring complex_ring (:1))
          (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
           (poly_add complex_ring
             (poly_mul complex_ring
                (poly_const complex_ring (--(dchi p * aq p)))
                (poly_var complex_ring one))
             (poly_mul complex_ring (poly_const complex_ring
                                       (dchi p pow 2 * eps p))
                (poly_pow complex_ring (poly_var complex_ring one) 2))))
          (\m:1->num. artin_coeff k
             (\g. ring_matrix_mul complex_ring
                    (ring_matrix_scalar complex_ring
                       (dchi(num_of_int(cyclotomic_character k q g))))
                    (r g)) (p EXP m one)) =
         ring_1(powser_ring complex_ring (:1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`eps:num->complex`; `aq:num->complex`; `dchi:num->complex`;
                 `q:num`; `p:num`] TWISTED_COEFF_PRIME_POW_RECURSION) THEN
  MP_TAC(ISPECL [`eps:num->complex`; `aq:num->complex`; `dchi:num->complex`;
                 `q:num`; `p:num`] TWISTED_COEFF_EULER_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `r:(A->A)->complex^2^2`;
    `\g. ring_matrix_mul complex_ring
           (ring_matrix_scalar complex_ring
              ((dchi:num->complex)
                 (num_of_int(cyclotomic_character (k:A ring) q g))))
           ((r:(A->A)->complex^2^2) g)`;
    `q:num`; `dchi:num->complex`; `p:num`; `(aq:num->complex) p`;
    `(eps:num->complex) p`;
    `\e. (dchi:num->complex)(p EXP e) * (aq:num->complex)(p EXP e)`]
   TWIST_ARTIN_COEFF_PRIME_POW)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let RESIDUAL_LIFT_UNRAMIFIED_PRIME_EXISTS = prove
 (`!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
   (iota:int#int->complex) (r:(A->A)->complex^2^2) (F:num->bool).
    qbar_setting k /\
    residual_galois_rep (subfield_generated k {},k) I
      (integer_mod_ring 3) rho /\
    group_homomorphism (general_linear_group(integer_mod_ring 3),
                        general_linear_group(zsqrtd_ring(--(&2)))) psi /\
    ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
    r = (\s. ring_matrix_map iota (psi(rho s))) /\
    FINITE F
    ==> ?q. prime q /\ 5 <= q /\ ~(q IN F) /\
            !v m. valuation_lies_over k (v,m) q
                  ==> CARD(IMAGE r
                       (group_carrier
                         (inertia_group (subfield_generated k {},k) I
                            (subring_generated k v) m))) = 1`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `rho:(A->A)->int^2^2`; `psi:int^2^2->(int#int)^2^2`;
    `iota:int#int->complex`; `r:(A->A)->complex^2^2`; `FF:num->bool`] THEN
  REWRITE_TAC[qbar_setting; residual_galois_rep] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `general_linear_group complex_ring:(complex^2^2)group`;
    `\s. ring_matrix_map (iota:int#int->complex)
           ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) s))`]
   GALOIS_REP_FINITE_LEVEL_UNRAMIFIED_COFINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `general_linear_group(zsqrtd_ring(--(&2))):((int#int)^2^2)group`;
      `general_linear_group complex_ring:(complex^2^2)group`;
      `\g. (psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) g)`;
      `ring_matrix_map (iota:int#int->complex):(int#int)^2^2->complex^2^2`]
     GALOIS_REP_FINITE_LEVEL_COMPOSE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
        `general_linear_group(integer_mod_ring 3):(int^2^2)group`;
        `general_linear_group(zsqrtd_ring(--(&2))):((int#int)^2^2)group`;
        `rho:(A->A)->int^2^2`; `psi:int^2^2->(int#int)^2^2`]
       GALOIS_REP_FINITE_LEVEL_COMPOSE) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:num->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "unr"))) THEN
  SUBGOAL_THEN `?a. !x. x IN (S:num->bool) UNION FF ==> x <= a`
    (X_CHOOSE_TAC `a:num`) THENL
   [REWRITE_TAC[GSYM num_FINITE; FINITE_UNION] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `a + 4` EUCLID) THEN REWRITE_TAC[GT] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `q:num` THEN
  SUBGOAL_THEN `~(q IN (S:num->bool)) /\ ~(q IN (FF:num->bool))`
    STRIP_ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
    ASM_REWRITE_TAC[IN_UNION] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "unr" (MP_TAC o SPEC `q:num`) THEN
  ASM_REWRITE_TAC[galois_rep_unramified_at] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(MESON[CARD_SING] `!s:B->bool a. s = {a} ==> CARD s = 1`) THEN
  EXISTS_TAC `group_id(general_linear_group complex_ring):complex^2^2` THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_SING;
              NOT_IN_EMPTY] THEN ASM_SMT_TAC[GROUP_ID]);;

let TWIST_INERTIA_EQ = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (q:num) (dchi:num->complex)
    (p:num) (v:A->bool) (m:A->bool).
     qbar_setting k /\ prime p /\ prime q /\ ~(p = q) /\
     dirichlet_character q dchi /\ valuation_lies_over k (v,m) p
     ==> !s. s IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> ring_matrix_mul complex_ring
                   (ring_matrix_scalar complex_ring
                      (dchi(num_of_int(cyclotomic_character k q s))))
                   (r s) = r s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `s:A->A`] CYCLOTOMIC_CHARACTER_INERTIA_TRIVIAL) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `&1 rem &q = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_REM_LT THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_1 th]) THEN
  SUBGOAL_THEN
   `ring_matrix_scalar complex_ring (Cx(&1)):complex^2^2 =
    ring_matrix_1 complex_ring`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_MATRIX_SCALAR_1; COMPLEX_RING_CLAUSES]; ALL_TAC] THEN
  SIMP_TAC[RING_MATRIX_MUL_LID; ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]);;

let TWIST_INERTIA_INVARIANTS_EQ = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (q:num) (dchi:num->complex)
    (p:num) (v:A->bool) (m:A->bool).
     qbar_setting k /\ prime p /\ prime q /\ ~(p = q) /\
     dirichlet_character q dchi /\ valuation_lies_over k (v,m) p
     ==> ds_invariants complex_ring
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k v) m)
           (\g. ring_matrix_mul complex_ring
                  (ring_matrix_scalar complex_ring
                     (dchi(num_of_int(cyclotomic_character k q g))))
                  (r g)) =
         ds_invariants complex_ring
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k v) m) r /\
         ds_invariants_dim complex_ring
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k v) m)
           (\g. ring_matrix_mul complex_ring
                  (ring_matrix_scalar complex_ring
                     (dchi(num_of_int(cyclotomic_character k q g))))
                  (r g)) =
         ds_invariants_dim complex_ring
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k v) m) r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `q:num`;
                 `dchi:num->complex`; `p:num`; `v:A->bool`; `m:A->bool`]
    TWIST_INERTIA_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [REWRITE_TAC[ds_invariants; group_invariants; matrix_action] THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN ASM_REWRITE_TAC[ds_invariants_dim]]);;

let CYCLOTOMIC_TWIST_FROBENIUS_VALUE = prove
 (`!(k:A ring) (q:num) (dchi:num->complex) (p:num) (v:A->bool) (m:A->bool)
    (s:A->A).
     qbar_setting k /\ prime p /\ prime q /\ ~(p = q) /\
     dirichlet_character q dchi /\ valuation_lies_over k (v,m) p /\
     is_frobenius_at (subfield_generated k {},k) I (v,m) p s
     ==> dchi(num_of_int(cyclotomic_character k q s)) = dchi p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `s:A->A`] CYCLOTOMIC_CHARACTER_FROBENIUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ASM_MESON_TAC[DIVIDES_PRIME_PRIME]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `q:num` THEN
  ASM_REWRITE_TAC[CONG_LMOD; CONG_REFL]);;

let MATRIX_ACTION_SCALAR_TWIST = prove
 (`!(r:H->complex^N^N) (c:H->complex) (s:H) (x:num->complex).
     matrix_action complex_ring
       (\g. ring_matrix_mul complex_ring
              (ring_matrix_scalar complex_ring (c g)) (r g)) s x =
     SND(free_module complex_ring {i | i < dimindex(:N)}) (c s)
       (matrix_action complex_ring r s x)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!m:complex^N^N. ring_matrix complex_ring m` ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:complex^N. ring_vector complex_ring w` ASSUME_TAC THENL
   [REWRITE_TAC[ring_vector; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  REWRITE_TAC[matrix_action] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_VECTOR_MUL_SCALAR;
               COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[FREE_MODULE; unshift_vector; FUN_EQ_THM; RESTRICTION;
              IN_ELIM_THM; COMPLEX_RING_CLAUSES] THEN
  X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC LAMBDA_BETA THEN
  UNDISCH_TAC `(i:num) < dimindex(:N)` THEN ARITH_TAC);;

(* A Frobenius element at p maps the inertia invariants of r to          *)
(* themselves (inertia is normal in the decomposition group).            *)

let FROBENIUS_MATRIX_ACTION_INERTIA_INVARIANTS = prove
 (`!(k:A ring) (r:(A->A)->complex^N^N) p v m s.
     qbar_setting k /\
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group complex_ring) r /\
     prime p /\ valuation_lies_over k (v,m) p /\
     is_frobenius_at (subfield_generated k {},k) I (v,m) p s
     ==> !x. x IN ds_invariants complex_ring
                    (inertia_group (subfield_generated k {},k) I
                       (subring_generated k v) m) r
             ==> matrix_action complex_ring r s x IN
                 ds_invariants complex_ring
                    (inertia_group (subfield_generated k {},k) I
                       (subring_generated k v) m) r`,
  REWRITE_TAC[qbar_setting] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over])
      THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `s:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    INERTIA_GROUP_NORMAL_IN_DECOMPOSITION_GROUP) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN DISCH_TAC THEN
  X_GEN_TAC `x:num->complex` THEN REWRITE_TAC[ds_invariants] THEN
  SUBGOAL_THEN
   `!H:(A->A) group.
      group_carrier
       (inertia_group (subfield_generated k {},k) I
          (subring_generated k v) m) subgroup_of H
      ==> group_invariants
            (subgroup_generated H
              (group_carrier(inertia_group (subfield_generated k {},k)
                  I (subring_generated k v) m)))
            (free_module complex_ring {i | i < dimindex(:N)})
            (matrix_action complex_ring (r:(A->A)->complex^N^N)) =
          group_invariants
            (inertia_group (subfield_generated k {},k) I
               (subring_generated k v) m)
            (free_module complex_ring {i | i < dimindex(:N)})
            (matrix_action complex_ring r)`
  ASSUME_TAC THENL
   [SIMP_TAC[group_invariants; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `decomposition_group(subfield_generated k {},k) (I:A->A)
      (m INTER ring_carrier(ring_of_integers k))`) THEN
  ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  MATCH_MP_TAC GROUP_INVARIANTS_NORMAL THEN EXISTS_TAC `complex_ring` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_MODULE_MATRIX_ACTION THEN
  REWRITE_TAC[decomposition_group] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
  ASM_REWRITE_TAC[]);;

let TWIST_INVARIANTS_TRACE = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (q:num) (dchi:num->complex)
   (p:num) (v:A->bool) (m:A->bool) (s:A->A).
    qbar_setting k /\ prime p /\ prime q /\ ~(p = q) /\
    dirichlet_character q dchi /\
    group_homomorphism
     (galois_group(subfield_generated k {},k) I,
      general_linear_group complex_ring) r /\
    valuation_lies_over k (v,m) p /\
    is_frobenius_at (subfield_generated k {},k) I (v,m) p s
    ==> ds_invariants_trace complex_ring
          (inertia_group (subfield_generated k {},k) I
             (subring_generated k v) m)
          (\g. ring_matrix_mul complex_ring
                 (ring_matrix_scalar complex_ring
                    (dchi(num_of_int(cyclotomic_character k q g))))
                 (r g)) s =
        dchi p *
        ds_invariants_trace complex_ring
          (inertia_group (subfield_generated k {},k) I
             (subring_generated k v) m) r s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m:complex^2^2. ring_matrix complex_ring m` ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:complex^2. ring_vector complex_ring w` ASSUME_TAC THENL
   [REWRITE_TAC[ring_vector; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `q:num`;
                 `dchi:num->complex`; `p:num`; `v:A->bool`; `m:A->bool`]
    TWIST_INERTIA_INVARIANTS_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ds_invariants_trace] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `dchi:num->complex`; `p:num`;
                 `v:A->bool`; `m:A->bool`; `s:A->A`]
                   CYCLOTOMIC_TWIST_FROBENIUS_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `p:num`;
                 `v:A->bool`; `m:A->bool`; `s:A->A`]
                   FROBENIUS_MATRIX_ACTION_INERTIA_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `matrix_action complex_ring
      (\g. ring_matrix_mul complex_ring
             (ring_matrix_scalar complex_ring
                (dchi(num_of_int(cyclotomic_character k q g))))
             ((r:(A->A)->complex^2^2) g)) s =
    (\x. SND(submodule_generated complex_ring
              (free_module complex_ring {i | i < dimindex(:2)})
              (ds_invariants complex_ring
                (inertia_group (subfield_generated k {},k) I
                   (subring_generated k v) m) r))
            ((dchi:num->complex) p) (matrix_action complex_ring r s x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; MATRIX_ACTION_SCALAR_TWIST; SUBMODULE_GENERATED]
     THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `submodule_generated complex_ring
       (free_module complex_ring {i | i < dimindex(:2)})
       (ds_invariants complex_ring
          (inertia_group (subfield_generated k {},k) I
             (subring_generated k v) m) (r:(A->A)->complex^2^2))`;
    `matrix_action complex_ring (r:(A->A)->complex^2^2) s`;
    `(dchi:num->complex) p`] MODULE_TRACE_SMUL) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`;
                 `inertia_group (subfield_generated k {},k) I
                    (subring_generated (k:A ring) v) m`;
                 `r:(A->A)->complex^2^2`] DS_INVARIANTS_SUBMODULE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[inertia_group] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`;
                 `free_module complex_ring {i | i < dimindex(:2)}`;
                 `ds_invariants complex_ring
                    (inertia_group (subfield_generated k {},k) I
                       (subring_generated k v) m) (r:(A->A)->complex^2^2)`]
    FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
               FINITE_NUMSEG_LT; FIELD_COMPLEX_RING] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`;
                 `free_module complex_ring {i | i < dimindex(:2)}`;
                 `ds_invariants complex_ring
                    (inertia_group (subfield_generated k {},k) I
                       (subring_generated k v) m) (r:(A->A)->complex^2^2)`]
    MODULE_SUBMODULE_GENERATED) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`;
                 `free_module complex_ring {i | i < dimindex(:2)}`;
                 `ds_invariants complex_ring
                    (inertia_group (subfield_generated k {},k) I
                       (subring_generated k v) m) (r:(A->A)->complex^2^2)`]
    SUBMODULE_GENERATED_OF_SUBMODULE) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated
      (FST(free_module complex_ring {i | i < dimindex(:2)}))
      (ds_invariants complex_ring
         (inertia_group (subfield_generated k {},k) I
            (subring_generated k v) m) (r:(A->A)->complex^2^2))) =
    ds_invariants complex_ring
      (inertia_group (subfield_generated k {},k) I
         (subring_generated k v) m) r`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MP_TAC(ISPECL [`complex_ring`;
      `FST(free_module complex_ring {i | i < dimindex(:2)})`;
      `SND(free_module complex_ring {i | i < dimindex(:2)})`;
      `ds_invariants complex_ring
         (inertia_group (subfield_generated k {},k) I
            (subring_generated k v) m) (r:(A->A)->complex^2^2)`]
      SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`;
    `subgroup_generated (FST(free_module complex_ring {i | i < dimindex(:2)}))
       (ds_invariants complex_ring
          (inertia_group (subfield_generated k {},k) I
             (subring_generated k v) m) (r:(A->A)->complex^2^2))`;
    `SND(free_module complex_ring {i | i < dimindex(:2)})`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(num->complex)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:(num->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_MATRIX_ACTION THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[FST; SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[]]);;

let ARTIN_COEFF_PRIME_FROBENIUS_TRACE = prove
 (`!(k:A ring) (r:(A->A)->complex^N^N) (p:num).
     qbar_setting k /\ prime p
     ==> ?v m s.
           valuation_lies_over k (v,m) p /\
           is_frobenius_at (subfield_generated k {},k) I (v,m) p s /\
           artin_coeff k r p =
           ds_invariants_trace complex_ring
             (inertia_group (subfield_generated k {},k) I
                (subring_generated k v) m) r s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] LT_FROBENIUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^N^N`; `p:num`; `1`]
    ARTIN_COEFF_PRIME_POW) THEN
  REWRITE_TAC[EXP_1; ARITH_EQ] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^N^N`; `p:num`; `0`]
    ARTIN_COEFF_PRIME_POW_SUC) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[VSUM_SING_NUMSEG; SUB_REFL; ARTIN_COEFF_PRIME_POW_0;
              GROUP_POW_1; COMPLEX_MUL_LID; COMPLEX_MUL_RID] THEN
  ABBREV_TAC
   `vm = @(vm:(A->bool)#(A->bool)).
           ?s. valuation_lies_over k vm p /\
               is_frobenius_at (subfield_generated k {},k) I vm p s`
  THEN
  ABBREV_TAC
   `s0 = @s. is_frobenius_at (subfield_generated k {},k) I
               (vm:(A->bool)#(A->bool)) p s` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?s. valuation_lies_over k (vm:(A->bool)#(A->bool)) p /\
        is_frobenius_at (subfield_generated k {},k) I vm p s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "vm" THEN CONV_TAC SELECT_CONV THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `is_frobenius_at (subfield_generated k {},k) I
      (vm:(A->bool)#(A->bool)) p s0`
  ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`FST(vm:(A->bool)#(A->bool))`; `SND(vm:(A->bool)#(A->bool))`;
    `s0:A->A`] THEN
  ASM_REWRITE_TAC[PAIR] THEN AP_TERM_TAC THEN MATCH_MP_TAC GROUP_POW_1 THEN
  UNDISCH_TAC `is_frobenius_at (subfield_generated k {},k) I
                 (vm:(A->bool)#(A->bool)) p s0` THEN
  SPEC_TAC(`vm:(A->bool)#(A->bool)`,`vm:(A->bool)#(A->bool)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; is_frobenius_at] THEN
  SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]);;

let FROBENIUS_COSET_INERTIA = prove
 (`!(k:A ring) p v m f g.
     qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p
     ==> is_frobenius_at (subfield_generated k {},k) I (v,m) p f
     ==> is_frobenius_at (subfield_generated k {},k) I (v,m) p g
     ==> inverse f o g IN
         group_carrier(inertia_group (subfield_generated k {},k) I
                         (subring_generated k v) m)`,
  REWRITE_TAC[qbar_setting] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (ASSUME_TAC o SYM)) THEN
  ASM_REWRITE_TAC[is_frobenius_at] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP VALUATION_SUBRING_RING_OF_INTEGERS) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `f:A->A`; `g:A->A`] QBAR_FROBENIUS_COSET) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let INVARIANTS_TRACE_FROBENIUS_COSET = prove
 (`!(k:A ring) (r:(A->A)->complex^N^N) p v m f g.
     qbar_setting k /\
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group complex_ring) r /\
     prime p /\ valuation_lies_over k (v,m) p /\
     is_frobenius_at (subfield_generated k {},k) I (v,m) p f /\
     is_frobenius_at (subfield_generated k {},k) I (v,m) p g
     ==> ds_invariants_trace complex_ring
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k v) m) r g =
         ds_invariants_trace complex_ring
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k v) m) r f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `f:A->A`; `g:A->A`] FROBENIUS_COSET_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier
                 (galois_group(subfield_generated k {},k) I) /\
    (g:A->A) IN group_carrier
                 (galois_group(subfield_generated k {},k) I)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `is_frobenius_at (subfield_generated k {},k) I
                     (v,m) p (f:A->A)`;
      UNDISCH_TAC `is_frobenius_at (subfield_generated k {},k) I
                     (v,m) p (g:A->A)`] THEN
    REWRITE_TAC[is_frobenius_at] THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inverse (f:A->A) o g =
    group_mul (galois_group(subfield_generated k {},k) I)
      (group_inv (galois_group(subfield_generated k {},k) I) f) g`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
  REWRITE_TAC[ds_invariants_trace] THEN MATCH_MP_TAC MODULE_TRACE_EQ THEN
  X_GEN_TAC `x:num->complex` THEN
  MP_TAC(ISPECL [`complex_ring`;
                 `inertia_group (subfield_generated k {},k) I
                    (subring_generated (k:A ring) v) m`;
                 `r:(A->A)->complex^N^N`] DS_INVARIANTS_SUBMODULE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[inertia_group] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[SUBMODULE_GENERATED_OF_SUBMODULE; MODULE_FREE_MODULE] THEN
  REWRITE_TAC[FST] THEN
  MP_TAC(ISPECL [`complex_ring`;
      `FST(free_module complex_ring {i | i < dimindex(:N)})`;
      `SND(free_module complex_ring {i | i < dimindex(:N)})`;
      `ds_invariants complex_ring
         (inertia_group (subfield_generated k {},k) I
            (subring_generated k v) m) (r:(A->A)->complex^N^N)`]
      SUBMODULE_IMP_SUBGROUP) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[ds_invariants; group_invariants; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `g = group_mul (galois_group(subfield_generated k {},k) (I:A->A))
          f (group_mul (galois_group(subfield_generated k {},k) I)
               (group_inv (galois_group(subfield_generated k {},k) I)
                  f) g)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_MATRIX_ACTION) THEN
  REWRITE_TAC[group_module; group_action] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `matrix_action complex_ring (r:(A->A)->complex^N^N)
      (group_mul (galois_group(subfield_generated k {},k) I) f
        (group_mul (galois_group(subfield_generated k {},k) I)
           (group_inv (galois_group(subfield_generated k {},k) I) f)
           g)) x =
    matrix_action complex_ring r f
      (matrix_action complex_ring r
        (group_mul (galois_group(subfield_generated k {},k) I)
           (group_inv (galois_group(subfield_generated k {},k) I) f)
           g) x)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ASM_SIMP_TAC[]]);;

let ACTION_CONJUGATE_FIXED = prove
 (`!(G:K group) (s:B->bool) (act:K->B->B) H f x.
     group_action G s act /\ H SUBSET group_carrier G /\
     f IN group_carrier G /\ x IN s /\ (!h. h IN H ==> act h x = x)
     ==> act f x IN s /\
         !h. h IN H
             ==> act (group_mul G f (group_mul G h (group_inv G f)))
                     (act f x) = act f x`,
  REWRITE_TAC[group_action; SUBSET] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `h:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(act:K->B->B) (group_mul (G:K group) f (group_mul G h (group_inv G f)))
      (act f x) =
    act (group_mul G (group_mul G f (group_mul G h (group_inv G f))) f)
        (x:B)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G f (group_mul G h (group_inv G f))) f =
    group_mul G f (h:K)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                 GROUP_MUL_LINV; GROUP_MUL_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let ACTION_INVERSE_FIXED = prove
 (`!(G:K group) (s:B->bool) (act:K->B->B) H f y.
     group_action G s act /\ H SUBSET group_carrier G /\
     f IN group_carrier G /\ y IN s /\
     (!h. h IN H
          ==> act (group_mul G f (group_mul G h (group_inv G f))) y = y)
     ==> act (group_inv G f) y IN s /\
         !h. h IN H
             ==> act h (act (group_inv G f) y) = act (group_inv G f) y`,
  REWRITE_TAC[group_action; SUBSET] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  X_GEN_TAC `h:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(act:K->B->B) h (act (group_inv (G:K group) f) y) =
    act (group_mul G h (group_inv G f)) y`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (G:K group) h (group_inv G f) =
    group_mul G (group_inv G f)
      (group_mul G f (group_mul G h (group_inv G f)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->B->B)
      (group_mul (G:K group) (group_inv G f)
        (group_mul G f (group_mul G h (group_inv G f)))) y =
    act (group_inv G f) (act (group_mul G f (group_mul G h (group_inv G f))) y)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->B->B) (group_mul (G:K group) f (group_mul G h (group_inv G f)))
      y = y`
  SUBST1_TAC THENL [ASM_MESON_TAC[]; REFL_TAC]);;

let INVARIANTS_TRACE_CONJUGATE = prove
 (`!(G:K group) (r:K->complex^N^N) (H:K group) (H':K group) f s.
     group_homomorphism (G,general_linear_group complex_ring) r /\
     group_carrier H SUBSET group_carrier G /\
     group_carrier H' =
     IMAGE (\h. group_mul G f (group_mul G h (group_inv G f)))
           (group_carrier H) /\
     f IN group_carrier G /\ s IN group_carrier G /\
     submodule complex_ring (free_module complex_ring {i | i < dimindex(:N)})
       (ds_invariants complex_ring H r) /\
     submodule complex_ring (free_module complex_ring {i | i < dimindex(:N)})
       (ds_invariants complex_ring H' r) /\
     (!x. x IN ds_invariants complex_ring H r
          ==> matrix_action complex_ring r s x IN
              ds_invariants complex_ring H r)
     ==> ds_invariants_trace complex_ring H' r
           (group_mul G f (group_mul G s (group_inv G f))) =
         ds_invariants_trace complex_ring H r s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_MATRIX_ACTION) THEN
  REWRITE_TAC[group_module] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ds_invariants complex_ring H r
        ==> matrix_action complex_ring (r:K->complex^N^N) f x IN
            ds_invariants complex_ring H' r`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->complex` THEN
    REWRITE_TAC[ds_invariants; group_invariants; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`G:K group`;
      `group_carrier(FST(free_module complex_ring {i | i < dimindex(:N)}))`;
      `matrix_action complex_ring (r:K->complex^N^N)`;
      `group_carrier(H:K group)`; `f:K`; `x:num->complex`]
        ACTION_CONJUGATE_FIXED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ds_invariants complex_ring H' r
        ==> matrix_action complex_ring (r:K->complex^N^N) (group_inv G f) y IN
            ds_invariants complex_ring H r`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:num->complex` THEN
    REWRITE_TAC[ds_invariants; group_invariants; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`G:K group`;
      `group_carrier(FST(free_module complex_ring {i | i < dimindex(:N)}))`;
      `matrix_action complex_ring (r:K->complex^N^N)`;
      `group_carrier(H:K group)`; `f:K`; `y:num->complex`] ACTION_INVERSE_FIXED)
        THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ds_invariants complex_ring H' r
        ==> matrix_action complex_ring (r:K->complex^N^N)
              (group_mul G f (group_mul G s (group_inv G f))) y IN
            ds_invariants complex_ring H' r`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:num->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(y:num->complex) IN
      group_carrier(FST(free_module complex_ring {i | i < dimindex(:N)}))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(y:num->complex) IN ds_invariants complex_ring H' (r:K->complex^N^N)`
      THEN SIMP_TAC[ds_invariants; group_invariants; IN_ELIM_THM];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_action]) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  REWRITE_TAC[ds_invariants_trace] THEN
  MAP_EVERY (fun w ->
    MP_TAC(ISPECL [`complex_ring`;
                   `free_module complex_ring {i | i < dimindex(:N)}`; w]
      FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
                 FINITE_NUMSEG_LT; FIELD_COMPLEX_RING] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`complex_ring`;
                   `free_module complex_ring {i | i < dimindex(:N)}`; w]
      MODULE_SUBMODULE_GENERATED) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`complex_ring`;
                   `free_module complex_ring {i | i < dimindex(:N)}`; w]
      SUBMODULE_GENERATED_OF_SUBMODULE) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN SUBST_ALL_TAC)
   [`ds_invariants complex_ring (H:K group) (r:K->complex^N^N)`;
    `ds_invariants complex_ring (H':K group) (r:K->complex^N^N)`] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated
      (FST(free_module complex_ring {i | i < dimindex(:N)}))
      (ds_invariants complex_ring (H:K group) (r:K->complex^N^N))) =
    ds_invariants complex_ring H r /\
    group_carrier(subgroup_generated
      (FST(free_module complex_ring {i | i < dimindex(:N)}))
      (ds_invariants complex_ring (H':K group) r)) =
    ds_invariants complex_ring H' r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC(ISPEC `complex_ring` SUBMODULE_IMP_SUBGROUP) THEN
    EXISTS_TAC `SND(free_module complex_ring {i | i < dimindex(:N)})` THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_TRACE_ISOMORPHISM THEN
  EXISTS_TAC `matrix_action complex_ring (r:K->complex^N^N) f` THEN
  MP_TAC(ISPECL [`complex_ring`;
    `subgroup_generated (FST(free_module complex_ring {i | i < dimindex(:N)}))
       (ds_invariants complex_ring (H:K group) (r:K->complex^N^N))`;
    `SND(free_module complex_ring {i | i < dimindex(:N)})`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:(num->complex)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!m:complex^N^N. ring_matrix complex_ring m` ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  REWRITE_TAC[module_isomorphism] THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_MATRIX_ACTION THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[FST; SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[]] THEN
   NO_TAC) THENL
  [
    MATCH_MP_TAC GROUP_ISOMORPHISMS_IMP_ISOMORPHISM THEN
    EXISTS_TAC
     `matrix_action complex_ring (r:K->complex^N^N) (group_inv G f)` THEN
    REWRITE_TAC[group_isomorphisms] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!x. x IN ds_invariants complex_ring (H:K group) (r:K->complex^N^N) \/
          x IN ds_invariants complex_ring (H':K group) r
          ==> x IN group_carrier
                    (FST(free_module complex_ring {i | i < dimindex(:N)}))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ds_invariants; group_invariants; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(ISPEC `complex_ring`
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
      MAP_EVERY EXISTS_TAC
       [`SND(free_module complex_ring {i | i < dimindex(:N)})`;
        `SND(free_module complex_ring {i | i < dimindex(:N)})`] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_MATRIX_ACTION THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[FST; SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[]];
      MATCH_MP_TAC(ISPEC `complex_ring`
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
      MAP_EVERY EXISTS_TAC
       [`SND(free_module complex_ring {i | i < dimindex(:N)})`;
        `SND(free_module complex_ring {i | i < dimindex(:N)})`] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_MATRIX_ACTION THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[FST; SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[]];
      X_GEN_TAC `x:num->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(x:num->complex) IN
        group_carrier(FST(free_module complex_ring {i | i < dimindex(:N)}))`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[GROUP_MUL_LINV; GROUP_INV];
      X_GEN_TAC `x:num->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(x:num->complex) IN
        group_carrier(FST(free_module complex_ring {i | i < dimindex(:N)}))`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[GROUP_MUL_RINV; GROUP_INV]];
    X_GEN_TAC `x:num->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(x:num->complex) IN
      group_carrier(FST(free_module complex_ring {i | i < dimindex(:N)}))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(x:num->complex) IN ds_invariants complex_ring H (r:K->complex^N^N)`
      THEN SIMP_TAC[ds_invariants; group_invariants; IN_ELIM_THM];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
    SUBGOAL_THEN
     `matrix_action complex_ring (r:K->complex^N^N)
        (group_mul (G:K group) f (group_mul G s (group_inv G f)))
        (matrix_action complex_ring r f x) =
      matrix_action complex_ring r
        (group_mul G (group_mul G f (group_mul G s (group_inv G f))) f) x`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (G:K group) (group_mul G f (group_mul G s (group_inv G f))) f =
      group_mul G f s`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                   GROUP_MUL_LINV; GROUP_MUL_RID];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let INVARIANTS_TRACE_FROBENIUS_INDEPENDENT = prove
 (`!(k:A ring) (r:(A->A)->complex^N^N) p v m v' m' s s'.
     qbar_setting k /\
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group complex_ring) r /\
     prime p /\
     valuation_lies_over k (v,m) p /\ valuation_lies_over k (v',m') p /\
     is_frobenius_at (subfield_generated k {},k) I (v,m) p s /\
     is_frobenius_at (subfield_generated k {},k) I (v',m') p s'
     ==> ds_invariants_trace complex_ring
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k v') m') r s' =
         ds_invariants_trace complex_ring
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k v) m) r s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `valuation_subring k (v:A->bool) /\
    maximal_ideal (subring_generated k v) (m:A->bool) /\
    valuation_subring k (v':A->bool) /\
    maximal_ideal (subring_generated k v') (m':A->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_lies_over]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `v':A->bool`; `m':A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `v':A->bool`; `m':A->bool`]
    QBAR_VALUATION_SUBRING_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `v':A->bool`; `m':A->bool`; `f:A->A`; `s:A->A`; `p:num`]
    IS_FROBENIUS_AT_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^N^N`; `p:num`;
                 `v':A->bool`; `m':A->bool`; `(f:A->A) o s o inverse f`;
                 `s':A->A`] INVARIANTS_TRACE_FROBENIUS_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) o s o inverse f =
    group_mul (galois_group(subfield_generated k {},k) I) f
      (group_mul (galois_group(subfield_generated k {},k) I) s
         (group_inv (galois_group(subfield_generated k {},k) I) f))`
  SUBST1_TAC THENL [REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC INVARIANTS_TRACE_CONJUGATE THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
    NO_TAC;
    REWRITE_TAC[GALOIS_GROUP] THEN
    MATCH_MP_TAC INERTIA_GROUP_VALUATION_CONJUGATE THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    UNDISCH_TAC `is_frobenius_at (subfield_generated k {},k) I
                   (v,m) p (s:A->A)` THEN
    REWRITE_TAC[is_frobenius_at] THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN NO_TAC;
    MATCH_MP_TAC DS_INVARIANTS_SUBMODULE THEN REWRITE_TAC[inertia_group] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    MATCH_MP_TAC FROBENIUS_MATRIX_ACTION_INERTIA_INVARIANTS THEN EXISTS_TAC
      `p:num` THEN
    ASM_REWRITE_TAC[] THEN NO_TAC]);;

let POWSER_CARRIER_UNIV = prove
 (`!(f:(1->num)->complex). f IN ring_carrier(powser_ring complex_ring (:1))`,
  REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
              COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE] THEN
  MESON_TAC[FINITE_SUBSET; FINITE_1; SUBSET_UNIV]);;

let TWISTED_EULER_SERIES_EQ = prove
 (`!(dchi:num->complex) (aq:num->complex) (eps:num->complex) (q:num) (p:num)
    (S:(1->num)->complex).
     dirichlet_character q dchi /\ prime p /\ aq 1 = Cx(&1) /\
     (!n. aq(p * n) +
          eps p * (if p divides n then aq(n DIV p) else Cx(&0)) =
          aq p * aq n) /\
     ring_mul (powser_ring complex_ring (:1))
       (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
         (poly_add complex_ring
           (poly_mul complex_ring
              (poly_const complex_ring (--(dchi p * aq p)))
              (poly_var complex_ring one))
           (poly_mul complex_ring
              (poly_const complex_ring (dchi p pow 2 * eps p))
              (poly_pow complex_ring (poly_var complex_ring one) 2))))
       S =
     ring_1(powser_ring complex_ring (:1))
     ==> S = (\m:1->num. dchi(p EXP m one) * aq(p EXP m one))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`eps:num->complex`; `aq:num->complex`; `dchi:num->complex`;
                 `q:num`; `p:num`] TWISTED_COEFF_EULER_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_inv (powser_ring complex_ring (:1))
     (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
       (poly_add complex_ring
         (poly_mul complex_ring
            (poly_const complex_ring (--((dchi:num->complex) p * aq p)))
            (poly_var complex_ring one))
         (poly_mul complex_ring
            (poly_const complex_ring (dchi p pow 2 * (eps:num->complex) p))
            (poly_pow complex_ring (poly_var complex_ring one) 2))))` THEN
  CONJ_TAC THENL [CONV_TAC SYM_CONV; ALL_TAC] THEN
  MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[POWSER_CARRIER_UNIV]);;

let TWISTED_ARTIN_TRACE_OFF_PRIME = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (q:num) (dchi:num->complex)
    (aq:num->complex) (eps:num->complex) (p:num) (v:A->bool) (m:A->bool)
    (s:A->A).
     qbar_setting k /\ prime p /\ prime q /\ ~(p = q) /\
     dirichlet_character q dchi /\
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group complex_ring) r /\
     aq 1 = Cx(&1) /\
     (!n. aq(p * n) +
          eps p * (if p divides n then aq(n DIV p) else Cx(&0)) =
          aq p * aq n) /\
     ring_mul (powser_ring complex_ring (:1))
       (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
         (poly_add complex_ring
           (poly_mul complex_ring
              (poly_const complex_ring (--(dchi p * aq p)))
              (poly_var complex_ring one))
           (poly_mul complex_ring
              (poly_const complex_ring (dchi p pow 2 * eps p))
              (poly_pow complex_ring (poly_var complex_ring one) 2))))
       (\m:1->num. artin_coeff k
          (\g. ring_matrix_mul complex_ring
                 (ring_matrix_scalar complex_ring
                    (dchi(num_of_int(cyclotomic_character k q g))))
                 (r g)) (p EXP m one)) =
     ring_1(powser_ring complex_ring (:1)) /\
     valuation_lies_over k (v,m) p /\
     is_frobenius_at (subfield_generated k {},k) I (v,m) p s
     ==> ds_invariants_trace complex_ring
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k v) m) r s = aq p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`dchi:num->complex`; `aq:num->complex`; `eps:num->complex`;
                 `q:num`; `p:num`;
    `\m:1->num. artin_coeff (k:A ring)
       (\g. ring_matrix_mul complex_ring
              (ring_matrix_scalar complex_ring
                 ((dchi:num->complex)(num_of_int(cyclotomic_character k q g))))
              ((r:(A->A)->complex^2^2) g)) (p EXP m one)`]
                TWISTED_EULER_SERIES_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o C AP_THM `\i:1. 1`) THEN REWRITE_TAC[EXP_1] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `\g. ring_matrix_mul complex_ring
           (ring_matrix_scalar complex_ring
              ((dchi:num->complex)(num_of_int(cyclotomic_character k q g))))
           ((r:(A->A)->complex^2^2) g)`; `p:num`]
             ARTIN_COEFF_PRIME_FROBENIUS_TRACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:A->bool` (X_CHOOSE_THEN `m0:A->bool`
    (X_CHOOSE_THEN `s0:A->A` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `q:num`;
                 `dchi:num->complex`; `p:num`; `v0:A->bool`; `m0:A->bool`;
                 `s0:A->A`] TWIST_INVARIANTS_TRACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `p:num`;
                 `v0:A->bool`; `m0:A->bool`; `v:A->bool`; `m:A->bool`;
                 `s0:A->A`; `s:A->A`] INVARIANTS_TRACE_FROBENIUS_INDEPENDENT)
                   THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~((dchi:num->complex) p = Cx(&0))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`q:num`; `dchi:num->complex`; `p:num`]
      DIRICHLET_CHARACTER_EQ_0) THEN
    ASM_SIMP_TAC[DISTINCT_PRIME_COPRIME];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `(dchi:num->complex) p * aq p`)) THEN
  ASM_REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL] THEN MESON_TAC[]);;

let INVARIANTS_FULL_DIM_TRIVIAL = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (v:A->bool) (m:A->bool) (s:A->A).
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group complex_ring) r /\
     ds_invariants_dim complex_ring
       (inertia_group (subfield_generated k {},k) I
          (subring_generated k v) m) r = 2 /\
     s IN group_carrier
            (inertia_group (subfield_generated k {},k) I
               (subring_generated k v) m)
     ==> r s = group_id(general_linear_group complex_ring)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC DS_INVARIANTS_DIM_FULL THEN
  EXISTS_TAC `inertia_group (subfield_generated k {},k) I
                (subring_generated (k:A ring) v) m` THEN
  ASM_REWRITE_TAC[DIMINDEX_2; FIELD_COMPLEX_RING] THEN
  REWRITE_TAC[inertia_group] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
  ASM_REWRITE_TAC[]);;

let DET_FROBENIUS_COSET_INDEPENDENT = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) p v m v' m' s s'.
     qbar_setting k /\
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group complex_ring) r /\
     prime p /\
     valuation_lies_over k (v,m) p /\ valuation_lies_over k (v',m') p /\
     is_frobenius_at (subfield_generated k {},k) I (v,m) p s /\
     is_frobenius_at (subfield_generated k {},k) I (v',m') p s' /\
     (!h. h IN group_carrier
            (inertia_group (subfield_generated k {},k) I
               (subring_generated k v') m')
          ==> r h = group_id(general_linear_group complex_ring))
     ==> ring_matrix_det complex_ring (r s') =
         ring_matrix_det complex_ring (r s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `valuation_subring k (v:A->bool) /\
    maximal_ideal (subring_generated k v) (m:A->bool) /\
    valuation_subring k (v':A->bool) /\
    maximal_ideal (subring_generated k v') (m':A->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_lies_over]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `v':A->bool`; `m':A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `v':A->bool`; `m':A->bool`]
    QBAR_VALUATION_SUBRING_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `v':A->bool`; `m':A->bool`; `f:A->A`; `s:A->A`; `p:num`]
    IS_FROBENIUS_AT_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!(vm:(A->bool)#(A->bool)) (x:A->A).
      is_frobenius_at (subfield_generated (k:A ring) {},k) I vm p x
           ==> x IN group_carrier
                 (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; is_frobenius_at] THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v':A->bool`; `m':A->bool`;
                 `(f:A->A) o s o inverse f`; `s':A->A`] FROBENIUS_COSET_INERTIA)
                   THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `g = (f:A->A) o s o inverse f` THEN
  SUBGOAL_THEN
   `group_mul (galois_group(subfield_generated k {},k) I)
      (group_inv (galois_group(subfield_generated k {},k) I) g)
      (s':A->A) IN
    group_carrier(inertia_group (subfield_generated k {},k) I
                    (subring_generated k v') m')`
  ASSUME_TAC THENL
   [REWRITE_TAC[GALOIS_GROUP] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:A->A) IN group_carrier
       (galois_group(subfield_generated k {},k) I) /\
    (s':A->A) IN group_carrier
       (galois_group(subfield_generated k {},k) I) /\
    (s:A->A) IN group_carrier
       (galois_group(subfield_generated k {},k) I)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ASSUME `group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group complex_ring) (r:(A->A)->complex^2^2)`) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(r:(A->A)->complex^2^2) s' = r g` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `group_mul (galois_group(subfield_generated k {},k) I)
        (group_inv (galois_group(subfield_generated k {},k) I) g)
        (s':A->A)` o check (fun th -> free_in `m':A->bool` (concl th))) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    DISCH_THEN(MP_TAC o AP_TERM
      `group_mul (general_linear_group complex_ring)
                 ((r:(A->A)->complex^2^2) g)`) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID;
                 GROUP_MUL_RID; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:A->A) =
    group_mul (galois_group(subfield_generated k {},k) I) f
      (group_mul (galois_group(subfield_generated k {},k) I) s
         (group_inv (galois_group(subfield_generated k {},k) I) f))`
  SUBST1_TAC THENL [EXPAND_TAC "g" THEN REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC RING_MATRIX_DET_CONJUGATE THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> ring_matrix complex_ring ((r:(A->A)->complex^2^2) x) /\
            ring_unit complex_ring (ring_matrix_det complex_ring (r x))`
  (fun th -> ASM_SIMP_TAC[th]) THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A->A` o check (fun th ->
    can (find_term ((=) `group_carrier(general_linear_group complex_ring):
                         (complex^2^2)->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

let DET_FROBENIUS_ARTIN_COEFF = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (p:num) (v:A->bool) (m:A->bool)
    (s:A->A).
     qbar_setting k /\
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group complex_ring) r /\
     prime p /\
     (!v m h. valuation_lies_over k (v,m) p /\
              h IN group_carrier
                     (inertia_group (subfield_generated k {},k) I
                        (subring_generated k v) m)
              ==> r h = group_id(general_linear_group complex_ring)) /\
     valuation_lies_over k (v,m) p /\
     is_frobenius_at (subfield_generated k {},k) I (v,m) p s
     ==> ring_matrix_det complex_ring (r s) =
         artin_coeff k r p pow 2 - artin_coeff k r (p EXP 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] LT_FROBENIUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `p:num`; `1`]
    ARTIN_COEFF_PRIME_POW) THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `p:num`; `2`]
    ARTIN_COEFF_PRIME_POW) THEN
  REWRITE_TAC[EXP_1; ARITH_EQ] THEN ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `p:num`; `0`]
    ARTIN_COEFF_PRIME_POW_SUC) THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `p:num`; `1`]
    ARTIN_COEFF_PRIME_POW_SUC) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[TWO; ONE; VSUM_CLAUSES_NUMSEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[VSUM_SING_NUMSEG; ARTIN_COEFF_PRIME_POW_0; COMPLEX_MUL_LID;
              COMPLEX_MUL_RID; SUB_REFL] THEN
  ABBREV_TAC
   `vm = @(vm:(A->bool)#(A->bool)).
           ?s. valuation_lies_over k vm p /\
               is_frobenius_at (subfield_generated k {},k) I vm p s`
  THEN
  ABBREV_TAC
   `s0 = @s. is_frobenius_at (subfield_generated k {},k) I
               (vm:(A->bool)#(A->bool)) p s` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `?s. valuation_lies_over k (vm:(A->bool)#(A->bool)) p /\
        is_frobenius_at (subfield_generated k {},k) I vm p s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "vm" THEN CONV_TAC SELECT_CONV THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `is_frobenius_at (subfield_generated k {},k) I
      (vm:(A->bool)#(A->bool)) p s0`
  ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `valuation_lies_over k (FST(vm:(A->bool)#(A->bool)),SND vm) p /\
    is_frobenius_at (subfield_generated k {},k) I
      (FST(vm:(A->bool)#(A->bool)),SND vm) p s0`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!vm' (x:A->A).
      is_frobenius_at (subfield_generated (k:A ring) {},k) I vm' p x
      ==> x IN group_carrier
                 (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; is_frobenius_at] THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(s0:A->A) IN group_carrier
       (galois_group(subfield_generated k {},k) I) /\
    (s:A->A) IN group_carrier
       (galois_group(subfield_generated k {},k) I)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ds_invariants_trace complex_ring
          (inertia_group (subfield_generated k {},k) I
             (subring_generated k (FST(vm:(A->bool)#(A->bool)))) (SND vm))
          r (group_pow (galois_group(subfield_generated k {},k) I)
               s0 i) =
        ring_matrix_trace complex_ring
          (group_pow (general_linear_group complex_ring)
             ((r:(A->A)->complex^2^2) s0) i)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`;
      `galois_group(subfield_generated k {},k) (I:A->A)`;
      `inertia_group (subfield_generated k {},k) I
         (subring_generated k (FST(vm:(A->bool)#(A->bool)))) (SND vm)`;
      `r:(A->A)->complex^2^2`;
      `group_pow (galois_group(subfield_generated k {},k) I)
         (s0:A->A) i`] DS_INVARIANTS_TRACE_TRIVIAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW] THEN REPEAT CONJ_TAC THEN
      FIRST [REWRITE_TAC[COMPLEX_RING_CLAUSES; CX_INJ] THEN REAL_ARITH_TAC;
             ASM_MESON_TAC[]];
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix complex_ring ((r:(A->A)->complex^2^2) s0)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group complex_ring) (r:(A->A)->complex^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `s0:A->A` o CONJUNCT1) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPEC `(r:(A->A)->complex^2^2) s0` MATRIX2_TRACE_POW_RECURSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `0`))) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `p:num`;
                 `FST(vm:(A->bool)#(A->bool))`; `SND(vm:(A->bool)#(A->bool))`;
                 `v:A->bool`; `m:A->bool`; `s0:A->A`; `s:A->A`]
    DET_FROBENIUS_COSET_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[COMPLEX_VEC_0; COMPLEX_ADD_LID]) THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ADD_LID] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    free_in `artin_coeff_prime_pow (k:A ring) (r:(A->A)->complex^2^2) p 2`
            (concl th) ||
    free_in `artin_coeff_prime_pow (k:A ring) (r:(A->A)->complex^2^2) p 1`
            (concl th) ||
    free_in `group_pow (general_linear_group complex_ring)
                  ((r:(A->A)->complex^2^2) s0) 2` (concl th) ||
    free_in `group_pow (general_linear_group complex_ring)
                  ((r:(A->A)->complex^2^2) s0) 1` (concl th)))) THEN
  CONV_TAC COMPLEX_RING);;

let EULER_FACTOR_DEGREE_LE_1 = prove
 (`!(u:complex) (v:complex).
     (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
       (poly_add complex_ring
         (poly_mul complex_ring (poly_const complex_ring (--u))
            (poly_var complex_ring one))
         (poly_mul complex_ring (poly_const complex_ring v)
            (poly_pow complex_ring (poly_var complex_ring one) 2)))) IN
     ring_carrier(poly_ring complex_ring (:1)) /\
     (~(v = Cx(&0))
      ==> poly_deg complex_ring
          (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
       (poly_add complex_ring
         (poly_mul complex_ring (poly_const complex_ring (--u))
            (poly_var complex_ring one))
         (poly_mul complex_ring (poly_const complex_ring v)
            (poly_pow complex_ring (poly_var complex_ring one) 2)))) = 2) /\
     (v = Cx(&0)
      ==> poly_deg complex_ring
          (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
       (poly_add complex_ring
         (poly_mul complex_ring (poly_const complex_ring (--u))
            (poly_var complex_ring one))
         (poly_mul complex_ring (poly_const complex_ring v)
            (poly_pow complex_ring (poly_var complex_ring one) 2)))) <= 1)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `QQ = poly_add complex_ring (poly_const complex_ring (Cx(&1)))
          (poly_add complex_ring
            (poly_mul complex_ring (poly_const complex_ring (--u))
               (poly_var complex_ring one))
            (poly_mul complex_ring (poly_const complex_ring (v:complex))
               (poly_pow complex_ring (poly_var complex_ring one) 2)))
         :(1->num)->complex` THEN
  SUBGOAL_THEN
   `!d. coeff d (QQ:(1->num)->complex) =
        if d = 0 then Cx(&1) else if d = 1 then --(u:complex)
        else if d = 2 then (v:complex) else Cx(&0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "QQ" THEN
    REWRITE_TAC[COEFF_POLY_ADD; COEFF_POLY_CONST] THEN
    SIMP_TAC[COEFF_POLY_LMUL; RING_POWERSERIES_VAR; RING_POWERSERIES_POW;
             COMPLEX_RING_CLAUSES; IN_UNIV; COEFF_POLY_VAR;
             COEFF_POLY_VARPOW] THEN
    MAP_EVERY ASM_CASES_TAC [`d = 0`; `d = 1`; `d = 2`] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial complex_ring (QQ:(1->num)->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "QQ" THEN
    REPEAT((MATCH_MP_TAC RING_POLYNOMIAL_ADD ORELSE
            MATCH_MP_TAC RING_POLYNOMIAL_MUL ORELSE
            MATCH_MP_TAC RING_POLYNOMIAL_POW) THEN REPEAT CONJ_TAC) THEN
    REWRITE_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR;
                COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV];
    DISCH_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[POLY_DEG_LE_COEFF_EQ; COMPLEX_RING_CLAUSES] THEN
      X_GEN_TAC `d:num` THEN
      MAP_EVERY ASM_CASES_TAC [`d = 0`; `d = 1`; `d = 2`] THEN
      ASM_REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[POLY_DEG_GE_COEFF_EQ; COMPLEX_RING_CLAUSES] THEN
      DISJ2_TAC THEN EXISTS_TAC `2` THEN ASM_REWRITE_TAC[ARITH; LE_REFL]];
    DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_DEG_LE_COEFF_EQ; COMPLEX_RING_CLAUSES] THEN
    X_GEN_TAC `d:num` THEN
    MAP_EVERY ASM_CASES_TAC [`d = 0`; `d = 1`; `d = 2`] THEN
    ASM_REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC]);;

let DS_LIFT48_CLAUSE_C3_AT_PRIME = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (q:num) (dchi:num->complex)
   (aq:num->complex) (eps:num->complex) (l:num) (v:A->bool) (m:A->bool).
    qbar_setting k /\ prime l /\ prime q /\ ~(l = q) /\
    dirichlet_character q dchi /\
    group_homomorphism
     (galois_group(subfield_generated k {},k) I,
      general_linear_group complex_ring) r /\
    group_homomorphism
     (galois_group(subfield_generated k {},k) I,
      general_linear_group complex_ring)
     (\g. ring_matrix_mul complex_ring
            (ring_matrix_scalar complex_ring
               (dchi(num_of_int(cyclotomic_character k q g))))
            (r g)) /\
    FINITE(IMAGE
     (\g. ring_matrix_mul complex_ring
            (ring_matrix_scalar complex_ring
               (dchi(num_of_int(cyclotomic_character k q g))))
            (r g))
     (group_carrier(galois_group(subfield_generated k {},k) I))) /\
    aq 1 = Cx(&1) /\
    (!n. aq(l * n) +
         eps l * (if l divides n then aq(n DIV l) else Cx(&0)) =
         aq l * aq n) /\
    eps l = Cx(&0) /\
    ring_mul (powser_ring complex_ring (:1))
      (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
        (poly_add complex_ring
          (poly_mul complex_ring
             (poly_const complex_ring (--(dchi l * aq l)))
             (poly_var complex_ring one))
          (poly_mul complex_ring
             (poly_const complex_ring (dchi l pow 2 * eps l))
             (poly_pow complex_ring (poly_var complex_ring one) 2))))
      (\m:1->num. artin_coeff k
         (\g. ring_matrix_mul complex_ring
                (ring_matrix_scalar complex_ring
                   (dchi(num_of_int(cyclotomic_character k q g))))
                (r g)) (l EXP m one)) =
    ring_1(powser_ring complex_ring (:1)) /\
    valuation_lies_over k (v,m) l
    ==> ds_invariants_dim complex_ring
          (inertia_group (subfield_generated k {},k) I
             (subring_generated k v) m) r < 2 /\
        (!s. is_frobenius_at (subfield_generated k {},k) I (v,m) l s
             ==> (!x. x IN ds_invariants complex_ring
                            (inertia_group
                               (subfield_generated k {},k) I
                               (subring_generated k v) m) r
                      ==> matrix_action complex_ring r s x IN
                          ds_invariants complex_ring
                            (inertia_group
                               (subfield_generated k {},k) I
                               (subring_generated k v) m) r) /\
                 aq l =
                 ds_invariants_trace complex_ring
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) m) r s)`,
  LABEL_TAC "T3" ARTIN_EULER_FACTOR_DEGREE THEN REPEAT GEN_TAC THEN STRIP_TAC
    THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `q:num`;
                 `dchi:num->complex`; `l:num`; `v:A->bool`; `m:A->bool`]
    TWIST_INERTIA_INVARIANTS_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`dchi(l:num) * (aq:num->complex) l`;
                   `dchi(l:num) pow 2 * (eps:num->complex) l`]
                     EULER_FACTOR_DEGREE_LE_1) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      if can (find_term (fun t -> try fst(dest_const t) = "artin_coeff"
                                  with Failure _ -> false)) (concl th)
      then ASSUME_TAC(REWRITE_RULE[ASSUME `(eps:num->complex) l = Cx(&0)`;
                                   COMPLEX_MUL_RZERO] th)
      else NO_TAC) THEN
    SUBGOAL_THEN
     `poly_deg complex_ring
       (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
          (poly_add complex_ring
            (poly_mul complex_ring
               (poly_const complex_ring (--((dchi:num->complex) l * aq l)))
               (poly_var complex_ring one))
            (poly_mul complex_ring
               (poly_const complex_ring (Cx(&0)))
               (poly_pow complex_ring (poly_var complex_ring one) 2)))) =
      ds_invariants_dim complex_ring
       (inertia_group (subfield_generated k {},k) I
          (subring_generated k v) m)
       (\g. ring_matrix_mul complex_ring
              (ring_matrix_scalar complex_ring
                 (dchi(num_of_int(cyclotomic_character k q g))))
              ((r:(A->A)->complex^2^2) g))`
    (SUBST1_TAC o SYM) THENL
     [USE_THEN "T3" MATCH_MP_TAC THEN EXISTS_TAC `l:num` THEN
      ASM_REWRITE_TAC[];
      ASM_ARITH_TAC];
    X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FROBENIUS_MATRIX_ACTION_INERTIA_INVARIANTS THEN EXISTS_TAC
       `l:num` THEN
      ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC TWISTED_ARTIN_TRACE_OFF_PRIME THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `dchi:num->complex`; `eps:num->complex`]
      THEN
      ASM_REWRITE_TAC[]]]);;

let DS_LIFT48_CLAUSE_C1_AT_PRIME = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (q:num) (dchi:num->complex)
   (aq:num->complex) (eps:num->complex) (l:num).
    qbar_setting k /\ prime l /\ prime q /\ ~(l = q) /\
    dirichlet_character q dchi /\
    group_homomorphism
     (galois_group(subfield_generated k {},k) I,
      general_linear_group complex_ring) r /\
    group_homomorphism
     (galois_group(subfield_generated k {},k) I,
      general_linear_group complex_ring)
     (\g. ring_matrix_mul complex_ring
            (ring_matrix_scalar complex_ring
               (dchi(num_of_int(cyclotomic_character k q g))))
            (r g)) /\
    FINITE(IMAGE
     (\g. ring_matrix_mul complex_ring
            (ring_matrix_scalar complex_ring
               (dchi(num_of_int(cyclotomic_character k q g))))
            (r g))
     (group_carrier(galois_group(subfield_generated k {},k) I))) /\
    aq 1 = Cx(&1) /\
    (!n. aq(l * n) +
         eps l * (if l divides n then aq(n DIV l) else Cx(&0)) =
         aq l * aq n) /\
    ~(eps l = Cx(&0)) /\
    ring_mul (powser_ring complex_ring (:1))
      (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
        (poly_add complex_ring
          (poly_mul complex_ring
             (poly_const complex_ring (--(dchi l * aq l)))
             (poly_var complex_ring one))
          (poly_mul complex_ring
             (poly_const complex_ring (dchi l pow 2 * eps l))
             (poly_pow complex_ring (poly_var complex_ring one) 2))))
      (\m:1->num. artin_coeff k
         (\g. ring_matrix_mul complex_ring
                (ring_matrix_scalar complex_ring
                   (dchi(num_of_int(cyclotomic_character k q g))))
                (r g)) (l EXP m one)) =
    ring_1(powser_ring complex_ring (:1))
    ==> !v m. valuation_lies_over k (v,m) l
              ==> (!s. s IN group_carrier
                              (inertia_group
                                 (subfield_generated k {},k) I
                                 (subring_generated k v) m)
                       ==> r s =
                           group_id(general_linear_group complex_ring)) /\
                  (!s. is_frobenius_at
                         (subfield_generated k {},k) I (v,m) l s
                       ==> aq l = ring_matrix_trace complex_ring (r s) /\
                           eps l = ring_matrix_det complex_ring (r s))`,
  LABEL_TAC "T3" ARTIN_EULER_FACTOR_DEGREE THEN REPEAT GEN_TAC THEN STRIP_TAC
    THEN
  SUBGOAL_THEN `~((dchi:num->complex) l = Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0; PRIME_COPRIME_EQ;
                  DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(v:A->bool) m. valuation_lies_over k (v,m) l
          ==> !s. s IN group_carrier
                    (inertia_group (subfield_generated k {},k) I
                       (subring_generated k v) m)
                  ==> (r:(A->A)->complex^2^2) s =
                      group_id(general_linear_group complex_ring)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN
    DISCH_TAC THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC INVARIANTS_FULL_DIM_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `q:num`;
                   `dchi:num->complex`; `l:num`; `v:A->bool`; `m:A->bool`]
      TWIST_INERTIA_INVARIANTS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MP_TAC(ISPECL [`dchi(l:num) * (aq:num->complex) l`;
                   `dchi(l:num) pow 2 * (eps:num->complex) l`]
                     EULER_FACTOR_DEGREE_LE_1) THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; ARITH_EQ] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `poly_deg complex_ring
       (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
        (poly_add complex_ring
          (poly_mul complex_ring
             (poly_const complex_ring (--((dchi:num->complex) l * aq l)))
             (poly_var complex_ring one))
          (poly_mul complex_ring
             (poly_const complex_ring (dchi l pow 2 * (eps:num->complex) l))
             (poly_pow complex_ring (poly_var complex_ring one) 2)))) =
      ds_invariants_dim complex_ring
       (inertia_group (subfield_generated k {},k) I
          (subring_generated k v) m) (\g. ring_matrix_mul complex_ring
             (ring_matrix_scalar complex_ring
                (dchi(num_of_int(cyclotomic_character k q g))))
             ((r:(A->A)->complex^2^2) g))`
    (fun th -> ASM_SMT_TAC[th]) THEN
    USE_THEN "T3" MATCH_MP_TAC THEN EXISTS_TAC `l:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(v:A->bool) m s.
      valuation_lies_over k (v,m) l /\
      is_frobenius_at (subfield_generated k {},k) I (v,m) l s
      ==> aq l = ring_matrix_trace complex_ring
                   ((r:(A->A)->complex^2^2) s)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `s:A->A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(s:A->A) IN group_carrier
       (galois_group(subfield_generated k {},k) I)` ASSUME_TAC THENL
     [UNDISCH_TAC `is_frobenius_at (subfield_generated k {},k) I
                     (v,m) l (s:A->A)` THEN
      REWRITE_TAC[is_frobenius_at] THEN
      SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `q:num`;
                   `dchi:num->complex`; `aq:num->complex`; `eps:num->complex`;
                   `l:num`; `v:A->bool`; `m:A->bool`; `s:A->A`]
      TWISTED_ARTIN_TRACE_OFF_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC DS_INVARIANTS_TRACE_TRIVIAL THEN
    EXISTS_TAC `galois_group(subfield_generated k {},k) (I:A->A)` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[COMPLEX_RING_CLAUSES; CX_INJ] THEN
    REPEAT CONJ_TAC THEN FIRST [REAL_ARITH_TAC; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`;
                 `\g. ring_matrix_mul complex_ring
             (ring_matrix_scalar complex_ring
                (dchi(num_of_int(cyclotomic_character k q g))))
             ((r:(A->A)->complex^2^2) g)`; `q:num`;
                 `dchi:num->complex`; `l:num`; `(aq:num->complex) l`;
                 `ring_matrix_det complex_ring ((r:(A->A)->complex^2^2) s)`]
    TWIST_FROBENIUS_TRACE_DET) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v1:A->bool`; `m1:A->bool`] THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `s1:A->A` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `l:num`;
                   `v1:A->bool`; `m1:A->bool`; `v:A->bool`; `m:A->bool`;
                   `s1:A->A`; `s:A->A`] DET_FROBENIUS_COSET_INDEPENDENT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]];
    DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`] o check (fun th ->
    can (find_term ((=) `(dchi:num->complex) l pow 2`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:A->A` o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `\g. ring_matrix_mul complex_ring
             (ring_matrix_scalar complex_ring
                (dchi(num_of_int(cyclotomic_character k q g))))
             ((r:(A->A)->complex^2^2) g)`; `l:num`; `v:A->bool`; `m:A->bool`;
                 `s:A->A`] DET_FROBENIUS_ARTIN_COEFF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`v1:A->bool`; `m1:A->bool`; `h:A->A`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`v1:A->bool`; `m1:A->bool`] o
      check (fun th ->
        can (find_term ((=) `(dchi:num->complex) l pow 2`)) (concl th)))
    THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `h:A->A` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`dchi:num->complex`; `aq:num->complex`; `eps:num->complex`;
                 `q:num`; `l:num`;
                 `\m:1->num. artin_coeff k (\g. ring_matrix_mul complex_ring
             (ring_matrix_scalar complex_ring
                (dchi(num_of_int(cyclotomic_character k q g))))
             ((r:(A->A)->complex^2^2) g)) (l EXP m one)`]
    TWISTED_EULER_SERIES_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(BETA_RULE(AP_THM th `\x:1. 1`)) THEN
                       MP_TAC(BETA_RULE(AP_THM th `\x:1. 2`))) THEN
  REWRITE_TAC[EXP_1; EXP_2] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num` o check (fun th ->
    is_forall(concl th) && free_in `eps:num->complex` (concl th) &&
    not (can (find_term (fun t -> try fst(dest_const t) =
      "artin_coeff" with Failure _ -> false)) (concl th)))) THEN
  REWRITE_TAC[DIVIDES_REFL] THEN
  SIMP_TAC[DIV_REFL; PRIME_IMP_NZ; ASSUME `prime(l:num)`;
           ASSUME `(aq:num->complex) 1 = Cx(&1)`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `dchi:num->complex`; `l:num`; `l:num`]
    DIRICHLET_CHARACTER_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(BETA_RULE o REWRITE_RULE[EXP_2]) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in
    let c' = if is_neg c then dest_neg c else c in
    is_eq c' && type_of(lhs c') = `:complex` &&
    not (can (find_term is_forall) c')))) THEN
  CONV_TAC COMPLEX_FIELD);;

let TWIST_UNRAMIFIED_OFF_LEVEL = prove
 (`!(k:A ring) (rt:(A->A)->complex^2^2) (A1:num) (A2:num) (p:num) (q:num)
    (v:A->bool) (m:A->bool).
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group complex_ring) rt /\
     FINITE(IMAGE rt (group_carrier
                       (galois_group(subfield_generated k {},k) I))) /\
     prime p /\ ~(p = q) /\ valuation_lies_over k (v,m) p /\
     ~(p divides A1) /\ ~(p divides A2) /\
     ~(p divides CARD(IMAGE rt (group_carrier
                (galois_group(subfield_generated k {},k) I)))) /\
     (!l v m.
        prime l /\ ~(l = q) /\ valuation_lies_over k (v,m) l /\
        coprime(CARD(IMAGE rt
                 (group_carrier
                   (inertia_group
                      (subfield_generated k {},k) I
                      (subring_generated k v) m))),l)
        ==> index l A1 +
            ds_invariants_dim complex_ring
              (inertia_group (subfield_generated k {},k) I
                 (subring_generated k v) m) rt =
            2 + index l A2)
     ==> !s. s IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> rt s = ring_matrix_1 complex_ring`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`]) THEN
  ASM_SIMP_TAC[INDEX_ZERO; ADD_CLAUSES] THEN ANTS_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `~(p divides CARD(IMAGE (rt:(A->A)->complex^2^2)
         (group_carrier
           (galois_group(subfield_generated k {},k) I))))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
    EXISTS_TAC
     `CARD(IMAGE (rt:(A->A)->complex^2^2)
        (group_carrier
          (inertia_group (subfield_generated k {},k) I
             (subring_generated k v) m)))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_IMAGE_SUBGROUP_DIVIDES THEN
    ASM_REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED];
    DISCH_TAC] THEN
  MATCH_MP_TAC DS_INVARIANTS_DIM_FULL THEN
  EXISTS_TAC
   `inertia_group (subfield_generated k {},k) I
      (subring_generated (k:A ring) v) m` THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; DIMINDEX_2] THEN
  REWRITE_TAC[inertia_group] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
  ASM_REWRITE_TAC[]);;

let TWISTED_A_SIDE_EULER_NORM = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (q:num) (dchi:num->complex)
    (rt:(A->A)->complex^2^2) (aq:num->complex) (eps:num->complex)
    (S:num->bool) (N0:num) (A1:num) (A2:num).
     qbar_setting k /\ prime q /\ dirichlet_character q dchi /\
     group_homomorphism(galois_group(subfield_generated k {},k) I,
                        general_linear_group complex_ring) r /\
     FINITE(IMAGE r (group_carrier(galois_group(subfield_generated k {},k)
       I))) /\
     rt = (\g. ring_matrix_mul complex_ring
                 (ring_matrix_scalar complex_ring
                    (dchi(num_of_int(cyclotomic_character k q g))))
                 (r g)) /\
     (!p. p IN S ==> prime p) /\
     (!p. prime p /\
          p divides N0 * q * A1 * A2 *
                    CARD(IMAGE rt (group_carrier(galois_group(subfield_generated
                      k {},k) I)))
          ==> p IN S) /\
     aq 1 = Cx(&1) /\
     (!p. prime p
          ==> !n. aq(p * n) +
                  eps p * (if p divides n then aq(n DIV p) else Cx(&0)) =
                  aq p * aq n) /\
     (!p v m s.
        prime p /\ ~(p divides N0) /\ valuation_lies_over k (v,m) p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p s
        ==> aq p = ring_matrix_trace complex_ring (r s) /\
            eps p = ring_matrix_det complex_ring (r s)) /\
     (!l v m.
        prime l /\ ~(l = q) /\ valuation_lies_over k (v,m) l /\
        coprime(CARD(IMAGE rt
                 (group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) m))),l)
        ==> index l A1 +
            ds_invariants_dim complex_ring
              (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) m) rt =
            2 + index l A2)
     ==> (!p. prime p
              ==> ?P. P IN ring_carrier(poly_ring complex_ring (:1)) /\
              ring_mul (powser_ring complex_ring (:1)) P
                (\m:1->num. artin_coeff k rt (p EXP m one)) =
              ring_1(powser_ring complex_ring (:1)) /\
                      (!z. poly_eval complex_ring P z = Cx(&0)
                           ==> norm z = &1))
     ==> ?P. (!p. prime p
                  ==> (P p) IN ring_carrier(poly_ring complex_ring (:1)) /\
              ring_mul (powser_ring complex_ring (:1)) (P p)
                (\m:1->num. artin_coeff k rt (p EXP m one)) =
              ring_1(powser_ring complex_ring (:1))) /\
             (!p. prime p /\ ~(p IN S)
                  ==> P p =
                      (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
           (poly_add complex_ring
             (poly_mul complex_ring
                (poly_const complex_ring (--(dchi p * aq p)))
                (poly_var complex_ring one))
             (poly_mul complex_ring (poly_const complex_ring
                                       (dchi p pow 2 * eps p))
                (poly_pow complex_ring (poly_var complex_ring one) 2))))) /\
             (!p z. p IN S /\ poly_eval complex_ring (P p) z = Cx(&0)
                    ==> norm z = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN(LABEL_TAC "P2") THEN
  EXISTS_TAC
   `\p. if p IN S
        then @P. P IN ring_carrier(poly_ring complex_ring (:1)) /\
              ring_mul (powser_ring complex_ring (:1)) P
                (\m:1->num. artin_coeff (k:A ring) (rt:(A->A)->complex^2^2) (p
                  EXP m one)) =
              ring_1(powser_ring complex_ring (:1)) /\
                 (!z. poly_eval complex_ring P z = Cx(&0) ==> norm z = &1)
        else (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
           (poly_add complex_ring
             (poly_mul complex_ring
                (poly_const complex_ring (--((dchi:num->complex) p *
                  (aq:num->complex) p)))
                (poly_var complex_ring one))
             (poly_mul complex_ring (poly_const complex_ring
                                       ((dchi:num->complex) p pow 2 *
                                         (eps:num->complex) p))
                (poly_pow complex_ring (poly_var complex_ring one) 2))))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [USE_THEN "P2" (MP_TAC o SPEC `p:num`) THEN
      REWRITE_TAC[ASSUME `prime p`] THEN
      DISCH_THEN(MP_TAC o SELECT_RULE) THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((p:num) divides N0) /\ ~(p divides q) /\ ~(p divides A1) /\
      ~(p divides A2) /\
      ~(p divides CARD(IMAGE (rt:(A->A)->complex^2^2)
                        (group_carrier(galois_group(subfield_generated k {},k)
                          I))))`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `~((p:num) divides N0 * q * A1 * A2 *
           CARD(IMAGE (rt:(A->A)->complex^2^2)
                 (group_carrier(galois_group(subfield_generated k {},k)
                   I))))`
      MP_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~((p:num) IN S)` THEN REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DE_MORGAN_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(p:num = q)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((p:num) divides q)` THEN
      ASM_REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. (aq:num->complex)(p * n) +
          eps p * (if p divides n then aq(n DIV p) else Cx(&0)) =
          aq p * aq n`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`eps:num->complex`; `aq:num->complex`;
                     `dchi:num->complex`; `q:num`; `p:num`]
                       TWISTED_COEFF_EULER_FACTOR) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    MATCH_MP_TAC TWIST_EULER_FACTOR_OFF_TWIST_PRIME THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
     [MATCH_MP_TAC CYCLOTOMIC_TWIST_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [ALL_TAC;
      X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
        [`p:num`; `v:A->bool`; `m:A->bool`; `s:A->A`]) THEN
      ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC UNTWIST_INERTIA_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `dchi:num->complex`; `p:num`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `(\g. ring_matrix_mul complex_ring
                 (ring_matrix_scalar complex_ring
                    ((dchi:num->complex)
                     (num_of_int(cyclotomic_character (k:A ring) q g))))
                 ((r:(A->A)->complex^2^2) g))`;
      `A1:num`; `A2:num`; `p:num`; `q:num`; `v:A->bool`;
      `m:A->bool`] TWIST_UNRAMIFIED_OFF_LEVEL)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CYCLOTOMIC_TWIST_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC CYCLOTOMIC_TWIST_FINITE_IMAGE THEN EXISTS_TAC `q:num` THEN
        ASM_SIMP_TAC[PRIME_IMP_NZ]];
      REWRITE_TAC[]];
    SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`p:num`; `z:complex`] THEN STRIP_TAC THEN
    UNDISCH_TAC `poly_eval complex_ring
      ((if p IN S
        then @P. P IN ring_carrier(poly_ring complex_ring (:1)) /\
              ring_mul (powser_ring complex_ring (:1)) P
                (\m:1->num. artin_coeff (k:A ring) (rt:(A->A)->complex^2^2) (p
                  EXP m one)) =
              ring_1(powser_ring complex_ring (:1)) /\
                 (!z. poly_eval complex_ring P z = Cx(&0) ==> norm z = &1)
        else (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
           (poly_add complex_ring
             (poly_mul complex_ring
                (poly_const complex_ring (--((dchi:num->complex) p *
                  (aq:num->complex) p)))
                (poly_var complex_ring one))
             (poly_mul complex_ring (poly_const complex_ring
                                       ((dchi:num->complex) p pow 2 *
                                         (eps:num->complex) p))
                (poly_pow complex_ring (poly_var complex_ring one)
                  2))))):(1->num)->complex) z = Cx(&0)` THEN
    REWRITE_TAC[ASSUME `(p:num) IN S`] THEN
    USE_THEN "P2" (MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)]);;

let DS_EQ_TWISTED_APPLICATION = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (q:num) (dchi:num->complex)
   (rt:(A->A)->complex^2^2) (aq:num->complex) (eps:num->complex)
   (S:num->bool) (N0:num) (M:num) (f:complex->complex)
   (A1:num) (A2:num) (W:complex)
   (lam1:complex->complex) (lam2:complex->complex)
   (lam1':complex->complex) (lam2':complex->complex)
   (Lb:complex->complex) (Lb':complex->complex) (wb:complex).
    qbar_setting k /\ prime q /\ dirichlet_character q dchi /\
    group_homomorphism
     (galois_group(subfield_generated k {},k) I,
      general_linear_group complex_ring) r /\
    FINITE(IMAGE r (group_carrier
                     (galois_group(subfield_generated k {},k) I))) /\
    rt = (\s. ring_matrix_mul complex_ring
                (ring_matrix_scalar complex_ring
                   (dchi(num_of_int(cyclotomic_character k q s))))
                (r s)) /\
    FINITE S /\ (!p. p IN S ==> prime p) /\
    (!p. prime p /\
         p divides N0 * q * A1 * A2 *
                   CARD(IMAGE rt (group_carrier
                     (galois_group(subfield_generated k {},k) I)))
         ==> p IN S) /\
    (!p. prime p /\ p divides M ==> p IN S) /\
    ~(M = 0) /\ dirichlet_character M eps /\ cusp_form_char 1 M eps f /\
    (!n. aq n = qcoefficient (&1) f n) /\
    (!m n. coprime(m,n) ==> aq(m * n) = aq m * aq n) /\
    aq 1 = Cx(&1) /\
    (!p. prime p
         ==> !n. aq(p * n) +
                 eps p * (if p divides n then aq(n DIV p) else Cx(&0)) =
                 aq p * aq n) /\
    (!p v m s.
       prime p /\ ~(p divides N0) /\ valuation_lies_over k (v,m) p /\
       is_frobenius_at (subfield_generated k {},k) I (v,m) p s
       ==> aq p = ring_matrix_trace complex_ring (r s) /\
           eps p = ring_matrix_det complex_ring (r s)) /\
    (!p. p IN S
         ==> (dchi p pow 2 * eps p = Cx(&0) /\ norm(dchi p * aq p) <= &1) \/
             norm(dchi p pow 2 * eps p) = &1) /\
    ~(A1 = 0) /\ ~(A2 = 0) /\
    (!l v m.
       prime l /\ ~(l = q) /\ valuation_lies_over k (v,m) l /\
       coprime(CARD(IMAGE rt
                (group_carrier
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) m))),l)
       ==> index l A1 +
           ds_invariants_dim complex_ring
             (inertia_group (subfield_generated k {},k) I
                (subring_generated k v) m) rt =
           2 + index l A2) /\
    ~(W = Cx(&0)) /\
    lam1 holomorphic_on (:complex) /\ lam2 holomorphic_on (:complex) /\
    lam1' holomorphic_on (:complex) /\ lam2' holomorphic_on (:complex) /\
    (!s. &1 < Re s
         ==> summable (from 1) (\n. artin_coeff k rt n / Cx(&n) cpow s) /\
             ~(lam2 s = Cx(&0)) /\ ~(lam2' s = Cx(&0)) /\
             lam1 s =
             lam2 s *
             (Cx(sqrt(&A1 / &A2) / (&2 * pi)) cpow s * cgamma s *
              infsum (from 1) (\n. artin_coeff k rt n / Cx(&n) cpow s)) /\
             lam1' s =
             lam2' s *
             (Cx(sqrt(&A1 / &A2) / (&2 * pi)) cpow s * cgamma s *
              infsum (from 1)
                (\n. cnj(artin_coeff k rt n) / Cx(&n) cpow s))) /\
    (!s. lam1(Cx(&1) - s) = W * lam1' s) /\
    (!s. lam2(Cx(&1) - s) = lam2' s) /\
    ~(wb = Cx(&0)) /\
    Lb holomorphic_on (:complex) /\ Lb' holomorphic_on (:complex) /\
    (!s. &1 / &2 + &1 < Re s
         ==> Lb s = cgamma s / Cx(&2 * pi / sqrt(&(M * q EXP 2))) cpow s *
                    infsum (from 1) (\n. (dchi n * aq n) / Cx(&n) cpow s) /\
             Lb' s = cgamma s / Cx(&2 * pi / sqrt(&(M * q EXP 2))) cpow s *
                     infsum (from 1)
                       (\n. cnj(dchi n * aq n) / Cx(&n) cpow s)) /\
    (!s. Lb s = wb * Lb'(Cx(&1) - s))
    ==> (!p. prime p
             ==> ?P. P IN ring_carrier(poly_ring complex_ring (:1)) /\
                     ring_mul (powser_ring complex_ring (:1)) P
                       (\m:1->num. artin_coeff k rt (p EXP m one)) =
                     ring_1(powser_ring complex_ring (:1)) /\
                     (!z. poly_eval complex_ring P z = Cx(&0)
                          ==> norm z = &1))
    ==> A1 = (M * q EXP 2) * A2 /\
        !p. prime p
            ==> ring_mul (powser_ring complex_ring (:1))
                  (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
                    (poly_add complex_ring
                      (poly_mul complex_ring
                         (poly_const complex_ring (--(dchi p * aq p)))
                         (poly_var complex_ring one))
                      (poly_mul complex_ring
                         (poly_const complex_ring (dchi p pow 2 * eps p))
                         (poly_pow complex_ring
                            (poly_var complex_ring one) 2))))
                  (\m:1->num. artin_coeff k rt (p EXP m one)) =
                ring_1(powser_ring complex_ring (:1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `r:(A->A)->complex^2^2`; `q:num`; `dchi:num->complex`;
    `\s. ring_matrix_mul complex_ring
           (ring_matrix_scalar complex_ring
              ((dchi:num->complex)
                 (num_of_int(cyclotomic_character (k:A ring) q s))))
           ((r:(A->A)->complex^2^2) s)`;
    `aq:num->complex`; `eps:num->complex`; `S:num->bool`; `N0:num`;
    `A1:num`; `A2:num`] TWISTED_A_SIDE_EULER_NORM) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:num->(1->num)->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Poff")
      ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`(M:num) * (q:num) EXP 2`; `\n. (dchi:num->complex) n *
    (aq:num->complex) n`;
         `Lb:complex->complex`; `Lb':complex->complex`; `wb:complex`]
           COMPLETED_LSERIES_FE_SHAPE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC(MATCH_MP PRIME_IMP_NZ (ASSUME `prime q`)) THEN
    UNDISCH_TAC `~(M = 0)` THEN REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bfe1") (LABEL_TAC "bfe2")) THEN
  MP_TAC(ISPECL
   [`S:num->bool`;
    `artin_coeff (k:A ring)
       (\s. ring_matrix_mul complex_ring
           (ring_matrix_scalar complex_ring
              ((dchi:num->complex)
                 (num_of_int(cyclotomic_character (k:A ring) q s))))
           ((r:(A->A)->complex^2^2) s))`;
    `\n. (dchi:num->complex) n * (aq:num->complex) n`;
    `P:num->(1->num)->complex`;
    `\p. poly_add complex_ring (poly_const complex_ring (Cx(&1)))
           (poly_add complex_ring
             (poly_mul complex_ring
                (poly_const complex_ring
                   (--((dchi:num->complex) p * (aq:num->complex) p)))
                (poly_var complex_ring one))
             (poly_mul complex_ring
                (poly_const complex_ring (dchi p pow 2 * (eps:num->complex) p))
                (poly_pow complex_ring (poly_var complex_ring one) 2)))`;
    `A1:num`; `A2:num`; `(M:num) * (q:num) EXP 2`;
    `\z. Cx(inv(&2 * pi)) cpow z * cgamma z`; `&3:real`;
    `W:complex`; `wb:complex`;
    `lam1:complex->complex`; `lam2:complex->complex`;
    `lam1':complex->complex`; `lam2':complex->complex`;
    `Lb:complex->complex`; `\z:complex. Cx(&1)`;
    `Lb':complex->complex`; `\z:complex. Cx(&1)`]
   DS_EQ_OF_EULER_PRODUCT_FE_RAT_LEVEL) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(REWRITE_TAC[ARTIN_COEFF_1; HOLOMORPHIC_ON_CONST] THEN NO_TAC) THEN
    TRY(SIMP_TAC[ARTIN_COEFF_MUL] THEN NO_TAC) THEN
    TRY(SIMP_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_1
           (ASSUME `dirichlet_character q (dchi:num->complex)`);
         ASSUME `(aq:num->complex) 1 = Cx(&1)`; COMPLEX_MUL_LID] THEN NO_TAC)
           THEN
    TRY(MATCH_MP_TAC TWISTED_COEFF_MULTIPLICATIVE THEN EXISTS_TAC `q:num` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(X_GEN_TAC `p:num` THEN DISCH_TAC THEN MATCH_MP_TAC
      TWISTED_COEFF_EULER_FACTOR THEN
        EXISTS_TAC `q:num` THEN REPEAT CONJ_TAC THEN
        TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
          can (find_term ((=) `DIV`)) (concl th)
          then ACCEPT_TAC(MP (SPEC `p:num` th) (ASSUME `prime p`))
          else NO_TAC) THEN NO_TAC) THEN
    TRY(X_GEN_TAC `p:num` THEN DISCH_TAC THEN MATCH_MP_TAC
      EULER_QUADRATIC_ROOTS_NORM THEN
        CONJ_TAC THEN FIRST_X_ASSUM(fun th -> if is_forall(concl th)
          then MATCH_ACCEPT_TAC(MP (SPEC `p:num` th) (ASSUME `(p:num) IN S`))
          else NO_TAC) THEN NO_TAC) THEN
    TRY(MP_TAC(MATCH_MP PRIME_IMP_NZ (ASSUME `prime q`)) THEN
        UNDISCH_TAC `~(M = 0)` THEN REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
        ARITH_TAC) THEN
    TRY(X_GEN_TAC `p:num` THEN STRIP_TAC THEN
        UNDISCH_TAC `(p:num) divides A1 * A2 * M * q EXP 2` THEN
        FIRST_ASSUM(fun th -> if can (find_term ((=) `N0:num`)) (concl th) &&
          can (find_term (fun t -> is_const t && fst(dest_const t) = "CARD"))
              (concl th) && not(can (find_term ((=) `v:A->bool`)) (concl th))
          then MP_TAC(SPEC `p:num` th) else NO_TAC) THEN
        MP_TAC(SPEC `p:num`
          (ASSUME `!p. prime p /\ p divides M ==> p IN (S:num->bool)`)) THEN
        REWRITE_TAC[ASSUME `prime p`] THEN
        SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; ASSUME `prime p`] THEN
        CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC TAUT) THEN
    TRY(X_GEN_TAC `s:real` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM; CPOW_EQ_0; CX_INJ;
                    REAL_INV_EQ_0; REAL_ENTIRE; PI_NZ; REAL_OF_NUM_EQ;
                    ARITH_EQ; CGAMMA_EQ_0; GSYM CX_ADD; NOT_EXISTS_THM] THEN
        X_GEN_TAC `n:num` THEN MP_TAC(SPEC `n:num` REAL_POS) THEN
        UNDISCH_TAC `&3 < (s:real)` THEN REAL_ARITH_TAC) THEN
    TRY(X_GEN_TAC `s:real` THEN DISCH_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC LSERIES_ABS_SUMMABLE_RIGHT_SHIFT THEN ASM_REWRITE_TAC[]
           THEN
          FIRST_ASSUM(fun th -> if can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "summable")) (concl th)
             then MP_TAC(SPEC `Cx(&3 / &2)` th) else NO_TAC) THEN
          REWRITE_TAC[RE_CX] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
          SIMP_TAC[];
          REWRITE_TAC[ASSUME `!n. (aq:num->complex) n = qcoefficient (&1) f n`]
          THEN
          MATCH_MP_TAC TWISTED_QCOEFF_LSERIES_ABS_SUMMABLE THEN
          MAP_EVERY EXISTS_TAC [`M:num`; `eps:num->complex`; `q:num`] THEN
          ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&3 < (s:real)` THEN
            REAL_ARITH_TAC] THEN
        NO_TAC) THEN
    TRY(MP_TAC(ISPECL
         [`artin_coeff (k:A ring)
            (\s. ring_matrix_mul complex_ring
              (ring_matrix_scalar complex_ring
                ((dchi:num->complex)
                  (num_of_int(cyclotomic_character (k:A ring) q s))))
              ((r:(A->A)->complex^2^2) s))`;
          `A1:num`; `A2:num`; `lam1:complex->complex`; `lam2:complex->complex`;
          `lam1':complex->complex`; `lam2':complex->complex`]
            LSERIES_PAIR_FUNCTIONAL_EQUATION_SHAPE) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(fun th -> X_GEN_TAC `s:real` THEN DISCH_TAC THEN
          MATCH_MP_TAC th THEN UNDISCH_TAC `&3 < (s:real)` THEN REAL_ARITH_TAC)
            THEN
        NO_TAC) THEN
    TRY(X_GEN_TAC `s:real` THEN DISCH_TAC THEN
        REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
        USE_THEN "bfe1" MATCH_MP_TAC THEN UNDISCH_TAC `&3 < (s:real)` THEN
        REAL_ARITH_TAC) THEN
    TRY(USE_THEN "bfe2" ACCEPT_TAC);
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) (LABEL_TAC "PQ")) THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(P:num->(1->num)->complex) p =
    poly_add complex_ring (poly_const complex_ring (Cx(&1)))
     (poly_add complex_ring
       (poly_mul complex_ring
          (poly_const complex_ring
             (--((dchi:num->complex) p * (aq:num->complex) p)))
          (poly_var complex_ring one))
       (poly_mul complex_ring
          (poly_const complex_ring (dchi p pow 2 * (eps:num->complex) p))
          (poly_pow complex_ring (poly_var complex_ring one) 2)))`
  (SUBST1_TAC o SYM) THENL
   [ASM_CASES_TAC `(p:num) IN S` THENL
     [REMOVE_THEN "PQ" (MP_TAC o SPEC `p:num`) THEN
      REWRITE_TAC[ASSUME `(p:num) IN S`];
      REMOVE_THEN "Poff" (MP_TAC o SPEC `p:num`) THEN
      REWRITE_TAC[ASSUME `~((p:num) IN S)`; ASSUME `prime p`]];
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o check (fun th ->
      can (find_term ((=) `P:num->(1->num)->complex`)) (concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_1"))
        (concl th))) THEN
    REWRITE_TAC[ASSUME `prime p`] THEN SIMP_TAC[]]);;

let LIFT_MATRIX_MAP_HOMOMORPHISM = prove
 (`!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
    (iota:int#int->complex).
     residual_galois_rep (subfield_generated k {},k) I
       (integer_mod_ring 3) rho /\
     group_homomorphism (general_linear_group(integer_mod_ring 3),
                         general_linear_group(zsqrtd_ring(--(&2)))) psi /\
     ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota
     ==> group_homomorphism
          (galois_group(subfield_generated k {},k) I,
           general_linear_group complex_ring)
          (\s. ring_matrix_map iota (psi(rho s)))`,
  REWRITE_TAC[residual_galois_rep] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\s. ring_matrix_map (iota:int#int->complex)
           ((psi:int^2^2->(int#int)^2^2) ((rho:(A->A)->int^2^2) s))) =
    (ring_matrix_map iota o psi) o rho`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `general_linear_group(integer_mod_ring 3):(int^2^2)group` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC
   `general_linear_group(zsqrtd_ring(--(&2))):((int#int)^2^2)group` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
  ASM_REWRITE_TAC[]);;

let TWISTED_EULER_ROOT_CONDITION = prove
 (`!(q:num) (M:num) (dchi:num->complex) (eps:num->complex)
    (aq:num->complex) (p:num).
     dirichlet_character q dchi /\ dirichlet_character M eps /\ prime p /\
     (!l. prime l /\ l divides M ==> norm(aq l) <= &1)
     ==> (dchi p pow 2 * eps p = Cx(&0) /\ norm(dchi p * aq p) <= &1) \/
         norm(dchi p pow 2 * eps p) = &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `norm((dchi:num->complex) p) <= &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`q:num`; `dchi:num->complex`; `p:num`]
      DIRICHLET_CHARACTER_NORM) THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `coprime(M:num,p)` THENL
   [ASM_CASES_TAC `coprime(q:num,p)` THENL
     [DISJ2_TAC THEN
      MP_TAC(ISPECL [`q:num`; `dchi:num->complex`; `p:num`]
        DIRICHLET_CHARACTER_NORM) THEN
      MP_TAC(ISPECL [`M:num`; `eps:num->complex`; `p:num`]
        DIRICHLET_CHARACTER_NORM) THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      DISJ1_TAC THEN
      SUBGOAL_THEN `(dchi:num->complex) p = Cx(&0)` SUBST1_TAC THENL
       [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0; COPRIME_SYM]; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_POW_2; COMPLEX_MUL_LZERO; COMPLEX_NORM_CX] THEN
      REAL_ARITH_TAC];
    DISJ1_TAC THEN
    SUBGOAL_THEN `(eps:num->complex) p = Cx(&0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0; COPRIME_SYM]; ALL_TAC] THEN
    SUBGOAL_THEN `norm((aq:num->complex) p) <= &1` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 * &1):real` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
      REAL_ARITH_TAC]]);;

let DS_LIFT48_CLAUSE_C2_AT_PRIME = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (q:num) (dchi:num->complex)
   (aq:num->complex) (eps:num->complex) (l:num) (v:A->bool) (m:A->bool)
   (M:num) (A1:num) (A2:num).
    qbar_setting k /\ prime l /\ prime q /\ ~(l = q) /\
    dirichlet_character q dchi /\
    group_homomorphism
     (galois_group(subfield_generated k {},k) I,
      general_linear_group complex_ring) r /\
    group_homomorphism
     (galois_group(subfield_generated k {},k) I,
      general_linear_group complex_ring)
     (\g. ring_matrix_mul complex_ring
            (ring_matrix_scalar complex_ring
               (dchi(num_of_int(cyclotomic_character k q g))))
            (r g)) /\
    FINITE(IMAGE
     (\g. ring_matrix_mul complex_ring
            (ring_matrix_scalar complex_ring
               (dchi(num_of_int(cyclotomic_character k q g))))
            (r g))
     (group_carrier(galois_group(subfield_generated k {},k) I))) /\
    aq 1 = Cx(&1) /\
    (!n. aq(l * n) +
         eps l * (if l divides n then aq(n DIV l) else Cx(&0)) =
         aq l * aq n) /\
    ~(M = 0) /\ ~(A2 = 0) /\ A1 = (M * q EXP 2) * A2 /\
    (!l v m.
       prime l /\ ~(l = q) /\ valuation_lies_over k (v,m) l /\
       coprime(CARD(IMAGE (\g. ring_matrix_mul complex_ring
               (ring_matrix_scalar complex_ring
                  (dchi(num_of_int(cyclotomic_character k q g))))
               (r g))
                (group_carrier
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) m))),l)
       ==> index l A1 +
           ds_invariants_dim complex_ring
             (inertia_group (subfield_generated k {},k) I
                (subring_generated k v) m) (\g. ring_matrix_mul complex_ring
               (ring_matrix_scalar complex_ring
                  (dchi(num_of_int(cyclotomic_character k q g))))
               (r g)) =
           2 + index l A2) /\
    coprime(CARD(IMAGE r
             (group_carrier
               (inertia_group (subfield_generated k {},k) I
                  (subring_generated k v) m))),l) /\
    ring_mul (powser_ring complex_ring (:1))
      (poly_add complex_ring (poly_const complex_ring (Cx(&1)))
        (poly_add complex_ring
          (poly_mul complex_ring
             (poly_const complex_ring (--(dchi l * aq l)))
             (poly_var complex_ring one))
          (poly_mul complex_ring
             (poly_const complex_ring (dchi l pow 2 * eps l))
             (poly_pow complex_ring (poly_var complex_ring one) 2))))
      (\m:1->num. artin_coeff k
         (\g. ring_matrix_mul complex_ring
                (ring_matrix_scalar complex_ring
                   (dchi(num_of_int(cyclotomic_character k q g))))
                (r g)) (l EXP m one)) =
    ring_1(powser_ring complex_ring (:1)) /\
    valuation_lies_over k (v,m) l
    ==> index l M +
        ds_invariants_dim complex_ring
          (inertia_group (subfield_generated k {},k) I
             (subring_generated k v) m) r = 2 /\
        (!s. is_frobenius_at (subfield_generated k {},k) I (v,m) l s
             ==> (!x. x IN ds_invariants complex_ring
                            (inertia_group
                               (subfield_generated k {},k) I
                               (subring_generated k v) m) r
                      ==> matrix_action complex_ring r s x IN
                          ds_invariants complex_ring
                            (inertia_group
                               (subfield_generated k {},k) I
                               (subring_generated k v) m) r) /\
                 aq l =
                 ds_invariants_trace complex_ring
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) m) r s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `q:num`;
                 `dchi:num->complex`; `l:num`; `v:A->bool`; `m:A->bool`]
    TWIST_INERTIA_INVARIANTS_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `q:num`;
                 `dchi:num->complex`; `l:num`; `v:A->bool`; `m:A->bool`]
    TWIST_INERTIA_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`l:num`; `v:A->bool`; `m:A->bool`] o
      check (fun th -> free_in `A1:num` (concl th) &&
                       is_forall (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [SUBGOAL_THEN
       `IMAGE (\g. ring_matrix_mul complex_ring
                 (ring_matrix_scalar complex_ring
                    (dchi(num_of_int(cyclotomic_character k q g))))
                 ((r:(A->A)->complex^2^2) g))
         (group_carrier
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k v) m)) =
        IMAGE r (group_carrier
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k v) m))`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `index l ((M * q EXP 2) * A2) = index l M + index l A2`
      (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[INDEX_MUL; MULT_EQ_0; EXP_EQ_0; PRIME_IMP_NZ] THEN
      MATCH_MP_TAC(ARITH_RULE `c = 0 ==> (a + c) + b = a + b`) THEN
      MATCH_MP_TAC INDEX_ZERO THEN
      ASM_SMT_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME];
      ARITH_TAC];
    X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FROBENIUS_MATRIX_ACTION_INERTIA_INVARIANTS THEN EXISTS_TAC
       `l:num` THEN
      ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC TWISTED_ARTIN_TRACE_OFF_PRIME THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `dchi:num->complex`; `eps:num->complex`]
      THEN ASM_REWRITE_TAC[]]]);;

let DIRICHLET_CHARACTER_NONPRINCIPAL_EXISTS = prove
 (`!q:num. 3 <= q ==> ?dchi:num->complex. dirichlet_character q dchi /\
                                          ~(dchi = chi_0 q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(q - 1,q:num)` ASSUME_TAC THENL
   [MP_TAC(NUMBER_RULE `!m:num. coprime(m,m + 1)`) THEN
    DISCH_THEN(MP_TAC o SPEC `q - 1:num`) THEN
    SUBGOAL_THEN `(q - 1) + 1 = q:num` (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `q - 1:num`] DIRICHLET_CHARACTER_DISCRIMINATOR) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[CONG] THEN
    SUBGOAL_THEN `(q - 1) MOD q = q - 1 /\ 1 MOD q = 1`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->complex` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[DIRICHLET_CHARACTER_EQ_PRINCIPAL] THEN
    DISCH_THEN(MP_TAC o SPEC `q - 1:num`) THEN ASM_REWRITE_TAC[]]);;

let DS_TWIST_TRANSFER_AT_PRIME = prove
 (`!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
    (iota:int#int->complex) (M:num) (eps:num->complex)
    (g:complex->complex) (g':complex->complex) (c:complex) (N0:num)
    (q:num) (r:(A->A)->complex^2^2).
     qbar_setting k /\
     residual_galois_rep (subfield_generated k {},k) I
       (integer_mod_ring 3) rho /\
     IMAGE rho (group_carrier
                 (galois_group(subfield_generated k {},k) I)) =
     group_carrier(general_linear_group(integer_mod_ring 3)) /\
     (!g. g IN group_carrier
                 (galois_group(subfield_generated k {},k) I)
          ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
              cyclotomic_character k 3 g) /\
     group_homomorphism (general_linear_group(integer_mod_ring 3),
                         general_linear_group(zsqrtd_ring(--(&2)))) psi /\
     (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
          ==> ring_matrix_map lt_red (psi g) = g) /\
     ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
     r = (\s. ring_matrix_map iota (psi(rho s))) /\
     ~(M = 0) /\ dirichlet_character M eps /\
     cusp_form 1 (congruence_subgroup_1 M) g /\
         cusp_form 1 (congruence_subgroup_1 M) g' /\
     qcoefficient (&1) g 1 = Cx(&1) /\
     (!p n. prime p /\ ~(p divides M)
            ==> qcoefficient (&1) g (p * n) +
                eps p *
                (if p divides n then qcoefficient (&1) g (n DIV p) else Cx(&0))
                    =
                qcoefficient (&1) g p * qcoefficient (&1) g n) /\
     (!l n. prime l /\ l divides M
            ==> qcoefficient (&1) g (l * n) =
                qcoefficient (&1) g l * qcoefficient (&1) g n) /\
     (!A z. A IN congruence_subgroup_0 M /\ z IN upper_halfplane
            ==> g(fractional_linear A z) =
                eps (num_of_int ((A$2$2) rem &M)) *
                    (automorphy_factor A z * g z)) /\
     (!n. qcoefficient (&1) g' n = cnj(qcoefficient (&1) g n)) /\
     ~(c = Cx(&0)) /\
     (!z z'. z IN upper_halfplane /\ z' IN upper_halfplane /\
      z' * (Cx(&M) * z) = --Cx(&1)
             ==> g z' = c * z * g' z) /\
     (!l. prime l /\ l divides M ==> norm(qcoefficient (&1) g l) <= &1) /\
     ~(N0 = 0) /\
     (!p v m s.
        prime p /\ ~(p divides N0) /\ valuation_lies_over k (v,m) p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p s
        ==> qcoefficient (&1) g p = ring_matrix_trace complex_ring (r s) /\
            eps p = ring_matrix_det complex_ring (r s)) /\
     prime q /\ 5 <= q /\ ~(q divides M) /\
     (!v m. valuation_lies_over k (v,m) q
            ==> CARD(IMAGE r
                 (group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) m))) = 1)
     ==> (!p v m.
            prime p /\ ~(p = q) /\ ~(p divides M) /\
            valuation_lies_over k (v,m) p
            ==> (!s. s IN group_carrier
                            (inertia_group
                               (subfield_generated k {},k) I
                               (subring_generated k v) m)
                     ==> r s = group_id(general_linear_group complex_ring)) /\
                (!s. is_frobenius_at
                       (subfield_generated k {},k) I (v,m) p s
                     ==> qcoefficient (&1) g p =
                         ring_matrix_trace complex_ring (r s) /\
                         eps p = ring_matrix_det complex_ring (r s))) /\
         (!l v m.
            prime l /\ ~(l = q) /\ valuation_lies_over k (v,m) l /\
            coprime(CARD(IMAGE r
                     (group_carrier
                       (inertia_group
                          (subfield_generated k {},k) I
                          (subring_generated k v) m))),l)
            ==> index l M +
                ds_invariants_dim complex_ring
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) m) r = 2 /\
                (!s. is_frobenius_at
                       (subfield_generated k {},k) I (v,m) l s
                     ==> (!x. x IN ds_invariants complex_ring
                                    (inertia_group
                                       (subfield_generated k
                                          {},k) I
                                       (subring_generated k v) m) r
                              ==> matrix_action complex_ring r s x IN
                                  ds_invariants complex_ring
                                    (inertia_group
                                       (subfield_generated k
                                          {},k) I
                                       (subring_generated k v) m) r) /\
                         qcoefficient (&1) g l =
                         ds_invariants_trace complex_ring
                           (inertia_group
                              (subfield_generated k {},k) I
                              (subring_generated k v) m) r s)) /\
         (!l v m.
            prime l /\ ~(l = q) /\ l divides M /\
            valuation_lies_over k (v,m) l
            ==> ds_invariants_dim complex_ring
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) m) r < 2 /\
                (!s. is_frobenius_at
                       (subfield_generated k {},k) I (v,m) l s
                     ==> (!x. x IN ds_invariants complex_ring
                                    (inertia_group
                                       (subfield_generated k
                                          {},k) I
                                       (subring_generated k v) m) r
                              ==> matrix_action complex_ring r s x IN
                                  ds_invariants complex_ring
                                    (inertia_group
                                       (subfield_generated k
                                          {},k) I
                                       (subring_generated k v) m) r) /\
                         qcoefficient (&1) g l =
                         ds_invariants_trace complex_ring
                           (inertia_group
                              (subfield_generated k {},k) I
                              (subring_generated k v) m) r s))`,
  LABEL_TAC "B2T" RESIDUAL_GL2_F3_TWISTED_ARTIN_LSERIES_FE THEN LABEL_TAC "T3"
    ARTIN_EULER_FACTOR_DEGREE THEN
  LABEL_TAC "P2" ARTIN_EULER_FACTOR_UNIT_ROOTS THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN
  MP_TAC(SPEC `q:num` DIRICHLET_CHARACTER_NONPRINCIPAL_EXISTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dchi:num->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) I,
      general_linear_group complex_ring) (r:(A->A)->complex^2^2) /\
    FINITE(IMAGE r (group_carrier
      (galois_group(subfield_generated k {},k) I)))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `r:(A->A)->complex^2^2`)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LIFT_MATRIX_MAP_HOMOMORPHISM; MATCH_MP_TAC LIFT_FINITE_IMAGE]
       THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) I,
      general_linear_group complex_ring)
     (\g. ring_matrix_mul complex_ring
            (ring_matrix_scalar complex_ring
               ((dchi:num->complex)(num_of_int(cyclotomic_character k q g))))
            ((r:(A->A)->complex^2^2) g)) /\
    FINITE(IMAGE
     (\g. ring_matrix_mul complex_ring
            (ring_matrix_scalar complex_ring
               (dchi(num_of_int(cyclotomic_character k q g))))
            (r g))
     (group_carrier(galois_group(subfield_generated k {},k) I)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CYCLOTOMIC_TWIST_HOMOMORPHISM THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CYCLOTOMIC_TWIST_FINITE_IMAGE THEN EXISTS_TAC `q:num` THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_SMT_TAC[PRIME_IMP_NZ]];
    ALL_TAC] THEN
  REMOVE_THEN "B2T" (MP_TAC o ISPECL
   [`k:A ring`; `rho:(A->A)->int^2^2`; `psi:int^2^2->(int#int)^2^2`;
    `iota:int#int->complex`; `r:(A->A)->complex^2^2`; `q:num`;
    `dchi:num->complex`;
    `\g. ring_matrix_mul complex_ring
           (ring_matrix_scalar complex_ring
              ((dchi:num->complex)
                 (num_of_int(cyclotomic_character (k:A ring) q g))))
           ((r:(A->A)->complex^2^2) g)`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `r:(A->A)->complex^2^2`)) THEN
  MP_TAC(ISPECL [`M:num`; `eps:num->complex`; `g:complex->complex`;
                 `g':complex->complex`; `c:complex`; `q:num`;
                 `dchi:num->complex`] TWIST_LSERIES_FUNCTIONAL_EQUATION_CONJ)
                   THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(MATCH_MP_TAC PRIMCHAR_PRIME THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ASM_SMT_TAC[PRIME_IMP_NZ; PRIME_COPRIME_EQ; COPRIME_SYM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Lb:complex->complex` (X_CHOOSE_THEN
    `Lb':complex->complex` (X_CHOOSE_THEN `wb:complex`
    STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!p n. prime p
          ==> qcoefficient (&1) g (p * n) +
              (eps:num->complex) p *
              (if p divides n then qcoefficient (&1) g (n DIV p) else Cx(&0)) =
              qcoefficient (&1) g p * qcoefficient (&1) (g:complex->complex) n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_EIGEN_PRIME_RECURSION THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `r:(A->A)->complex^2^2`; `q:num`; `dchi:num->complex`;
    `\g. ring_matrix_mul complex_ring
           (ring_matrix_scalar complex_ring
              ((dchi:num->complex)
                 (num_of_int(cyclotomic_character (k:A ring) q g))))
           ((r:(A->A)->complex^2^2) g)`;
    `qcoefficient (&1) (g:complex->complex)`; `eps:num->complex`;
    `{p | prime p /\
          (p divides N0 * q * A1 * A2 *
             CARD(IMAGE (\g. ring_matrix_mul complex_ring
               (ring_matrix_scalar complex_ring
                  ((dchi:num->complex)
                     (num_of_int(cyclotomic_character (k:A ring) q g))))
               ((r:(A->A)->complex^2^2) g))
             (group_carrier
               (galois_group(subfield_generated k {},k) I))) \/
           p divides M)}`;
    `N0:num`; `M:num`; `g:complex->complex`; `A1:num`; `A2:num`;
    `W:complex`; `lam1:complex->complex`; `lam2:complex->complex`;
    `lam1':complex->complex`; `lam2':complex->complex`;
    `Lb:complex->complex`; `Lb':complex->complex`; `wb:complex`]
   DS_EQ_TWISTED_APPLICATION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
    TRY(REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[] THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC CUSP_FORM_CHAR_OF_GAMMA0_TRANSFORM THEN ASM_REWRITE_TAC[]
      THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC HECKE_EIGEN_MULTIPLICATIVE THEN EXISTS_TAC
      `eps:num->complex` THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY(REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC TWISTED_EULER_ROOT_CONDITION THEN
        MAP_EVERY EXISTS_TAC [`q:num`; `M:num`] THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{d | d divides (N0 * q * A1 * A2 *
             CARD(IMAGE (\g. ring_matrix_mul complex_ring
               (ring_matrix_scalar complex_ring
                  ((dchi:num->complex)
                     (num_of_int(cyclotomic_character (k:A ring) q g))))
               ((r:(A->A)->complex^2^2) g))
             (group_carrier
               (galois_group(subfield_generated k {},k) I)))) * M}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_DIVISORS THEN
      ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ; CARD_EQ_0; IMAGE_EQ_EMPTY;
                   GROUP_CARRIER_NONEMPTY];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      SMT_TAC[DIVIDES_RMUL; DIVIDES_LMUL]];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN USE_THEN "P2" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "EUL")) THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "T3" (fun th -> MP_TAC(ISPECL
      [`k:A ring`; `r:(A->A)->complex^2^2`; `q:num`; `dchi:num->complex`;
       `qcoefficient (&1) (g:complex->complex)`; `eps:num->complex`; `p:num`]
      DS_LIFT48_CLAUSE_C1_AT_PRIME)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
      TRY(USE_THEN "EUL" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC THEN
          NO_TAC) THEN
      TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
      ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0; PRIME_COPRIME_EQ; COPRIME_SYM];
      ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o SPECL [`v:A->bool`; `m:A->bool`]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
      [`k:A ring`; `r:(A->A)->complex^2^2`; `q:num`; `dchi:num->complex`;
       `qcoefficient (&1) (g:complex->complex)`; `eps:num->complex`; `l:num`;
       `v:A->bool`; `m:A->bool`; `M:num`; `A1:num`; `A2:num`]
         DS_LIFT48_CLAUSE_C2_AT_PRIME) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
      TRY(USE_THEN "EUL" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC THEN
          NO_TAC) THEN
      TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
      ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0; PRIME_COPRIME_EQ; COPRIME_SYM];
      ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "T3" (fun th -> MP_TAC(ISPECL
      [`k:A ring`; `r:(A->A)->complex^2^2`; `q:num`; `dchi:num->complex`;
       `qcoefficient (&1) (g:complex->complex)`; `eps:num->complex`; `l:num`;
       `v:A->bool`; `m:A->bool`] DS_LIFT48_CLAUSE_C3_AT_PRIME)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
      TRY(USE_THEN "EUL" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC THEN
          NO_TAC) THEN
      TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
      ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0; PRIME_COPRIME_EQ; COPRIME_SYM];
      ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The main statement.                                                       *)
(* ------------------------------------------------------------------------- *)
let DS_EULER_FACTOR_TAME_LEVEL_LIFT48 = prove
 (`!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
    (iota:int#int->complex) (M:num) (eps:num->complex)
    (g:complex->complex) (g':complex->complex) (c:complex) (N0:num).
      qbar_setting k /\
      residual_galois_rep (subfield_generated k {},k) I
        (integer_mod_ring 3) rho /\
      IMAGE rho (group_carrier
                  (galois_group(subfield_generated k {},k) I)) =
      group_carrier(general_linear_group(integer_mod_ring 3)) /\
      (!g. g IN group_carrier
                  (galois_group(subfield_generated k {},k) I)
           ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
               cyclotomic_character k 3 g) /\
      group_homomorphism (general_linear_group(integer_mod_ring 3),
                          general_linear_group(zsqrtd_ring(--(&2)))) psi /\
      (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
           ==> ring_matrix_map lt_red (psi g) = g) /\
      ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
      ~(M = 0) /\ dirichlet_character M eps /\
      cusp_form 1 (congruence_subgroup_1 M) g /\
          cusp_form 1 (congruence_subgroup_1 M) g' /\
      qcoefficient (&1) g 1 = Cx(&1) /\
      (!p n. prime p /\ ~(p divides M)
             ==> qcoefficient (&1) g (p * n) +
                 eps p *
                 (if p divides
                  n then qcoefficient (&1) g (n DIV p) else Cx(&0)) =
                 qcoefficient (&1) g p * qcoefficient (&1) g n) /\
      (!l n. prime l /\ l divides M
             ==> qcoefficient (&1) g (l * n) =
                 qcoefficient (&1) g l * qcoefficient (&1) g n) /\
      (!A z. A IN congruence_subgroup_0 M /\ z IN upper_halfplane
             ==> g(fractional_linear A z) =
                 eps (num_of_int ((A$2$2) rem &M)) *
                     (automorphy_factor A z * g z)) /\
      (!n. qcoefficient (&1) g' n = cnj(qcoefficient (&1) g n)) /\
      ~(c = Cx(&0)) /\
      (!z z'. z IN upper_halfplane /\ z' IN upper_halfplane /\
       z' * (Cx(&M) * z) = --Cx(&1)
              ==> g z' = c * z * g' z) /\
      (!l. prime l /\ l divides M ==> norm(qcoefficient (&1) g l) <= &1) /\
      ~(N0 = 0) /\
      (!p v m s.
         prime p /\ ~(p divides N0) /\ valuation_lies_over k (v,m) p /\
         is_frobenius_at (subfield_generated k {},k) I (v,m) p s
         ==> qcoefficient (&1) g p =
             ring_matrix_trace complex_ring
               (ring_matrix_map iota (psi(rho s))) /\
             eps p =
             ring_matrix_det complex_ring
               (ring_matrix_map iota (psi(rho s))))
      ==> (!p v m.
             prime p /\ ~(p divides M) /\ valuation_lies_over k (v,m) p
             ==> (!s. s IN group_carrier
                             (inertia_group
                                (subfield_generated k {},k) I
                                (subring_generated k v) m)
                      ==> ring_matrix_map iota (psi(rho s)) =
                          group_id(general_linear_group complex_ring)) /\
                 (!s. is_frobenius_at
                        (subfield_generated k {},k) I (v,m) p s
                      ==> qcoefficient (&1) g p =
                          ring_matrix_trace complex_ring
                            (ring_matrix_map iota (psi(rho s))) /\
                          eps p =
                          ring_matrix_det complex_ring
                            (ring_matrix_map iota (psi(rho s))))) /\
          (!l v m.
             prime l /\ valuation_lies_over k (v,m) l /\
             coprime(CARD(IMAGE (\t. ring_matrix_map iota (psi(rho t)))
                      (group_carrier
                        (inertia_group
                           (subfield_generated k {},k) I
                           (subring_generated k v) m))),l)
             ==> index l M +
                 ds_invariants_dim complex_ring
                   (inertia_group
                      (subfield_generated k {},k) I
                      (subring_generated k v) m)
                   (\t. ring_matrix_map iota (psi(rho t))) = 2 /\
                 (!s. is_frobenius_at
                        (subfield_generated k {},k) I (v,m) l s
                      ==> (!x. x IN ds_invariants complex_ring
                                     (inertia_group
                                        (subfield_generated k
                                           {},k) I
                                        (subring_generated k v) m)
                                     (\t. ring_matrix_map iota
                                            (psi(rho t)))
                               ==> matrix_action complex_ring
                                     (\t. ring_matrix_map iota
                                            (psi(rho t))) s x IN
                                   ds_invariants complex_ring
                                     (inertia_group
                                        (subfield_generated k
                                           {},k) I
                                        (subring_generated k v) m)
                                     (\t. ring_matrix_map iota
                                            (psi(rho t)))) /\
                          qcoefficient (&1) g l =
                          ds_invariants_trace complex_ring
                            (inertia_group
                               (subfield_generated k {},k) I
                               (subring_generated k v) m)
                            (\t. ring_matrix_map iota (psi(rho t))) s)) /\
          (!l v m.
             prime l /\ l divides M /\ valuation_lies_over k (v,m) l
             ==> ds_invariants_dim complex_ring
                   (inertia_group
                      (subfield_generated k {},k) I
                      (subring_generated k v) m)
                   (\t. ring_matrix_map iota (psi(rho t))) < 2 /\
                 (!s. is_frobenius_at
                        (subfield_generated k {},k) I (v,m) l s
                      ==> (!x. x IN ds_invariants complex_ring
                                     (inertia_group
                                        (subfield_generated k
                                           {},k) I
                                        (subring_generated k v) m)
                                     (\t. ring_matrix_map iota
                                            (psi(rho t)))
                               ==> matrix_action complex_ring
                                     (\t. ring_matrix_map iota
                                            (psi(rho t))) s x IN
                                   ds_invariants complex_ring
                                     (inertia_group
                                        (subfield_generated k
                                           {},k) I
                                        (subring_generated k v) m)
                                     (\t. ring_matrix_map iota
                                            (psi(rho t)))) /\
                          qcoefficient (&1) g l =
                          ds_invariants_trace complex_ring
                            (inertia_group
                               (subfield_generated k {},k) I
                               (subring_generated k v) m)
                            (\t. ring_matrix_map iota (psi(rho t))) s))`,
  LABEL_TAC "B2T" RESIDUAL_GL2_F3_TWISTED_ARTIN_LSERIES_FE THEN LABEL_TAC "T3"
    ARTIN_EULER_FACTOR_DEGREE THEN
  LABEL_TAC "P2" ARTIN_EULER_FACTOR_UNIT_ROOTS THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. ?q. prime q /\ 5 <= q /\ ~(q divides M) /\ ~(l = q) /\
            (!v m. valuation_lies_over k (v,m) q
                   ==> CARD(IMAGE
                        (\s. ring_matrix_map (iota:int#int->complex)
                               ((psi:int^2^2->(int#int)^2^2)
                                  ((rho:(A->A)->int^2^2) s)))
                        (group_carrier
                          (inertia_group (subfield_generated k {},k) I
                             (subring_generated (k:A ring) v) m))) = 1)`
  MP_TAC THENL
   [X_GEN_TAC `l:num` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `rho:(A->A)->int^2^2`; `psi:int^2^2->(int#int)^2^2`;
      `iota:int#int->complex`;
      `\s. ring_matrix_map (iota:int#int->complex)
             ((psi:int^2^2->(int#int)^2^2) ((rho:(A->A)->int^2^2) s))`;
      `(l:num) INSERT {p | p divides M}`]
     RESIDUAL_LIFT_UNRAMIFIED_PRIME_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_INSERT] THEN MATCH_MP_TAC FINITE_DIVISORS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN REWRITE_TAC[IN_INSERT; IN_ELIM_THM] THEN
    SMT_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `qf:num->num`)] THEN
  USE_THEN "B2T" (fun b2t -> USE_THEN "T3" (fun t3 -> USE_THEN "P2" (fun p2 ->
    MP_TAC(GEN `q:num` (BETA_RULE(ISPECL
     [`k:A ring`; `rho:(A->A)->int^2^2`; `psi:int^2^2->(int#int)^2^2`;
      `iota:int#int->complex`; `M:num`; `eps:num->complex`;
      `g:complex->complex`; `g':complex->complex`; `c:complex`; `N0:num`;
      `q:num`;
      `\s. ring_matrix_map (iota:int#int->complex)
             ((psi:int^2^2->(int#int)^2^2) ((rho:(A->A)->int^2^2) s))`]
     DS_TWIST_TRANSFER_AT_PRIME)))))) THEN
  DISCH_THEN(LABEL_TAC "CORE") THEN
  REPEAT CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`] THEN STRIP_TAC THEN
  USE_THEN "CORE" (MP_TAC o SPEC `(qf:num->num) l`) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := dstamelevel_saved_interface;;
