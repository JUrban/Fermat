(* ========================================================================= *)
(* The order of vanishing of j(z) - j(t) at a point t of the upper half      *)
(* plane.                                                                    *)
(*                                                                           *)
(* Route: j' = -2 pi i E4^2 E6 / Delta (HAS_COMPLEX_DERIVATIVE_JINV, from    *)
(* RAMANUJAN_E4 and HAS_COMPLEX_DERIVATIVE_DELTA), so the order of           *)
(* j - j(t) at t is 2 ord E4 + ord E6 + 1 (JINV_SUB_HAS_MEROMORPHIC_ORDER).  *)
(*                                                                           *)
(* General lemmas: HAS_MEROMORPHIC_ORDER_OF_COMPLEX_DERIVATIVE and           *)
(* HAS_COMPLEX_DERIVATIVE_JINV. Helpers: EISNORM_4_6_HAS_MEROMORPHIC_ORDER,  *)
(* JINV_SUB_HAS_MEROMORPHIC_ORDER. No new definitions, overloads or infix.   *)
(* Numeral priority: real, pinned after the needs; prioritize_real at the    *)
(* end, then the interface is restored.                                      *)
(* ========================================================================= *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
needs "Multivariate/vectors.ml";;
needs "Library/permutations.ml";;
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
needs "Multivariate/complexes.ml";;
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
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/isum.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/hensel.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/numfield.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/integrality.ml";;
needs "ANT/different.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/conjugate_ideals.ml";;
needs "ANT/quadratic_ideals.ml";;
needs "ANT/split_primes.ml";;
needs "ANT/ideal_norm_extension.ml";;
needs "ANT/discriminant_extension.ml";;
needs "ANT/class_group_maps.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_subfields.ml";;
needs "ANT/cyclotomic_subfield_split.ml";;
needs "Library/jacobi.ml";;
needs "ANT/gauss_sum.ml";;
needs "ANT/cyclotomic_quadratic_split.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/complex_conjugation.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "ANT/sunits.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/inertia_generators.ml";;
needs "ANT/discriminant_compositum.ml";;
needs "ANT/hermite.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "ANT/roots_of_unity.ml";;
needs "ANT/quadratic_units.ml";;
needs "ANT/stickelberger.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/sunit_rank.ml";;
needs "ANT/valuation_rank_one.ml";;
needs "ANT/absolute_values.ml";;
needs "ANT/places.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/power_basis_extension.ml";;
needs "ANT/hilbert_formula.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/frobenius_density.ml";;
needs "ANT/make.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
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
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "Library/rational_field.ml";;
needs "Elliptic/elliptic_base.ml";;
needs "Elliptic/algebra.ml";;
needs "Elliptic/ecgroup.ml";;
needs "Elliptic/polytop.ml";;
needs "Elliptic/ratheight.ml";;
needs "Elliptic/echeight.ml";;
needs "Elliptic/ecmorph.ml";;
needs "Elliptic/hasse.ml";;
needs "Elliptic/eccomp.ml";;
needs "Elliptic/ecend.ml";;
needs "Elliptic/qheight.ml";;
needs "Elliptic/ecqheight.ml";;
needs "Elliptic/canheight.ml";;
needs "Elliptic/ectors.ml";;
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "100/perfect.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "FLT/complexorders.ml";;
needs "FLT/zerologderiv.ml";;
needs "FLT/mf_group.ml";;
needs "FLT/mf_parhoms.ml";;
needs "FLT/mf_level1.ml";;
needs "FLT/mf_structure.ml";;
needs "FLT/mf_ramanujanode.ml";;
needs "FLT/mf_ecclass.ml";;
needs "FLT/mf_jpoly.ml";;
needs "FLT/modcurve_j0places.ml";;
needs "FLT/modcurve_j1728places.ml";;

let modcurve_jorderstab_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Orders through the derivative.                                            *)
(* ------------------------------------------------------------------------- *)

(* HAS_MEROMORPHIC_ORDER_OF_COMPLEX_DERIVATIVE: an analytic f vanishing at   *)
(* z has order m + 1 at z when its derivative has order m there.             *)

let HAS_MEROMORPHIC_ORDER_OF_COMPLEX_DERIVATIVE = prove
 (`!(f:complex->complex) z m.
     f analytic_on {z} /\ f z = Cx(&0) /\
     has_meromorphic_order (complex_derivative f) z (&m)
     ==> has_meromorphic_order f z (&(m + 1))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO) THEN
  SUBGOAL_THEN `(complex_derivative f) analytic_on {z:complex}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ANALYTIC_COMPLEX_DERIVATIVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(eventually (\w. complex_derivative f w = Cx(&0)) (at (z:complex)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `eventually (\w. ~(complex_derivative f w = Cx(&0))) (at (z:complex))` THEN
    UNDISCH_TAC
     `eventually (\w. complex_derivative f w = Cx(&0)) (at (z:complex))` THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    DISCH_THEN(MP_TAC o MATCH_MP EVENTUALLY_HAPPENS) THEN
    REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(eventually (\w. (f:complex->complex) w = Cx(&0)) (at z))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `z:complex`] ANALYTIC_AT_BALL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `eventually (\w. (f:complex->complex) w = Cx(&0)) (at z)` THEN
    REWRITE_TAC[EVENTUALLY_AT] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `~(eventually (\w. complex_derivative f w = Cx(&0)) (at (z:complex)))` THEN
    REWRITE_TAC[EVENTUALLY_AT] THEN
    EXISTS_TAC `min (r:real) d` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `(\w:complex. Cx(&0))`;
                   `ball(z:complex,min (r:real) d)`; `w:complex`]
      COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN) THEN
    REWRITE_TAC[COMPLEX_DERIVATIVE_CONST; OPEN_BALL; HOLOMORPHIC_ON_CONST] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `ball(z:complex,r)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_BALL THEN REAL_ARITH_TAC;
      REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_BALL] THEN X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
      ASM_CASES_TAC `u:complex = z` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[GSYM DIST_NZ] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
      UNDISCH_TAC `dist(z:complex,u) < min r d` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `z:complex`] ANALYTIC_ORDER_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `z:complex`] ANALYTIC_ORDER_POS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `k = analytic_order (f:complex->complex) z` THEN
  DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `analytic_order (complex_derivative f) z = k - 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ORDER_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\w. Cx(&k) * (g:complex->complex) w + (w - z) * complex_derivative g w`;
      `r:real`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
                   HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_BALL; ETA_AX];
      REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID;
                  COMPLEX_ENTIRE; CX_INJ; REAL_OF_NUM_EQ] THEN
      ASM_SIMP_TAC[CENTRE_IN_BALL; LE_1] THEN ASM_ARITH_TAC;
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`f:complex->complex`;
                     `\w. (w - z) pow k * (g:complex->complex) w`;
                     `ball(z:complex,r)`; `w:complex`]
        COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN) THEN
      SUBGOAL_THEN `(\w. (w - z) pow k * (g:complex->complex) w)
                    holomorphic_on ball(z,r)` ASSUME_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
                     HOLOMORPHIC_ON_CONST];
        ALL_TAC] THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[OPEN_BALL] THEN
        MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
        EXISTS_TAC `\w. (w - z) pow k * (g:complex->complex) w` THEN
        ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      BETA_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
      SUBGOAL_THEN
       `((g:complex->complex) has_complex_derivative complex_derivative g w)
        (at w)` ASSUME_TAC THENL
       [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `ball(z:complex,r)` THEN ASM_REWRITE_TAC[OPEN_BALL];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `((\w. (w - z) pow k) has_complex_derivative
         (Cx(&k) * (w - z) pow (k - 1))) (at w)` ASSUME_TAC THENL
       [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      MP_TAC(ISPECL [`\w:complex. (w - z) pow k`;
                     `Cx(&k) * (w - z) pow (k - 1)`; `g:complex->complex`;
                     `complex_derivative g w`; `w:complex`]
        HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `k = SUC(k - 1)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[complex_pow; SUC_SUB1] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_derivative f`; `z:complex`]
    HAS_MEROMORPHIC_ORDER_ANALYTIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `k - 1 = m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`complex_derivative f`; `z:complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `m + 1 = k` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  EXPAND_TAC "k" THEN MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_ANALYTIC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of j.                                                      *)
(* ------------------------------------------------------------------------- *)

(* HAS_COMPLEX_DERIVATIVE_JINV: j' = -2 pi i E4^2 E6 / Delta on the upper    *)
(* half plane.                                                               *)

let HAS_COMPLEX_DERIVATIVE_JINV = prove
 (`!z. z IN upper_halfplane
       ==> (klein_j has_complex_derivative
            (--(Cx(&2) * Cx pi * ii) * eisenstein_e 4 z pow 2 *
             eisenstein_e 6 z /
             modular_discriminant z)) (at z)`,
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `klein_j =
      \z. eisenstein_e 4 z pow 3 / modular_discriminant z` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; klein_j]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(eisenstein_e 4 has_complex_derivative
     complex_derivative (eisenstein_e 4) z)
    (at z)` ASSUME_TAC THENL
   [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC MODULAR_FORM_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`4`; `group_carrier modular_group`] THEN
    MATCH_MP_TAC EISNORM_MODULAR_FORM THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z:complex. eisenstein_e 4 z pow 3`;
    `Cx(&3) * eisenstein_e 4 z pow 2 * complex_derivative (eisenstein_e 4) z`;
    `modular_discriminant`; `Cx(&2) * Cx pi * ii * mf_e2 z *
        modular_discriminant z`; `z:complex`]
   HAS_COMPLEX_DERIVATIVE_DIV_AT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_DELTA; MODULAR_DISCRIMINANT_NONZERO]
    THEN
    FIRST_ASSUM(MP_TAC o SPEC `3` o MATCH_MP HAS_COMPLEX_DERIVATIVE_POW_AT) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  BETA_TAC THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPEC `z:complex` RAMANUJAN_E4) THEN
  MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
  ASM_REWRITE_TAC[qderiv] THEN
  SUBGOAL_THEN `~(Cx(&2) * Cx pi * ii = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; PI_NZ; II_NZ; REAL_OF_NUM_EQ;
                ARITH_EQ];
    ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Orders of E4, E6 and j - j(t).                                            *)
(* ------------------------------------------------------------------------- *)

(* Helpers.                                                                  *)

let EISNORM_4_6_HAS_MEROMORPHIC_ORDER = prove
 (`!t. t IN upper_halfplane
       ==> has_meromorphic_order (eisenstein_e 4) t
            (&(analytic_order (eisenstein_e 4) t)) /\
           has_meromorphic_order (eisenstein_e 6) t
            (&(analytic_order (eisenstein_e 6) t))`,
  X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
  ABBREV_TAC `rho = (--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)` THEN
  SUBGOAL_THEN `rho IN upper_halfplane /\
      ii IN upper_halfplane` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN REWRITE_TAC[MOEBIUS_ST_RHO; MOEBIUS_S_I];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. k = 4 \/ k = 6
      ==> eisenstein_e k holomorphic_on upper_halfplane`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `group_carrier modular_group`] THEN
    MATCH_MP_TAC EISNORM_MODULAR_FORM THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(eisenstein_e 4 ii = Cx(&0))` ASSUME_TAC THENL
   [DISCH_TAC THEN MP_TAC JINV_I_1728 THEN ASM_REWRITE_TAC[klein_j] THEN
    REWRITE_TAC[COMPLEX_POW_ZERO; ARITH_EQ; complex_div; COMPLEX_MUL_LZERO;
                CX_INJ; REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(eisenstein_e 6 rho = Cx(&0))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPEC `rho:complex` MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
    MP_TAC(SPEC `rho:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    MP_TAC JINV_RHO_ZERO THEN
    ASM_REWRITE_TAC[klein_j] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_ANALYTIC THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
     ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET];
     MATCH_MP_TAC HOLOMORPHIC_CONNECTED_NOT_EVENTUALLY_ZERO THEN
     EXISTS_TAC `upper_halfplane` THEN
     ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE]]) THENL
   [EXISTS_TAC `ii`; EXISTS_TAC `rho:complex`] THEN
  ASM_SIMP_TAC[ETA_AX; ARITH_EQ]);;

let JINV_SUB_HAS_MEROMORPHIC_ORDER = prove
 (`!t. t IN upper_halfplane
       ==> has_meromorphic_order (\z. klein_j z - klein_j t) t
            (&((2 * analytic_order (eisenstein_e 4) t +
                analytic_order (eisenstein_e 6) t) + 1))`,
  X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `t:complex` EISNORM_4_6_HAS_MEROMORPHIC_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY ABBREV_TAC [`a = analytic_order (eisenstein_e 4) t`;
                        `b = analytic_order (eisenstein_e 6) t`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_OF_COMPLEX_DERIVATIVE THEN
  REWRITE_TAC[COMPLEX_SUB_REFL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET;
                 HOLOMORPHIC_ON_SUB;
                 HOLOMORPHIC_ON_KLEIN_J; HOLOMORPHIC_ON_CONST; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `has_meromorphic_order modular_discriminant t (&0)` ASSUME_TAC
  THENL
   [SUBGOAL_THEN `modular_discriminant analytic_on {t}` ASSUME_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET;
                   HOLOMORPHIC_ON_MODULAR_DISCRIMINANT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`modular_discriminant`; `t:complex`]
           HAS_MEROMORPHIC_ORDER_ANALYTIC) THEN
    ASM_SIMP_TAC[ANALYTIC_ORDER_EQ_0; MODULAR_DISCRIMINANT_NONZERO] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[EVENTUALLY_FALSE; TRIVIAL_LIMIT_AT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `has_meromorphic_order
     (\w. --(Cx(&2) * Cx pi * ii) * eisenstein_e 4 w pow 2 * eisenstein_e 6 w *
          inv(modular_discriminant w)) t (&(2 * a + b))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`--(Cx(&2) * Cx pi * ii)`; `t:complex`]
      HAS_MEROMORPHIC_ORDER_CONST) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[COMPLEX_NEG_EQ_0; COMPLEX_ENTIRE; CX_INJ; PI_NZ; II_NZ;
                  REAL_OF_NUM_EQ; ARITH_EQ];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`eisenstein_e 4`; `t:complex`; `&a:int`; `2`]
      HAS_MEROMORPHIC_ORDER_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`modular_discriminant`; `t:complex`; `&0:int`]
      HAS_MEROMORPHIC_ORDER_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
           [`eisenstein_e 6`; `\w. inv(modular_discriminant w)`; `t:complex`;
                   `&b:int`; `--(&0):int`] HAS_MEROMORPHIC_ORDER_MUL) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
           [`\w. eisenstein_e 4 w pow 2`; `\w. eisenstein_e 6 w *
            inv(modular_discriminant w)`;
                   `t:complex`; `&2 * &a:int`; `&b + --(&0):int`]
      HAS_MEROMORPHIC_ORDER_MUL) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\w:complex. --(Cx(&2) * Cx pi * ii)`;
                   `\w. eisenstein_e 4 w pow 2 * eisenstein_e 6 w *
                       inv(modular_discriminant w)`;
                   `t:complex`; `&0:int`; `&2 * &a + &b + --(&0):int`]
      HAS_MEROMORPHIC_ORDER_MUL) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_EVENTUALLY_EQ THEN
  EXISTS_TAC
   `\w. --(Cx(&2) * Cx pi * ii) * eisenstein_e 4 w pow 2 * eisenstein_e 6 w *
        inv(modular_discriminant w)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EVENTUALLY_MONO THEN
  EXISTS_TAC `\w:complex. w IN upper_halfplane` THEN
  ASM_SIMP_TAC[EVENTUALLY_IN_OPEN; OPEN_UPPER_HALFPLANE] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
  MP_TAC(SPEC `w:complex` HAS_COMPLEX_DERIVATIVE_JINV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o C CONJ
   (ISPECL [`klein_j t`; `at (w:complex)`] HAS_COMPLEX_DERIVATIVE_CONST)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_SUB) THEN
  BETA_TAC THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[complex_div; COMPLEX_SUB_RZERO]);;

prioritize_real();;

the_interface := modcurve_jorderstab_saved_interface;;
