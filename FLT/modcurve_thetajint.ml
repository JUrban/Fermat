(* -------------------------------------------------------------------------- *)
(* Integrality over C[J] of Laurent series attached to weight 2 cusp forms on *)
(* Gamma0(n): q-parameter sums of complex Laurent series, the transfer of    *)
(* monic relations over C[j] to q-expansions, and the main statement below.  *)
(* Main statement:                                                           *)
(* ISINTEGRAL_ADJOIN_COEFF_EMB_JQ_OF_MUL_THETAL_EQ_QEXPANSION.               *)
(* General lemmas: HASSUM_QPARAM_POW_LAURENT, HASSUM_QPARAM_SUM_LAURENT,      *)
(* HASSUM_QPARAM_LCONST_LAURENT, HASSUM_JQ_COMPLEX_QPARAM,                    *)
(* HASSUM_DELTA_SERIES_COMPLEX_QPARAM (a top-level copy of the local          *)
(* QP41_DS_USUMS of FLT/modcurve_unitseries.ml),                              *)
(* HASSUM_QPARAM_INTEGRAL_ADJOIN_JQ_OF_MONIC_JINV,                            *)
(* LAURENT_THETA_COEFFMAP_COMM, LAURENT_THETA_JQ_POW6_COMPLEX,                *)
(* CUSP_FORM_GAMMA0_POW_DIV_DELTA_BOUNDED.                                    *)
(* -------------------------------------------------------------------------- *)
(* Pruned for this repository: 8 of the 10 theorems of this file are kept.   *)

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
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Elliptic/diophantine.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfheight.ml";;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/mordell.ml";;
needs "Elliptic/nagell.ml";;
needs "Elliptic/flt4.ml";;
needs "Elliptic/ecreduce.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/eisenstein.ml";;
needs "Elliptic/flt3.ml";;
needs "Elliptic/euler.ml";;
needs "Elliptic/eds.ml";;
needs "Elliptic/mwheight.ml";;
needs "Elliptic/descent2.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/mordell3.ml";;
needs "Elliptic/sylvester.ml";;
needs "Elliptic/kodaira.ml";;
needs "Elliptic/nfreduce.ml";;
needs "Algebra/powseries.ml";;
needs "Elliptic/formalgroup.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ectateseries.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "FLT/mf_jintegral.ml";;
needs "FLT/modcurve_thetaj.ml";;
needs "FLT/modcurve_unitseries.ml";;
needs "FLT/modcurve_jqsum.ml";;
needs "FLT/modcurve_phigensum.ml";;
needs "FLT/modcurve_qparam.ml";;
needs "FLT/modcurve_cosetqparam.ml";;
needs "FLT/modcurve_diffqexp.ml";;

let modcurve_thetajint_saved_interface = !the_interface;;
prioritize_num();;

let HASSUM_QPARAM_POW_LAURENT = prove
 (`!(h:real) A (f:complex->complex) n.
     &0 < h /\ A IN ring_carrier(laurent_field complex_ring) /\
     (!z. z IN upper_halfplane
          ==> ((\m:int. laurent_coeff complex_ring m A *
                        nome h (Cx(real_of_int m) * z)) family_sums (f z))
               (:int))
     ==> !z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m
                             (ring_pow (laurent_field complex_ring) A n) *
                           nome h (Cx(real_of_int m) * z))
                  family_sums (f z pow n)) (:int)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[ring_pow; complex_pow; HASSUM_QPARAM_CONST_LAURENT];
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[ring_pow; complex_pow] THEN
    MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
    ASM_SIMP_TAC[RING_POW]]);;

let HASSUM_QPARAM_SUM_LAURENT = prove
 (`!(h:real) (A:K->((1->num)->complex)#((1->num)->complex)->bool)
    (f:K->complex->complex) s.
     &0 < h /\ FINITE s /\
     (!i. i IN s ==> A i IN ring_carrier(laurent_field complex_ring)) /\
     (!i z. i IN s /\ z IN upper_halfplane
            ==> ((\m:int. laurent_coeff complex_ring m (A i) *
                          nome h (Cx(real_of_int m) * z)) family_sums (f i z))
                 (:int))
     ==> !z. z IN upper_halfplane
             ==> ((\m:int. laurent_coeff complex_ring m
                             (ring_sum (laurent_field complex_ring) s A) *
                           nome h (Cx(real_of_int m) * z))
                  family_sums (vsum s (\i. f i z))) (:int)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM_CLAUSES; VSUM_CLAUSES; COMPLEX_VEC_0;
                HASSUM_QPARAM_CONST_LAURENT];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `t:K->bool`] THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; VSUM_CLAUSES] THEN
  MATCH_MP_TAC HASSUM_QPARAM_ADD_LAURENT THEN
  ASM_SIMP_TAC[RING_SUM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[]);;

let HASSUM_QPARAM_LCONST_LAURENT = prove
 (`!(h:real) c z.
     ((\m:int. laurent_coeff complex_ring m (laurent_const complex_ring c) *
               nome h (Cx(real_of_int m) * z)) family_sums c) (:int)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`h:real`; `z:complex`] HASSUM_QPARAM_CONST_LAURENT) THEN
  DISCH_THEN(MP_TAC o ISPEC `c:complex` o MATCH_MP FAMILY_SUMS_COMPLEX_LMUL o
             CONJUNCT1) THEN
  REWRITE_TAC[COMPLEX_MUL_RID] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_1)
    (MP_TAC o CONJUNCT2)) THEN
  DISCH_THEN(fun th -> SIMP_TAC[th; COMPLEX_RING_CLAUSES; IN_UNIV]) THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  CONV_TAC COMPLEX_RING);;

let HASSUM_JQ_COMPLEX_QPARAM = prove
 (`!z. z IN upper_halfplane
       ==> ((\m:int. laurent_coeff complex_ring m (modular_jq complex_ring) *
                     nome (&1) (Cx(real_of_int m) * z)) family_sums
                         (klein_j z))
            (:int)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    MODULAR_JQ_COEFFMAP) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
              RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(MATCH_MP LAURENT_COEFFMAP
   (CONJ FIELD_RATIONAL_FIELD (CONJ FIELD_COMPLEX_RING
     (CONJ RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX
       (CONJUNCT1(MATCH_MP MODULAR_JQ FIELD_RATIONAL_FIELD)))))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  REWRITE_TAC[klein_j] THEN MATCH_MP_TAC HASSUM_JQ_QPARAM THEN
  ASM_REWRITE_TAC[]);;

let HASSUM_DELTA_SERIES_COMPLEX_QPARAM =
  let QP41_DSC = prove
   (`delta_series IN ring_carrier(laurent_field rational_field) /\
     !i. laurent_coeff rational_field i delta_series =
         if &1 <= i then rpowser_pow dedekind_eta_unit 24 (num_of_int(i - &1))
         else &0`,
    MP_TAC(ISPECL [`rational_field`;
                   `\i:int. if &1 <= i
                            then rpowser_pow dedekind_eta_unit 24
                                   (num_of_int(i - &1))
                            else &0`; `&1:int`] LAURENT_OF) THEN
    REWRITE_TAC[GSYM delta_series; FIELD_RATIONAL_FIELD;
                RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    BETA_TAC THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RATIONAL_NUM] THEN
      MESON_TAC[RATIONAL_INTEGER; RPOWSER_POW_INTEGER;
                DEDEKIND_ETA_UNIT_INTEGER];
      SIMP_TAC[GSYM INT_NOT_LE]]) in
  prove
   (`!z. z IN upper_halfplane
         ==> ((\m. laurent_coeff complex_ring m
                     (laurent_coeffmap (rational_field,complex_ring) Cx
                                       delta_series) *
                   nome (&1) (Cx(real_of_int m) * z)) family_sums
                       (modular_discriminant z))
              (:int)`,
    let qp41_hol = prove
     (`(\w. cexp(ldelta w) pow 24) holomorphic_on ball(Cx(&0),&1)`,
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      MATCH_MP_TAC POWER_SERIES_HOLOMORPHIC THEN
      MAP_EVERY EXISTS_TAC [`\k. Cx(dedekind_eta_unit k)`; `from 0`] THEN
      REWRITE_TAC[COMPLEX_SUB_RZERO; COMPLEX_IN_BALL_0] THEN
      REWRITE_TAC[DEDEKIND_ETA_UNIT_SUMS]) in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!w. norm w < &1
          ==> ((\n. Cx(rpowser_pow dedekind_eta_unit 24 n) * w pow n) sums
               (cexp(ldelta w) pow 24)) (from 0)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `!n. higher_complex_derivative n (\w. cexp(ldelta w) pow 24) (Cx(&0)) /
            Cx(&(FACT n)) = Cx(rpowser_pow dedekind_eta_unit 24 n)`
       (fun th -> REWRITE_TAC[GSYM th]) THENL
       [MP_TAC(ISPECL
         [`&1:real`; `\z. cexp(ldelta(nome (&1) z)) pow 24`;
          `\n. higher_complex_derivative n (\w. cexp(ldelta w) pow 24)
                 (Cx(&0)) / Cx(&(FACT n))`;
          `\n. Cx(rpowser_pow dedekind_eta_unit 24 n)`] QEXPANSION_UNIQUE) THEN
        REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THEN
        X_GEN_TAC `y:complex` THEN DISCH_TAC THENL
         [MP_TAC(ISPECL [`\w. cexp(ldelta w) pow 24`; `Cx(&0)`;
                         `nome (&1) y`; `&1:real`] HOLOMORPHIC_POWER_SERIES)
                             THEN
          ASM_SIMP_TAC[qp41_hol; COMPLEX_IN_BALL_0; COMPLEX_SUB_RZERO;
                       NORM_QNOME_1_LT];
          MP_TAC(SPEC `24` QEXP1_ETA_UNIT_POW) THEN REWRITE_TAC[ARITH] THEN
          DISCH_THEN(fun th -> MP_TAC(CONJUNCT1 th) THEN
                               REWRITE_TAC[CONJUNCT2 th; qexp1]) THEN
          DISCH_THEN(MP_TAC o SPEC `y:complex`) THEN ASM_SIMP_TAC[]];
        REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`\w. cexp(ldelta w) pow 24`; `Cx(&0)`;
                       `w:complex`; `&1:real`] HOLOMORPHIC_POWER_SERIES) THEN
        ASM_SIMP_TAC[qp41_hol; COMPLEX_IN_BALL_0; COMPLEX_SUB_RZERO]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\n. Cx(rpowser_pow dedekind_eta_unit 24 n)`;
                   `\w. cexp(ldelta w) pow 24`; `1`; `z:complex`]
           USUMS_QNOME_SHIFTED_POWER_SERIES) THEN
    ASM_SIMP_TAC[NORM_QNOME_1_LT] THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`; `delta_series`]
           LAURENT_COEFFMAP) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
      RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX;
                QP41_DSC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    REWRITE_TAC[MODULAR_DISCRIMINANT_LDELTA; COMPLEX_POW_1; CEXP_N] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[]);;

let HASSUM_QPARAM_INTEGRAL_ADJOIN_JQ_OF_MONIC_JINV = prove
 (`!A B (a:complex->complex) (b:complex->complex) (G:complex->complex) d n
    (c:num->num->complex).
     A IN ring_carrier(laurent_field complex_ring) /\
     B IN ring_carrier(laurent_field complex_ring) /\
     ~(B = ring_0(laurent_field complex_ring)) /\
     (!z. z IN upper_halfplane
          ==> ((\m:int. laurent_coeff complex_ring m A *
                        nome (&1) (Cx(real_of_int m) * z)) family_sums (a z))
               (:int)) /\
     (!z. z IN upper_halfplane
          ==> ((\m:int. laurent_coeff complex_ring m B *
                        nome (&1) (Cx(real_of_int m) * z)) family_sums (b z))
               (:int)) /\
     (!z. z IN upper_halfplane ==> G z * b z = a z) /\ 1 <= d /\
     (!z. z IN upper_halfplane
          ==> G z pow d +
              vsum (0..d - 1)
                (\i. vsum (0..n) (\k. c i k * klein_j z pow k) * G z pow i) =
              Cx(&0))
     ==> integral_element
          (subring_generated (laurent_field complex_ring)
            (modular_jq complex_ring INSERT
             IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
           laurent_field complex_ring) I
          (ring_mul (laurent_field complex_ring) A
             (ring_inv (laurent_field complex_ring) B))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(CONJUNCT1(MATCH_MP LAURENT_FIELD FIELD_COMPLEX_RING)) THEN DISCH_TAC
      THEN
  SUBGOAL_THEN `modular_jq complex_ring IN ring_carrier(laurent_field
      complex_ring)` ASSUME_TAC THENL
   [SIMP_TAC[MODULAR_JQ; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. laurent_const complex_ring c IN ring_carrier(laurent_field
      complex_ring)` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING) THEN
       SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN `!i z. z IN upper_halfplane ==> ((\m:int. laurent_coeff
complex_ring m (ring_sum (laurent_field complex_ring) (0..n) (\k.
ring_mul (laurent_field complex_ring) (laurent_const complex_ring
((c:num->num->complex) i k)) (ring_pow (laurent_field complex_ring)
(modular_jq complex_ring) k))) * nome (&1) (Cx(real_of_int m) * z))
                                    family_sums
                                        ((vsum (0..n)
                                            (\k. (c:num->num->complex) i k *
                                                klein_j z pow k))))
                                    (:int)`
      ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC HASSUM_QPARAM_SUM_LAURENT THEN
    REWRITE_TAC[REAL_LT_01; FINITE_NUMSEG] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN X_GEN_TAC `k:num` THEN
        DISCH_TAC THEN
    MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
    ASM_SIMP_TAC[RING_POW; REAL_LT_01; HASSUM_QPARAM_LCONST_LAURENT] THEN
    MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN
    ASM_REWRITE_TAC[REAL_LT_01; HASSUM_JQ_COMPLEX_QPARAM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane ==> ((\m:int. laurent_coeff
complex_ring m (ring_add (laurent_field complex_ring) (ring_pow
(laurent_field complex_ring) A d) (ring_sum (laurent_field complex_ring)
(0..d - 1) (\i. ring_mul (laurent_field complex_ring) (ring_mul
(laurent_field complex_ring) (ring_sum (laurent_field complex_ring)
(0..n) (\k. ring_mul (laurent_field complex_ring) (laurent_const
complex_ring ((c:num->num->complex) i k)) (ring_pow (laurent_field
complex_ring) (modular_jq complex_ring) k))) (ring_pow (laurent_field
complex_ring) B (d - i))) (ring_pow (laurent_field complex_ring) A i))))
* nome (&1) (Cx(real_of_int m) * z))
                                  family_sums ((a:complex->complex) z pow d +
       vsum (0..d - 1)
           (\i. ((vsum (0..n) (\k. (c:num->num->complex) i k * klein_j
       z pow k)) * (b:complex->complex) z pow (d - i)) * a z pow i))) (:int)`
      ASSUME_TAC THENL
   [MATCH_MP_TAC HASSUM_QPARAM_ADD_LAURENT THEN
    ASM_SIMP_TAC[RING_POW; RING_SUM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN ASM_REWRITE_TAC[REAL_LT_01];
      ALL_TAC] THEN
    MATCH_MP_TAC HASSUM_QPARAM_SUM_LAURENT THEN
    REWRITE_TAC[REAL_LT_01; FINITE_NUMSEG] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUM]; ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN X_GEN_TAC `i:num` THEN
        DISCH_TAC THEN
    MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; RING_SUM; REAL_LT_01] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
      ASM_SIMP_TAC[RING_POW; RING_SUM; REAL_LT_01] THEN
      MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN ASM_REWRITE_TAC[REAL_LT_01];
      MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN ASM_REWRITE_TAC[REAL_LT_01]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane ==> ((\m:int. laurent_coeff
complex_ring m (ring_add (laurent_field complex_ring) (ring_pow
(laurent_field complex_ring) A d) (ring_sum (laurent_field complex_ring)
(0..d - 1) (\i. ring_mul (laurent_field complex_ring) (ring_mul
(laurent_field complex_ring) (ring_sum (laurent_field complex_ring)
(0..n) (\k. ring_mul (laurent_field complex_ring) (laurent_const
complex_ring ((c:num->num->complex) i k)) (ring_pow (laurent_field
complex_ring) (modular_jq complex_ring) k))) (ring_pow (laurent_field
complex_ring) B (d - i))) (ring_pow (laurent_field complex_ring) A i))))
* nome (&1) (Cx(real_of_int m) * z)) family_sums (Cx(&0))) (:int)` ASSUME_TAC
THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:complex->complex) z pow d + vsum (0..d - 1) (\i. ((vsum
        (0..n) (\k. (c:num->num->complex) i k * klein_j z pow k)) *
        (b:complex->complex) z pow (d - i)) * a z pow i) = Cx(&0)` ASSUME_TAC
        THENL
     [UNDISCH_TAC `!z. z IN upper_halfplane ==> (G:complex->complex) z *
         (b:complex->complex) z = (a:complex->complex) z` THEN
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `!z. z IN upper_halfplane
          ==> (G:complex->complex) z pow d + vsum (0..d
          - 1) (\i. (vsum (0..n) (\k. (c:num->num->complex) i k * klein_j z pow
          k)) * G z pow i) = Cx(&0)` THEN
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
          DISCH_TAC THEN
      SUBGOAL_THEN `!(x:complex) y p e. e <= d ==> (p * y pow (d - e)) * (x *
          y) pow e = y pow d * (p * x pow e)` ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC o
           REWRITE_RULE[LE_EXISTS]) THEN
        REWRITE_TAC[ADD_SUB2; COMPLEX_POW_ADD; COMPLEX_POW_MUL] THEN CONV_TAC
            COMPLEX_RING;
        ALL_TAC] THEN
      SUBGOAL_THEN `vsum (0..d - 1) (\i. ((vsum (0..n) (\k.
          (c:num->num->complex) i k * klein_j z pow k)) *
              (b:complex->complex) z
          pow (d - i)) * ((G:complex->complex) z * b z) pow i) = b z pow d *
          vsum (0..d - 1) (\i. (vsum (0..n) (\k. (c:num->num->complex) i k *
          klein_j z pow k)) * G z pow i)` SUBST1_TAC THENL
       [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN MATCH_MP_TAC
           VSUM_EQ_NUMSEG THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC
            THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_POW_MUL] THEN
      MATCH_MP_TAC(COMPLEX_RING `!x y s:complex. x + s = Cx(&0) ==> x * y + y
          * s = Cx(&0)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_add (laurent_field complex_ring) (ring_pow
      (laurent_field complex_ring) A d) (ring_sum (laurent_field complex_ring)
      (0..d - 1) (\i. ring_mul (laurent_field complex_ring) (ring_mul
      (laurent_field complex_ring) (ring_sum (laurent_field complex_ring)
      (0..n) (\k. ring_mul (laurent_field complex_ring) (laurent_const
      complex_ring ((c:num->num->complex) i k)) (ring_pow (laurent_field
      complex_ring) (modular_jq complex_ring) k))) (ring_pow (laurent_field
      complex_ring) B (d - i))) (ring_pow (laurent_field complex_ring) A i))))
      = ring_0 (laurent_field complex_ring)` MP_TAC THENL
   [MATCH_MP_TAC LAURENT_QPARAM_COEFF_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`&1:real`; `\z:complex. Cx(&0)`] THEN
    ASM_SIMP_TAC[REAL_LT_01; RING_0; RING_ADD; RING_POW; RING_SUM;
                 HASSUM_QPARAM_CONST_LAURENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (laurent_field complex_ring) B` ASSUME_TAC THENL
      [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  ABBREV_TAC `x = ring_mul (laurent_field complex_ring) A (ring_inv
      (laurent_field complex_ring) B)` THEN
  SUBGOAL_THEN `x IN ring_carrier (laurent_field complex_ring)` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `A = ring_mul (laurent_field complex_ring) x B` SUBST1_TAC THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV;
       RING_MUL_LINV; RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sum (laurent_field complex_ring) (0..d - 1) (\i. ring_mul
      (laurent_field complex_ring) (ring_mul (laurent_field complex_ring)
      (ring_sum (laurent_field complex_ring) (0..n) (\k. ring_mul
      (laurent_field complex_ring) (laurent_const complex_ring
      ((c:num->num->complex) i k)) (ring_pow (laurent_field complex_ring)
      (modular_jq complex_ring) k))) (ring_pow (laurent_field complex_ring) B
      (d - i))) (ring_pow (laurent_field complex_ring) (ring_mul
      (laurent_field complex_ring) x B) i)) = ring_mul (laurent_field
      complex_ring) (ring_pow (laurent_field complex_ring) B d) (ring_sum
      (laurent_field complex_ring) (0..d - 1) (\i. ring_mul (laurent_field
      complex_ring) (ring_sum (laurent_field complex_ring) (0..n) (\k.
      ring_mul (laurent_field complex_ring) (laurent_const complex_ring
      ((c:num->num->complex) i k)) (ring_pow (laurent_field complex_ring)
      (modular_jq complex_ring) k))) (ring_pow (laurent_field complex_ring) x
      i)))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_POW; RING_MUL; RING_SUM;
       FINITE_NUMSEG] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?k:num. (d:num) = i + k` (CHOOSE_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[GSYM LE_EXISTS] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[ADD_SUB2; RING_POW_ADD; RING_MUL_POW] THEN
    MATCH_MP_TAC(RING_RULE `!(L:C ring) p bi bk xi. ring_mul L (ring_mul L p
        bk) (ring_mul L xi bi) = ring_mul L (ring_mul L bi bk) (ring_mul L p
        xi)`) THEN
    ASM_SIMP_TAC[RING_POW; RING_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW] THEN
  SUBGOAL_THEN `!s:((1->num)->complex)#((1->num)->complex)->bool. s IN
      ring_carrier (laurent_field complex_ring) ==> ring_add (laurent_field
      complex_ring) (ring_mul (laurent_field complex_ring) (ring_pow
      (laurent_field complex_ring) x d) (ring_pow (laurent_field complex_ring)
      B d)) (ring_mul (laurent_field complex_ring) (ring_pow (laurent_field
      complex_ring) B d) s) = ring_mul (laurent_field complex_ring) (ring_pow
      (laurent_field complex_ring) B d) (ring_add (laurent_field complex_ring)
      (ring_pow (laurent_field complex_ring) x d) s)` (fun th ->
      ASM_SIMP_TAC[th; RING_SUM]) THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(RING_RULE `!(L:C ring) a b s. ring_add
       L (ring_mul L a b) (ring_mul L b s) = ring_mul L b (ring_add L a s)`)
       THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; FIELD_POW_EQ_0; RING_POW; RING_ADD; RING_SUM]
      THEN DISCH_TAC THEN
  SUBGOAL_THEN `(modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring)) SUBSET ring_carrier
      (laurent_field complex_ring)` ASSUME_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subring_generated (laurent_field complex_ring)
      (modular_jq complex_ring INSERT IMAGE (laurent_const complex_ring)
      (ring_carrier complex_ring))) subring_of (laurent_field complex_ring)`
      ASSUME_TAC THENL
   [REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. (ring_sum (laurent_field complex_ring) (0..n) (\k.
      ring_mul (laurent_field complex_ring) (laurent_const complex_ring
      ((c:num->num->complex) i k)) (ring_pow (laurent_field complex_ring)
      (modular_jq complex_ring) k))) IN ring_carrier (subring_generated
      (laurent_field complex_ring) (modular_jq complex_ring INSERT IMAGE
      (laurent_const complex_ring) (ring_carrier complex_ring)))` ASSUME_TAC
      THENL
   [GEN_TAC THEN MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN DISJ2_TAC THEN
      EXISTS_TAC `(c:num->num->complex) i k` THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN ASM_REWRITE_TAC[IN_INSERT]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(subring_generated (laurent_field complex_ring) (modular_jq
      complex_ring INSERT IMAGE (laurent_const complex_ring) (ring_carrier
      complex_ring)))`; `(laurent_field complex_ring)`;
      `I:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
      complex)#((1->num)->complex)->bool)`;
      `x:((1->num)->complex)#((1->num)->complex)->bool`]
    INTEGRAL_ELEMENT_ALT) THEN
  REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[I_THM] THEN
  EXISTS_TAC `d:num` THEN
  EXISTS_TAC `\i. if i = d then ring_1 (laurent_field complex_ring) else
      (ring_sum (laurent_field complex_ring) (0..n) (\k. ring_mul
      (laurent_field complex_ring) (laurent_const complex_ring
      ((c:num->num->complex) i k)) (ring_pow (laurent_field complex_ring)
      (modular_jq complex_ring) k)))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_1 (subring_generated (laurent_field complex_ring)
      (modular_jq complex_ring INSERT IMAGE (laurent_const complex_ring)
      (ring_carrier complex_ring))) = ring_1 (laurent_field complex_ring)`
      SUBST1_TAC THENL
   [REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[IN_SUBRING_1];
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < d` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_RIGHT; LE_0; RING_MUL; RING_1; RING_POW] THEN
  SUBGOAL_THEN `ring_sum (laurent_field complex_ring) (0..d - 1) (\i. ring_mul
      (laurent_field complex_ring) (if i = d then ring_1 (laurent_field
      complex_ring) else (ring_sum (laurent_field complex_ring) (0..n) (\k.
      ring_mul (laurent_field complex_ring) (laurent_const complex_ring
      ((c:num->num->complex) i k)) (ring_pow (laurent_field complex_ring)
      (modular_jq complex_ring) k)))) (ring_pow (laurent_field complex_ring) x
      i)) = ring_sum (laurent_field complex_ring) (0..d - 1) (\i. ring_mul
      (laurent_field complex_ring) (ring_sum (laurent_field complex_ring)
      (0..n) (\k. ring_mul (laurent_field complex_ring) (laurent_const
      complex_ring ((c:num->num->complex) i k)) (ring_pow (laurent_field
      complex_ring) (modular_jq complex_ring) k))) (ring_pow (laurent_field
      complex_ring) x i))` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_POW] THEN
  TRANS_TAC EQ_TRANS `ring_add (laurent_field complex_ring) (ring_pow
      (laurent_field complex_ring) x d) (ring_sum (laurent_field complex_ring)
      (0..d - 1) (\i. ring_mul (laurent_field complex_ring) (ring_sum
      (laurent_field complex_ring) (0..n) (\k. ring_mul (laurent_field
      complex_ring) (laurent_const complex_ring ((c:num->num->complex) i k))
      (ring_pow (laurent_field complex_ring) (modular_jq complex_ring) k)))
      (ring_pow (laurent_field complex_ring) x i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(RING_RULE `!(L:C ring) a b. ring_add L a b = ring_add L b a`)
       THEN
    ASM_SIMP_TAC[RING_SUM; RING_POW];
    ASM_REWRITE_TAC[]]);;

let LAURENT_THETA_COEFFMAP_COMM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) w.
     field k /\ field l /\ ring_homomorphism(k,l) h /\
     w IN ring_carrier(laurent_field k)
     ==> laurent_theta l (laurent_coeffmap (k,l) h w) =
         laurent_coeffmap (k,l) h (laurent_theta k w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
  EXISTS_TAC `l:B ring` THEN
  ASM_SIMP_TAC[LAURENT_THETA; LAURENT_COEFFMAP] THEN GEN_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
    MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th; RING_OF_INT;
    LAURENT_COEFF_IN_CARRIER]));;

let LAURENT_THETA_JQ_POW6_COMPLEX =
  let DSC = prove
   (`delta_series IN ring_carrier(laurent_field rational_field) /\
     !i. laurent_coeff rational_field i delta_series =
         if &1 <= i then rpowser_pow dedekind_eta_unit 24 (num_of_int(i - &1))
         else &0`,
    MP_TAC(ISPECL [`rational_field`;
                   `\i:int. if &1 <= i
                            then rpowser_pow dedekind_eta_unit 24
                                   (num_of_int(i - &1))
                            else &0`; `&1:int`] LAURENT_OF) THEN
    REWRITE_TAC[GSYM delta_series; FIELD_RATIONAL_FIELD;
                RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    BETA_TAC THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RATIONAL_NUM] THEN
      MESON_TAC[RATIONAL_INTEGER; RPOWSER_POW_INTEGER;
                DEDEKIND_ETA_UNIT_INTEGER];
      SIMP_TAC[GSYM INT_NOT_LE]]) in
  let JQC = prove
   (`modular_jq rational_field IN ring_carrier(laurent_field rational_field)`,
    SIMP_TAC[MODULAR_JQ; FIELD_RATIONAL_FIELD]) in
  let SUBC = prove
   (`ring_sub (laurent_field rational_field) (modular_jq rational_field)
       (ring_of_num (laurent_field rational_field) 1728) IN
     ring_carrier(laurent_field rational_field)`,
    SIMP_TAC[RING_SUB; RING_OF_NUM; JQC]) in
  prove
   (`laurent_coeffmap (rational_field,complex_ring) Cx delta_series IN
     ring_carrier(laurent_field complex_ring) /\
     ring_pow (laurent_field complex_ring)
       (laurent_theta complex_ring (modular_jq complex_ring)) 6 =
     ring_mul (laurent_field complex_ring)
       (ring_mul (laurent_field complex_ring)
         (ring_pow (laurent_field complex_ring) (modular_jq complex_ring) 4)
         (ring_pow (laurent_field complex_ring)
           (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
             (ring_of_num (laurent_field complex_ring) 1728)) 3))
       (laurent_coeffmap (rational_field,complex_ring) Cx delta_series)`,
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_LAURENT_COEFFMAP
      (CONJ FIELD_RATIONAL_FIELD
        (CONJ FIELD_COMPLEX_RING RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX))) THEN
    DISCH_THEN(fun hom ->
      CONJ_TAC THENL
       [MP_TAC hom THEN REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]
        THEN MESON_TAC[CONJUNCT1 DSC];
        ALL_TAC] THEN
      MP_TAC(AP_TERM `laurent_coeffmap (rational_field,complex_ring) Cx`
                     LAURENT_THETA_JQ_POW6) THEN
      SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW hom;
               MATCH_MP RING_HOMOMORPHISM_MUL hom;
               MATCH_MP RING_HOMOMORPHISM_SUB hom;
               MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM hom;
               RING_POW; RING_MUL; RING_OF_NUM; LAURENT_THETA;
               FIELD_RATIONAL_FIELD;
               JQC; SUBC; CONJUNCT1 DSC]) THEN
    SIMP_TAC[GSYM LAURENT_THETA_COEFFMAP_COMM; JQC;
             FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
             RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
    SIMP_TAC[MODULAR_JQ_COEFFMAP; FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
             RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX]);;

(* -------------------------------------------------------------------------- *)
(* For a weight 2 cusp form f on Gamma0(n) and a complex Laurent series Y     *)
(* with Y * theta(J) equal to the q-expansion of f (J the Laurent series of   *)
(* the j-invariant, theta = q d/dq), the series Y^6 * J^4 * (J - 1728)^3 is   *)
(* integral over C[J]. Proof: theta(J)^6 = J^4 (J - 1728)^3 Delta             *)
(* (LAURENT_THETA_JQ_POW6_COMPLEX), so Y^6 J^4 (J - 1728)^3 = F^6 / Delta     *)
(* with F the q-expansion of f; f^6 / Delta is a Gamma(n)-invariant function  *)
(* with a monic relation over C[j] (GAMMAN_MODFUN_INTEGRAL_J,                 *)
(* CUSP_FORM_GAMMA0_POW_DIV_DELTA_BOUNDED), which transfers to the            *)
(* q-expansions (HASSUM_QPARAM_INTEGRAL_ADJOIN_JQ_OF_MONIC_JINV).             *)
(* -------------------------------------------------------------------------- *)

the_interface := modcurve_thetajint_saved_interface;;
