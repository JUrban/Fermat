(* -------------------------------------------------------------------------- *)
(* The full-level function fields of levels p * p and p * p * l (p, l         *)
(* distinct primes) are generated over the constants by finitely many         *)
(* q-expansions of j.                                                        *)
(* Main statements: X0_FUNCTION_FIELD_FULL_SQ,                               *)
(* X0_FUNCTION_FIELD_FULL_SQ_MUL_PRIME.                                      *)
(* General lemmas: DIVIDES_PRIME_SQ, DIVIDES_PRIME_SQ_MUL_PRIME; helpers      *)
(* MODULAR_PHIGEN_SLOT_SEPARABLE, MODULAR_PHIGEN_SLOT_ROOTS (promoted copies  *)
(* of local lets of FLT/modcurve_jqprimeadjoin.ml) and                        *)
(* LAURENT_QEXPAND_JQ_MUL_PRIMES_IN_SUBFIELD.                                 *)
(* -------------------------------------------------------------------------- *)
(* Pruned for this repository: 2 of the 7 theorems of this file are kept.    *)

needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/matroids.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/products.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "Library/floor.ml";;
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
needs "Library/ring_groups.ml";;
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
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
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
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_x0.ml";;
needs "FLT/modcurve_jqprimeadjoin.ml";;

let modcurve_fullsq_saved_interface = !the_interface;;
prioritize_num();;

(* The X-slice at j(q^(p d)) of a monic modular polynomial datum for p,
   mapped to a field L with an element z of order p q: a separable
   polynomial over the Laurent series of L. A promoted copy of the local
   let QH_SLOT_SEP of LAURENT_QEXPAND_JQ_IN_ADJOIN_PRIMES in
   FLT/modcurve_jqprimeadjoin.ml. *)
let MODULAR_PHIGEN_SLOT_SEPARABLE = prove
 (`!(L:B ring) (h:real->B) z p q (c:num->num->int) m d P.
        field L /\ ring_homomorphism(rational_field,L) h /\
        z IN ring_carrier L /\ ring_order L z = p * q /\
        prime p /\ ~(q = 0) /\ ~(d = 0) /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi p) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi p < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
         (laurent_qexpand rational_field p (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        P = laurent_coeffmap (rational_field,L) h o
            (\v:1->num. ring_sum (laurent_field rational_field) (0..m)
              (\b. ring_mul (laurent_field rational_field)
                    (laurent_const rational_field
                      (ring_of_int rational_field (c (v one) b)))
                    (ring_pow (laurent_field rational_field)
                      (laurent_qexpand rational_field (p * d)
                         (modular_jq rational_field)) b)))
        ==> P IN ring_carrier(poly_ring (laurent_field L) (:1)) /\
            poly_separable (laurent_field L) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p * d = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_psi p <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!b. (c:num->num->int) (dedekind_psi p) b = if b = 0 then &1 else &0`
         THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPEC `rational_field` MODULAR_JQ) THEN
  MP_TAC(ISPEC `L:B ring` MODULAR_JQ) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,L) h o
    (\v:1->num. ring_sum (laurent_field rational_field) (0..m)
      (\b. ring_mul (laurent_field rational_field)
            (laurent_const rational_field
              (ring_of_int rational_field ((c:num->num->int) (v one) b)))
            (ring_pow (laurent_field rational_field)
              (laurent_qexpand rational_field (p * d)
                 (modular_jq rational_field)) b))) =
    (\v:1->num. ring_sum (laurent_field L) (0..m)
          (\b. ring_mul (laurent_field L)
                (laurent_const L (ring_of_int L (c (v one) b)))
                (ring_pow (laurent_field L)
                  (laurent_qexpand L (p * d) (modular_jq (L:B ring))) b)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `L:B ring`;
                   `laurent_coeffmap (rational_field,L:B ring) h`;
                   `c:num->num->int`; `m:num`;
                   `laurent_qexpand rational_field (p * d)
                      (modular_jq rational_field)`]
      LAURENT_ZPOLY2_SLICE_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; LAURENT_QEXPAND;
                 RING_HOMOMORPHISM_LAURENT_COEFFMAP] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND; MODULAR_JQ_COEFFMAP;
                 FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPEC `L:B ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `laurent_qexpand L p (modular_jq L) IN ring_carrier(laurent_field L) /\
    laurent_qexpand L (p * d) (modular_jq L) IN
      ring_carrier(laurent_field(L:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`L:B ring`; `c:num->num->int`; `m:num`;
                   `dedekind_psi p`;
                   `laurent_qexpand L (p * d) (modular_jq (L:B ring))`]
      LAURENT_ZPOLY2_SLICE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\v:1->num. ring_sum (laurent_field L) (0..m)
       (\b. ring_mul (laurent_field L)
             (laurent_const L (ring_of_int L (c (v one) b)))
             (ring_pow (laurent_field L)
               (laurent_qexpand L (p * d) (modular_jq (L:B ring))) b))) =
    laurent_qexpand L d o
    (\v:1->num. ring_sum (laurent_field L) (0..m)
       (\b. ring_mul (laurent_field L)
             (laurent_const L (ring_of_int L (c (v one) b)))
             (ring_pow (laurent_field L)
               (laurent_qexpand L p (modular_jq (L:B ring))) b)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`L:B ring`; `L:B ring`; `laurent_qexpand (L:B ring) d`;
                   `c:num->num->int`; `m:num`;
                   `laurent_qexpand L p (modular_jq (L:B ring))`]
      LAURENT_ZPOLY2_SLICE_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; LAURENT_QEXPAND_QEXPAND]
        THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  MATCH_MP_TAC POLY_SEPARABLE_MONOMORPHIC_IMAGE THEN
  EXISTS_TAC `laurent_field(L:B ring)` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`L:B ring`; `c:num->num->int`; `m:num`;
                   `dedekind_psi p`;
                   `laurent_qexpand L p (modular_jq (L:B ring))`]
      LAURENT_ZPOLY2_SLICE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULAR_JQN_SLICE_SEPARABLE_OF_PRIMITIVE_ROOT THEN
  EXISTS_TAC `ring_pow L z q:B` THEN ASM_SIMP_TAC[RING_POW] THEN
  MP_TAC(ISPECL [`L:B ring`; `z:B`; `q:num`] RING_ORDER_POW) THEN
  ASM_SIMP_TAC[DIVIDES_LMUL; DIVIDES_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT]);;

(* The same slice splits, with roots j(q^(p p d)) and j(z^(b q) q^d) for
   b < p. A promoted copy of the local let QH_SLOT_ROOTS of
   LAURENT_QEXPAND_JQ_IN_ADJOIN_PRIMES in FLT/modcurve_jqprimeadjoin.ml. *)
let MODULAR_PHIGEN_SLOT_ROOTS = prove
 (`!(L:B ring) (h:real->B) z p q (c:num->num->int) m d P.
        field L /\ ring_homomorphism(rational_field,L) h /\
        z IN ring_carrier L /\ ring_order L z = p * q /\
        prime p /\ ~(q = 0) /\ ~(d = 0) /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi p) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi p < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
         (laurent_qexpand rational_field p (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        P = laurent_coeffmap (rational_field,L) h o
            (\v:1->num. ring_sum (laurent_field rational_field) (0..m)
              (\b. ring_mul (laurent_field rational_field)
                    (laurent_const rational_field
                      (ring_of_int rational_field (c (v one) b)))
                    (ring_pow (laurent_field rational_field)
                      (laurent_qexpand rational_field (p * d)
                         (modular_jq rational_field)) b)))
        ==> poly_splits (laurent_field L) P /\
            !y. y IN ring_carrier(laurent_field L)
                ==> (poly_eval (laurent_field L) P y =
                     ring_0 (laurent_field L) <=>
                     y = laurent_qexpand L (p * (p * d)) (modular_jq L) \/
                     ?b. b < p /\
                         y = laurent_qexpand L d
                              (laurent_qtwist L (ring_pow L z (b * q))
                                 (modular_jq L)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p * d = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_psi p <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!b. (c:num->num->int) (dedekind_psi p) b = if b = 0 then &1 else &0`
         THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPEC `rational_field` MODULAR_JQ) THEN
  MP_TAC(ISPEC `L:B ring` MODULAR_JQ) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,L) h o
    (\v:1->num. ring_sum (laurent_field rational_field) (0..m)
      (\b. ring_mul (laurent_field rational_field)
            (laurent_const rational_field
              (ring_of_int rational_field ((c:num->num->int) (v one) b)))
            (ring_pow (laurent_field rational_field)
              (laurent_qexpand rational_field (p * d)
                 (modular_jq rational_field)) b))) =
    (\v:1->num. ring_sum (laurent_field L) (0..m)
          (\b. ring_mul (laurent_field L)
                (laurent_const L (ring_of_int L (c (v one) b)))
                (ring_pow (laurent_field L)
                  (laurent_qexpand L (p * d) (modular_jq (L:B ring))) b)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `L:B ring`;
                   `laurent_coeffmap (rational_field,L:B ring) h`;
                   `c:num->num->int`; `m:num`;
                   `laurent_qexpand rational_field (p * d)
                      (modular_jq rational_field)`]
      LAURENT_ZPOLY2_SLICE_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; LAURENT_QEXPAND;
                 RING_HOMOMORPHISM_LAURENT_COEFFMAP] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND; MODULAR_JQ_COEFFMAP;
                 FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPEC `L:B ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `~(z = ring_0(L:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`L:B ring`; `z:B`] RING_POW_RING_ORDER) THEN
    ASM_SIMP_TAC[RING_POW_ZERO; RING_0; MULT_EQ_0] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL; TRIVIAL_RING_10];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `c:num->num->int`; `m:num`;
                 `laurent_qexpand L (p * d) (modular_jq (L:B ring))`]
    LAURENT_ZPOLY2_SLICE_POLY_EXTEND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND] THEN ASM_MESON_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`L:B ring`; `(p:num) * q`; `z:B`; `p:num`; `c:num->num->int`;
                 `m:num`; `d:num`; `ring_1 L:B`]
    MODULAR_PHIGEN_SPLITS_PRIME_AT_SLOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; RING_1;
                    NUMBER_RULE `(p:num) divides p * q`] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL; TRIVIAL_RING_10];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_ONE; LAURENT_QTWIST_1; RING_MUL_LID; RING_POW;
               DIV_MULT] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field(L:B ring)`;
    `laurent_qexpand L (p * (p * d)) (modular_jq (L:B ring))`;
    `\b. laurent_qexpand L d
           (laurent_qtwist L (ring_pow L z (b * q)) (modular_jq (L:B ring)))`;
    `{b:num | b < p}`] POLY_X_MINUS_PRODUCT_SPLITS_ROOTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FINITE_NUMSEG_LT; LAURENT_QEXPAND;
                 MULT_EQ_0; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[LAURENT_QEXPAND]
     `!(k:B ring) n z. field k /\ ~(n = 0) /\ z IN
         ring_carrier(laurent_field k)
                ==> laurent_qexpand k n z IN ring_carrier(laurent_field k)`)
                    THEN
    ASM_SIMP_TAC[LAURENT_COEFF_QTWIST; RING_POW; FIELD_POW_EQ_0];
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]]);;

the_interface := modcurve_fullsq_saved_interface;;
