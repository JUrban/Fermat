(* ========================================================================= *)
(* The function field of X_0(N) for squarefree N: x0_function_field_full     *)
(* over Q at N is the subfield of Q((q)) generated over the constants by j   *)
(* and the j(q^p) for the primes p dividing N. Core: for f nonzero and       *)
(* distinct primes p, q, j(q^(pqf)) lies in any subfield containing the      *)
(* constants, j(q^(qf)) and j(q^(pf)). No new definitions, overloads or      *)
(* infix. Numeral priority: num, pinned after the needs; prioritize_real at  *)
(* the end, then the interface is restored.                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

let modcurve_fulladjoinprimes_saved_interface = !the_interface;;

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
needs "FLT/polyrange.ml";;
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
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_phi.ml";;
needs "FLT/mf_dedpsi.ml";;
needs "FLT/valuationext.ml";;
needs "FLT/modcurve_phigen.ml";;
needs "FLT/modcurve_phigendesc.ml";;
needs "FLT/modcurve_jqnsep.ml";;
needs "FLT/modcurve_phigenslot.ml";;
needs "FLT/modcurve_jqprimeadjoin.ml";;
needs "FLT/modcurve_x0.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* LAURENT_QEXPAND_JQ_IN_SUBFIELD_OF_DIV_PRIMES: for f nonzero and distinct  *)
(* primes p, q, j(q^(pqf)) lies in the subfield generated by any set s of    *)
(* Laurent series over Q containing the constants, j(q^(qf)) and j(q^(pf)).  *)
(* Over a field L with an element z of order pq, the q-expansion map sends   *)
(* two separable polynomials with coefficients in that subfield to           *)
(* polynomials whose only common root is the image of j(q^(pqf))             *)
(* (POLY_UNIQUE_COMMON_ROOT_IN_BASE). Local lets: FA_SLOT_SEP and            *)
(* FA_SLOT_ROOTS are copies of the local lets QH_SLOT_SEP and QH_SLOT_ROOTS  *)
(* of FLT/modcurve_jqprimeadjoin.ml; FA_SLOT_MEET compares the two root      *)
(* lists by order.                                                           *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QEXPAND_JQ_IN_SUBFIELD_OF_DIV_PRIMES =
  let FA_SLOT_SEP = prove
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
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT]) in
  let FA_SLOT_ROOTS = prove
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
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]]) in
  let FA_SLOT_MEET = prove
   (`!(L:B ring) z p q f y.
          field L /\ z IN ring_carrier L /\ ring_order L z = p * q /\
          prime p /\ prime q /\ ~(p = q) /\ ~(f = 0) /\
          (y = laurent_qexpand L (p * (p * (q * q * f))) (modular_jq L) \/
           ?b. b < p /\
               y = laurent_qexpand L (q * q * f)
                    (laurent_qtwist L (ring_pow L z (b * q)) (modular_jq L))) /\
          (y = laurent_qexpand L (q * (q * (p * p * f))) (modular_jq L) \/
           ?b. b < q /\
               y = laurent_qexpand L (p * p * f)
                    (laurent_qtwist L (ring_pow L z (b * p)) (modular_jq L)))
          ==> y = laurent_qexpand L (p * (p * (q * q * f))) (modular_jq L)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    REPLICATE_TAC 7 DISCH_TAC THEN
    SUBGOAL_THEN `2 <= p /\ 2 <= q /\ ~(p = 0) /\ ~(q = 0)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_GE_2] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN `~(z = ring_0(L:B ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`L:B ring`; `z:B`] RING_POW_RING_ORDER) THEN
      ASM_SIMP_TAC[RING_POW_ZERO; RING_0; MULT_EQ_0;
                   ARITH_RULE `2 <= l ==> ~(l = 0)`] THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL; TRIVIAL_RING_10];
      ALL_TAC] THEN
    MP_TAC(ISPEC `L:B ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPEC `L:B ring` LAURENT_ORD_MODULAR_JQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!u. u IN ring_carrier L /\ ~(u = ring_0 L)
          ==> laurent_qtwist L u (modular_jq L) IN
                ring_carrier(laurent_field L) /\
              ~(laurent_qtwist L u (modular_jq L) =
                ring_0(laurent_field(L:B ring))) /\
              laurent_ord L (laurent_qtwist L u (modular_jq L)) = -- &1 /\
              laurent_coeff L (--(&1)) (laurent_qtwist L u (modular_jq L)) =
              ring_inv L u`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[LAURENT_COEFF_QTWIST];
        MP_TAC(ISPECL [`L:B ring`; `u:B`]
          LAURENT_COEFF_NEG1_QTWIST_MODULAR_JQ) THEN
        ASM_SIMP_TAC[LRF_COEFF_0] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
        ASM_SIMP_TAC[FIELD_INV_EQ_0];
        ASM_SIMP_TAC[LAURENT_ORD_QTWIST];
        ASM_SIMP_TAC[LAURENT_COEFF_NEG1_QTWIST_MODULAR_JQ]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. ~(n = 0)
          ==> laurent_ord L (laurent_qexpand L n (modular_jq(L:B ring))) =
              &n * -- &1`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_ORD_QEXPAND]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n u. ~(n = 0) /\ u IN ring_carrier(L:B ring) /\ ~(u = ring_0 L)
            ==> laurent_ord L (laurent_qexpand L n
                  (laurent_qtwist L u (modular_jq L))) = &n * -- &1`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_ORD_QEXPAND]; ALL_TAC] THEN
    SUBGOAL_THEN `~((q:num) * q * f = q * (q * (p * p * f)))` ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE
       `q * (q * ((p:num) * p * f)) = (p * p) * (q * q * f)`]
       THEN
      DISCH_THEN(MP_TAC o MATCH_MP (SMT[MULT_CLAUSES; EQ_MULT_RCANCEL]
       `x = y * x ==> y = 1 \/ x = 0`)) THEN
      ASM_REWRITE_TAC[MULT_EQ_1; MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((q:num) * q * f = p * p * f)` ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `(q:num) * q * f = (q * q) * f
       /\ p * p * f = (p * p) * f`] THEN
      ASM_REWRITE_TAC[EQ_MULT_RCANCEL; GSYM EXP_2; EXP_MONO_EQ; ARITH_EQ] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_ord (L:B ring)`) THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; MULT_EQ_0] THEN
    REWRITE_TAC[INT_ARITH `&a * -- &1:int = &b * -- &1 <=> &a:int = &b`;
                INT_OF_NUM_EQ] THEN
    ASM_SMT_TAC[]) in
  prove
 (`!s f p q.
        ~(f = 0) /\ prime p /\ prime q /\ ~(p = q) /\
        s SUBSET ring_carrier(laurent_field rational_field) /\
        IMAGE (laurent_const rational_field) (ring_carrier rational_field)
          SUBSET s /\
        laurent_qexpand rational_field (q * f) (modular_jq rational_field)
          IN s /\
        laurent_qexpand rational_field (p * f) (modular_jq rational_field)
          IN s
        ==> laurent_qexpand rational_field (p * q * f)
             (modular_jq rational_field) IN
            ring_carrier(subfield_generated (laurent_field rational_field) s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP MODULAR_JQ FIELD_RATIONAL_FIELD) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `field(laurent_field rational_field)` ASSUME_TAC THENL
   [SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(q = 0) /\ 0 < p /\ 0 < q`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(n = 0)
        ==> laurent_qexpand rational_field n (modular_jq rational_field) IN
            ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[LAURENT_QEXPAND]
     `!(k:real ring) n z. field k /\ ~(n = 0) /\
         z IN ring_carrier(laurent_field k)
         ==> laurent_qexpand k n z IN ring_carrier(laurent_field k)`) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC `kf = subfield_generated (laurent_field rational_field) s` THEN
  SUBGOAL_THEN
   `field kf /\
    ring_carrier kf SUBSET ring_carrier(laurent_field rational_field) /\
    IMAGE (laurent_const rational_field) (ring_carrier rational_field)
      SUBSET ring_carrier kf /\
    laurent_qexpand rational_field (q * f) (modular_jq rational_field) IN
      ring_carrier kf /\
    laurent_qexpand rational_field (p * f) (modular_jq rational_field) IN
      ring_carrier kf`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kf" THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
      REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM SET_TAC[];
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `(p:num) * q`]
    FIELD_EXTENSION_ROOT_OF_UNITY_EXISTS) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD;
    prove(`ring_char rational_field = 0`,
          REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS;
                      RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_EQ]);
                  DIVIDES_ZERO; MULT_EQ_0; field_extension] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(real#num)ring`
   (X_CHOOSE_THEN `h0:real->real#num`
     (X_CHOOSE_THEN `z:real#num` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_order (L:(real#num)ring) z = q * p` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_SYM]; ALL_TAC] THEN
  MP_TAC(SPEC `p:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->int`
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC `q:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':num->num->int`
   (X_CHOOSE_THEN `m':num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPEC `L:(real#num)ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `L:(real#num)ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `A1 = (\v:1->num. ring_sum (laurent_field rational_field) (0..m)
            (\b. ring_mul (laurent_field rational_field)
                  (laurent_const rational_field
                    (ring_of_int rational_field ((c:num->num->int) (v one) b)))
                  (ring_pow (laurent_field rational_field) (laurent_qexpand
                    rational_field (q * f) (modular_jq rational_field)) b)))`
                      THEN
  ABBREV_TAC
   `A2 = (\v:1->num. ring_sum (laurent_field rational_field) (0..m')
            (\b. ring_mul (laurent_field rational_field)
                  (laurent_const rational_field
                    (ring_of_int rational_field ((c':num->num->int) (v one) b)))
                  (ring_pow (laurent_field rational_field) (laurent_qexpand
                    rational_field (p * f) (modular_jq rational_field)) b)))`
                      THEN
  ABBREV_TAC `H = laurent_qexpand (L:(real#num)ring) (p * q) o
                  laurent_coeffmap (rational_field,L) h0` THEN
  SUBGOAL_THEN
   `ring_monomorphism(laurent_field rational_field,laurent_field L)
      (H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real#num)
        #((1->num)->real#num)->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC RING_MONOMORPHISM_LAURENT_QEXPAND_COEFFMAP
     THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; MULT_EQ_0];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!n. ~(n = 0)
        ==> (H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real#num)
          #((1->num)->real#num)->bool))
              (laurent_qexpand rational_field n (modular_jq rational_field)) =
            laurent_qexpand L ((p * q) * n) (modular_jq L) /\
            laurent_coeffmap (rational_field,L:(real#num)ring) h0
              (laurent_qexpand rational_field n (modular_jq rational_field)) =
            laurent_qexpand L n (modular_jq L)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "H" THEN REWRITE_TAC[o_THM] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND; MODULAR_JQ_COEFFMAP;
                 FIELD_RATIONAL_FIELD] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND; MULT_EQ_0] THEN
    TRY(AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real#num)
     #((1->num)->real#num)->bool)) o (A1:(1->num)->((1->num)->real)#((1->num)
       ->real)->bool) =
    laurent_coeffmap (rational_field,L:(real#num)ring) h0 o
         (\v:1->num. ring_sum (laurent_field rational_field) (0..m)
            (\b. ring_mul (laurent_field rational_field)
                  (laurent_const rational_field
                    (ring_of_int rational_field ((c:num->num->int) (v one) b)))
                  (ring_pow (laurent_field rational_field) (laurent_qexpand
                    rational_field (p * q * q * f) (modular_jq rational_field))
                      b))) /\
    H o (A2:(1->num)->((1->num)->real)#((1->num)->real)->bool) =
    laurent_coeffmap (rational_field,L:(real#num)ring) h0 o
         (\v:1->num. ring_sum (laurent_field rational_field) (0..m')
            (\b. ring_mul (laurent_field rational_field)
                  (laurent_const rational_field
                    (ring_of_int rational_field ((c':num->num->int) (v one) b)))
                  (ring_pow (laurent_field rational_field) (laurent_qexpand
                    rational_field (q * p * p * f) (modular_jq rational_field))
                      b)))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A1"; "A2"] THEN CONJ_TAC THEN
    ASM_SIMP_TAC[ISPECL [`rational_field`; `L:(real#num)ring`;
                         `H:(((1->num)->real)#((1->num)->real)->bool)
                           ->(((1->num)->real#num)#((1->num)->real#num)->bool)`]
                  LAURENT_ZPOLY2_SLICE_HOMOMORPHISM;
                 ISPECL [`rational_field`; `L:(real#num)ring`;
                         `laurent_coeffmap (rational_field,L:(real#num)ring)
                           h0`]
                  LAURENT_ZPOLY2_SLICE_HOMOMORPHISM;
                 FIELD_RATIONAL_FIELD; RING_HOMOMORPHISM_LAURENT_COEFFMAP;
                 MULT_EQ_0] THEN
    REWRITE_TAC[ARITH_RULE `(p * (q:num)) * q * f = p * q * q * f /\
                            (p * q) * p * f = q * p * p * f`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:(real#num)ring`; `h0:real->real#num`; `z:real#num`;
                 `p:num`; `q:num`; `c:num->num->int`; `m:num`;
                   `(q:num) * q * f`;
                 `(H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)
                   ->real#num)#((1->num)->real#num)->bool)) o (A1:(1->num)
                     ->((1->num)->real)#((1->num)->real)->bool)`] FA_SLOT_SEP)
                       THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN TRY(MATCH_ACCEPT_TAC MULT_SYM);
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`L:(real#num)ring`; `h0:real->real#num`; `z:real#num`;
                 `p:num`; `q:num`; `c:num->num->int`; `m:num`;
                   `(q:num) * q * f`;
                 `(H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)
                   ->real#num)#((1->num)->real#num)->bool)) o (A1:(1->num)
                     ->((1->num)->real)#((1->num)->real)->bool)`] FA_SLOT_ROOTS)
                       THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN TRY(MATCH_ACCEPT_TAC MULT_SYM);
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "r1"))] THEN
  MP_TAC(ISPECL [`L:(real#num)ring`; `h0:real->real#num`; `z:real#num`;
                 `q:num`; `p:num`; `c':num->num->int`; `m':num`;
                   `(p:num) * p * f`;
                 `(H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)
                   ->real#num)#((1->num)->real#num)->bool)) o (A2:(1->num)
                     ->((1->num)->real)#((1->num)->real)->bool)`] FA_SLOT_SEP)
                       THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN TRY(MATCH_ACCEPT_TAC MULT_SYM);
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`L:(real#num)ring`; `h0:real->real#num`; `z:real#num`;
                 `q:num`; `p:num`; `c':num->num->int`; `m':num`;
                   `(p:num) * p * f`;
                 `(H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)
                   ->real#num)#((1->num)->real#num)->bool)) o (A2:(1->num)
                     ->((1->num)->real)#((1->num)->real)->bool)`] FA_SLOT_ROOTS)
                       THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN TRY(MATCH_ACCEPT_TAC MULT_SYM);
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "r2"))] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let c = concl th in is_eq c && is_comb(lhs c) &&
    mem (fst(dest_var(rand(lhs c)))) ["A1"; "A2"]))) THEN
  SUBGOAL_THEN
   `field_extension((kf:(((1->num)->real)#((1->num)->real)->bool)ring)
     ,laurent_field (L:(real#num)ring)) (H:(((1->num)->real)#((1->num)->real)
       ->bool)->(((1->num)->real#num)#((1->num)->real#num)->bool))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
    EXPAND_TAC "kf" THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(A1:(1->num)->((1->num)->real)#((1->num)->real)->bool) IN
     ring_carrier(poly_ring (kf:(((1->num)->real)#((1->num)->real)->bool)ring)
       (:1)) /\
    (A2:(1->num)->((1->num)->real)#((1->num)->real)->bool) IN
      ring_carrier(poly_ring kf (:1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "A1"; EXPAND_TAC "A2"] THEN
    EXPAND_TAC "kf" THEN MATCH_MP_TAC LAURENT_ZPOLY2_SLICE_IN_SUBFIELD THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_separable (kf:(((1->num)->real)#((1->num)->real)->bool)ring)
     (A1:(1->num)->((1->num)->real)#((1->num)->real)->bool) /\
    poly_separable kf (A2:(1->num)->((1->num)->real)#((1->num)->real)->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(ISPECL [`kf:(((1->num)->real)#((1->num)->real)->bool)ring`;
      `laurent_field (L:(real#num)ring)`;
                         `(H:(((1->num)->real)#((1->num)->real)->bool)
                           ->(((1->num)->real#num)#((1->num)->real#num)->bool))
                             `] POLY_SEPARABLE_FROM_MONOMORPHIC_IMAGE) THEN
    ASM_SMT_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand (L:(real#num)ring) (p * p * q * q * f) (modular_jq L) IN
    ring_carrier(laurent_field L)` ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[LAURENT_QEXPAND]
     `!(k:B ring) n z. field k /\ ~(n = 0) /\
         z IN ring_carrier(laurent_field k)
         ==> laurent_qexpand k n z IN ring_carrier(laurent_field k)`) THEN
    ASM_REWRITE_TAC[MULT_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand (L:(real#num)ring) (p * p * q * q * f) (modular_jq L) IN
    IMAGE (H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real#num)
      #((1->num)->real#num)->bool)) (ring_carrier (kf:(((1->num)->real)
        #((1->num)->real)->bool)ring))` MP_TAC THENL
   [MATCH_MP_TAC POLY_UNIQUE_COMMON_ROOT_IN_BASE THEN
    MAP_EVERY EXISTS_TAC
     [`laurent_field (L:(real#num)ring)`;
       `A1:(1->num)->((1->num)->real)#((1->num)->real)->bool`;
      `A2:(1->num)->((1->num)->real)#((1->num)->real)->bool`] THEN
    ASM_REWRITE_TAC[poly_splits_over] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "r1" (fun th -> ASM_SIMP_TAC[th]);
      USE_THEN "r2" (fun th -> ASM_SIMP_TAC[th;
        ARITH_RULE `q * q * (p:num) * p * f = p * p * q * q * f`]);
      X_GEN_TAC `y:((1->num)->real#num)#((1->num)->real#num)->bool` THEN
      STRIP_TAC THEN MATCH_MP_TAC FA_SLOT_MEET THEN
      EXISTS_TAC `z:real#num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "r1" (fun th -> REWRITE_TAC[GSYM(MP (SPEC
         `y:((1->num)->real#num)#((1->num)->real#num)->bool` th)
          (ASSUME `y IN ring_carrier(laurent_field (L:(real#num)ring))`))]);
        USE_THEN "r2" (fun th -> REWRITE_TAC[GSYM(MP (SPEC
          `y:((1->num)->real#num)#((1->num)->real#num)->bool` th)
          (ASSUME `y IN ring_carrier(laurent_field (L:(real#num)ring))`))])]
            THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `w:((1->num)->real)#((1->num)->real)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `laurent_qexpand rational_field (p * q * f) (modular_jq rational_field) = w`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ASSUME
   `ring_monomorphism(laurent_field rational_field,laurent_field L)
     (H:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real#num)
       #((1->num)->real#num)->bool))`) THEN
  REWRITE_TAC[ring_monomorphism] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[MULT_EQ_0] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `((p:num) * q) * p * q * f = p * p * q * q * f`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* FULL_EQ_ADJOIN_PRIMES: for N squarefree, the function field of X_0(N)     *)
(* is generated over the constants by j and the j(q^p), p prime dividing N.  *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

the_interface := modcurve_fulladjoinprimes_saved_interface;;
