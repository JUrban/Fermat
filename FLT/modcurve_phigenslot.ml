(* ========================================================================= *)
(* Phi_p(X, j_e) splits at a slot.                                           *)
(* MODULAR_PHIGEN_SPLITS_PRIME_AT_SLOT: for a field k, a root of unity z     *)
(* of order N <> 0 in k, a prime p dividing N, modular polynomial data       *)
(* (c, m) for p (the four conditions of                                      *)
(* MODULAR_POLYNOMIAL_DATA_EQ_OF_PRIME), e <> 0 and a unit u of k, the       *)
(* polynomial Phi = (a, b) -> c a b over                                     *)
(* Z[X], mapped coefficientwise by evaluation at x = q-expansion by p * e    *)
(* of the twist of j by u^p, is (X - r0) times the product over b < p of     *)
(* X - r b, with r0 = q-expansion by p * (p * e) of the twist of j by        *)
(* u^(p * p) and r b = q-expansion by e of the twist of j by                 *)
(* u * z^(b * (N DIV p)). j is modular_jq k here (no map from Q is needed).  *)
(* Proof: the mapped polynomial is the x slice of                            *)
(* laurent_zpoly2 k c m (POLY_EXTEND_UNIVARIATE_LE), monic of degree         *)
(* dedekind_psi p = p + 1; the injective ring map y -> q-expansion by e of   *)
(* the twist by u carries the p + 1 distinct roots of the j(q^p) slice for   *)
(* w = z^(N DIV p) (of order p: RING_ORDER_POW; MODULAR_JQ_PHI_QEXPAND,      *)
(* MODULAR_JQN_SLICE_QTWIST_ROOT, MODULAR_JQN_SLICE_ROOTS_INJ) to its        *)
(* roots (RING_HOMOMORPHISM_LAURENT_ZPOLY2), so                              *)
(* MONIC_POLY_EQ_ROOTS_PRODUCT gives the product (qexpand injectivity:       *)
(* LAURENT_QEXPAND_INJECTIVE of FLT/modcurve_phigendesc.ml).                 *)
(* No new definitions, overloads or infix. Numeral priority:                 *)
(* real, pinned after the needs; the interface is restored at the end.       *)
(* ========================================================================= *)

type_invention_error := false;;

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
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_phi.ml";;
needs "FLT/mf_dedpsi.ml";;
needs "FLT/valuationext.ml";;
needs "FLT/modcurve_phigen.ml";;
needs "FLT/modcurve_phigendesc.ml";;
needs "FLT/modcurve_jqnsep.ml";;

type_invention_error := true;;

let modcurve_phigenslot_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Phi_p(X, j_e) is a product of linear factors at a slot.                   *)
(* ------------------------------------------------------------------------- *)

(* Phi_p splits at a slot.                                                 *)
let MODULAR_PHIGEN_SPLITS_PRIME_AT_SLOT = prove
 (`!(k:A ring) N (z:A) p (c:num->num->int) m e (u:A).
        field k /\ ~(N = 0) /\ z IN ring_carrier k /\ ring_order k z = N /\
        prime p /\ p divides N /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi p) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi p < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
         (laurent_qexpand rational_field p (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        ~(e = 0) /\ u IN ring_carrier k /\ ~(u = ring_0 k)
        ==> (\a. poly_extend (integer_ring,laurent_field k)
                   (ring_of_int (laurent_field k))
                   (\v:1. laurent_qexpand k (p * e)
                            (laurent_qtwist k (ring_pow k u p) (modular_jq k)))
                   a) o
            (\a:1->num b:1->num. c (a one) (b one)) =
            ring_mul (poly_ring (laurent_field k) (:1))
             (poly_sub (laurent_field k) (poly_var (laurent_field k) one)
               (poly_const (laurent_field k)
                 (laurent_qexpand k (p * (p * e))
                   (laurent_qtwist k (ring_pow k u (p * p)) (modular_jq k)))))
             (ring_product (poly_ring (laurent_field k) (:1)) {b | b < p}
               (\b. poly_sub (laurent_field k) (poly_var (laurent_field k) one)
                      (poly_const (laurent_field k)
                        (laurent_qexpand k e
                          (laurent_qtwist k
                            (ring_mul k u (ring_pow k z (b * (N DIV p))))
                            (modular_jq k))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `~(p = 0) /\ 1 < p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_psi p <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!b. (c:num->num->int) (dedekind_psi p) b = if b = 0 then &1 else &0` THEN
    DISCH_THEN(MP_TAC o SPEC `0:num`) THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(N DIV p = 0) /\ ring_order k (ring_pow k (z:A) (N DIV p)) = p`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(p:num) divides N` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC) THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `q:num`] RING_ORDER_POW) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[divides] THEN EXISTS_TAC `p:num` THEN
      MATCH_ACCEPT_TAC MULT_SYM;
      DISCH_THEN SUBST1_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[DIV_MULT]];
    ALL_TAC] THEN
  ABBREV_TAC `w = ring_pow k (z:A) (N DIV p)` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (w:A) p = ring_1 k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_pow k w n IN ring_carrier k /\
        ~(ring_pow k w n = ring_0 (k:A ring)) /\
        ring_pow k (ring_pow k w n) p = ring_1 k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `ring_pow k (ring_pow k w n) p = ring_1 (k:A ring)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_pow k (ring_pow k w n) p = ring_1 (k:A ring)` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_pow k (u:A) n IN ring_carrier k /\ ~(ring_pow k u n = ring_0 k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
    ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_mul k (u:A) (ring_pow k w n) IN ring_carrier k /\
        ~(ring_mul k u (ring_pow k w n) = ring_0 k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(laurent_field k)
        ==> laurent_qtwist k (u:A) y IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_COEFF_QTWIST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field k,laurent_field k)
      (\y. laurent_qexpand k e (laurent_qtwist k (u:A) y))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\y. laurent_qexpand k e (laurent_qtwist k (u:A) y)) =
      laurent_qexpand k e o laurent_qtwist k u`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `laurent_field (k:A ring)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND;
                 RING_HOMOMORPHISM_LAURENT_QTWIST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k e
     (laurent_qtwist k (u:A) (laurent_qexpand k p (modular_jq k))) =
    laurent_qexpand k (p * e)
     (laurent_qtwist k (ring_pow k u p) (modular_jq k))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QTWIST_QEXPAND; LAURENT_QEXPAND_QEXPAND;
                 LAURENT_COEFF_QTWIST] THEN
    REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k p (modular_jq k) IN
    ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2. y1 IN ring_carrier(laurent_field k) /\
            y2 IN ring_carrier(laurent_field k) /\
            laurent_qexpand k e (laurent_qtwist k (u:A) y1) =
            laurent_qexpand k e (laurent_qtwist k u y2)
            ==> y1 = y2`
  (LABEL_TAC "ginj") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `laurent_qtwist k (u:A) y1 = laurent_qtwist k u y2` MP_TAC
    THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `e:num`] LAURENT_QEXPAND_INJECTIVE) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[LAURENT_QTWIST_INJECTIVE]];
    ALL_TAC] THEN
  ABBREV_TAC
   `R = \i. if i = 0
            then laurent_qexpand k (p * (p * e))
                  (laurent_qtwist k (ring_pow k u (p * p)) (modular_jq k))
            else laurent_qexpand k e
                  (laurent_qtwist k
                    (ring_mul k (u:A) (ring_pow k z ((i - 1) * (N DIV p))))
                    (modular_jq k))` THEN
  SUBGOAL_THEN
   `!i. laurent_qexpand k e
         (laurent_qtwist k (u:A)
           (if i = 0
            then laurent_qexpand k p (laurent_qexpand k p (modular_jq k))
            else laurent_qtwist k (ring_pow k w (i - 1)) (modular_jq k))) =
        R i`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "R" THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND] THEN
      ASM_SIMP_TAC[LAURENT_QTWIST_QEXPAND; MULT_EQ_0] THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND; LAURENT_COEFF_QTWIST;
                   MULT_EQ_0] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MULT_AC];
      ASM_SIMP_TAC[LAURENT_QTWIST_QTWIST] THEN
      EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_POW_POW] THEN
      REWRITE_TAC[MULT_SYM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (if i = 0
         then laurent_qexpand k p (laurent_qexpand k p (modular_jq k))
         else laurent_qtwist k (ring_pow k w (i - 1)) (modular_jq k)) IN
        ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFF_QTWIST; LAURENT_QEXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (R:num->((1->num)->A)#((1->num)->A)->bool) i IN
                    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC LAND_CONV [GSYM(SPEC `i:num` th)]) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k (p * e)
     (laurent_qtwist k (ring_pow k (u:A) p) (modular_jq k)) IN
    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND; LAURENT_COEFF_QTWIST; MULT_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a. poly_extend (integer_ring,laurent_field k)
          (ring_of_int (laurent_field k))
          (\v:1. laurent_qexpand k (p * e)
                   (laurent_qtwist k (ring_pow k (u:A) p) (modular_jq k)))
          a) o
    (\a:1->num b:1->num. (c:num->num->int) (a one) (b one)) =
    (\v:1->num. ring_sum (laurent_field k) (0..m)
       (\b. ring_mul (laurent_field k)
             (laurent_const k (ring_of_int k (c (v one) b)))
             (ring_pow (laurent_field k)
               (laurent_qexpand k (p * e)
                  (laurent_qtwist k (ring_pow k u p) (modular_jq k))) b)))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `v:1->num` THEN
    REWRITE_TAC[o_THM] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MP_TAC(ISPECL [`integer_ring`; `\j. (c:num->num->int) ((v:1->num) one) j`;
                   `m:num`] POLY_RING_OF_COEFFS) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `laurent_field (k:A ring)`;
                   `ring_of_int (laurent_field (k:A ring))`;
                   `\v:1. laurent_qexpand k (p * e)
                     (laurent_qtwist k (ring_pow k (u:A) p) (modular_jq k))`;
                   `\b:1->num. (c:num->num->int) ((v:1->num) one) (b one)`;
                   `m:num`] POLY_EXTEND_UNIVARIATE_LE) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; LAURENT_QEXPAND;
                 LAURENT_COEFF_QTWIST] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
     `ring_homomorphism(k,laurent_field k) (laurent_const (k:A ring))`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `dedekind_psi p`;
                 `laurent_qexpand k (p * e)
                   (laurent_qtwist k (ring_pow k (u:A) p) (modular_jq k))`]
    LAURENT_ZPOLY2_SLICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[POLY_RING_CLAUSES; IN_ELIM_THM]
      (CONJUNCT1 th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `dedekind_psi p`;
                 `laurent_qexpand k (p * e)
                   (laurent_qtwist k (ring_pow k (u:A) p) (modular_jq k))`]
    LAURENT_ZPOLY2_SLICE_MONIC_COEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_product (poly_ring (laurent_field k) (:1)) (0..p)
     (\i. poly_sub (laurent_field k) (poly_var (laurent_field k) one)
           (poly_const (laurent_field k) (R i))) =
    ring_mul (poly_ring (laurent_field k) (:1))
     (poly_sub (laurent_field k) (poly_var (laurent_field k) one)
       (poly_const (laurent_field k)
         (laurent_qexpand k (p * (p * e))
           (laurent_qtwist k (ring_pow k u (p * p)) (modular_jq k)))))
     (ring_product (poly_ring (laurent_field k) (:1)) {b | b < p}
       (\b. poly_sub (laurent_field k) (poly_var (laurent_field k) one)
              (poly_const (laurent_field k)
                (laurent_qexpand k e
                  (laurent_qtwist k
                    (ring_mul k (u:A) (ring_pow k z (b * (N DIV p))))
                    (modular_jq k))))))`
  (SUBST1_TAC o SYM) THENL
   [SUBGOAL_THEN
     `!i. poly_sub (laurent_field k) (poly_var (laurent_field k) one)
            (poly_const (laurent_field k)
              ((R:num->((1->num)->A)#((1->num)->A)->bool) i)) IN
          ring_carrier(poly_ring (laurent_field k) (:1))`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
                   RING_POLYNOMIAL_CONST];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES_LEFT; LE_0] THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    EXPAND_TAC "R" THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[NUMSEG_LT] THEN
    SUBGOAL_THEN `1..p = (0 + 1)..((p - 1) + 1)` SUBST1_TAC THENL
     [BINOP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[RING_PRODUCT_OFFSET] THEN
    REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB];
    ALL_TAC] THEN
  MATCH_MP_TAC MONIC_POLY_EQ_ROOTS_PRODUCT THEN
  SUBGOAL_THEN
   `poly_deg (laurent_field k)
     (\v:1->num. ring_sum (laurent_field k) (0..m)
        (\b. ring_mul (laurent_field k)
              (laurent_const k (ring_of_int k ((c:num->num->int) (v one) b)))
              (ring_pow (laurent_field k)
                (laurent_qexpand k (p * e)
                  (laurent_qtwist k (ring_pow k (u:A) p) (modular_jq k)))
                b))) =
    dedekind_psi p`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC POLY_DEG_GE_COEFF THEN EXISTS_TAC `dedekind_psi p` THEN
    ASM_REWRITE_TAC[LE_REFL] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[monic; FINITE_NUMSEG; CARD_NUMSEG; IN_NUMSEG; LE_0] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ASM_SIMP_TAC[DEDEKIND_PSI_PRIME] THEN ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`;
                   `\y. laurent_qexpand k e (laurent_qtwist k (u:A) y)`;
                   `c:num->num->int`; `m:num`;
                   `laurent_qexpand k p (modular_jq (k:A ring))`;
                   `if i = 0
                    then laurent_qexpand k p
                          (laurent_qexpand k p (modular_jq k))
                    else laurent_qtwist k (ring_pow k (w:A) (i - 1))
                           (modular_jq k)`]
      RING_HOMOMORPHISM_LAURENT_ZPOLY2) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `laurent_zpoly2 k c m (laurent_qexpand k p (modular_jq k))
       (if i = 0
        then laurent_qexpand k p (laurent_qexpand k p (modular_jq k))
        else laurent_qtwist k (ring_pow k (w:A) (i - 1)) (modular_jq k)) =
      ring_0 (laurent_field k)`
    SUBST1_TAC THENL
     [COND_CASES_TAC THENL
       [ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND] THEN
        MATCH_MP_TAC MODULAR_JQ_PHI_QEXPAND THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULAR_JQN_SLICE_QTWIST_ROOT THEN ASM_REWRITE_TAC[]];
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
       `ring_homomorphism(laurent_field k,laurent_field k)
          (\y. laurent_qexpand k e (laurent_qtwist k (u:A) y))`)) THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A`; `p:num`; `i:num`; `j:num`]
      MODULAR_JQN_SLICE_ROOTS_INJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "ginj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

the_interface := modcurve_phigenslot_saved_interface;;
