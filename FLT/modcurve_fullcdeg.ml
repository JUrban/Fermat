(* -------------------------------------------------------------------------- *)
(* The degree of the full modular function field of level M p^(a+1) over      *)
(* level M p^a (k any field with an element z of order M p^(a+1)), with its   *)
(* general helpers: q-expansion twists, the slices of the modular polynomial  *)
(* Phi_p, and the generation of the full fields.                             *)
(* Main statement: RELFINRANK_FULLC_MUL_PRIME_POW.                           *)
(* -------------------------------------------------------------------------- *)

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
needs "FLT/polyrange.ml";;
needs "FLT/modcurve_jqprimeadjoin.ml";;
needs "FLT/modcurve_phigenprimroot.ml";;
needs "FLT/modcurve_unitseriesfull.ml";;
needs "FLT/modcurve_relfinqexp.ml";;
needs "FLT/modcurve_lambdasplit.ml";;

let modcurve_fullcdeg_saved_interface = !the_interface;;
prioritize_num();;

(* The series j(u q^e) determine e and the unit u: equal twisted
   q-expansions of j have equal exponents and equal twists. *)
let LAURENT_QTWIST_JQ_QEXPAND_INJ = prove
 (`!(k:A ring) e e' u u'.
        field k /\ ~(e = 0) /\ ~(e' = 0) /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        u' IN ring_carrier k /\ ~(u' = ring_0 k) /\
        laurent_qexpand k e (laurent_qtwist k u (modular_jq k)) =
        laurent_qexpand k e' (laurent_qtwist k u' (modular_jq k))
        ==> e = e' /\ u = u'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v:A. v IN ring_carrier k /\ ~(v = ring_0 k)
          ==> laurent_qtwist k v (modular_jq k) IN
              ring_carrier(laurent_field k) /\
              ~(laurent_qtwist k v (modular_jq k) =
                ring_0(laurent_field (k:A ring)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A`] RING_HOMOMORPHISM_LAURENT_QTWIST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_ORD_MODULAR_JQ) THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                     `laurent_qtwist (k:A ring) v`]
             FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `ring_1(laurent_field (k:A ring))`) THEN
        ASM_SIMP_TAC[RING_1] THEN
        FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
        ASM_SIMP_TAC[FIELD_NONTRIVIAL];
        FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_monomorphism]) THEN
        DISCH_THEN(MP_TAC o SPECL
         [`modular_jq (k:A ring)`; `ring_0(laurent_field (k:A ring))`]) THEN
        FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
        ASM_SIMP_TAC[RING_0]]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `u:A`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u':A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `e:num = e'` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_ord (k:A ring)`) THEN
    ASM_SIMP_TAC[LAURENT_ORD_QEXPAND; LAURENT_ORD_QTWIST; MODULAR_JQ;
                 LAURENT_ORD_MODULAR_JQ] THEN
    REWRITE_TAC[INT_ARITH `x * --(&1):int = y * --(&1) <=> x = y`] THEN
    REWRITE_TAC[INT_OF_NUM_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `laurent_qtwist k u (modular_jq k) =
                laurent_qtwist k u' (modular_jq (k:A ring))` MP_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `e':num`] LAURENT_QEXPAND_INJECTIVE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (--(&1))`) THEN
  ASM_SIMP_TAC[LAURENT_COEFF_NEG1_QTWIST_MODULAR_JQ] THEN
  DISCH_THEN(MP_TAC o AP_TERM `ring_inv (k:A ring)`) THEN
  ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT]);;

(* For z of order p prime, the roots of the modular polynomial at a
   slot are j(q^(p p e)) and the p twists j(z^b q^e), b < p. *)
let MODULAR_PHIGEN_SLOT_ROOTS_PRIMITIVE = prove
 (`!(k:A ring) (z:A) p (c:num->num->int) m e (u:A) y.
        field k /\ z IN ring_carrier k /\ ring_order k z = p /\ prime p /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi p) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi p < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
         (laurent_qexpand rational_field p (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        ~(e = 0) /\ u IN ring_carrier k /\ ~(u = ring_0 k) /\
        y IN ring_carrier(laurent_field k)
        ==> (poly_eval (laurent_field k)
              ((\a. poly_extend (integer_ring,laurent_field k)
                      (ring_of_int (laurent_field k))
                      (\v:1. laurent_qexpand k (p * e)
                               (laurent_qtwist k (ring_pow k u p)
                                 (modular_jq k))) a) o
               (\a:1->num b:1->num. c (a one) (b one))) y =
             ring_0 (laurent_field k) <=>
             y = laurent_qexpand k (p * (p * e))
                   (laurent_qtwist k (ring_pow k u (p * p)) (modular_jq k)) \/
             ?b. b < p /\
                 y = laurent_qexpand k e
                       (laurent_qtwist k (ring_mul k u (ring_pow k z b))
                         (modular_jq k)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order k (ring_0 k:A) = p` THEN
    ASM_SIMP_TAC[RING_ORDER_0; TRIVIAL_RING_10; FIELD_NONTRIVIAL] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p * e = 0) /\ ~(p * (p * e) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`k:A ring`; `z:A`; `p:num`; `c:num->num->int`; `m:num`;
                `e:num`; `u:A`]
    MODULAR_PHIGEN_SPLITS_PRIME_AT_SLOT_OF_PRIMITIVE_ROOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field(k:A ring)`;
    `laurent_qexpand k (p * (p * e))
       (laurent_qtwist k (ring_pow k u (p * p)) (modular_jq (k:A ring)))`;
    `\b. laurent_qexpand k e
           (laurent_qtwist k (ring_mul k u (ring_pow k z b))
             (modular_jq (k:A ring)))`;
    `{b:num | b < p}`] POLY_X_MINUS_PRODUCT_SPLITS_ROOTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[LAURENT_QEXPAND]
     `!(k:A ring) n z. field k /\ ~(n = 0) /\ z IN
         ring_carrier(laurent_field k)
                ==> laurent_qexpand k n z IN ring_carrier(laurent_field k)`)
                    THEN
    ASM_SIMP_TAC[LAURENT_COEFF_QTWIST; RING_POW; RING_MUL; FIELD_POW_EQ_0;
                 FIELD_MUL_EQ_0];
    DISCH_THEN(MP_TAC o SPEC `y:((1->num)->A)#((1->num)->A)->bool` o
               CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* Over a subfield s of k((q)) with the constants and j, adjoining
   j(q^p) not in s gives an extension of degree p + 1 (k has a
   primitive p-th root of unity). *)
let EXTENSION_DEGREE_ADJOIN_JQN_PRIME_PRIMITIVE = prove
 (`!(k:A ring) (z:A) p s.
        field k /\ z IN ring_carrier k /\ ring_order k z = p /\ prime p /\
        s subfield_of laurent_field k /\
        IMAGE (laurent_const k) (ring_carrier k) SUBSET s /\
        modular_jq k IN s /\
        ~(laurent_qexpand k p (modular_jq k) IN s)
        ==> extension_degree
             (subfield_generated (laurent_field k) s,
              subfield_generated (laurent_field k)
               (laurent_qexpand k p (modular_jq k) INSERT s)) I = p + 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:num` EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->int`
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `dedekind_psi p = p + 1`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ASM_SIMP_TAC[DEDEKIND_PSI_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order k (ring_0 k:A) = p` THEN
    ASM_SIMP_TAC[RING_ORDER_0; TRIVIAL_RING_10; FIELD_NONTRIVIAL] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p * p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `p + 1 <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!b. (c:num->num->int) (p + 1) b = if b = 0 then &1 else &0`
         THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field k) s) =
    (s:(((1->num)->A)#((1->num)->A)->bool)->bool) /\
    s SUBSET ring_carrier(laurent_field (k:A ring)) /\
    field(subfield_generated (laurent_field k) s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; FIELD_SUBFIELD_GENERATED;
                 SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = (\v:1->num. ring_sum (laurent_field k) (0..m)
          (\b. ring_mul (laurent_field k)
                (laurent_const k (ring_of_int k ((c:num->num->int) (v one) b)))
                (ring_pow (laurent_field k) (modular_jq (k:A ring)) b)))` THEN
  SUBGOAL_THEN
   `(P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) IN ring_carrier(poly_ring
       (subfield_generated (laurent_field k) s) (:1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                   `c:num->num->int`; `m:num`; `modular_jq (k:A ring)`]
      LAURENT_ZPOLY2_SLICE_IN_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`;
                 `p + 1`; `modular_jq (k:A ring)`]
    LAURENT_ZPOLY2_SLICE_MONIC_COEFF) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`;
                 `p + 1`; `modular_jq (k:A ring)`]
    LAURENT_ZPOLY2_SLICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `coeff (p + 1) (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool))
      = ring_1 (laurent_field (k:A ring))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg (laurent_field (k:A ring)) (P:(1->num)->(((1->num)->A)#
      ((1->num)->A)->bool)) = p + 1 /\
                monic (laurent_field (k:A ring)) P`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM LE_ANTISYM] THEN
      MATCH_MP_TAC POLY_DEG_GE_COEFF THEN EXISTS_TAC `p + 1` THEN
      ASM_SIMP_TAC[LE_REFL; FIELD_NONTRIVIAL] THEN
      ASM_MESON_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
      ASM_SIMP_TAC[monic]];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(subfield_generated (laurent_field (k:A ring))
      s,laurent_field k) I /\
                ring_homomorphism(subfield_generated (laurent_field (k:A ring))
                    s,laurent_field k) I` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension;
                  ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k p (modular_jq k) IN ring_carrier(laurent_field k) /\
    laurent_zpoly2 k c m (modular_jq k) (laurent_qexpand k p (modular_jq k)) =
    ring_0(laurent_field (k:A ring))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND] THEN
    MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `p:num`; `1`]
      MODULAR_JQ_PHI_QEXPAND) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_1; MULT_CLAUSES; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (subfield_generated (laurent_field (k:A ring)) s,laurent_field
       k) I (\v:1. laurent_qexpand k p (modular_jq k))
      (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) = ring_0(laurent_field
          (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; I_O_ID; GSYM poly_eval];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_irreducible (poly_ring (subfield_generated (laurent_field
      (k:A ring)) s) (:1)) (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool))`
          ASSUME_TAC THENL
   [SUBGOAL_THEN `laurent_qexpand k p o (P:(1->num)->(((1->num)->A)#((1->num)->
       A)->bool)) = (\v:1->num. ring_sum (laurent_field k) (0..m)
          (\b. ring_mul (laurent_field k)
                (laurent_const k (ring_of_int k ((c:num->num->int) (v one) b)))
                (ring_pow (laurent_field k)
                  (laurent_qexpand k p (modular_jq (k:A ring))) b)))` ASSUME_TAC
                      THENL
     [EXPAND_TAC "P" THEN
      MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `laurent_qexpand (k:A ring) p`;
                     `c:num->num->int`; `m:num`; `modular_jq (k:A ring)`]
        LAURENT_ZPOLY2_SLICE_HOMOMORPHISM) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension(subfield_generated (laurent_field (k:A ring))
        s,laurent_field k) (laurent_qexpand k p)`
    ASSUME_TAC THENL
     [REWRITE_TAC[field_extension; ring_monomorphism] THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
                   RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `p:num`] LAURENT_QEXPAND_INJECTIVE) THEN
      ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `poly_separable (subfield_generated (laurent_field (k:A ring))
        s) (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated (laurent_field (k:A ring)) s`;
         `laurent_field (k:A ring)`;
                     `laurent_qexpand (k:A ring) p`; `(P:(1->num)->(((1->num)->
                         A)#((1->num)->A)->bool))`]
        POLY_SEPARABLE_FROM_MONOMORPHIC_IMAGE) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `c:num->num->int`; `m:num`]
        MODULAR_JQN_SLICE_SEPARABLE_OF_PRIMITIVE_ROOT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_qexpand k (p * 1)
        (laurent_qtwist k (ring_pow k (ring_1 k) p) (modular_jq k)) =
      laurent_qexpand k p (modular_jq k) /\
      laurent_qexpand k (p * (p * 1))
        (laurent_qtwist k (ring_pow k (ring_1 k) (p * p)) (modular_jq k)) =
      laurent_qexpand k (p * p) (modular_jq k) /\
      (!b. laurent_qexpand k 1
             (laurent_qtwist k (ring_mul k (ring_1 k) (ring_pow k z b))
               (modular_jq k)) =
           laurent_qtwist k (ring_pow k z b) (modular_jq (k:A ring)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MULT_CLAUSES; RING_POW_ONE; LAURENT_QTWIST_1; RING_MUL_LID;
                   RING_POW; LAURENT_QEXPAND_1; LAURENT_COEFF_QTWIST;
                   FIELD_POW_EQ_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`;
                   `laurent_qexpand k p (modular_jq (k:A ring))`]
      LAURENT_ZPOLY2_SLICE_POLY_EXTEND) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `z:A`; `p:num`; `c:num->num->int`; `m:num`;
                  `1`; `ring_1 k:A`]
      MODULAR_PHIGEN_SPLITS_PRIME_AT_SLOT_OF_PRIMITIVE_ROOT) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; ARITH_EQ] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`laurent_field(k:A ring)`;
      `laurent_qexpand k (p * p) (modular_jq (k:A ring))`;
      `\b. laurent_qtwist k (ring_pow k z b) (modular_jq (k:A ring))`;
      `{b:num | b < p}`] POLY_X_MINUS_PRODUCT_SPLITS_ROOTS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FINITE_NUMSEG_LT; IN_ELIM_THM;
                   LAURENT_QEXPAND; LAURENT_COEFF_QTWIST; RING_POW;
                   FIELD_POW_EQ_0; MULT_EQ_0];
      ALL_TAC] THEN
    UNDISCH_TAC `(\a. poly_extend (integer_ring,laurent_field k)
                   (ring_of_int (laurent_field k))
                   (\v:1. laurent_qexpand k p (modular_jq k)) a) o
                 (\a:1->num b:1->num. (c:num->num->int) (a one) (b one)) =
                 (\v:1->num. ring_sum (laurent_field k) (0..m)
          (\b. ring_mul (laurent_field k)
                (laurent_const k (ring_of_int k ((c:num->num->int) (v one) b)))
                (ring_pow (laurent_field k)
                  (laurent_qexpand k p (modular_jq (k:A ring))) b)))` THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`laurent_qexpand (k:A ring) p`; `subfield_generated
        (laurent_field (k:A ring)) s`; `laurent_field (k:A ring)`;
                   `(P:(1->num)->(((1->num)->A)#((1->num)->A)->bool))`;
                       `laurent_qtwist (k:A ring) z`;
                   `laurent_qexpand k (p * p) (modular_jq (k:A ring))`;
                   `\b. laurent_qtwist k (ring_pow k z b) (modular_jq (k:A
                       ring))`;
                   `p:num`] POLY_IRREDUCIBLE_CYCLIC_ROOTS) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[poly_splits_over; MONIC_SUBFIELD_GENERATED] THEN
    SUBGOAL_THEN `ring_pow k z p = ring_1 (k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_INSERT; IN_IMAGE] THEN
      X_GEN_TAC `y:(((1->num)->A)#((1->num)->A)->bool)` THEN
      ASM_CASES_TAC `(y:(((1->num)->A)#((1->num)->A)->bool)) IN
          ring_carrier(laurent_field (k:A ring))` THEN
      ASM_SIMP_TAC[] THENL [REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC]
          THEN
      DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
       [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC
         `~(laurent_qexpand k (p * p) (modular_jq k) IN
            ring_carrier(laurent_field (k:A ring)))` THEN
        ASM_SIMP_TAC[LAURENT_QEXPAND];
        DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
        UNDISCH_TAC `~((y:(((1->num)->A)#((1->num)->A)->bool)) IN
            ring_carrier(laurent_field (k:A ring)))` THEN
        ASM_SIMP_TAC[LAURENT_COEFF_QTWIST; RING_POW; FIELD_POW_EQ_0]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QTWIST]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC LAURENT_QTWIST_QEXPAND_ROOT_OF_UNITY THEN
      ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[LAURENT_QTWIST_QTWIST; RING_POW; FIELD_POW_EQ_0] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `i + 1`]
        RING_POW_MOD_ORDER_GEN) THEN
      ASM_REWRITE_TAC[GSYM ADD1; ring_pow];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(((1->num)->A)#((1->num)->A)->bool)`
        STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~(laurent_qexpand k p (modular_jq k) IN (s:(((1->num)->A)#((1->
        num)->A)->bool)->bool))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `x = laurent_qexpand k p (modular_jq (k:A ring))`
     (fun th -> ASM_SMT_TAC[th]) THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `p:num`] LAURENT_QEXPAND_INJECTIVE) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (subfield_generated (laurent_field (k:A ring))
       s,laurent_field k) I (laurent_qexpand k p (modular_jq k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_over] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `(P:(1->num)->(((1->num)->A)#((1->num)->A)->bool))` THEN
        ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `coeff (p + 1) (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool))
        = ring_1 (laurent_field (k:A ring))` THEN
    POP_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[POLY_RING_CLAUSES; poly_0; COEFF_POLY_CONST; ADD_EQ_0;
                    ARITH_EQ; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
    MP_TAC(ISPEC `laurent_field (k:A ring)` FIELD_NONTRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:(((1->num)->A)#((1->num)->A)->bool)->
                    (((1->num)->A)#((1->num)->A)->bool)`;
                 `subfield_generated (laurent_field (k:A ring)) s`;
                     `laurent_field (k:A ring)`;
                 `laurent_qexpand k p (modular_jq (k:A ring))`; `(P:(1->num)->
                     (((1->num)->A)#((1->num)->A)->bool))`]
    MINIMAL_POLYNOMIAL_UNIQUE) THEN
  ASM_REWRITE_TAC[MONIC_SUBFIELD_GENERATED] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:(((1->num)->A)#((1->num)->A)->bool)->
                    (((1->num)->A)#((1->num)->A)->bool)`;
                 `subfield_generated (laurent_field (k:A ring)) s`;
                     `laurent_field (k:A ring)`;
                 `laurent_qexpand k p (modular_jq (k:A ring))`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[IMAGE_I; POLY_DEG_SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The slice of Phi_p at the seed j(q^(p e)) is a separable split
   polynomial over k((q)) with roots j(q^(p p e)) and j(z^b q^e), b < p. *)
let MODULAR_JQN_SLICE_SLOT_SPLITS_SEPARABLE = prove
 (`!(k:A ring) (z:A) p (c:num->num->int) m e P.
        field k /\ z IN ring_carrier k /\ ring_order k z = p /\ prime p /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi p) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi p < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
         (laurent_qexpand rational_field p (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        ~(e = 0) /\
        P = (\v:1->num. ring_sum (laurent_field k) (0..m)
               (\b. ring_mul (laurent_field k)
                     (laurent_const k (ring_of_int k (c (v one) b)))
                     (ring_pow (laurent_field k)
                       (laurent_qexpand k (p * e) (modular_jq k)) b)))
        ==> P IN ring_carrier(poly_ring (laurent_field k) (:1)) /\
            poly_splits (laurent_field k) P /\
            poly_separable (laurent_field k) P /\
            !y. y IN ring_carrier(laurent_field k)
                ==> (poly_eval (laurent_field k) P y =
                     ring_0 (laurent_field k) <=>
                     y = laurent_qexpand k (p * (p * e)) (modular_jq k) \/
                     ?b. b < p /\
                         y = laurent_qexpand k e
                               (laurent_qtwist k (ring_pow k z b)
                                 (modular_jq k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order k (ring_0 k:A) = p` THEN
    ASM_SIMP_TAC[RING_ORDER_0; TRIVIAL_RING_10; FIELD_NONTRIVIAL] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `laurent_qexpand k (p * e) (modular_jq k) IN
    ring_carrier(laurent_field (k:A ring)) /\
    laurent_qexpand k p (modular_jq k) IN
    ring_carrier(laurent_field (k:A ring)) /\
    laurent_qexpand k e (laurent_qexpand k p (modular_jq k)) =
    laurent_qexpand k (p * e) (modular_jq (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND; MULT_EQ_0; LAURENT_QEXPAND_QEXPAND] THEN
    REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_splits (laurent_field (k:A ring)) (\v:1->num. ring_sum (laurent_field
       k) (0..m)
       (\b. ring_mul (laurent_field k)
             (laurent_const k (ring_of_int k (c (v one) b)))
             (ring_pow (laurent_field (k:A ring))
               (laurent_qexpand k (p * e) (modular_jq k)) b))) /\
    !y. y IN ring_carrier(laurent_field k)
        ==> (poly_eval (laurent_field k) (\v:1->num. ring_sum (laurent_field k)
            (0..m)
       (\b. ring_mul (laurent_field k)
             (laurent_const k (ring_of_int k (c (v one) b)))
             (ring_pow (laurent_field (k:A ring))
               (laurent_qexpand k (p * e) (modular_jq k)) b))) y =
             ring_0 (laurent_field k) <=>
             y = laurent_qexpand k (p * (p * e)) (modular_jq k) \/
             ?b. b < p /\
                 y = laurent_qexpand k e
                       (laurent_qtwist k (ring_pow k z b)
                         (modular_jq k)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`;
                   `laurent_qexpand k (p * e) (modular_jq (k:A ring))`]
      LAURENT_ZPOLY2_SLICE_POLY_EXTEND) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`k:A ring`; `z:A`; `p:num`; `c:num->num->int`; `m:num`;
                    `e:num`; `ring_1 k:A`]
        MODULAR_PHIGEN_SPLITS_PRIME_AT_SLOT_OF_PRIMITIVE_ROOT) THEN
      ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; RING_POW_ONE; LAURENT_QTWIST_1;
                   RING_MUL_LID; RING_POW] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`laurent_field(k:A ring)`;
        `laurent_qexpand k (p * (p * e)) (modular_jq (k:A ring))`;
        `\b. laurent_qexpand k e
               (laurent_qtwist k (ring_pow k z b) (modular_jq (k:A ring)))`;
        `{b:num | b < p}`] POLY_X_MINUS_PRODUCT_SPLITS_ROOTS) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FINITE_NUMSEG_LT; IN_ELIM_THM;
                     LAURENT_QEXPAND; LAURENT_COEFF_QTWIST; RING_POW;
                     FIELD_POW_EQ_0; MULT_EQ_0];
        SIMP_TAC[]];
      X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `z:A`; `p:num`; `c:num->num->int`; `m:num`;
                    `e:num`; `ring_1 k:A`;
                    `y:((1->num)->A)#((1->num)->A)->bool`]
        MODULAR_PHIGEN_SLOT_ROOTS_PRIMITIVE) THEN
      ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; RING_POW_ONE; LAURENT_QTWIST_1;
                   RING_MUL_LID; RING_POW]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `m:num`;
                   `laurent_qexpand k (p * e) (modular_jq (k:A ring))`]
      LAURENT_ZPOLY2_SLICE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[LE_REFL]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\v:1->num. ring_sum (laurent_field k) (0..m)
       (\b. ring_mul (laurent_field k)
             (laurent_const k (ring_of_int k (c (v one) b)))
             (ring_pow (laurent_field (k:A ring))
               (laurent_qexpand k (p * e) (modular_jq k)) b))) = laurent_qexpand
                   k e o (\v:1->num. ring_sum (laurent_field k) (0..m)
       (\b. ring_mul (laurent_field k)
             (laurent_const k (ring_of_int k (c (v one) b)))
             (ring_pow (laurent_field (k:A ring))
               (laurent_qexpand k p (modular_jq k)) b)))` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `laurent_qexpand (k:A ring) e`;
                   `c:num->num->int`; `m:num`;
                   `laurent_qexpand k p (modular_jq (k:A ring))`]
      LAURENT_ZPOLY2_SLICE_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  MATCH_MP_TAC POLY_SEPARABLE_MONOMORPHIC_IMAGE THEN
  EXISTS_TAC `laurent_field (k:A ring)` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `m:num`;
                   `laurent_qexpand k p (modular_jq (k:A ring))`]
      LAURENT_ZPOLY2_SLICE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[LE_REFL]; SIMP_TAC[]];
    MATCH_MP_TAC MODULAR_JQN_SLICE_SEPARABLE_OF_PRIMITIVE_ROOT THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[]]);;

(* The slot polynomial of Phi_r at j(q^n) in a subfield s with the
   constants is a separable polynomial over s whose q-expansion splits
   with the twisted roots (r a prime divisor of the order N of z). *)
let MODULAR_JQN_SLICE_SLOT_IN_SUBFIELD = prove
 (`!(k:A ring) (z:A) N s r n.
        field k /\ z IN ring_carrier k /\ ring_order k z = N /\ ~(N = 0) /\
        s subfield_of laurent_field k /\
        IMAGE (laurent_const k) (ring_carrier k) SUBSET s /\
        prime r /\ r divides N /\ ~(n = 0) /\
        laurent_qexpand k n (modular_jq k) IN s
        ==> ?P. P IN ring_carrier(poly_ring
                        (subfield_generated (laurent_field k) s) (:1)) /\
                poly_splits (laurent_field k) (laurent_qexpand k N o P) /\
                poly_separable (subfield_generated (laurent_field k) s) P /\
                !y. y IN ring_carrier(laurent_field k)
                    ==> (poly_eval (laurent_field k)
                           (laurent_qexpand k N o P) y =
                         ring_0 (laurent_field k) <=>
                         y = laurent_qexpand k (N * r * n) (modular_jq k) \/
                         ?b. b < r /\
                             y = laurent_qexpand k (N DIV r * n)
                                   (laurent_qtwist k
                                     (ring_pow k z (N DIV r * b))
                                     (modular_jq k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(r = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  UNDISCH_TAC `(r:num) divides N` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(t = 0) /\ (r * t) DIV r = t /\ (r * t) DIV t = r`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~((r:num) * t = 0)` THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[DIV_MULT] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[DIV_MULT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `((r:num) * t) * r * n = r * (r * (t * n))` SUBST1_TAC THENL
   [CONV_TAC NUM_RING; ALL_TAC] THEN
  SUBGOAL_THEN `ring_order k (ring_pow k z t:A) = r` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `t:num`] RING_ORDER_POW) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[divides] THEN EXISTS_TAC `r:num` THEN
      REWRITE_TAC[MULT_SYM];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC `r:num` EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->int`
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field k) s) =
    (s:(((1->num)->A)#((1->num)->A)->bool)->bool) /\
    s SUBSET ring_carrier(laurent_field (k:A ring)) /\
    field(subfield_generated (laurent_field k) s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; FIELD_SUBFIELD_GENERATED;
                 SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated (laurent_field (k:A ring)) s,
                    laurent_field k) (laurent_qexpand k (r * t))`
  ASSUME_TAC THENL
   [REWRITE_TAC[field_extension; ring_monomorphism] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `r * t:num`] LAURENT_QEXPAND_INJECTIVE)
        THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k n (modular_jq k) IN
    ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k (r * t) (laurent_qexpand k n (modular_jq k)) =
    laurent_qexpand k (r * (t * n)) (modular_jq (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND] THEN REWRITE_TAC[MULT_ASSOC];
    ALL_TAC] THEN
  EXISTS_TAC `\v:1->num. ring_sum (laurent_field k) (0..m)
       (\b. ring_mul (laurent_field k)
             (laurent_const k (ring_of_int k (c (v one) b)))
             (ring_pow (laurent_field (k:A ring))
               (laurent_qexpand k n (modular_jq k)) b))` THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `laurent_qexpand (k:A ring) (r * t)`;
                 `c:num->num->int`; `m:num`;
                 `laurent_qexpand k n (modular_jq (k:A ring))`]
    LAURENT_ZPOLY2_SLICE_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `ring_pow k z t:A`; `r:num`; `c:num->num->int`;
                `m:num`; `t * n:num`; `\v:1->num. ring_sum (laurent_field k)
                    (0..m)
       (\b. ring_mul (laurent_field k)
             (laurent_const k (ring_of_int k (c (v one) b)))
             (ring_pow (laurent_field (k:A ring))
               (laurent_qexpand k (r * (t * n)) (modular_jq k)) b))`]
    MODULAR_JQN_SLICE_SLOT_SPLITS_SEPARABLE) THEN
  ASM_SIMP_TAC[RING_POW; MULT_EQ_0; RING_POW_POW] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LAURENT_ZPOLY2_SLICE_IN_SUBFIELD THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    MATCH_MP_TAC(ISPECL
     [`subfield_generated (laurent_field (k:A ring)) s`;
      `laurent_field (k:A ring)`; `laurent_qexpand (k:A ring) (r * t)`]
     POLY_SEPARABLE_FROM_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[field_extension];
      MATCH_MP_TAC LAURENT_ZPOLY2_SLICE_IN_SUBFIELD THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]]]);;

(* A subfield with the constants containing j(q^(d/r)) for the prime
   divisors r of d contains j(q^d) (the first membership step). *)
let X0_FULL_JQN_IN_SUBFIELD_OF_DIV_PRIMES = prove
 (`!(k:A ring) (z:A) N s d p q.
        field k /\ z IN ring_carrier k /\ ring_order k z = N /\ ~(N = 0) /\
        s subfield_of laurent_field k /\
        IMAGE (laurent_const k) (ring_carrier k) SUBSET s /\
        ~(d = 0) /\ d divides N /\ prime p /\ prime q /\ ~(p = q) /\
        p divides d /\ q divides d /\
        laurent_qexpand k (d DIV p) (modular_jq k) IN s /\
        laurent_qexpand k (d DIV q) (modular_jq k) IN s
        ==> laurent_qexpand k d (modular_jq k) IN s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((p:num) = 0) /\ ~((q:num) = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:num) divides N /\ (q:num) divides N` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order k (ring_0 k:A) = N` THEN
    ASM_SIMP_TAC[RING_ORDER_0; TRIVIAL_RING_10; FIELD_NONTRIVIAL] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(p:num) divides d` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
  UNDISCH_TAC `(q:num) divides d` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN
  UNDISCH_TAC `(p:num) divides N` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `u:num`) THEN
  UNDISCH_TAC `(q:num) divides N` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `v:num`) THEN
  SUBGOAL_THEN
   `d DIV p = a /\ d DIV q = b /\ N DIV p = u /\ N DIV q = v`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_SMT_TAC[DIV_MULT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((a:num) = 0) /\ ~((b:num) = 0) /\ ~((u:num) = 0) /\ ~((v:num) = 0)`
       STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p * p) * (u * a) = (N:num) * d` ASSUME_TAC THENL
   [UNDISCH_TAC `(N:num) = p * u` THEN UNDISCH_TAC `(d:num) = p * a` THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN CONV_TAC NUM_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `(q * q) * (v * b) = (N:num) * d` ASSUME_TAC THENL
   [UNDISCH_TAC `(N:num) = q * v` THEN UNDISCH_TAC `(d:num) = q * b` THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN CONV_TAC NUM_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `(N:num) * p * a = N * d /\ N * q * b = N * d`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(d:num) = p * a`; UNDISCH_TAC `(d:num) = q * b`] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:num) divides N /\ (q:num) divides N` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[divides] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(K ALL_TAC o check ((=) t o concl)))
   [`(N:num) = p * u`; `(N:num) = q * v`; `(d:num) = p * a`;
    `(d:num) = q * b`] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field k) s) =
    (s:(((1->num)->A)#((1->num)->A)->bool)->bool) /\
    s SUBSET ring_carrier(laurent_field (k:A ring)) /\
    field(subfield_generated (laurent_field k) s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; FIELD_SUBFIELD_GENERATED;
                 SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated (laurent_field (k:A ring)) s,
                    laurent_field k) (laurent_qexpand k N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[field_extension; ring_monomorphism] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `N:num`] LAURENT_QEXPAND_INJECTIVE) THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `N:num`;
                 `s:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                 `p:num`; `a:num`] MODULAR_JQN_SLICE_SLOT_IN_SUBFIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `laurent_qexpand k (d DIV p) (modular_jq (k:A ring)) IN s` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `PA:(1->num)->(((1->num)->A)#((1->num)->A)->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `N:num`;
                 `s:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                 `q:num`; `b:num`] MODULAR_JQN_SLICE_SLOT_IN_SUBFIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `laurent_qexpand k (d DIV q) (modular_jq (k:A ring)) IN s` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `PB:(1->num)->(((1->num)->A)#((1->num)->A)->bool)`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `laurent_qexpand k (N * d) (modular_jq k) IN
    ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND; MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < p /\ j < q
          ==> ~(laurent_qexpand k (u * a)
                 (laurent_qtwist k (ring_pow k z (u * i)) (modular_jq k)) =
                laurent_qexpand k (v * b)
                 (laurent_qtwist k (ring_pow k z (v * j))
                   (modular_jq (k:A ring))))`
  (LABEL_TAC "uq") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `u * a:num`; `v * b:num`;
                   `ring_pow k z (u * i):A`; `ring_pow k z (v * j):A`]
      LAURENT_QTWIST_JQ_QEXPAND_INJ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; MULT_EQ_0];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN `(p:num) * p = q * q` MP_TAC THENL
     [MATCH_MP_TAC(MESON[EQ_MULT_RCANCEL]
       `!m n x:num. m * x = n * x /\ ~(x = 0) ==> m = n`) THEN
      EXISTS_TAC `u * a:num` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[]; ASM_REWRITE_TAC[MULT_EQ_0]];
      REWRITE_TAC[GSYM EXP_2; EXP_MONO_EQ; ARITH_EQ] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_qexpand (k:A ring) N`;
    `subfield_generated (laurent_field (k:A ring)) s`;
    `laurent_field (k:A ring)`;
    `PA:(1->num)->(((1->num)->A)#((1->num)->A)->bool)`;
    `PB:(1->num)->(((1->num)->A)#((1->num)->A)->bool)`;
    `laurent_qexpand k (N * d) (modular_jq (k:A ring))`]
   POLY_UNIQUE_COMMON_ROOT_IN_BASE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[poly_splits_over] THEN
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `y = laurent_qexpand k (N * d) (modular_jq (k:A ring))` THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `i1:num` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `j1:num` STRIP_ASSUME_TAC)) THEN
    USE_THEN "uq" (MP_TAC o SPECL [`i1:num`; `j1:num`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((1->num)->A)#((1->num)->A)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `laurent_qexpand k d (modular_jq k) =
                (w:((1->num)->A)#((1->num)->A)->bool)`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `N:num`] LAURENT_QEXPAND_INJECTIVE) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND; LAURENT_QEXPAND_QEXPAND] THEN
  ASM SET_TAC[]);;

(* A subfield with the constants containing j(q^(d/r)) and j(q^(d r))
   for a prime r dividing d contains j(q^d) (the second step). *)
let X0_FULL_JQN_IN_SUBFIELD_OF_DIV_PRIME_MUL_PRIME = prove
 (`!(k:A ring) (z:A) N s d l p.
        field k /\ z IN ring_carrier k /\ ring_order k z = N /\ ~(N = 0) /\
        s subfield_of laurent_field k /\
        IMAGE (laurent_const k) (ring_carrier k) SUBSET s /\
        ~(d = 0) /\ prime l /\ prime p /\ l divides N /\ p divides N /\
        l divides d /\
        laurent_qexpand k (d DIV l) (modular_jq k) IN s /\
        laurent_qexpand k (p * d) (modular_jq k) IN s
        ==> laurent_qexpand k d (modular_jq k) IN s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((l:num) = 0) /\ ~((p:num) = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order k (ring_0 k:A) = N` THEN
    ASM_SIMP_TAC[RING_ORDER_0; TRIVIAL_RING_10; FIELD_NONTRIVIAL] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(l:num) divides d` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
  UNDISCH_TAC `(l:num) divides N` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `u:num`) THEN
  UNDISCH_TAC `(p:num) divides N` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `v:num`) THEN
  SUBGOAL_THEN `d DIV l = a /\ N DIV l = u /\ N DIV p = v`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_SMT_TAC[DIV_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `~((a:num) = 0) /\ ~((u:num) = 0) /\ ~((v:num) = 0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(l * l) * (u * a) = (N:num) * d` ASSUME_TAC THENL
   [UNDISCH_TAC `(N:num) = l * u` THEN UNDISCH_TAC `(d:num) = l * a` THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN CONV_TAC NUM_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:num) * p * d = N * d` ASSUME_TAC THENL
   [UNDISCH_TAC `(N:num) = p * v` THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC NUM_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `(N:num) * l * a = N * d` ASSUME_TAC THENL
   [UNDISCH_TAC `(d:num) = l * a` THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(N:num) * p * p * d = (p * p) * (N * d)` ASSUME_TAC THENL
   [CONV_TAC NUM_RING; ALL_TAC] THEN
  SUBGOAL_THEN `(l:num) divides N /\ (p:num) divides N` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[divides] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(K ALL_TAC o check ((=) t o concl)))
   [`(N:num) = l * u`; `(N:num) = p * v`; `(d:num) = l * a`] THEN
  SUBGOAL_THEN
   `!c. (l * l) * (u * a) = (N:num) * d /\ u * a = c * N * d ==> F`
  (LABEL_TAC "ar") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `((l * l) * c) * (N * d) = 1 * ((N:num) * d)` MP_TAC THENL
     [UNDISCH_TAC `(l * l) * (u * a) = (N:num) * d` THEN
      UNDISCH_TAC `u * a = c * (N:num) * d` THEN CONV_TAC NUM_RING;
      ASM_REWRITE_TAC[EQ_MULT_RCANCEL; MULT_EQ_1; MULT_EQ_0] THEN
      ASM_MESON_TAC[PRIME_1]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field k) s) =
    (s:(((1->num)->A)#((1->num)->A)->bool)->bool) /\
    s SUBSET ring_carrier(laurent_field (k:A ring)) /\
    field(subfield_generated (laurent_field k) s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; FIELD_SUBFIELD_GENERATED;
                 SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated (laurent_field (k:A ring)) s,
                    laurent_field k) (laurent_qexpand k N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[field_extension; ring_monomorphism] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `N:num`] LAURENT_QEXPAND_INJECTIVE) THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `N:num`;
                 `s:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                 `l:num`; `a:num`] MODULAR_JQN_SLICE_SLOT_IN_SUBFIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `laurent_qexpand k (d DIV l) (modular_jq (k:A ring)) IN s` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `PA:(1->num)->(((1->num)->A)#((1->num)->A)->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `N:num`;
                 `s:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                 `p:num`; `p * d:num`] MODULAR_JQN_SLICE_SLOT_IN_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `PB:(1->num)->(((1->num)->A)#((1->num)->A)->bool)`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `laurent_qexpand k (N * d) (modular_jq k) IN
    ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND; MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < l
        ==> ~(laurent_qexpand k (u * a)
               (laurent_qtwist k (ring_pow k z (u * i)) (modular_jq k)) =
              laurent_qexpand k ((p * p) * (N * d)) (modular_jq k)) /\
            !c. ~(laurent_qexpand k (u * a)
                   (laurent_qtwist k (ring_pow k z (u * i)) (modular_jq k)) =
                  laurent_qexpand k (N * d)
                   (laurent_qtwist k (ring_pow k z (v * c))
                     (modular_jq (k:A ring))))`
  (LABEL_TAC "uq") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `u * a:num`; `(p * p) * (N * d):num`;
                     `ring_pow k z (u * i):A`; `ring_1 k:A`]
        LAURENT_QTWIST_JQ_QEXPAND_INJ) THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; MULT_EQ_0; RING_1;
                   FIELD_NONTRIVIAL; LAURENT_QTWIST_1] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      USE_THEN "ar" MATCH_MP_TAC THEN EXISTS_TAC `p * p:num` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `c:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `u * a:num`; `N * d:num`;
                     `ring_pow k z (u * i):A`; `ring_pow k z (v * c):A`]
        LAURENT_QTWIST_JQ_QEXPAND_INJ) THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; MULT_EQ_0] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      USE_THEN "ar" MATCH_MP_TAC THEN EXISTS_TAC `1` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_qexpand (k:A ring) N`;
    `subfield_generated (laurent_field (k:A ring)) s`;
    `laurent_field (k:A ring)`;
    `PA:(1->num)->(((1->num)->A)#((1->num)->A)->bool)`;
    `PB:(1->num)->(((1->num)->A)#((1->num)->A)->bool)`;
    `laurent_qexpand k (N * d) (modular_jq (k:A ring))`]
   POLY_UNIQUE_COMMON_ROOT_IN_BASE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[poly_splits_over] THEN CONJ_TAC THENL
     [DISJ2_TAC THEN EXISTS_TAC `0` THEN
      ASM_SIMP_TAC[MULT_CLAUSES; RING_POW_0; LAURENT_QTWIST_1; LT_NZ];
      ALL_TAC] THEN
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `y = laurent_qexpand k (N * d) (modular_jq (k:A ring))` THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `i1:num` STRIP_ASSUME_TAC) MP_TAC) THEN
    USE_THEN "uq" (MP_TAC o SPEC `i1:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:((1->num)->A)#((1->num)->A)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `laurent_qexpand k d (modular_jq k) =
                (w:((1->num)->A)#((1->num)->A)->bool)`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `N:num`] LAURENT_QEXPAND_INJECTIVE) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND; LAURENT_QEXPAND_QEXPAND] THEN
  ASM SET_TAC[]);;

(* Divisors of M p^(a+1) (p prime, p not dividing M): either a divisor
   of M p^a or p^(a+1) times a divisor of M. *)
let DIVIDES_MUL_PRIME_POW_SUCC_CASES = prove
 (`!M p a d.
        prime p /\ ~(p divides M) /\ ~(d = 0) /\
        d divides M * p EXP (a + 1) /\ ~(d divides M * p EXP a)
        ==> p divides d /\ d DIV p divides M * p EXP a /\
            (d = p EXP (a + 1) \/
             ?q. prime q /\ ~(q = p) /\ q divides d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((p:num) = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `(d:num) divides p * M * p EXP a` ASSUME_TAC THENL
   [UNDISCH_TAC `(d:num) divides M * p EXP (a + 1)` THEN
    REWRITE_TAC[EXP_ADD; EXP_1] THEN REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:num) divides d` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~((d:num) divides M * p EXP a)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d1:num` SUBST_ALL_TAC o REWRITE_RULE[divides]) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(p * d1:num) divides p * M * p EXP a` THEN
    ASM_SIMP_TAC[DIVIDES_LMUL2_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p * d1:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e = index p (p * d1)` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `m = 1` THENL
   [DISJ1_TAC THEN
    UNDISCH_TAC `p EXP e * m = p * d1` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `~(e <= a) /\ ~(a + 2 <= e) ==> e = a + 1`) THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `~(p EXP e divides M * p EXP a)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_LMUL THEN MATCH_MP_TAC DIVIDES_EXP_LE_IMP THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `~((p:num) divides M)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `p EXP (a + 1) * p divides p EXP (a + 1) * M`
       (fun th -> MP_TAC th THEN ASM_SIMP_TAC[DIVIDES_LMUL2_EQ; EXP_EQ_0]) THEN
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `p EXP e` THEN
      CONJ_TAC THENL
       [ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN
        MATCH_MP_TAC DIVIDES_EXP_LE_IMP THEN ASM_ARITH_TAC;
        UNDISCH_TAC `p EXP e divides M * p EXP (a + 1)` THEN
        REWRITE_TAC[MULT_SYM]]];
    DISJ2_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC o
      MATCH_MP PRIME_FACTOR) THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `coprime(p:num,m)` THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      UNDISCH_TAC `p EXP e * m = p * d1` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC DIVIDES_LMUL THEN ASM_REWRITE_TAC[]]]);;

(* The full function field of level M p^(a+1) is generated over the
   one of level M p^a by j(q^(p^(a+1))). *)
let X0_FULL_MUL_PRIME_POW_SUCC_GENERATED = prove
 (`!(k:A ring) (z:A) M p a.
        field k /\ z IN ring_carrier k /\ ring_order k z = M * p EXP (a + 1) /\
        ~(M = 0) /\ prime p /\ ~(p divides M)
        ==> x0_function_field_full k (M * p EXP (a + 1)) =
            subfield_generated (laurent_field k)
             (laurent_qexpand k (p EXP (a + 1)) (modular_jq k) INSERT
              ring_carrier(x0_function_field_full k (M * p EXP a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((p:num) = 0) /\ ~(M * p EXP (a + 1) = 0) /\
                ~(M * p EXP a = 0) /\ ~(p EXP (a + 1) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!n. ~(n = 0) ==> laurent_qexpand k n (modular_jq k) IN
                     ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. IMAGE (laurent_const k) (ring_carrier k) SUBSET
        ring_carrier(x0_function_field_full (k:A ring) n) /\
        ring_carrier(x0_function_field_full (k:A ring) n) SUBSET
        ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[x0_function_field_full; SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                  IN_UNION] THEN
      ASM_SIMP_TAC[LAURENT_CONST] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; DISJ1_TAC THEN ASM SET_TAC[]];
      REWRITE_TAC[x0_function_field_full] THEN
      ASM_MESON_TAC[SUBFIELD_SUBFIELD_GENERATED; SUBFIELD_OF_IMP_SUBSET]];
    ALL_TAC] THEN
  ABBREV_TAC
   `C = ring_carrier(x0_function_field_full (k:A ring) (M * p EXP a))` THEN
  ABBREV_TAC
   `S = ring_carrier(subfield_generated (laurent_field (k:A ring))
          (laurent_qexpand k (p EXP (a + 1)) (modular_jq k) INSERT C))` THEN
  SUBGOAL_THEN
   `S subfield_of laurent_field (k:A ring) /\
    laurent_qexpand k (p EXP (a + 1)) (modular_jq k) IN S /\
    C SUBSET S /\ IMAGE (laurent_const k) (ring_carrier k) SUBSET S`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    SUBGOAL_THEN
     `C SUBSET ring_carrier(subfield_generated (laurent_field (k:A ring))
          (laurent_qexpand k (p EXP (a + 1)) (modular_jq k) INSERT C)) /\
      laurent_qexpand k (p EXP (a + 1)) (modular_jq k) IN
      ring_carrier(subfield_generated (laurent_field (k:A ring))
          (laurent_qexpand k (p EXP (a + 1)) (modular_jq k) INSERT C))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      REWRITE_TAC[INSERT_SUBSET; IN_INSERT] THEN ASM_SIMP_TAC[] THEN
      EXPAND_TAC "C" THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "C" THEN ASM_MESON_TAC[SUBSET_TRANS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. ~(d = 0) /\ d divides M * p EXP (a + 1)
        ==> laurent_qexpand k d (modular_jq (k:A ring)) IN S`
  ASSUME_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `(d:num) divides M * p EXP a` THENL
     [SUBGOAL_THEN `laurent_qexpand k d (modular_jq (k:A ring)) IN C`
       MP_TAC THENL
       [EXPAND_TAC "C" THEN MATCH_MP_TAC X0_FULL_QEXPAND_MODULAR_JQ THEN
        ASM_REWRITE_TAC[];
        ASM SET_TAC[]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `p:num`; `a:num`; `d:num`]
      DIVIDES_MUL_PRIME_POW_SUCC_CASES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
        THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `d DIV q < d /\ ~(d DIV q = 0) /\ d DIV q divides M * p EXP (a + 1)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(q:num) divides d` THEN
      GEN_REWRITE_TAC LAND_CONV [divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `d2:num` SUBST_ALL_TAC) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
      ASM_SIMP_TAC[DIV_MULT] THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`1`; `q:num`; `d2:num`] LT_MULT_RCANCEL) THEN
        REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC `q:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
        MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `q * d2:num` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_LMUL THEN
        REWRITE_TAC[DIVIDES_REFL]];
      ALL_TAC] THEN
    MATCH_MP_TAC X0_FULL_JQN_IN_SUBFIELD_OF_DIV_PRIMES THEN
    MAP_EVERY EXISTS_TAC
     [`z:A`; `M * p EXP (a + 1)`; `p:num`; `q:num`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `laurent_qexpand k (d DIV p) (modular_jq (k:A ring)) IN C`
       MP_TAC THENL
       [EXPAND_TAC "C" THEN MATCH_MP_TAC X0_FULL_QEXPAND_MODULAR_JQ THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        UNDISCH_TAC `d DIV p divides M * p EXP a` THEN
        ASM_REWRITE_TAC[DIVIDES_ZERO];
        ASM SET_TAC[]];
      FIRST_X_ASSUM(MP_TAC o SPEC `d DIV q`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [x0_function_field_full] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[UNION_SUBSET] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[GSYM x0_function_field_full; INSERT_SUBSET] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X0_FULL_QEXPAND_MODULAR_JQ THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_LMUL THEN REWRITE_TAC[DIVIDES_REFL];
      EXPAND_TAC "C" THEN MATCH_MP_TAC X0_FUNCTION_FIELD_FULL_MONO THEN
      REWRITE_TAC[EXP_ADD; EXP_1; MULT_ASSOC] THEN
      MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]]]);;

(* The full function field of level n p is generated by j over the
   image of the level n field under q -> q^p. *)
let X0_FULL_MUL_PRIME_GENERATED_QEXPAND_IMAGE = prove
 (`!(k:A ring) (z:A) n p.
        field k /\ z IN ring_carrier k /\ ring_order k z = n * p /\
        ~(n = 0) /\ prime p
        ==> x0_function_field_full k (n * p) =
            subfield_generated (laurent_field k)
             (modular_jq k INSERT
              IMAGE (laurent_qexpand k p)
                    (ring_carrier(x0_function_field_full k n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((p:num) = 0) /\ ~(n * p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!m. ~(m = 0) ==> laurent_qexpand k m (modular_jq k) IN
                     ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) SUBSET
    ring_carrier(x0_function_field_full (k:A ring) n) /\
    ring_carrier(x0_function_field_full (k:A ring) n) SUBSET
    ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[x0_function_field_full; SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                  IN_UNION] THEN
      ASM_SIMP_TAC[LAURENT_CONST] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; DISJ1_TAC THEN ASM SET_TAC[]];
      REWRITE_TAC[x0_function_field_full] THEN
      ASM_MESON_TAC[SUBFIELD_SUBFIELD_GENERATED; SUBFIELD_OF_IMP_SUBSET]];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = ring_carrier(subfield_generated (laurent_field (k:A ring))
          (modular_jq k INSERT
           IMAGE (laurent_qexpand k p)
                 (ring_carrier(x0_function_field_full k n))))` THEN
  SUBGOAL_THEN
   `S subfield_of laurent_field (k:A ring) /\ modular_jq k IN S /\
    IMAGE (laurent_qexpand k p) (ring_carrier(x0_function_field_full k n))
    SUBSET S /\
    IMAGE (laurent_const k) (ring_carrier k) SUBSET S`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    SUBGOAL_THEN
     `modular_jq k INSERT
      IMAGE (laurent_qexpand k p) (ring_carrier(x0_function_field_full k n))
      SUBSET ring_carrier(subfield_generated (laurent_field (k:A ring))
          (modular_jq k INSERT
           IMAGE (laurent_qexpand k p)
                 (ring_carrier(x0_function_field_full k n))))`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[LAURENT_QEXPAND; SUBSET];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:A` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `laurent_const k (c:A) = laurent_qexpand k p (laurent_const k
        c)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]; ALL_TAC] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. ~(d = 0) /\ d divides n * p
        ==> laurent_qexpand k d (modular_jq (k:A ring)) IN S`
  ASSUME_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!e. ~(e = 0) /\ e divides n
          ==> laurent_qexpand k (p * e) (modular_jq (k:A ring)) IN S`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `laurent_qexpand k (p * e) (modular_jq k) =
        laurent_qexpand k p (laurent_qexpand k e (modular_jq (k:A ring)))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND]; ALL_TAC] THEN
      SUBGOAL_THEN
       `laurent_qexpand k e (modular_jq (k:A ring)) IN
        ring_carrier(x0_function_field_full k n)`
      MP_TAC THENL
       [MATCH_MP_TAC X0_FULL_QEXPAND_MODULAR_JQ THEN ASM_REWRITE_TAC[];
        ASM SET_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC `(p:num) divides d` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `d1:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
      UNDISCH_TAC `(p * d1:num) divides n * p` THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM] THEN
      ASM_SIMP_TAC[DIVIDES_LMUL2_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `(d:num) divides n` ASSUME_TAC THENL
     [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `p:num` THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `(d:num) divides n * p` THEN REWRITE_TAC[MULT_SYM];
        ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ]];
      ALL_TAC] THEN
    ASM_CASES_TAC `d = 1` THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND_1]; ALL_TAC] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC o
      MATCH_MP PRIME_FACTOR) THEN
    SUBGOAL_THEN
     `d DIV l < d /\ ~(d DIV l = 0) /\ d DIV l divides n * p`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(l:num) divides d` THEN
      GEN_REWRITE_TAC LAND_CONV [divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `d2:num` SUBST_ALL_TAC) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
      ASM_SIMP_TAC[DIV_MULT] THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`1`; `l:num`; `d2:num`] LT_MULT_RCANCEL) THEN
        REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC `l:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
        MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `l * d2:num` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_LMUL THEN
        REWRITE_TAC[DIVIDES_REFL]];
      ALL_TAC] THEN
    MATCH_MP_TAC X0_FULL_JQN_IN_SUBFIELD_OF_DIV_PRIME_MUL_PRIME THEN
    MAP_EVERY EXISTS_TAC [`z:A`; `n * p:num`; `l:num`; `p:num`] THEN
    ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[DIVIDES_TRANS];
      MATCH_MP_TAC DIVIDES_LMUL THEN REWRITE_TAC[DIVIDES_REFL]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [x0_function_field_full] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[UNION_SUBSET] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[GSYM x0_function_field_full; INSERT_SUBSET] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `n * p:num`; `1`]
        X0_FULL_QEXPAND_MODULAR_JQ) THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_1; DIVIDES_1; ARITH_EQ];
      MATCH_MP_TAC X0_FUNCTION_FIELD_FULL_QEXPAND_SUBSET THEN
      ASM_REWRITE_TAC[]]]);;

(* If Phi_p at a seed x in s has a root r in s and another root t, then
   adjoining t to s has degree at most psi(p) - 1. *)
let EXTENSION_DEGREE_ADJOIN_OTHER_ROOT_LE = prove
 (`!(k:A ring) p (c:num->num->int) m s x r t.
        field k /\ prime p /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi p) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi p < a ==> c a b = &0) /\
        s subfield_of laurent_field k /\
        IMAGE (laurent_const k) (ring_carrier k) SUBSET s /\
        x IN s /\ r IN s /\ t IN ring_carrier(laurent_field k) /\ ~(t = r) /\
        laurent_zpoly2 k c m x r = ring_0 (laurent_field k) /\
        laurent_zpoly2 k c m x t = ring_0 (laurent_field k)
        ==> extension_degree
             (subfield_generated (laurent_field k) s,
              subfield_generated (laurent_field k) (t INSERT s)) I
            <= dedekind_psi p - 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_carrier (subfield_generated (laurent_field (k:A ring)) s) = (s:(((1->
       num)->A)#((1->num)->A)->bool)->bool) /\
    s SUBSET ring_carrier(laurent_field (k:A ring)) /\ field (subfield_generated
        (laurent_field (k:A ring)) s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; FIELD_SUBFIELD_GENERATED;
                 SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:(((1->num)->A)#((1->num)->A)->bool)) IN
      ring_carrier(laurent_field (k:A ring)) /\
                (r:(((1->num)->A)#((1->num)->A)->bool)) IN
                    ring_carrier(laurent_field (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_psi p <= m /\ 1 <= dedekind_psi p` STRIP_ASSUME_TAC
      THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
      UNDISCH_TAC
       `!b. (c:num->num->int) (dedekind_psi p) b = if b = 0 then &1 else &0`
      THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ];
      ASM_SIMP_TAC[DEDEKIND_PSI_PRIME] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension((subfield_generated (laurent_field (k:A ring))
      s),(laurent_field (k:A ring))) I /\ ring_homomorphism((subfield_generated
          (laurent_field (k:A ring)) s),(laurent_field (k:A ring))) I`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension;
                  ring_monomorphism];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = (\v:1->num. ring_sum (laurent_field (k:A ring)) (0..m)
          (\b. ring_mul (laurent_field (k:A ring))
                (laurent_const k (ring_of_int k ((c:num->num->int) (v one) b)))
                (ring_pow (laurent_field (k:A ring)) (x:(((1->num)->A)#((1->
                    num)->A)->bool)) b)))` THEN
  SUBGOAL_THEN `(P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) IN
      ring_carrier(poly_ring (subfield_generated (laurent_field (k:A ring)) s)
          (:1))` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC LAURENT_ZPOLY2_SLICE_IN_SUBFIELD THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`;
                 `dedekind_psi p`; `x:(((1->num)->A)#((1->num)->A)->bool)`]
                     LAURENT_ZPOLY2_SLICE_MONIC_COEFF) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`;
                 `dedekind_psi p`; `x:(((1->num)->A)#((1->num)->A)->bool)`]
                     LAURENT_ZPOLY2_SLICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `coeff (dedekind_psi p) (P:(1->num)->(((1->num)->A)#((1->num)->
      A)->bool)) = ring_1 (laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg (laurent_field (k:A ring)) (P:(1->num)->(((1->num)->A)#
      ((1->num)->A)->bool)) = dedekind_psi p` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM LE_ANTISYM] THEN
    MATCH_MP_TAC POLY_DEG_GE_COEFF THEN EXISTS_TAC `dedekind_psi p` THEN
    ASM_SIMP_TAC[LE_REFL; FIELD_NONTRIVIAL] THEN
    ASM_MESON_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg (subfield_generated (laurent_field (k:A ring)) s)
      (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) = dedekind_psi p`
          ASSUME_TAC THENL
   [ASM_REWRITE_TAC[POLY_DEG_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend ((subfield_generated (laurent_field (k:A ring))
       s),(laurent_field (k:A ring))) I (\v:1. (t:(((1->num)->A)#((1->num)->A)->
           bool))) (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) = ring_0
               (laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; I_O_ID; GSYM poly_eval]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides (poly_ring (subfield_generated (laurent_field (k:A ring)) s)
       (:1))
      (poly_sub (subfield_generated (laurent_field (k:A ring)) s) (poly_var
          (subfield_generated (laurent_field (k:A ring)) s) one) (poly_const
              (subfield_generated (laurent_field (k:A ring)) s) (r:(((1->num)->
                  A)#((1->num)->A)->bool)))) (P:(1->num)->(((1->num)->A)#((1->
                      num)->A)->bool))`
  MP_TAC THENL
   [MATCH_MP_TAC POLY_DIVIDES_X_MINUS_ROOT THEN
    ASM_SIMP_TAC[POLY_EVAL_SUBFIELD_GENERATED;
                 CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `Q:(1->num)->(((1->num)->A)#((1->
       num)->A)->bool)` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `poly_deg (subfield_generated (laurent_field (k:A ring)) s) (poly_sub
       (subfield_generated (laurent_field (k:A ring)) s) (poly_var
           (subfield_generated (laurent_field (k:A ring)) s) one) (poly_const
               (subfield_generated (laurent_field (k:A ring)) s) (r:(((1->num)->
                   A)#((1->num)->A)->bool)))) = 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_DEG_X_MINUS_A THEN
    ASM_SIMP_TAC[TRIVIAL_RING_10; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((Q:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) = poly_0
      (subfield_generated (laurent_field (k:A ring)) s))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `poly_deg (subfield_generated (laurent_field (k:A ring)) s)
        (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) = dedekind_psi p` THEN
    ASM_REWRITE_TAC[GSYM(ISPECL [`(subfield_generated (laurent_field (k:A ring))
        s)`; `(:1)`]
      (CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)))] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg (subfield_generated (laurent_field (k:A ring)) s)
      (Q:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) = dedekind_psi p - 1`
          ASSUME_TAC THENL
   [UNDISCH_TAC `poly_deg (subfield_generated (laurent_field (k:A ring)) s)
       (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) = dedekind_psi p` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(
      CONJUNCT2 POLY_RING_CLAUSES))))))] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_MUL o lhand o lhand o snd)
        THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
        ASM_MESON_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        UNDISCH_TAC `poly_deg (subfield_generated (laurent_field (k:A ring)) s)
           (poly_sub (subfield_generated (laurent_field (k:A ring)) s) (poly_var
               (subfield_generated (laurent_field (k:A ring)) s) one)
                   (poly_const (subfield_generated (laurent_field (k:A ring)) s)
                       (r:(((1->num)->A)#((1->num)->A)->bool)))) = 1` THEN
        ASM_REWRITE_TAC[POLY_DEG_0] THEN ARITH_TAC];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend ((subfield_generated (laurent_field (k:A ring))
       s),(laurent_field (k:A ring))) I (\v:1. (t:(((1->num)->A)#((1->num)->A)->
           bool))) (Q:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) = ring_0
               (laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(subfield_generated (laurent_field (k:A ring)) s)`;
       `(laurent_field (k:A ring))`; `(:1)`; `I:(((1->num)->A)#((1->num)->A)->
           bool)->(((1->num)->A)#((1->num)->A)->bool)`; `\v:1. (t:(((1->num)->
               A)#((1->num)->A)->bool))`]
      RING_HOMOMORPHISM_POLY_EXTEND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
                          ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_SUB th)) THEN
    UNDISCH_TAC `poly_extend ((subfield_generated (laurent_field (k:A ring))
        s),(laurent_field (k:A ring))) I (\v:1. (t:(((1->num)->A)#((1->num)->
            A)->bool))) (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) =
                ring_0 (laurent_field (k:A ring))` THEN
    UNDISCH_TAC
     `(P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) = ring_mul (poly_ring
         (subfield_generated (laurent_field (k:A ring)) s) (:1))
        (poly_sub (subfield_generated (laurent_field (k:A ring)) s) (poly_var
            (subfield_generated (laurent_field (k:A ring)) s) one) (poly_const
                (subfield_generated (laurent_field (k:A ring)) s) (r:(((1->
                    num)->A)#((1->num)->A)->bool)))) Q` THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM(ISPECL [`(subfield_generated (laurent_field (k:A ring))
        s)`; `(:1)`]
      (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(
        CONJUNCT2 POLY_RING_CLAUSES)))))))] THEN
    ASM_SIMP_TAC[POLY_EXTEND_VAR; POLY_EXTEND_CONST;
                 POLY_VAR_UNIV; POLY_CONST; I_THM] THEN
    SUBGOAL_THEN
     `poly_extend ((subfield_generated (laurent_field (k:A ring))
         s),(laurent_field (k:A ring))) I (\v:1. (t:(((1->num)->A)#((1->num)->
             A)->bool))) (Q:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) IN
                 ring_carrier (laurent_field (k:A ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `!ff uu ww xx. IMAGE (ff:((1->num)->(((1->num)->A)#((1->num)->A)->
           bool))->(((1->num)->A)#((1->num)->A)->bool)) uu SUBSET ww /\ xx IN uu
                     ==> ff xx IN ww`) THEN
      EXISTS_TAC `ring_carrier(poly_ring (subfield_generated (laurent_field (k:A
          ring)) s) (:1))` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]);
      ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#((1->
      num)->A)->bool)`; `(subfield_generated (laurent_field (k:A ring)) s)`;
          `(laurent_field (k:A ring))`; `t:(((1->num)->A)#((1->num)->A)->bool)`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[algebraic_over] THEN EXISTS_TAC `Q:(1->num)->(((1->num)->A)#
       ((1->num)->A)->bool)` THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `poly_deg (subfield_generated
      (laurent_field (k:A ring)) s) (Q:(1->num)->(((1->num)->A)#((1->num)->A)->
          bool))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[LE_REFL]] THEN
  MATCH_MP_TAC MINIMAL_POLYNOMIAL_DEG_LE THEN
  ASM_REWRITE_TAC[algebraic_over] THEN EXISTS_TAC `Q:(1->num)->(((1->num)->A)#
      ((1->num)->A)->bool)` THEN
  ASM_REWRITE_TAC[POLY_RING_CLAUSES]);;

(* Over a subfield s of q^p-expansions with the constants and j(q^p),
   adjoining j has degree at least p: the twists by p-th roots of
   unity fix s and give p distinct conjugates j(z^b q) of j. *)
let EXTENSION_DEGREE_QEXPAND_IMAGE_ADJOIN_JQ_GE = prove
 (`!(k:A ring) z p s.
        field k /\ z IN ring_carrier k /\ ring_order k z = p /\ prime p /\
        s subfield_of laurent_field k /\
        IMAGE (laurent_const k) (ring_carrier k) SUBSET s /\
        laurent_qexpand k p (modular_jq k) IN s /\
        s SUBSET IMAGE (laurent_qexpand k p) (ring_carrier(laurent_field k))
        ==> p <= extension_degree
                  (subfield_generated (laurent_field k) s,
                   subfield_generated (laurent_field k)
                    (modular_jq k INSERT s)) I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:num` EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->int`
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `dedekind_psi p = p + 1`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ASM_SIMP_TAC[DEDEKIND_PSI_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order k (ring_0 k:A) = p` THEN
    ASM_SIMP_TAC[RING_ORDER_0; TRIVIAL_RING_10; FIELD_NONTRIVIAL] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k z p = ring_1 (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN `p + 1 <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!b. (c:num->num->int) (p + 1) b = if b = 0 then &1 else &0`
         THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field k) s) =
    (s:(((1->num)->A)#((1->num)->A)->bool)->bool) /\
    s SUBSET ring_carrier(laurent_field (k:A ring)) /\
    field(subfield_generated (laurent_field k) s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; FIELD_SUBFIELD_GENERATED;
                 SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k p (modular_jq k) IN ring_carrier(laurent_field (k:A
       ring))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated (laurent_field (k:A ring)) s,
                    laurent_field k) I /\
    ring_homomorphism(subfield_generated (laurent_field (k:A ring)) s,
                      laurent_field k) I`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension;
                  ring_monomorphism];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = (\v:1->num. ring_sum (laurent_field k) (0..m)
          (\b. ring_mul (laurent_field k)
                (laurent_const k (ring_of_int k ((c:num->num->int) (v one) b)))
                (ring_pow (laurent_field k)
                  (laurent_qexpand k p (modular_jq (k:A ring))) b)))` THEN
  SUBGOAL_THEN
   `(P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) IN
    ring_carrier(poly_ring (subfield_generated (laurent_field k) s) (:1))`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC LAURENT_ZPOLY2_SLICE_IN_SUBFIELD THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`;
                 `p + 1`; `laurent_qexpand k p (modular_jq (k:A ring))`]
    LAURENT_ZPOLY2_SLICE_MONIC_COEFF) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`;
                 `p + 1`; `laurent_qexpand k p (modular_jq (k:A ring))`]
    LAURENT_ZPOLY2_SLICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `coeff (p + 1) (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) =
    ring_1 (laurent_field (k:A ring))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_zpoly2 k c m (laurent_qexpand k p (modular_jq k)) (modular_jq k) =
    ring_0(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `p:num`; `1`]
      MODULAR_JQ_PHI_QEXPAND_SYM) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_1; MULT_CLAUSES; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (subfield_generated (laurent_field (k:A ring)) s,laurent_field
       k)
      I (\v:1. modular_jq k)
      (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) =
    ring_0(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; I_O_ID; GSYM poly_eval];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (subfield_generated (laurent_field (k:A ring)) s,
                    laurent_field k) I (modular_jq k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_over] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `(P:(1->num)->(((1->num)->A)#((1->num)->A)->bool))` THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `coeff (p + 1) (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) =
      ring_1 (laurent_field (k:A ring))` THEN
    POP_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[POLY_RING_CLAUSES; poly_0; COEFF_POLY_CONST; ADD_EQ_0;
                ARITH_EQ; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
    MP_TAC(ISPEC `laurent_field (k:A ring)` FIELD_NONTRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `q = minimal_polynomial
         (subfield_generated (laurent_field (k:A ring)) s,laurent_field k) I
         (modular_jq k)` THEN
  MP_TAC(ISPECL [`I:(((1->num)->A)#((1->num)->A)->bool)->
                    (((1->num)->A)#((1->num)->A)->bool)`;
                 `subfield_generated (laurent_field (k:A ring)) s`;
                 `laurent_field (k:A ring)`; `modular_jq (k:A ring)`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:(((1->num)->A)#((1->num)->A)->bool)->
                    (((1->num)->A)#((1->num)->A)->bool)`;
                 `subfield_generated (laurent_field (k:A ring)) s`;
                 `laurent_field (k:A ring)`; `modular_jq (k:A ring)`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!mm. (q:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) mm IN s) /\
    q IN ring_carrier(poly_ring (laurent_field (k:A ring)) (:1))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(q:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) IN
      ring_carrier(poly_ring (subfield_generated (laurent_field (k:A ring)) s)
                             (:1))` THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                    ring_polynomial; ring_powerseries;
                    CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_eval (laurent_field k)
      (q:(1->num)->(((1->num)->A)#((1->num)->A)->bool))
      (modular_jq (k:A ring)) = ring_0(laurent_field k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `poly_extend (subfield_generated (laurent_field (k:A ring)) s,
                   laurent_field k) I (\v:1. modular_jq k)
       (q:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) =
      ring_0(laurent_field k)` THEN
    ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; I_O_ID; GSYM poly_eval];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:(((1->num)->A)#((1->num)->A)->bool)->
                    (((1->num)->A)#((1->num)->A)->bool)`;
                 `subfield_generated (laurent_field (k:A ring)) s`;
                 `laurent_field (k:A ring)`;
                 `q:(1->num)->(((1->num)->A)#((1->num)->A)->bool)`]
    POLY_ROOT_BOUND_EXTENSION) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN STRIP_TAC THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `CARD {y | y IN ring_carrier(laurent_field (k:A ring)) /\
              poly_eval (laurent_field k)
               (q:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) y =
              ring_0(laurent_field k)}` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `CARD(IMAGE (\b. laurent_qtwist k (ring_pow k z b) (modular_jq (k:A ring)))
               {b | b < p})` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`b:num`; `b':num`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `1`; `1`; `ring_pow k (z:A) b`;
                     `ring_pow k (z:A) b'`] LAURENT_QTWIST_JQ_QEXPAND_INJ) THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; LAURENT_QEXPAND_1;
                   LAURENT_COEFF_QTWIST; ARITH_EQ] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `b:num`; `b':num`]
        RING_POW_EQ_LT_EQ) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CARD_NUMSEG_LT; LE_REFL]];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_pow k (z:A) b IN ring_carrier k /\ ~(ring_pow k z b = ring_0 k) /\
    ring_pow k (ring_pow k z b) p = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
    ALL_TAC] THEN
  ABBREV_TAC `f = laurent_qtwist k (ring_pow k (z:A) b)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field k,laurent_field k)
     (f:(((1->num)->A)#((1->num)->A)->bool)->
        (((1->num)->A)#((1->num)->A)->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN MATCH_MP_TAC RING_HOMOMORPHISM_LAURENT_QTWIST THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN s
        ==> (f:(((1->num)->A)#((1->num)->A)->bool)->
               (((1->num)->A)#((1->num)->A)->bool)) y = y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:(((1->num)->A)#((1->num)->A)->bool)` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?w. y = laurent_qexpand k p w /\
          w IN ring_carrier(laurent_field (k:A ring))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM IN_IMAGE] THEN ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "f" THEN
    MATCH_MP_TAC LAURENT_QTWIST_QEXPAND_ROOT_OF_UNITY THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)) o
    (q:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) = q`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
       THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                 `modular_jq (k:A ring)`;
                 `f:(((1->num)->A)#((1->num)->A)->bool)->
                    (((1->num)->A)#((1->num)->A)->bool)`;
                 `q:(1->num)->(((1->num)->A)#((1->num)->A)->bool)`]
    POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0]);;

(* Over a subfield s with the constants and j(q^p), adjoining j has
   degree at most p + 1 (j is a root of Phi_p at the seed j(q^p)). *)
let EXTENSION_DEGREE_ADJOIN_JQ_QEXPAND_SEED_LE = prove
 (`!(k:A ring) p s.
        field k /\ prime p /\
        s subfield_of laurent_field k /\
        IMAGE (laurent_const k) (ring_carrier k) SUBSET s /\
        laurent_qexpand k p (modular_jq k) IN s
        ==> extension_degree
             (subfield_generated (laurent_field k) s,
              subfield_generated (laurent_field k)
               (modular_jq k INSERT s)) I <= p + 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:num` EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->int`
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `dedekind_psi p = p + 1`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ASM_SIMP_TAC[DEDEKIND_PSI_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `p + 1 <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!b. (c:num->num->int) (p + 1) b = if b = 0 then &1 else &0`
         THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field k) s) =
    (s:(((1->num)->A)#((1->num)->A)->bool)->bool) /\
    s SUBSET ring_carrier(laurent_field (k:A ring)) /\
    field(subfield_generated (laurent_field k) s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; FIELD_SUBFIELD_GENERATED;
                 SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k p (modular_jq k) IN ring_carrier(laurent_field (k:A
       ring))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated (laurent_field (k:A ring)) s,
                    laurent_field k) I /\
    ring_homomorphism(subfield_generated (laurent_field (k:A ring)) s,
                      laurent_field k) I`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; field_extension;
                  ring_monomorphism];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = (\v:1->num. ring_sum (laurent_field k) (0..m)
          (\b. ring_mul (laurent_field k)
                (laurent_const k (ring_of_int k ((c:num->num->int) (v one) b)))
                (ring_pow (laurent_field k)
                  (laurent_qexpand k p (modular_jq (k:A ring))) b)))` THEN
  SUBGOAL_THEN
   `(P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) IN
    ring_carrier(poly_ring (subfield_generated (laurent_field k) s) (:1))`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC LAURENT_ZPOLY2_SLICE_IN_SUBFIELD THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`;
                 `p + 1`; `laurent_qexpand k p (modular_jq (k:A ring))`]
    LAURENT_ZPOLY2_SLICE_MONIC_COEFF) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`;
                 `p + 1`; `laurent_qexpand k p (modular_jq (k:A ring))`]
    LAURENT_ZPOLY2_SLICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `coeff (p + 1) (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) =
    ring_1 (laurent_field (k:A ring))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_zpoly2 k c m (laurent_qexpand k p (modular_jq k)) (modular_jq k) =
    ring_0(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `p:num`; `1`]
      MODULAR_JQ_PHI_QEXPAND_SYM) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_1; MULT_CLAUSES; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (subfield_generated (laurent_field (k:A ring)) s,laurent_field
       k)
      I (\v:1. modular_jq k)
      (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) =
    ring_0(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; I_O_ID; GSYM poly_eval];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (subfield_generated (laurent_field (k:A ring)) s,
                    laurent_field k) I (modular_jq k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_over] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `(P:(1->num)->(((1->num)->A)#((1->num)->A)->bool))` THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `coeff (p + 1) (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) =
      ring_1 (laurent_field (k:A ring))` THEN
    POP_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[POLY_RING_CLAUSES; poly_0; COEFF_POLY_CONST; ADD_EQ_0;
                ARITH_EQ; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
    MP_TAC(ISPEC `laurent_field (k:A ring)` FIELD_NONTRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:(((1->num)->A)#((1->num)->A)->bool)->
                    (((1->num)->A)#((1->num)->A)->bool)`;
                 `subfield_generated (laurent_field (k:A ring)) s`;
                 `laurent_field (k:A ring)`; `modular_jq (k:A ring)`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `poly_deg (subfield_generated (laurent_field (k:A ring)) s)
      (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MINIMAL_POLYNOMIAL_DEG_LE THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `coeff (p + 1) (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) =
      ring_1 (laurent_field (k:A ring))` THEN
    POP_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[POLY_RING_CLAUSES; poly_0; COEFF_POLY_CONST; ADD_EQ_0;
                ARITH_EQ; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
    MP_TAC(ISPEC `laurent_field (k:A ring)` FIELD_NONTRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ASM_REWRITE_TAC[POLY_DEG_SUBFIELD_GENERATED]]);;

(* The degree of the full function field of level M p^(a+1) over the
   one of level M p^a is p + 1 for a = 0 and p for a > 0, given the
   previous step and, for a = 0, that j(q^p) is not in level M. *)
let RELFINRANK_FULLC_MUL_PRIME_POW = prove
 (`!(k:A ring) (z:A) M p a.
        field k /\ z IN ring_carrier k /\ ring_order k z = M * p EXP (a + 1) /\
        ~(M = 0) /\ prime p /\ ~(p divides M) /\
        (!b. a = b + 1
             ==> extension_degree
                  (x0_function_field_full k (M * p EXP b),
                   x0_function_field_full k (M * p EXP (b + 1))) I =
                 if b = 0 then p + 1 else p) /\
        (a = 0
         ==> ~(laurent_qexpand k p (modular_jq k) IN
               ring_carrier(x0_function_field_full k M)))
        ==> extension_degree
             (x0_function_field_full k (M * p EXP a),
              x0_function_field_full k (M * p EXP (a + 1))) I =
            if a = 0 then p + 1 else p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!n. ~(n = 0) ==> laurent_qexpand k n (modular_jq k) IN
                     ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. IMAGE (laurent_const k) (ring_carrier k) SUBSET
        ring_carrier(x0_function_field_full (k:A ring) n) /\
        ring_carrier(x0_function_field_full (k:A ring) n) SUBSET
        ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[x0_function_field_full; SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                  IN_UNION] THEN
      ASM_SIMP_TAC[LAURENT_CONST] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; DISJ1_TAC THEN ASM SET_TAC[]];
      REWRITE_TAC[x0_function_field_full] THEN
      ASM_SMT_TAC[SUBFIELD_SUBFIELD_GENERATED; SUBFIELD_OF_IMP_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n c. c IN ring_carrier k
          ==> laurent_const k c IN
              ring_carrier(x0_function_field_full (k:A ring) n)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_carrier(x0_function_field_full (k:A ring) n) subfield_of
        laurent_field k /\
        subfield_generated (laurent_field k)
         (ring_carrier(x0_function_field_full k n)) =
        x0_function_field_full k n /\
        modular_jq k IN ring_carrier(x0_function_field_full k n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x0_function_field_full] THEN
      ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
      REWRITE_TAC[x0_function_field_full;
                  SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
      MP_TAC(ISPECL [`k:A ring`; `n:num`; `1`] X0_FULL_QEXPAND_MODULAR_JQ) THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_1; DIVIDES_1; ARITH_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(laurent_field k,laurent_field k)
      (laurent_qexpand (k:A ring) p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_monomorphism] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `p:num`] LAURENT_QEXPAND_INJECTIVE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (IMAGE (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A
       ring) n))) subfield_of laurent_field (k:A ring) /\
        IMAGE (laurent_const k) (ring_carrier k) SUBSET (IMAGE
            (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A
            ring) n))) /\
        laurent_qexpand k p (modular_jq k) IN (IMAGE (laurent_qexpand k p)
            (ring_carrier(x0_function_field_full (k:A ring) n))) /\
        (IMAGE (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A
            ring) n))) SUBSET IMAGE (laurent_qexpand k p)
            (ring_carrier(laurent_field k)) /\
        (IMAGE (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A
            ring) n))) SUBSET ring_carrier(x0_function_field_full k (n * p)) /\
        ring_carrier(subfield_generated (laurent_field k) ((IMAGE
            (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A
            ring) n))))) = (IMAGE (laurent_qexpand k p)
            (ring_carrier(x0_function_field_full (k:A ring) n)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC(TAUT `p1 /\ (p1 ==> p2 /\ p3 /\ p4 /\ p5 /\ p6)
                       ==> p1 /\ p2 /\ p3 /\ p4 /\ p5 /\ p6`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_OF_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `laurent_field (k:A ring)` THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c0:A` THEN
      DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `laurent_const k (c0:A)` THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_QEXPAND_SUBSET];
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]];
    ALL_TAC] THEN
  ASM_CASES_TAC `a = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; EXP; EXP_1; MULT_CLAUSES]) THEN
    REWRITE_TAC[ADD_CLAUSES; EXP; EXP_1; MULT_CLAUSES] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `M:num`; `p:num`; `0`]
      X0_FULL_MUL_PRIME_POW_SUCC_GENERATED) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; EXP; EXP_1; MULT_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_pow k (z:A) M`; `p:num`;
                   `ring_carrier(x0_function_field_full (k:A ring) M)`]
      EXTENSION_DEGREE_ADJOIN_JQN_PRIME_PRIMITIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_POW] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `M:num`] RING_ORDER_POW) THEN
    ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT];
    ALL_TAC] THEN
  SUBGOAL_THEN `?b. a = b + 1` (X_CHOOSE_THEN `b:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `a - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EQ_ADD_RCANCEL; ARITH_RULE `~((b:num) + 1 = 0)`;
                              FORALL_UNWIND_THM1]) THEN
  REWRITE_TAC[ARITH_RULE `~((b:num) + 1 = 0)`] THEN
  MP_TAC(SPEC `p:num` EXISTS_MODULAR_POLYNOMIAL_DATA_EVAL_SYMM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->int`
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_pow k (z:A) p IN ring_carrier k /\
    ring_order k (ring_pow k z p) = (M * p EXP b) * p /\
    ring_pow k (z:A) (M * p EXP (b + 1)) IN ring_carrier k /\
    ring_order k (ring_pow k z (M * p EXP (b + 1))) = p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] RING_ORDER_POW) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `M * p EXP ((b + 1) + 1) = p * ((M * p EXP b) * p)`
       SUBST1_TAC THENL [REWRITE_TAC[EXP_ADD; EXP_1; MULT_AC]; ALL_TAC] THEN
      ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT];
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `M * p EXP (b + 1)`]
        RING_ORDER_POW) THEN
      ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
      SUBGOAL_THEN `M * p EXP ((b + 1) + 1) = (M * p EXP (b + 1)) * p`
       SUBST1_TAC THENL [REWRITE_TAC[EXP_ADD; EXP_1; MULT_AC]; ALL_TAC] THEN
      ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT; MULT_EQ_0;
                   EXP_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(M * p EXP b = 0) /\ ~(M * p EXP (b + 1) = 0) /\
    ~(p EXP b = 0) /\ ~(p EXP (b + 1) = 0) /\ ~(p EXP ((b + 1) + 1) = 0) /\
    M * p EXP b divides M * p EXP (b + 1) /\
    M * p EXP (b + 1) divides M * p EXP ((b + 1) + 1) /\
    p EXP b divides M * p EXP (b + 1) /\
    p EXP (b + 1) divides M * p EXP (b + 1)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
    REWRITE_TAC[divides] THEN REPEAT CONJ_TAC THEN
    FIRST [EXISTS_TAC `p:num` THEN REWRITE_TAC[EXP_ADD; EXP_1; MULT_AC] THEN
        NO_TAC;
           EXISTS_TAC `M * p:num` THEN REWRITE_TAC[EXP_ADD; EXP_1; MULT_AC]
               THEN NO_TAC;
           EXISTS_TAC `M:num` THEN REWRITE_TAC[EXP_ADD; EXP_1; MULT_AC] THEN
               NO_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((p:num) * p = 1) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MULT_EQ_1] THEN ASM_SMT_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_zpoly2 k c m (laurent_qexpand k (p) (modular_jq (k:A ring)))
       (laurent_qexpand k (p * p) (modular_jq (k:A ring))) =
       ring_0(laurent_field (k:A ring)) /\
    laurent_zpoly2 k c m (laurent_qexpand k (p) (modular_jq (k:A ring)))
        (modular_jq k) =
    ring_0(laurent_field (k:A ring)) /\
    laurent_zpoly2 k c m (laurent_qexpand k (p EXP (b + 1)) (modular_jq (k:A
        ring))) (laurent_qexpand k (p EXP b) (modular_jq (k:A ring))) =
    ring_0(laurent_field (k:A ring)) /\
    laurent_zpoly2 k c m (laurent_qexpand k (p EXP (b + 1)) (modular_jq (k:A
        ring))) (laurent_qexpand k (p EXP ((b + 1) + 1)) (modular_jq (k:A
        ring))) =
    ring_0(laurent_field (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_JQ_PHI_QEXPAND THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `p:num`; `1`]
        MODULAR_JQ_PHI_QEXPAND_SYM) THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_1; MULT_CLAUSES; ARITH_EQ];
      SUBGOAL_THEN `p EXP (b + 1) = p EXP b * p` SUBST1_TAC THENL
       [REWRITE_TAC[EXP_ADD; EXP_1]; ALL_TAC] THEN
      MATCH_MP_TAC MODULAR_JQ_PHI_QEXPAND_SYM THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `p EXP ((b + 1) + 1) = p EXP (b + 1) * p` SUBST1_TAC THENL
       [REWRITE_TAC[EXP_ADD; EXP_1]; ALL_TAC] THEN
      MATCH_MP_TAC MODULAR_JQ_PHI_QEXPAND THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(modular_jq k = laurent_qexpand k (p * p) (modular_jq (k:A ring))) /\
       ~(laurent_qexpand k (p EXP ((b + 1) + 1)) (modular_jq (k:A ring)) =
       laurent_qexpand k (p EXP b) (modular_jq (k:A ring)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THENL
     [MP_TAC(ISPECL [`k:A ring`; `(p:num) * p`; `1`; `ring_1 k:A`; `ring_1 k:A`]
        LAURENT_QTWIST_JQ_QEXPAND_INJ) THEN
      ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; LAURENT_QTWIST_1;
                   LAURENT_QEXPAND_1; ARITH_EQ; MULT_EQ_0];
      MP_TAC(ISPECL [`k:A ring`; `p EXP b`; `p EXP ((b + 1) + 1)`;
                     `ring_1 k:A`; `ring_1 k:A`]
        LAURENT_QTWIST_JQ_QEXPAND_INJ) THEN
      ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; LAURENT_QTWIST_1; EQ_EXP] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A
       ring) (M * p EXP b))) SUBSET ring_carrier(x0_function_field_full (k:A
       ring) (M * p EXP (b + 1))) /\
    IMAGE (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A
        ring) (M * p EXP (b + 1)))) SUBSET ring_carrier(x0_function_field_full
        (k:A ring) (M * p EXP ((b + 1) + 1))) /\
    IMAGE (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A
        ring) (M * p EXP b))) SUBSET IMAGE (laurent_qexpand k p)
        (ring_carrier(x0_function_field_full (k:A ring) (M * p EXP (b + 1)))) /\
    ring_carrier(x0_function_field_full (k:A ring) (M * p EXP (b + 1))) SUBSET
        ring_carrier(x0_function_field_full (k:A ring) (M * p EXP ((b + 1) +
        1)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `M * p EXP (b + 1) = (M * p EXP b) * p` SUBST1_TAC THENL
       [REWRITE_TAC[EXP_ADD; EXP_1; MULT_AC];
           ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_QEXPAND_SUBSET]];
      SUBGOAL_THEN `M * p EXP ((b + 1) + 1) = (M * p EXP (b + 1)) * p`
       SUBST1_TAC THENL
       [REWRITE_TAC[EXP_ADD; EXP_1; MULT_AC];
           ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_QEXPAND_SUBSET]];
      MATCH_MP_TAC IMAGE_SUBSET THEN
      ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_MONO];
      ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_MONO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree (subfield_generated (laurent_field (k:A ring)) (IMAGE
       (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A ring)
       (M * p EXP b)))), subfield_generated (laurent_field (k:A ring)) (IMAGE
       (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A ring)
       (M * p EXP (b + 1)))))) I = if b = 0 then p + 1 else p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                   `laurent_qexpand (k:A ring) p`;
                   `ring_carrier(x0_function_field_full (k:A ring) (M * p EXP
                       b))`; `ring_carrier(x0_function_field_full (k:A ring)
                       (M * p EXP (b + 1)))`]
      EXTENSION_DEGREE_SUBFIELD_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND;
                 X0_FUNCTION_FIELD_FULL_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree (subfield_generated (laurent_field (k:A ring)) (IMAGE
       (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A ring)
       (M * p EXP b)))), x0_function_field_full (k:A ring) (M * p EXP (b +
       1))) I <= if b = 0 then p + 1 else p`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `M * p EXP (b + 1) = (M * p EXP b) * p` SUBST1_TAC THENL
     [REWRITE_TAC[EXP_ADD; EXP_1; MULT_AC]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_pow k (z:A) p`; `M * p EXP b`; `p:num`]
      X0_FULL_MUL_PRIME_GENERATED_QEXPAND_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `b = 0` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC EXTENSION_DEGREE_ADJOIN_JQ_QEXPAND_SEED_LE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_qexpand k (p * p) (modular_jq (k:A ring)) IN IMAGE
        (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A ring)
        (M * p EXP b)))` ASSUME_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `laurent_qexpand k p (modular_jq (k:A ring))` THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND] THEN
      MATCH_MP_TAC X0_FULL_QEXPAND_MODULAR_JQ THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_LMUL THEN MATCH_MP_TAC DIVIDES_REXP THEN
      ASM_REWRITE_TAC[DIVIDES_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `c:num->num->int`; `m:num`;
                   `IMAGE (laurent_qexpand k p)
                       (ring_carrier(x0_function_field_full (k:A ring) (M * p
                       EXP b)))`; `laurent_qexpand k (p) (modular_jq (k:A
                       ring))`; `laurent_qexpand k (p * p) (modular_jq (k:A
                       ring))`; `modular_jq (k:A ring)`]
      EXTENSION_DEGREE_ADJOIN_OTHER_ROOT_LE) THEN
    ASM_SIMP_TAC[DEDEKIND_PSI_PRIME; ARITH_RULE `((p:num) + 1) - 1 = p`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p <= extension_degree (subfield_generated (laurent_field (k:A ring))
       (IMAGE (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A
       ring) (M * p EXP (b + 1))))), x0_function_field_full (k:A ring) (M * p
       EXP ((b + 1) + 1))) I`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `M * p EXP ((b + 1) + 1) = (M * p EXP (b + 1)) * p`
     SUBST1_TAC THENL [REWRITE_TAC[EXP_ADD; EXP_1; MULT_AC]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `M * p EXP (b + 1)`; `p:num`]
      X0_FULL_MUL_PRIME_GENERATED_QEXPAND_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXP_ADD; EXP_1; MULT_AC]; DISCH_THEN
         SUBST1_TAC] THEN
    MATCH_MP_TAC EXTENSION_DEGREE_QEXPAND_IMAGE_ADJOIN_JQ_GE THEN
    EXISTS_TAC `ring_pow k (z:A) (M * p EXP (b + 1))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree (x0_function_field_full (k:A ring) (M * p EXP (b + 1)),
       x0_function_field_full (k:A ring) (M * p EXP ((b + 1) + 1))) I <= p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `M:num`; `p:num`; `b + 1`]
      X0_FULL_MUL_PRIME_POW_SUCC_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `c:num->num->int`; `m:num`;
                   `ring_carrier(x0_function_field_full (k:A ring) (M * p EXP
                       (b + 1)))`; `laurent_qexpand k (p EXP (b + 1))
                       (modular_jq (k:A ring))`; `laurent_qexpand k (p EXP b)
                       (modular_jq (k:A ring))`; `laurent_qexpand k (p EXP ((b
                       + 1) + 1)) (modular_jq (k:A ring))`]
      EXTENSION_DEGREE_ADJOIN_OTHER_ROOT_LE) THEN
    ASM_SIMP_TAC[DEDEKIND_PSI_PRIME; ARITH_RULE `((p:num) + 1) - 1 = p`;
                 X0_FULL_QEXPAND_MODULAR_JQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree (subfield_generated (laurent_field (k:A ring)) (IMAGE
       (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A ring)
       (M * p EXP b)))), x0_function_field_full (k:A ring) (M * p EXP (b +
       1))) I * extension_degree (x0_function_field_full (k:A ring) (M * p EXP
       (b + 1)), x0_function_field_full (k:A ring) (M * p EXP ((b + 1) + 1)))
       I =
    (if b = 0 then p + 1 else p) * extension_degree (subfield_generated
        (laurent_field (k:A ring)) (IMAGE (laurent_qexpand k p)
        (ring_carrier(x0_function_field_full (k:A ring) (M * p EXP (b +
        1))))), x0_function_field_full (k:A ring) (M * p EXP ((b + 1) + 1))) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (k:A ring)`; `IMAGE (laurent_qexpand k p)
       (ring_carrier(x0_function_field_full (k:A ring) (M * p EXP b)))`;
       `IMAGE (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A
       ring) (M * p EXP (b + 1))))`;
                   `ring_carrier(x0_function_field_full (k:A ring) (M * p EXP
                       ((b + 1) + 1)))`] EXTENSION_DEGREE_SUBFIELD_TOWER) THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `IMAGE (laurent_qexpand k p)
        (ring_carrier(x0_function_field_full (k:A ring) (M * p EXP b)))`;
        `ring_carrier(x0_function_field_full (k:A ring) (M * p EXP (b + 1)))`;
                   `ring_carrier(x0_function_field_full (k:A ring) (M * p EXP
                       ((b + 1) + 1)))`] EXTENSION_DEGREE_SUBFIELD_TOWER) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((if b = 0 then p + 1 else p) = 0)` ASSUME_TAC THENL
   [COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!dv x1 y d:num. ~(dv = 0) /\ x1 <= dv /\ p <= y /\ d <= p /\
                    x1 * d = dv * y ==> d = p`
  MATCH_MP_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(dv:num) * p <= dv * d` MP_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(dv:num) * y` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[LE_MULT_LCANCEL];
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        ASM_REWRITE_TAC[LE_MULT_RCANCEL]];
      ASM_REWRITE_TAC[LE_MULT_LCANCEL]];
    MAP_EVERY EXISTS_TAC
     [`if b = 0 then p + 1 else p`;
      `extension_degree (subfield_generated (laurent_field (k:A ring)) (IMAGE
          (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A
          ring) (M * p EXP b)))), x0_function_field_full (k:A ring) (M * p EXP
          (b + 1))) I`;
      `extension_degree (subfield_generated (laurent_field (k:A ring)) (IMAGE
          (laurent_qexpand k p) (ring_carrier(x0_function_field_full (k:A
          ring) (M * p EXP (b + 1))))), x0_function_field_full (k:A ring) (M *
          p EXP ((b + 1) + 1))) I`] THEN
    ASM_REWRITE_TAC[]]);;

the_interface := modcurve_fullcdeg_saved_interface;;
