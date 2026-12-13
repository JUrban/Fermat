(* ========================================================================= *)
(* The level-M modular polynomial over k((q)) at j(q^M) and the coset        *)
(* polynomial. For modular polynomial data c, m of level M and z in k of     *)
(* order M, the slice of the data at j(q^M) equals the product of X minus    *)
(* the coset conjugates of j over the primitive coset representatives t,     *)
(* splits, is separable over k(j(q^M)), and has exactly these roots; hence   *)
(* for every M nonzero in k the data are separable over                      *)
(* k(X). The main statements:                                                *)
(* MODULAR_POLYNOMIAL_DATA_MAP_ADJOIN_JQNMODC_EQ_COSETPOLY and               *)
(* MODULAR_POLYNOMIAL_DATA_RATFUNC_SEPARABLE_OF_NATCAST_NONZERO.             *)
(* ========================================================================= *)

let modcurve_cosetslice_saved_interface = !the_interface;;

prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
needs "Library/products.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "ANT/algmisc.ml";;
needs "Library/matroids.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/hensel.ml";;
needs "Library/ring_groups.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "Library/floor.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/numfield.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/ramification.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/different.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/power_basis.ml";;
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
needs "ANT/cyclotomic_subfield_split.ml";;
needs "Library/jacobi.ml";;
needs "ANT/cyclotomic_subfields.ml";;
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
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/sqrt.ml";;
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
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ectateseries.ml";;
needs "100/perfect.ml";;
needs "Algebra/hopf.ml";;
needs "FLT/laurentpowserresidue.ml";;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_cosetconjtransfer.ml";;
type_invention_error := false;;
needs "FLT/modcurve_cosetconjc.ml";;
type_invention_error := false;;
needs "FLT/modcurve_cosetsep.ml";;
needs "FLT/modcurve_jqnsep.ml";;
needs "FLT/modcurve_ratfuncsep.ml";;
needs "FLT/modcurve_phikronecker.ml";;
needs "FLT/curvebcalgclosed.ml";;
needs "FLT/modcurve_jfibres.ml";;
prioritize_num();;
type_invention_error := false;;
needs "FLT/polyrange.ml";;
needs "FLT/modcurve_jqprimeadjoin.ml";;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_frickefullnz.ml";;
type_invention_error := true;;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* MODULAR_POLYNOMIAL_DATA_MAP_ADJOIN_JQNMODC_EQ_COSETPOLY. For modular      *)
(* polynomial data c, m of level M and z in k of order M, the slice of the   *)
(* data at j(q^M) is the coset polynomial, which splits; the slice lies      *)
(* in the polynomials over k(j(q^M)) and is separable there; and its         *)
(* roots in k((q)) are exactly the coset conjugates of j.                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_POLYNOMIAL_DATA_MAP_ADJOIN_JQNMODC_EQ_COSETPOLY = prove
 (`!(k:A ring) M (c:num->num->int) m z.
     field k /\ ~(M = 0) /\ z IN ring_carrier k /\ ring_order k z = M /\
     (!a b. m < a \/ m < b ==> c a b = &0) /\
     (!b. c (dedekind_psi M) b = if b = 0 then &1 else &0) /\
     (!a b. dedekind_psi M < a ==> c a b = &0) /\
     laurent_zpoly2 rational_field c m (modular_jq rational_field)
      (laurent_qexpand rational_field M (modular_jq rational_field)) =
     ring_0 (laurent_field rational_field)
     ==> (\v:1->num. ring_sum (laurent_field k) (0..m)
            (\b. ring_mul (laurent_field k)
                  (laurent_const k (ring_of_int k (c (v one) b)))
                  (ring_pow (laurent_field k)
                     (laurent_qexpand k M (modular_jq k)) b))) =
         laurent_cosetpoly k z M (modular_jq k) /\
         poly_splits (laurent_field k) (laurent_cosetpoly k z M (modular_jq
             k)) /\
         (\v:1->num. ring_sum (laurent_field k) (0..m)
            (\b. ring_mul (laurent_field k)
                  (laurent_const k (ring_of_int k (c (v one) b)))
                  (ring_pow (laurent_field k)
                     (laurent_qexpand k M (modular_jq k)) b))) IN
         ring_carrier(poly_ring (subfield_generated (laurent_field k)
            (laurent_qexpand k M (modular_jq k) INSERT
             IMAGE (laurent_const k) (ring_carrier k))) (:1)) /\
         poly_separable (subfield_generated (laurent_field k)
            (laurent_qexpand k M (modular_jq k) INSERT
             IMAGE (laurent_const k) (ring_carrier k)))
          (\v:1->num. ring_sum (laurent_field k) (0..m)
            (\b. ring_mul (laurent_field k)
                  (laurent_const k (ring_of_int k (c (v one) b)))
                  (ring_pow (laurent_field k)
                     (laurent_qexpand k M (modular_jq k)) b))) /\
         {y | y IN ring_carrier(laurent_field k) /\
              poly_eval (laurent_field k) (laurent_cosetpoly k z M (modular_jq
                  k)) y =
              ring_0 (laurent_field k)} =
         IMAGE (laurent_cosetconj k z (modular_jq k)) (modular_primcosetreps
             M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_psi M <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:num->num->int) (dedekind_psi M) 0 = &1` ASSUME_TAC
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[INT_ARITH `~(&1:int = &0)`];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `laurent_const (k:A ring) (ring_0 k) = ring_0 (laurent_field k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_SIMP_TAC[LAURENT_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeff k (-- &1:int) (modular_jq k) = ring_1 (k:A ring) /\
    !i:int. i < -- &1 ==> laurent_coeff k i (modular_jq k) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[INT_ARITH `-- &1 + &1 = (&0:int)`; INT_LE_REFL;
                NUM_OF_INT_OF_NUM; MODULAR_JNUM_0; RING_OF_INT_1] THEN
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(&0 <= (i:int) + &1)` ASSUME_TAC THENL
     [UNDISCH_TAC `(i:int) < -- &1` THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `modular_jq (k:A ring)`]
    LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `dedekind_psi M`;
                 `laurent_qexpand k M (modular_jq (k:A ring))`]
                     LAURENT_ZPOLY2_SLICE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P = \v:1->num. ring_sum (laurent_field k) (0..m)
          (\b. ring_mul (laurent_field k)
                (laurent_const k (ring_of_int k ((c:num->num->int) (v one) b)))
                (ring_pow (laurent_field k) (laurent_qexpand k M (modular_jq
                    (k:A ring))) b))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (MP_TAC o SPEC `dedekind_psi M`) ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `dedekind_psi M`;
                 `laurent_qexpand k M (modular_jq (k:A ring))`]
                     LAURENT_ZPOLY2_SLICE_MONIC_COEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `poly_deg (laurent_field k)
      (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) = dedekind_psi M`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_DEG_EQ_FROM_LE THEN
    ASM_REWRITE_TAC[GSYM POLY_RING_CLAUSES] THEN
    ASM_SIMP_TAC[LAURENT_FIELD; FIELD_NONTRIVIAL] THEN
    UNDISCH_TAC
     `(P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) IN
         ring_carrier(poly_ring (laurent_field k) (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `M:num`] RING_ORDER_EQ_LEAST) THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN modular_primcosetreps M
        ==> laurent_cosetconj k z (modular_jq k) t IN
            ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `d:num`] THEN
    ASM_SIMP_TAC[IN_MODULAR_PRIMCOSETREPS] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(a = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[MULT_CLAUSES]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COSETCONJ_TRIPLE; LAURENT_COEFF_COSETSUBST];
    ALL_TAC] THEN
  SUBGOAL_THEN `monic (laurent_field k)
      (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool))` ASSUME_TAC THENL
   [REWRITE_TAC[monic; ASSUME
     `poly_deg (laurent_field k)
         (P:(1->num)->(((1->num)->A)#((1->num)->A)->bool)) = dedekind_psi M`]
             THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `c:num->num->int`; `m:num`]
    MODULAR_POLYNOMIAL_DATA_FORALL_ISROOT_COSETCONJ_JQMODC_OF_COMPLEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC
      MODULAR_POLYNOMIAL_DATA_EXISTS_PRIM_ROOT_ISROOT_COSETCONJ_COMPLEX THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPECL [`k:A ring`; `z:A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `P = laurent_cosetpoly k z M (modular_jq (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LAURENT_COSETPOLY_EQ_OF_ROOTS THEN
    ASM_SIMP_TAC[CARD_MODULAR_PRIMCOSETREPS; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k M (modular_jq (k:A ring)) IN
       ring_carrier(subfield_generated (laurent_field (k:A ring))
          (laurent_qexpand k M (modular_jq k) INSERT
           IMAGE (laurent_const k) (ring_carrier k))) /\
    (!n. laurent_const k (ring_of_int k n) IN ring_carrier(subfield_generated
        (laurent_field (k:A ring))
          (laurent_qexpand k M (modular_jq k) INSERT
           IMAGE (laurent_const k) (ring_carrier k))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN TRY GEN_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_SIMP_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_INSERT;
                 IN_IMAGE; LAURENT_CONST] THEN
    MESON_TAC[RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (\a. ring_sum (laurent_field k) (0..m)
          (\b. ring_mul (laurent_field k)
                (laurent_const k (ring_of_int k ((c:num->num->int) a b)))
                (ring_pow (laurent_field k) (laurent_qexpand k M (modular_jq
                    (k:A ring))) b))) a IN
        ring_carrier(subfield_generated (laurent_field (k:A ring))
          (laurent_qexpand k M (modular_jq k) INSERT
           IMAGE (laurent_const k) (ring_carrier k)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_SUM THEN
    REWRITE_TAC[SUBRING_SUBFIELD_GENERATED] THEN
    X_GEN_TAC `b:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[SUBRING_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN
    ASM_REWRITE_TAC[SUBRING_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`subfield_generated (laurent_field (k:A ring))
          (laurent_qexpand k M (modular_jq k) INSERT
           IMAGE (laurent_const k) (ring_carrier k))`;
    `\a. ring_sum (laurent_field k) (0..m)
          (\b. ring_mul (laurent_field k)
                (laurent_const k (ring_of_int k ((c:num->num->int) a b)))
                (ring_pow (laurent_field k) (laurent_qexpand k M (modular_jq
                    (k:A ring))) b))`;
    `dedekind_psi M`] POLY_RING_OF_COEFFS)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [RULE_ASSUM_TAC BETA_RULE THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
    REWRITE_TAC[SUBFIELD_GENERATED] THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; RING_MUL_LZERO; RING_POW];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LAURENT_COSETPOLY] THEN MATCH_MP_TAC POLY_SPLITS_PRODUCT THEN
    REWRITE_TAC[FINITE_MODULAR_PRIMCOSETREPS] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC POLY_SPLITS_X_MINUS_A THEN ASM_SIMP_TAC[];
    UNDISCH_TAC `P = laurent_cosetpoly k z M (modular_jq (k:A ring))` THEN
    DISCH_THEN(fun th -> SUBST1_TAC(SYM th) THEN ASSUME_TAC th) THEN
    MATCH_MP_TAC(ISPECL [`subfield_generated (laurent_field (k:A ring))
          (laurent_qexpand k M (modular_jq k) INSERT
           IMAGE (laurent_const k) (ring_carrier k))`; `laurent_field (k:A
               ring)`;
                         `I:(((1->num)->A)#((1->num)->A)->bool) ->
                             (((1->num)->A)#((1->num)->A)->bool)`]
        POLY_SEPARABLE_FROM_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD; I_O_ID] THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC LAURENT_COSETPOLY_SEPARABLE THEN
        ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN NO_TAC) THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`;
                   `laurent_qexpand k M (modular_jq (k:A ring)) INSERT
                    IMAGE (laurent_const k) (ring_carrier k)`]
      FIELD_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[field_extension] THEN MESON_TAC[];
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `y:(((1->num)->A)#((1->num)->A)->bool)` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN
       `laurent_zpoly2 k c m (laurent_qexpand k M (modular_jq (k:A ring)))
           (y:(((1->num)->A)#((1->num)->A)->bool)) =
        ring_0 (laurent_field k)`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `poly_eval (laurent_field k) (laurent_cosetpoly k z M (modular_jq
             (k:A ring)))
            (y:(((1->num)->A)#((1->num)->A)->bool)) = ring_0 (laurent_field
                k)` THEN
        UNDISCH_TAC `P = laurent_cosetpoly k z M (modular_jq (k:A ring))` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `M:num`; `c:num->num->int`; `m:num`; `z:A`;
                     `I:(((1->num)->A)#((1->num)->A)->bool) ->
                         (((1->num)->A)#((1->num)->A)->bool)`;
                             `y:(((1->num)->A)#((1->num)->A)->bool)`]
        MODULAR_POLYNOMIAL_DATA_ROOT_COSETCONJ) THEN
      ASM_REWRITE_TAC[I_THM; RING_HOMOMORPHISM_I] THEN MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `t:num#num#num` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `P = laurent_cosetpoly k z M (modular_jq (k:A ring))` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* MODULAR_POLYNOMIAL_DATA_RATFUNC_SEPARABLE_OF_NATCAST_NONZERO. For modular *)
(* polynomial data c, m of level N and a field k with N                      *)
(* nonzero in k, the data are separable as a polynomial over k(X): over      *)
(* an extension l with an element of order N the slice at the                *)
(* transcendental j(q^N) is the separable coset polynomial.                  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_POLYNOMIAL_DATA_RATFUNC_SEPARABLE_OF_NATCAST_NONZERO = prove
 (`!(k:A ring) N (c:num->num->int) m.
     field k /\ ~(ring_of_num k N = ring_0 k) /\
     (!a b. m < a \/ m < b ==> c a b = &0) /\
     (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
     (!a b. dedekind_psi N < a ==> c a b = &0) /\
     laurent_zpoly2 rational_field c m (modular_jq rational_field)
      (laurent_qexpand rational_field N (modular_jq rational_field)) =
     ring_0 (laurent_field rational_field)
     ==> poly_separable (fraction_ring(poly_ring k (:1)))
          (\v:1->num. ring_fractionate (poly_ring k (:1))
                       {y | ring_regular (poly_ring k (:1)) y}
                       (\w:1->num. ring_of_int k (c (v one) (w one))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_of_num (k:A ring) 0 = ring_0 k)` THEN
    REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char (k:A ring) divides N)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_char(k:A ring)`] RING_CHAR_UNIQUE) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] FIELD_EXTENSION_ROOT_OF_UNITY_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l:(A#num)ring`; `h:A->A#num`; `z:A#num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field (l:(A#num)ring) /\ ring_homomorphism(k,l) (h:A->A#num)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (l,laurent_field l) (laurent_const (l:(A#num)ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[field_extension] THEN ASM_SIMP_TAC[LAURENT_FIELD] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[LAURENT_CONST; LAURENT_FIELD; TRIVIAL_RING_10;
                 FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `laurent_field (l:(A#num)ring)`;
                 `laurent_const (l:(A#num)ring) o (h:A->A#num)`;
                 `laurent_qexpand l N (modular_jq (l:(A#num)ring))`;
                 `\a b. ring_of_int (k:A ring) ((c:num->num->int) a b)`;
                 `m:num`] RATFUNC_SEPARABLE_OF_SLICE_SEPARABLE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_OF_INT] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN
    EXISTS_TAC `l:(A#num)ring` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TRANSCENDENTAL_OVER_FIELD_EXTENSION_COMPOSE THEN
    EXISTS_TAC `l:(A#num)ring` THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_MODULAR_JQ_TRANSCENDENTAL_FIELD];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0];
    REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:(A#num)ring`; `h:A->A#num`]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`l:(A#num)ring`; `N:num`; `c:num->num->int`; `m:num`;
                   `z:A#num`]
      MODULAR_POLYNOMIAL_DATA_MAP_ADJOIN_JQNMODC_EQ_COSETPOLY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT1(SPEC_ALL I_O_ID))] THEN
    MATCH_MP_TAC POLY_SEPARABLE_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `subfield_generated (laurent_field (l:(A#num)ring))
        (laurent_qexpand l N (modular_jq l) INSERT
         IMAGE (laurent_const l) (ring_carrier l))` THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD; X0F_HOM]]);;

prioritize_real();;

the_interface := modcurve_cosetslice_saved_interface;;
