(* -------------------------------------------------------------------------- *)
(* The q-expansion of the minimal polynomial of j(q^M) over k(j) as the       *)
(* product over the coset slots.                                             *)
(* Main statement: MINPOLY_JQNMODC_MAP_EQ_PROD_SLOTS.                        *)
(* -------------------------------------------------------------------------- *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/matroids.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/completion.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/kahler.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/dedekind_extension.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/dimension.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "Library/floor.ml";;
needs "ANT/ufd.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/different.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/splitting_types.ml";;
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
needs "Library/group_cohomology.ml";;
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
needs "FLT/curveprolong.ml";;
needs "FLT/modcurve_cosetsep.ml";;
needs "FLT/modcurve_cosetconjc.ml";;
needs "FLT/modcurve_jqprimeadjoin.ml";;
needs "FLT/modcurve_phigenirred.ml";;
needs "FLT/modcurve_frickefullnz.ml";;

let modcurve_prodslots_saved_interface = !the_interface;;
prioritize_num();;

(* Over a field k with an element z of multiplicative order M, and under
   the degree hypotheses for the divisors d of M, the
   q -> q^M image of the minimal polynomial of j(q^M) over k(j) is the
   product over the primitive coset representatives (a,b,M/a) of
   X - j(z^(a b) q^(a a)) (laurent_cosetpoly; the double product over
   the divisors a of M and the b < M/a with gcd(gcd a b, M/a) = 1). The
   minimal polynomial is the monic Phi_M slice at j (degree psi(M)), its
   image is the slice at j(q^M), whose roots include every coset conjugate
   (MODULAR_POLYNOMIAL_DATA_FORALL_ISROOT_COSETCONJ_JQMODC_OF_COMPLEX). *)
let MINPOLY_JQNMODC_MAP_EQ_PROD_SLOTS = prove
 (`!(k:A ring) M z.
     field k /\ ~(M = 0) /\ z IN ring_carrier k /\ ring_order k z = M /\
     (!d. d divides M /\ ~(d = 0)
          ==> extension_degree
               (subfield_generated (laurent_field k)
                 (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
                subfield_generated (laurent_field k)
                 (laurent_qexpand k d (modular_jq k) INSERT
                  ring_carrier
                   (subfield_generated (laurent_field k)
                     (modular_jq k INSERT
                      IMAGE (laurent_const k) (ring_carrier k)))))
               I =
              dedekind_psi d /\
              x0_function_field k d = x0_function_field_full k d)
     ==> laurent_qexpand k M o
         minimal_polynomial
          (subfield_generated (laurent_field k)
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
           laurent_field k)
          I (laurent_qexpand k M (modular_jq k)) =
         laurent_cosetpoly k z M (modular_jq k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `M:num`) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `kj = subfield_generated (laurent_field (k:A ring))
          (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k))` THEN
  ABBREV_TAC `y = laurent_qexpand (k:A ring) M (modular_jq k)` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `M:num` EXISTS_MODULAR_POLYNOMIAL_DATA_PHI_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `modular_jq k IN ring_carrier(laurent_field(k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(y:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->num->int) (dedekind_psi M) 0 = &1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_psi M <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`dedekind_psi M`; `0`] (ASSUME
      `!a b. m < a \/ m < b ==> (c:num->num->int) a b = &0`)) THEN
    REWRITE_TAC[ASSUME `m < dedekind_psi M`;
                ASSUME `(c:num->num->int) (dedekind_psi M) 0 = &1`] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. m < a ==> (c:num->num->int) a b = &0` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(kj,laurent_field(k:A ring)) I` ASSUME_TAC THENL
   [EXPAND_TAC "kj" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 kj = ring_0 (laurent_field(k:A ring)) /\
    ring_1 kj = ring_1 (laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kj" THEN REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq k IN ring_carrier kj /\
    IMAGE (laurent_const k) (ring_carrier k) SUBSET
    ring_carrier(kj:(((1->num)->A)#((1->num)->A)->bool)ring)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k) SUBSET
      ring_carrier(laurent_field(k:A ring))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INSERT_SUBSET] THEN
      MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST (ASSUME `field(k:A ring)`))) THEN
      SIMP_TAC[ring_homomorphism];
      ALL_TAC] THEN
    EXPAND_TAC "kj" THEN REWRITE_TAC[GSYM INSERT_SUBSET] THEN
    REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `dedekind_psi M`;
                 `modular_jq (k:A ring)`] LAURENT_ZPOLY2_SLICE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `S = \v:1->num. ring_sum (laurent_field k) (0..m)
          (\b. ring_mul (laurent_field k)
                (laurent_const k (ring_of_int k ((c:num->num->int) (v one) b)))
                (ring_pow (laurent_field k) (modular_jq (k:A ring)) b))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (MP_TAC o SPEC `dedekind_psi M`) (LABEL_TAC "Se")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `dedekind_psi M`;
                 `modular_jq (k:A ring)`] LAURENT_ZPOLY2_SLICE_MONIC_COEFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `dedekind_psi M`;
                 `y:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ZPOLY2_SLICE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Sy = \v:1->num. ring_sum (laurent_field k) (0..m)
          (\b. ring_mul (laurent_field k)
                (laurent_const k (ring_of_int k ((c:num->num->int) (v one) b)))
                (ring_pow (laurent_field k)
                  (y:((1->num)->A)#((1->num)->A)->bool) b))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (MP_TAC o SPEC `dedekind_psi M`) (LABEL_TAC "Sye")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `dedekind_psi M`;
                 `y:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ZPOLY2_SLICE_MONIC_COEFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_deg (laurent_field(k:A ring))
             (S:(1->num)->((1->num)->A)#((1->num)->A)->bool) =
    dedekind_psi M /\
    poly_deg (laurent_field k)
             (Sy:(1->num)->((1->num)->A)#((1->num)->A)->bool) =
    dedekind_psi M`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC POLY_DEG_EQ_FROM_LE THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING_CLAUSES; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `M:num`; `1`]
    MODULAR_JQ_PHI_QEXPAND) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_1; MULT_CLAUSES; ARITH_EQ] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `modular_jq k INSERT IMAGE (laurent_const k)
                   (ring_carrier (k:A ring))`; `c:num->num->int`; `m:num`;
                 `modular_jq (k:A ring)`] LAURENT_ZPOLY2_SLICE_IN_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_extend (kj,laurent_field k) I (\v:1. y) S =
    ring_0 (laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kj:(((1->num)->A)#((1->num)->A)->bool)ring`;
                   `laurent_field(k:A ring)`;
                   `I:(((1->num)->A)#((1->num)->A)->bool)->
                      (((1->num)->A)#((1->num)->A)->bool)`;
                   `\v:1. (y:((1->num)->A)#((1->num)->A)->bool)`;
                   `S:(1->num)->((1->num)->A)#((1->num)->A)->bool`]
       POLY_EXTEND_EVALUATE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[I_O_ID; GSYM poly_eval] THEN
    USE_THEN "Se" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (kj,laurent_field k) I
      (y:((1->num)->A)#((1->num)->A)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_over] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `S:(1->num)->((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN
    DISCH_THEN(MP_TAC o AP_TERM `coeff (dedekind_psi M):
        ((1->num)->(((1->num)->A)#((1->num)->A)->bool))->
            (((1->num)->A)#((1->num)->A)->bool)`) THEN
    ASM_REWRITE_TAC[coeff; poly_0; poly_const; COND_ID] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg kj (minimal_polynomial (kj,laurent_field k) I
      (y:((1->num)->A)#((1->num)->A)->bool)) = dedekind_psi M`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:(((1->num)->A)#((1->num)->A)->bool)->
                      (((1->num)->A)#((1->num)->A)->bool)`;
                   `kj:(((1->num)->A)#((1->num)->A)->bool)ring`;
                   `laurent_field(k:A ring)`;
                   `y:((1->num)->A)#((1->num)->A)->bool`]
       SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IMAGE_I] THEN
    DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg kj (S:(1->num)->((1->num)->A)#((1->num)->A)->bool) =
                dedekind_psi M`
  ASSUME_TAC THENL
   [REWRITE_TAC[poly_deg] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM poly_deg] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `minimal_polynomial (kj,laurent_field k) I
      (y:((1->num)->A)#((1->num)->A)->bool) = S`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MINIMAL_POLYNOMIAL_UNIQUE_DEG THEN
    ASM_REWRITE_TAC[monic; LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `laurent_qexpand (k:A ring) M`;
                 `c:num->num->int`; `m:num`; `modular_jq (k:A ring)`]
    LAURENT_ZPOLY2_SLICE_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`M:num`; `c:num->num->int`; `m:num`]
    MODULAR_POLYNOMIAL_DATA_FORALL_ISROOT_COSETCONJ_JQMODC_OF_COMPLEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC
      MODULAR_POLYNOMIAL_DATA_EXISTS_PRIM_ROOT_ISROOT_COSETCONJ_COMPLEX THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`k:A ring`; `z:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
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
    SUBGOAL_THEN `~(z = ring_0 (k:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `M:num`] RING_ORDER_EQ_LEAST) THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COSETCONJ_TRIPLE; LAURENT_COEFF_COSETSUBST];
    ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_COSETPOLY_EQ_OF_ROOTS THEN
  ASM_SIMP_TAC[CARD_MODULAR_PRIMCOSETREPS; monic; MODULAR_JQ_COEFF_NEG1;
               FIELD_NONTRIVIAL] THEN
  MP_TAC(SPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `i:int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(&0 <= (i:int) + &1)` ASSUME_TAC THENL
   [UNDISCH_TAC `(i:int) < -- &1` THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

the_interface := modcurve_prodslots_saved_interface;;
