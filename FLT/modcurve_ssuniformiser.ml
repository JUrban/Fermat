(* ========================================================================== *)
(* A uniformiser at a supersingular place of X0(N) in characteristic q: for  *)
(* w a supersingular place of x0_function_field k N                          *)
(* (k algebraically closed of characteristic q, q not dividing N) there is    *)
(* t with Laurent coefficients fixed by c |-> c^q, lying in every affine      *)
(* place, of order 1 at w and at the arithmetic Frobenius image of w.         *)
(*                                                                            *)
(* Proof: K0 = the prime field (FROBENIUS_FIXED_FIELD), k0 = the algebraic   *)
(* closure of K0 in k; t0 is a uniformiser over K0 at the preimage place,    *)
(* orders are kept from K0 to k0 (algebraic constants) and from k0 to k      *)
(* (algebraically closed base), and t is the image of t0.                    *)
(* ========================================================================== *)

let modcurve_ssuniformiser_saved_interface = !the_interface;;

type_invention_error := false;;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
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
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/valuation_ring.ml";;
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
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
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
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/ecjinv.ml";;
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
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
prioritize_num();;
prioritize_real();;
prioritize_num();;
needs "FLT/curveholomorphy.ml";;
needs "FLT/curveconstext.ml";;
needs "FLT/curvebcplaces.ml";;
needs "FLT/curvebasechange.ml";;
needs "FLT/curvegalois.ml";;
prioritize_real();;
needs "FLT/modcurve_frobplaces.ml";;
type_invention_error := false;;
prioritize_complex();;
needs "FLT/modcurve_frobssplaces.ml";;
needs "FLT/mf_fldefs.ml";;
needs "FLT/modcurve_x0curveover.ml";;
needs "FLT/modcurve_jqnsep.ml";;
needs "FLT/modcurve_charpred.ml";;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A general uniformiser lemma: a separable curve over k(x) has, at a place  *)
(* containing x, an element integral over k[x] of order 1.                   *)
(* ------------------------------------------------------------------------- *)
let CURVE_EXISTS_INTEGRAL_ORD_EQ_ONE = prove
 (`!k l (h:A->B) x v.
        field_extension (k,l) h /\ transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        curve_place (k,l) h v /\ x IN v
        ==> ?t. t IN ring_carrier l /\
                integral_element
                 (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                 I t /\
                curve_ord l v t = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_INTEGRAL_CLOSURE_ADJOIN_DEDEKIND) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `cc = {y | integral_element
               (subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),
                l) I y}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `(cc:B->bool) subring_of l` ASSUME_TAC THENL
   [REWRITE_TAC[SYM(ASSUME
     `{y | integral_element (subring_generated l (x INSERT IMAGE (h:A->B)
            (ring_carrier k)),l) I y} = cc`)] THEN MATCH_MP_TAC
              INTEGRAL_CLOSURE_SUBRING THEN
    REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l (cc:B->bool)) = cc`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `(cc:B->bool) SUBSET v` ASSUME_TAC THENL
   [REWRITE_TAC[SYM(ASSUME
     `{y | integral_element (subring_generated l (x INSERT IMAGE (h:A->B)
            (ring_carrier k)),l) I y} = cc`)] THEN REWRITE_TAC[SUBSET;
              IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_INTEGRAL_ADJOIN THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) SUBSET cc` ASSUME_TAC THENL
   [REWRITE_TAC[SYM(ASSUME
     `{y | integral_element (subring_generated l (x INSERT IMAGE (h:A->B)
            (ring_carrier k)),l) I y} = cc`)] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subring_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`; `I:B->B`; `(h:A->B) a`] INTEGRAL_ELEMENT_IMAGE) THEN
    REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
    CONJ_TAC THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,subring_generated l cc) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated l v)
      {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
      `{y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`]
      CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subring_generated l (cc:B->bool)`; `l:B ring`; `h:A->B`;
    `I:B->B`; `v:B->bool`;
    `{y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`]
   CURVE_PLACE_DEDEKIND_CENTRE) THEN
  ASM_SIMP_TAC[I_O_ID; IMAGE_I; CURVE_PLACE_MAXIMAL_IDEAL] THEN
  ABBREV_TAC
   `pp = {a:B | a IN cc /\
                I a IN {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}}`
                  THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated l (cc:B->bool)`; `l:B ring`; `I:B->B`;
    `{pp:B->bool}`; `\P:B->bool. &1:int`]
   DEDEKIND_VALUATION_APPROXIMATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_SING; IN_SING] THEN
    ASM_SMT_TAC[field_of_fractions];
    ALL_TAC] THEN
  REWRITE_TAC[IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(z:B) IN cc` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l (cc:B->bool)`; `l:B ring`; `I:B->B`;
                   `z:B`] DEDEKIND_VALUATION_INTEGRAL) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `Q:B->bool = pp` THEN ASM_SIMP_TAC[INT_POS] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(z:B) IN cc` THEN REWRITE_TAC[SYM(ASSUME
     `{y | integral_element (subring_generated l (x INSERT IMAGE (h:A->B)
            (ring_carrier k)),l) I y} = cc`)] THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `v:B->bool`)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subring_generated l (cc:B->bool)`; `l:B ring`; `h:A->B`;
    `I:B->B`; `pp:B->bool`; `z:B`] CURVE_ORD_DEDEKIND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient map of a field extension K -> K' as a field extension of  *)
(* the function fields of X0(N); RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ *)
(* is a local copy of the local let of ARITH_FROB_C_SEMILINEAR.              *)
(* ------------------------------------------------------------------------- *)
let X0_FUNCTION_FIELD_COEFFMAP_EXTENSION =
  let RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ = prove
   (`!(f:A->B) r r' s.
          ring_homomorphism(r,subfield_generated r' s) f <=>
          ring_homomorphism(r,r') f /\
          IMAGE f (ring_carrier r) SUBSET
          ring_carrier(subfield_generated r' s)`,
    REPEAT GEN_TAC THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN]) in
  prove
 (`!(K:A ring) (K':B ring) i N.
        field_extension (K,K') i /\ ~(N = 0)
        ==> laurent_coeffmap (K,K') i (modular_jq K) = modular_jq K' /\
            laurent_coeffmap (K,K') i (laurent_qexpand K N (modular_jq K)) =
            laurent_qexpand K' N (modular_jq K') /\
            (!c. c IN ring_carrier K
                 ==> laurent_coeffmap (K,K') i (laurent_const K c) =
                     laurent_const K' (i c)) /\
            field_extension (x0_function_field K N,x0_function_field K' N)
              (laurent_coeffmap (K,K') i) /\
            subfield_generated (x0_function_field K' N)
              (IMAGE (laurent_const K') (ring_carrier K') UNION
               IMAGE (laurent_coeffmap (K,K') i)
                     (ring_carrier(x0_function_field K N))) =
            x0_function_field K' N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `ring_homomorphism(K,K') (i:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  ABBREV_TAC `f = laurent_coeffmap (K:A ring,K':B ring) i` THEN
  SUBGOAL_THEN `f(modular_jq (K:A ring)) = modular_jq (K':B ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN MATCH_MP_TAC MODULAR_JQ_COEFFMAP_INTEGRAL THEN
    EXISTS_TAC `ring_carrier(K:A ring)` THEN
    ASM_REWRITE_TAC[CARRIER_SUBRING_OF; SUBRING_GENERATED_RING_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f(laurent_qexpand K N (modular_jq (K:A ring))) =
    laurent_qexpand K' N (modular_jq (K':B ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN MATCH_MP_TAC MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL THEN
    EXISTS_TAC `ring_carrier(K:A ring)` THEN
    ASM_REWRITE_TAC[CARRIER_SUBRING_OF; SUBRING_GENERATED_RING_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier K
        ==> f(laurent_const K c) = laurent_const K' ((i:A->B) c)`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_monomorphism(laurent_field K,laurent_field K')
      (f:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->B)#((1->num)->B)->
        bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[ring_monomorphism] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP] THEN
    MP_TAC(ISPECL [`K:A ring`; `K':B ring`; `i:A->B`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `g = IMAGE (laurent_const K) (ring_carrier K) UNION
        {modular_jq (K:A ring), laurent_qexpand K N (modular_jq K)}` THEN
  ABBREV_TAC
   `g' = IMAGE (laurent_const K') (ring_carrier K') UNION
         {modular_jq (K':B ring), laurent_qexpand K' N (modular_jq K')}` THEN
  SUBGOAL_THEN `g SUBSET ring_carrier(laurent_field(K:A ring)) /\
                g' SUBSET ring_carrier(laurent_field(K':B ring))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["g"; "g'"] THEN
    REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[LAURENT_CONST; MODULAR_JQ; LAURENT_QEXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:(((1->num)->A)#((1->num)->A)->bool)->
             (((1->num)->B)#((1->num)->B)->bool))
          (g:(((1->num)->A)#((1->num)->A)->bool)->bool) SUBSET g'`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["g"; "g'"] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNION; IN_INSERT; IN_IMAGE;
                NOT_IN_EMPTY] THEN
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (K:A ring) IN ring_carrier(x0_function_field K N) /\
    laurent_qexpand K N (modular_jq K) IN ring_carrier(x0_function_field K N)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[MODULAR_JQ; LAURENT_QEXPAND] THEN EXPAND_TAC "g" THEN
    REWRITE_TAC[IN_UNION; IN_INSERT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field(K:A ring)`; `laurent_field(K':B ring)`;
                 `f:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->
                   B)#((1->num)->B)->bool)`;
                 `g:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE f (ring_carrier(x0_function_field (K:A ring) N)) SUBSET
    ring_carrier(x0_function_field (K':B ring) N)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[x0_function_field] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field (K:A ring) N) SUBSET
    ring_carrier(laurent_field K) /\
    ring_carrier(x0_function_field (K':B ring) N) SUBSET
    ring_carrier(laurent_field K')`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[field_extension] THEN
    ASM_SIMP_TAC[x0_function_field; FIELD_SUBFIELD_GENERATED; LAURENT_FIELD]
      THEN
    REWRITE_TAC[ring_monomorphism;
      RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
    REWRITE_TAC[GSYM x0_function_field] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `IMAGE f (ring_carrier(x0_function_field (K:A ring) N)) SUBSET
        ring_carrier(x0_function_field (K':B ring) N)` THEN
      REWRITE_TAC[x0_function_field] THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
      ASM_SMT_TAC[ring_monomorphism];
      REPEAT STRIP_TAC THEN
      UNDISCH_TAC
       `ring_monomorphism(laurent_field K,laurent_field K')
          (f:(((1->num)->A)#((1->num)->A)->bool)->
             (((1->num)->B)#((1->num)->B)->bool))` THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]];
    ALL_TAC] THEN
  ABBREV_TAC
   `tset = IMAGE (laurent_const K') (ring_carrier K') UNION
        IMAGE
          (f:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->B)#((1->num)->
            B)->bool))
              (ring_carrier(x0_function_field K N))` THEN
  SUBGOAL_THEN `tset SUBSET ring_carrier(x0_function_field (K':B ring) N)`
  ASSUME_TAC THENL
   [EXPAND_TAC "tset" THEN ASM_REWRITE_TAC[UNION_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; x0_function_field] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_CONST] THEN EXPAND_TAC "g'" THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[x0_function_field] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`laurent_field(K':B ring)`;
    `tset:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `g':(((1->num)->B)#((1->num)->B)->bool)->bool`]
   SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `tset SUBSET ring_carrier(x0_function_field (K':B ring) N)` THEN
    ASM_REWRITE_TAC[x0_function_field];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN
  ASM_SIMP_TAC[LAURENT_FIELD] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[x0_function_field]; ALL_TAC] THEN
  EXPAND_TAC "g'" THEN
  REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET; SUBSET;
              FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THEN TRY GEN_TAC THEN TRY DISCH_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
  ASM_SIMP_TAC[LAURENT_CONST; MODULAR_JQ; LAURENT_QEXPAND] THEN
  EXPAND_TAC "tset" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The arithmetic Frobenius as a ring automorphism of x0_function_field.     *)
(* ------------------------------------------------------------------------- *)
let ARITH_FROB_C_RING_AUTOMORPHISM = prove
 (`!(k:A ring) q N.
        perfect_field k /\ prime q /\ ring_char k = q /\ ~(N = 0)
        ==> ring_automorphism (x0_function_field k N)
              (FST(arith_frob_c k q N))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `q:num`; `N:num`] ARITH_FROB_C_SEMILINEAR) THEN
  ASM_SIMP_TAC[IN_CURVE_SEMILINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The preimage of a supersingular place under a coefficient map is a curve  *)
(* place (witness: the inverse of jq^(q^2) - jq).                            *)
(* ------------------------------------------------------------------------- *)
let SS_PLACES_COMAP_COEFFMAP_PLACE = prove
 (`!q N (k:A ring) (K:B ring) i w.
        prime q /\ ~(N = 0) /\ field k /\ ring_char k = q /\
        algebraically_closed_field k /\ field_extension (K,k) i /\
        w IN ss_places q N k
        ==> curve_place (K,x0_function_field K N) (laurent_const K)
              {y | y IN ring_carrier(x0_function_field K N) /\
                   laurent_coeffmap (K,k) i y IN w}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SS_PLACES; IN_ELIM_THM;
    IS_SUPERSINGULAR_PLACE; IS_AFFINE_GEOM_PLACE] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`K:B ring`; `k:A ring`; `i:B->A`; `N:num`]
    X0_FUNCTION_FIELD_COEFFMAP_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `field_extension (k,x0_function_field (k:A ring) N)
                  (laurent_const k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier K ==> (i:B->A) c IN ring_carrier k`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (x0_function_field (K:B ring) N) /\
    ring_homomorphism (x0_function_field K N,x0_function_field (k:A ring) N)
      (laurent_coeffmap (K,k) i)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `field_extension (x0_function_field (K:B ring) N,
                       x0_function_field (k:A ring) N)
                      (laurent_coeffmap (K,k) i)` THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const k (ring_0 k) = ring_0 (x0_function_field (k:A ring) N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    UNDISCH_TAC `field_extension (k,x0_function_field (k:A ring) N)
                   (laurent_const k)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (x0_function_field (k:A ring) N) (modular_jq k) (q EXP 2) IN w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (x0_function_field (k:A ring) N) w`;
                   `modular_jq (k:A ring)`; `q EXP 2`] RING_POW) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (x0_function_field (k:A ring) N)
      (ring_pow (x0_function_field k N) (modular_jq k) (q EXP 2))
      (modular_jq k) IN w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (x0_function_field (k:A ring) N) w`;
                   `ring_pow (x0_function_field (k:A ring) N) (modular_jq k)
                      (q EXP 2)`; `modular_jq (k:A ring)`] RING_SUB) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_SUB_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (x0_function_field (k:A ring) N)
      (ring_pow (x0_function_field k N) (modular_jq k) (q EXP 2))
      (modular_jq k) IN ring_carrier (x0_function_field k N)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_POW; MODULAR_JQ_IN_X0_FUNCTION_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub (x0_function_field (k:A ring) N)
       (ring_pow (x0_function_field k N) (modular_jq k) (q EXP 2))
       (modular_jq k) = ring_0 (x0_function_field k N))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW; MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN
    REWRITE_TAC[x0_function_field; RING_POW_SUBFIELD_GENERATED] THEN
    DISCH_THEN(MP_TAC o AP_TERM `laurent_ord (k:A ring)`) THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_ORD_MODULAR_JQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LAURENT_ORD_POW; MODULAR_JQ] THEN
    REWRITE_TAC[INT_ARITH `!x:int. x * -- &1 = -- &1 <=> x = &1`;
                INT_OF_NUM_EQ; EXP_EQ_1; ARITH_EQ] THEN
    ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (k,x0_function_field (k:A ring) N) (laurent_const k) w
      (ring_sub (x0_function_field k N)
         (ring_pow (x0_function_field k N) (modular_jq k) (q EXP 2))
         (modular_jq k)) = ring_0 k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                   `laurent_const (k:A ring)`;
                   `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
       CURVE_EVAL_RING_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
                 EC_SSJSET_POW_QSQ; RING_SUB_REFL; CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < curve_ord (x0_function_field (k:A ring) N) w
      (ring_sub (x0_function_field k N)
         (ring_pow (x0_function_field k N) (modular_jq k) (q EXP 2))
         (modular_jq k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                   `laurent_const (k:A ring)`;
                   `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                   `ring_sub (x0_function_field (k:A ring) N)
                      (ring_pow (x0_function_field k N) (modular_jq k)
                         (q EXP 2)) (modular_jq k)`; `ring_0 (k:A ring)`]
       CURVE_EVAL_EQ_CONST) THEN
    ASM_SIMP_TAC[RING_0; RING_SUB; RING_POW; MODULAR_JQ_IN_X0_FUNCTION_FIELD;
                 RING_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_inv (x0_function_field (k:A ring) N)
       (ring_sub (x0_function_field k N)
         (ring_pow (x0_function_field k N) (modular_jq k) (q EXP 2))
         (modular_jq k)) IN w)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                   `laurent_const (k:A ring)`;
                   `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                   `ring_sub (x0_function_field (k:A ring) N)
                      (ring_pow (x0_function_field k N) (modular_jq k)
                         (q EXP 2)) (modular_jq k)`]
       CURVE_ORD_INV) THEN
    MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                   `laurent_const (k:A ring)`;
                   `w:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                   `ring_inv (x0_function_field (k:A ring) N)
                     (ring_sub (x0_function_field k N)
                      (ring_pow (x0_function_field k N) (modular_jq k)
                         (q EXP 2)) (modular_jq k))`]
       CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_INV; RING_SUB; RING_POW;
                 MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN
    DISCH_THEN(K ALL_TAC) THEN
    UNDISCH_TAC
     `&0 < curve_ord (x0_function_field (k:A ring) N) w
        (ring_sub (x0_function_field k N)
           (ring_pow (x0_function_field k N) (modular_jq k) (q EXP 2))
           (modular_jq k))` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (x0_function_field (K:B ring) N)
      (ring_pow (x0_function_field K N) (modular_jq K) (q EXP 2))
      (modular_jq K) IN ring_carrier (x0_function_field K N)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_POW; MODULAR_JQ_IN_X0_FUNCTION_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (K,k) (i:B->A)
      (ring_sub (x0_function_field K N)
         (ring_pow (x0_function_field K N) (modular_jq K) (q EXP 2))
         (modular_jq K)) =
    ring_sub (x0_function_field k N)
      (ring_pow (x0_function_field k N) (modular_jq k) (q EXP 2))
      (modular_jq k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`x0_function_field (K:B ring) N`;
                   `x0_function_field (k:A ring) N`;
                   `laurent_coeffmap (K:B ring,k:A ring) i`]
       RING_HOMOMORPHISM_SUB) THEN
    MP_TAC(ISPECL [`x0_function_field (K:B ring) N`;
                   `x0_function_field (k:A ring) N`;
                   `laurent_coeffmap (K:B ring,k:A ring) i`]
       RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[RING_POW; MODULAR_JQ_IN_X0_FUNCTION_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_PLACE_PREIMAGE THEN
  EXISTS_TAC `x0_function_field (k:A ring) N` THEN
  EXISTS_TAC `modular_jq (K:B ring)` THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION; MODULAR_JQ_IN_X0_FUNCTION_FIELD;
               X0_FUNCTION_FIELD_FINITE_OVER_JQ] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `ring_inv (x0_function_field (K:B ring) N)
      (ring_sub (x0_function_field K N)
         (ring_pow (x0_function_field K N) (modular_jq K) (q EXP 2))
         (modular_jq K))` THEN
  MP_TAC(ISPECL [`x0_function_field (K:B ring) N`;
                 `x0_function_field (k:A ring) N`;
                 `laurent_coeffmap (K:B ring,k:A ring) i`]
     FIELD_HOMOMORPHISM_INV) THEN
  ASM_SIMP_TAC[RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* jq is transcendental over k inside x0_function_field k n.                 *)
(* ------------------------------------------------------------------------- *)
let X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL = prove
 (`!(k:A ring) n.
        field k
        ==> transcendental_over (k,x0_function_field k n) (laurent_const k)
                                (modular_jq k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field (k:A ring) n) subfield_of laurent_field k`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x0_function_field (k:A ring) n =
    subring_generated (laurent_field k) (ring_carrier(x0_function_field k n))`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `ring_carrier(x0_function_field (k:A ring) n) subfield_of
      laurent_field k` THEN
    REWRITE_TAC[subfield_of] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RINGS_EQ; CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED; x0_function_field; SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC TRANSCENDENTAL_OVER_SUBFIELD THEN
  ASM_SIMP_TAC[MODULAR_JQ_TRANSCENDENTAL] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[field_extension] THEN ASM_SIMP_TAC[LAURENT_FIELD] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[LAURENT_CONST; LAURENT_FIELD; TRIVIAL_RING_10;
                 FIELD_NONTRIVIAL];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_CONST; IN_UNION; FUN_IN_IMAGE];
    REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[MODULAR_JQ; IN_UNION; IN_INSERT]]);;

(* ------------------------------------------------------------------------- *)
(* Orders are kept by the coefficient map of an algebraic separable constant *)
(* extension.                                                                *)
(* ------------------------------------------------------------------------- *)
let X0_FUNCTION_FIELD_COEFFMAP_ORD_ALGEBRAIC = prove
 (`!(K:B ring) (K':A ring) i N V W.
        field_extension (K,K') i /\ algebraic_extension (K,K') i /\
        separable_extension (K,K') i /\ ~(N = 0) /\
        curve_place (K,x0_function_field K N) (laurent_const K) V /\
        curve_place (K',x0_function_field K' N) (laurent_const K') W /\
        {y | y IN ring_carrier(x0_function_field K N) /\
             laurent_coeffmap (K,K') i y IN W} = V
        ==> !f. f IN ring_carrier(x0_function_field K N)
                ==> curve_ord (x0_function_field K' N) W
                      (laurent_coeffmap (K,K') i f) =
                    curve_ord (x0_function_field K N) V f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`K:B ring`; `K':A ring`; `i:B->A`; `N:num`]
    X0_FUNCTION_FIELD_COEFFMAP_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (K,x0_function_field (K:B ring) N) (laurent_const K) /\
    field_extension (K',x0_function_field (K':A ring) N) (laurent_const K')`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier K'
        ==> algebraic_over (x0_function_field (K:B ring) N,
                            x0_function_field (K':A ring) N)
              (laurent_coeffmap (K,K') i) (laurent_const K' c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`laurent_const (K:B ring)`;
                   `laurent_coeffmap (K:B ring,K':A ring) i`; `K:B ring`;
                   `x0_function_field (K:B ring) N`;
                   `x0_function_field (K':A ring) N`;
                   `laurent_const (K':A ring) c`]
      ALGEBRAIC_OVER_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_EQ THEN
    EXISTS_TAC `laurent_const (K':A ring) o (i:B->A)` THEN
    ASM_SIMP_TAC[o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `K':A ring` THEN
      ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`i:B->A`; `laurent_const (K':A ring)`; `K:B ring`;
                   `K':A ring`; `x0_function_field (K':A ring) N`; `c:A`]
      ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
      ASM_SMT_TAC[field_extension];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[algebraic_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_coeffmap (K:B ring,K':A ring) i`;
                 `x0_function_field (K:B ring) N`;
                 `x0_function_field (K':A ring) N`;
                 `IMAGE (laurent_const K') (ring_carrier (K':A ring))`]
    FIELD_ALGEBRAIC_EXTENSION) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBRING_EQ_SUBFIELD_GENERATED) THEN
  ONCE_REWRITE_TAC[UNION_COMM] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`K:B ring`; `x0_function_field (K:B ring) N`; `K':A ring`;
    `x0_function_field (K':A ring) N`; `laurent_const (K:B ring)`;
    `laurent_const (K':A ring)`; `i:B->A`;
    `laurent_coeffmap (K:B ring,K':A ring) i`;
    `V:((((1->num)->B)#((1->num)->B)->bool)->bool)`;
    `W:((((1->num)->A)#((1->num)->A)->bool)->bool)`]
    CURVE_CONSTANT_EXTENSION_ORD) THEN
  ONCE_REWRITE_TAC[UNION_COMM] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Orders are kept by the coefficient map over an algebraically closed base. *)
(* ------------------------------------------------------------------------- *)
let X0_FUNCTION_FIELD_COEFFMAP_ORD_ALGCLOSED = prove
 (`!(K:B ring) (K':A ring) i N V W.
        field_extension (K,K') i /\ algebraically_closed_field K /\
        ~(N = 0) /\
        curve_place (K,x0_function_field K N) (laurent_const K) V /\
        curve_place (K',x0_function_field K' N) (laurent_const K') W /\
        {y | y IN ring_carrier(x0_function_field K N) /\
             laurent_coeffmap (K,K') i y IN W} = V
        ==> !f. f IN ring_carrier(x0_function_field K N)
                ==> curve_ord (x0_function_field K' N) W
                      (laurent_coeffmap (K,K') i f) =
                    curve_ord (x0_function_field K N) V f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`K:B ring`; `K':A ring`; `i:B->A`; `N:num`]
    X0_FUNCTION_FIELD_COEFFMAP_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`K:B ring`; `x0_function_field (K:B ring) N`; `K':A ring`;
    `x0_function_field (K':A ring) N`; `laurent_const (K:B ring)`;
    `laurent_const (K':A ring)`; `i:B->A`;
    `laurent_coeffmap (K:B ring,K':A ring) i`;
    `V:((((1->num)->B)#((1->num)->B)->bool)->bool)`]
    CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION;
                 X0_FUNCTION_FIELD_CURVE_OVER_PERFECT;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `modular_jq (K:B ring)`; EXISTS_TAC `modular_jq (K':A ring)`]
       THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL;
                 X0_FUNCTION_FIELD_FINITE_OVER_JQ];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `w':((((1->num)->A)#((1->num)->A)->bool)->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `W:((((1->num)->A)#((1->num)->A)->bool)->bool) = w'`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The main statement; the composition step is a local copy of               *)
(* LAURENT_COEFFMAP_COMPOSE (FLT/mf_ssdiamond.ml).                           *)
(* ------------------------------------------------------------------------- *)
let EXISTS_COEFF_POW_EQ_AND_ORD_EQ_ONE_OF_MEM_SS_PLACES = prove
 (`!q N (k:A ring) w.
        prime q /\ ~(N = 0) /\ ~(q divides N) /\ field k /\
        ring_char k = q /\ algebraically_closed_field k /\
        curve_place (k,x0_function_field k N) (laurent_const k) w /\
        w IN ss_places q N k
        ==> ?t. t IN ring_carrier(x0_function_field k N) /\
                (!n:int. ring_pow k (laurent_coeff k n t) q =
                         laurent_coeff k n t) /\
                (!u. curve_place (k,x0_function_field k N)
                       (laurent_const k) u /\
                     is_affine_geom_place k N u
                     ==> t IN u) /\
                curve_ord (x0_function_field k N) w t = &1 /\
                curve_ord (x0_function_field k N)
                  (IMAGE (FST(arith_frob_c k q N)) w) t = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[SS_PLACES; IN_ELIM_THM;
    IS_SUPERSINGULAR_PLACE; IS_AFFINE_GEOM_PLACE]) THEN
  STRIP_TAC THEN
  ABBREV_TAC `K0 = subfield_generated (k:A ring) {}` THEN
  ABBREV_TAC `k0 = subfield_generated (k:A ring)
                     {z | algebraic_over (K0,k) I z}` THEN
  SUBGOAL_THEN
   `field_extension (K0,k) (I:A->A) /\ field_extension (k0,k) (I:A->A) /\
    ring_char (K0:A ring) = q /\ ring_pow K0 = ring_pow (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["k0"; "K0"] THEN
    REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
                RING_CHAR_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier K0 ==> ring_pow (k:A ring) c q = c`
  ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN
    MP_TAC(ISPEC `k:A ring` FROBENIUS_FIXED_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (K0:A ring) /\ field (k0:A ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `perfect_field (K0:A ring)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[perfect_field] THEN DISJ2_TAC THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `x:A` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K0:A ring`; `K0:A ring`; `I:A->A`; `k:A ring`; `I:A->A`;
                 `k0:A ring`;
                 `subfield_generated (k:A ring)
                    (IMAGE I (ring_carrier K0) UNION
                     {z | algebraic_over (K0,k) ((I:A->A) o (I:A->A)) z})`]
    CURVE_BASE_CHANGE_CONSTANTS) THEN
  ASM_REWRITE_TAC[I_O_ID; FIELD_EXTENSION_REFL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `separable_extension (K0:A ring,k0) I` ASSUME_TAC THENL
   [MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (K0,k0) (I:A->A) /\ ring_homomorphism (k0,k) (I:A->A) /\
    ring_homomorphism (K0,k) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K0:A ring`; `k:A ring`; `I:A->A`; `N:num`]
    X0_FUNCTION_FIELD_COEFFMAP_EXTENSION) THEN
  MP_TAC(ISPECL [`k0:A ring`; `k:A ring`; `I:A->A`; `N:num`]
    X0_FUNCTION_FIELD_COEFFMAP_EXTENSION) THEN
  MP_TAC(ISPECL [`K0:A ring`; `k0:A ring`; `I:A->A`; `N:num`]
    X0_FUNCTION_FIELD_COEFFMAP_EXTENSION) THEN
  ASM_REWRITE_TAC[I_THM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (x0_function_field (K0:A ring) N,x0_function_field k N)
      (laurent_coeffmap (K0,k) I) /\
    ring_homomorphism (x0_function_field (K0:A ring) N,x0_function_field k0 N)
      (laurent_coeffmap (K0,k0) I)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC
   `W = {y | y IN ring_carrier(x0_function_field (k0:A ring) N) /\
             laurent_coeffmap (k0,k) I y IN w}` THEN
  ABBREV_TAC
   `V0 = {y | y IN ring_carrier(x0_function_field (K0:A ring) N) /\
              laurent_coeffmap (K0,k) I y IN w}` THEN
  SUBGOAL_THEN
   `curve_place (k0,x0_function_field (k0:A ring) N) (laurent_const k0) W /\
    curve_place (K0,x0_function_field (K0:A ring) N) (laurent_const K0) V0`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["W"; "V0"] THEN CONJ_TAC THEN
    MATCH_MP_TAC SS_PLACES_COMAP_COEFFMAP_PLACE THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(x0_function_field (K0:A ring) N)
        ==> laurent_coeffmap (K0,k0) I y IN
              ring_carrier(x0_function_field k0 N) /\
            laurent_coeffmap (k0,k) I (laurent_coeffmap (K0,k0) I y) =
            laurent_coeffmap (K0,k) I y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `y IN ring_carrier(laurent_field (K0:A ring))` ASSUME_TAC
    THENL
     [UNDISCH_TAC `y IN ring_carrier(x0_function_field (K0:A ring) N)` THEN
      REWRITE_TAC[x0_function_field] THEN
      MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_coeffmap (k0,k) I (laurent_coeffmap (K0,k0) I y) =
      laurent_coeffmap (K0,k) ((I:A->A) o (I:A->A)) y`
    (fun th -> REWRITE_TAC[th; I_O_ID]) THEN
    ONCE_REWRITE_TAC[laurent_coeffmap] THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    MP_TAC(ISPECL [`K0:A ring`; `k0:A ring`; `I:A->A`;
                   `y:((1->num)->A)#((1->num)->A)->bool`] LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[laurent_coeffmap; o_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier(x0_function_field (K0:A ring) N) /\
         laurent_coeffmap (K0,k0) I y IN W} = V0`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["V0"; "W"] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_CASES_TAC `y IN ring_carrier(x0_function_field (K0:A ring) N)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated (x0_function_field (K0:A ring) N)
       (modular_jq K0 INSERT IMAGE (laurent_const K0) (ring_carrier K0)),
      x0_function_field K0 N) I /\
    separable_extension
     (subfield_generated (x0_function_field (K0:A ring) N)
       (modular_jq K0 INSERT IMAGE (laurent_const K0) (ring_carrier K0)),
      x0_function_field K0 N) I`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC X0_FUNCTION_FIELD_FINITE_SEPARABLE_OVER_JQ THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULAR_JQN_SEPARABLE_OF_RING_OF_NUM_NONZERO THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K0:A ring`; `x0_function_field (K0:A ring) N`;
                 `laurent_const (K0:A ring)`; `modular_jq (K0:A ring)`;
                 `V0:((((1->num)->A)#((1->num)->A)->bool)->bool)`]
    CURVE_EXISTS_INTEGRAL_ORD_EQ_ONE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION;
                 X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL] THEN
    MAP_EVERY EXPAND_TAC ["V0"; "W"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:((1->num)->A)#((1->num)->A)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `curve_ord (x0_function_field (k0:A ring) N) W
      (laurent_coeffmap (K0,k0) I t0) = &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K0:A ring`; `k0:A ring`; `I:A->A`; `N:num`;
                   `V0:((((1->num)->A)#((1->num)->A)->bool)->bool)`;
                   `W:((((1->num)->A)#((1->num)->A)->bool)->bool)`]
      X0_FUNCTION_FIELD_COEFFMAP_ORD_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `t0:((1->num)->A)#((1->num)->A)->bool`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord (x0_function_field (k:A ring) N) w
      (laurent_coeffmap (K0,k) I t0) = &1`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `laurent_coeffmap (K0,k) I t0 =
      laurent_coeffmap (k0,k) I (laurent_coeffmap (K0,k0) I
        (t0:((1->num)->A)#((1->num)->A)->bool))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k0:A ring`; `k:A ring`; `I:A->A`; `N:num`;
                   `W:((((1->num)->A)#((1->num)->A)->bool)->bool)`;
                   `w:((((1->num)->A)#((1->num)->A)->bool)->bool)`]
      X0_FUNCTION_FIELD_COEFFMAP_ORD_ALGCLOSED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
      `laurent_coeffmap (K0,k0) I (t0:((1->num)->A)#((1->num)->A)->bool)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `t0 IN ring_carrier(laurent_field (K0:A ring)) /\
    laurent_coeffmap (K0,k) I t0 IN ring_carrier(x0_function_field k N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `t0 IN ring_carrier(x0_function_field (K0:A ring) N)` THEN
      REWRITE_TAC[x0_function_field] THEN
      MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (K0,k) I t0 IN ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `laurent_coeffmap (K0,k) I t0 IN
      ring_carrier(x0_function_field (k:A ring) N)` THEN
    REWRITE_TAC[x0_function_field] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n:int. ring_pow (k:A ring)
              (laurent_coeff k n (laurent_coeffmap (K0,k) I t0)) q =
            laurent_coeff k n
              (laurent_coeffmap (K0,k) I
                (t0:((1->num)->A)#((1->num)->A)->bool))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:int` THEN
    MP_TAC(ISPECL [`K0:A ring`; `k:A ring`; `I:A->A`;
                   `t0:((1->num)->A)#((1->num)->A)->bool`] LAURENT_COEFFMAP)
                     THEN
    ASM_SIMP_TAC[I_THM; LAURENT_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  EXISTS_TAC `laurent_coeffmap (K0,k) I (t0:((1->num)->A)#((1->num)->A)->bool)`
    THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:((((1->num)->A)#((1->num)->A)->bool)->bool)` THEN
    REWRITE_TAC[IS_AFFINE_GEOM_PLACE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`laurent_coeffmap (K0:A ring,k) I`; `x0_function_field (K0:A ring) N`;
      `x0_function_field (k:A ring) N`;
      `u:((((1->num)->A)#((1->num)->A)->bool)->bool)`;
      `{y | y IN u /\ (y = ring_0 (x0_function_field (k:A ring) N) \/
                       ~(ring_inv (x0_function_field k N) y IN u))}`]
      VALUATION_SUBRING_PREIMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[CURVE_PLACE_IMP];
        MP_TAC(ISPECL
         [`k:A ring`; `x0_function_field (k:A ring) N`;
          `laurent_const (k:A ring)`;
          `u:((((1->num)->A)#((1->num)->A)->bool)->bool)`;
          `{y | y IN u /\ (y = ring_0 (x0_function_field (k:A ring) N) \/
                           ~(ring_inv (x0_function_field k N) y IN u))}`]
         CURVE_PLACE_MAXIMAL_IDEAL) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN
     `t0 IN {y | y IN ring_carrier(x0_function_field (K0:A ring) N) /\
                 laurent_coeffmap (K0,k) I y IN u}`
    MP_TAC THENL
     [MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_IN THEN
      MAP_EVERY EXISTS_TAC
       [`x0_function_field (K0:A ring) N`;
        `modular_jq (K0:A ring) INSERT
         IMAGE (laurent_const K0) (ring_carrier K0)`] THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; I_THM]; ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[X0_FUNCTION_FIELD_EXTENSION; field_extension;
                      RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                      RING_HOMOMORPHISM_IN_CARRIER];
        ASM_SIMP_TAC[] THEN ASM_SMT_TAC[CURVE_PLACE_IMP]];
      SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FST(arith_frob_c (k:A ring) q N) (laurent_coeffmap (K0,k) I t0) =
    laurent_coeffmap (K0,k) I (t0:((1->num)->A)#((1->num)->A)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[arith_frob_c] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `k:A ring` THEN
    SUBGOAL_THEN `ring_homomorphism (k,k) (\c:A. ring_pow k c q)`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
      ASM_REWRITE_TAC[ring_endomorphism];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `\c:A. ring_pow k c q`;
                   `laurent_coeffmap (K0:A ring,k) I t0`] LAURENT_COEFFMAP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_const (k:A ring)`; `FST(arith_frob_c (k:A ring) q N)`;
                 `w:((((1->num)->A)#((1->num)->A)->bool)->bool)`;
                 `laurent_coeffmap (K0:A ring,k) I t0`] CURVE_ORD_IMAGE) THEN
  ASM_SIMP_TAC[ARITH_FROB_C_RING_AUTOMORPHISM;
               ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]);;

the_interface := modcurve_ssuniformiser_saved_interface;;
