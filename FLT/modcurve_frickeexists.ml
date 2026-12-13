(* ========================================================================= *)
(* A Fricke automorphism of the function field Q(j, j(q^N)) of X_0(N)        *)
(* from modular polynomial data. As in modcurve_phi.ml and                   *)
(* modcurve_mazurff.ml: the function field is x0_function_field              *)
(* rational_field N, modular polynomial data are the integer coefficients c  *)
(* a b (a outer, b inner, zero outside a, b <= m), monic of degree           *)
(* dedekind_psi N, with Phi(j, j(q^N)) = 0 (laurent_zpoly2), the symmetry is *)
(* Phi(x,y) = Phi(y,x) on laurent_field rational_field, the irreducibility   *)
(* is that of a polynomial P over K = Q(j) with coefficients sum_b c a b     *)
(* j^b, irreducible in K[Y], and a Fricke automorphism is spelled            *)
(* out: s is in the Galois group of the field over Q and swaps j and         *)
(* j(q^N). Proof: P is the minimal polynomial of j(q^N) over K               *)
(* (MODULAR_POLYNOMIAL_DATA_MINPOLY_JQN); the q-stretch q -> q^N maps P to   *)
(* a polynomial with root j (symmetry), so it extends from K to K(j(q^N))    *)
(* = Q(j, j(q^N)) with j(q^N) -> j (SIMPLE_ALGEBRAIC_EXTEND_HOMOMORPHISM     *)
(* _ROOT, SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC); the extension maps the       *)
(* field into itself (subring induction) and is an involution                *)
(* (X0_FUNCTION_FIELD_HOM_EXT). No new definitions.                          *)
(* ========================================================================= *)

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
needs "FLT/modcurve_x0.ml";;
needs "FLT/modcurve_phi.ml";;

let modcurve_frickeexists_saved_interface = !the_interface;;
prioritize_num();;

(* Modular polynomial data with a symmetric                                  *)
(* and irreducible Phi give a Fricke automorphism of Q(j, j(q^N)).           *)
let EXISTS_FRICKE_AUT_OF_MODULAR_POLYNOMIAL_DATA = prove
 (`!N (c:num->num->int) m P.
        ~(N = 0) /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
         (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        (!x y. x IN ring_carrier(laurent_field rational_field) /\
               y IN ring_carrier(laurent_field rational_field)
               ==> laurent_zpoly2 rational_field c m x y =
                   laurent_zpoly2 rational_field c m y x) /\
        P IN ring_carrier
              (poly_ring (subfield_generated (laurent_field rational_field)
                                             {modular_jq rational_field})
                         (:1)) /\
        (!a. coeff a P =
             ring_sum (laurent_field rational_field) (0..m)
              (\b. ring_mul (laurent_field rational_field)
                    (laurent_const rational_field
                      (ring_of_int rational_field (c a b)))
                    (ring_pow (laurent_field rational_field)
                      (modular_jq rational_field) b))) /\
        ring_irreducible
         (poly_ring (subfield_generated (laurent_field rational_field)
                                        {modular_jq rational_field}) (:1)) P
        ==> ?s. s IN group_carrier
                   (galois_group
                     (rational_field,x0_function_field rational_field N)
                     (laurent_const rational_field)) /\
                s (modular_jq rational_field) =
                laurent_qexpand rational_field N (modular_jq rational_field) /\
                s (laurent_qexpand rational_field N
                    (modular_jq rational_field)) =
                modular_jq rational_field`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `rational_field` LAURENT_FIELD) THEN
  MP_TAC(ISPEC `rational_field` LAURENT_CONST) THEN
  MP_TAC(ISPEC `rational_field` MODULAR_JQ) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_qexpand rational_field N (modular_jq rational_field) IN
    ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_QEXPAND; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `c:num->num->int`; `m:num`;
    `P:(1->num)->(((1->num)->real)#((1->num)->real)->bool)`]
    MODULAR_POLYNOMIAL_DATA_MINPOLY_JQN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `algebraic_over (subfield_generated (laurent_field rational_field)
                                       {modular_jq rational_field},
                    laurent_field rational_field) I
     (laurent_qexpand rational_field N (modular_jq rational_field))`
  ASSUME_TAC THENL
   [ASM_CASES_TAC
     `algebraic_over (subfield_generated (laurent_field rational_field)
                                         {modular_jq rational_field},
                      laurent_field rational_field) I
       (laurent_qexpand rational_field N (modular_jq rational_field))` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_irreducible
       (poly_ring (subfield_generated (laurent_field rational_field)
                                      {modular_jq rational_field}) (:1)) P` THEN
    UNDISCH_TAC
     `minimal_polynomial
       (subfield_generated (laurent_field rational_field)
                           {modular_jq rational_field},
        laurent_field rational_field) I
       (laurent_qexpand rational_field N (modular_jq rational_field)) = P` THEN
    ASM_REWRITE_TAC[minimal_polynomial] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ring_irreducible; POLY_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (!b. (c:num->num->int) a b = &0)
        ==> coeff a P = ring_0(laurent_field rational_field)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_0; RING_MUL_LZERO; RING_POW] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_polynomial (subfield_generated (laurent_field rational_field)
                                        {modular_jq rational_field})
     (P:(1->num)->(((1->num)->real)#((1->num)->real)->bool))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `P IN ring_carrier
           (poly_ring (subfield_generated (laurent_field rational_field)
                                          {modular_jq rational_field})
                      (:1))` THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg (subfield_generated (laurent_field rational_field)
                                 {modular_jq rational_field})
     (P:(1->num)->(((1->num)->real)#((1->num)->real)->bool)) <= m`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_DEG_LE_COEFF_EQ] THEN REWRITE_TAC[SUBFIELD_GENERATED] THEN
    GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_LE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(laurent_field rational_field,laurent_field rational_field)
     (laurent_qexpand rational_field N)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated (laurent_field rational_field)
                                         {modular_jq rational_field},
                      laurent_field rational_field)
     (laurent_qexpand rational_field N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. laurent_qexpand rational_field N (coeff a P) =
        ring_sum (laurent_field rational_field) (0..m)
         (\b. ring_mul (laurent_field rational_field)
               (laurent_const rational_field
                 (ring_of_int rational_field ((c:num->num->int) a b)))
               (ring_pow (laurent_field rational_field)
                 (laurent_qexpand rational_field N (modular_jq rational_field))
                 b))`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> W(MP_TAC o
      PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM th) o
      lhand o snd)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[RING_POW; RING_OF_INT];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN BETA_TAC THEN
    FIRST_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_MUL th) o
        lhand o snd)) THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_POW th)
        (ASSUME `modular_jq rational_field IN
                 ring_carrier(laurent_field rational_field)`)]) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; FIELD_RATIONAL_FIELD; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_eval (laurent_field rational_field)
     (laurent_qexpand rational_field N o
      minimal_polynomial
       (subfield_generated (laurent_field rational_field)
                           {modular_jq rational_field},
        laurent_field rational_field) I
       (laurent_qexpand rational_field N (modular_jq rational_field)))
     (modular_jq rational_field) =
    ring_0 (laurent_field rational_field)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`subfield_generated (laurent_field rational_field)
                          {modular_jq rational_field}`;
      `laurent_field rational_field`; `laurent_qexpand rational_field N`;
      `\v:1. modular_jq rational_field`;
      `P:(1->num)->(((1->num)->real)#((1->num)->real)->bool)`]
     POLY_EXTEND_EVALUATE) THEN
    ASM_REWRITE_TAC[GSYM poly_eval] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`subfield_generated (laurent_field rational_field)
                          {modular_jq rational_field}`;
      `laurent_field rational_field`; `laurent_qexpand rational_field N`;
      `\v:1. modular_jq rational_field`;
      `P:(1->num)->(((1->num)->real)#((1->num)->real)->bool)`; `m:num`]
     POLY_EXTEND_UNIVARIATE_LE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `laurent_zpoly2 rational_field c m
       (laurent_qexpand rational_field N (modular_jq rational_field))
       (modular_jq rational_field)` THEN
    CONJ_TAC THENL [REWRITE_TAC[LAURENT_ZPOLY2]; ALL_TAC] THEN
    UNDISCH_TAC
     `!x y. x IN ring_carrier(laurent_field rational_field) /\
            y IN ring_carrier(laurent_field rational_field)
            ==> laurent_zpoly2 rational_field c m x y =
                laurent_zpoly2 rational_field c m y x` THEN
    DISCH_THEN(MP_TAC o SPECL
     [`laurent_qexpand rational_field N (modular_jq rational_field)`;
      `modular_jq rational_field`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (laurent_field rational_field)
                        {modular_jq rational_field}`;
    `laurent_field rational_field`; `laurent_field rational_field`;
    `I:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)`;
    `laurent_qexpand rational_field N`;
    `laurent_qexpand rational_field N (modular_jq rational_field)`;
    `modular_jq rational_field`]
   SIMPLE_ALGEBRAIC_EXTEND_HOMOMORPHISM_ROOT) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `h:(((1->num)->real)#((1->num)->real)->bool)->
      (((1->num)->real)#((1->num)->real)->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `subring_generated (laurent_field rational_field)
     (laurent_qexpand rational_field N (modular_jq rational_field) INSERT
      IMAGE I (ring_carrier(subfield_generated (laurent_field rational_field)
                                               {modular_jq rational_field}))) =
    x0_function_field rational_field N`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)`;
      `subfield_generated (laurent_field rational_field)
                          {modular_jq rational_field}`;
      `laurent_field rational_field`;
      `laurent_qexpand rational_field N (modular_jq rational_field)`]
     SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[IMAGE_I; SUBFIELD_GENERATED_INSERT; x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
      {modular_jq rational_field,
       laurent_qexpand rational_field N (modular_jq rational_field)} SUBSET
      ring_carrier(laurent_field rational_field)`
    ASSUME_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_INSERT;
                  NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN CONJ_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[IN_UNION; IN_INSERT];
      ALL_TAC] THEN
    REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `r:real` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`laurent_field rational_field`;
        `{}:(((1->num)->real)#((1->num)->real)->bool)->bool`;
        `{laurent_qexpand rational_field N (modular_jq rational_field),
          modular_jq rational_field}`] SUBFIELD_GENERATED_MONO) THEN
      REWRITE_TAC[EMPTY_SUBSET; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MC_LAURENT_CONST_PRIME];
      REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN CONJ_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_homomorphism
     (subring_generated (laurent_field rational_field)
       (laurent_qexpand rational_field N (modular_jq rational_field) INSERT
        IMAGE I (ring_carrier(subfield_generated (laurent_field rational_field)
                                                 {modular_jq rational_field}))),
      laurent_field rational_field) h` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_0 (x0_function_field rational_field N) =
    ring_0 (laurent_field rational_field) /\
    ring_1 (x0_function_field rational_field N) =
    ring_1 (laurent_field rational_field) /\
    ring_neg (x0_function_field rational_field N) =
    ring_neg (laurent_field rational_field) /\
    ring_add (x0_function_field rational_field N) =
    ring_add (laurent_field rational_field) /\
    ring_mul (x0_function_field rational_field N) =
    ring_mul (laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field; SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field rational_field)
                                    {modular_jq rational_field}) SUBSET
    ring_carrier(x0_function_field rational_field N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(subfield_generated (laurent_field rational_field)
                                             {modular_jq rational_field})
        ==> laurent_qexpand rational_field N x IN
            ring_carrier(x0_function_field rational_field N)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field rational_field`; `laurent_field rational_field`;
      `laurent_qexpand rational_field N`;
      `{modular_jq rational_field}`]
     SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; SING_SUBSET] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    REWRITE_TAC[IMAGE_CLAUSES] THEN DISCH_TAC THEN
    X_GEN_TAC `x:((1->num)->real)#((1->num)->real)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `laurent_qexpand rational_field N x IN
      ring_carrier(subfield_generated (laurent_field rational_field)
        {laurent_qexpand rational_field N (modular_jq rational_field)})`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SPEC_TAC(`laurent_qexpand rational_field N x`,
             `y:((1->num)->real)#((1->num)->real)->bool`) THEN
    REWRITE_TAC[GSYM SUBSET] THEN REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq rational_field IN
    ring_carrier(x0_function_field rational_field N) /\
    laurent_qexpand rational_field N (modular_jq rational_field) IN
    ring_carrier(x0_function_field rational_field N)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    REWRITE_TAC[IN_UNION; IN_INSERT; UNION_SUBSET; SUBSET; FORALL_IN_IMAGE;
                NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier(x0_function_field rational_field N)
         ==> h x IN ring_carrier(laurent_field rational_field)) /\
    h (ring_0 (laurent_field rational_field)) =
    ring_0 (laurent_field rational_field) /\
    h (ring_1 (laurent_field rational_field)) =
    ring_1 (laurent_field rational_field) /\
    (!x. x IN ring_carrier(x0_function_field rational_field N)
         ==> h (ring_neg (laurent_field rational_field) x) =
             ring_neg (laurent_field rational_field) (h x)) /\
    (!x y. x IN ring_carrier(x0_function_field rational_field N) /\
           y IN ring_carrier(x0_function_field rational_field N)
           ==> h (ring_add (laurent_field rational_field) x y) =
               ring_add (laurent_field rational_field) (h x) (h y)) /\
    (!x y. x IN ring_carrier(x0_function_field rational_field N) /\
           y IN ring_carrier(x0_function_field rational_field N)
           ==> h (ring_mul (laurent_field rational_field) x y) =
               ring_mul (laurent_field rational_field) (h x) (h y))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `ring_homomorphism(x0_function_field rational_field N,
                        laurent_field rational_field) h`) THEN
    REWRITE_TAC[x0_function_field; ring_homomorphism; SUBFIELD_GENERATED;
                SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field rational_field`;
    `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
     {modular_jq rational_field,
      laurent_qexpand rational_field N (modular_jq rational_field)}`]
   SUBFIELD_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[GSYM x0_function_field; subfield_of; subring_of] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(x0_function_field rational_field N)
        ==> h x IN ring_carrier(x0_function_field rational_field N)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!x. x IN ring_carrier
                (subring_generated (laurent_field rational_field)
                  (laurent_qexpand rational_field N (modular_jq rational_field)
                   INSERT IMAGE I
                    (ring_carrier(subfield_generated
                      (laurent_field rational_field)
                      {modular_jq rational_field}))))
          ==> x IN ring_carrier(x0_function_field rational_field N) /\
              h x IN ring_carrier(x0_function_field rational_field N)`
    MP_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN
      REWRITE_TAC[IN_INSERT; IMAGE_I] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:((1->num)->real)#((1->num)->real)->bool` THEN
        DISCH_THEN(DISJ_CASES_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[] THEN
        ASM_SMT_TAC[SUBSET];
        ASM_SIMP_TAC[]];
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq rational_field IN
    ring_carrier(subfield_generated (laurent_field rational_field)
                                    {modular_jq rational_field})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier rational_field
        ==> laurent_const rational_field c IN
            ring_carrier(subfield_generated (laurent_field rational_field)
                                            {modular_jq rational_field})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`laurent_field rational_field`;
      `{}:(((1->num)->real)#((1->num)->real)->bool)->bool`;
      `{modular_jq rational_field}`] SUBFIELD_GENERATED_MONO) THEN
    REWRITE_TAC[EMPTY_SUBSET; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MC_LAURENT_CONST_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `h (modular_jq rational_field) =
    laurent_qexpand rational_field N (modular_jq rational_field) /\
    !c. c IN ring_carrier rational_field
        ==> h (laurent_const rational_field c) = laurent_const rational_field c`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(x0_function_field rational_field N,
                      x0_function_field rational_field N) h`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(x0_function_field rational_field N) ==> h(h x) = x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `N:num`;
      `x0_function_field rational_field N`;
      `(h:(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->real)#((1->num)->real)->bool)) o h`;
      `I:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)`]
     X0_FUNCTION_FIELD_HOM_EXT) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; RING_HOMOMORPHISM_I; o_THM; I_THM;
                 RING_HOMOMORPHISM_COMPOSE] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `x0_function_field rational_field N` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x. if x IN ring_carrier(x0_function_field rational_field N)
        then (h:(((1->num)->real)#((1->num)->real)->bool)->
                (((1->num)->real)#((1->num)->real)->bool)) x
        else x` THEN
  ASM_REWRITE_TAC[IN_GALOIS_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PERMUTES_INVOLUTION THEN SIMP_TAC[] THEN GEN_TAC THEN
    ASM_CASES_TAC `x IN ring_carrier(x0_function_field rational_field N)` THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
    EXISTS_TAC
     `\x. if x IN ring_carrier(x0_function_field rational_field N)
          then (h:(((1->num)->real)#((1->num)->real)->bool)->
                  (((1->num)->real)#((1->num)->real)->bool)) x
          else x` THEN
    SUBGOAL_THEN
     `ring_homomorphism(x0_function_field rational_field N,
                        x0_function_field rational_field N)
       (\x. if x IN ring_carrier(x0_function_field rational_field N)
            then (h:(((1->num)->real)#((1->num)->real)->bool)->
                    (((1->num)->real)#((1->num)->real)->bool)) x
            else x)`
     (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `h:(((1->num)->real)#((1->num)->real)->bool)->
                    (((1->num)->real)#((1->num)->real)->bool)` THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[COND_ID]]);;

the_interface := modcurve_frickeexists_saved_interface;;
