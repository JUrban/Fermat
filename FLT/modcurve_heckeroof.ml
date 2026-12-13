(* ========================================================================== *)
(* The roof of the degeneracy tower of the modular function fields: for M = N *)
(* p q, the function field of X_0(M) over a field l with a ring homomorphism  *)
(* from Q is generated as a ring over the constants by the function field of  *)
(* level N p and the image of the function field of level N q under the      *)
(* q-expansion by p. No new constants.                                       *)
(* ========================================================================== *)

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
needs "Library/floor.ml";;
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
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "ANT/integral_primes.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/ufd.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/dedekind_extension.ml";;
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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_eqfull.ml";;
needs "FLT/modcurve_heckeprime.ml";;
needs "FLT/modcurve_mazurff.ml";;

let modcurve_heckeroof_saved_interface = !the_interface;;
prioritize_num();;

(* -------------------------------------------------------------------------- *)
(* HECKE_ROOF_ADJOIN_RANGE_UNION_EQ_TOP: for M = N p q with N, p, q nonzero,  *)
(* the function field F M (modular_function_field_bar l h M) is generated as  *)
(* a ring over the constants by the image of F (N q) under hecke_beta_bar l   *)
(* (N q) p (the q-expansion by p) and by F (N p). Proof: j(q^M) is the image  *)
(* of j(q^(N q)) and is algebraic over F (N p)                                *)
(* (MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_MUL), so the ring generated by F (N  *)
(* p) and j(q^M) is a field (SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC); it         *)
(* contains the constants, j and j(q^M), which generate F M                   *)
(* (LAURENT_BASE_CHANGE_X0_FULL_ADJOIN_JQ_PAIR).                             *)
(* -------------------------------------------------------------------------- *)
let HECKE_ROOF_ADJOIN_RANGE_UNION_EQ_TOP = prove
 (`!(l:B ring) (h:real->B) (N:num) (p:num) (p':num) (M:num).
     field l /\ ring_homomorphism(rational_field,l) h /\
     ~(N = 0) /\ ~(p = 0) /\ ~(p' = 0) /\ M = N * p * p'
     ==> ring_carrier
          (subring_generated (modular_function_field_bar l h M)
            (IMAGE (laurent_const l) (ring_carrier l) UNION
             IMAGE (hecke_beta_bar l (N * p') p)
              (ring_carrier(modular_function_field_bar l h (N * p'))) UNION
             IMAGE I (ring_carrier(modular_function_field_bar l h (N * p))))) =
         ring_carrier(modular_function_field_bar l h M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[modular_function_field_bar; X0_FUNCTION_FIELD_FULL_BASE_CHANGE;
               FIELD_RATIONAL_FIELD] THEN
  SUBGOAL_THEN `~((N:num) * p * p' = 0) /\ ~(N * p = 0) /\ ~(N * p' = 0)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `modular_jq (l:B ring) IN ring_carrier(laurent_field l)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field_full (l:B ring) ((N:num) * p)) SUBSET
    ring_carrier(x0_function_field_full l (N * p * p'))`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[NUMBER_RULE
     `!d a b c:num. d divides a * b ==> d divides a * b * c`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand (l:B ring) ((N:num) * p * p') (modular_jq l) IN
    ring_carrier(x0_function_field_full l (N * p * p'))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FULL_QEXPAND_MODULAR_JQ; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (x0_function_field_full (l:B ring) ((N:num) * p),laurent_field l)
      I`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[x0_function_field_full; FIELD_EXTENSION_SUBFIELD_GENERATED;
                 LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over
     (x0_function_field_full (l:B ring) ((N:num) * p),laurent_field l) I
      (laurent_qexpand l (N * p * p') (modular_jq l))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `p':num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:num->num->int`; `k:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`;
                   `ring_carrier
                     (x0_function_field_full (l:B ring) ((N:num) * p))`;
                   `p':num`; `c:num->num->int`; `k:num`; `(N:num) * p:num`]
      MODULAR_POLYNOMIAL_DATA_INTEGRAL_JQN_MUL) THEN
    ASM_SIMP_TAC[X0_FULL_SUBRING_GENERATED; X0_FULL_QEXPAND_MODULAR_JQ;
                 DIVIDES_REFL] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[x0_function_field_full;
                  RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM MULT_ASSOC] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`x0_function_field_full (l:B ring) ((N:num) * p)`;
      `x0_function_field_full (l:B ring) ((N:num) * p)`;
      `laurent_field (l:B ring)`;
      `I:(((1->num)->B)#((1->num)->B)->bool) ->
          (((1->num)->B)#((1->num)->B)->bool)`;
      `I:(((1->num)->B)#((1->num)->B)->bool) ->
          (((1->num)->B)#((1->num)->B)->bool)`;
      `laurent_qexpand (l:B ring) ((N:num) * p * p') (modular_jq l)`]
      INTEGRAL_ELEMENT_MINIMAL_POLYNOMIAL) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_I; I_O_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:(((1->num)->B)#((1->num)->B)->bool) ->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `x0_function_field_full (l:B ring) ((N:num) * p)`;
    `laurent_field (l:B ring)`;
    `laurent_qexpand (l:B ring) ((N:num) * p * p') (modular_jq l)`]
   SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `ring_carrier(subring_generated (laurent_field l)
      (laurent_qexpand (l:B ring) ((N:num) * p * p') (modular_jq l) INSERT
       IMAGE I (ring_carrier(x0_function_field_full l (N * p)))))` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `(N:num) * p * p'`]
      LAURENT_BASE_CHANGE_X0_FULL_ADJOIN_JQ_PAIR) THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD;
                 MODULAR_JQ_COEFFEMB; LAURENT_COEFFEMB_QEXPAND; MODULAR_JQ] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
    MP_TAC(ISPECL [`l:B ring`; `(N:num) * p:num`] MC_X0_FULL_GENS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_carrier(x0_function_field_full (l:B ring) ((N:num) * p)) SUBSET
      ring_carrier(laurent_field l)`
    ASSUME_TAC THENL
     [REWRITE_TAC[x0_function_field_full;
                  RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `laurent_qexpand (l:B ring) ((N:num) * p * p') (modular_jq l) INSERT
      IMAGE I (ring_carrier(x0_function_field_full l (N * p)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IMAGE_I; UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET;
                  IN_INSERT] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(SET_RULE
         `!s t (x:C). s SUBSET t ==> s SUBSET x INSERT t`) THEN
        REWRITE_TAC[x0_function_field_full] THEN
        MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC
         `IMAGE (laurent_const l) (ring_carrier l) UNION
          {x | ?d. ~(d = 0) /\ d divides (N:num) * p /\
                   x = laurent_qexpand (l:B ring) d (modular_jq l)}` THEN
        CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
        ASM_REWRITE_TAC[];
        DISJ2_TAC THEN
        SUBGOAL_THEN
         `modular_jq (l:B ring) = laurent_qexpand l 1 (modular_jq l)`
        SUBST1_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND_1]; ALL_TAC] THEN
        ASM_SIMP_TAC[X0_FULL_QEXPAND_MODULAR_JQ; DIVIDES_1; ARITH_EQ]];
      MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
      ASM_SIMP_TAC[INSERT_SUBSET; IMAGE_I; LAURENT_QEXPAND; MODULAR_JQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated (x0_function_field_full (l:B ring) ((N:num) * p * p'))
      (laurent_qexpand l (N * p * p') (modular_jq l) INSERT
       IMAGE I (ring_carrier(x0_function_field_full l (N * p)))) =
    subring_generated (laurent_field l)
      (laurent_qexpand l (N * p * p') (modular_jq l) INSERT
       IMAGE I (ring_carrier(x0_function_field_full l (N * p))))`
  (SUBST1_TAC o SYM) THENL
   [MP_TAC(ISPECL
     [`laurent_field (l:B ring)`;
      `laurent_qexpand (l:B ring) ((N:num) * p * p') (modular_jq l) INSERT
       IMAGE I (ring_carrier(x0_function_field_full l (N * p)))`;
      `ring_carrier(x0_function_field_full (l:B ring) ((N:num) * p * p'))`]
     SUBRING_GENERATED_IDEMPOT_GEN) THEN
    ASM_SIMP_TAC[X0_FULL_SUBRING_GENERATED; INSERT_SUBSET; IMAGE_I];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
  REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
  REWRITE_TAC[INSERT_SUBSET; IMAGE_I] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_UNION] THEN
    DISJ2_TAC THEN DISJ1_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `laurent_qexpand (l:B ring) ((N:num) * p') (modular_jq l)` THEN
    ASM_SIMP_TAC[X0_FULL_QEXPAND_MODULAR_JQ; DIVIDES_REFL; hecke_beta_bar;
                 LAURENT_QEXPAND_QEXPAND] THEN
    REWRITE_TAC[MULT_AC];
    REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN
    DISCH_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_UNION; IMAGE_I] THEN ASM SET_TAC[]]);;

the_interface := modcurve_heckeroof_saved_interface;;
