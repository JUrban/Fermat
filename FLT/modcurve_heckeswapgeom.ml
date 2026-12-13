(* ========================================================================== *)
(* The geometric automorphism of an Atkin-Lehner automorphism swaps the Hecke *)
(* degeneracy maps. As in FLT/modcurve_heckeswap.ml: the geometric           *)
(* automorphism is base_change_aut (FLT/jonehecke.ml), the Atkin-Lehner      *)
(* condition is is_atkin_lehner_aut_full, the degeneracy maps are            *)
(* hecke_alpha_bar and hecke_beta_bar. No new definitions.                   *)
(* ========================================================================== *)

let modcurve_heckeswapgeom_saved_interface = !the_interface;;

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
needs "FLT/modcurve_heckeswap.ml";;

prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* GEOM_AUT_ATKIN_LEHNER_COMP_LEGS: for an Atkin-Lehner automorphism s of the *)
(* full modular function field of level n * m over Q (m nonzero) and a field  *)
(* l receiving Q by h, the geometric automorphism base_change_aut l h         *)
(* (x0_function_field_full rational_field (n * m)) s of the base change swaps *)
(* the two Hecke degeneracy maps on the base change of level n: t o alpha =   *)
(* beta and t o beta = alpha. Proof: base_change_aut is a lift of s           *)
(* (BASE_CHANGE_AUT_IN_GALOIS_GROUP), then as                                 *)
(* EXISTS_ALG_EQUIV_COMP_HECKE_ALPHA_BAR_EQ_HECKE_BETA_BAR                    *)
(* (FLT/modcurve_heckeswap.ml).                                              *)
(* -------------------------------------------------------------------------- *)
let GEOM_AUT_ATKIN_LEHNER_COMP_LEGS = prove
 (`!(l:B ring) (h:real->B) n m s.
        field l /\ ring_homomorphism(rational_field,l) h /\ ~(m = 0) /\
        s IN group_carrier
              (galois_group
                (rational_field,x0_function_field_full rational_field (n * m))
                (laurent_const rational_field)) /\
        is_atkin_lehner_aut_full n m s
        ==> (!x. x IN ring_carrier
                   (laurent_base_change (rational_field,l) h
                     (x0_function_field_full rational_field n))
                 ==> base_change_aut l h
                       (x0_function_field_full rational_field (n * m)) s
                       (hecke_alpha_bar l n m x) =
                     hecke_beta_bar l n m x) /\
            (!x. x IN ring_carrier
                   (laurent_base_change (rational_field,l) h
                     (x0_function_field_full rational_field n))
                 ==> base_change_aut l h
                       (x0_function_field_full rational_field (n * m)) s
                       (hecke_beta_bar l n m x) =
                     hecke_alpha_bar l n m x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:real->B`;
    `x0_function_field_full rational_field ((n:num) * m)`;
    `s:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)`]
   BASE_CHANGE_AUT_IN_GALOIS_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `s IN group_carrier
            (galois_group
              (rational_field,
               x0_function_field_full rational_field ((n:num) * m))
              (laurent_const rational_field))` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; x0_function_field_full;
                SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; LAURENT_FIELD;
                 FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD] THEN
  ABBREV_TAC
   `t = base_change_aut (l:B ring) (h:real->B)
          (x0_function_field_full rational_field ((n:num) * m))
          (s:(((1->num)->real)#((1->num)->real)->bool)->
             (((1->num)->real)#((1->num)->real)->bool))` THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM]) THEN
  SUBGOAL_THEN `field(laurent_field(l:B ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field_full (l:B ring) (n:num)) SUBSET
    ring_carrier(x0_function_field_full l ((n:num) * m))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `m:num`]
      HECKE_ALPHA_BAR_IN) THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD;
                 hecke_alpha_bar; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(x0_function_field_full (l:B ring) (n:num))
        ==> hecke_beta_bar l n m x IN
            ring_carrier(x0_function_field_full l ((n:num) * m))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `m:num`]
      HECKE_BETA_BAR_IN) THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(x0_function_field_full (l:B ring) ((n:num) * m),
                      x0_function_field_full l ((n:num) * m)) t`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u SUBSET ring_carrier(x0_function_field_full (l:B ring) ((n:num) * m))
        ==> ring_homomorphism(subring_generated (laurent_field l) u,
                              laurent_field l) t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_ENDO_RESTRICT THEN
    EXISTS_TAC
     `ring_carrier(x0_function_field_full (l:B ring) ((n:num) * m))` THEN
    REWRITE_TAC[GSYM X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(x0_function_field_full (l:B ring) n,laurent_field l)
                     (hecke_beta_bar l n m)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `hecke_beta_bar (l:B ring) n m = laurent_qexpand l m`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; hecke_beta_bar]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_alpha_bar] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`l:B ring`; `n:num`; `laurent_field(l:B ring)`]
      X0_FUNCTION_FIELD_FULL_HOM_EXT_FIELD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[hecke_beta_bar; LAURENT_QEXPAND_CONST];
      X_GEN_TAC `d:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `m:num`;
        `s:(((1->num)->real)#((1->num)->real)->bool)->
           (((1->num)->real)#((1->num)->real)->bool)`;
        `t:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->B)#((1->num)->B)->bool)`; `d:num`]
        BASE_CHANGE_AUT_ATKIN_LEHNER_SWAP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
      ASM_SIMP_TAC[hecke_beta_bar; LAURENT_QEXPAND_QEXPAND; MODULAR_JQ] THEN
      MESON_TAC[MULT_SYM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `n:num`; `laurent_field(l:B ring)`;
    `(t:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) o hecke_beta_bar l n m`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`]
    X0_FUNCTION_FIELD_FULL_HOM_EXT_FIELD) THEN
  REWRITE_TAC[o_THM; I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `x0_function_field_full (l:B ring) ((n:num) * m)` THEN
   CONJ_TAC THENL
     [SUBST1_TAC(ISPECL [`l:B ring`; `(n:num) * m`]
        X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
      REWRITE_TAC[GSYM X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      ONCE_REWRITE_TAC[X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[SUBSET_REFL]];
    ONCE_REWRITE_TAC[X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    REWRITE_TAC[RING_HOMOMORPHISM_I];
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[hecke_beta_bar; LAURENT_QEXPAND_CONST];
    X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `m:num`;
      `s:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)`;
      `t:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)`; `d:num`]
      BASE_CHANGE_AUT_ATKIN_LEHNER_SWAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[hecke_beta_bar; LAURENT_QEXPAND_QEXPAND; MODULAR_JQ] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[]]);;

the_interface := modcurve_heckeswapgeom_saved_interface;;
