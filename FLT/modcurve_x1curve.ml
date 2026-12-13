(* ========================================================================= *)
(* The base change of the X_1(M) q-expansion function field is a curve.      *)
(*                                                                           *)
(* For a                                                                     *)
(* field l with a ring homomorphism h from Q and M <> 0, the base change     *)
(* laurent_base_change (rational_field,l) h of qexp_function_field_c         *)
(* rational_field (congruence_subgroup_1 M) is a curve over l along          *)
(* laurent_const l                                                           *)
(* (CURVE_OVER_LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C_GAMMA1; l need not  *)
(* be algebraically closed). Proof: l has characteristic 0, so it is         *)
(* perfect; Gamma_1(M) has finitely many cosets in SL2(Z) and contains T, so *)
(* the base change has a transcendental x over l with finite degree over     *)
(* l(x); then CURVE_OVER_TRANSCENDENTAL_PERFECT of FLT/curvecurve.ml         *)
(* applies (the gammaH case is                                               *)
(* XH_FUNCTION_FIELD_LAURENT_BASE_CHANGE_CURVE_OVER of FLT/mf_xhcurve.ml).   *)
(*                                                                           *)
(* General lemma: GAMMA1_SL2Z_COSET_REPS (a finite set of coset              *)
(* representatives of Gamma_1(M) in SL2(Z)); copy of the local lemma         *)
(* QH497_GAMMA1_COSET_REPS of FLT/jonetorsion.ml. No new constants.          *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/permutations.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Library/frag.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Multivariate/misc.ml";;
needs "Library/iter.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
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
needs "Library/binomial.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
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
needs "Multivariate/lpspaces.ml";;
needs "100/green.ml";;
needs "FLT/jonetorsion.ml";;
type_invention_error := true;;

let modcurve_x1curve_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Coset representatives of Gamma_1(M) in SL2(Z).                            *)
(* ------------------------------------------------------------------------- *)

(* GAMMA1_SL2Z_COSET_REPS: for M <> 0 a finite set s of matrices of          *)
(* SL2(Z) meets every right coset: every g of SL2(Z) has an x in s with      *)
(* g * adj x in Gamma_1(M).                                                  *)
let GAMMA1_SL2Z_COSET_REPS = prove
 (`!M. ~(M = 0)
       ==> ?s. FINITE s /\ s SUBSET group_carrier modular_group /\
               !g. g IN group_carrier modular_group
                   ==> ?x. x IN s /\
                       ring_matrix_mul integer_ring g (mat2_adj x) IN
                           congruence_subgroup_1 M`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (sl2z_coset_rep (congruence_subgroup_1 M))
      (group_cosets modular_group (congruence_subgroup_1 M))` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_GROUP_COSETS] THEN
    MESON_TAC[SL2Z_COSET_REP_COSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
  EXISTS_TAC
   `sl2z_coset_rep (congruence_subgroup_1 M)
       (right_coset modular_group (congruence_subgroup_1 M) g)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[IN_GROUP_COSETS] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 M`; `g:mat2`] SL2Z_COSET_REP_COSET)
  THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  SPEC_TAC(`sl2z_coset_rep (congruence_subgroup_1 M)
           (right_coset modular_group (congruence_subgroup_1 M) g)`,
           `r:mat2`) THEN
  X_GEN_TAC `r:mat2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (X_CHOOSE_THEN `k:mat2` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_RIGHT;
               INTEGER_MATRIX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The base change of the X_1(M) function field is a curve.                  *)
(* ------------------------------------------------------------------------- *)

(* For M <> 0 the base change of qexp_function_field_c rational_field        *)
(* (congruence_subgroup_1 M) to any field l with a ring homomorphism h from  *)
(* Q is a curve over l.                                                      *)
let CURVE_OVER_LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C_GAMMA1 = prove
 (`!(l:B ring) (h:real->B) M.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(M = 0)
     ==> curve_over
          (l,laurent_base_change (rational_field,l) h
               (qexp_function_field_c rational_field
                (congruence_subgroup_1 M)))
          (laurent_const l)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(l:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `perfect_field(l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]; ALL_TAC] THEN
  SUBGOAL_THEN `sl2_t IN congruence_subgroup_1 M` ASSUME_TAC THENL
   [REWRITE_TAC[sl2_t; IN_GAMMA1] THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `congruence_subgroup_1 M`]
    JONE_ES_EXISTS_TRANSCENDENTAL_FINITE_DIMENSIONAL_LAURENT_BASE_CHANGE) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GAMMA1_SL2Z_COSET_REPS] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->B)#((1->num)->B)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field_extension
     (l,laurent_base_change (rational_field,l) h
          (qexp_function_field_c rational_field (congruence_subgroup_1 M)))
     (laurent_const (l:B ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
    SUBGOAL_THEN
    `field(qexp_function_field_c (l:B ring) (congruence_subgroup_1 M))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C; FIELD_SUBFIELD_GENERATED;
                   LAURENT_FIELD];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; QEXP_FUNCTION_FIELD_C_CONST_HOM];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
  EXISTS_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN ASM_REWRITE_TAC[]);;

the_interface := modcurve_x1curve_saved_interface;;
