(* ========================================================================== *)
(* The Eisenstein quotient of J_0(p) and its rational part. For a prime q    *)
(* the localization at the Eisenstein maximal ideal of the span of the       *)
(* rational part has bounded index of q^m-multiples (Kummer rows), so the    *)
(* powers of the maximal ideal on the span stabilize, and with the           *)
(* Eisenstein ideal element of hC the rational part is torsion.              *)
(*                                                                            *)
(* Theorems:                                                                 *)
(*   EISENSTEIN_QUOTIENT_RATIONAL_LOCALIZED_QPOW_QUOTIENT_LE_H1JTORS         *)
(*   EISENSTEIN_QUOTIENT_RATIONAL_LOCALIZED_EISENSTEIN_PRIMARY_STABILIZES    *)
(*   EISENSTEIN_QUOTIENT_RATIONAL_TORSION_OF_PER_PRIME_FINITE                *)
(*                                                                            *)
(* Definitions:                                                              *)
(*   eisenstein_quotient                                                     *)
(*   eisenstein_quotient_mk                                                  *)
(*   eisenstein_quotient_rational                                            *)
(*   eisenstein_maximal_ideal                                                *)
(*   hecke_eval_bar                                                          *)
(*   eisenstein_quotient_rational_localized                                  *)
(*   jkummer_row                                                             *)
(*                                                                            *)
(* General lemmas (top-level):                                               *)
(* FINITE_TORSION_FINITELY_GENERATED_ABELIAN_GROUP,                           *)
(* FINITE_QUOTIENT_GROUP_TOWER, INDEX_POWERS_LE_TORSION_MUL_INDEX,            *)
(* FINITE_TORSION_MODULE_LOCALIZATION,                                        *)
(* MODULE_SPAN_SUBSET_SUBGROUP_GENERATED_STABLE, FINITE_CARD_IMAGE_FACTOR,    *)
(* ABELIAN_QUOTIENT_GROUP_INDEX_MONO,                                         *)
(* ABELIAN_SUBGROUP_CHAIN_BOUNDED_INDEX_STABLE,                               *)
(* FINITE_QUOTIENT_POWERS_FINITELY_GENERATED_ABELIAN_GROUP,                   *)
(* INDEX_POWERS_LE_TORSION_MUL_KUMMER_CARD, MODULE_LOCALIZATION_POW,          *)
(* MODULE_UNIFORM_MULTIPLIER_FINITELY_GENERATED,                              *)
(* MODULE_LOCALIZATION_POWERS_EQ_MULTIPLIER,                                  *)
(* MODULE_POWERS_SUBSET_MODULE_IDEAL_POW,                                     *)
(* MODULE_IDEAL_POW_STABLE_OF_LOCALIZED_INDEX_BOUND,                          *)
(* FINITELY_GENERATED_SUBMODULE_GENERATED_STABLE,                             *)
(* FINITE_INDEX_POWERS_LOCALIZATION_KUMMER_BOUND,                             *)
(* MODULE_IDEAL_POW_SUBMODULE_GENERATED_STABLE_OF_INDEX_BOUND,                *)
(* RING_HOMOMORPHISM_INTEGER_DIVIDES_MAXIMAL_IDEAL,                           *)
(* QUOTIENT_MODULE_SMUL_INVARIANT_IMAGE,                                      *)
(* QUOTIENT_MODULE_RIGHT_COSET_IMAGE_SUBSET,                                  *)
(* QUOTIENT_MODULE_SMUL_EQ_ID_OF_ANNIHILATES,                                 *)
(* MODULE_IDEAL_POW_STABLE_ANNIHILATOR,                                       *)
(* FINITELY_GENERATED_MODULE_OF_GROUP_SUBMODULE,                              *)
(* MODULE_IDEAL_POW_STABLE_POWER_ANNIHILATED.                                 *)
(*                                                                            *)
(* Eisenstein helpers (top-level): RING_HOMOMORPHISM_EISENSTEIN_SYSTEM_EVAL,  *)
(* FIELD_EXTENSION_MODULAR_FUNCTION_FIELD_BAR,                                *)
(* GALOIS_GROUP_JZERO_HOMOMORPHISM, EISENSTEIN_MAXIMAL_IDEAL_MAXIMAL,         *)
(* EISENSTEIN_QUOTIENT_RATIONAL_HECKE_STABLE,                                 *)
(* EISENSTEIN_QUOTIENT_ANNIHILATOR_OUTSIDE_MAXIMAL_IDEAL.                     *)
(*                                                                            *)
(* One copy: FIELD_EXTENSION_MODULAR_FUNCTION_FIELD_BAR is the local let      *)
(* mfb_field of SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR          *)
(* (FLT/jzerohecke.ml) as a top-level theorem under a new name;               *)
(* GALOIS_GROUP_JZERO_HOMOMORPHISM reuses a subgoal proof of the same         *)
(* theorem.                                                                   *)
(* ========================================================================== *)
(* Pruned for this repository: 2 of the 34 theorems of this file are kept.   *)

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
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "Library/pidmodules.ml";;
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
needs "Library/integer.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/conjugate_ideals.ml";;
needs "ANT/quadratic_ideals.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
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
needs "Library/matrix_groups.ml";;
needs "Library/group_cohomology.ml";;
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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/jzerohecke.ml";;
needs "FLT/modcurve_eigenideal.ml";;
needs "FLT/mf_heckeproj.ml";;
needs "FLT/jzerocuspdiv.ml";;
needs "FLT/localfield_units.ml";;

let eisquotient_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Definitions (jkummer_row with group_pow (q EXP m)).                       *)
(* ------------------------------------------------------------------------- *)

let eisenstein_maximal_ideal = new_definition
 `eisenstein_maximal_ideal N p =
        {t | t IN ring_carrier hecke_alg /\
             &p divides
             poly_extend (integer_ring,integer_ring) (ring_of_int integer_ring)
                         (eisenstein_system N) t}`;;

(* ------------------------------------------------------------------------- *)
(* Eisenstein helpers.                                                       *)
(* ------------------------------------------------------------------------- *)

let FIELD_EXTENSION_MODULAR_FUNCTION_FIELD_BAR = prove
 (`!(k:B ring) (h:real->B) n.
      field k
      ==> field_extension (k,modular_function_field_bar k h n)
                          (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
  REWRITE_TAC[field_extension; modular_function_field_bar;
              laurent_base_change] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
  REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (k,laurent_field k) (laurent_const (k:B ring))` THEN
    REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!c:B. c IN ring_carrier k
            ==> laurent_coeff k (&0:int) (laurent_const k c) = c`
     (fun th -> ASM_MESON_TAC[th]) THEN
    ASM_SIMP_TAC[]]);;

let GALOIS_GROUP_JZERO_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) n sg.
        field k /\ ring_homomorphism(rational_field,k) h /\
        sg IN group_carrier(galois_group (rational_field,k) h)
        ==> group_homomorphism (jzero k h n,jzero k h n)
             (IMAGE (frag_extend
                      (frag_of o IMAGE (laurent_coeffmap (k,k) sg))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_automorphism (k:B ring) sg` ASSUME_TAC THENL
   [UNDISCH_TAC
     `sg IN group_carrier(galois_group (rational_field,k) (h:real->B))` THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:B ring,k) sg` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[jzero] THEN MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN
  EXISTS_TAC `sg:B->B` THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_MODULAR_FUNCTION_FIELD_BAR] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[modular_function_field_bar] THEN
    MATCH_MP_TAC LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST]]);;

the_interface := eisquotient_saved_interface;;
