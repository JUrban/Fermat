(* ========================================================================= *)
(* The Fricke involution of the full function field of X0(n) over Q:         *)
(* Galois membership, uniqueness, involution and inverse.                    *)
(*                                                                           *)
(* fricke_involution_full n (FLT/modcurve_mazurff.ml) is                     *)
(* a chosen automorphism of x0_function_field_full rational_field n over Q   *)
(* mapping j(q^a) to j(q^b) whenever a * b = n with a, b <> 0                *)
(* (is_fricke_aut_full), or the identity when there is none. Here: it is     *)
(* always in the Galois group; it is a Fricke automorphism when one exists;  *)
(* for n <> 0 it is an involution of the field, it is the only Fricke        *)
(* automorphism in the Galois group (the elements of the Galois group are    *)
(* the identity off the carrier, so this is equality of functions), and it   *)
(* is its own inverse (inverse = group_inv of the Galois group).             *)
(* The file needs FLT/modcurve_mazurff.ml. No new constants.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 5 theorems of this file are kept.    *)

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
needs "FLT/modcurve_mazurff.ml";;
type_invention_error := true;;

let modcurve_frickefull_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Helpers: Galois membership and the Fricke property.                       *)
(* ------------------------------------------------------------------------- *)

(* fricke_involution_full n is in the Galois group of                        *)
(* x0_function_field_full rational_field n over Q (for every n).             *)
let FRICKE_INVOLUTION_FULL_GALOIS = prove
 (`!n. fricke_involution_full n IN
       group_carrier
        (galois_group
          (rational_field,x0_function_field_full rational_field n)
          (laurent_const rational_field))`,
  GEN_TAC THEN REWRITE_TAC[fricke_involution_full] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN SIMP_TAC[];
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; PERMUTES_I;
                RING_AUTOMORPHISM_I; I_THM]]);;

(* When the Galois group has a Fricke automorphism,                          *)
(* fricke_involution_full n is one.                                          *)
let IS_FRICKE_AUT_FULL_FRICKE_INVOLUTION_FULL = prove
 (`!n. (?s. s IN group_carrier
                  (galois_group
                    (rational_field,x0_function_field_full rational_field n)
                    (laurent_const rational_field)) /\
            is_fricke_aut_full n s)
       ==> is_fricke_aut_full n (fricke_involution_full n)`,
  GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[fricke_involution_full] THEN
  FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN SIMP_TAC[]);;

(* For n <> 0, fricke_involution_full n is                                   *)
(* an involution of x0_function_field_full rational_field n.                 *)
let FRICKE_INVOLUTION_FULL_APPLY_APPLY = prove
 (`!n x. ~(n = 0) /\
         x IN ring_carrier(x0_function_field_full rational_field n)
         ==> fricke_involution_full n (fricke_involution_full n x) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[fricke_involution_full] THEN
  COND_CASES_TAC THEN REWRITE_TAC[I_THM] THEN
  FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
  SPEC_TAC(`@s:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
      real)#((1->num)->real)->bool).
              s IN group_carrier
                (galois_group
                  (rational_field,x0_function_field_full rational_field n)
                  (laurent_const rational_field)) /\
              is_fricke_aut_full n
                  s`,`s:(((1->num)->real)#((1->num)->real)->bool)->(((1->
                  num)->real)#((1->num)->real)->bool)`) THEN
  X_GEN_TAC
      `s:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
      num)->real)->bool)` THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; is_fricke_aut_full] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(x0_function_field_full rational_field n,
                      x0_function_field_full rational_field n)
                          (s:(((1->num)->real)#((1->num)->real)->bool)->(((1->
                          num)->real)#((1->num)->real)->bool))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `x0_function_field_full rational_field n`;
                 `(s:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->
                     real)#((1->num)->real)->bool)) o s`;
                     `I:(((1->num)->real)#((1->num)->real)->bool)->(((1->
                     num)->real)#((1->num)->real)->bool)`]
    X0_FUNCTION_FIELD_FULL_HOM_EXT) THEN
  REWRITE_TAC[o_THM; I_THM; RING_HOMOMORPHISM_I] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `x0_function_field_full rational_field n` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `d:num` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `e:num`)) THEN
    SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN
     `s(laurent_qexpand rational_field d (modular_jq rational_field)) =
      laurent_qexpand rational_field e (modular_jq rational_field) /\
      s(laurent_qexpand rational_field e (modular_jq rational_field)) =
      laurent_qexpand rational_field d (modular_jq rational_field)`
    (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[MULT_SYM];
    DISCH_THEN(MP_TAC o SPEC `x:((1->num)->real)#((1->num)->real)->bool`) THEN
        ASM_REWRITE_TAC[]]);;

the_interface := modcurve_frickefull_saved_interface;;
