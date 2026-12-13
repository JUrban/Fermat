(* ========================================================================= *)
(* FLT/modcurve_sumordjbar.ml: over an algebraically closed field k with a   *)
(* ring homomorphism h from the rationals, the zeros of jbar - j0 on the     *)
(* base change of the full modular function field of                         *)
(* level N have total multiplicity psi(N). As in                             *)
(* FLT/modcurve_jbarorddich.ml: jbar is laurent_coeffmap (rational_field,k)  *)
(* h (modular_jq rational_field) (MODULAR_JBAR), the base change is          *)
(* modular_function_field_bar k h N, places are the w with curve_place (k,F) *)
(* (laurent_const k) w, the order at v is curve_ord F v, the set S is FINITE *)
(* and the sum is isum. Every place has degree 1                             *)
(* (MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE). Route: the zero            *)
(* divisor of jbar - j0 (CURVE_ZERO_DIVISOR_EXISTS) has degree [F : k(jbar)] *)
(* (CURVE_ZERO_DIVISOR_DEGREE_GEN), which is psi(N) by                       *)
(* RELFINRANK_LAURENT_BASE_CHANGE_MODULAR_FUNCTION_FIELD_FULL and            *)
(* X0_FUNCTION_FIELD_FULL_DEGREE_OVER_JQ_GEN. General lemma (top-level):     *)
(* MODULAR_FUNCTION_FIELD_BAR_DEGREE_OVER_JBAR. No new definitions,          *)
(* overloads or infixes.                                                     *)
(* Numeral priority: num, pinned after the needs; prioritize_real at the     *)
(* end, then the interface restored.                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)


type_invention_error := false;;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
needs "Multivariate/vectors.ml";;
needs "Library/permutations.ml";;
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
needs "Multivariate/lpspaces.ml";;
needs "100/green.ml";;
needs "100/perfect.ml";;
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
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral_primes.ml";;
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
needs "Algebra/kahler.ml";;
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
needs "100/sqrt.ml";;
needs "100/fourier.ml";;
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
needs "Algebra/hopf.ml";;
needs "FLT/modcurve_socketdeg.ml";;
needs "FLT/modcurve_bcfulldeg.ml";;
let modcurve_sumordjbar_saved_interface = !the_interface;;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General: the base change F of the full modular function field of level    *)
(* N to a field k with Q -> k has degree psi(N) over k(jbar), with k(jbar)   *)
(* the subfield of F generated by jbar and the constants.                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNCTION_FIELD_BAR_DEGREE_OVER_JBAR = prove
 (`!(k:B ring) (h:real->B) N.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(N = 0)
     ==> extension_degree
          (subfield_generated (modular_function_field_bar k h N)
            (laurent_coeffmap (rational_field,k) h (modular_jq rational_field)
             INSERT IMAGE (laurent_const k) (ring_carrier k)),
           modular_function_field_bar k h N) I = dedekind_psi N`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,k) (h:real->B) (modular_jq rational_field)
    INSERT IMAGE (laurent_const k) (ring_carrier k) SUBSET
    ring_carrier(modular_function_field_bar k h N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
        TRANSCENDENTAL_COEFFMAP_MODULAR_JQ_X0_FULL) THEN
      ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN
      SIMP_TAC[transcendental_over];
      MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
        MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
      ASM_SIMP_TAC[field_extension; ring_monomorphism; ring_homomorphism]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (modular_function_field_bar k h N)
     (laurent_coeffmap (rational_field,k) (h:real->B)
       (modular_jq rational_field)
      INSERT IMAGE (laurent_const k) (ring_carrier k)) =
    subfield_generated (laurent_field k)
     (laurent_coeffmap (rational_field,k) h (modular_jq rational_field)
      INSERT IMAGE (laurent_const k) (ring_carrier k))`
  SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    DISCH_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV)
     [GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_IN_SUBFIELD THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,k) (h:real->B) (modular_jq rational_field)
    INSERT IMAGE (laurent_const k) (ring_carrier k) =
    IMAGE (laurent_const k) (ring_carrier k) UNION
    {laurent_coeffmap (rational_field,k) h (modular_jq rational_field)}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[modular_function_field_bar] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`]
    RELFINRANK_LAURENT_BASE_CHANGE_MODULAR_FUNCTION_FIELD_FULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC X0_FUNCTION_FIELD_FULL_DEGREE_OVER_JQ_GEN THEN
  EXISTS_TAC `I:real->real` THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; RING_HOMOMORPHISM_I]);;

(* ------------------------------------------------------------------------- *)
(* The orders of jbar - j0 at its zeros sum to the Dedekind psi(N).          *)
(* ------------------------------------------------------------------------- *)

prioritize_real();;

the_interface := modcurve_sumordjbar_saved_interface;;
