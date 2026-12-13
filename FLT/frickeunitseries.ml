(* ========================================================================== *)
(* The Fricke involution of the full level-l function field on the modular    *)
(* unit series, and its restriction along the Hecke maps on places.          *)
(* The full level-l function field is x0_function_field_full rational_field  *)
(* l (Laurent series over Q, rational_field real-typed); the multiple l^12   *)
(* u^-1 is ring_mul with laurent_const (&l pow 12); places are valuation     *)
(* subrings W (curve_place), the action of an automorphism on a place is     *)
(* IMAGE, and the restriction of W along g is the preimage set {x | x IN     *)
(* ring_carrier F /\ g x IN W} (as in FLT/jzerocuspdiv.ml).                  *)
(* Two theorems (FRICKE_INVOLUTION_FULL_MODULAR_UNIT_SERIES,                 *)
(* RESTRICT_ALONG_HECKE_BETA_BAR_FRICKE_INVOLUTION_BAR_SMUL); no general     *)
(* lemmas; no new definitions; no copies. Numeral priority: real,            *)
(* pinned after the needs; prioritize_real at the end, then the interface     *)
(* is restored.                                                               *)
(* ========================================================================== *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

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
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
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
needs "Elliptic/ecjinv.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "FLT/modcurve_frickejline.ml";;
needs "FLT/modcurve_frickefullqexp.ml";;
needs "FLT/modcurve_unitseries.ml";;
needs "FLT/mf_deltadiag.ml";;
needs "FLT/mf_constredgauss.ml";;
needs "FLT/modcurve_unitseriesfield.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_bcconstants.ml";;
needs "FLT/jzerohecke.ml";;
needs "FLT/curveplace.ml";;

let frickeunitseries_saved_interface = !the_interface;;

prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* FRICKE_INVOLUTION_FULL_MODULAR_UNIT_SERIES: for a prime l the Fricke      *)
(* involution maps the modular unit series u = Delta(z) / Delta(l z) to      *)
(* l^12 u^-1. Proof: the q-expansion criterion                               *)
(* FRICKE_INVOLUTION_FULL_EQ_OF_HASSUM_OF_GAMMA0_INVARIANT with the          *)
(* Gamma0(l)-invariant function Delta(z) / Delta(l z).                       *)
(* -------------------------------------------------------------------------- *)
let FRICKE_INVOLUTION_FULL_MODULAR_UNIT_SERIES = prove
 (`!l. prime l /\
       modular_unit_series l IN
       ring_carrier(x0_function_field_full rational_field l)
       ==> fricke_involution_full l (modular_unit_series l) =
           ring_mul (laurent_field rational_field)
            (laurent_const rational_field ((&l:real) pow 12))
            (ring_inv (laurent_field rational_field) (modular_unit_series l))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((l:num) = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MATCH_MP_TAC FRICKE_INVOLUTION_FULL_EQ_OF_HASSUM_OF_GAMMA0_INVARIANT THEN
  EXISTS_TAC `\z. modular_discriminant z /
      modular_discriminant(fractional_linear
                           (ring_mat2 (&l) (&0) (&0) (&1):int^2^2) z)`
      THEN
  ASM_SIMP_TAC[MODULAR_UNIT_SERIES_IN_CARRIER;
               HASSUM_MODULAR_UNIT_SERIES_QPARAM;
               DISCRIMINANT_DIV_DISCRIMINANT_HECKE_DIAG_MATRIX_SMUL] THEN
  SUBGOAL_THEN
   `laurent_const rational_field ((&l:real) pow 12) IN
    ring_carrier(laurent_field rational_field) /\
    ring_inv (laurent_field rational_field) (modular_unit_series l) IN
    ring_carrier(laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[LAURENT_CONST; FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                   RATIONAL_CLOSED];
      MATCH_MP_TAC RING_INV THEN ASM_SIMP_TAC[MODULAR_UNIT_SERIES_IN_CARRIER]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; LAURENT_COEFF_CONST_MUL; FIELD_RATIONAL_FIELD;
               IN_RATIONAL_FIELD; RATIONAL_CLOSED; RATIONAL_FIELD_CLAUSES;
               HASSUM_SMUL_MODULAR_UNIT_SERIES_INV_QPARAM]);;

(* -------------------------------------------------------------------------- *)
(* RESTRICT_ALONG_HECKE_BETA_BAR_FRICKE_INVOLUTION_BAR_SMUL: restricting the *)
(* Fricke image of a place W along the Hecke map beta gives the restriction  *)
(* of W along alpha. Stated for any field l with h : Q -> l.                 *)
(* -------------------------------------------------------------------------- *)

prioritize_real();;

the_interface := frickeunitseries_saved_interface;;
