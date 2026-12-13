(* ========================================================================= *)
(* The q-expansion of the modular unit Delta(q)/Delta(q^l) lies in the       *)
(* function field of X0(l).                                                  *)
(* DELTA_SERIES_IN_CARRIER and MODULAR_UNIT_SERIES_IN_CARRIER: the delta     *)
(* series and, for N <> 0, the unit series modular_unit_series N are         *)
(* Laurent series over Q (the local lemmas of                                *)
(* HASSUM_SMUL_MODULAR_UNIT_SERIES_QPARAM in FLT/modcurve_unitseries.ml,     *)
(* promoted to top-level theorems).                                          *)
(* MODULAR_UNIT_SERIES_MEM_MODULAR_FUNCTION_FIELD: for a prime l the unit    *)
(* series lies in x0_function_field rational_field l, by                     *)
(* MEM_MODULAR_FUNCTION_FIELD_OF_HASSUM_OF_GAMMA0_INVARIANT applied to       *)
(* F(z) = Delta(z)/Delta(l z), its q-expansion at infinity and l^12 times    *)
(* the inverse series at the cusp 0 (HASSUM_MODULAR_UNIT_SERIES_QPARAM,      *)
(* HASSUM_SMUL_MODULAR_UNIT_SERIES_INV_QPARAM), and its Gamma0(l)            *)
(* invariance (DISCRIMINANT_DIV_DISCRIMINANT_HECKE_DIAG_MATRIX_SMUL).        *)
(* The file needs FLT/modcurve_jqfield.ml, FLT/modcurve_unitseries.ml,       *)
(* FLT/mf_deltadiag.ml and FLT/modcurve_basechangefix.ml.                    *)
(* No new definitions, overloads or infix. Numeral priority:                 *)
(* real, pinned after the needs; the interface is restored at the end.       *)
(* ========================================================================= *)

type_invention_error := false;;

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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/sqrt.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_jqfield.ml";;
needs "FLT/modcurve_unitseries.ml";;
needs "FLT/mf_deltadiag.ml";;
needs "FLT/modcurve_basechangefix.ml";;

type_invention_error := true;;

let modcurve_unitseriesfield_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The delta series and the unit series are Laurent series over Q.           *)
(* ------------------------------------------------------------------------- *)

let DELTA_SERIES_IN_CARRIER = prove
 (`delta_series IN ring_carrier(laurent_field rational_field)`,
  MP_TAC(ISPECL [`rational_field`;
                 `\i:int. if &1 <= i
                          then rpowser_pow dedekind_eta_unit 24
                                 (num_of_int(i - &1))
                          else &0`; `&1:int`] LAURENT_OF) THEN
  REWRITE_TAC[GSYM delta_series; FIELD_RATIONAL_FIELD;
              RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
  BETA_TAC THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RATIONAL_NUM] THEN
    MESON_TAC[RATIONAL_INTEGER; RPOWSER_POW_INTEGER;
              DEDEKIND_ETA_UNIT_INTEGER];
    SIMP_TAC[GSYM INT_NOT_LE]]);;

let MODULAR_UNIT_SERIES_IN_CARRIER = prove
 (`!N. ~(N = 0)
       ==> modular_unit_series N IN
           ring_carrier(laurent_field rational_field)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
    `delta_series_n N IN ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `N:num`;
     `delta_series`] LAURENT_QEXPAND) THEN
    ASM_SIMP_TAC[delta_series_n; FIELD_RATIONAL_FIELD; DELTA_SERIES_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[modular_unit_series; RING_MUL; RING_INV;
               DELTA_SERIES_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The unit series lies in the function field of X0(l).                      *)
(* ------------------------------------------------------------------------- *)

(* The unit series is in the function field.                               *)
let MODULAR_UNIT_SERIES_MEM_MODULAR_FUNCTION_FIELD = prove
 (`!l. prime l
       ==> modular_unit_series l IN
           ring_carrier(x0_function_field rational_field l)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_unit_series l IN ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_UNIT_SERIES_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (laurent_field rational_field) (modular_unit_series l) IN
    ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `((&l pow 12):real) IN ring_carrier rational_field`
  ASSUME_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    MESON_TAC[RATIONAL_POW; RATIONAL_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. laurent_coeff rational_field m
          (ring_mul (laurent_field rational_field)
             (laurent_const rational_field ((&l pow 12):real))
             (ring_inv (laurent_field rational_field)
                (modular_unit_series l))) =
        ((&l pow 12):real) *
        laurent_coeff rational_field m
          (ring_inv (laurent_field rational_field) (modular_unit_series l))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFF_CONST_MUL_FIELD; FIELD_RATIONAL_FIELD] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES]; ALL_TAC] THEN
  MATCH_MP_TAC MEM_MODULAR_FUNCTION_FIELD_OF_HASSUM_OF_GAMMA0_INVARIANT
  THEN
  EXISTS_TAC
   `ring_mul (laurent_field rational_field)
      (laurent_const rational_field ((&l pow 12):real))
      (ring_inv (laurent_field rational_field) (modular_unit_series l))` THEN
  EXISTS_TAC `\z. modular_discriminant z /
      modular_discriminant(fractional_linear
                           (ring_mat2 (&l) (&0) (&0) (&1):int^2^2) z)`
      THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL; LAURENT_CONST; FIELD_RATIONAL_FIELD;
               HASSUM_MODULAR_UNIT_SERIES_QPARAM;
               HASSUM_SMUL_MODULAR_UNIT_SERIES_INV_QPARAM;
               DISCRIMINANT_DIV_DISCRIMINANT_HECKE_DIAG_MATRIX_SMUL]);;

the_interface := modcurve_unitseriesfield_saved_interface;;
