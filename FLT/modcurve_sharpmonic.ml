(* ========================================================================= *)
(* Monic Laurent series of a given order, and the sharp unit series.         *)
(*                                                                           *)
(* is_monic_of_order k f m: f is a nonzero element of k((q)) of order m      *)
(* whose coefficient of q^m is 1. For l <> 0 the sharp unit series of level  *)
(* l of FLT/modcurve_unitseries.ml is monic of order -K with                 *)
(* K = (l - 1) DIV sharp_index l                                             *)
(* (IS_MONIC_OF_ORDER_SHARP_UNIT_SERIES): it is q^(-K) * P / P(q^l) with P a *)
(* power series of constant term 1 (a power of the Dedekind eta unit).       *)
(*                                                                           *)
(* General lemmas: the coefficient of z * w at ord z + ord w is the product  *)
(* of the leading coefficients (LAURENT_COEFF_MUL_ORD), the order from the   *)
(* coefficients (LRE_ORD_UNIQUE), the coefficients of a shifted power        *)
(* series over Q (LAURENT_OF_RATIONAL_SHIFT), the constant terms of powers   *)
(* of power series (RPOWSER_POW_COEFF_0) and of the Dedekind eta unit        *)
(* (DEDEKIND_ETA_UNIT_0), and the order and leading coefficient of the sharp *)
(* unit series (SHARP_UNIT_SERIES_ORD_COEFF).                                *)
(*                                                                           *)
(* One new constant: is_monic_of_order. The file needs                       *)
(* FLT/modcurve_unitseries.ml.                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 6 theorems of this file are kept.    *)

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
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_unitseries.ml";;
type_invention_error := true;;

let modcurve_sharpmonic_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Constant terms of powers of power series and of the eta unit.             *)
(* ------------------------------------------------------------------------- *)

let RPOWSER_POW_COEFF_0 = prove
 (`!(a:num->real) n. a 0 = &1 ==> rpowser_pow a n 0 = &1`,
  GEN_TAC THEN INDUCT_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[rpowser_pow; rpowser_mul; NUMSEG_SING; SUM_SING; SUB_0] THEN
  REAL_ARITH_TAC);;

let DEDEKIND_ETA_UNIT_0 = prove
 (`dedekind_eta_unit 0 = &1`,
  REWRITE_TAC[dedekind_eta_unit; eta_partial]);;

(* ------------------------------------------------------------------------- *)
(* Orders and leading coefficients of Laurent series.                        *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_MUL_ORD = prove
 (`!(k:A ring) z w.
        field k /\ z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k) /\
        ~(z = ring_0(laurent_field k)) /\ ~(w = ring_0(laurent_field k))
        ==> laurent_coeff k (laurent_ord k z + laurent_ord k w)
             (ring_mul (laurent_field k) z w) =
            ring_mul k (laurent_coeff k (laurent_ord k z) z)
                       (laurent_coeff k (laurent_ord k w) w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ORD) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = laurent_ord k (z:((1->num)->A)#((1->num)->A)->bool)` THEN
  ABBREV_TAC `b = laurent_ord k (w:((1->num)->A)#((1->num)->A)->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "z")) THEN
  ABBREV_TAC `n = num_of_int(abs a + abs b)` THEN
  SUBGOAL_THEN `--(&n) <= (a:int) /\ --(&n) <= (b:int)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&n = abs a + abs b:int` MP_TAC THENL
     [EXPAND_TAC "n" THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC;
      INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[RIGHT_FORALL_IMP_THM]
   (ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
            `w:((1->num)->A)#((1->num)->A)->bool`; `n:num`]
    LAURENT_COEFF_MUL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `j:int` THEN
    DISCH_TAC THENL
     [REMOVE_THEN "z" MATCH_MP_TAC; REMOVE_THEN "w" MATCH_MP_TAC] THEN
    ASM_INT_ARITH_TAC;
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sum k {j | --(&n) <= j /\ j <= (a + b) + &n}
      (\j. ring_mul k (laurent_coeff k j z)
                      (laurent_coeff k ((a + b) - j) w)) =
    ring_sum k {j | --(&n) <= j /\ j <= (a + b) + &n}
      (\j. if j = a
           then ring_mul k (laurent_coeff k a z) (laurent_coeff k b w)
           else ring_0 (k:A ring))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
    BETA_TAC THEN COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[INT_ARITH `(a + b) - a:int = b`]; ALL_TAC] THEN
    SUBGOAL_THEN `j < a \/ (a + b) - j < b:int` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~(j:int = a)` THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[RING_MUL_LZERO; LAURENT_COEFF_IN_CARRIER];
      ASM_SIMP_TAC[RING_MUL_RZERO; LAURENT_COEFF_IN_CARRIER]];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
  SUBGOAL_THEN `a <= (a + b) + &n:int` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; LAURENT_COEFF_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Monic Laurent series and the sharp unit series.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := modcurve_sharpmonic_saved_interface;;
