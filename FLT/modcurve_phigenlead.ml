(* ========================================================================= *)
(* Leading and vanishing coefficients of the product polynomial              *)
(* laurent_phiprod k l (modular_phiconj k l c) = prod_{i <= l} (X - f_i),    *)
(* whose roots are the l + 1 conjugates f_0 = j(q^(l^2)) and                 *)
(* f_(b+1) = j(c^b q) of j (MODULAR_PHICONJ_0, MODULAR_PHICONJ_SUC): its     *)
(* coefficients of positive degree have pole order at most l^2 + l - 1, so   *)
(* their q^-m coefficients vanish for m >= l^2 + l, and for a primitive      *)
(* l-th root of unity c the q^-(l^2 + l) coefficient of its constant term    *)
(* is 1. General lemmas: pole orders and leading coefficients of products    *)
(* of Laurent series, the constant term of laurent_phiprod, and the product  *)
(* of the -(u^b), b < l, for u of prime order l.                             *)
(*                                                                           *)
(* The file needs FLT/modcurve_phigencoeff.ml.                               *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 10 theorems of this file is kept.    *)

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
needs "FLT/modcurve_phigenconj.ml";;
needs "FLT/modcurve_phigendesc.ml";;
needs "FLT/modcurve_phigencoeff.ml";;

let modcurve_phigenlead_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Leading coefficients of products of Laurent series.                       *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_MUL_POLEORDER_LEAD = prove
 (`!(k:A ring) f g m n.
        field k /\ f IN ring_carrier(laurent_field k) /\
        g IN ring_carrier(laurent_field k) /\
        laurent_poleorder_le k f m /\ laurent_poleorder_le k g n
        ==> laurent_coeff k (--(&(m + n):int))
                          (ring_mul (laurent_field k) f g) =
            ring_mul k (laurent_coeff k (--(&m:int)) f)
                       (laurent_coeff k (--(&n:int)) g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LAURENT_POLEORDER_LE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:((1->num)->A)#((1->num)->A)->bool`;
                 `g:((1->num)->A)#((1->num)->A)->bool`; `m + n:num`;
                 `--(&(m + n):int):int`] LAURENT_COEFF_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `j:int` THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    MP_TAC(ISPEC `m:num` INT_POS) THEN MP_TAC(ISPEC `n:num` INT_POS) THEN
    INT_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k {--(&m:int):int}
      (\j. ring_mul k
            (laurent_coeff k j (f:((1->num)->A)#((1->num)->A)->bool))
            (laurent_coeff k (--(&(m + n):int) - j)
               (g:((1->num)->A)#((1->num)->A)->bool)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_SING; IN_ELIM_THM] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
      MP_TAC(ISPEC `m:num` INT_POS) THEN MP_TAC(ISPEC `n:num` INT_POS) THEN
      INT_ARITH_TAC;
      X_GEN_TAC `j:int` THEN STRIP_TAC THEN
      FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP (INT_ARITH
        `~(j:int = a) ==> j < a \/ a < j`)) THENL
       [ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN
        ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER];
        SUBGOAL_THEN `--(&(m + n):int) - j < --(&n:int):int`
          (fun th -> ASM_SIMP_TAC[th]) THENL
         [UNDISCH_TAC `--(&m:int) < j:int` THEN
          REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
          MATCH_MP_TAC RING_MUL_RZERO THEN
          ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER]]]];
    REWRITE_TAC[RING_SUM_SING] THEN
    ASM_SIMP_TAC[RING_MUL; LAURENT_COEFF_IN_CARRIER] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The leading coefficient of the constant term.                             *)
(* ------------------------------------------------------------------------- *)

the_interface := modcurve_phigenlead_saved_interface;;
