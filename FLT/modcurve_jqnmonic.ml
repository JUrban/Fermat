(* ========================================================================== *)
(* A monic integer relation between j and j(q^N): for N nonzero there is an  *)
(* integer polynomial in two variables, monic in the first, vanishing at (j, *)
(* j(q^N)) over Q (EXISTS_MONIC_EVAL_AT_J_JQN_EQ_0). The file needs          *)
(* FLT/modcurve_phigenirred.ml. No new constants.                            *)
(* ========================================================================== *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

let modcurve_jqnmonic_saved_interface = !the_interface;;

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
needs "FLT/modcurve_phigenirred.ml";;

prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* EXISTS_INT_BIVAR_LAURENT_ZPOLY2: general: for integer coefficients c a b   *)
(* vanishing when a or b exceeds m, there is an integer polynomial ph in two  *)
(* variables (a polynomial over the polynomials over the integers) with these *)
(* coefficients whose evaluation at Laurent series x, y over a field k is     *)
(* laurent_zpoly2 k c m x y (EXISTS_UNIVARIATE_POLY_COEFFS of                 *)
(* FLT/modcurve_phigenirred.ml).                                              *)
(* -------------------------------------------------------------------------- *)
let EXISTS_INT_BIVAR_LAURENT_ZPOLY2 = prove
 (`!(k:A ring) (c:num->num->int) m.
        field k /\ (!a b. m < a \/ m < b ==> c a b = &0)
        ==> ?ph:(1->num)->(1->num)->int.
              ph IN
              ring_carrier(poly_ring (poly_ring integer_ring (:1)) (:1)) /\
              (!a b. coeff b (coeff a ph) = c a b) /\
              (!x y. x IN ring_carrier(laurent_field k) /\
                     y IN ring_carrier(laurent_field k)
                     ==> poly_extend
                          (poly_ring integer_ring (:1),laurent_field k)
                          (poly_extend (integer_ring,laurent_field k)
                             (ring_of_int (laurent_field k)) (\v:1. x))
                          (\v:1. y) ph =
                         laurent_zpoly2 k c m x y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?rw:num->(1->num)->int. !a.
      rw a IN ring_carrier(poly_ring integer_ring (:1)) /\
      !b. coeff b (rw a) = c a b`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `a:num` THEN
    MP_TAC(ISPECL [`integer_ring`; `(c:num->num->int) a`; `m:num`]
      EXISTS_UNIVARIATE_POLY_COEFFS) THEN
    REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. m < a ==> (rw:num->(1->num)->int) a =
                  ring_0(poly_ring integer_ring (:1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[POLY_RING] THEN
    ONCE_REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
    ASM_REWRITE_TAC[COEFF_POLY_0; INTEGER_RING] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring integer_ring (:1)`; `rw:num->(1->num)->int`;
                 `m:num`] EXISTS_UNIVARIATE_POLY_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ph:(1->num)->(1->num)->int` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:((1->num)->A)#((1->num)->A)->bool`;
                       `y:((1->num)->A)#((1->num)->A)->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(integer_ring,laurent_field k)
                 (ring_of_int(laurent_field(k:A ring)))` ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]; ALL_TAC] THEN
  ABBREV_TAC `g = poly_extend (integer_ring,laurent_field(k:A ring))
                    (ring_of_int (laurent_field k))
                    (\v:1. (x:((1->num)->A)#((1->num)->A)->bool))` THEN
  SUBGOAL_THEN `ring_homomorphism(poly_ring integer_ring (:1),
                 laurent_field(k:A ring))
                 (g:((1->num)->int)->((1->num)->A)#((1->num)->A)->bool)`
                     ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (g:((1->num)->int)->((1->num)->A)#((1->num)->A)->bool)((rw:num->(1
       ->num)->int) a) =
        ring_sum (laurent_field k) (0..m)
         (\b. ring_mul (laurent_field k)
               (laurent_const k (ring_of_int k (c a b)))
               (ring_pow (laurent_field(k:A ring))
                 (x:((1->num)->A)#((1->num)->A)->bool) b))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num` THEN EXPAND_TAC "g" THEN
    MP_TAC(ISPECL [`integer_ring`; `laurent_field(k:A ring)`;
      `ring_of_int(laurent_field(k:A ring))`;
      `\v:1. (x:((1->num)->A)#((1->num)->A)->bool)`;
      `(rw:num->(1->num)->int) a`; `m:num`] POLY_EXTEND_UNIVARIATE_LE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC POLY_DEG_LE_COEFF THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL];
        ASM_REWRITE_TAC[INTEGER_RING] THEN ASM_MESON_TAC[NOT_LT]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`;
                   `laurent_const(k:A ring)`] RING_HOMOMORPHISM_RING_OF_INT)
                       THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring integer_ring (:1)`; `laurent_field(k:A ring)`;
    `g:((1->num)->int)->((1->num)->A)#((1->num)->A)->bool`;
    `\v:1. (y:((1->num)->A)#((1->num)->A)->bool)`;
    `ph:(1->num)->(1->num)->int`; `m:num`] POLY_EXTEND_UNIVARIATE_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC POLY_DEG_LE_COEFF THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL];
      ASM_SMT_TAC[NOT_LT]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[LAURENT_ZPOLY2]);;

(* -------------------------------------------------------------------------- *)
(* EXISTS_MONIC_EVAL_AT_J_JQN_EQ_0: for N nonzero there is an integer         *)
(* polynomial ph in two variables, monic in the outer variable, with ph(j,    *)
(* j(q^N)) = 0 over Q (the modular polynomial of                             *)
(* FLT/modcurve_phigenirred.ml, through EXISTS_INT_BIVAR_LAURENT_ZPOLY2).    *)
(* -------------------------------------------------------------------------- *)

the_interface := modcurve_jqnmonic_saved_interface;;
