(* ========================================================================== *)
(* The modular polynomial phi_two vanishes at (j, j(q^2)): the evaluation of  *)
(* phi_two at the q-expansion of j and of j(q^2) in the Laurent field over Q  *)
(* is zero. A monic polynomial of degree psi(N) killing (j, j(q^N)) exists    *)
(* for every N > 0 (EXISTS_MONIC_DEG_EVAL_AT_J_JQN_EQ_0, the construction of  *)
(* EXISTS_MONIC_EVAL_AT_J_JQN_EQ_0 with its degree kept), and for N = 2 it is *)
(* phi_two by MODULAR_POLYNOMIAL_DATA_PHI_EQ_PHI_TWO. No new constants.       *)
(* ========================================================================== *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

let modcurve_phitwoeval_saved_interface = !the_interface;;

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
needs "FLT/modcurve_jqnmonic.ml";;
needs "FLT/modcurve_phitwoeq.ml";;

prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* EXISTS_MONIC_DEG_EVAL_AT_J_JQN_EQ_0: for N > 0 some monic integer         *)
(* bivariate polynomial of degree psi(N) vanishes at (j, j(q^N)).            *)
(* -------------------------------------------------------------------------- *)
let EXISTS_MONIC_DEG_EVAL_AT_J_JQN_EQ_0 = prove
 (`!N. ~(N = 0)
       ==> ?ph:(1->num)->(1->num)->int.
             ph IN
             ring_carrier(poly_ring (poly_ring integer_ring (:1)) (:1)) /\
             monic (poly_ring integer_ring (:1)) ph /\
             poly_deg (poly_ring integer_ring (:1)) ph = dedekind_psi N /\
             poly_extend
              (poly_ring integer_ring (:1),laurent_field rational_field)
              (poly_extend (integer_ring,laurent_field rational_field)
                 (ring_of_int (laurent_field rational_field))
                 (\v:1. modular_jq rational_field))
              (\v:1. laurent_qexpand rational_field N
                       (modular_jq rational_field))
              ph = ring_0 (laurent_field rational_field)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `N:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `c:num->num->int`; `m:num`]
    EXISTS_INT_BIVAR_LAURENT_ZPOLY2) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ph:(1->num)->(1->num)->int` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ r ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `coeff (dedekind_psi N) (ph:(1->num)->(1->num)->int) =
      poly_1 integer_ring`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
      ASM_REWRITE_TAC[COEFF_POLY_1; INTEGER_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. dedekind_psi N < a
          ==> coeff a (ph:(1->num)->(1->num)->int) = poly_0 integer_ring`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN
      ASM_SIMP_TAC[COEFF_POLY_0; INTEGER_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_deg (poly_ring integer_ring (:1))
               (ph:(1->num)->(1->num)->int) = dedekind_psi N`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`poly_ring integer_ring (:1)`;
                     `ph:(1->num)->(1->num)->int`; `dedekind_psi N`]
        POLY_DEG_EQ_COEFF_EQ) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[POLY_RING] THEN CONJ_TAC THENL
       [GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
        REWRITE_TAC[NOT_LE] THEN ASM_SIMP_TAC[];
        DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_POLY_1; COEFF_POLY_0;
                    INTEGER_RING; NOT_FORALL_THM] THEN
        EXISTS_TAC `0` THEN REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ]];
      ASM_REWRITE_TAC[monic; POLY_RING]];
    MP_TAC(ISPEC `rational_field` MODULAR_JQ) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_qexpand rational_field N (modular_jq rational_field) IN
      ring_carrier(laurent_field rational_field)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[LAURENT_QEXPAND; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* PHI_TWO_EVAL2_EVAL_AT_J_JQN_TWO_EQ_0: phi_two(j, j(q^2)) = 0 in the       *)
(* Laurent field over Q.                                                     *)
(* -------------------------------------------------------------------------- *)

the_interface := modcurve_phitwoeval_saved_interface;;
