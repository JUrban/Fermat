(* ========================================================================== *)
(* The modular unit series u = Delta / Delta(q^p) of prime level p and        *)
(* p^12 / u (its Fricke image) lie in the chart algebra,                     *)
(* the integral closure of Z[j] in F = x0_function_field_full rational_field  *)
(* p. Route: the monic relation of u over Q[j] with integral values           *)
(* (modcurve_unitrelation.ml) has integer coefficient polynomials             *)
(* (modcurve_unitrelint.ml); the integer modular polynomial makes j(q^p)      *)
(* integral over Z[j]; the Fricke involution maps j to j(q^p) and u to        *)
(* p^12 / u (frickeunitseries.ml).                                            *)
(* ========================================================================== *)

let unitserieschartalg_saved_interface = !the_interface;;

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
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ectateseries.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/sqrt.ml";;
needs "100/perfect.ml";;
needs "Elliptic/ecjinv.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
prioritize_complex();;
needs "FLT/modcurve_unitseriesint.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigen.ml";;
needs "FLT/modcurve_unitrelint.ml";;
needs "FLT/modcurve_unitseriesfield.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frickejline.ml";;
needs "FLT/modcurve_frickefullqexp.ml";;
needs "FLT/mf_levelhgauss.ml";;
type_invention_error := false;;
needs "FLT/ecdivpoly.ml";;
needs "FLT/mf_constredgauss.ml";;
needs "FLT/modcurve_frickefullnz.ml";;
needs "FLT/modcurve_heckeswapgeom.ml";;
type_invention_error := false;;
prioritize_real();;
prioritize_num();;
needs "FLT/polyrange.ml";;
prioritize_complex();;
needs "FLT/modcurve_bcconstants.ml";;
type_invention_error := false;;
needs "FLT/frickeunitseries.ml";;
needs "FLT/modcurve_frickefull.ml";;
needs "FLT/modcurve_frickefullprime.ml";;
needs "FLT/modcurve_mazurff.ml";;
needs "FLT/modcurve_phi.ml";;
needs "FLT/chartringspan.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqdvrpres.ml";;
needs "FLT/modcurve_chartalgqexp.ml";;
type_invention_error := true;;

prioritize_num();;

(* -------------------------------------------------------------------------- *)
(* General lemma: if s is a ring automorphism fixing t pointwise and s j      *)
(* is integral over the subring generated by j and t, then s maps the         *)
(* elements integral over that subring to integral elements (the one-sided    *)
(* form of INTEGRAL_ELEMENT_AUTOMORPHISM_ADJOIN_IFF of                        *)
(* modcurve_chartalgqexp.ml, without its converse hypothesis).                *)
(* -------------------------------------------------------------------------- *)
let INTEGRAL_ELEMENT_AUTOMORPHISM_ADJOIN_IMP = prove
 (`!(r:B ring) s t j b.
        ring_automorphism r s /\ t SUBSET ring_carrier r /\
        (!x. x IN t ==> s x = x) /\ j IN ring_carrier r /\
        integral_element (subring_generated r (j INSERT t),r) I (s j) /\
        integral_element (subring_generated r (j INSERT t),r) I b
        ==> integral_element (subring_generated r (j INSERT t),r) I (s b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (s:B->B) (j INSERT t) = s j INSERT t`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_CLAUSES] THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_ADJOIN_INTEGRAL_TRANS THEN
  EXISTS_TAC `(s:B->B) j` THEN ASM_REWRITE_TAC[INSERT_SUBSET] THEN
  MATCH_MP_TAC(ISPECL [`subring_generated r ((s:B->B) j INSERT t)`;
                       `r:B ring`; `I:B->B`;
                       `(s:B->B) j INSERT j INSERT t`;
                       `(s:B->B) b`]
                INTEGRAL_ELEMENT_OVER_SUBRING) THEN
  REWRITE_TAC[IMAGE_I;
              REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_MONO THEN SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> lhand(concl th) = `IMAGE (s:B->B) (j INSERT t)`)) THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_AUTOMORPHISM_SUBRING_GENERATED_IMAGE THEN
  ASM_REWRITE_TAC[INSERT_SUBSET]);;

(* -------------------------------------------------------------------------- *)
(* General lemma: over any field k and N <> 0, j(q^N) is integral over the    *)
(* subring of k((q)) generated by the integer images and j: the integer       *)
(* modular polynomial of level N (MODULAR_POLYNOMIAL_DATA_NONEMPTY) is        *)
(* monic in its second variable (RING_ZPOLY2_MONIC_ROOT_INTEGRAL).            *)
(* -------------------------------------------------------------------------- *)
let MODULAR_JQN_INTEGRAL_OVER_INT_JQ_SUBRING = prove
 (`!(k:A ring) N.
     field k /\ ~(N = 0)
     ==> integral_element
          (subring_generated (laurent_field k)
            (IMAGE (ring_of_int (laurent_field k)) (ring_carrier integer_ring)
             UNION {modular_jq k}),
           laurent_field k) I
          (laurent_qexpand k N (modular_jq k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `N:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:num->num->int`; `m:num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_ZPOLY2_MONIC_ROOT_INTEGRAL THEN
  MAP_EVERY EXISTS_TAC
   [`c:num->num->int`; `m:num`; `dedekind_psi N`;
    `modular_jq (k:A ring)`] THEN
  ASM_REWRITE_TAC[IN_UNION; IN_SING] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET; SUBSET; FORALL_IN_IMAGE;
                    RING_OF_INT];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. laurent_const k (ring_of_int k z) =
        ring_of_int (laurent_field (k:A ring)) z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `N:num`; `1`]
    MODULAR_JQ_PHI_QEXPAND) THEN
  ASM_SIMP_TAC[LAURENT_ZPOLY2; MULT_CLAUSES; ARITH_EQ; LAURENT_QEXPAND_1]);;

(* -------------------------------------------------------------------------- *)
(* The chart algebra is two_chart_chart_alg (integer_ring,F) (ring_of_int F) *)
(* {j} with F = x0_function_field_full rational_field p and j = modular_jq   *)
(* rational_field; p in F is ring_of_num F p.                                *)
(* -------------------------------------------------------------------------- *)
let MODULAR_UNIT_SERIES_MEM_CHART_ALG_FIN_INT = prove
 (`!p. prime p /\
       modular_unit_series p IN
       ring_carrier(x0_function_field_full rational_field p)
       ==> modular_unit_series p IN
           ring_carrier(two_chart_chart_alg
             (integer_ring,x0_function_field_full rational_field p)
             (ring_of_int (x0_function_field_full rational_field p))
             {modular_jq rational_field}) /\
           ring_mul (x0_function_field_full rational_field p)
            (ring_pow (x0_function_field_full rational_field p)
              (ring_of_num (x0_function_field_full rational_field p) p) 12)
            (ring_inv (x0_function_field_full rational_field p)
              (modular_unit_series p)) IN
           ring_carrier(two_chart_chart_alg
             (integer_ring,x0_function_field_full rational_field p)
             (ring_of_int (x0_function_field_full rational_field p))
             {modular_jq rational_field})`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field rational_field)` ASSUME_TAC THENL
   [SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `field(x0_function_field_full rational_field p)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[x0_function_field_full; FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int (x0_function_field_full rational_field p) =
    ring_of_int (laurent_field rational_field)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field_full; RING_OF_INT_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq rational_field IN ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [MESON_TAC[MODULAR_JQ; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq rational_field IN
    ring_carrier(x0_function_field_full rational_field p) /\
    laurent_qexpand rational_field p (modular_jq rational_field) IN
    ring_carrier(x0_function_field_full rational_field p)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field_full] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ2_TAC THEN
      EXISTS_TAC `1` THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_1; FIELD_RATIONAL_FIELD; DIVIDES_1] THEN
      ARITH_TAC;
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND; FIELD_RATIONAL_FIELD] THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ2_TAC THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[DIVIDES_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t SUBSET ring_carrier(x0_function_field_full rational_field p) /\
          x IN ring_carrier(x0_function_field_full rational_field p)
          ==> (integral_element
                (subring_generated (x0_function_field_full rational_field p)
                  t,
                 x0_function_field_full rational_field p) I x <=>
               integral_element
                (subring_generated (laurent_field rational_field) t,
                 laurent_field rational_field) I x)`
  (LABEL_TAC "tr") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[x0_function_field_full] THEN
    STRIP_TAC THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_SUBRING_GENERATED_SUBRING_TRANSFER THEN
    ASM_REWRITE_TAC[SUBRING_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_of_int (laurent_field rational_field))
      (ring_carrier integer_ring) UNION {modular_jq rational_field}
    SUBSET ring_carrier(x0_function_field_full rational_field p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SING_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> is_eq(concl th) && is_comb(lhand(concl th)) &&
                fst(dest_const(rator(lhand(concl th)))) = "ring_of_int")) THEN
    REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[TWO_CHART_CHART_ALG_CARRIER_INTEGRAL; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `integral_element
     (subring_generated (laurent_field rational_field)
       (IMAGE (ring_of_int (laurent_field rational_field))
          (ring_carrier integer_ring) UNION {modular_jq rational_field}),
      laurent_field rational_field) I (modular_unit_series p)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` EXISTS_MONIC_RAT_RELATION_INT_COEFF_MODULAR_UNIT) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `S:num->(1->num)->real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Sc")
      (CONJUNCTS_THEN2 (LABEL_TAC "rel") (LABEL_TAC "int"))) THEN
    SUBGOAL_THEN
     `!i. ?q:(1->num)->int.
          i < n
          ==> q IN ring_carrier(poly_ring integer_ring (:1)) /\
              poly_extend (integer_ring,laurent_field rational_field)
                (ring_of_int (laurent_field rational_field))
                (\v:1. modular_jq rational_field) q =
              poly_extend (rational_field,laurent_field rational_field)
                (laurent_const rational_field)
                (\v:1. modular_jq rational_field)
                ((S:num->(1->num)->real) i)`
    MP_TAC THENL
     [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i:num < n` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULAR_JQ_EVAL_INTCOEFFS_INT_POLY THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
    X_GEN_TAC `Q:num->(1->num)->int` THEN DISCH_THEN(LABEL_TAC "Q") THEN
    W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_ELEMENT_EXPLICIT o snd) THEN
    REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[MODULAR_UNIT_SERIES_IN_CARRIER] THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`;
      `\i. poly_extend (integer_ring,laurent_field rational_field)
             (ring_of_int (laurent_field rational_field))
             (\v:1. modular_jq rational_field)
             ((Q:num->(1->num)->int) i)`] THEN
    BETA_TAC THEN REWRITE_TAC[I_THM] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[LT_NZ] THEN DISCH_THEN SUBST_ALL_TAC THEN
      REMOVE_THEN "rel" MP_TAC THEN
      REWRITE_TAC[LT; EMPTY_GSPEC; RING_SUM_CLAUSES; ring_pow] THEN
      ASM_SIMP_TAC[RING_ADD_RZERO; RING_1; FIELD_NONTRIVIAL];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC POLY_EXTEND_IN_SUBRING THEN
      REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN CONJ_TAC THEN
      TRY GEN_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[RING_OF_INT; IN_UNION; IN_SING] THEN
      DISJ1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      REWRITE_TAC[INTEGER_RING; IN_UNIV];
      REMOVE_THEN "rel" (SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "Q" (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `p:num`]
    MODULAR_JQN_INTEGRAL_OVER_INT_JQ_SUBRING) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `integral_element
     (subring_generated (x0_function_field_full rational_field p)
       (IMAGE (ring_of_int (laurent_field rational_field))
          (ring_carrier integer_ring) UNION {modular_jq rational_field}),
      x0_function_field_full rational_field p) I (modular_unit_series p) /\
    integral_element
     (subring_generated (x0_function_field_full rational_field p)
       (IMAGE (ring_of_int (laurent_field rational_field))
          (ring_carrier integer_ring) UNION {modular_jq rational_field}),
      x0_function_field_full rational_field p) I
     (laurent_qexpand rational_field p (modular_jq rational_field))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "tr" (fun th -> ASM_SIMP_TAC[th]); ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul (x0_function_field_full rational_field p)
     (ring_pow (x0_function_field_full rational_field p)
       (ring_of_num (x0_function_field_full rational_field p) p) 12)
     (ring_inv (x0_function_field_full rational_field p)
       (modular_unit_series p)) =
    fricke_involution_full p (modular_unit_series p)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FRICKE_INVOLUTION_FULL_MODULAR_UNIT_SERIES] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[x0_function_field_full]) THEN
    REWRITE_TAC[x0_function_field_full; SUBFIELD_GENERATED;
                RING_POW_SUBFIELD_GENERATED;
                RING_OF_NUM_SUBFIELD_GENERATED] THEN
    BINOP_TAC THENL
     [MP_TAC(ISPEC `rational_field` LAURENT_CONST) THEN
      REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      SUBGOAL_THEN
       `(&p:real) pow 12 =
        ring_pow rational_field (ring_of_num rational_field p) 12`
      SUBST1_TAC THENL [REWRITE_TAC[RATIONAL_FIELD_OPS]; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th; RING_OF_NUM]);
      ASM_CASES_TAC
       `modular_unit_series p = ring_0(laurent_field rational_field)` THENL
       [ASM_REWRITE_TAC[RING_INV_0] THEN
        W(fun (_,w) -> MP_TAC(ISPEC (rand(rator(lhand w))) RING_INV_0)) THEN
        REWRITE_TAC[SUBFIELD_GENERATED];
        MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(SPEC `p:num` FRICKE_INVOLUTION_FULL_GALOIS) THEN
  REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` IS_FRICKE_AUT_FULL_FRICKE_INVOLUTION_FULL_PRIME) THEN
  ASM_REWRITE_TAC[is_fricke_aut_full] THEN
  DISCH_THEN(MP_TAC o SPECL [`1`; `p:num`]) THEN
  ASM_SIMP_TAC[MULT_CLAUSES; ARITH_EQ; LAURENT_QEXPAND_1;
               FIELD_RATIONAL_FIELD] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(x0_function_field_full rational_field p,
                      x0_function_field_full rational_field p)
                     (fricke_involution_full p)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_automorphism; ring_isomorphism;
                                ring_isomorphisms]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
    [SET_RULE `!s (a:A). s UNION {a} = a INSERT s`]) THEN
  ONCE_REWRITE_TAC[SET_RULE `!s (a:A). s UNION {a} = a INSERT s`] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_AUTOMORPHISM_ADJOIN_IMP THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INSERT_SUBSET]) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `z:int` THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> is_eq(concl th) && is_comb(lhand(concl th)) &&
              fst(dest_const(rator(lhand(concl th)))) = "ring_of_int")) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
    th]));;

prioritize_real();;

the_interface := unitserieschartalg_saved_interface;;
