(* ========================================================================== *)
(* Residues of j and j(q^q) at a level-one prolongation pair over a place of *)
(* the algebraic closure of Q lying over the prime q.                        *)
(*                                                                            *)
(* As in FLT/modcurve_prolongtuple.ml, FLT/modcurve_chartfst.ml,             *)
(* FLT/modcurve_multcovcharts.ml and FLT/modcurve_multcovj.ml: the pair is   *)
(* level_one_prolongation_pair with prolongations (w1,r1) and (w2,r2) of v   *)
(* to modular_function_field_bar k0 hq q; the residue field of v is a field  *)
(* kr with the residue map res and ring_char kr = q; j over k0 is            *)
(* modular_jbar k0 hq and j(q^N) is modular_jnbar k0 hq N; j over kr is      *)
(* modular_jq kr.                                                            *)
(*                                                                            *)
(* Three general lemmas (Fricke swap of j and j(q^q), integrality and         *)
(* reduction of their coefficients), no new definitions, overloads or infix.  *)
(* Numeral priority: real, pinned after the needs; prioritize_real at the    *)
(* end, then the interface is restored.                                      *)
(* ========================================================================== *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/matroids.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "Library/floor.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_norm.ml";;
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
needs "Algebra/flatness.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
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
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/ecjinv.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "FLT/modcurve_fibremodel.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_charpred.ml";;
needs "FLT/modcurve_lambdacoeffred.ml";;
needs "FLT/modcurve_frickefullprime.ml";;
needs "FLT/modcurve_mazurff.ml";;
needs "FLT/modcurve_prolongtuple.ml";;
needs "FLT/modcurve_chartfst.ml";;
needs "FLT/modcurve_multcovcharts_state.ml";;

let modcurve_residuejfun_saved_interface = !the_interface;;

prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* General lemma (v a subring of k0, N <> 0): j and j(q^N) over k0 have       *)
(* coefficients in v. The integrality of modular_jq k0 is a local copy of     *)
(* MODULAR_JQ_IN_LAURENT_INTEGRAL_COEFFS (FLT/drmodelclosedpt.ml, outside     *)
(* this closure).                                                             *)
(* -------------------------------------------------------------------------- *)
let MODULAR_JBAR_JNBAR_IN_LAURENT_INTEGRAL_COEFFS = prove
 (`!(k0:B ring) (hq:real->B) v N.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        v subring_of k0 /\ ~(N = 0)
        ==> modular_jbar k0 hq IN laurent_integral_coeffs k0 v /\
            modular_jnbar k0 hq N IN laurent_integral_coeffs k0 v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JNBAR; MODULAR_JQ_COEFFMAP;
               MODULAR_JQ_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD] THEN
  SUBGOAL_THEN `modular_jq (k0:B ring) IN laurent_integral_coeffs k0 v`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k0:B ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[IN_SUBRING_INT; subring_of];
    ASM_SIMP_TAC[LAURENT_QEXPAND_INTEGRAL_COEFFS]]);;

(* -------------------------------------------------------------------------- *)
(* General lemma (res a ring homomorphism from the subring generated by v     *)
(* onto a field kr, N <> 0): the coefficientwise reductions of j and j(q^N)   *)
(* are j and j(q^N) over kr.                                                  *)
(* -------------------------------------------------------------------------- *)
let MODULAR_JBAR_JNBAR_COEFFMAP_INTEGRAL = prove
 (`!(k0:B ring) (hq:real->B) v (kr:C ring) (res:B->C) N.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        v subring_of k0 /\ field kr /\
        ring_homomorphism(subring_generated k0 v,kr) res /\ ~(N = 0)
        ==> laurent_coeffmap (k0,kr) res (modular_jbar k0 hq) =
            modular_jq kr /\
            laurent_coeffmap (k0,kr) res (modular_jnbar k0 hq N) =
            laurent_qexpand kr N (modular_jq kr)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JNBAR; MODULAR_JQ_COEFFMAP;
               MODULAR_JQ_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_JQ_COEFFMAP_INTEGRAL;
    MATCH_MP_TAC MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL] THEN
  EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* LEVEL_ONE_PROLONGATION_PAIR_RESIDUE_JFUN_JQFUN (q prime; j = modular_jbar *)
(* k0 hq and j(q^q) = modular_jnbar k0 hq q; the residue field of v is a     *)
(* field kr with res a ring homomorphism on the subring generated by v and   *)
(* ring_char kr = q; j over kr is modular_jq kr and the power is taken in    *)
(* laurent_field kr): both functions are integers of both prolongations,     *)
(* with residues j, j^q for the first and j^q, j for the second. Proof: law  *)
(* 7 of the pair and MODULAR_JQ_QEXPAND_CHAR for the first prolongation, the *)
(* Fricke laws for the second.                                               *)
(* -------------------------------------------------------------------------- *)

prioritize_real();;

the_interface := modcurve_residuejfun_saved_interface;;
