(* ========================================================================== *)
(* Commutation of the Hecke and diamond operators on J_1(M): the generators   *)
(* T_l (l prime) and <d> commute pairwise, which discharges the named         *)
(* hypothesis jone_hecke_diamond_commute_hyp of FLT/jonehyp.ml.               *)
(*                                                                            *)
(* Theorem:                                                                  *)
(*   HECKE_DIAMOND_COMMUTE_BAR                                                *)
(* ========================================================================== *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/integer.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/isum.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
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
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "100/green.ml";;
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
needs "FLT/jonehyp.ml";;
needs "FLT/jonediamondcomm.ml";;
needs "FLT/jonehecke_opcomm.ml";;
needs "FLT/xhdiamondcomm.ml";;

let jonehecke_diamondcomm_saved_interface = !the_interface;;
prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* HECKE_DIAMOND_GEN_BAR_INL: The Hecke-diamond generator at INL l is the     *)
(* Hecke operator T_l on J_1(M).                                              *)
(* -------------------------------------------------------------------------- *)

let HECKE_DIAMOND_GEN_BAR_INL = prove
 (`!(k:B ring) (h:real->B) (M:num) (l:num).
     hecke_diamond_gen_bar k h M (INL l) = hecke_operator_one_bar k h M l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hecke_diamond_gen_bar; OUTL; sum_INJECTIVE] THEN
  REWRITE_TAC[MESON[] `?x:num. (l:num) = x`]);;

(* -------------------------------------------------------------------------- *)
(* HECKE_DIAMOND_GEN_BAR_INR: The Hecke-diamond generator at INR d is the     *)
(* diamond operator <d> on J_1(M).                                            *)
(* -------------------------------------------------------------------------- *)

let HECKE_DIAMOND_GEN_BAR_INR = prove
 (`!(k:B ring) (h:real->B) (M:num) (d:num).
     hecke_diamond_gen_bar k h M (INR d) = diamond_one_bar k h M d`,
  REWRITE_TAC[hecke_diamond_gen_bar; OUTR; sum_DISTINCT]);;

(* -------------------------------------------------------------------------- *)
(* HECKE_DIAMOND_COMMUTE_BAR: the Hecke operators T_l (l prime) and the      *)
(* diamond operators <d> on J_1(M) commute pairwise, for M nonzero, over any *)
(* field k with a ring homomorphism from the rationals.                      *)
(* -------------------------------------------------------------------------- *)

let HECKE_DIAMOND_COMMUTE_BAR = prove
 (`!(k:B ring) (h:real->B) (M:num).
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0)
     ==> hecke_diamond_commute_bar k h M`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_diamond_commute_bar] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (DISJ_CASES_THEN (X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2
     (DISJ_CASES_THEN (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC))
     ASSUME_TAC)) THEN
  ASM_SIMP_TAC[HECKE_DIAMOND_GEN_BAR_INL; HECKE_DIAMOND_GEN_BAR_INR;
               HECKE_OPERATOR_ONE_BAR_COMM;
               HECKE_OPERATOR_ONE_BAR_COMM_DIAMOND_ONE_BAR;
               REWRITE_RULE[o_THM]
                (ONCE_REWRITE_RULE[FUN_EQ_THM] DIAMOND_ONE_BAR_COMM)]);;

(* -------------------------------------------------------------------------- *)
(* JONE_HECKE_DIAMOND_COMMUTE_HYP_DISCHARGE: The named hypothesis             *)
(* jone_hecke_diamond_commute_hyp holds for every k and h: it is discharged  *)
(* by the theorem above (algebraically closed fields are fields and an       *)
(* algebraic extension map is a ring homomorphism).                          *)
(* -------------------------------------------------------------------------- *)

the_interface := jonehecke_diamondcomm_saved_interface;;
