(* ======================================================================= *)
(* The q-expansions of the eta product and of the j-invariant over C: the  *)
(* integer series of prod (1 - q^n)^a sums to the product inside the unit  *)
(* disc, and the Laurent series of j over C is the cube of the q-expansion *)
(* of E4 divided by that of the discriminant.                              *)
(*                                                                         *)
(* The coefficients of the a-th power of the eta product are the integers  *)
(* rpowser_pow dedekind_eta_unit a of FLT/mf_etaunit.ml.                   *)
(* HASSUM_COEFF_ETAPROD_POW: for norm q < 1 the partial products of (1 -   *)
(* q^n), n >= 1, tend to a limit P (the infinite product), and the series  *)
(* with these coefficients converges absolutely with sum P^a.              *)
(* Route: ETA_UNIT_POW_SUMS, the sums for every w in the disc              *)
(* (QEXP1_ETA_UNIT_POW at w = qnome (&1) (mf_qlog (&1) w) for w nonzero,   *)
(* the constant terms for w = 0 and for a = 0 by SUMS_VANISH_FROM_1 and    *)
(* RPOWSER_POW_AT_0), CEXP_LDELTA_PRODUCT for the product, and             *)
(* POWER_SERIES_CONV_IMP_ABSCONV at the real point (norm q +               *)
(* 1) / 2.                                                                 *)
(*                                                                         *)
(* MODULAR_JQ_EQ_QEXP_E4_CUBE_DIV_DELTA: modular_jq complex_ring (the        *)
(* j-expansion over C) is the cube of the q-expansion of eisenstein_e 4      *)
(* divided by the q-expansion of modular_discriminant, both embedded in      *)
(* laurent_field complex_ring. Route: the q-expansions are laurent_ofint of  *)
(* modular_eisen4 (QCOEFF_E4_SIGMA, TATEJ_RC_EISEN46) and of q times         *)
(* modular_etaunit (QCOEFF_DELTA_ETA, TATEJ_RC_MUL, TATEJ_RC_ETAUNIT), which *)
(* are c4 and the discriminant of the Tate curve over the Laurent field      *)
(* (MODULAR_TATELAURENT_C4, MODULAR_TATELAURENT_DISC); then                  *)
(* MODULAR_TATELAURENT_C4_POW_3 with the unit discriminant                   *)
(* (MODULAR_TATELAURENT_ELLIPTIC).                                           *)
(*                                                                         *)
(* The file needs FLT/modcurve_tatej.ml, with the library files of its     *)
(* closure loaded first.                                                   *)
(* ======================================================================= *)
(* Pruned for this repository: 1 of the 5 theorems of this file is kept.     *)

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
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Library/matroids.ml";;
needs "Library/permutations.ml";;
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
needs "FLT/modcurve_tatej.ml";;

let modcurve_jqexp_saved_interface = !the_interface;;
prioritize_real();;


let MODULAR_JQ_EQ_QEXP_E4_CUBE_DIV_DELTA = prove
 (`modular_jq complex_ring =
   ring_div (laurent_field complex_ring)
    (ring_pow (laurent_field complex_ring)
      (laurent_embed complex_ring
        (\m:1->num. qcoefficient (&1) (eisenstein_e 4) (m one))) 3)
    (laurent_embed complex_ring
     (\m:1->num. qcoefficient (&1) modular_discriminant (m one)))`,
  SUBGOAL_THEN
   `laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1) (eisenstein_e 4) (m one)) =
    laurent_ofint complex_ring modular_eisen4`
  SUBST1_TAC THENL
   [REWRITE_TAC[laurent_ofint; COMPLEX_RING_OF_INT] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; QCOEFF_E4_SIGMA] THEN X_GEN_TAC `m:1->num` THEN
    MP_TAC(BETA_RULE(AP_THM (CONJUNCT1 TATEJ_RC_EISEN46) `(m:1->num) one`)) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1) modular_discriminant (m one)) =
    laurent_ofint complex_ring
     (ring_mul (powser_ring integer_ring {0}) (poly_var integer_ring 0)
               modular_etaunit)`
  SUBST1_TAC THENL
   [REWRITE_TAC[laurent_ofint; COMPLEX_RING_OF_INT] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; QCOEFF_DELTA_ETA] THEN X_GEN_TAC `m:1->num` THEN
    MP_TAC(ISPECL [`poly_var integer_ring (0:num)`; `modular_etaunit`]
                  TATEJ_RC_MUL) THEN
    REWRITE_TAC[POWSER_VAR; IN_SING; TATEJ_ETAUNIT_CARRIER] THEN
    DISCH_THEN(MP_TAC o BETA_RULE o C AP_THM `(m:1->num) one`) THEN
    REWRITE_TAC[TATEJ_RC_CLAUSES; TATEJ_RC_ETAUNIT; TATEJ_RPOWSER_MUL_MONO] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; REAL_MUL_LID] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP MODULAR_TATELAURENT_C4_POW_3 FIELD_COMPLEX_RING) THEN
  MP_TAC(MATCH_MP MODULAR_TATELAURENT_ELLIPTIC FIELD_COMPLEX_RING) THEN
  MP_TAC(CONJUNCT1(MATCH_MP MODULAR_JQ FIELD_COMPLEX_RING)) THEN
  REWRITE_TAC[MATCH_MP MODULAR_TATELAURENT_C4 FIELD_COMPLEX_RING;
              MATCH_MP MODULAR_TATELAURENT_DISC FIELD_COMPLEX_RING] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ring_div] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_RINV; RING_MUL_RID]);;

the_interface := modcurve_jqexp_saved_interface;;
