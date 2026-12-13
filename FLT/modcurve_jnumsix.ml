(* ======================================================================= *)
(* Modular curves: the first thirteen coefficients of the integer          *)
(* power series of q * j.                                                  *)
(*                                                                         *)
(* COEFF_JNUM_LE_SIX: the coefficients 0, ..., 6 of modular_jnum (E4^3     *)
(* over the 24th power of the eta product) are 1, 744, 196884, 21493760,   *)
(* 864299970, 20245856256 and 333202640600. COEFF_JNUM_LE_TWELVE adds      *)
(* the coefficients 7, ..., 12: 4252023300096, 44656994071935,             *)
(* 401490886656000, 3176440229784420, 22567393309593600 and                *)
(* 146211911499519294 (COEFF_JNUM_LE_SIX is its first seven conjuncts).    *)
(*                                                                         *)
(* Route: modular_jnum gives the q-expansion of q * j                      *)
(* (MODULAR_JQ_JINV_SUMS, QCOEFF_UNIQUE); the coefficients 0, ..., 3 are   *)
(* QJ_COEFF_SMALL, and QJ_COEFF_4_5_6 and QJ_COEFF_7_TO_12 continue the    *)
(* recursion QJ_CAUCHY (Delta * q * j = q * E4 * E8) with the Ramanujan    *)
(* tau values TAUZ_5, ..., TAUZ_13 (TAUZ_RECURSION, as TAUZ_3 and TAUZ_4); *)
(* the divisor sums are evaluated by the local conversion                  *)
(* jnumsix_dsigma_conv.                                                    *)
(* ======================================================================= *)
(* Pruned for this repository: 13 of the 14 theorems of this file are kept.  *)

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
needs "FLT/curvecurve.ml";;
needs "FLT/curvekahler.ml";;
needs "FLT/curvecomplex.ml";;
needs "FLT/modcurve_x0.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/mf_modpolymin.ml";;
needs "FLT/mf_jexpansion.ml";;
needs "FLT/mf_etaunit.ml";;
needs "FLT/mf_dedpsi.ml";;
needs "FLT/modcurve_curve.ml";;

let modcurve_jnumsix_saved_interface = !the_interface;;
prioritize_real();;

let jnumsix_dsigma_conv =
  let dsn = prove
   (`!k n. ~(n = 0)
           ==> divisor_sum k n =
               nsum(1..n) (\d. if d divides n then d EXP k else 0)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[divisor_sum; GSYM NSUM_RESTRICT_SET] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN
    X_GEN_TAC `d:num` THEN
    ASM_CASES_TAC `(d:num) divides n` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `d = 0` THENL
     [ASM_MESON_TAC[DIVIDES_ZERO]; ASM_ARITH_TAC]) in
  fun tm ->
    match strip_comb tm with
      c,[k;n] when c = `divisor_sum` && is_numeral k && is_numeral n &&
                   not(dest_numeral n =/ num 0) ->
        let th = MP (SPECL [k; n] dsn)
                    (EQF_ELIM(NUM_EQ_CONV(mk_eq(n,`0`)))) in
        CONV_RULE(RAND_CONV(EXPAND_NSUM_CONV THENC
                            DEPTH_CONV DIVIDES_CONV THENC
                            REWRITE_CONV[] THENC NUM_REDUCE_CONV)) th
    | _ -> failwith "jnumsix_dsigma_conv";;

let TAUZ_5 = prove
 (`tauz 5 = &4830`,
  MP_TAC(SPEC `5` TAUZ_RECURSION) THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[SUM_CLAUSES_LEFT; SUM_SING_NUMSEG; SUM_TRIV_NUMSEG; ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV jnumsix_dsigma_conv) THEN
  REWRITE_TAC[TAUZ_1; TAUZ_2; TAUZ_3; TAUZ_4] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  REAL_ARITH_TAC);;

let TAUZ_6 = prove
 (`tauz 6 = -- &6048`,
  MP_TAC(SPEC `6` TAUZ_RECURSION) THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[SUM_CLAUSES_LEFT; SUM_SING_NUMSEG; SUM_TRIV_NUMSEG; ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV jnumsix_dsigma_conv) THEN
  REWRITE_TAC[TAUZ_1; TAUZ_2; TAUZ_3; TAUZ_4; TAUZ_5] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  REAL_ARITH_TAC);;

let TAUZ_7 = prove
 (`tauz 7 = -- &16744`,
  MP_TAC(SPEC `7` TAUZ_RECURSION) THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[SUM_CLAUSES_LEFT; SUM_SING_NUMSEG; SUM_TRIV_NUMSEG; ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV jnumsix_dsigma_conv) THEN
  REWRITE_TAC[TAUZ_1; TAUZ_2; TAUZ_3; TAUZ_4; TAUZ_5;
              TAUZ_6] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  REAL_ARITH_TAC);;

let TAUZ_8 = prove
 (`tauz 8 = &84480`,
  MP_TAC(SPEC `8` TAUZ_RECURSION) THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[SUM_CLAUSES_LEFT; SUM_SING_NUMSEG; SUM_TRIV_NUMSEG; ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV jnumsix_dsigma_conv) THEN
  REWRITE_TAC[TAUZ_1; TAUZ_2; TAUZ_3; TAUZ_4; TAUZ_5; TAUZ_6; TAUZ_7] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  REAL_ARITH_TAC);;

let TAUZ_9 = prove
 (`tauz 9 = -- &113643`,
  MP_TAC(SPEC `9` TAUZ_RECURSION) THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[SUM_CLAUSES_LEFT; SUM_SING_NUMSEG; SUM_TRIV_NUMSEG; ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV jnumsix_dsigma_conv) THEN
  REWRITE_TAC[TAUZ_1; TAUZ_2; TAUZ_3; TAUZ_4; TAUZ_5; TAUZ_6; TAUZ_7;
              TAUZ_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  REAL_ARITH_TAC);;

let TAUZ_10 = prove
 (`tauz 10 = -- &115920`,
  MP_TAC(SPEC `10` TAUZ_RECURSION) THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[SUM_CLAUSES_LEFT; SUM_SING_NUMSEG; SUM_TRIV_NUMSEG; ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV jnumsix_dsigma_conv) THEN
  REWRITE_TAC[TAUZ_1; TAUZ_2; TAUZ_3; TAUZ_4; TAUZ_5; TAUZ_6; TAUZ_7; TAUZ_8;
              TAUZ_9] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  REAL_ARITH_TAC);;

let TAUZ_11 = prove
 (`tauz 11 = &534612`,
  MP_TAC(SPEC `11` TAUZ_RECURSION) THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[SUM_CLAUSES_LEFT; SUM_SING_NUMSEG; SUM_TRIV_NUMSEG; ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV jnumsix_dsigma_conv) THEN
  REWRITE_TAC[TAUZ_1; TAUZ_2; TAUZ_3; TAUZ_4; TAUZ_5; TAUZ_6; TAUZ_7; TAUZ_8;
              TAUZ_9; TAUZ_10] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  REAL_ARITH_TAC);;

let TAUZ_12 = prove
 (`tauz 12 = -- &370944`,
  MP_TAC(SPEC `12` TAUZ_RECURSION) THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[SUM_CLAUSES_LEFT; SUM_SING_NUMSEG; SUM_TRIV_NUMSEG; ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV jnumsix_dsigma_conv) THEN
  REWRITE_TAC[TAUZ_1; TAUZ_2; TAUZ_3; TAUZ_4; TAUZ_5; TAUZ_6; TAUZ_7; TAUZ_8;
              TAUZ_9; TAUZ_10; TAUZ_11] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  REAL_ARITH_TAC);;

let TAUZ_13 = prove
 (`tauz 13 = -- &577738`,
  MP_TAC(SPEC `13` TAUZ_RECURSION) THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[SUM_CLAUSES_LEFT; SUM_SING_NUMSEG; SUM_TRIV_NUMSEG; ARITH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV jnumsix_dsigma_conv) THEN
  REWRITE_TAC[TAUZ_1; TAUZ_2; TAUZ_3; TAUZ_4; TAUZ_5; TAUZ_6; TAUZ_7; TAUZ_8;
              TAUZ_9; TAUZ_10; TAUZ_11; TAUZ_12] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  REAL_ARITH_TAC);;

let QJ_COEFF_4_5_6 = prove
 (`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 4 = Cx(&864299970) /\
   qcoefficient (&1) (\z. nome (&1) z * klein_j z) 5 = Cx(&20245856256) /\
   qcoefficient (&1) (\z. nome (&1) z * klein_j z) 6 = Cx(&333202640600)`,
  MP_TAC QJ_COEFF_SMALL THEN
  MP_TAC(SPEC `6` QJ_CAUCHY) THEN MP_TAC(SPEC `5` QJ_CAUCHY) THEN
  MP_TAC(SPEC `4` QJ_CAUCHY) THEN
  SIMP_TAC[QCOEFF_EISNORM_MUL; ARITH] THEN
  CONV_TAC(TOP_DEPTH_CONV EXPAND_VSUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EISNCOEFF_4_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV jnumsix_dsigma_conv) THEN
  REWRITE_TAC[TAUZ; TAUZ_1; TAUZ_2; TAUZ_3; TAUZ_4; TAUZ_5; TAUZ_6;
              TAUZ_7; int_neg_th; int_of_num_th; CX_NEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 6`,`c6:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 5`,`c5:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 4`,`c4:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 3`,`c3:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 2`,`c2:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 1`,`c1:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 0`,`c0:complex`)
  THEN
  CONV_TAC COMPLEX_RING);;

let QJ_COEFF_7_TO_12 = prove
 (`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 7 =
     Cx(&4252023300096) /\
   qcoefficient (&1) (\z. nome (&1) z * klein_j z) 8 =
     Cx(&44656994071935) /\
   qcoefficient (&1) (\z. nome (&1) z * klein_j z) 9 =
     Cx(&401490886656000) /\
   qcoefficient (&1) (\z. nome (&1) z * klein_j z) 10 =
     Cx(&3176440229784420) /\
   qcoefficient (&1) (\z. nome (&1) z * klein_j z) 11 =
     Cx(&22567393309593600) /\
   qcoefficient (&1) (\z. nome (&1) z * klein_j z) 12 =
     Cx(&146211911499519294)`,
  MP_TAC(SPEC `12` QJ_CAUCHY) THEN
  MP_TAC(SPEC `11` QJ_CAUCHY) THEN
  MP_TAC(SPEC `10` QJ_CAUCHY) THEN
  MP_TAC(SPEC `9` QJ_CAUCHY) THEN
  MP_TAC(SPEC `8` QJ_CAUCHY) THEN
  MP_TAC(SPEC `7` QJ_CAUCHY) THEN
  SIMP_TAC[QCOEFF_EISNORM_MUL; ARITH] THEN
  CONV_TAC(TOP_DEPTH_CONV EXPAND_VSUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EISNCOEFF_4_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV jnumsix_dsigma_conv) THEN
  REWRITE_TAC[TAUZ; TAUZ_1; TAUZ_2; TAUZ_3; TAUZ_4; TAUZ_5; TAUZ_6;
              TAUZ_7; TAUZ_8; TAUZ_9; TAUZ_10; TAUZ_11; TAUZ_12; TAUZ_13;
              int_neg_th; int_of_num_th; CX_NEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[QJ_COEFF_SMALL; QJ_COEFF_4_5_6] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 12`,`c12:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 11`,`c11:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 10`,`c10:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 9`,`c9:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 8`,`c8:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 7`,`c7:complex`)
  THEN
  CONV_TAC COMPLEX_RING);;

let COEFF_JNUM_LE_TWELVE = prove
 (`coeff 0 modular_jnum = &1 /\ coeff 1 modular_jnum = &744 /\
   coeff 2 modular_jnum = &196884 /\ coeff 3 modular_jnum = &21493760 /\
   coeff 4 modular_jnum = &864299970 /\
   coeff 5 modular_jnum = &20245856256 /\
   coeff 6 modular_jnum = &333202640600 /\
   coeff 7 modular_jnum = &4252023300096 /\
   coeff 8 modular_jnum = &44656994071935 /\
   coeff 9 modular_jnum = &401490886656000 /\
   coeff 10 modular_jnum = &3176440229784420 /\
   coeff 11 modular_jnum = &22567393309593600 /\
   coeff 12 modular_jnum = &146211911499519294`,
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. nome (&1) z * klein_j z) =
    \m. Cx(real_of_int(coeff m modular_jnum))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01] THEN
    REWRITE_TAC[MODULAR_JQ_JINV_SUMS];
    ALL_TAC] THEN
  MP_TAC QJ_COEFF_7_TO_12 THEN MP_TAC QJ_COEFF_4_5_6 THEN
  MP_TAC QJ_COEFF_SMALL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq] THEN
  SIMP_TAC[]);;

the_interface := modcurve_jnumsix_saved_interface;;
