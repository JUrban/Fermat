(* ======================================================================= *)
(* The degeneracy q-expansion of j, the injectivity of j on SL(2,Z)-orbits *)
(* and the vanishing of the modular polynomial at (j(s), j(N s)).          *)
(*                                                                         *)
(* EXISTS_GAMMA0_QEXPANSION_DIV_EQ_JQNMODC: for l <> 0 the level-l forms   *)
(* G(z) = E4(l z)^3 and H(z) = Delta(l z) of weight 12 for Gamma0(l) have  *)
(* H <> 0 and the quotient of their q-expansions in the Laurent field is   *)
(* the q-stretch laurent_qexpand l of modular_jq (the stretched            *)
(* j-invariant series). Route: GAMMA0_DEGENERACY for the forms, the        *)
(* q-expansion of a dilated form (LAURENT_EMBED_QCOEFF_HECKE_DIAG), the    *)
(* q-stretch of a quotient (LAURENT_QEXPAND_DIV) and the expansion of      *)
(* modular_jq as E4^3 / Delta (FLT/modcurve_jqexp.ml).                     *)
(*                                                                         *)
(* EXISTS_SMUL_EQ_OF_E4_CUBE_DIV_DISCRIMINANT_EQ: points of the upper half *)
(* plane with the same value of E4^3 / Delta (= klein_j) are                 *)
(* SL(2,Z)-equivalent, by ELLIPTIC_CURVE_CLASSIFICATION                    *)
(* (FLT/mf_ecclass.ml).                                                    *)
(*                                                                         *)
(* MODULAR_POLYNOMIAL_DATA_EVAL_E4_CUBE_DIV_DISCRIMINANT_SMUL_EQ_ZERO: the *)
(* integer polynomial of a modular polynomial datum (c,m) for level N      *)
(* vanishes at (j(s), j(N s)): its coefficients are those of               *)
(* modular_polynomial N (MODULAR_POLYNOMIAL_DATA_CX_COEFF), whose value is *)
(* the product of x - j(M s) over hnf_prim N, and diag(N,1) is in hnf_prim *)
(* N.                                                                      *)
(*                                                                         *)
(* Copies: the local lets qexpand_embed_dilate of                          *)
(* LAURENT_EMBED_QCOEFF_HECKE_DIAG and laurent_embed_qcoeff1_mul of        *)
(* EXISTS_GAMMA0_QEXPANSION_DIV_EQ_JQNMODC are copies of                   *)
(* LAURENT_QEXPAND_EMBED_POWSER (FLT/modcurve_tateindep.ml) and            *)
(* QEXP1_LAURENT_SERIES_MUL (FLT/mf_xhqexpratio.ml).                       *)
(* ======================================================================= *)
(* Pruned for this repository: 3 of the 8 theorems of this file are kept.    *)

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
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/floor.ml";;
needs "Library/products.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/matroids.ml";;
needs "Library/permutations.ml";;
needs "Library/binomial.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/agm.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/ring_groups.ml";;
needs "Library/integer.ml";;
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
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "FLT/modcurve_jqexp.ml";;
needs "FLT/mf_leancore.ml";;
needs "FLT/mf_arith.ml";;
needs "FLT/modcurve_phi.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/mf_hecke.ml";;
needs "FLT/mf_structure.ml";;
needs "FLT/mf_ramanujanode.ml";;
needs "FLT/mf_gamma02.ml";;
needs "FLT/mf_newform_transport.ml";;
needs "FLT/mf_level1.ml";;
needs "FLT/mf_group.ml";;
needs "FLT/mf_ecclass.ml";;

let modcurve_jqgamma0_saved_interface = !the_interface;;
prioritize_real();;

let LAURENT_QEXPAND_EQ_ZERO_IFF = prove
 (`!(k:A ring) n z.
     field k /\ ~(n = 0) /\ z IN ring_carrier(laurent_field k)
     ==> (laurent_qexpand k n z = ring_0 (laurent_field k) <=>
          z = ring_0 (laurent_field k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                 `laurent_qexpand (k:A ring) n`]
    FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 (laurent_field (k:A ring))`) THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                   `laurent_qexpand (k:A ring) n`] RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; RING_1] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ring_monomorphism]) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
                   `laurent_qexpand (k:A ring) n`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EQ_TAC THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0]]);;

let LAURENT_QEXPAND_DIV = prove
 (`!(k:A ring) n x y.
     field k /\ ~(n = 0) /\ x IN ring_carrier(laurent_field k) /\
     y IN ring_carrier(laurent_field k) /\ ~(y = ring_0(laurent_field k))
     ==> laurent_qexpand k n (ring_div (laurent_field k) x y) =
         ring_div (laurent_field k) (laurent_qexpand k n x)
                  (laurent_qexpand k n y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND; RING_DIV; LAURENT_QEXPAND_EQ_ZERO_IFF] THEN
  ASM_SIMP_TAC[GSYM LAURENT_QEXPAND_MUL; RING_DIV] THEN
  AP_TERM_TAC THEN REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
               RING_MUL_RID]);;

let VSUM_NUMSEG_EQ_OF_SUPPORT = prove
 (`!(f:num->complex) m n.
     (!i. m < i \/ n < i ==> f i = Cx(&0))
     ==> vsum (0..m) f = vsum (0..n) f`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `vsum(0..m+n) (f:num->complex)` THEN
  CONJ_TAC THENL [CONV_TAC SYM_CONV; ALL_TAC] THEN
  MATCH_MP_TAC VSUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_NUMSEG; COMPLEX_VEC_0] THEN
  REPEAT STRIP_TAC THEN TRY ASM_ARITH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

the_interface := modcurve_jqgamma0_saved_interface;;
