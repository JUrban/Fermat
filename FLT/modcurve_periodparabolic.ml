(* ========================================================================= *)
(* Parabolic period homomorphisms.                                           *)
(*                                                                           *)
(* On top of FLT/modcurve_periodalong.ml                                     *)
(* (EPERIOD_EQ_PATH_INTEGRAL_LINEPATH) and FLT/mf_esinj.ml                   *)
(* (EPERIOD_PARABOLIC_HOM). As in FLT/modcurve_periodalong.ml, the period    *)
(* of f at A is path_integral (linepath(ii,fractional_linear A ii)) f; a     *)
(* functional on the weight 2 cusp forms on Gamma0(N) is a map of type       *)
(* (complex->complex)->complex, compared on cusp forms (as                   *)
(* gamma0_period_lattice of FLT/cohperiodlattice.ml), and a parabolic        *)
(* homomorphism is sl2z_parabolic_hom of FLT/mf_parhoms.ml.                  *)
(*                                                                           *)
(* Main statement: MODULAR_EXISTS_PARABOLIC_HOM_APPLY_EQ_PERIOD.             *)
(*                                                                           *)
(* General lemma: MOEBIUS_SL2Z_ANALYTIC_DERIVATIVE_NZ (a copy of the local   *)
(* let moeb_an of FLT/modcurve_orbitfinite.ml).                              *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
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
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/integer.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/mf_esinj.ml";;
needs "FLT/complexorders.ml";;
needs "FLT/modcurve_periodalong.ml";;

let modcurve_periodparabolic_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The period functionals form a parabolic homomorphism                      *)
(* ------------------------------------------------------------------------- *)

(* A matrix of SL2(Z) acts on the upper half plane by a map analytic at      *)
(* every point there with nonzero derivative.                                *)
let MOEBIUS_SL2Z_ANALYTIC_DERIVATIVE_NZ = prove
 (`!C z. C IN group_carrier modular_group /\ z IN upper_halfplane
         ==> fractional_linear C analytic_on {z} /\
             ~(complex_derivative (fractional_linear C) z = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (C:mat2) = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `(C:mat2) IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(automorphy_factor C z = Cx(&0))` ASSUME_TAC THENL
   [MATCH_MP_TAC JFAC_NONZERO_UHP THEN ASM_REWRITE_TAC[INT_LT_01]; ALL_TAC]
    THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[SING_SUBSET] THEN
    ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE] THEN
    MP_TAC(ISPEC `C:mat2` HOLOMORPHIC_ON_MOEBIUS) THEN
    ASM_REWRITE_TAC[INT_LT_01; ETA_AX];
    FIRST_ASSUM(MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR)
    THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP
      HAS_COMPLEX_DERIVATIVE_DERIVATIVE th]) THEN
    ASM_REWRITE_TAC[int_of_num_th; complex_div; COMPLEX_ENTIRE;
                    COMPLEX_INV_EQ_0; COMPLEX_POW_EQ_0; CX_INJ] THEN
    REAL_ARITH_TAC]);;


the_interface := modcurve_periodparabolic_saved_interface;;
