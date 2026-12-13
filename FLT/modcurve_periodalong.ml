(* ========================================================================= *)
(* Segment periods of weight 2 cusp forms on Gamma0(N).                      *)
(*                                                                           *)
(* On top of FLT/mf_esinj.ml (EICHLER_SHIMURA_INJECTIVE) and                 *)
(* FLT/cohperiodlattice.ml (gamma0_period_lattice). The segment period of f  *)
(* from t0 to t1 is spelled path_integral (linepath(t0,t1)) f and the period *)
(* of f at A is path_integral (linepath(ii,fractional_linear A ii)) f, as in *)
(* PERIOD_EQ_SUB_EQUIVARIANT_PRIMITIVE of FLT/cohperiodmap.ml.               *)
(*                                                                           *)
(* Main statement: MODULAR_EQ_ZERO_OF_FORALL_RE_PERIOD_EQ_ZERO.              *)
(*                                                                           *)
(* General lemmas: PATH_INTEGRAL_LINEPATH_UHP_PRIMITIVE,                     *)
(* EPERIOD_EQ_PATH_INTEGRAL_LINEPATH and GAMMA0_ORBIT_REPRESENTATIVES.       *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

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
needs "Library/agm.ml";;
needs "FLT/cohperiodlattice.ml";;

let modcurve_periodalong_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Segment integrals in the upper half plane                                 *)
(* ------------------------------------------------------------------------- *)

(* A path integral along a segment in the upper half plane is the difference *)
(* of the values of any primitive at its ends.                               *)
let PATH_INTEGRAL_LINEPATH_UHP_PRIMITIVE = prove
 (`!(f:complex->complex) (Fp:complex->complex).
        (!z. z IN upper_halfplane ==> (Fp has_complex_derivative f z) (at z))
        ==> !a b. a IN upper_halfplane /\ b IN upper_halfplane
                  ==> path_integral (linepath(a,b)) f = Fp b - Fp a`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PATH_INTEGRAL_UNIQUE THEN
  MP_TAC(ISPECL [`Fp:complex->complex`; `f:complex->complex`;
                 `linepath(a:complex,b)`; `upper_halfplane`]
    PATH_INTEGRAL_PRIMITIVE) THEN
  REWRITE_TAC[VALID_PATH_LINEPATH; PATH_IMAGE_LINEPATH;
              PATHSTART_LINEPATH; PATHFINISH_LINEPATH] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_AT_WITHIN];
    MP_TAC CONVEX_UPPER_HALFPLANE THEN
    REWRITE_TAC[CONVEX_CONTAINS_SEGMENT] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Real parts of the periods                                                 *)
(* ------------------------------------------------------------------------- *)

(* The period eperiod f A (FLT/mf_periods.ml) is the segment integral of f   *)
(* from ii to A ii.                                                          *)
let EPERIOD_EQ_PATH_INTEGRAL_LINEPATH = prove
 (`!(f:complex->complex) A.
        f holomorphic_on upper_halfplane /\ A IN group_carrier modular_group
        ==> eperiod f A =
            path_integral (linepath(ii,fractional_linear A ii)) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eperiod] THEN CONV_TAC SYM_CONV THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CPRIM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP PATH_INTEGRAL_LINEPATH_UHP_PRIMITIVE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS;
               II_IN_UPPER_HALFPLANE]);;


(* A cusp form of weight 2 on Gamma0(N) all of whose periods have real       *)
(* part 0 vanishes on the upper half plane, by EICHLER_SHIMURA_INJECTIVE     *)
(* with g = f.                                                               *)
let MODULAR_EQ_ZERO_OF_FORALL_RE_PERIOD_EQ_ZERO = prove
 (`!N (f:complex->complex).
        ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) f /\
        (!A. A IN congruence_subgroup_0 N
             ==> Re(path_integral (linepath(ii,fractional_linear A ii)) f) =
                 &0)
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `f:complex->complex`; `f:complex->complex`]
    EICHLER_SHIMURA_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `eperiod (f:complex->complex) A =
    path_integral (linepath(ii,fractional_linear A ii)) f`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EPERIOD_EQ_PATH_INTEGRAL_LINEPATH THEN
    ASM_SMT_TAC[CUSP_FORM; GAMMA0_SUBSET_SL2Z; SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `A:mat2`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CNJ; IM_CNJ; RE_CX; IM_CX] THEN
  REAL_ARITH_TAC);;


the_interface := modcurve_periodalong_saved_interface;;
