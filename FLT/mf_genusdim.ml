(* ========================================================================= *)
(* Dimension and genus theorems for X0(N) in weight 2: dim S2(Gamma0(N)) is  *)
(* the genus formula (GAMMA0_DIM_S2_EQ_GENUS_FORMULA), the parabolic         *)
(* homomorphism bound, genus 0 for X0(1), and two Riemann-Roch consequences  *)
(* on the full function field of X0(n).                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

needs "Multivariate/paths.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/cauchy.ml";;
needs "ANT/valuation_ring.ml";;
needs "FLT/mf_forms.ml";;
needs "FLT/mf_structure.ml";;
needs "FLT/curvecomplex.ml";;
needs "FLT/modcurve_jfibres.ml";;
needs "FLT/modcurve_curve.ml";;
needs "FLT/modcurve_diffqexp.ml";;
needs "FLT/modcurve_j1728places.ml";;
needs "FLT/modcurve_regdiffint.ml";;
needs "FLT/modcurve_unitseries.ml";;
needs "FLT/mf_parlattice.ml";;
needs "FLT/mf_gamma0counts.ml";;
needs "FLT/modcurve_x0genuslb.ml";;
needs "FLT/curvekahlerrr.ml";;
needs "FLT/mf_genuslb.ml";;
needs "FLT/modcurve_jqcoeff.ml";;

(* ------------------------------------------------------------------------- *)
(* GAMMA0_DIM_S2_EQ_GENUS_FORMULA                                            *)
(* For N <> 0 the dimension of the weight-2 cusp forms for Gamma0(N) is the  *)
(* genus formula.                                                            *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_DIM_S2_EQ_GENUS_FORMULA = prove
 (`!N. ~(N = 0)
       ==> &(fdim {f | cusp_form 2 (congruence_subgroup_0 N) f}) =
           gamma0_genus_formula N`,
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `2`] GAMMA0_CUSP_FORMS_FINITE_DIM) THEN
  ASM_REWRITE_TAC[fspace_finite_dim] THEN
  DISCH_THEN(X_CHOOSE_THEN `B0:(complex->complex)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `fspace
      {f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`
    ASSUME_TAC THENL
   [REWRITE_TAC[FSPACE_CUSP_GAMMA0]; ALL_TAC] THEN
  SUBGOAL_THEN `fdim
      {f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f} =
                CARD(B0:(complex->complex)->bool)` SUBST1_TAC THENL
   [MATCH_MP_TAC FDIM_BASIS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GAMMA0_WEIGHT_TWO_INDEPENDENT_LE_GENUS_FORMULA THEN
    UNDISCH_TAC
     `fbasis {f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}
             (B0:(complex->complex)->bool)` THEN
    REWRITE_TAC[fbasis; findep; SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    MP_TAC(SPEC `N:num` GAMMA0_GENUS_FORMULA_LE_DIM_S2) THEN
    ASM_REWRITE_TAC[gamma0_genus_formula_le_dim_s2] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:(complex->complex)->bool`
      STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&(CARD(B:(complex->complex)->bool)):real` THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC FINDEP_CARD_LE THEN
    EXISTS_TAC `{f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`
    THEN
    ASM_SIMP_TAC[FBASIS_FDIMLE] THEN
    ASM_REWRITE_TAC[findep; SUBSET; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* GAMMA0_PARABOLIC_HOMS_LE_TWO_DIM_S2                                       *)
(* A linearly independent finite family of parabolic homomorphisms on        *)
(* Gamma0(N) has at most 2 * dim S2(Gamma0(N)) members.                      *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PARABOLIC_HOMS_LE_TWO_DIM_S2 = prove
 (`!N (J:B->bool) (fhom:B->mat2->complex).
        ~(N = 0) /\ FINITE J /\
        (!j. j IN J ==> sl2z_parabolic_hom (congruence_subgroup_0 N) (fhom j))
            /\
        (!c.
         (!A. A IN congruence_subgroup_0 N
          ==> vsum J (\j. c j * fhom j A) = Cx(&0))
             ==> !j. j IN J ==> c j = Cx(&0))
        ==> CARD J <= 2 * fdim {f | cusp_form 2 (congruence_subgroup_0 N) f}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[GAMMA0_DIM_S2_EQ_GENUS_FORMULA] THEN
  MATCH_MP_TAC GAMMA0_PARABOLIC_HOMS_BOUND THEN
  EXISTS_TAC `fhom:B->mat2->complex` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* X0_FUNCTION_FIELD_ONE_GENUS_ZERO                                          *)
(* The function field of X0(1) has genus 0, over any field k, with no        *)
(* perfect_field hypothesis.                                                 *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_ONE_GENUS_ZERO = prove
 (`!k:A ring.
        field k ==> curve_genus (k,x0_function_field k 1) (laurent_const k) =
            0`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[X0_FUNCTION_FIELD_ONE] THEN
  REWRITE_TAC[SET_RULE `s UNION {a:B} = a INSERT s`] THEN
  SUBGOAL_THEN `field_extension (k,laurent_field k) (laurent_const (k:A ring))`
    ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_FIELD) THEN
    ASM_REWRITE_TAC[field_extension; ring_monomorphism] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (k,subfield_generated (laurent_field k)
         (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)))
     (laurent_const (k:A ring))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`;
                 `laurent_const (k:A ring)`; `modular_jq (k:A ring)`]
    RATFUNC_SUBFIELD_ISOMORPHISM) THEN
  ASM_SIMP_TAC[MODULAR_JQ_TRANSCENDENTAL] THEN
  DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `k:A ring` CURVE_GENUS_RATFUNC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CURVE_GENUS_TRANSPORT THEN
  ASM_SIMP_TAC[RATFUNC_FIELD_EXTENSION] THEN ASM_SMT_TAC[]);;
