(* ========================================================================= *)
(* The function field of X_0(N) and the q-expansion function field of        *)
(* Gamma_0(N) over a field in which N is not zero.                           *)
(*                                                                           *)
(* By QEXP_FIELD_GAMMA0_EQ_X0_FULL_OF_DEGREE (FLT/mg_bridge_field.ml) the    *)
(* two fields are equal as soon as the function field of level N has degree  *)
(* psi(N) over k(j). Over a field k in which N is not zero that degree is    *)
(* the theorem FINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_FIELD_FULLC_DEDEKIND_  *)
(* PSI of FLT/modcurve_fullcpsi.ml. (In characteristic zero the equality of  *)
(* the two fields is CB1_QEXP_GAMMA0_CHAR_0 of FLT/mg_bridge_field.ml.)      *)
(*                                                                           *)
(* CB1_QEXP_GAMMA0_OF_NONZERO: the equality of the two fields.               *)
(* CB1_XH_UNITS_C: the field and the Jacobian of level H = all units over k  *)
(* (xh_function_field_c, FLT/mf_levelhgauss.ml; jacobian_xh_c,               *)
(* FLT/xhoperators.ml) are the function field of level N over k and its      *)
(* group of classes of degree zero (jzero_c, FLT/jzerofrobmodl.ml).          *)
(* ========================================================================= *)

let mg_bridge_field_l_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_bridge_field.ml";;
type_invention_error := false;;
needs "FLT/xhoperators.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/jzerofrobmodl.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x1.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fullcpsi.ml";;
type_invention_error := false;;

let mg_bridge_field_l_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let CB1_QEXP_GAMMA0_OF_NONZERO = prove
 (`!(k:A ring) N.
      field k /\ ~(N = 0) /\ ~(ring_of_num k N = ring_0 k)
      ==> qexp_function_field_c k (congruence_subgroup_0 N) =
          x0_function_field_full k N`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC QEXP_FIELD_GAMMA0_EQ_X0_FULL_OF_DEGREE THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC
    FINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_FIELD_FULLC_DEDEKIND_PSI THEN
  ASM_REWRITE_TAC[]);;

let CB1_XH_UNITS_C = prove
 (`!(k:A ring) N.
      field k /\ ~(N = 0) /\ ~(ring_of_num k N = ring_0 k)
      ==> xh_function_field_c k N {x:int | coprime(x,&N)} =
          x0_function_field_full k N /\
          jacobian_xh_c k N {x:int | coprime(x,&N)} = jzero_c k N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[xh_function_field_c; CB1_UNITS] THEN
    MATCH_MP_TAC CB1_QEXP_GAMMA0_OF_NONZERO THEN ASM_REWRITE_TAC[];
    SIMP_TAC[jacobian_xh_c; jzero_c]]);;

the_interface := mg_bridge_field_l_saved_interface;;
type_invention_error := mg_bridge_field_l_saved_tie;;
