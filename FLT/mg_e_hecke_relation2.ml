(* ========================================================================= *)
(* Integer relations among the Hecke operators of J_0(N) hold on the cusp    *)
(* forms.                                                                    *)
(*                                                                           *)
(* Let t be an integer polynomial in the Hecke operators at the primes that  *)
(* kills J_0(N). The Hecke algebra of the cusp forms of weight 2 on          *)
(* Gamma_0(N) acts faithfully on J_0(N)                                      *)
(* (GAMMA0_HECKE_PROJ_EQ_ZERO_OF_KILLS_JZERO of                              *)
(* FLT/mg_jzero_heckefaith.ml), so the image of t in that algebra            *)
(* is zero (HECKE_ANNIHILATOR_JZERO_HECKE_PROJ). For t in the T_l with l     *)
(* prime, not dividing N and outside a set sp, the image is the value of t   *)
(* at the T_l in the Hecke algebra away from sp                              *)
(* (HECKE_RELATION_JZERO_CUSP_FORM).                                         *)
(*                                                                           *)
(* The variant of prove is that of FLT/mg_e_hecke_relation.ml.               *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs; the    *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_e_hecke_relation2_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_jzero_heckefaith.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "100/green.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "100/perfect.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_period_lattice_hecke.ml";;

let mg_e_hecke_relation2_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* An element of hecke_alg that kills J_0(N) has image zero in the Hecke     *)
(* algebra of the cusp forms of weight 2 on Gamma_0(N).                      *)
(* ------------------------------------------------------------------------- *)

let HECKE_ANNIHILATOR_JZERO_HECKE_PROJ = prove
 (`!(k:B ring) (h:real->B) (N:num) (t:(num->num)->int).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(N = 0) /\
     (!q. prime q ==> hecke_inputs_along k h N q) /\
     hecke_operators_commute_bar k h N /\
     t IN ring_carrier hecke_alg /\
     (!x. x IN group_carrier(jzero k h N)
          ==> hecke_module_bar k h N t x = group_id(jzero k h N))
     ==> gamma0_hecke_proj N t = ring_0(gamma0_hecke_algebra N {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GAMMA0_HECKE_PROJ_EQ_ZERO_OF_KILLS_JZERO THEN
  MAP_EVERY EXISTS_TAC [`k:B ring`; `h:real->B`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integer relations: an integer polynomial in the T_l, l prime, not     *)
(* dividing N and outside sp, that kills J_0(N) is zero in the Hecke algebra *)
(* of the cusp forms away from sp.                                           *)
(* ------------------------------------------------------------------------- *)

let HECKE_RELATION_JZERO_CUSP_FORM = prove
 (`!(k:B ring) (h:real->B) (N:num) (sp:num->bool) (t:(num->num)->int).
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\
    (!q. prime q ==> hecke_inputs_along k h N q) /\
    hecke_operators_commute_bar k h N /\
    t IN ring_carrier
          (poly_ring integer_ring
             {l | prime l /\ ~(l divides N) /\ ~(l IN sp)}) /\
    (!x. x IN group_carrier(jzero k h N)
         ==> hecke_module_bar k h N t x = group_id(jzero k h N))
    ==> poly_extend (integer_ring,gamma0_hecke_algebra N sp)
          (ring_of_int (gamma0_hecke_algebra N sp))
          (\l. heckerest N (hecke l 2)) t =
        ring_0(gamma0_hecke_algebra N sp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP GAMMA0_HECKE_PROJ_POLY_EXTEND) THEN
  REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `t:(num->num)->int`]
    HECKE_ANNIHILATOR_JZERO_HECKE_PROJ) THEN
  ASM_REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[hecke_alg] THEN
  MATCH_MP_TAC POLY_RING_MONO THEN
  EXISTS_TAC `{l | prime l /\ ~(l divides N) /\ ~(l IN sp)}` THEN
  ASM_REWRITE_TAC[] THEN SET_TAC[]);;

the_interface := mg_e_hecke_relation2_saved_interface;;
type_invention_error := mg_e_hecke_relation2_saved_tie;;
