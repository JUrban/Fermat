(* ========================================================================= *)
(* The two restrictions of a place of X_0(N l) to X_0(N): the statement on   *)
(* the function fields in characteristic q.                                  *)
(*                                                                           *)
(* For an algebraically closed field k of prime characteristic q, N prime    *)
(* to q and a prime l other than q: at a place y' of the function field of   *)
(* X_0(N l) at which j is finite, and a curve E0 over k with the invariant   *)
(* j(y'), there is a cyclic subgroup H of order N l of E0 whose orbit under  *)
(* the automorphisms of E0 has the ramification index of y' over the j-line  *)
(* as its length, and such that: if Velu's quotient of E0 by the part G of   *)
(* order l of H is carried back to E0 by a change of variables that maps the *)
(* image of H onto l H, then the restrictions of y' to the function field of *)
(* X_0(N) along the inclusion and along the substitution q -> q^l are equal  *)
(* (X0_TOWER_PLACE_RESTRICTIONS_EQ).                                         *)
(*                                                                           *)
(* The proof: X0_MODEL_TOWER_PLACE_RESTRICTIONS of                           *)
(* FLT/mg_x0moduli_tower.ml (the statement in every model) at the model      *)
(* of FLT/mg_x0moduli_model.ml at the level N l, with the degrees over       *)
(* the j-line of FLT/mg_x0moduli_stab.ml at the levels N and N l and         *)
(* the equality of the function field with the full field at these levels    *)
(* (FLT/modcurve_fullcpsi.ml).                                               *)
(*                                                                           *)
(* Numeral priorities: num, real, int from the top, pinned after the needs   *)
(* lines; the interface is restored at the end.                              *)
(* ========================================================================= *)

let mg_x0moduli_pair_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0moduli_model.ml";;
type_invention_error := false;;
needs "FLT/mg_x0moduli_stab.ml";;
type_invention_error := false;;
needs "FLT/mg_x0moduli_tower.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fullcpsi.ml";;
type_invention_error := false;;

let mg_x0moduli_pair_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The two restrictions of a place of X_0(N l) at which j is finite.         *)
(* ------------------------------------------------------------------------- *)

let X0_TOWER_PLACE_RESTRICTIONS_EQ = prove
 (`!(k:A ring) q N l y' a1 a2 a3 a4 a6.
     algebraically_closed_field k /\ prime q /\ ring_char k = q /\
     ~(N = 0) /\ ~(q divides N) /\ prime l /\ ~(l = q) /\
     curve_place (k,x0_function_field k (N * l)) (laurent_const k) y' /\
     modular_jq k IN y' /\
     a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
     a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
     ~(ec_disc (k,a1,a2,a3,a4,a6) = ring_0 k) /\
     ec_jinv (k,a1,a2,a3,a4,a6) =
     curve_eval (k,x0_function_field k (N * l)) (laurent_const k) y'
                (modular_jq k)
     ==> ?H. H subgroup_of ec_group (k,a1,a2,a3,a4,a6) /\
             cyclic_group
              (subgroup_generated (ec_group (k,a1,a2,a3,a4,a6)) H) /\
             H HAS_SIZE (N * l) /\
             place_ramification_j k (N * l) y' *
             CARD {c | c IN ec_aut (k,a1,a2,a3,a4,a6) /\
                       IMAGE (ec_cov_point k c) H = H} =
             CARD (ec_aut (k,a1,a2,a3,a4,a6)) /\
             (!g. g IN ec_covs k /\
                  ec_cov
                   (ec_velu (k,a1,a2,a3,a4,a6)
                     {P | P IN H /\
                          group_pow (ec_group (k,a1,a2,a3,a4,a6)) P l =
                          NONE}) g =
                  (k,a1,a2,a3,a4,a6) /\
                  IMAGE (ec_cov_point k g)
                   (IMAGE
                     (ec_velu_map (k,a1,a2,a3,a4,a6)
                       {P | P IN H /\
                            group_pow (ec_group (k,a1,a2,a3,a4,a6)) P l =
                            NONE}) H) =
                  IMAGE (\P. group_pow (ec_group (k,a1,a2,a3,a4,a6)) P l) H
                  ==> {c | c IN ring_carrier (x0_function_field k N) /\
                           c IN y'} =
                      {c | c IN ring_carrier (x0_function_field k N) /\
                           laurent_qexpand k l c IN y'})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(N * l = 0) /\ ~(q divides N * l)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_0];
      ASM_MESON_TAC[PRIME_DIVPROD; DIVIDES_PRIME_PRIME]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N * l`] X0_FUNCTION_FIELD_TORSION_MODEL) THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`L:((((1->num)->A)#((1->num)->A)->bool)#num) ring`;
    `h:A->(((1->num)->A)#((1->num)->A)->bool)#num`;
    `t:(((1->num)->A)#((1->num)->A)->bool)#num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)#num`;
    `C:(((((1->num)->A)#((1->num)->A)->bool)#num)#
        ((((1->num)->A)#((1->num)->A)->bool)#num))option->bool`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE
   [`:(((1->num)->A)#((1->num)->A)->bool)#num`,`:B`]
   X0_MODEL_TOWER_PLACE_RESTRICTIONS) THEN
  MAP_EVERY EXISTS_TAC
   [`L:((((1->num)->A)#((1->num)->A)->bool)#num) ring`;
    `h:A->(((1->num)->A)#((1->num)->A)->bool)#num`;
    `t:(((1->num)->A)#((1->num)->A)->bool)#num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)#num`;
    `C:(((((1->num)->A)#((1->num)->A)->bool)#num)#
        ((((1->num)->A)#((1->num)->A)->bool)#num))option->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC X0_FUNCTION_FIELD_EQ_FULL_RING_CHAR THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC X0_FUNCTION_FIELD_EQ_FULL_RING_CHAR THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC X0_FUNCTION_FIELD_DEGREE_OVER_JQ_CHAR THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC X0_FUNCTION_FIELD_DEGREE_OVER_JQ_CHAR THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]]);;

the_interface := mg_x0moduli_pair_saved_interface;;
type_invention_error := mg_x0moduli_pair_saved_tie;;
