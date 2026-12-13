(* ========================================================================= *)
(* The node value law of a prolongation tuple of X_0(N q) from its           *)
(* regularity law, for the set of the supersingular places.                  *)
(*                                                                           *)
(* The square of the arithmetic Frobenius fixes every supersingular place of *)
(* x0_function_field k N (X0_SS_PLACES_FROB_SQ_FIXED), so the statement is   *)
(* X0NQ_NODE_VALUE_LAW_OF_REGULARITY_LAW_FIXED at the set of the             *)
(* supersingular places.                                                     *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_nodevalue_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0ss_cards.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_nodevalue_base.ml";;
type_invention_error := true;;

let mg_x0model_nodevalue_saved_interface = !the_interface;;
prioritize_num();;

let X0NQ_NODE_VALUE_LAW_OF_REGULARITY_LAW = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 Ws.
     field k0 /\ algebraically_closed_field k0 /\
         algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
         valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
         ring_homomorphism(subring_generated k0 v,k) red /\
         hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq N
         q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
         ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
         ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
         k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v red
         (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ algebraically_closed_field k
         /\ ~(q divides N) /\ FINITE Ws /\ (!w. w IN Ws <=> w IN ss_places q N
         k) /\ prolong_tuple_regularity_law k k0 hq q N sp kr
         (redbar,iota,(w1,r1),(w2,r2)) Ws
     ==> prolong_tuple_node_value_law k k0 hq q N sp kr
         (redbar,iota,(w1,r1),(w2,r2)) Ws`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC X0NQ_NODE_VALUE_LAW_OF_REGULARITY_LAW_FIXED THEN
  MAP_EVERY EXISTS_TAC
   [`v:B->bool`; `m:B->bool`; `red:B->A`;
       `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`; `res:B->C`]
       THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN DISCH_TAC THEN
      CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN SIMP_TAC[SS_PLACES; IN_ELIM_THM];
    MATCH_MP_TAC X0_SS_PLACES_FROB_SQ_FIXED THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0model_nodevalue_saved_interface;;
type_invention_error := mg_x0model_nodevalue_saved_tie;;
