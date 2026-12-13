(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the tube of a node     *)
(* from the order law at fixed places.                                       *)
(*                                                                           *)
(* Let w be a supersingular place of the residue curve X_0(N) over k, and    *)
(* let the prolongation tuple have the order law at the places fixed by the  *)
(* square of Frobenius.                                                      *)
(*   X0NQ_NODE_VALUE_INTEGRALITY_OF_ORDER_LAW  the values of the node        *)
(*       integers at w at the places of level N q over w lie in v (the       *)
(*       theorem X0NQ_NODE_RESIDUES_REGULAR_FIXED at the value of the        *)
(*       function at the place);                                             *)
(*   X0NQ_NODE_TUBE_OF_ORDER_LAW  the places of level N q over w with the    *)
(*       two prolongations of the tuple and the places w, Frobenius w of     *)
(*       the residue curve are the tube of a node (X0NQ_NODE_TUBE with its   *)
(*       two antecedents on w discharged: the square of Frobenius fixes w,   *)
(*       and the values are integral).                                       *)
(*                                                                           *)
(* The two theorems rest on the theorem that the square of the arithmetic    *)
(* Frobenius fixes the supersingular places (X0_SS_PLACES_FROB_SQ_FIXED of   *)
(* FLT/mg_x0ss_cards.ml; it enters directly and through                      *)
(* X0NQ_SS_PLACE_FROBENIUS_SQUARE).                                          *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
let mg_x0node_glue_tube_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_annulus.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_noderesidues.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0node_frobsq.ml";;
type_invention_error := false;;
needs "FLT/mg_x0ss_cards.ml";;
type_invention_error := true;;

let mg_x0node_glue_tube_saved_interface = !the_interface;;
prioritize_num();;

(* The labels of the hypotheses of the two theorems, and their variables.    *)
let mg_x0ngt_labels =
  "fk0 ac0 alg pq nz vl fk ch hred ha hb ps fkr hres ires kres pt " ^
  "ack nd ol ss";;

let mg_x0ngt_names =
  ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "kr"; "res";
   "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "w"];;

(* ------------------------------------------------------------------------- *)
(* The values of the node integers at the places over w are integral         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_NODE_VALUE_INTEGRALITY_OF_ORDER_LAW = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 w.
     field k0 /\ algebraically_closed_field k0 /\
     algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
     valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     hecke_alpha_bar_integral k0 hq N q /\
     hecke_beta_bar_integral k0 hq N q /\
     place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
     ring_homomorphism(subring_generated k0 v,kr) res /\
     IMAGE res v = ring_carrier kr /\
     (!a. a IN v
          ==> (res a = ring_0 kr <=>
               a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
     prolongation_tuple k k0 hq q N v red (kr,res)
       (redbar,iota,(w1,r1),(w2,r2)) /\
     algebraically_closed_field k /\ ~(q divides N) /\
     prolong_tuple_order_law_fixed k k0 hq q N sp kr
       (redbar,iota,(w1,r1),(w2,r2)) /\
     w IN ss_places q N k
     ==> prolong_tuple_value_integrality_law k0 hq q N v sp w1 w2 w`,
  REPEAT GEN_TAC THEN INTRO_TAC mg_x0ngt_labels THEN
  USE_THEN "ss" (STRIP_ASSUME_TAC o
    REWRITE_RULE[SS_PLACES; IN_ELIM_THM; IS_SUPERSINGULAR_PLACE]) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  (LABEL_TAC "hq") THENL
   [USE_THEN "alg" MP_TAC THEN
    SIMP_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  mg_x0node_vars ["k"; "q"; "N"; "w"]
   (fun vs -> MP_TAC(ISPECL vs X0_SS_PLACES_FROB_SQ_FIXED)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[PROLONG_TUPLE_VALUE_INTEGRALITY_LAW] THEN
  MAP_EVERY X_GEN_TAC
   [`f:((1->num)->B)#((1->num)->B)->bool`;
    `U:(((1->num)->B)#((1->num)->B)->bool)->bool`] THEN
  INTRO_TAC "fn cu ru" THEN
  SUBGOAL_THEN `(f:((1->num)->B)#((1->num)->B)->bool) IN U` ASSUME_TAC THENL
   [USE_THEN "fn" (MP_TAC o
      REWRITE_RULE[PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM]) THEN
    mg_x0node_vars ["U"]
     (fun vs -> DISCH_THEN(MP_TAC o SPECL vs o CONJUNCT2 o CONJUNCT2)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cu" (STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `(f:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier(modular_function_field_bar k0 hq (N * q))`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  mg_x0node_vars mg_x0ngt_names
   (fun vs -> MP_TAC(ISPECL vs X0NQ_NODE_RESIDUES_REGULAR_FIXED)) THEN
  ASM_REWRITE_TAC[] THEN
  mg_x0node_vars ["f"] (fun vs -> DISCH_THEN(MP_TAC o SPECL vs)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `a':A`
   (MP_TAC o last o CONJUNCTS))) THEN
  mg_x0node_vars ["U"; "f"]
   (fun vs ->
      let e = list_mk_icomb "curve_eval"
       [`(k0:B ring,modular_function_field_bar k0 (hq:real->B) (N * q))`;
        `laurent_const (k0:B ring)`; hd vs; hd(tl vs)] in
      DISCH_THEN(MP_TAC o SPECL [hd vs; e]) THEN
      MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
        `laurent_const (k0:B ring)`; hd vs; hd(tl vs); e]
       CURVE_HAS_VALUE_EQ_EVAL)) THEN
  ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN
    MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tube of a node at a supersingular place                               *)
(* ------------------------------------------------------------------------- *)

let X0NQ_NODE_TUBE_OF_ORDER_LAW = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 w.
     field k0 /\ algebraically_closed_field k0 /\
     algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
     valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     hecke_alpha_bar_integral k0 hq N q /\
     hecke_beta_bar_integral k0 hq N q /\
     place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
     ring_homomorphism(subring_generated k0 v,kr) res /\
     IMAGE res v = ring_carrier kr /\
     (!a. a IN v
          ==> (res a = ring_0 kr <=>
               a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
     prolongation_tuple k k0 hq q N v red (kr,res)
       (redbar,iota,(w1,r1),(w2,r2)) /\
     algebraically_closed_field k /\ ~(q divides N) /\
     prolong_tuple_order_law_fixed k k0 hq q N sp kr
       (redbar,iota,(w1,r1),(w2,r2)) /\
     w IN ss_places q N k
     ==> curve_node_tube (k0,modular_function_field_bar k0 hq (N * q))
           (laurent_const k0) v
           (x0_function_field k N,laurent_const k o red) (w1,iota o r1)
           (x0_function_field k N,laurent_const k o red) (w2,iota o r2)
           (w,IMAGE (FST(arith_frob_c k q N)) w)
           {W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) W /\
                place_spec_reduce_fst k0 hq N q sp W = w}`,
  REPEAT GEN_TAC THEN INTRO_TAC mg_x0ngt_labels THEN
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "w"]
   (fun vs -> MP_TAC(ISPECL vs X0NQ_SS_PLACE_FROBENIUS_SQUARE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  mg_x0node_vars mg_x0ngt_names
   (fun vs -> MP_TAC(ISPECL vs
      X0NQ_NODE_VALUE_INTEGRALITY_OF_ORDER_LAW)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  mg_x0node_vars mg_x0ngt_names
   (fun vs -> MP_TAC(ISPECL vs X0NQ_NODE_TUBE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_glue_tube_saved_interface;;
type_invention_error := mg_x0node_glue_tube_saved_tie;;
