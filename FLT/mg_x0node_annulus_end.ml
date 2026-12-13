(* ========================================================================= *)
(* The pair of annuli at a node of X_0(N q) and its attachments, from the    *)
(* order law at the fixed places                                             *)
(*                                                                           *)
(* For a supersingular place w of level N, node coordinates (x,y) over a     *)
(* number field Kf and a crossing presentation x y = vpi^(ew eK) un, with    *)
(* q = vpi^eK eps in the coefficient ring: the places of level N q over w    *)
(* are an annulus with parameter y and one with parameter x / un, both of    *)
(* modulus vpi^(ew eK), whose absolute value is that of q^ew; they are       *)
(* attached at w and at Frobenius w to every chart of the first and of the   *)
(* second prolongation with these nodes, and the parameter y takes values    *)
(* of two different absolute values                                         *)
(* (X0NQ_ANNULUS_PAIR_ATTACHED_OF_ORDER_LAW). The proof rests on             *)
(* X0NQ_NODE_ANNULUS_OF_ORDER_LAW: of the laws of the model it uses the      *)
(* order law at the fixed places and the value integrality law, and no       *)
(* completion of the node ring. The statements in the context of the model   *)
(* with its saturated node ring follow                                       *)
(* (X0NQ_ANNULUS_PAIR_ATTACHED_EXPLICIT, X0NQ_ANNULUS_PAIR_ATTACHED).        *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)
let mg_x0node_annulus_end_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_annulus.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_frobsq.ml";;
type_invention_error := true;;

let mg_x0node_annulus_end_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The pair of annuli with its parameters written out                        *)
(* ------------------------------------------------------------------------- *)

(* The pair of annuli over a supersingular place w fixed by the square of    *)
(* Frobenius: the first annulus has the parameter y, the second x / un, the  *)
(* modulus is vpi^(ew eK) with the absolute value of q^ew, each is attached  *)
(* to every chart of its prolongation that has the node (w, or Frobenius w)  *)
(* among its nodes, and y takes values of two different absolute values.     *)
let X0NQ_ANNULUS_PAIR_ATTACHED_OF_ORDER_LAW = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 Kf w vpi eK eps x y ew un abv.
     field k0 /\ algebraically_closed_field k0 /\
     algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
     valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
     IMAGE res v = ring_carrier kr /\
     prolongation_tuple k k0 hq q N v red (kr,res)
       (redbar,iota,(w1,r1),(w2,r2)) /\
     algebraically_closed_field k /\
     prolong_tuple_order_law_fixed k k0 hq q N sp kr
       (redbar,iota,(w1,r1),(w2,r2)) /\
     Kf subfield_of k0 /\ number_field(subfield_generated k0 Kf) /\
     w IN ss_places q N k /\
     frob_on_places_geom_level k q N (frob_on_places_geom_level k q N w) =
     w /\
     prolong_tuple_value_integrality_law k0 hq q N v sp w1 w2 w /\
     vpi IN coeff_subring v Kf /\
     (!d. d IN coeff_subring v Kf
          ==> (red d = ring_0 k <=>
               ?d'. d' IN coeff_subring v Kf /\ d = ring_mul k0 vpi d')) /\
     ring_unit (subring_generated k0 (coeff_subring v Kf)) eps /\
     ring_of_num k0 q = ring_mul k0 (ring_pow k0 vpi eK) eps /\
     prolong_tuple_node_coordinates k k0 hq q N sp kr
       (redbar,iota,(w1,r1),(w2,r2)) Kf w (x,y) /\
     ring_unit (subring_generated (modular_function_field_bar k0 hq (N * q))
                  (prolong_tuple_node_integers_over k0 hq q N sp w1 w2 Kf w))
               un /\
     ring_mul (modular_function_field_bar k0 hq (N * q)) x y =
     ring_mul (modular_function_field_bar k0 hq (N * q))
       (ring_pow (modular_function_field_bar k0 hq (N * q))
          (laurent_const k0 vpi) (ew * eK)) un /\
     absolute_value k0 abv /\
     (!a. a IN ring_carrier k0 ==> (a IN v <=> abv a <= &1))
     ==> ?adom.
           curve_annulus (k0,modular_function_field_bar k0 hq (N * q))
               (laurent_const k0) v
             (adom,y,ring_pow k0 vpi (ew * eK)) /\
           curve_annulus (k0,modular_function_field_bar k0 hq (N * q))
               (laurent_const k0) v
             (adom,ring_mul (modular_function_field_bar k0 hq (N * q)) x
                 (ring_inv (modular_function_field_bar k0 hq (N * q)) un),
              ring_pow k0 vpi (ew * eK)) /\
           ~(ring_pow k0 vpi (ew * eK) = ring_0 k0) /\
           ring_mul (modular_function_field_bar k0 hq (N * q)) (ring_mul
               (modular_function_field_bar k0 hq (N * q)) x (ring_inv
               (modular_function_field_bar k0 hq (N * q)) un)) y =
           laurent_const k0 (ring_pow k0 vpi (ew * eK)) /\
           (!cdom nodes pm.
              w IN nodes
              ==> curve_annulus_attached (k0,modular_function_field_bar k0 hq
                  (N * q)) (laurent_const k0) v
                    (adom,y,ring_pow k0 vpi (ew * eK)) (x0_function_field k
                        N,laurent_const k o red)
                    (w1,iota o r1) (cdom,nodes,pm) w) /\
           (!cdom nodes pm.
              IMAGE (FST(arith_frob_c k q N)) w IN nodes
              ==> curve_annulus_attached (k0,modular_function_field_bar k0 hq
                  (N * q)) (laurent_const k0) v
                    (adom,ring_mul (modular_function_field_bar k0 hq (N * q)) x
                        (ring_inv (modular_function_field_bar k0 hq (N * q))
                        un),
                     ring_pow k0 vpi (ew * eK)) (x0_function_field k
                        N,laurent_const k o red)
                    (w2,iota o r2) (cdom,nodes,pm) (IMAGE (FST(arith_frob_c k q
                        N)) w)) /\
           (?Q1 Q2. Q1 IN adom /\ Q2 IN adom /\
                    ~(abv(curve_eval (k0,modular_function_field_bar k0 hq (N *
                        q)) (laurent_const k0) Q1 y) = abv(curve_eval
                        (k0,modular_function_field_bar k0 hq (N * q))
                        (laurent_const k0) Q2 y))) /\
           (!W. W IN adom <=>
                curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\ place_spec_reduce_fst k0 hq N q sp
                    W = w /\ ~(place_spec_strict_fst k k0 hq N q sp W) /\
                    ~(place_spec_strict_snd k k0 hq N q sp W)) /\
           abv(ring_pow k0 vpi (ew * eK)) = abv(ring_of_num k0 q) pow ew`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "kr"; "res";
    "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "Kf"; "w"; "vpi"; "x"; "y";
    "un"]
   (fun vs -> MP_TAC(ISPECL (butlast vs @ [`ew * eK`; last vs])
      X0NQ_NODE_ANNULUS_OF_ORDER_LAW)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `valuation_subring (k0:B ring) v` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`; `m:B->bool`;
    `Kf:B->bool`; `vpi:B`; `eK:num`; `eps:B`; `abv:B->real`; `ew:num`]
   X0NQ_NODE_MODULUS_ABS) THEN
  mg_x0node_ants [] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  mg_x0node_vars ["y"] (fun vs ->
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`; `v:B->bool`;
      `{W | curve_place
              (k0,modular_function_field_bar (k0:B ring) hq (N * q))
              (laurent_const k0) W /\
            place_spec_reduce_fst k0 hq N q
              (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
                  ((((1->num)->A)#((1->num)->A)->bool)->bool)) W = w}`;
      hd vs; `ring_pow k0 (vpi:B) (ew * eK)`; `abv:B->real`]
     CURVE_ANNULUS_TWO_VALUES)) THEN
  mg_x0node_ants [] THEN DISCH_TAC THEN
  EXISTS_TAC
   `{W | curve_place (k0,modular_function_field_bar (k0:B ring) hq (N * q))
                     (laurent_const k0) W /\
         place_spec_reduce_fst k0 hq N q
           (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
               ((((1->num)->A)#((1->num)->A)->bool)->bool)) W = w}` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    mg_x0node_vars
     ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "w"; "W"]
     (fun vs -> MP_TAC(ISPECL vs X0NQ_NOT_STRICT_OF_REDUCE_FST_FIXED)) THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_annulus_end_saved_interface;;
type_invention_error := mg_x0node_annulus_end_saved_tie;;
