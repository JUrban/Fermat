(* ========================================================================= *)
(* The pair of annuli over a supersingular place of X_0(N q), from the       *)
(* crossing equation over the rationals                                      *)
(*                                                                           *)
(* In the context of the covering of X_0(N q) at a prime q not dividing N    *)
(* (a valuation ring v of k0 over q with residue field (k,red) and an        *)
(* absolute value with unit ball v, a place specialization, a prolongation   *)
(* tuple over (k,red) that is a model with the regularity law, the node      *)
(* value law and the order law): at a supersingular place w the places of    *)
(* level N q whose first reduction is w and which are of neither strict      *)
(* kind are an annulus with the parameters t = y and t' = x / un and the     *)
(* modulus q^n, n = place_width_char k q N w, attached to the first          *)
(* prolongation at w and to the second at the Frobenius image of w, where    *)
(* (x,y) are node coordinates at w over a subfield Kf of k0 fixed by         *)
(* inertia with x y = q^n un (X0NQ_COVER_ANNULUS_NAMED_OF_CROSSING); and the *)
(* same without the names of the parameters                                  *)
(* (X0NQ_COVER_ANNULUS_OF_CROSSING).                                         *)
(*                                                                           *)
(* How the proof goes. The crossing presentation is                          *)
(* X0NQ_NODE_CROSSING_PRESENTATION (FLT/mg_x0node_unit_crossing.ml):         *)
(* Kf is the image of the rationals and un = 1. The pair of attached annuli  *)
(* is X0NQ_ANNULUS_PAIR_ATTACHED_OF_ORDER_LAW (FLT/                          *)
(* mg_x0node_annulus_end.ml) with the uniformizer q: it asks the order law,  *)
(* the value integrality law at w and that the square of Frobenius fixes w,  *)
(* and no ideal of the node ring. The value integrality law is               *)
(* X0NQ_SS_VALUE_INTEGRALITY_LAW (FLT/mg_x0ss_cards.ml), the square of       *)
(* Frobenius X0NQ_SS_PLACE_FROBENIUS_SQUARE (FLT/mg_x0node_frobsq.ml);       *)
(* the presentation and the law are used at the residue field (k,red).       *)
(*                                                                           *)
(* The needs lines: the vocabulary of coverings first (its files use the     *)
(* name places as a variable and are read before the files of the model);    *)
(* the line with priorities makes the files of the node read under the       *)
(* order of the numeral priorities of their other loads.                     *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)
let mg_x0node_crossing_cover_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_cover_base.ml";;
type_invention_error := false;;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/mg_x0node_unit_crossing.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_frobsq.ml";;
type_invention_error := false;;
needs "FLT/mg_x0ss_cards.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_annulus_end.ml";;
type_invention_error := true;;

let mg_x0node_crossing_cover_saved_interface = !the_interface;;
prioritize_num();;

(* The two annuli over a supersingular place w with their parameters: the    *)
(* first is the coordinate y of a crossing presentation x y = q^n un at w    *)
(* over a field fixed by inertia, the second is x / un, the modulus is q^n.  *)
let X0NQ_COVER_ANNULUS_NAMED_OF_CROSSING = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    redbar iota w1 r1 w2 r2 abv w.
     field k0 /\ algebraically_closed_field k0 /\
     algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
     ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\ field k /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     IMAGE red v = ring_carrier k /\
     (!a. a IN v ==> (red a = ring_0 k <=>
                      a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
     absolute_value k0 abv /\
     (!a. a IN ring_carrier k0 ==> (a IN v <=> abv a <= &1)) /\
     hecke_alpha_bar_integral k0 hq N q /\
     hecke_beta_bar_integral k0 hq N q /\
     place_specialization k k0 hq N q v m red sp sppic /\
     prolongation_tuple k k0 hq q N v red (k,red)
       (redbar,iota,(w1,r1),(w2,r2)) /\
     prolong_tuple_is_model k k0 hq q N v red sp k
       (redbar,iota,(w1,r1),(w2,r2)) /\
     prolong_tuple_regularity_law k k0 hq q N sp k
       (redbar,iota,(w1,r1),(w2,r2)) (ss_places q N k) /\
     prolong_tuple_node_value_law k k0 hq q N sp k
       (redbar,iota,(w1,r1),(w2,r2)) (ss_places q N k) /\
     prolong_tuple_order_law_fixed k k0 hq q N sp k
       (redbar,iota,(w1,r1),(w2,r2)) /\
     w IN ss_places q N k
     ==> ?adom t t' qm.
           curve_annulus (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) v (adom,t,qm) /\
           curve_annulus (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) v (adom,t',qm) /\
           ~(qm = ring_0 k0) /\
           ring_mul (modular_function_field_bar k0 hq (N * q)) t' t =
           laurent_const k0 qm /\
           (?u. u IN v /\ ~(u = ring_0 k0) /\ ring_inv k0 u IN v /\
                qm = ring_mul k0 u
                      (ring_pow k0 (ring_of_num k0 q)
                                (place_width_char k q N w))) /\
           (!dom1 pm1 nodes.
              w IN nodes
              ==> curve_annulus_attached
                    (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) v (adom,t,qm)
                    (x0_function_field k N,laurent_const k o red)
                    (w1,iota o r1) (dom1,nodes,pm1) w) /\
           (!dom2 pm2 nodes.
              IMAGE (FST(arith_frob_c k q N)) w IN nodes
              ==> curve_annulus_attached
                    (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) v (adom,t',qm)
                    (x0_function_field k N,laurent_const k o red)
                    (w2,iota o r2) (dom2,nodes,pm2)
                    (IMAGE (FST(arith_frob_c k q N)) w)) /\
           qm = ring_pow k0 (ring_of_num k0 q) (place_width_char k q N w) /\
           (?Kf x un.
              Kf subfield_of k0 /\
              (!s z. s IN group_carrier
                           (inertia_group(rational_field,k0) hq
                              (subring_generated k0 v) m) /\
                     z IN Kf
                     ==> s z = z) /\
              prolong_tuple_node_coordinates k k0 hq q N sp k
                (redbar,iota,(w1,r1),(w2,r2)) Kf w (x,t) /\
              ring_unit
               (subring_generated (modular_function_field_bar k0 hq (N * q))
                 (prolong_tuple_node_integers_over k0 hq q N sp w1 w2 Kf w))
               un /\
              ring_mul (modular_function_field_bar k0 hq (N * q)) x t =
              ring_mul (modular_function_field_bar k0 hq (N * q))
               (ring_pow (modular_function_field_bar k0 hq (N * q))
                 (laurent_const k0 (ring_of_num k0 q))
                 (place_width_char k q N w)) un /\
              t' = ring_mul (modular_function_field_bar k0 hq (N * q)) x
                    (ring_inv (modular_function_field_bar k0 hq (N * q))
                      un)) /\
           (!W. W IN adom <=>
                curve_place (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) W /\
                place_spec_reduce_fst k0 hq N q sp W = w /\
                ~(place_spec_strict_fst k k0 hq N q sp W) /\
                ~(place_spec_strict_snd k k0 hq N q sp W))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz nd vl fk hr im ker av ub ha hb ps pt mo rl \
             nv ol ww" THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`;
                 `m:B->bool`; `red:B->A`] X0NQ_COVER_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "vs qv qnz qni ch ack pf un" THEN
  SUBGOAL_THEN `FINITE(ss_places q N (k:A ring))` (LABEL_TAC "fin") THENL
   [MATCH_MP_TAC SS_PLACES_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (k0:B ring) q IN ring_carrier k0`
  (LABEL_TAC "qc") THENL [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  (* the crossing presentation over the rationals at w *)
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "redbar";
    "iota"; "w1"; "r1"; "w2"; "r2"; "w"]
   (fun vs ->
      let a,b = chop_list 10 vs in
      MP_TAC(ISPECL
       (a @ [el 0 vs; el 7 vs] @ butlast b @
        [`ss_places q N (k:A ring)`; last b])
       X0NQ_NODE_CROSSING_PRESENTATION)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Kf:B->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "kf1") (CONJUNCTS_THEN2 (LABEL_TAC "kf2")
    (CONJUNCTS_THEN2 (LABEL_TAC "kf3") (CONJUNCTS_THEN2 (LABEL_TAC "kf4")
      (REPEAT_TCL CHOOSE_THEN (LABEL_TAC "pres"))))))) THEN
  (* the value integrality law, and the square of Frobenius at w *)
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "redbar";
    "iota"; "w1"; "r1"; "w2"; "r2"; "w"]
   (fun vs ->
      let a,b = chop_list 10 vs in
      MP_TAC(ISPECL (a @ [el 0 vs; el 7 vs] @ b)
        X0NQ_SS_VALUE_INTEGRALITY_LAW)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "vi") THEN
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "w"]
   (fun vs -> MP_TAC(SPECL vs X0NQ_SS_PLACE_FROBENIUS_SQUARE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fr2") THEN
  USE_THEN "pres" STRIP_ASSUME_TAC THEN
  (* the pair of attached annuli, from the order law *)
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "redbar";
    "iota"; "w1"; "r1"; "w2"; "r2"; "Kf"; "w"; "x"; "y"; "un"; "abv"]
   (fun vs ->
      let a,b = chop_list 10 vs in
      let c,d = chop_list 8 b in
      MP_TAC(ISPECL
       (a @ [el 0 vs; el 7 vs] @ c @
        [`ring_of_num (k0:B ring) q`; `1`; `ring_1 (k0:B ring)`;
         el 0 d; el 1 d; `place_width_char (k:A ring) q N w`;
         el 2 d; el 3 d])
       X0NQ_ANNULUS_PAIR_ATTACHED_OF_ORDER_LAW)) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW_1; RING_MUL_RID] THEN
    REWRITE_TAC[coeff_subring; IN_INTER] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[IN_SUBRING_NUM; SUBFIELD_IMP_SUBRING_OF];
      MP_TAC(ISPEC `subring_generated (k0:B ring) (v INTER Kf)`
        RING_UNIT_1) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `adom:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "e1") (CONJUNCTS_THEN2 (LABEL_TAC "e2")
    (CONJUNCTS_THEN2 (LABEL_TAC "e3") (CONJUNCTS_THEN2 (LABEL_TAC "e4")
     (CONJUNCTS_THEN2 (LABEL_TAC "e5") (CONJUNCTS_THEN2 (LABEL_TAC "e6")
      (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "e8")
        (LABEL_TAC "e9")))))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`adom:((((1->num)->B)#((1->num)->B)->bool)->bool)->bool`;
    `y:((1->num)->B)#((1->num)->B)->bool`;
    `ring_mul (modular_function_field_bar (k0:B ring) hq (N * q))
       (x:((1->num)->B)#((1->num)->B)->bool)
       (ring_inv (modular_function_field_bar k0 hq (N * q)) un)`;
    `ring_pow (k0:B ring) (ring_of_num k0 q)
       (place_width_char (k:A ring) q N w)`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "e1" ACCEPT_TAC;
    USE_THEN "e2" ACCEPT_TAC;
    USE_THEN "e3" ACCEPT_TAC;
    USE_THEN "e4" ACCEPT_TAC;
    MATCH_MP_TAC ABSOLUTE_VALUE_EQ_POW_UNIT THEN EXISTS_TAC `abv:B->real` THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_NUM];
    REPEAT STRIP_TAC THEN USE_THEN "e5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN USE_THEN "e6" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REFL_TAC;
    MAP_EVERY EXISTS_TAC
     [`Kf:B->bool`; `x:((1->num)->B)#((1->num)->B)->bool`;
      `un:((1->num)->B)#((1->num)->B)->bool`] THEN
    ASM_REWRITE_TAC[];
    USE_THEN "e8" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_crossing_cover_saved_interface;;
type_invention_error := mg_x0node_crossing_cover_saved_tie;;
