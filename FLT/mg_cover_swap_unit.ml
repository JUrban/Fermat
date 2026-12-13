(* ========================================================================= *)
(* THE OPERATOR THAT INVERTS THE EXCHANGING AUTOMORPHISM OF A COVERING BY    *)
(* TWO CHARTS, ON THE NODE UNITS.                                            *)
(*                                                                           *)
(* The setting of FLT/mg_cover_swap_toric.ml: a two-component covering,      *)
(* an automorphism that exchanges the two charts with the identity as its    *)
(* residue maps and the map pe of the crossings, and a map U of classes such *)
(* that for every good class x with trivial pair U x is good and its         *)
(* specialization is the inverse of that of the image of x under the         *)
(* automorphism.                                                             *)
(*  - CURVE_COVER_OPERATOR_NODE_UNIT: if the specialization of a good class  *)
(*    y is the node unit of a family u0 of units, then U y is good and its   *)
(*    specialization is the node unit of a family with the value of u0 at    *)
(*    the crossing e as its value at the crossing pe e (the step of          *)
(*    CURVE_COVER_OPERATOR_AT_NODES on one class, as a theorem of its own).  *)
(*  - CURVE_COVER_OPERATOR_NODE_UNIT_EXCHANGE: that family is u0 after the   *)
(*    exchange of the two places of a node, p |-> u0 (SND p,FST p).          *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_cover_swap_unit_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_swap_toric.ml";;
type_invention_error := true;;

let mg_cover_swap_unit_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The operator on a class whose specialization is a node unit.              *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_OPERATOR_NODE_UNIT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    pe sw tw
      (opx:((B->bool)frag->bool)->((B->bool)frag->bool)).
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s) (w1,r1)
       (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m (adom,t1,t2,q,wd) (xs,xt)
       /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1) (w2,r2)
       (dom2,pm2) m adom (xs,xt) T (I,I,pe) (sw,tw) /\
     (!x. (curve_cover_good_class (k:A ring,l:B ring) h v (fb:C ring,s:A->C)
       (dom1,pm1) (dom2,pm2)) x /\ (curve_glued_to_pic0_pair
       ((subfield_generated (fb:C ring) (IMAGE (s:A->C) v)),fb) I
       (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool)))
       ((curve_cover_sp (k:A ring,l:B ring) h v (fb:C ring,s:A->C) (dom1,pm1)
       (dom2,pm2) (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))) x) =
       (group_id (curve_pic0 ((subfield_generated (fb:C ring) (IMAGE (s:A->C)
       v)),fb) I),group_id (curve_pic0 ((subfield_generated (fb:C ring) (IMAGE
       (s:A->C) v)),fb) I))
          ==> (curve_cover_good_class (k:A ring,l:B ring) h v (fb:C
            ring,s:A->C) (dom1,pm1) (dom2,pm2)) (opx x) /\
              (curve_cover_sp (k:A ring,l:B ring) h v (fb:C ring,s:A->C)
                (dom1,pm1) (dom2,pm2) (curve_cover_nodes m
                (xs:num->C->bool,xt:num->C->bool))) (opx x) =
              group_inv (curve_glued_pic0 ((subfield_generated (fb:C ring)
                (IMAGE (s:A->C) v)),fb) I (curve_cover_nodes m
                (xs:num->C->bool,xt:num->C->bool))) ((curve_cover_sp (k:A
                ring,l:B ring) h v (fb:C ring,s:A->C) (dom1,pm1) (dom2,pm2)
                (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))) (IMAGE
                (frag_extend (frag_of o IMAGE sw)) x)))
     ==> !y u0. (curve_cover_good_class (k:A ring,l:B ring) h v
     (fb:C ring,s:A->C)
     (dom1,pm1) (dom2,pm2)) y /\ u0 IN group_carrier (product_group
     (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))
     (\p:(C->bool)#(C->bool). unit_group (subfield_generated (fb:C ring) (IMAGE
     (s:A->C) v)))) /\ (curve_cover_sp (k:A ring,l:B ring) h v (fb:C
     ring,s:A->C) (dom1,pm1) (dom2,pm2) (curve_cover_nodes m
     (xs:num->C->bool,xt:num->C->bool))) y = (curve_glued_node_unit
     ((subfield_generated (fb:C ring) (IMAGE (s:A->C) v)),fb) I
     (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))) u0
           ==> (curve_cover_good_class (k:A ring,l:B ring) h v (fb:C
             ring,s:A->C) (dom1,pm1) (dom2,pm2))
             ((opx:((B->bool)frag->bool)->((B->bool)frag->bool)) y) /\
               ?ub. ub IN group_carrier (product_group (curve_cover_nodes m
                 (xs:num->C->bool,xt:num->C->bool)) (\p:(C->bool)#(C->bool).
                 unit_group (subfield_generated (fb:C ring) (IMAGE (s:A->C)
                 v)))) /\ (curve_cover_sp (k:A ring,l:B ring) h v (fb:C
                 ring,s:A->C) (dom1,pm1) (dom2,pm2) (curve_cover_nodes m
                 (xs:num->C->bool,xt:num->C->bool))) (opx y) =
                 (curve_glued_node_unit ((subfield_generated (fb:C ring) (IMAGE
                 (s:A->C) v)),fb) I (curve_cover_nodes m
                 (xs:num->C->bool,xt:num->C->bool))) ub /\
                    !e. e < m ==> ub (xs (pe e),xt (pe e)) = u0 (xs e,xt e)`,
  let unit_tac l =
    USE_THEN l (LABEL_TAC (l ^ "n") o CONJUNCT2 o REWRITE_RULE
     [PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; UNIT_GROUP; IN_ELIM_THM;
      FORALL_IN_CURVE_COVER_NODES]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov sw rr" THEN
  USE_THEN "cov" (fun cov ->
    LABEL_TAC "l0" (MATCH_MP CURVE_COVER_TRIVIAL_PAIR_NODE_UNIT cov) THEN
    LABEL_TAC "hom" (MATCH_MP CURVE_GLUED_NODE_UNIT_HOMOMORPHISM
     (CONJ (el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov)))
           (CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES cov))))) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "sw" (fun aut -> LABEL_TAC "swu"
    (MATCH_MP CURVE_COVER_SWAP_NODE_UNIT (CONJ cov aut)))) THEN
  USE_THEN "sw" (fun aut ->
    LABEL_TAC "pm" (el 8 (CONJUNCTS
     (GEN_REWRITE_RULE I [curve_cover_automorphism] aut))) THEN
    LABEL_TAC "ndt" (last (CONJUNCTS
     (REWRITE_RULE[curve_cover_automorphism; IMAGE_I] aut)))) THEN
  USE_THEN "cov" (fun cov -> LABEL_TAC "xi" (el 3 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES cov)))) THEN
  USE_THEN "pm" (fun pm -> USE_THEN "ndt" (fun ndt -> USE_THEN "xi" (fun xi ->
    LABEL_TAC "inv" (MESON[pm; ndt; xi]
     `!e. e < m ==> (pe:num->num) (pe e) = e`)))) THEN
  MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC)) ["ndt"; "xi"] THEN
  SUBGOAL_THEN `!e. e < m ==> (xs e,xt e) IN (curve_cover_nodes m
    (xs:num->C->bool,xt:num->C->bool))` (LABEL_TAC "nd") THENL
   [REWRITE_TAC[IN_CURVE_COVER_NODES] THEN MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:(B->bool)frag->bool`; `u0:(C->bool)#(C->bool)->C`]
   THEN INTRO_TAC "gy ww sy" THEN
  USE_THEN "rr" (MP_TAC o SPEC `y:(B->bool)frag->bool`) THEN ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "gy" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "l0" (fun th -> USE_THEN "gy" (fun gy ->
      REWRITE_TAC[MATCH_MP th gy])) THEN
    EXISTS_TAC `u0:(C->bool)#(C->bool)->C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gu") (LABEL_TAC "su")) THEN
  USE_THEN "swu" (MP_TAC o SPECL [`y:(B->bool)frag->bool`;
    `u0:(C->bool)#(C->bool)->C`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ua:(C->bool)#(C->bool)->C` (CONJUNCTS_THEN2
    (LABEL_TAC "uau")
    (CONJUNCTS_THEN2 (LABEL_TAC "sa") (LABEL_TAC "va")))) THEN
  unit_tac "ww" THEN
  CONJ_TAC THENL [USE_THEN "gu" ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `group_inv (product_group (curve_cover_nodes m
    (xs:num->C->bool,xt:num->C->bool)) (\p:(C->bool)#(C->bool). unit_group
    (subfield_generated (fb:C ring) (IMAGE (s:A->C) v))))
    (ua:(C->bool)#(C->bool)->C)` THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV];
    USE_THEN "su" SUBST1_TAC THEN USE_THEN "sa" SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "hom" (fun hom -> MATCH_MP_TAC
      (MATCH_MP GROUP_HOMOMORPHISM_INV hom)) THEN
    USE_THEN "uau" ACCEPT_TAC;
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (subfield_generated (fb:C ring) (IMAGE (s:A->C)
      v)) ((u0:(C->bool)#(C->bool)->C) (xs (e:num),xt e))`
    (LABEL_TAC "ue") THENL
     [USE_THEN "wwn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[PRODUCT_GROUP; UNIT_GROUP] THEN
    ASM_SIMP_TAC[RESTRICTION; RING_INV_INV; I_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The same with the family named: the units of u0 after the exchange of    *)
(* the two places of a node.                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_OPERATOR_NODE_UNIT_EXCHANGE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    pe sw tw
      (opx:((B->bool)frag->bool)->((B->bool)frag->bool)).
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s) (w1,r1)
       (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m (adom,t1,t2,q,wd) (xs,xt)
       /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1) (w2,r2)
       (dom2,pm2) m adom (xs,xt) T (I,I,pe) (sw,tw) /\
     (!x. (curve_cover_good_class (k:A ring,l:B ring) h v (fb:C ring,s:A->C)
       (dom1,pm1) (dom2,pm2)) x /\ (curve_glued_to_pic0_pair
       ((subfield_generated (fb:C ring) (IMAGE (s:A->C) v)),fb) I
       (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool)))
       ((curve_cover_sp (k:A ring,l:B ring) h v (fb:C ring,s:A->C) (dom1,pm1)
       (dom2,pm2) (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))) x) =
       (group_id (curve_pic0 ((subfield_generated (fb:C ring) (IMAGE (s:A->C)
       v)),fb) I),group_id (curve_pic0 ((subfield_generated (fb:C ring) (IMAGE
       (s:A->C) v)),fb) I))
          ==> (curve_cover_good_class (k:A ring,l:B ring) h v (fb:C
            ring,s:A->C) (dom1,pm1) (dom2,pm2)) (opx x) /\
              (curve_cover_sp (k:A ring,l:B ring) h v (fb:C ring,s:A->C)
                (dom1,pm1) (dom2,pm2) (curve_cover_nodes m
                (xs:num->C->bool,xt:num->C->bool))) (opx x) =
              group_inv (curve_glued_pic0 ((subfield_generated (fb:C ring)
                (IMAGE (s:A->C) v)),fb) I (curve_cover_nodes m
                (xs:num->C->bool,xt:num->C->bool))) ((curve_cover_sp (k:A
                ring,l:B ring) h v (fb:C ring,s:A->C) (dom1,pm1) (dom2,pm2)
                (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))) (IMAGE
                (frag_extend (frag_of o IMAGE sw)) x)))
     ==> !y u0. (curve_cover_good_class (k:A ring,l:B ring) h v
     (fb:C ring,s:A->C)
     (dom1,pm1) (dom2,pm2)) y /\ u0 IN group_carrier (product_group
     (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))
     (\p:(C->bool)#(C->bool). unit_group (subfield_generated (fb:C ring) (IMAGE
     (s:A->C) v)))) /\ (curve_cover_sp (k:A ring,l:B ring) h v (fb:C
     ring,s:A->C) (dom1,pm1) (dom2,pm2) (curve_cover_nodes m
     (xs:num->C->bool,xt:num->C->bool))) y = (curve_glued_node_unit
     ((subfield_generated (fb:C ring) (IMAGE (s:A->C) v)),fb) I
     (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))) u0
           ==> (curve_cover_good_class (k:A ring,l:B ring) h v (fb:C
             ring,s:A->C) (dom1,pm1) (dom2,pm2))
             ((opx:((B->bool)frag->bool)->((B->bool)frag->bool)) y) /\
               (curve_cover_sp (k:A ring,l:B ring) h v (fb:C
                 ring,s:A->C) (dom1,pm1) (dom2,pm2) (curve_cover_nodes m
                 (xs:num->C->bool,xt:num->C->bool))) (opx y) =
               (curve_glued_node_unit ((subfield_generated (fb:C ring) (IMAGE
                 (s:A->C) v)),fb) I (curve_cover_nodes m
                 (xs:num->C->bool,xt:num->C->bool)))
                 (RESTRICTION (curve_cover_nodes m
                    (xs:num->C->bool,xt:num->C->bool))
                    (\p:(C->bool)#(C->bool).
                        (u0:(C->bool)#(C->bool)->C) (SND p,FST p)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "key" o MATCH_MP CURVE_COVER_OPERATOR_NODE_UNIT) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "cov")
    (CONJUNCTS_THEN2 (LABEL_TAC "sw") (K ALL_TAC))) THEN
  USE_THEN "sw" (fun aut ->
    LABEL_TAC "pm" (el 8 (CONJUNCTS
     (GEN_REWRITE_RULE I [curve_cover_automorphism] aut))) THEN
    LABEL_TAC "ndt" (last (CONJUNCTS
     (REWRITE_RULE[curve_cover_automorphism; IMAGE_I] aut)))) THEN
  USE_THEN "cov" (fun cov -> LABEL_TAC "xi" (el 3 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES cov)))) THEN
  USE_THEN "pm" (fun pm -> USE_THEN "ndt" (fun ndt -> USE_THEN "xi" (fun xi ->
    LABEL_TAC "inv" (MESON[pm; ndt; xi]
     `!e. e < m ==> (pe:num->num) (pe e) = e`)))) THEN
  REMOVE_THEN "xi" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(!e. e < m ==> (xs e,xt e) IN (curve_cover_nodes m
       (xs:num->C->bool,xt:num->C->bool))) /\
    (!e. e < m ==> (xt e,xs e) IN (curve_cover_nodes m
       (xs:num->C->bool,xt:num->C->bool)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "nd") (LABEL_TAC "nx")) THENL
   [CONJ_TAC THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_CURVE_COVER_NODES] THENL
     [EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `(pe:num->num) e` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:(B->bool)frag->bool`; `u0:(C->bool)#(C->bool)->C`]
   THEN INTRO_TAC "gy ww sy" THEN
  USE_THEN "key" (MP_TAC o SPECL [`y:(B->bool)frag->bool`;
    `u0:(C->bool)#(C->bool)->C`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) (X_CHOOSE_THEN
    `ub:(C->bool)#(C->bool)->C`
    (CONJUNCTS_THEN2 (LABEL_TAC "ubu")
      (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "v1"))))) THEN
  AP_TERM_TAC THEN
  USE_THEN "ww" (LABEL_TAC "uc" o CONJUNCT2 o REWRITE_RULE
    [PRODUCT_GROUP; IN_CARTESIAN_PRODUCT]) THEN
  MP_TAC(ISPECL
   [`(curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))`;
    `\p:(C->bool)#(C->bool). group_carrier(unit_group (subfield_generated
       (fb:C ring) (IMAGE (s:A->C) v)))`;
    `ub:(C->bool)#(C->bool)->C`;
    `RESTRICTION (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))
       (\p:(C->bool)#(C->bool). (u0:(C->bool)#(C->bool)->C) (SND p,FST p))`]
      CARTESIAN_PRODUCT_EQ_MEMBERS) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  USE_THEN "ubu" MP_TAC THEN REWRITE_TAC[PRODUCT_GROUP] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
              FORALL_IN_CURVE_COVER_NODES] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; RESTRICTION] THEN SIMP_TAC[];
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    REMOVE_THEN "v1" (MP_TAC o SPEC `(pe:num->num) e`) THEN
    ASM_SIMP_TAC[]]);;

the_interface := mg_cover_swap_unit_saved_interface;;
type_invention_error := mg_cover_swap_unit_saved_tie;;
