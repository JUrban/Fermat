(* ========================================================================= *)
(* THE AUTOMORPHISM OF A COVERING BY TWO CHARTS THAT EXCHANGES THE CHARTS,   *)
(* ON THE GOOD CLASSES WITH TRIVIAL PAIR, AND AN OPERATOR THAT INVERTS IT.   *)
(*                                                                           *)
(* For a two-component covering (curve_two_component_covering of FLT/        *)
(* mg_cover_defs.ml) the good classes whose specialization has the trivial   *)
(* pair of classes of the residue curve are those whose specialization is    *)
(* the node unit of a family of units of the constants at the crossings      *)
(* (CURVE_COVER_TRIVIAL_PAIR_NODE_UNIT). For an automorphism of the covering *)
(* that exchanges the two charts (curve_cover_automorphism with the flag T), *)
(* with residue maps ph1, ph2 and the map pe of the crossings:               *)
(*  - CURVE_COVER_SWAP_KEEPS_GOOD: the image of a good class is good.        *)
(*  - CURVE_COVER_SWAP_NODE_UNIT: if the specialization of x is the node     *)
(*    unit of u, the specialization of the image is the node unit of the     *)
(*    family with the value 1 / ph1 (u e) at the crossing pe e.              *)
(*  - CURVE_COVER_OPERATOR_AT_NODES: let moreover the residue maps be the    *)
(*    identity, let a second automorphism keep the charts and act on the     *)
(*    crossings as pe does and on the constants as c -> c^n, and let U       *)
(*    be a map of classes such that for every good class x with trivial pair *)
(*    U x is good and its specialization is the inverse of that of the image *)
(*    of x under the exchanging automorphism. Then for such x: U x is again  *)
(*    such a class, the specialization of the image of x under the second    *)
(*    automorphism is the n-th power of that of U x, and U (U x) has the     *)
(*    specialization of x. (For X_0(N q) in characteristic q: the            *)
(*    Atkin-Lehner involution, a Frobenius element with n = q, and the Hecke *)
(*    operator at q.) No order of the classes enters.                        *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_cover_swap_toric_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_inertia.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_auto_toric.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_swap_morphism.ml";;
type_invention_error := true;;

let mg_cover_swap_toric_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The specialization of a good class has the trivial pair of classes of the *)
(* residue curve exactly when it is the node unit of a family of units of    *)
(* the constants at the crossings (the kernel of the pair map,               *)
(* CURVE_GLUED_TO_PIC0_PAIR_KERNEL).                                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TRIVIAL_PAIR_NODE_UNIT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s) (w1,r1)
       (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m (adom,t1,t2,q,wd) (xs,xt)
     ==> !x. (curve_cover_good_class (k:A ring,l:B ring) h v (fb:C ring,s:A->C)
       (dom1,pm1) (dom2,pm2)) x
             ==> ((curve_glued_to_pic0_pair ((subfield_generated (fb:C ring)
               (IMAGE (s:A->C) v)),fb) I (curve_cover_nodes m
               (xs:num->C->bool,xt:num->C->bool))) ((curve_cover_sp (k:A
               ring,l:B ring) h v (fb:C ring,s:A->C) (dom1,pm1) (dom2,pm2)
               (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))) x) =
               (group_id (curve_pic0 ((subfield_generated (fb:C ring) (IMAGE
               (s:A->C) v)),fb) I),group_id (curve_pic0 ((subfield_generated
               (fb:C ring) (IMAGE (s:A->C) v)),fb) I)) <=>
                  ?u. (curve_cover_sp (k:A ring,l:B ring) h v (fb:C
                    ring,s:A->C) (dom1,pm1) (dom2,pm2) (curve_cover_nodes m
                    (xs:num->C->bool,xt:num->C->bool))) x =
                    (curve_glued_node_unit ((subfield_generated (fb:C ring)
                    (IMAGE (s:A->C) v)),fb) I (curve_cover_nodes m
                    (xs:num->C->bool,xt:num->C->bool))) u /\ u IN group_carrier
                    (product_group (curve_cover_nodes m
                    (xs:num->C->bool,xt:num->C->bool)) (\p:(C->bool)#(C->bool).
                    unit_group (subfield_generated (fb:C ring) (IMAGE (s:A->C)
                    v)))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "gx") THEN
  SUBGOAL_THEN `(curve_cover_sp (k:A ring,l:B ring) h v (fb:C ring,s:A->C)
    (dom1,pm1) (dom2,pm2) (curve_cover_nodes m
    (xs:num->C->bool,xt:num->C->bool))) (x:(B->bool)frag->bool) IN
    group_carrier (curve_glued_pic0 ((subfield_generated (fb:C ring) (IMAGE
    (s:A->C) v)),fb) I (curve_cover_nodes m
    (xs:num->C->bool,xt:num->C->bool)))` ASSUME_TAC THENL
   [USE_THEN "cov" (fun cov -> MATCH_MP_TAC
      (MATCH_MP CURVE_COVER_SP_IN_GLUED_PIC0 cov)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cov" (fun cov ->
    let fe = el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov))
    and np = MATCH_MP CURVE_COVER_NODES_PLACES cov
    and fin = ISPECL [`m:num`; `xs:num->C->bool`; `xt:num->C->bool`]
                FINITE_CURVE_COVER_NODES in
    let ker = REWRITE_RULE
     [group_kernel; group_image; IN_ELIM_THM; IN_IMAGE; PROD_GROUP]
     (GEN_REWRITE_RULE I [EXTENSION]
       (MATCH_MP CURVE_GLUED_TO_PIC0_PAIR_KERNEL (CONJ fe (CONJ fin np)))) in
    MP_TAC(SPEC `(curve_cover_sp (k:A ring,l:B ring) h v (fb:C ring,s:A->C)
      (dom1,pm1) (dom2,pm2) (curve_cover_nodes m
      (xs:num->C->bool,xt:num->C->bool))) (x:(B->bool)frag->bool)` ker)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An automorphism of a covering that exchanges the charts maps good classes *)
(* to good classes (CURVE_COVER_SWAP_SP_TRANSPORT at the gluing data of an   *)
(* admissible divisor of the class).                                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SWAP_KEEPS_GOOD = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    ph1 ph2 pe sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s) (w1,r1)
       (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m (adom,t1,t2,q,wd) (xs,xt)
       /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1) (w2,r2)
       (dom2,pm2) m adom (xs,xt) T (ph1,ph2,pe) (sg,tg)
     ==> !x. (curve_cover_good_class (k:A ring,l:B ring) h v (fb:C ring,s:A->C)
       (dom1,pm1) (dom2,pm2)) x
             ==> (curve_cover_good_class (k:A ring,l:B ring) h v (fb:C
               ring,s:A->C) (dom1,pm1) (dom2,pm2)) (IMAGE (frag_extend (frag_of
               o IMAGE sg)) x)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov aut" THEN
  USE_THEN "cov" (fun cov -> USE_THEN "aut" (fun aut ->
    X_CHOOSE_THEN `pq:num->num` (LABEL_TAC "mor" o CONJUNCT2)
      (MATCH_MP CURVE_COVER_AUTOMORPHISM_SWAP_MORPHISM (CONJ cov aut)))) THEN
  USE_THEN "aut" (LABEL_TAC "asg" o CONJUNCT1 o
    GEN_REWRITE_RULE I [curve_cover_automorphism]) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "asg" (fun asg ->
    USE_THEN "mor" (fun mor -> LABEL_TAC "tr"
      (MATCH_MP CURVE_COVER_SWAP_SP_TRANSPORT (CONJ cov (CONJ asg mor))))))
        THEN
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [curve_cover_good_class] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "ad") SUBST1_TAC)) THEN
  ABBREV_TAC
   `t = curve_cover_glue (fb:C ring) (dom1,pm1) (dom2,pm2) (curve_cover_nodes m
     (xs:num->C->bool,xt:num->C->bool)) (d:(B->bool)frag)` THEN
  POP_ASSUM(LABEL_TAC "tdef") THEN
  REMOVE_THEN "tr" (MP_TAC o SPECL
   [`right_coset (free_abelian_group {w | curve_place (k:A ring,l:B ring) h w})
     (curve_principal_divisors (k,l) h INTER {c | curve_divisor_degree (k,l) h
     c = &0}) (d:(B->bool)frag)`;
    `FST(t:(C->bool)frag#(C->bool)frag#((C->bool)#(C->bool)->C))`;
      `FST(SND(t:(C->bool)frag#(C->bool)frag#((C->bool)#(C->bool)->C)))`;
      `SND(SND(t:(C->bool)frag#(C->bool)frag#((C->bool)#(C->bool)->C)))`]) THEN
  REWRITE_TAC[PAIR] THEN REMOVE_THEN "tdef" (SUBST_ALL_TAC o SYM) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[curve_cover_good_class] THEN
    EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[];
    USE_THEN "cov" (fun th -> MATCH_MP_TAC
      (MATCH_MP CURVE_COVER_GLUE_IN_ADMISSIBLE th)) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "cov" (fun th -> MATCH_MP_TAC(MATCH_MP CURVE_COVER_SP th)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same automorphism on the node units: if the specialization of a good  *)
(* class x is the node unit of a family u of units, the specialization of    *)
(* the image of x is the node unit of a family of units with the value       *)
(* 1 / ph1 (u e) at the crossing pe e (CURVE_COVER_SWAP_SP_NODE_UNIT; ph1    *)
(* keeps the units of the constants: CURVE_COVER_MORPHISM_CONSTANTS).        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SWAP_NODE_UNIT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    ph1 ph2 pe sg tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s) (w1,r1)
       (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m (adom,t1,t2,q,wd) (xs,xt)
       /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1) (w2,r2)
       (dom2,pm2) m adom (xs,xt) T (ph1,ph2,pe) (sg,tg)
     ==> !x u. (curve_cover_good_class (k:A ring,l:B ring) h v (fb:C
       ring,s:A->C) (dom1,pm1) (dom2,pm2)) x /\ u IN group_carrier
       (product_group (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))
       (\p:(C->bool)#(C->bool). unit_group (subfield_generated (fb:C ring)
       (IMAGE (s:A->C) v)))) /\ (curve_cover_sp (k:A ring,l:B ring) h v (fb:C
       ring,s:A->C) (dom1,pm1) (dom2,pm2) (curve_cover_nodes m
       (xs:num->C->bool,xt:num->C->bool))) x = (curve_glued_node_unit
       ((subfield_generated (fb:C ring) (IMAGE (s:A->C) v)),fb) I
       (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))) u
               ==> ?u'. u' IN group_carrier (product_group (curve_cover_nodes m
                 (xs:num->C->bool,xt:num->C->bool)) (\p:(C->bool)#(C->bool).
                 unit_group (subfield_generated (fb:C ring) (IMAGE (s:A->C)
                 v)))) /\
                        (curve_cover_sp (k:A ring,l:B ring) h v (fb:C
                          ring,s:A->C) (dom1,pm1) (dom2,pm2) (curve_cover_nodes
                          m (xs:num->C->bool,xt:num->C->bool))) (IMAGE
                          (frag_extend (frag_of o IMAGE sg)) x) =
                          (curve_glued_node_unit ((subfield_generated (fb:C
                          ring) (IMAGE (s:A->C) v)),fb) I (curve_cover_nodes m
                          (xs:num->C->bool,xt:num->C->bool))) u' /\
                        !e. e < m
                            ==> u' (xs (pe e),xt (pe e)) =
                                ring_inv (subfield_generated (fb:C ring) (IMAGE
                                  (s:A->C) v)) (ph1 (u (xs e,xt e)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov aut" THEN
  USE_THEN "cov" (fun cov -> USE_THEN "aut" (fun aut ->
    X_CHOOSE_THEN `pq:num->num`
     (CONJUNCTS_THEN2 (fun th ->
        LABEL_TAC "pqm" (MESON[th] `!e. e < m ==> (pq:num->num) e < m`) THEN
        LABEL_TAC "pqe"
         (MESON[th] `!e. e < m ==> (pq:num->num) ((pe:num->num) e) = e`))
       (LABEL_TAC "mor"))
     (MATCH_MP CURVE_COVER_AUTOMORPHISM_SWAP_MORPHISM (CONJ cov aut)))) THEN
  USE_THEN "aut" (fun aut ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [curve_cover_automorphism] aut) in
    LABEL_TAC "asg" (el 0 cs) THEN LABEL_TAC "pm" (el 8 cs)) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "asg" (fun asg ->
    USE_THEN "mor" (fun mor -> LABEL_TAC "atn"
      (MATCH_MP CURVE_COVER_SWAP_SP_NODE_UNIT (CONJ cov (CONJ asg mor))))))
        THEN
  USE_THEN "cov" (fun cov -> USE_THEN "mor" (fun mor ->
    LABEL_TAC "pu" (el 1 (CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CONSTANTS
      (CONJ cov (CONJ (MATCH_MP CURVE_TWO_COMPONENT_COVERING_EXCHANGE cov)
                      mor))))))) THEN
  SUBGOAL_THEN `!e. e < m ==> (xs e,xt e) IN (curve_cover_nodes m
    (xs:num->C->bool,xt:num->C->bool))` (LABEL_TAC "nd") THENL
   [REWRITE_TAC[IN_CURVE_COVER_NODES] THEN MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:(B->bool)frag->bool`; `u:(C->bool)#(C->bool)->C`]
    THEN INTRO_TAC "gx uu su" THEN
  REMOVE_THEN "atn" (MP_TAC o SPECL [`x:(B->bool)frag->bool`;
    `u:(C->bool)#(C->bool)->C`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sw") (LABEL_TAC "val")) THEN
  USE_THEN "uu" (LABEL_TAC "un" o CONJUNCT2 o REWRITE_RULE
   [PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; UNIT_GROUP; IN_ELIM_THM;
    FORALL_IN_CURVE_COVER_NODES]) THEN
  EXISTS_TAC
   `RESTRICTION (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool)) (\p.
     ring_inv (subfield_generated (fb:C ring) (IMAGE (s:A->C) v))
     (curve_cover_unit_pullback (fb:C ring) (curve_cover_nodes m
     (xt:num->C->bool,xs:num->C->bool)) (ph1:C->C,ph2:C->C)
     (u:(C->bool)#(C->bool)->C) (SND p,FST p)))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; UNIT_GROUP; IN_ELIM_THM;
                FORALL_IN_CURVE_COVER_NODES] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; RESTRICTION] THEN SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    MATCH_MP_TAC RING_UNIT_INV THEN USE_THEN "pu" MATCH_MP_TAC THEN
    USE_THEN "un" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    USE_THEN "sw" ACCEPT_TAC;
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* An operator that inverts the exchanging automorphism on the               *)
(* specializations of the good classes with trivial pair: it keeps these     *)
(* classes, an automorphism that keeps the charts and raises the constants   *)
(* to the n-th power acts on their specializations as the n-th power of the  *)
(* operator, and the square of the operator keeps their specializations.     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_OPERATOR_AT_NODES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    pe sw tw pf1 pf2 pe' sf tf n
      (opx:((B->bool)frag->bool)->((B->bool)frag->bool)).
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s) (w1,r1)
       (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m (adom,t1,t2,q,wd) (xs,xt)
       /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1) (w2,r2)
       (dom2,pm2) m adom (xs,xt) T (I,I,pe) (sw,tw) /\
     curve_cover_automorphism (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1) (w2,r2)
       (dom2,pm2) m adom (xs,xt) F (pf1,pf2,pe') (sf,tf) /\
     (!c. c IN ring_carrier (subfield_generated (fb:C ring) (IMAGE (s:A->C) v))
       ==> pf1 c = ring_pow fb c n) /\
     (!e. e < m ==> xs (pe' e) = xs (pe e)) /\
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
     ==> !x. (curve_cover_good_class (k:A ring,l:B ring) h v (fb:C ring,s:A->C)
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
                 (curve_glued_to_pic0_pair ((subfield_generated (fb:C ring)
                   (IMAGE (s:A->C) v)),fb) I (curve_cover_nodes m
                   (xs:num->C->bool,xt:num->C->bool))) ((curve_cover_sp (k:A
                   ring,l:B ring) h v (fb:C ring,s:A->C) (dom1,pm1) (dom2,pm2)
                   (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool)))
                   (opx x)) = (group_id (curve_pic0 ((subfield_generated (fb:C
                   ring) (IMAGE (s:A->C) v)),fb) I),group_id (curve_pic0
                   ((subfield_generated (fb:C ring) (IMAGE (s:A->C) v)),fb) I))
                   /\
                 (curve_cover_sp (k:A ring,l:B ring) h v (fb:C ring,s:A->C)
                   (dom1,pm1) (dom2,pm2) (curve_cover_nodes m
                   (xs:num->C->bool,xt:num->C->bool))) (IMAGE (frag_extend
                   (frag_of o IMAGE sf)) x) =
                 group_pow (curve_glued_pic0 ((subfield_generated (fb:C ring)
                   (IMAGE (s:A->C) v)),fb) I (curve_cover_nodes m
                   (xs:num->C->bool,xt:num->C->bool))) ((curve_cover_sp (k:A
                   ring,l:B ring) h v (fb:C ring,s:A->C) (dom1,pm1) (dom2,pm2)
                   (curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool)))
                   (opx x)) n /\
                 (curve_cover_sp (k:A ring,l:B ring) h v (fb:C ring,s:A->C)
                   (dom1,pm1) (dom2,pm2) (curve_cover_nodes m
                   (xs:num->C->bool,xt:num->C->bool))) (opx (opx x)) =
                   (curve_cover_sp (k:A ring,l:B ring) h v (fb:C ring,s:A->C)
                   (dom1,pm1) (dom2,pm2) (curve_cover_nodes m
                   (xs:num->C->bool,xt:num->C->bool))) x`,
  let rl = prove
   (`!(fb:C ring) (gs:(E->bool)#(E->bool)->bool) (ph1:C->E) (ph2:C->E)
      (u:(C->bool)#(C->bool)->C).
        curve_cover_unit_pullback fb gs (ph1,ph2) u =
        RESTRICTION gs (curve_cover_unit_pullback fb gs (ph1,ph2) u)`,
    REWRITE_TAC[curve_cover_unit_pullback; FUN_EQ_THM; RESTRICTION] THEN
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[])
  and unit_tac l =
    USE_THEN l (LABEL_TAC (l ^ "n") o CONJUNCT2 o REWRITE_RULE
     [PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; UNIT_GROUP; IN_ELIM_THM;
      FORALL_IN_CURVE_COVER_NODES]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov sw sf cn hx rr" THEN
  USE_THEN "cov" (fun cov ->
    LABEL_TAC "l0" (MATCH_MP CURVE_COVER_TRIVIAL_PAIR_NODE_UNIT cov) THEN
    LABEL_TAC "hom" (MATCH_MP CURVE_GLUED_NODE_UNIT_HOMOMORPHISM
     (CONJ (el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov)))
           (CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES cov))))) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "sw" (fun aut -> LABEL_TAC "swu"
    (MATCH_MP CURVE_COVER_SWAP_NODE_UNIT (CONJ cov aut)))) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "sf" (fun aut -> LABEL_TAC "afn"
    (MATCH_MP CURVE_COVER_AUTOMORPHISM_SP_NODE_UNIT (CONJ cov aut)))) THEN
  USE_THEN "sw" (fun aut ->
    LABEL_TAC "pm" (el 8 (CONJUNCTS
     (GEN_REWRITE_RULE I [curve_cover_automorphism] aut))) THEN
    LABEL_TAC "ndt" (last (CONJUNCTS
     (REWRITE_RULE[curve_cover_automorphism; IMAGE_I] aut)))) THEN
  USE_THEN "sf" (fun aut -> LABEL_TAC "pm'" (el 8 (CONJUNCTS
    (GEN_REWRITE_RULE I [curve_cover_automorphism] aut)))) THEN
  USE_THEN "cov" (fun cov -> LABEL_TAC "xi" (el 3 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES cov)))) THEN
  (* the two maps of the crossings agree, and they are an involution *)
  USE_THEN "pm" (fun pm -> USE_THEN "pm'" (fun pm' ->
   USE_THEN "ndt" (fun ndt -> USE_THEN "xi" (fun xi ->
    USE_THEN "hx" (fun hx ->
     LABEL_TAC "ppe" (MESON[pm; pm'; xi; hx]
      `!e. e < m ==> (pe':num->num) e = pe e`) THEN
     LABEL_TAC "inv" (MESON[pm; ndt; xi]
      `!e. e < m ==> (pe:num->num) (pe e) = e`)))))) THEN
  MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC)) ["ndt"; "hx"; "xi"] THEN
  SUBGOAL_THEN `!e. e < m ==> (xs e,xt e) IN (curve_cover_nodes m
    (xs:num->C->bool,xt:num->C->bool))` (LABEL_TAC "nd") THENL
   [REWRITE_TAC[IN_CURVE_COVER_NODES] THEN MESON_TAC[]; ALL_TAC] THEN
  (* the operator on a class whose specialization is a node unit *)
  SUBGOAL_THEN
   `!y u0. (curve_cover_good_class (k:A ring,l:B ring) h v (fb:C ring,s:A->C)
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
                    !e. e < m ==> ub (xs (pe e),xt (pe e)) = u0 (xs e,xt e)`
  (LABEL_TAC "key") THENL
   [MAP_EVERY X_GEN_TAC [`y:(B->bool)frag->bool`; `u0:(C->bool)#(C->bool)->C`]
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
      ASM_SIMP_TAC[RESTRICTION; RING_INV_INV; I_THM]];
    ALL_TAC] THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN INTRO_TAC "gx px" THEN
  USE_THEN "l0" (fun th -> USE_THEN "gx" (fun gx -> USE_THEN "px" (fun px ->
    X_CHOOSE_THEN `u:(C->bool)#(C->bool)->C`
     (CONJUNCTS_THEN2 (LABEL_TAC "su") (LABEL_TAC "uu"))
     (EQ_MP (MATCH_MP th gx) px)))) THEN
  unit_tac "uu" THEN
  USE_THEN "key" (MP_TAC o SPECL [`x:(B->bool)frag->bool`;
    `u:(C->bool)#(C->bool)->C`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g1") (X_CHOOSE_THEN
    `ub:(C->bool)#(C->bool)->C`
   (CONJUNCTS_THEN2 (LABEL_TAC "ubu")
     (CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "v1"))))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "g1" ACCEPT_TAC;
    (* the pair of the specialization of the image is trivial *)
    USE_THEN "l0" (fun th -> USE_THEN "g1" (fun g1 ->
      REWRITE_TAC[MATCH_MP th g1])) THEN
    EXISTS_TAC `ub:(C->bool)#(C->bool)->C` THEN ASM_REWRITE_TAC[];
    (* the second automorphism: the n-th power *)
    REMOVE_THEN "afn" (MP_TAC o SPECL [`x:(B->bool)frag->bool`;
      `u:(C->bool)#(C->bool)->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "vf")) THEN
    USE_THEN "s1" SUBST1_TAC THEN
    USE_THEN "hom" (fun hom -> USE_THEN "ubu" (fun ubu -> REWRITE_TAC
     [GSYM(MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW hom) ubu)])) THEN
    AP_TERM_TAC THEN GEN_REWRITE_TAC LAND_CONV [rl] THEN
    REWRITE_TAC[GROUP_POW_PRODUCT_GROUP; UNIT_GROUP_POW;
                RING_POW_SUBFIELD_GENERATED; RESTRICTION_EXTENSION;
                FORALL_IN_CURVE_COVER_NODES] THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(pe:num->num) e < m /\ (pe':num->num) (pe e) = e /\ pe (pe e) = e`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "vf" (MP_TAC o SPEC `(pe:num->num) e`) THEN
    REMOVE_THEN "v1" (MP_TAC o SPEC `(pe:num->num) e`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "cn" MATCH_MP_TAC THEN MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
    USE_THEN "uun" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    (* the square of the operator *)
    USE_THEN "key" (MP_TAC o SPECL
      [`(opx:((B->bool)frag->bool)->((B->bool)frag->bool)) x`;
      `ub:(C->bool)#(C->bool)->C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `uc:(C->bool)#(C->bool)->C` (CONJUNCTS_THEN2
      (LABEL_TAC "ucu")
      (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "vc"))) o CONJUNCT2) THEN
    USE_THEN "su" SUBST1_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`(curve_cover_nodes m (xs:num->C->bool,xt:num->C->bool))`;
       `\p:(C->bool)#(C->bool). group_carrier(unit_group (subfield_generated
       (fb:C ring) (IMAGE (s:A->C) v)))`;
      `uc:(C->bool)#(C->bool)->C`; `u:(C->bool)#(C->bool)->C`]
        CARTESIAN_PRODUCT_EQ_MEMBERS) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    USE_THEN "ucu" MP_TAC THEN USE_THEN "uu" MP_TAC THEN
    REWRITE_TAC[PRODUCT_GROUP] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FORALL_IN_CURVE_COVER_NODES] THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(pe:num->num) e < m /\ pe (pe e) = e` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "vc" (MP_TAC o SPEC `(pe:num->num) e`) THEN
    REMOVE_THEN "v1" (MP_TAC o SPEC `e:num`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

the_interface := mg_cover_swap_toric_saved_interface;;
type_invention_error := mg_cover_swap_toric_saved_tie;;
