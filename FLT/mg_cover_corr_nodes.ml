(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: A MORPHISM OF COVERINGS     *)
(* WHOSE SECOND NODES ARE THE IMAGES OF THE FIRST.                           *)
(*                                                                           *)
(* CURVE_COVER_MORPHISM_OF_CHARTS of FLT/mg_cover_corr_charts.ml makes       *)
(* a morphism of coverings from compatible charts, nodes over nodes, a map   *)
(* pe of the crossings, the fundamental identities and equal degrees. In     *)
(* the coverings of modular curves both charts have the same set of nodes,   *)
(* the crossing e joins the node xs e of the first chart with its image      *)
(* fn (xs e) on the second (fn is Frobenius on the places of the residue     *)
(* curve), and one map ph of the residue curves serves both charts. For      *)
(* such a pair of coverings the map pe need not be given: if                 *)
(*  - a place of the upper residue curve is a node exactly when its          *)
(*    restriction along ph is a node, and                                    *)
(*  - the restriction of the image fn' y of an upper node y is the image     *)
(*    under fn of the restriction of y,                                      *)
(* then every upper crossing e lies over the lower crossing pe e whose       *)
(* first node is the restriction of xs' e, and the hypotheses of that        *)
(* theorem on the nodes and the crossings hold                               *)
(* (CURVE_COVER_MORPHISM_OF_CHARTS_NODE_MAP). Nothing here is special to     *)
(* modular curves.                                                           *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_cover_corr_nodes_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_corr_charts.ml";;
type_invention_error := true;;

let mg_cover_corr_nodes_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Images and restrictions.                                                  *)
(* For a map fm that is one to one on u and maps a subset sa of u onto       *)
(* itself: the part in sa of the image of a set y is the image of the part   *)
(* of y in sa; and the same for the sets of the points of sa that a map qx   *)
(* commuting with fm sends into y.                                           *)
(* ------------------------------------------------------------------------- *)

let SET_RESTRICT_ALONG_IMAGE = prove
 (`!(fm:Z->Z) (qx:Z->Z) u sa y.
        (!x x'. x IN u /\ x' IN u /\ fm x = fm x' ==> x = x') /\
        (!x. x IN sa ==> fm x IN sa) /\
        (!x. x IN sa ==> ?x'. x' IN sa /\ x = fm x') /\
        (!x. x IN sa ==> x IN u) /\ (!x. x IN y ==> x IN u) /\
        (!x. x IN u ==> qx x IN u /\ fm(qx x) = qx(fm x))
        ==> {c | c IN sa /\ c IN IMAGE fm y} =
            IMAGE fm {c | c IN sa /\ c IN y} /\
            {c | c IN sa /\ qx c IN IMAGE fm y} =
            IMAGE fm {c | c IN sa /\ qx c IN y}`,
  REPEAT GEN_TAC THEN INTRO_TAC "inj im1 im2 au yu cm" THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
  CONJ_TAC THEN X_GEN_TAC `c:Z` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ca")
     (X_CHOOSE_THEN `z:Z`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC (LABEL_TAC "zy")))) THEN
    EXISTS_TAC `z:Z` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "im2" (fun th -> USE_THEN "ca" (MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `z':Z` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `z:Z = z'` (fun th -> ASM_REWRITE_TAC[th]) THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `z:Z` (CONJUNCTS_THEN2 SUBST_ALL_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "za") (LABEL_TAC "zy")))) THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `z:Z` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ca")
     (X_CHOOSE_THEN `z:Z`
       (CONJUNCTS_THEN2 (LABEL_TAC "e") (LABEL_TAC "zy")))) THEN
    USE_THEN "im2" (fun th -> USE_THEN "ca" (MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c':Z` (CONJUNCTS_THEN2 (LABEL_TAC "ca'")
      SUBST_ALL_TAC)) THEN
    EXISTS_TAC `c':Z` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(qx:Z->Z) c' = z` (fun th -> ASM_REWRITE_TAC[th]) THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `z:Z` (CONJUNCTS_THEN2 SUBST_ALL_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "za") (LABEL_TAC "zy")))) THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `(qx:Z->Z) z` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A tactic helper: a theorem specialized at the variables of the goal that  *)
(* have the names of its quantified variables; the list gives the names to   *)
(* take in the place of some of them.                                        *)
(* ------------------------------------------------------------------------- *)

let (COVER_SPECL_BY_NAMES_TAC:
     (string*string) list -> thm -> thm_tactic -> tactic) =
  fun ren th ttac (asl,w) ->
    let fvs = itlist (union o frees o concl o snd) asl (frees w) in
    let pick x =
      let s = fst(dest_var x) in
      let s' = try assoc s ren with Failure _ -> s in
      try find (fun y -> fst(dest_var y) = s') fvs
      with Failure _ -> failwith("COVER_SPECL_BY_NAMES_TAC: " ^ s') in
    ttac (ISPECL (map pick (fst(strip_forall(concl th)))) th) (asl,w);;

(* The variables of the goal with the given names as witnesses, in turn.     *)

let (COVER_EXISTS_BY_NAMES_TAC:string list -> tactic) =
  fun names (asl,w) ->
    let fvs = itlist (union o frees o concl o snd) asl (frees w) in
    let pick s =
      try find (fun y -> fst(dest_var y) = s) fvs
      with Failure _ -> failwith("COVER_EXISTS_BY_NAMES_TAC: " ^ s) in
    MAP_EVERY (fun s -> EXISTS_TAC (pick s)) names (asl,w);;

(* ========================================================================= *)
(* THE MORPHISM OF COVERINGS.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two coverings, each with one set of nodes for both charts and with the    *)
(* second node of a crossing the image of the first under a map of places    *)
(* (fn below, fn' above); al a finite embedding over tg, ph a finite         *)
(* embedding of the residue curves compatible with the charts; a place of    *)
(* the upper residue curve is a node exactly when its restriction along ph   *)
(* is one; the restriction of fn' y is fn of the restriction of y for the    *)
(* upper nodes y; the fundamental identities of al and ph; equal degrees.    *)
(* Then al is a morphism of the coverings with the residue maps (ph,ph) and  *)
(* some map pe of the crossings.                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_MORPHISM_OF_CHARTS_NODE_MAP = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes pm1
      w2 r2 dom2 pm2 m adom t1 t2 q wd xs xt fn
      (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes' pm1'
      w2' r2' dom2' pm2' m' adom' t1' t2' q' wd' xs' xt' fn'
      ph al tg.
       curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
         (w1,r1) (dom1,nodes,pm1) (w2,r2) (dom2,nodes,pm2) m
         (adom,t1,t2,q,wd) (xs,xt) /\
       curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
         (w1',r1') (dom1',nodes',pm1') (w2',r2') (dom2',nodes',pm2') m'
         (adom',t1',t2',q',wd') (xs',xt') /\
       (!e. e < m ==> xt e = fn (xs e)) /\
       (!e. e < m' ==> xt' e = fn' (xs' e)) /\
       (!n x. ~(n = 0) /\ x IN group_carrier(curve_pic0 (k,l) h)
              ==> ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                      group_pow (curve_pic0 (k,l) h) y n = x) /\
       finite_extension (l,l') al /\ ring_automorphism k tg /\
       (!c. c IN ring_carrier k ==> al(h c) = h'(tg c)) /\
       (!c. c IN ring_carrier k ==> abv(tg c) = abv c) /\
       finite_extension (fb,fb') ph /\
       (!f. f IN w1 ==> al f IN w1' /\ r1'(al f) = ph(r1 f)) /\
       (!f. f IN w2 ==> al f IN w2' /\ r2'(al f) = ph(r2 f)) /\
       (!y. curve_place (subfield_generated fb' (IMAGE s' v),fb') I y
            ==> ({c | c IN ring_carrier fb /\ ph c IN y} IN nodes <=>
                 y IN nodes')) /\
       (!y. y IN nodes'
            ==> {c | c IN ring_carrier fb /\ ph c IN fn' y} =
                fn {c | c IN ring_carrier fb /\ ph c IN y}) /\
       curve_fundamental_identity (k,l,l') h al /\
       curve_fundamental_identity
         (subfield_generated fb (IMAGE s v),fb,fb') I ph /\
       extension_degree (fb,fb') ph = extension_degree (l,l') al
       ==> ?pe. curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
                  (w2,r2) (dom2,pm2) m adom (xs,xt)
                  l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
                  m' adom' (xs',xt') (ph,ph,pe) (al,tg)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov cov' xt xt' div fal aut hc ab fph c1 c2 nd fr fia fip \
             deg" THEN
  (* the nodes of the two coverings *)
  USE_THEN "cov" (MP_TAC o MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  DISCH_THEN(fun th -> LABEL_TAC "on" (el 1 (CONJUNCTS th))) THEN
  USE_THEN "cov'" (MP_TAC o MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  DISCH_THEN(fun th -> LABEL_TAC "in'" (el 5 (CONJUNCTS th))) THEN
  USE_THEN "cov'" (MP_TAC o MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[component_chart] THEN
  DISCH_THEN(fun th -> LABEL_TAC "np'" (el 3 (CONJUNCTS th))) THEN
  (* the map of the crossings: the first node of pe e is the restriction of  *)
  (* the first node of e                                                     *)
  SUBGOAL_THEN
   `?pe. !e. e < m'
             ==> pe e < m /\
                 (xs:num->C->bool) (pe e) =
                 {c | c IN ring_carrier (fb:C ring) /\ (ph:C->E) c IN xs' e}`
  (X_CHOOSE_THEN `pe:num->num` (LABEL_TAC "pe")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `e:num` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    USE_THEN "on" MATCH_MP_TAC THEN
    SUBGOAL_THEN `(xs':num->E->bool) e IN nodes'` ASSUME_TAC THENL
     [USE_THEN "in'" (fun th ->
        FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP th));
      ALL_TAC] THEN
    USE_THEN "np'" (fun np -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP np)) THEN
    USE_THEN "nd" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `pe:num->num` THEN
  (* the theorem on compatible charts, at one node set and one residue map   *)
  COVER_SPECL_BY_NAMES_TAC
   ["nodes1","nodes"; "nodes2","nodes"; "nodes1'","nodes'";
    "nodes2'","nodes'"; "ph1","ph"; "ph2","ph"]
   CURVE_COVER_MORPHISM_OF_CHARTS MP_TAC THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "cov" ACCEPT_TAC;
    USE_THEN "cov'" ACCEPT_TAC;
    USE_THEN "div" ACCEPT_TAC;
    USE_THEN "fal" ACCEPT_TAC;
    USE_THEN "aut" ACCEPT_TAC;
    USE_THEN "hc" ACCEPT_TAC;
    USE_THEN "ab" ACCEPT_TAC;
    USE_THEN "fph" ACCEPT_TAC;
    USE_THEN "fph" ACCEPT_TAC;
    USE_THEN "c1" ACCEPT_TAC;
    USE_THEN "c2" ACCEPT_TAC;
    (* a place over a node is a node *)
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
     (fun pl -> USE_THEN "nd" (fun th -> SUBST1_TAC(SYM(MATCH_MP th pl))))
     ACCEPT_TAC);
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
     (fun pl -> USE_THEN "nd" (fun th -> SUBST1_TAC(SYM(MATCH_MP th pl))))
     ACCEPT_TAC);
    (* the two nodes of the crossing pe e *)
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "pe" (fun th -> FIRST_ASSUM(fun em ->
      let c = MATCH_MP th em in
      LABEL_TAC "pm" (CONJUNCT1 c) THEN LABEL_TAC "px" (CONJUNCT2 c))) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "pm" ACCEPT_TAC;
      USE_THEN "px" ACCEPT_TAC;
      USE_THEN "xt" (fun th -> USE_THEN "pm" (SUBST1_TAC o MATCH_MP th)) THEN
      USE_THEN "xt'" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
      USE_THEN "px" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "fr" MATCH_MP_TAC THEN
      USE_THEN "in'" (fun th ->
        FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP th))];
    USE_THEN "fia" ACCEPT_TAC;
    USE_THEN "fip" ACCEPT_TAC;
    USE_THEN "fip" ACCEPT_TAC;
    USE_THEN "deg" ACCEPT_TAC;
    USE_THEN "deg" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_corr_nodes_saved_interface;;
type_invention_error := mg_cover_corr_nodes_saved_tie;;
