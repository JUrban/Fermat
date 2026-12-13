(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: MORPHISMS OF COVERINGS AT   *)
(* THE NODES AND ON THE ANNULI.                                              *)
(*                                                                           *)
(* The setting of FLT/mg_cover_corr.ml: two function fields l and l'         *)
(* over a valued field k, each with a covering by two component charts and   *)
(* annuli, a morphism al of the coverings with its residue maps ph1, ph2 and *)
(* its map pe of the crossings (curve_cover_morphism), and correspondences   *)
(* (two morphisms al, be: pull back along al, push forward along be).        *)
(*                                                                           *)
(* 1. THE NODES (CURVE_COVER_MORPHISM_NODE_FIBRE, _NODE_RAMIFICATION). The   *)
(*    places of the upper residue curve over the first node of a crossing e  *)
(*    of the lower covering, along ph1, are exactly the first nodes of the   *)
(*    crossings e' above e (pe e' = e), and likewise for the second nodes    *)
(*    along ph2. The two nodes of a crossing e' have THE SAME ramification   *)
(*    index over the two nodes of pe e': the parameter t1 of the lower       *)
(*    annulus, carried up by al, has no zero on the upper annulus, its       *)
(*    residue has the order n1 at the first node, and the residue of its     *)
(*    scaling by 1 / q on the second chart has the order - n2 at the second  *)
(*    node; the sum over the two ends of the upper annulus (CURVE_TWO_       *)
(*    COMPONENT_COVERING_TWO_END_SUMS) is n1 - n2 = 0.                       *)
(* 2. THE DEPTHS AND THE WIDTHS (CURVE_COVER_ANNULUS_MORPHISM_DEPTH for one  *)
(*    chart and one annulus, CURVE_COVER_MORPHISM_DEPTH, _WIDTH). For a      *)
(*    place P of the annulus e' of the upper covering and its restriction Q, *)
(*    a place of the annulus pe e',                                          *)
(*       abv (t1 (pe e') at Q) = abv (t1' e' at P) pow n,                    *)
(*       abv (t2 (pe e') at Q) = abv (t2' e' at P) pow n,                    *)
(*       abv (q (pe e')) = abv (q' e') pow n,                                *)
(*    n the common ramification index of the two nodes: the attachment of    *)
(*    the upper annulus at the parameter carried up (CURVE_ANNULUS_ATTACHED_ *)
(*    ABV_EVAL_LT_ONE), and the value of a function at a place under         *)
(*    restriction and under a change of the embedding of the constants by an *)
(*    automorphism (CURVE_EVAL_RESTRICT, CURVE_EVAL_SEMILINEAR). So the      *)
(*    depths and the widths are not clauses of the predicate of a morphism:  *)
(*    they follow from it, and the ratio of log abv (t1 at Q) to             *)
(*    log abv (q (pe e')) is the ratio of the upper annulus.                 *)
(* 3. THE TRANSPORT OF THE GLUING DATA UNDER A CORRESPONDENCE (curve_cover_  *)
(*    unit_norm, curve_cover_glue_correspondence). A triple (d1,d2,u) of two *)
(*    divisors of the residue curve and a unit at every node pair is sent to *)
(*    the two images of d1, d2 under the correspondences of the residue      *)
(*    curve and, at a node pair x, to the product over the crossings e' of   *)
(*    the upper covering whose node pair lies over x along the push forward  *)
(*    maps of u (node pair of pe e') to the power the ramification index of  *)
(*    the first node of e' along the first push forward map: the norm on the *)
(*    node units. CURVE_COVER_GLUE_CORRESPONDENCE_GLUE: the transport of the *)
(*    gluing datum of an admissible divisor d (the unit 1 at every node      *)
(*    pair) is the gluing datum of the image of d under the correspondence.  *)
(*    CURVE_COVER_GLUE_CORRESPONDENCE_ADMISSIBLE: the transport maps the     *)
(*    admissible triples of the glued curve to admissible triples (degrees   *)
(*    by CURVE_CORRESPONDENCE_DIVISOR_DEGREE, no mass at the nodes by        *)
(*    CURVE_CORRESPONDENCE_DIVISOR_AVOID and the fibres of the nodes).       *)
(*                                                                           *)
(* Not in this file: that the transport respects the principal triples of    *)
(* the glued curve, so that it gives a map of the glued Pic0 (the value of a *)
(* norm at a node is the product of the values at the nodes above, with the  *)
(* ramification indices: CURVE_HAS_VALUE_NORM_FIBRE of FLT/                  *)
(* curvenormvalue.ml, for separable residue maps).                           *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 11 theorems of this file are kept.   *)

let mg_cover_corr_units_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_corr.ml";;
type_invention_error := true;;

let mg_cover_corr_units_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;


(* ========================================================================= *)
(* THE NODES UNDER A MORPHISM OF COVERINGS.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The places of the upper residue curve over a node are the nodes of the    *)
(* crossings over its crossing: a place off the nodes of the upper chart has *)
(* a place of the upper chart domain over it (the discs), whose restriction  *)
(* lies in the lower chart domain, so that its image is not a node.          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_MORPHISM_NODE_FIBRE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe al tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg)
     ==> (!e y. e < m /\
                curve_place (subfield_generated fb' (IMAGE s' v),fb') I y
                ==> ({c | c IN ring_carrier fb /\ ph1 c IN y} = xs e <=>
                     ?e'. e' < m' /\ pe e' = e /\ y = xs' e')) /\
         (!e y. e < m /\
                curve_place (subfield_generated fb' (IMAGE s' v),fb') I y
                ==> ({c | c IN ring_carrier fb /\ ph2 c IN y} = xt e <=>
                     ?e'. e' < m' /\ pe e' = e /\ y = xt' e'))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    LABEL_TAC "i1" (el 3 ths) THEN LABEL_TAC "i2" (el 4 ths) THEN
    LABEL_TAC "nin" (el 5 ths)) THEN
  USE_THEN "covp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    LABEL_TAC "n1p" (el 1 ths) THEN LABEL_TAC "n2p" (el 2 ths)) THEN
  USE_THEN "mor" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS th) in
    LABEL_TAC "pem" (el 0 ths) THEN LABEL_TAC "pex" (el 2 ths)) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    LABEL_TAC "pmn1" (el 5 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    LABEL_TAC "pmn2" (el 5 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2)))) THEN
  USE_THEN "mor" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_COVER_MORPHISM_CHARTS th) in
    LABEL_TAC "mpl1"
     (CONJUNCT2(REWRITE_RULE[component_chart_morphism] c1)) THEN
    LABEL_TAC "mpl2"
     (CONJUNCT2(REWRITE_RULE[component_chart_morphism] c2))) THEN
  USE_THEN "covp" (fun th -> ASSUME_TAC
    (el 4 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)))) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISCS) THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`e:num`; `y:E->bool`] THEN STRIP_TAC THEN
  EQ_TAC THENL
   [DISCH_TAC THEN ASM_CASES_TAC `(y:E->bool) IN nodes1'` THENL
     [ASM_INSTANCES_TAC ["n1p",SPEC `y:E->bool`] [] THEN
      DISCH_THEN(X_CHOOSE_THEN `e':num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `e':num` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "i1" MATCH_MP_TAC THEN
      ASM_INSTANCES_TAC ["pex",SPEC `e':num`; "pem",SPEC `e':num`] [] THEN
      SIMP_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `l':D ring`; `h':A->D`; `v:A->bool`; `fb':E ring`;
        `s':A->E`; `w1':D->bool`; `r1':D->E`; `dom1':(D->bool)->bool`;
        `nodes1':(E->bool)->bool`; `pm1':(D->bool)->(E->bool)`;
        `y:E->bool`] COMPONENT_CHART_DISCS_LIFT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `P:D->bool` STRIP_ASSUME_TAC) THEN
      ASM_INSTANCES_TAC ["mpl1",SPEC `P:D->bool`] [] THEN STRIP_TAC THEN
      ASM_INSTANCES_TAC
       ["pmn1",SPEC `{x | x IN ring_carrier l /\ (al:B->D) x IN P}`;
        "nin",SPEC `e:num`] [] THEN
      SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `e':num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) SUBST1_TAC))) THEN
    ASM_INSTANCES_TAC ["pex",SPEC `e':num`] [] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    DISCH_TAC THEN ASM_CASES_TAC `(y:E->bool) IN nodes2'` THENL
     [ASM_INSTANCES_TAC ["n2p",SPEC `y:E->bool`] [] THEN
      DISCH_THEN(X_CHOOSE_THEN `e':num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `e':num` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "i2" MATCH_MP_TAC THEN
      ASM_INSTANCES_TAC ["pex",SPEC `e':num`; "pem",SPEC `e':num`] [] THEN
      SIMP_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `l':D ring`; `h':A->D`; `v:A->bool`; `fb':E ring`;
        `s':A->E`; `w2':D->bool`; `r2':D->E`; `dom2':(D->bool)->bool`;
        `nodes2':(E->bool)->bool`; `pm2':(D->bool)->(E->bool)`;
        `y:E->bool`] COMPONENT_CHART_DISCS_LIFT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `P:D->bool` STRIP_ASSUME_TAC) THEN
      ASM_INSTANCES_TAC ["mpl2",SPEC `P:D->bool`] [] THEN STRIP_TAC THEN
      ASM_INSTANCES_TAC
       ["pmn2",SPEC `{x | x IN ring_carrier l /\ (al:B->D) x IN P}`;
        "nin",SPEC `e:num`] [] THEN
      SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `e':num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) SUBST1_TAC))) THEN
    ASM_INSTANCES_TAC ["pex",SPEC `e':num`] [] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;


(* ------------------------------------------------------------------------- *)
(* The two nodes of a crossing of the upper covering have the same           *)
(* ramification index over the two nodes of the crossing below (along the    *)
(* two residue maps): the parameter of the lower annulus, carried up by al,  *)
(* has no zero on the upper annulus, its residue on the first upper chart    *)
(* has at the node the order e1 and the residue of its scaling on the second *)
(* upper chart the order - e2; the two end sums of the upper annulus give e1 *)
(* - e2 = 0.                                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_MORPHISM_NODE_RAMIFICATION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe al tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg)
     ==> !e. e < m'
             ==> ramification_index
                  (subring_generated fb (xs (pe e)),
                   subring_generated fb' (xs' e)) ph1
                  {z | z IN xs' e /\
                       (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))} =
                 ramification_index
                  (subring_generated fb (xt (pe e)),
                   subring_generated fb' (xt' e)) ph2
                  {z | z IN xt' e /\
                       (z = ring_0 fb' \/ ~(ring_inv fb' z IN xt' e))}`,
  let lemma = prove
   (`!(r:D ring) a b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_mul r a (ring_mul r c b) = ring_mul r c (ring_mul r a b)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  MP_TAC(SPEC_ALL CURVE_COVER_MORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "mor" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_BASE th) in
    LABEL_TAC "atg" (el 1 ths) THEN LABEL_TAC "sl" (el 2 ths)) THEN
  USE_THEN "mor" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_COVER_MORPHISM_CHARTS th) in
    LABEL_TAC "mint1"
     (CONJUNCT1(REWRITE_RULE[component_chart_morphism] c1)) THEN
    LABEL_TAC "mint2"
     (CONJUNCT1(REWRITE_RULE[component_chart_morphism] c2))) THEN
  USE_THEN "mor" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS th) in
    LABEL_TAC "pem" (el 0 ths) THEN LABEL_TAC "pea" (el 1 ths) THEN
    LABEL_TAC "pex" (el 2 ths)) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    LABEL_TAC "nd1" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    LABEL_TAC "nd2" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2)))) THEN
  USE_THEN "covp" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    LABEL_TAC "nd1p" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    LABEL_TAC "nd2p" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2)))) THEN
  USE_THEN "covp" (LABEL_TAC "ninp" o last o CONJUNCTS o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  MAP_EVERY (fun (lb,tm) ->
     MP_TAC(ISPECL tm REGULAR_PROLONGATION_HOM_FACTS) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC lb))
   ["hf1",[`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
           `s:A->C`; `w1:B->bool`; `r1:B->C`];
    "hf2",[`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
           `s:A->C`; `w2:B->bool`; `r2:B->C`];
    "hf1p",[`k:A ring`; `l':D ring`; `h':A->D`; `v:A->bool`; `fb':E ring`;
            `s':A->E`; `w1':D->bool`; `r1':D->E`];
    "hf2p",[`k:A ring`; `l':D ring`; `h':A->D`; `v:A->bool`; `fb':E ring`;
            `s':A->E`; `w2':D->bool`; `r2':D->E`]] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(pe:num->num) e < m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_INSTANCES_TAC ["pex",SPEC `e:num`] [] THEN
  ABBREV_TAC `e0 = (pe:num->num) e` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "x1" o SYM) (LABEL_TAC "x2" o SYM))
  THEN
  (* the annulus e0 of the lower covering and its two parameters *)
  USE_THEN "cov" (MP_TAC o SPEC `e0:num` o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI) THEN
  ASM_REWRITE_TAC[curve_annulus_attached] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `(q:num->A) e0`)) THEN
  SUBGOAL_THEN
   `~((r1:B->C) (t1 (e0:num)) = ring_0 fb) /\
    ~((r2:B->C) (t2 e0) = ring_0 fb)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC
       `curve_ord fb ((xs:num->C->bool) e0) ((r1:B->C) (t1 e0)) = &1`;
      UNDISCH_TAC
       `curve_ord fb ((xt:num->C->bool) e0) ((r2:B->C) (t2 e0)) = &1`] THEN
    ASM_REWRITE_TAC[curve_ord] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  ABBREV_TAC `ff1 = (al:B->D) (t1 (e0:num))` THEN
  ABBREV_TAC `ff2 = (al:B->D) (t2 (e0:num))` THEN
  SUBGOAL_THEN
   `(ff1:D) IN w1' /\
    (ph1:C->E) ((r1:B->C) (t1 (e0:num))) = (r1':D->E) ff1 /\
    (ff2:D) IN w2' /\
    (ph2:C->E) ((r2:B->C) (t2 (e0:num))) = (r2':D->E) ff2`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "mint1" (MP_TAC o SPEC `(t1:num->B) e0`) THEN
    REMOVE_THEN "mint2" (MP_TAC o SPEC `(t2:num->B) e0`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (fb,fb') (ph1:C->E) /\
    ring_monomorphism (fb,fb') (ph2:C->E) /\
    ring_homomorphism (l,l') (al:B->D) /\
    ring_homomorphism (k,l') (h':A->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; FIELD_EXTENSION_IMP_MONOMORPHISM;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((r1':D->E) ff1 = ring_0 fb') /\ ~((r2':D->E) ff2 = ring_0 fb')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`fb:C ring`; `fb':E ring`; `ph1:C->E`;
                     `(r1:B->C) (t1 (e0:num))`] RING_MONOMORPHISM_EQ_0);
      MP_TAC(ISPECL [`fb:C ring`; `fb':E ring`; `ph2:C->E`;
                     `(r2:B->C) (t2 (e0:num))`] RING_MONOMORPHISM_EQ_0)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the orders of the two residues at the upper nodes *)
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((xs:num->C->bool) e0) /\
    curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((xt:num->C->bool) e0) /\
    curve_place (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
                ((xs':num->E->bool) e) /\
    curve_place (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
                ((xt':num->E->bool) e)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ninp" (MP_TAC o SPEC `e:num`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
    `I:C->C`; `ph1:C->E`; `(xs:num->C->bool) e0`; `(xs':num->E->bool) e`;
    `(r1:B->C) (t1 (e0:num))`] CURVE_ORD_RESTRICT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN
    USE_THEN "x1" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[];
    ASM_REWRITE_TAC[INT_MUL_RID] THEN DISCH_THEN(LABEL_TAC "o1")] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
    `I:C->C`; `ph2:C->E`; `(xt:num->C->bool) e0`; `(xt':num->E->bool) e`;
    `(r2:B->C) (t2 (e0:num))`] CURVE_ORD_RESTRICT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN
    USE_THEN "x2" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[];
    ASM_REWRITE_TAC[INT_MUL_RID] THEN DISCH_THEN(LABEL_TAC "o2")] THEN
  (* the inverse of ff2 on the second upper chart *)
  SUBGOAL_THEN
   `(ff1:D) IN ring_carrier l' /\ (ff2:D) IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "hf1p" (MATCH_MP_TAC o CONJUNCT1);
      USE_THEN "hf2p" (MATCH_MP_TAC o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((ff2:D) = ring_0 l') /\ ring_inv l' ff2 IN w2'`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "covp" (fun th ->
      let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
      let rp = el 0 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2)) in
      MP_TAC(SPEC `ff2:D`
        (el 4 (CONJUNCTS(REWRITE_RULE[regular_prolongation] rp))))) THEN
    ASM_REWRITE_TAC[DE_MORGAN_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv l' (ff2:D) IN ring_carrier l' /\
    (r2':D->E) ff2 IN ring_carrier fb' /\
    r2' (ring_inv l' ff2) IN ring_carrier fb'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    CONJ_TAC THEN
    USE_THEN "hf2p" (fun th -> MATCH_MP_TAC(el 3 (CONJUNCTS th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul fb' ((r2':D->E) ff2) (r2' (ring_inv l' ff2)) = ring_1 fb'`
  ASSUME_TAC THENL
   [USE_THEN "hf2p" (fun th ->
      MP_TAC(SPECL [`ff2:D`; `ring_inv l' (ff2:D)`] (el 8 (CONJUNCTS th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      MP_TAC(ISPECL [`l':D ring`; `ff2:D`] FIELD_MUL_RINV) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[el 5 (CONJUNCTS th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((r2':D->E) (ring_inv l' ff2) = ring_0 fb')`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`fb':E ring`; `(r2':D->E) ff2`] RING_MUL_RZERO) THEN
    MP_TAC(ISPECL [`fb':E ring`] FIELD_NONTRIVIAL) THEN
    UNDISCH_TAC
     `ring_mul fb' ((r2':D->E) ff2) (r2' (ring_inv l' ff2)) = ring_1 fb'` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_ord fb' ((xt':num->E->bool) e) ((r2':D->E) (ring_inv l' ff2)) =
    --(curve_ord fb' (xt' e) (r2' ff2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated fb' (IMAGE (s':A->E) v)`; `fb':E ring`;
      `I:E->E`; `(xt':num->E->bool) e`; `(r2':D->E) ff2`;
      `(r2':D->E) (ring_inv l' ff2)`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb' (IMAGE (s':A->E) v)`; `fb':E ring`;
      `I:E->E`; `(xt':num->E->bool) e`] CURVE_ORD_1) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  (* the scaling of ff1 on the second upper chart is the inverse of ff2 *)
  SUBGOAL_THEN
   `(q:num->A) e0 IN ring_carrier k /\
    (tg:A->A) (q e0) IN ring_carrier k /\
    ~(tg (q e0) = ring_0 k) /\
    ring_inv k (tg (q e0)) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(q:num->A) e0 IN ring_carrier k` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_ANNULUS_IMP) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "atg" (MP_TAC o
      MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM o
      GEN_REWRITE_RULE I [ring_automorphism]) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `(q:num->A) e0` (MATCH_MP
        (ONCE_REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0) th)) THEN
      MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `tg:A->A`; `(q:num->A) e0`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th]) THEN
    SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l' ff2 ff1 = (h':A->D) ((tg:A->A) (q (e0:num)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `al:B->D`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`(t2:num->B) e0`; `(t1:num->B) e0`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "hf2" (MATCH_MP_TAC o CONJUNCT1);
        USE_THEN "hf1" (MATCH_MP_TAC o CONJUNCT1)] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "sl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h':A->D) (ring_inv k ((tg:A->A) (q (e0:num)))) IN ring_carrier l' /\
    ring_mul l' (h' (ring_inv k (tg (q e0)))) (h' (tg (q e0))) = ring_1 l'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `h':A->D`;
                     `ring_inv k ((tg:A->A) (q (e0:num)))`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `h':A->D`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`ring_inv k ((tg:A->A) (q (e0:num)))`; `(tg:A->A) (q (e0:num))`])
      THEN ASM_SIMP_TAC[FIELD_MUL_LINV] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `h':A->D`]
        RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l' ((h':A->D) (ring_inv k ((tg:A->A) (q (e0:num))))) ff1 =
    ring_inv l' ff2 /\
    ring_mul l' ((h':A->D) (ring_1 k)) ff1 = ff1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `ring_1 (l':D ring)`)) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        lhs(concl th) = `ring_mul l' (ff2:D) ff1`)) THEN
      MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `h':A->D`]
        RING_HOMOMORPHISM_1) THEN
      ASM_SIMP_TAC[RING_MUL_LID]];
    ALL_TAC] THEN
  (* the two end sums of the upper annulus e, with no zero of ff1 on it *)
  USE_THEN "covp" (MP_TAC o SPECL
   [`e:num`; `ff1:D`; `ring_1 k:A`;
    `ring_inv k ((tg:A->A) (q (e0:num)))`; `{}:(D->bool)->bool`] o
   MATCH_MP CURVE_TWO_COMPONENT_COVERING_TWO_END_SUMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_1; FINITE_EMPTY; EMPTY_SUBSET; NOT_IN_EMPTY] THEN
    X_GEN_TAC `P:D->bool` THEN DISCH_TAC THEN
    ABBREV_TAC `Q = {x | x IN ring_carrier l /\ (al:B->D) x IN P}` THEN
    SUBGOAL_THEN `(Q:B->bool) IN adom (e0:num)` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["Q"; "e0"] THEN
      USE_THEN "pea" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "covp" (MP_TAC o SPECL [`e:num`; `P:D->bool`] o
      MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `(adom:num->(B->bool)->bool) e0`; `(t1:num->B) e0`;
                   `(q:num->A) e0`; `Q:B->bool`] CURVE_ANNULUS_PLACE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(t1:num->B) e0 IN ring_carrier l /\ ~(t1 e0 = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "hf1" (MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        UNDISCH_TAC `~((r1:B->C) (t1 (e0:num)) = ring_0 fb)` THEN
        USE_THEN "hf1" (fun th ->
          ASM_REWRITE_TAC[el 4 (CONJUNCTS th)])];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_ord l (Q:B->bool) ((t1:num->B) e0) = &0`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                     `(t1:num->B) e0`] CURVE_EVAL_EQ_0) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                     `(t1:num->B) e0`] CURVE_PLACE_MEM_ORD) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`;
                   `Q:B->bool`; `P:D->bool`; `(t1:num->B) e0`]
      CURVE_ORD_RESTRICT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Q" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[INT_MUL_RZERO]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ISUM_CLAUSES] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[INT_ARITH `&0:int = a + --b <=> a = b`; INT_OF_NUM_EQ]);;


(* ------------------------------------------------------------------------- *)
(* The image of a divisor under a correspondence (pull back along j1, push   *)
(* forward along                                                             *)
(* j2) is a divisor of [l':l] times its degree; and it has no mass at a      *)
(* place y when the divisor has none at the j1-restrictions of the places    *)
(* whose j2-restriction is y.                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_CORRESPONDENCE_DIVISOR_DEGREE = prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) d.
        field_extension (k,l) h /\ finite_extension (l,l') j1 /\
        algebraic_extension (l,l') j2 /\
        curve_place (k,l') (j2 o h) = curve_place (k,l') (j1 o h) /\
        curve_divisor_degree (k,l') (j2 o h) =
        curve_divisor_degree (k,l') (j1 o h) /\
        curve_fundamental_identity (k,l,l') h j1 /\
        d IN group_carrier (free_abelian_group {v | curve_place (k,l) h v})
        ==> curve_divisor_pushforward (l,l') j2
              (curve_divisor_pullback (k,l,l') h j1 d) IN
            group_carrier (free_abelian_group {v | curve_place (k,l) h v}) /\
            curve_divisor_degree (k,l) h
              (curve_divisor_pushforward (l,l') j2
                (curve_divisor_pullback (k,l,l') h j1 d)) =
            &(extension_degree (l,l') j1) * curve_divisor_degree (k,l) h d`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe f1 a2 pl dg fi dd" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j2:B->C`;
                 `curve_divisor_pullback (k,l,l') (h:A->B) (j1:B->C) d`]
    CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j2:B->C`;
                 `curve_divisor_pullback (k,l,l') (h:A->B) (j1:B->C) d`]
    CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC CURVE_DIVISOR_DEGREE_PULLBACK THEN
  USE_THEN "fi" (fun th ->
    REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] th]) THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The value of a function at a place when the embedding of the constants is *)
(* changed by an automorphism of the constants: for h1 c = h2 (tg c) the     *)
(* value with respect to h2 is the image under tg of the value with respect  *)
(* to h1.                                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_EVAL_SEMILINEAR = prove
 (`!k (l:B ring) (h1:A->B) h2 tg w x.
        field_extension (k,l) h1 /\ field_extension (k,l) h2 /\
        ring_automorphism k tg /\
        (!c. c IN ring_carrier k ==> h1 c = h2 (tg c)) /\
        curve_place (k,l) h1 w /\ curve_place (k,l) h2 w /\
        curve_place_degree (k,l) h1 w = 1 /\ x IN w
        ==> curve_eval (k,l) h2 w x = tg (curve_eval (k,l) h1 w x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h1:A->B`; `w:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `c0 = curve_eval (k,l) (h1:A->B) w x` THEN
  SUBGOAL_THEN `(c0:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c0" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(tg:A->A) c0 IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM o
      GEN_REWRITE_RULE I [ring_automorphism]) THEN
    DISCH_THEN(fun th ->
      MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `tg:A->A`; `c0:A`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h1:A->B`; `w:B->bool`;
     `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`; `x:B`]
    CURVE_EVAL_IN_IDEAL) THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h2:A->B`; `w:B->bool`;
     `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`;
     `x:B`; `(tg:A->A) c0`] CURVE_EVAL_UNIQUE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* THE DEPTH UNDER A MORPHISM, ONE CHART AND ONE ANNULUS. Let an annulus     *)
(* (domb,tb,qb) of the upper curve, attached to a chart at the node x', lie  *)
(* over an annulus (doma,ta,qa) of the lower curve, attached at the node x   *)
(* below x' (places by restriction, the charts compatible). Then for every   *)
(* place P of the upper annulus and its restriction Q                        *)
(*        abv (ta at Q) = abv (tb at P) pow n,                               *)
(* n the ramification index of x' over x: the parameter ta, carried up by    *)
(* al, has the order n at x' and no zero on the upper annulus.               *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ANNULUS_MORPHISM_DEPTH = prove
 (`!k l (h:A->B) v (abv:A->real) (fb:C ring) (s:A->C)
    doma ta qa w r cdom nodes pm x
    (l':D ring) h' (fb':E ring) (s':A->E)
    domb tb qb w' r' cdom' nodes' pm' x' al tg ph.
     field_extension (k,l) h /\ field_extension (k,l') h' /\
     field_extension (l,l') al /\
     valuation_subring k v /\ absolute_value k abv /\
     (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
     ring_automorphism k tg /\
     (!c. c IN ring_carrier k ==> al(h c) = h'(tg c)) /\
     (!c. c IN ring_carrier k ==> abv(tg c) = abv c) /\
     curve_place (k,l') (al o h) = curve_place (k,l') h' /\
     curve_place_degree (k,l') (al o h) = curve_place_degree (k,l') h' /\
     field_extension (subfield_generated fb (IMAGE s v),fb) I /\
     field_extension (fb,fb') ph /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_place (subfield_generated fb (IMAGE s v),fb) I x /\
     curve_place (subfield_generated fb (IMAGE s v),fb') (ph o I) x' /\
     (!c. c IN ring_carrier fb ==> (ph c IN x' <=> c IN x)) /\
     curve_annulus (k,l) h v (doma,ta,qa) /\
     curve_annulus_attached (k,l) h v (doma,ta,qa) (fb,s) (w,r)
       (cdom,nodes,pm) x /\
     curve_annulus (k,l') h' v (domb,tb,qb) /\
     curve_annulus_attached (k,l') h' v (domb,tb,qb) (fb',s') (w',r')
       (cdom',nodes',pm') x' /\
     (!f. f IN w ==> al f IN w' /\ r'(al f) = ph(r f)) /\
     (!P. P IN domb ==> {y | y IN ring_carrier l /\ al y IN P} IN doma)
     ==> !P. P IN domb
             ==> abv(curve_eval (k,l) h
                       {y | y IN ring_carrier l /\ al y IN P} ta) =
                 abv(curve_eval (k,l') h' P tb) pow
                 ramification_index
                  (subring_generated fb x,subring_generated fb' x') ph
                  {z | z IN x' /\
                       (z = ring_0 fb' \/ ~(ring_inv fb' z IN x'))}`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   ("fe fep fea vs av ub atg sl ab cp cd fk fph rp xp xpp xr " ^
    "aa at ba bt cw rs") THEN
  USE_THEN "at" (fun th ->
    let c = CONJUNCTS(GEN_REWRITE_RULE I [curve_annulus_attached] th) in
    MAP_EVERY ASSUME_TAC [el 1 c; el 2 c]) THEN
  SUBGOAL_THEN `(ta:B) IN ring_carrier l` ASSUME_TAC THENL
   [USE_THEN "aa" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP
      CURVE_ANNULUS_IMP);
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) ta IN ring_carrier fb` ASSUME_TAC THENL
   [USE_THEN "rp" (fun th -> MATCH_MP_TAC(el 3 (CONJUNCTS(MATCH_MP
      REGULAR_PROLONGATION_HOM_FACTS th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `n = ramification_index
         (subring_generated fb (x:C->bool),subring_generated fb' (x':E->bool))
         (ph:C->E)
         {z | z IN x' /\ (z = ring_0 fb' \/ ~(ring_inv fb' z IN x'))}` THEN
  SUBGOAL_THEN
   `(al:B->D) ta IN w' /\
    curve_ord fb' (x':E->bool) ((r':D->E)(al ta)) = &n /\ 0 < n`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "cw" (MP_TAC o C MP (ASSUME `(ta:B) IN w`) o SPEC `ta:B`) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
      `I:C->C`; `ph:C->E`; `x:C->bool`; `x':E->bool`; `(r:B->C) ta`]
     CURVE_ORD_RESTRICT) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `fb':E ring`;
      `I:C->C`; `ph:C->E`; `x:C->bool`; `x':E->bool`]
     CURVE_RAMIFICATION_INDEX_POS) THEN
    ASM_REWRITE_TAC[INT_MUL_RID] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((r':D->E)((al:B->D) ta) = ring_0 fb')` ASSUME_TAC THENL
   [DISCH_THEN(fun th ->
      UNDISCH_TAC
       `curve_ord fb' (x':E->bool) ((r':D->E)((al:B->D) ta)) = &n` THEN
      REWRITE_TAC[th; CURVE_ORD_0; INT_OF_NUM_EQ]) THEN
    UNDISCH_TAC `0 < n` THEN ARITH_TAC;
    ALL_TAC] THEN
  (* no zero of the parameter on the upper annulus *)
  SUBGOAL_THEN `!P. P IN domb ==> curve_ord l' P ((al:B->D) ta) = &0`
  (LABEL_TAC "oz") THENL
   [X_GEN_TAC `P:D->bool` THEN DISCH_TAC THEN
    ABBREV_TAC `Q = {y | y IN ring_carrier l /\ (al:B->D) y IN P}` THEN
    SUBGOAL_THEN `(Q:B->bool) IN doma` ASSUME_TAC THENL
     [EXPAND_TAC "Q" THEN USE_THEN "rs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `doma:(B->bool)->bool`; `ta:B`; `qa:A`; `Q:B->bool`]
     CURVE_ANNULUS_PLACE) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l':D ring`; `h':A->D`; `v:A->bool`;
      `domb:(D->bool)->bool`; `tb:D`; `qb:A`; `P:D->bool`]
     CURVE_ANNULUS_PLACE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_ord l (Q:B->bool) (ta:B) = &0` ASSUME_TAC THENL
     [ASM_CASES_TAC `ta:B = ring_0 l` THENL
       [ASM_REWRITE_TAC[CURVE_ORD_0]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `ta:B`]
        CURVE_EVAL_EQ_0) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `ta:B`]
        CURVE_PLACE_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`;
                   `Q:B->bool`; `P:D->bool`; `ta:B`] CURVE_ORD_RESTRICT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Q" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[INT_MUL_RZERO]];
    ALL_TAC] THEN
  (* the attachment of the upper annulus at the parameter carried up *)
  MP_TAC(ISPECL
   [`k:A ring`; `l':D ring`; `h':A->D`; `v:A->bool`; `abv:A->real`;
    `domb:(D->bool)->bool`; `tb:D`; `qb:A`; `fb':E ring`; `s':A->E`;
    `w':D->bool`; `r':D->E`; `cdom':(D->bool)->bool`;
    `nodes':(E->bool)->bool`; `pm':(D->bool)->(E->bool)`;
    `x':E->bool`; `(al:B->D) ta`]
   CURVE_ANNULUS_ATTACHED_ABV_EVAL_LT_ONE) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; REAL_ZPOW_NUM] THEN
  DISCH_THEN(LABEL_TAC "ml") THEN
  X_GEN_TAC `P:D->bool` THEN DISCH_TAC THEN
  USE_THEN "ml" (MP_TAC o C MP (ASSUME `(P:D->bool) IN domb`) o
                 SPEC `P:D->bool`) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  (* the values: at P with respect to h', at P with respect to al o h, at Q *)
  ABBREV_TAC `Q = {y | y IN ring_carrier l /\ (al:B->D) y IN P}` THEN
  SUBGOAL_THEN `(Q:B->bool) IN doma` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN USE_THEN "rs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `doma:(B->bool)->bool`; `ta:B`; `qa:A`; `Q:B->bool`]
   CURVE_ANNULUS_PLACE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l':D ring`; `h':A->D`; `v:A->bool`;
    `domb:(D->bool)->bool`; `tb:D`; `qb:A`; `P:D->bool`]
   CURVE_ANNULUS_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l':D ring`; `(al:B->D) o (h:A->B)`; `h':A->D`; `tg:A->A`;
    `P:D->bool`; `(al:B->D) ta`] CURVE_EVAL_SEMILINEAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `(ta:B) IN Q` THEN EXPAND_TAC "Q" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`;
                 `Q:B->bool`; `P:D->bool`; `ta:B`] CURVE_EVAL_RESTRICT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Q" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN USE_THEN "ab" MATCH_MP_TAC THEN
  REWRITE_TAC[CURVE_EVAL_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* THE DEPTH UNDER A MORPHISM OF COVERINGS. For a place P of the annulus e   *)
(* of the upper covering and its restriction Q to the lower function field   *)
(* (a place of the annulus pe e):                                            *)
(*    abv (t1 (pe e) at Q) = abv (t1' e at P) pow n1,                        *)
(*    abv (t2 (pe e) at Q) = abv (t2' e at P) pow n2,                        *)
(* n1, n2 the ramification indices of the two nodes of the crossing e over   *)
(* the two nodes of the crossing pe e (they are equal by the theorem         *)
(* above). So the depths are not a clause of the predicate of a morphism:    *)
(* they follow from it.                                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_MORPHISM_DEPTH = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe al tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg)
     ==> !e P. e < m' /\ P IN adom' e
               ==> abv(curve_eval (k,l) h
                        {x | x IN ring_carrier l /\ al x IN P} (t1 (pe e))) =
                   abv(curve_eval (k,l') h' P (t1' e)) pow
                   ramification_index
                    (subring_generated fb (xs (pe e)),
                     subring_generated fb' (xs' e)) ph1
                    {z | z IN xs' e /\
                         (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))} /\
                   abv(curve_eval (k,l) h
                        {x | x IN ring_carrier l /\ al x IN P} (t2 (pe e))) =
                   abv(curve_eval (k,l') h' P (t2' e)) pow
                   ramification_index
                    (subring_generated fb (xt (pe e)),
                     subring_generated fb' (xt' e)) ph2
                    {z | z IN xt' e /\
                         (z = ring_0 fb' \/ ~(ring_inv fb' z IN xt' e))}`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  MP_TAC(SPEC_ALL CURVE_COVER_MORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  USE_THEN "covp" (ASSUME_TAC o CONJUNCT1 o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  USE_THEN "mor" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_BASE th) in
    MAP_EVERY ASSUME_TAC [el 1 ths; el 2 ths; el 3 ths]) THEN
  USE_THEN "mor" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_COVER_MORPHISM_CHARTS th) in
    LABEL_TAC "mint1"
     (CONJUNCT1(REWRITE_RULE[component_chart_morphism] c1)) THEN
    LABEL_TAC "mint2"
     (CONJUNCT1(REWRITE_RULE[component_chart_morphism] c2))) THEN
  USE_THEN "mor" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS th) in
    LABEL_TAC "pem" (el 0 ths) THEN LABEL_TAC "pea" (el 1 ths) THEN
    LABEL_TAC "pex" (el 2 ths)) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    LABEL_TAC "nd1" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    LABEL_TAC "nd2" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2)))) THEN
  USE_THEN "covp" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    LABEL_TAC "nd1p" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1))) THEN
    LABEL_TAC "nd2p" (el 3 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2)))) THEN
  USE_THEN "cov" (LABEL_TAC "nin" o last o CONJUNCTS o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  USE_THEN "covp" (LABEL_TAC "ninp" o last o CONJUNCTS o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `P:D->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(pe:num->num) e < m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_INSTANCES_TAC ["pex",SPEC `e:num`] [] THEN
  ABBREV_TAC `e0 = (pe:num->num) e` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "x1" o SYM) (LABEL_TAC "x2" o SYM))
  THEN
  USE_THEN "cov" (MP_TAC o SPEC `e0:num` o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI) THEN
  USE_THEN "covp" (MP_TAC o SPEC `e:num` o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let c = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 c; el 1 c; el 5 c; el 6 c]) THEN
  DISCH_THEN(fun th ->
    let c = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 c; el 1 c; el 5 c; el 6 c]) THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((xs:num->C->bool) e0) /\
    curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                ((xt:num->C->bool) e0) /\
    curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb') (ph1 o I)
                ((xs':num->E->bool) e) /\
    curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb') (ph2 o I)
                ((xt':num->E->bool) e)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ninp" (MP_TAC o SPEC `e:num`) THEN
    USE_THEN "nin" (MP_TAC o SPEC `e0:num`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (fb,fb') (ph1:C->E) /\
    field_extension (fb,fb') (ph2:C->E)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier fb
         ==> ((ph1:C->E) c IN xs' (e:num) <=> c IN xs (e0:num))) /\
    (!c. c IN ring_carrier fb
         ==> ((ph2:C->E) c IN xt' e <=> c IN xt e0))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "x1" (SUBST1_TAC o SYM) THEN
    USE_THEN "x2" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Pa. Pa IN adom' (e:num)
         ==> {y | y IN ring_carrier l /\ (al:B->D) y IN Pa} IN adom (e0:num)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "e0" THEN
    USE_THEN "pea" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `fb:C ring`; `s:A->C`;
      `(adom:num->(B->bool)->bool) e0`; `(t1:num->B) e0`; `(q:num->A) e0`;
      `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
      `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
      `(xs:num->C->bool) e0`;
      `l':D ring`; `h':A->D`; `fb':E ring`; `s':A->E`;
      `(adom':num->(D->bool)->bool) e`; `(t1':num->D) e`; `(q':num->A) e`;
      `w1':D->bool`; `r1':D->E`; `dom1':(D->bool)->bool`;
      `nodes1':(E->bool)->bool`; `pm1':(D->bool)->(E->bool)`;
      `(xs':num->E->bool) e`; `al:B->D`; `tg:A->A`; `ph1:C->E`]
     CURVE_COVER_ANNULUS_MORPHISM_DEPTH);
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `fb:C ring`; `s:A->C`;
      `(adom:num->(B->bool)->bool) e0`; `(t2:num->B) e0`; `(q:num->A) e0`;
      `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
      `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
      `(xt:num->C->bool) e0`;
      `l':D ring`; `h':A->D`; `fb':E ring`; `s':A->E`;
      `(adom':num->(D->bool)->bool) e`; `(t2':num->D) e`; `(q':num->A) e`;
      `w2':D->bool`; `r2':D->E`; `dom2':(D->bool)->bool`;
      `nodes2':(E->bool)->bool`; `pm2':(D->bool)->(E->bool)`;
      `(xt':num->E->bool) e`; `al:B->D`; `tg:A->A`; `ph2:C->E`]
     CURVE_COVER_ANNULUS_MORPHISM_DEPTH)] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `P:D->bool`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE WIDTH UNDER A MORPHISM OF COVERINGS: if the annulus e of the upper    *)
(* covering has a place, then abv (q (pe e)) = abv (q' e) pow n, n the       *)
(* ramification index of the node xs' e over xs (pe e) (the product of the   *)
(* two parameters of an annulus is the constant q, and the two depth laws    *)
(* have the same exponent).                                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_MORPHISM_WIDTH = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
    (l':D ring) h' pv' (fb':E ring) s' w1' r1' dom1' nodes1' pm1'
    w2' r2' dom2' nodes2' pm2' m' adom' t1' t2' q' wd' xs' xt'
    ph1 ph2 pe al tg.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_two_component_covering (k,l') h' (v,abv,pv') (fb',s')
       (w1',r1') (dom1',nodes1',pm1') (w2',r2') (dom2',nodes2',pm2') m'
       (adom',t1',t2',q',wd') (xs',xt') /\
     curve_cover_morphism (k,l) h abv fb (w1,r1) (dom1,pm1)
       (w2,r2) (dom2,pm2) m adom (xs,xt)
       l' h' fb' (w1',r1') (dom1',pm1') (w2',r2') (dom2',pm2')
       m' adom' (xs',xt') (ph1,ph2,pe) (al,tg)
     ==> !e P. e < m' /\ P IN adom' e
               ==> abv(q (pe e)) =
                   abv(q' e) pow
                   ramification_index
                    (subring_generated fb (xs (pe e)),
                     subring_generated fb' (xs' e)) ph1
                    {z | z IN xs' e /\
                         (z = ring_0 fb' \/ ~(ring_inv fb' z IN xs' e))}`,
  let lemma = prove
   (`!k l (h:A->B) v (abv:A->real) dom ta tb q P.
        field_extension (k,l) h /\ absolute_value k abv /\
        (!a. a IN v ==> a IN ring_carrier k) /\
        curve_annulus (k,l) h v (dom,ta,q) /\
        curve_annulus (k,l) h v (dom,tb,q) /\
        ring_mul l tb ta = h q /\ P IN dom
        ==> abv q =
            abv(curve_eval (k,l) h P tb) * abv(curve_eval (k,l) h P ta)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `dom:(B->bool)->bool`; `ta:B`; `q:A`; `P:B->bool`]
     CURVE_ANNULUS_PLACE) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `dom:(B->bool)->bool`; `tb:B`; `q:A`; `P:B->bool`]
     CURVE_ANNULUS_PLACE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(q:A) IN ring_carrier k` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_ANNULUS_IMP) THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                   `tb:B`; `ta:B`] CURVE_EVAL_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `q:A`]
      CURVE_EVAL_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_MUL THEN
    ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp mor" THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `P:D->bool`] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CURVE_COVER_MORPHISM_DEPTH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`e:num`; `P:D->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL CURVE_COVER_MORPHISM_NODE_RAMIFICATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `e:num`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (ASSUME_TAC o SYM)) THEN
  SUBGOAL_THEN
   `(pe:num->num) e < m /\
    {x | x IN ring_carrier l /\ (al:B->D) x IN P} IN
    adom ((pe:num->num) e)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "mor" (fun th ->
      let ths = CONJUNCTS(MATCH_MP CURVE_COVER_MORPHISM_CROSSINGS th) in
      CONJ_TAC THENL [MATCH_MP_TAC(el 0 ths); MATCH_MP_TAC(el 1 ths)] THEN
      ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  USE_THEN "cov" (fun th ->
    let b = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC
     [el 0 b; el 5 b;
      last(CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))]) THEN
  USE_THEN "covp" (ASSUME_TAC o CONJUNCT1 o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  USE_THEN "cov" (MP_TAC o SPEC `(pe:num->num) e` o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI) THEN
  USE_THEN "covp" (MP_TAC o SPEC `e:num` o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let c = CONJUNCTS th in MAP_EVERY ASSUME_TAC [el 0 c; el 1 c; el 3 c]) THEN
  DISCH_THEN(fun th ->
    let c = CONJUNCTS th in MAP_EVERY ASSUME_TAC [el 0 c; el 1 c; el 3 c]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `(adom:num->(B->bool)->bool) (pe (e:num))`; `(t1:num->B) (pe (e:num))`;
    `(t2:num->B) (pe (e:num))`; `(q:num->A) (pe (e:num))`;
    `{x | x IN ring_carrier l /\ (al:B->D) x IN P}`] lemma) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l':D ring`; `h':A->D`; `v:A->bool`; `abv:A->real`;
    `(adom':num->(D->bool)->bool) e`; `(t1':num->D) e`;
    `(t2':num->D) e`; `(q':num->A) e`; `P:D->bool`] lemma) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[REAL_POW_MUL]);;


(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_corr_units_saved_interface;;
type_invention_error := mg_cover_corr_units_saved_tie;;
