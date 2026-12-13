(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: VOCABULARY.                 *)
(*                                                                           *)
(* A function field l of one variable over an algebraically closed field k   *)
(* with a valuation ring v of rank one (v = the unit ball of an absolute     *)
(* value abv), a chosen element pv of v, nonzero and not a unit, and a       *)
(* semistable covering of the places of l with TWO components: two component *)
(* charts with the same residue curve fb, and m annuli, each attached to     *)
(* the first chart at one end and to the second chart at the other. This     *)
(* file has the definitions of that theory and the lemmas that unfold them;  *)
(* nothing in it is special to modular curves. The constants of the tree     *)
(* that it is written in: regular_prolongation, component_chart (FLT/        *)
(* curveprolong.ml, curveresiduedisc.ml), curve_annulus (curveannulus.ml),   *)
(* curve_annulus_attached (curveattached.ml), curve_gluing_group,            *)
(* curve_glued_admissible, curve_glued_principal, curve_glued_pic0           *)
(* (curvegluedpic0.ml). The proofs of the theory are in FLT/                 *)
(* mg_cover_sp.ml.                                                           *)
(*                                                                           *)
(* THE COVERING. curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)      *)
(*   (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m                   *)
(*   (adom,t1,t2,q,wd) (xs,xt)                                               *)
(* Its clauses, with the names of the unfolding lemmas:                      *)
(*  _BASE   h: k -> l is a field extension, k algebraically closed, l        *)
(*     a curve over k (curve_over) and finitely generated; v a valuation     *)
(*     subring of k, abv an absolute value with v = {abv <= 1}; pv in v,     *)
(*     not 0, not a unit. FOR: Riemann-Roch on l; places of degree 1; the    *)
(*     logarithmic annulus laws need the real-valued abv (rank one); pv is   *)
(*     the unit of measure of the widths.                                    *)
(*  _CHARTS  (w_i,r_i) (dom_i,nodes_i,pm_i) are component charts of l        *)
(*     with the residue curve (fb,s): w_i a valuation ring of l over v with  *)
(*     residue map r_i onto fb, s the residue map on v; dom_i a set of       *)
(*     places of l, nodes_i a finite set of places of fb, pm_i the place     *)
(*     map; the pointwise law and the degree law off the nodes. FOR: the     *)
(*     residues of a function and the push forward of its divisor.           *)
(*     ONE RESIDUE CURVE (fb,s) FOR BOTH CHARTS:                             *)
(*     each chart comes with its own residue map r_i of its                  *)
(*     integers w_i ONTO fb, that is with its own identification of its      *)
(*     residue field w_i / (maximal ideal) with fb, and its place map pm_i   *)
(*     has values in the places of fb. The two residue fields are not        *)
(*     compared with one another; what is asked is that both                 *)
(*     identifications restrict to the same residue map s on v (r_i (h a) =  *)
(*     s a). The glued Pic0 of the tree (curve_glued_pic0) is that of one    *)
(*     curve with pairs of glued places. A reduction                         *)
(*     whose two components are not isomorphic curves is NOT covered.        *)
(*  _RESIDUE_CURVE  fb is a curve over its constants s(v) and finitely       *)
(*     generated. FOR: Riemann-Roch on fb, principal divisors of degree 0.   *)
(*  _DISCS  component_chart_discs for both charts: every place y of fb       *)
(*     outside nodes_i has a coordinate z in w_i whose residue has order 1   *)
(*     at y and which maps the fibre {P in dom_i | pm_i P = y} one to one    *)
(*     onto the maximal ideal of v. FOR: lifting places of fb to places of   *)
(*     l (general position), and the first order term of an n-th root.       *)
(*  _NODES  0 < m; e |-> xs e and e |-> xt e are one to one from             *)
(*     {e | e < m} onto nodes1 and onto nodes2. FOR: the node pairs          *)
(*     (xs e,xt e) of the glued curve; a connected reduction.                *)
(*  _PLACES  every place of l lies in exactly one of dom1, dom2,             *)
(*     adom e (e < m): THE COVERING IS FULL. FOR: degree counts.             *)
(*  _ANNULI  for e < m: (adom e,t1 e,q e) and (adom e,t2 e,                  *)
(*     q e) are annuli with t2 e * t1 e = h(q e), q e nonzero, q e = unit *  *)
(*     pv^(wd e) (the width), the first attached to chart 1 at xs e and the  *)
(*     second to chart 2 at xt e. FOR: the laws of orders and absolute       *)
(*     values across a node, equal values of the two residues at a node.     *)
(*  _GENUS  genus l + 1 = 2 * genus fb + m. FOR: the injectivity of          *)
(*     the specialization on torsion prime to the residue characteristic.    *)
(* Not clauses, because they follow (mg_cover_sp.ml): the places of l and of *)
(* fb have degree 1, the constants s(v) of                                   *)
(* fb are algebraically closed, and wd e > 0.                                *)
(*                                                                           *)
(* THE OTHER NOTIONS.                                                        *)
(*  curve_cover_nodes m (xs,xt)       the set of node pairs {(xs e,xt e)}    *)
(*  curve_cover_good_divisor (dom1,dom2) d   the support of d lies in dom1   *)
(*     u dom2                                                                *)
(*  curve_chart_reduction (dom,pm) d  the push forward by pm of the part of  *)
(*     d on dom, a divisor of fb                                             *)
(*  curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d   d is good and  *)
(*     its two reductions have degree 0                                      *)
(*  curve_cover_glue fb (dom1,pm1) (dom2,pm2) gs d   the gluing datum        *)
(*     (reduction 1, reduction 2, the unit 1 at every node pair)             *)
(*  curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x   the    *)
(*     class x of Pic0 l contains an admissible divisor                      *)
(*  curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) gs x   THE         *)
(*     SPECIALIZATION of a good class x: the class in curve_glued_pic0 of    *)
(*     the gluing datum of an admissible divisor of x. It is defined on the  *)
(*     good classes only (by a choice; CURVE_COVER_SP of mg_cover_sp.ml      *)
(*     says that every admissible divisor of x gives it).                    *)
(*  valuation_values_rational k v pv  some power of every nonzero non        *)
(*     unit of v is a unit times a power of pv: the value group lies in      *)
(*     the rational multiples of the value of pv.                            *)
(*  curve_cover_inertial (k,l) h (v,abv) (fb,s) (w1,r1) (dom1,pm1) (w2,r2)   *)
(*     (dom2,pm2) m (adom,t1) (sg,tg)   a                                    *)
(*     semilinear automorphism (sg of l over tg of k) that preserves the     *)
(*     absolute value and fixes the covering: the residue map of v, the      *)
(*     integers and residue maps of the charts, their domains and place      *)
(*     maps, the annuli and their parameters.                                *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface at its end.                                                 *)
(* ========================================================================= *)

let mg_cover_defs_saved_tie = !type_invention_error;;
(* The needs lines. Many files are read in the numeral priorities that the   *)
(* files before them leave: the first line is read as in a fresh load of     *)
(* that file; the four priority calls put the second and third lines (and    *)
(* FLT/curvepic0.ml under the second) into the state of their own            *)
(* fresh loads (num, real, int from the top).                                *)
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
needs "FLT/curvemultidegree.ml";;
needs "FLT/curveannulusresidue.ml";;
needs "FLT/curvereduction.ml";;
needs "FLT/curvegluedrr.ml";;
needs "FLT/curvebcreduction.ml";;
needs "FLT/curvemaps.ml";;
needs "FLT/curveresdata.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvegluedpic0.ml";;
type_invention_error := false;;
needs "FLT/curvegalois.ml";;
type_invention_error := true;;

let mg_cover_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The disc fibres of a component chart: the clause of the covering          *)
(* theorems of the tree (curvegluedtwist.ml and its neighbours), for one     *)
(* chart.                                                                    *)
(* ------------------------------------------------------------------------- *)

let component_chart_discs = new_definition
 `component_chart_discs (k:A ring,l:B ring) (h:A->B) (v:A->bool)
        (fb:C ring,s:A->C) (w:B->bool,r:B->C)
        (dom:(B->bool)->bool,nodes:(C->bool)->bool,
         pm:(B->bool)->(C->bool)) <=>
   !y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
       ~(y IN nodes)
       ==> ?z. z IN w /\ ~(r z = ring_0 fb) /\
               curve_ord fb y (r z) = &1 /\
               (!P. P IN dom /\ pm P = y
                    ==> z IN P /\ curve_eval (k,l) h P z IN v /\
                        (curve_eval (k,l) h P z = ring_0 k \/
                         ~(ring_inv k (curve_eval (k,l) h P z) IN v))) /\
               (!c. c IN v /\ (c = ring_0 k \/ ~(ring_inv k c IN v))
                    ==> ?!P. P IN dom /\ pm P = y /\
                             curve_eval (k,l) h P z = c)`;;

(* ------------------------------------------------------------------------- *)
(* The covering with two components.                                         *)
(* ------------------------------------------------------------------------- *)

let curve_two_component_covering = new_definition
 `curve_two_component_covering (k:A ring,l:B ring) (h:A->B)
        (v:A->bool,abv:A->real,pv:A) (fb:C ring,s:A->C)
        (w1:B->bool,r1:B->C)
        (dom1:(B->bool)->bool,nodes1:(C->bool)->bool,
         pm1:(B->bool)->(C->bool))
        (w2:B->bool,r2:B->C)
        (dom2:(B->bool)->bool,nodes2:(C->bool)->bool,
         pm2:(B->bool)->(C->bool))
        (m:num)
        (adom:num->(B->bool)->bool,t1:num->B,t2:num->B,q:num->A,
         wd:num->num)
        (xs:num->C->bool,xt:num->C->bool) <=>
   field_extension (k,l) h /\ algebraically_closed_field k /\
   curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
   valuation_subring k v /\ absolute_value k abv /\
   (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
   pv IN v /\ ~(pv = ring_0 k) /\ ~(ring_inv k pv IN v) /\
   component_chart (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) /\
   component_chart (k,l) h v (fb,s) (w2,r2) (dom2,nodes2,pm2) /\
   curve_over (subfield_generated fb (IMAGE s v),fb) I /\
   finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
   component_chart_discs (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) /\
   component_chart_discs (k,l) h v (fb,s) (w2,r2) (dom2,nodes2,pm2) /\
   0 < m /\
   (!x. x IN nodes1 ==> ?e. e < m /\ xs e = x) /\
   (!x. x IN nodes2 ==> ?e. e < m /\ xt e = x) /\
   (!e e'. e < m /\ e' < m /\ xs e = xs e' ==> e = e') /\
   (!e e'. e < m /\ e' < m /\ xt e = xt e' ==> e = e') /\
   (!P. curve_place (k,l) h P
        ==> P IN dom1 /\ ~(P IN dom2) /\ (!e. e < m ==> ~(P IN adom e)) \/
            P IN dom2 /\ ~(P IN dom1) /\ (!e. e < m ==> ~(P IN adom e)) \/
            ~(P IN dom1) /\ ~(P IN dom2) /\
            (?e. e < m /\ P IN adom e /\
                 !e'. e' < m /\ P IN adom e' ==> e' = e)) /\
   (!e. e < m
        ==> curve_annulus (k,l) h v (adom e,t1 e,q e) /\
            curve_annulus (k,l) h v (adom e,t2 e,q e) /\
            ~(q e = ring_0 k) /\ ring_mul l (t2 e) (t1 e) = h(q e) /\
            (?u. u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v /\
                 q e = ring_mul k u (ring_pow k pv (wd e))) /\
            curve_annulus_attached (k,l) h v (adom e,t1 e,q e) (fb,s)
              (w1,r1) (dom1,nodes1,pm1) (xs e) /\
            curve_annulus_attached (k,l) h v (adom e,t2 e,q e) (fb,s)
              (w2,r2) (dom2,nodes2,pm2) (xt e)) /\
   curve_genus (k,l) h + 1 =
   2 * curve_genus (subfield_generated fb (IMAGE s v),fb) I + m`;;

(* ------------------------------------------------------------------------- *)
(* The clauses of the covering by name.                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_TWO_COMPONENT_COVERING_BASE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> field_extension (k,l) h /\ algebraically_closed_field k /\
         curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
         valuation_subring k v /\ absolute_value k abv /\
         (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
         pv IN v /\ ~(pv = ring_0 k) /\ ~(ring_inv k pv IN v)`,
  REWRITE_TAC[curve_two_component_covering] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CURVE_TWO_COMPONENT_COVERING_CHARTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> component_chart (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) /\
         component_chart (k,l) h v (fb,s) (w2,r2) (dom2,nodes2,pm2)`,
  REWRITE_TAC[curve_two_component_covering] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CURVE_TWO_COMPONENT_COVERING_RESIDUE_CURVE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> curve_over (subfield_generated fb (IMAGE s v),fb) I /\
         finitely_generated_extension
          (subfield_generated fb (IMAGE s v),fb) I`,
  REWRITE_TAC[curve_two_component_covering] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CURVE_TWO_COMPONENT_COVERING_DISCS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> component_chart_discs (k,l) h v (fb,s) (w1,r1)
           (dom1,nodes1,pm1) /\
         component_chart_discs (k,l) h v (fb,s) (w2,r2)
           (dom2,nodes2,pm2)`,
  REWRITE_TAC[curve_two_component_covering] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CURVE_TWO_COMPONENT_COVERING_NODES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> 0 < m /\
         (!x. x IN nodes1 ==> ?e. e < m /\ xs e = x) /\
         (!x. x IN nodes2 ==> ?e. e < m /\ xt e = x) /\
         (!e e'. e < m /\ e' < m /\ xs e = xs e' ==> e = e') /\
         (!e e'. e < m /\ e' < m /\ xt e = xt e' ==> e = e') /\
         (!e. e < m ==> xs e IN nodes1 /\ xt e IN nodes2)`,
  REWRITE_TAC[curve_two_component_covering] THEN REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co fg vs av ub pv1 pv2 pv3 c1 c2 rc rf d1 d2 m0 n1 n2 \
             i1 i2 pl an ge" THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  REMOVE_THEN "an" (MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[curve_annulus_attached] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let CURVE_TWO_COMPONENT_COVERING_PLACES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !P. curve_place (k,l) h P
             ==> P IN dom1 /\ ~(P IN dom2) /\
                 (!e. e < m ==> ~(P IN adom e)) \/
                 P IN dom2 /\ ~(P IN dom1) /\
                 (!e. e < m ==> ~(P IN adom e)) \/
                 ~(P IN dom1) /\ ~(P IN dom2) /\
                 (?e. e < m /\ P IN adom e /\
                      !e'. e' < m /\ P IN adom e' ==> e' = e)`,
  REWRITE_TAC[curve_two_component_covering] THEN REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co fg vs av ub pv1 pv2 pv3 c1 c2 rc rf d1 d2 m0 n1 n2 \
             i1 i2 pl an ge" THEN
  FIRST_ASSUM ACCEPT_TAC);;

let CURVE_TWO_COMPONENT_COVERING_ANNULI = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !e. e < m
             ==> curve_annulus (k,l) h v (adom e,t1 e,q e) /\
                 curve_annulus (k,l) h v (adom e,t2 e,q e) /\
                 ~(q e = ring_0 k) /\
                 ring_mul l (t2 e) (t1 e) = h(q e) /\
                 (?u. u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v /\
                      q e = ring_mul k u (ring_pow k pv (wd e))) /\
                 curve_annulus_attached (k,l) h v (adom e,t1 e,q e)
                   (fb,s) (w1,r1) (dom1,nodes1,pm1) (xs e) /\
                 curve_annulus_attached (k,l) h v (adom e,t2 e,q e)
                   (fb,s) (w2,r2) (dom2,nodes2,pm2) (xt e)`,
  REWRITE_TAC[curve_two_component_covering] THEN REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co fg vs av ub pv1 pv2 pv3 c1 c2 rc rf d1 d2 m0 n1 n2 \
             i1 i2 pl an ge" THEN
  FIRST_ASSUM ACCEPT_TAC);;

let CURVE_TWO_COMPONENT_COVERING_GENUS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> curve_genus (k,l) h + 1 =
         2 * curve_genus (subfield_generated fb (IMAGE s v),fb) I + m`,
  REWRITE_TAC[curve_two_component_covering] THEN REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co fg vs av ub pv1 pv2 pv3 c1 c2 rc rf d1 d2 m0 n1 n2 \
             i1 i2 pl an ge" THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The node pairs; good divisors; the reduction of a divisor on a chart.     *)
(* ------------------------------------------------------------------------- *)

let curve_cover_nodes = new_definition
 `curve_cover_nodes (m:num) (xs:num->C->bool,xt:num->C->bool) =
        {(xs e,xt e) | e < m}`;;

let curve_cover_good_divisor = new_definition
 `curve_cover_good_divisor (dom1:(B->bool)->bool,dom2:(B->bool)->bool)
                           (d:(B->bool)frag) <=>
        frag_support d SUBSET dom1 UNION dom2`;;

let curve_chart_reduction = new_definition
 `curve_chart_reduction (dom:(B->bool)->bool,pm:(B->bool)->(C->bool))
                        (d:(B->bool)frag) =
        frag_extend (frag_of o pm)
          (frag_extend (\P. if P IN dom then frag_of P else frag_0) d)`;;

(* ------------------------------------------------------------------------- *)
(* Admissible divisors, the gluing datum, good classes, the specialization.  *)
(* ------------------------------------------------------------------------- *)

let curve_cover_admissible = new_definition
 `curve_cover_admissible (v:A->bool) (fb:C ring,s:A->C)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool))
        (d:(B->bool)frag) <=>
        curve_cover_good_divisor (dom1,dom2) d /\
        curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
          (curve_chart_reduction (dom1,pm1) d) = &0 /\
        curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
          (curve_chart_reduction (dom2,pm2) d) = &0`;;

let curve_cover_glue = new_definition
 `curve_cover_glue (fb:C ring)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool))
        (gs:(C->bool)#(C->bool)->bool) (d:(B->bool)frag) =
        (curve_chart_reduction (dom1,pm1) d,
         curve_chart_reduction (dom2,pm2) d,
         RESTRICTION gs (\x:(C->bool)#(C->bool). ring_1 fb))`;;

let curve_cover_good_class = new_definition
 `curve_cover_good_class (k:A ring,l:B ring) (h:A->B) (v:A->bool)
        (fb:C ring,s:A->C)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool))
        (x:(B->bool)frag->bool) <=>
        ?d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d /\
            x = right_coset
                  (free_abelian_group {w | curve_place (k,l) h w})
                  (curve_principal_divisors (k,l) h INTER
                   {c | curve_divisor_degree (k,l) h c = &0}) d`;;

let curve_cover_sp = new_definition
 `curve_cover_sp (k:A ring,l:B ring) (h:A->B) (v:A->bool)
        (fb:C ring,s:A->C)
        (dom1:(B->bool)->bool,pm1:(B->bool)->(C->bool))
        (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool))
        (gs:(C->bool)#(C->bool)->bool) (x:(B->bool)frag->bool) =
        right_coset
         (curve_gluing_group (subfield_generated fb (IMAGE s v),fb) I gs)
         (curve_glued_principal (subfield_generated fb (IMAGE s v),fb) I gs
          INTER
          curve_glued_admissible (subfield_generated fb (IMAGE s v),fb) I gs)
         (curve_cover_glue fb (dom1,pm1) (dom2,pm2) gs
           (@d. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d /\
                x = right_coset
                      (free_abelian_group {w | curve_place (k,l) h w})
                      (curve_principal_divisors (k,l) h INTER
                       {c | curve_divisor_degree (k,l) h c = &0}) d))`;;

(* ------------------------------------------------------------------------- *)
(* Unfolding: the node pairs.                                                *)
(* ------------------------------------------------------------------------- *)

let IN_CURVE_COVER_NODES = prove
 (`!m (xs:num->C->bool) (xt:num->C->bool) x.
        x IN curve_cover_nodes m (xs,xt) <=>
        ?e. e < m /\ x = (xs e,xt e)`,
  REWRITE_TAC[curve_cover_nodes; IN_ELIM_THM]);;

let FORALL_IN_CURVE_COVER_NODES = prove
 (`!m (xs:num->C->bool) (xt:num->C->bool) (p:(C->bool)#(C->bool)->bool).
        (!x. x IN curve_cover_nodes m (xs,xt) ==> p x) <=>
        (!e. e < m ==> p (xs e,xt e))`,
  REWRITE_TAC[curve_cover_nodes; FORALL_IN_GSPEC]);;

let FINITE_CURVE_COVER_NODES = prove
 (`!m (xs:num->C->bool) (xt:num->C->bool).
        FINITE(curve_cover_nodes m (xs,xt))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_cover_nodes] THEN
  ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
  MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC[FINITE_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding: the reduction of a divisor on a chart is additive, and its     *)
(* coefficient at y is the sum of the coefficients over the fibre of y.      *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_REDUCTION_0 = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)).
        curve_chart_reduction (dom,pm) frag_0 = frag_0`,
  REWRITE_TAC[curve_chart_reduction; FRAG_EXTEND_0]);;

let CURVE_CHART_REDUCTION_OF = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) P.
        curve_chart_reduction (dom,pm) (frag_of P) =
        if P IN dom then frag_of (pm P) else frag_0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_chart_reduction; FRAG_EXTEND_OF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[FRAG_EXTEND_OF; FRAG_EXTEND_0; o_THM]);;

let CURVE_CHART_REDUCTION_ADD = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) d d'.
        curve_chart_reduction (dom,pm) (frag_add d d') =
        frag_add (curve_chart_reduction (dom,pm) d)
                 (curve_chart_reduction (dom,pm) d')`,
  REWRITE_TAC[curve_chart_reduction; FRAG_EXTEND_ADD]);;

let CURVE_CHART_REDUCTION_SUB = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) d d'.
        curve_chart_reduction (dom,pm) (frag_sub d d') =
        frag_sub (curve_chart_reduction (dom,pm) d)
                 (curve_chart_reduction (dom,pm) d')`,
  REWRITE_TAC[curve_chart_reduction; FRAG_EXTEND_SUB]);;

let CURVE_CHART_REDUCTION_NEG = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) d.
        curve_chart_reduction (dom,pm) (frag_neg d) =
        frag_neg (curve_chart_reduction (dom,pm) d)`,
  REWRITE_TAC[curve_chart_reduction; FRAG_EXTEND_NEG]);;

let CURVE_CHART_REDUCTION_CMUL = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) n d.
        curve_chart_reduction (dom,pm) (frag_cmul n d) =
        frag_cmul n (curve_chart_reduction (dom,pm) d)`,
  REWRITE_TAC[curve_chart_reduction; FRAG_EXTEND_CMUL]);;

let DEST_FRAG_CURVE_CHART_REDUCTION = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) d y.
        dest_frag (curve_chart_reduction (dom,pm) d) y =
        isum {P | P IN frag_support d /\ P IN dom /\ pm P = y}
             (dest_frag d)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_chart_reduction; DEST_FRAG_EXTEND_FRAG_OF_O] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `isum {P | P IN frag_support d /\ P IN dom /\
              (pm:(B->bool)->(C->bool)) P = y}
         (dest_frag
           (frag_extend
             (\P:B->bool. if P IN dom then frag_of P else frag_0) d))` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; frag_support;
                DEST_FRAG_EXTEND_FILTER] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ISUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM; DEST_FRAG_EXTEND_FILTER] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding: good divisors and admissible divisors form subgroups.          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GOOD_DIVISOR_0 = prove
 (`!(dom1:(B->bool)->bool) dom2.
        curve_cover_good_divisor (dom1,dom2) frag_0`,
  REWRITE_TAC[curve_cover_good_divisor; FRAG_SUPPORT_0; EMPTY_SUBSET]);;

let CURVE_COVER_GOOD_DIVISOR_OF = prove
 (`!(dom1:(B->bool)->bool) dom2 P.
        curve_cover_good_divisor (dom1,dom2) (frag_of P) <=>
        P IN dom1 \/ P IN dom2`,
  REWRITE_TAC[curve_cover_good_divisor; FRAG_SUPPORT_OF; SING_SUBSET;
              IN_UNION]);;

let CURVE_COVER_GOOD_DIVISOR_NEG = prove
 (`!(dom1:(B->bool)->bool) dom2 d.
        curve_cover_good_divisor (dom1,dom2) (frag_neg d) <=>
        curve_cover_good_divisor (dom1,dom2) d`,
  REWRITE_TAC[curve_cover_good_divisor; FRAG_SUPPORT_NEG]);;

let CURVE_COVER_GOOD_DIVISOR_ADD = prove
 (`!(dom1:(B->bool)->bool) dom2 d d'.
        curve_cover_good_divisor (dom1,dom2) d /\
        curve_cover_good_divisor (dom1,dom2) d'
        ==> curve_cover_good_divisor (dom1,dom2) (frag_add d d')`,
  REWRITE_TAC[curve_cover_good_divisor] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `frag_support (d:(B->bool)frag) UNION frag_support d'` THEN
  ASM_REWRITE_TAC[FRAG_SUPPORT_ADD; UNION_SUBSET]);;

let CURVE_COVER_GOOD_DIVISOR_SUB = prove
 (`!(dom1:(B->bool)->bool) dom2 d d'.
        curve_cover_good_divisor (dom1,dom2) d /\
        curve_cover_good_divisor (dom1,dom2) d'
        ==> curve_cover_good_divisor (dom1,dom2) (frag_sub d d')`,
  REWRITE_TAC[curve_cover_good_divisor] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `frag_support (d:(B->bool)frag) UNION frag_support d'` THEN
  ASM_REWRITE_TAC[FRAG_SUPPORT_SUB; UNION_SUBSET]);;

let CURVE_COVER_GOOD_DIVISOR_CMUL = prove
 (`!(dom1:(B->bool)->bool) dom2 n d.
        curve_cover_good_divisor (dom1,dom2) d
        ==> curve_cover_good_divisor (dom1,dom2) (frag_cmul n d)`,
  REWRITE_TAC[curve_cover_good_divisor] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `frag_support (d:(B->bool)frag)` THEN
  ASM_REWRITE_TAC[FRAG_SUPPORT_CMUL]);;

let CURVE_COVER_ADMISSIBLE_0 = prove
 (`!(v:A->bool) (fb:C ring) s (dom1:(B->bool)->bool) pm1 dom2 pm2.
        curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) frag_0`,
  REWRITE_TAC[curve_cover_admissible; CURVE_COVER_GOOD_DIVISOR_0;
              CURVE_CHART_REDUCTION_0; CURVE_DIVISOR_DEGREE_0]);;

let CURVE_COVER_ADMISSIBLE_NEG = prove
 (`!(v:A->bool) (fb:C ring) s (dom1:(B->bool)->bool) pm1 dom2 pm2 d.
        curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) (frag_neg d)
        <=> curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d`,
  REWRITE_TAC[curve_cover_admissible; CURVE_COVER_GOOD_DIVISOR_NEG;
              CURVE_CHART_REDUCTION_NEG; CURVE_DIVISOR_DEGREE_NEG;
              INT_NEG_EQ_0]);;

let CURVE_COVER_ADMISSIBLE_ADD = prove
 (`!(v:A->bool) (fb:C ring) s (dom1:(B->bool)->bool) pm1 dom2 pm2 d d'.
        curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d /\
        curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d'
        ==> curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
              (frag_add d d')`,
  REWRITE_TAC[curve_cover_admissible] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CURVE_COVER_GOOD_DIVISOR_ADD; CURVE_CHART_REDUCTION_ADD;
               CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID]);;

let CURVE_COVER_ADMISSIBLE_SUB = prove
 (`!(v:A->bool) (fb:C ring) s (dom1:(B->bool)->bool) pm1 dom2 pm2 d d'.
        curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d /\
        curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d'
        ==> curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
              (frag_sub d d')`,
  REWRITE_TAC[curve_cover_admissible] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CURVE_COVER_GOOD_DIVISOR_SUB; CURVE_CHART_REDUCTION_SUB;
               CURVE_DIVISOR_DEGREE_SUB; INT_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding: a good class is the class of an admissible divisor.            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GOOD_CLASS_ADMISSIBLE = prove
 (`!k l (h:A->B) v (fb:C ring) s dom1 pm1 dom2 pm2 d.
        curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d
        ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
             (right_coset
               (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0}) d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_cover_good_class] THEN
  EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[]);;

the_interface := mg_cover_defs_saved_interface;;
type_invention_error := mg_cover_defs_saved_tie;;
