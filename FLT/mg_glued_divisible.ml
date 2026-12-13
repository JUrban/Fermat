(* ========================================================================= *)
(* THE GLUED PIC0 OF THE RESIDUE CURVE OF A COVERING IS DIVISIBLE WHEN PIC0  *)
(* OF THE RESIDUE CURVE IS.                                                  *)
(*                                                                           *)
(* The general theorem is CURVE_GLUED_PIC0_DIVISIBLE of FLT/                 *)
(* curvegluedpic0.ml: for a curve over an algebraically closed field and a   *)
(* finite set of pairs of places of degree 1, if every class of Pic0 is an   *)
(* n-th multiple then so is every class of the glued Pic0 (the glued Pic0    *)
(* is an extension of Pic0 x Pic0 by the node units, CURVE_GLUED_TO_PIC0_    *)
(* PAIR_SURJECTIVE and _KERNEL, and the units of an algebraically closed     *)
(* field are divisible). Here:                                               *)
(*  CURVE_GLUED_PIC0_DIVISIBLE_ALL: the same for all n <> 0 at once (the     *)
(*     glued Pic0 is a divisible group when Pic0 is).                        *)
(*  CURVE_COVER_GLUED_PIC0_DIVISIBLE: the instance at the residue curve fb   *)
(*     of a covering curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)  *)
(*     .. (FLT/mg_cover_defs.ml) with its node pairs curve_cover_nodes       *)
(*     m (xs,xt): the constants of fb are algebraically closed and the node  *)
(*     pairs are pairs of places of degree 1 (CURVE_TWO_COMPONENT_COVERING_  *)
(*     FACTS, CURVE_COVER_NODES_PLACES of FLT/mg_cover_sp.ml). The           *)
(*     divisibility of Pic0 of the residue curve is an antecedent.           *)
(*                                                                           *)
(* The one needs line is read as in a fresh load of that file. The text is   *)
(* priority-robust (num on top, then real, then int); the interface and      *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_glued_divisible_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_sp.ml";;
type_invention_error := true;;

let mg_glued_divisible_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The glued Pic0 is divisible when Pic0 is.                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_GLUED_PIC0_DIVISIBLE_ALL = prove
 (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
     algebraically_closed_field k /\ field_extension (k,l) h /\
     curve_has_principal_divisors (k,l) h /\ FINITE gs /\
     (!s. s IN gs
          ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s)) /\
     (!s. s IN gs
          ==> curve_place_degree (k,l) h (FST s) = 1 /\
              curve_place_degree (k,l) h (SND s) = 1) /\
     (!n a. ~(n = 0) /\ a IN group_carrier (curve_pic0 (k,l) h)
            ==> ?c. c IN group_carrier (curve_pic0 (k,l) h) /\
                    group_pow (curve_pic0 (k,l) h) c n = a)
     ==> !n y. ~(n = 0) /\
               y IN group_carrier (curve_glued_pic0 (k,l) h gs)
               ==> ?z. z IN group_carrier (curve_glued_pic0 (k,l) h gs) /\
                       group_pow (curve_glued_pic0 (k,l) h gs) z n = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:num` THEN GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `gs:(B->bool)#(B->bool)->bool`; `n:num`]
    CURVE_GLUED_PIC0_DIVISIBLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The instance at the residue curve of a covering with two components.      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GLUED_PIC0_DIVISIBLE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!n a. ~(n = 0) /\
            a IN group_carrier
                  (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
            ==> ?c. c IN group_carrier
                          (curve_pic0
                            (subfield_generated fb (IMAGE s v),fb) I) /\
                    group_pow
                     (curve_pic0 (subfield_generated fb (IMAGE s v),fb) I)
                     c n = a)
     ==> !n y. ~(n = 0) /\
               y IN group_carrier
                     (curve_glued_pic0
                       (subfield_generated fb (IMAGE s v),fb) I
                       (curve_cover_nodes m (xs,xt)))
               ==> ?z. z IN group_carrier
                             (curve_glued_pic0
                               (subfield_generated fb (IMAGE s v),fb) I
                               (curve_cover_nodes m (xs,xt))) /\
                       group_pow
                        (curve_glued_pic0
                          (subfield_generated fb (IMAGE s v),fb) I
                          (curve_cover_nodes m (xs,xt))) z n = y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cov") ASSUME_TAC) THEN
  MATCH_MP_TAC CURVE_GLUED_PIC0_DIVISIBLE_ALL THEN
  ASM_REWRITE_TAC[FINITE_CURVE_COVER_NODES] THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    REWRITE_TAC[el 8 ths; el 9 ths; el 11 ths] THEN
    REWRITE_TAC[MATCH_MP CURVE_COVER_NODES_PLACES th]));;

the_interface := mg_glued_divisible_saved_interface;;
type_invention_error := mg_glued_divisible_saved_tie;;
