(* ========================================================================= *)
(* THE SPECIALIZATION OF A COVERING WITH TWO COMPONENTS EXTENDS TO A         *)
(* HOMOMORPHISM OF THE WHOLE PIC0, when Pic0 of the residue curve is         *)
(* divisible.                                                                *)
(*                                                                           *)
(* curve_cover_sp (FLT/mg_cover_defs.ml) is defined on the good              *)
(* classes of Pic0 l, a subgroup (CURVE_COVER_GOOD_CLASS_SUBGROUP of         *)
(* FLT/mg_cover_hom.ml), and is a homomorphism there into the glued          *)
(* Pic0 of the residue curve (CURVE_COVER_SP_HOMOMORPHISM). The glued Pic0   *)
(* is divisible when Pic0 of the residue curve is (CURVE_COVER_GLUED_PIC0_   *)
(* DIVISIBLE of FLT/mg_glued_divisible.ml), and a homomorphism from a        *)
(* subgroup of an abelian group into a divisible abelian group extends       *)
(* (GROUP_HOMOMORPHISM_EXTEND_DIVISIBLE of FLT/mg_divisible_extend.ml,       *)
(* by Zorn's lemma). So:                                                     *)
(*  CURVE_COVER_SP_EXTENSION: some homomorphism sp of Pic0 l into the glued  *)
(*     Pic0 of the residue curve agrees with curve_cover_sp on the good      *)
(*     classes. (It is not unique, and nothing is said about it off the      *)
(*     good classes; by restriction it is a homomorphism on every subgroup   *)
(*     of Pic0 l, GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED.)               *)
(*                                                                           *)
(* The needs lines are read as in fresh loads of those files. The text is    *)
(* priority-robust (num on top, then real, then int); the interface and      *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_cover_sp_extend_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_hom.ml";;
type_invention_error := false;;
needs "FLT/mg_glued_divisible.ml";;
type_invention_error := false;;
needs "FLT/mg_divisible_extend.ml";;
type_invention_error := true;;

let mg_cover_sp_extend_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

let CURVE_COVER_SP_EXTENSION =
  let abl = prove
   (`!k l (h:A->B) (gs:(B->bool)#(B->bool)->bool).
        field_extension (k,l) h /\
        (!s. s IN gs
             ==> curve_place (k,l) h (FST s) /\ curve_place (k,l) h (SND s))
        ==> abelian_group (curve_glued_pic0 (k,l) h gs)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[curve_glued_pic0] THEN
    MATCH_MP_TAC ABELIAN_QUOTIENT_GROUP THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABELIAN_SUBGROUP_GENERATED THEN
      SIMP_TAC[curve_gluing_group; ABELIAN_PROD_GROUP; ABELIAN_PRODUCT_GROUP;
               ABELIAN_FREE_ABELIAN_GROUP; ABELIAN_UNIT_GROUP];
      MATCH_MP_TAC NORMAL_SUBGROUP_IMP_SUBGROUP THEN
      MATCH_MP_TAC cgp_principal_admissible_subgroup THEN
      ASM_REWRITE_TAC[]]) in
  prove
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
       ==> ?sp. group_homomorphism
                 (curve_pic0 (k,l) h,
                  curve_glued_pic0 (subfield_generated fb (IMAGE s v),fb) I
                   (curve_cover_nodes m (xs,xt))) sp /\
                !x. curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                      (dom2,pm2) x
                    ==> sp x =
                        curve_cover_sp (k,l) h v (fb,s) (dom1,pm1)
                         (dom2,pm2) (curve_cover_nodes m (xs,xt)) x`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cov") (LABEL_TAC "div")) THEN
    MP_TAC(ISPECL
     [`curve_pic0 (k:A ring,l:B ring) (h:A->B)`;
      `curve_glued_pic0 (subfield_generated fb (IMAGE (s:A->C) v),fb) I
        (curve_cover_nodes m (xs,xt))`;
      `{x | curve_cover_good_class (k,l) (h:A->B) v (fb:C ring,s)
              (dom1,pm1) (dom2,pm2) x}`;
      `curve_cover_sp (k,l) (h:A->B) v (fb:C ring,s) (dom1,pm1)
        (dom2,pm2) (curve_cover_nodes m (xs,xt))`]
     GROUP_HOMOMORPHISM_EXTEND_DIVISIBLE) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
      USE_THEN "cov" (fun th -> REWRITE_TAC
       [el 1 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))]);
      MATCH_MP_TAC abl THEN
      USE_THEN "cov" (fun th -> REWRITE_TAC
       [el 8 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th));
        CONJUNCT1(MATCH_MP CURVE_COVER_NODES_PLACES th)]);
      USE_THEN "cov" (ACCEPT_TAC o MATCH_MP CURVE_COVER_GOOD_CLASS_SUBGROUP);
      USE_THEN "cov" (ACCEPT_TAC o MATCH_MP CURVE_COVER_SP_HOMOMORPHISM);
      USE_THEN "cov" (fun cov -> USE_THEN "div" (fun div ->
        ACCEPT_TAC(MATCH_MP CURVE_COVER_GLUED_PIC0_DIVISIBLE
                    (CONJ cov div))))]);;

the_interface := mg_cover_sp_extend_saved_interface;;
type_invention_error := mg_cover_sp_extend_saved_tie;;
