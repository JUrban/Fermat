(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH ONE COMPONENT: MORPHISMS OF CHARTS AND      *)
(* CORRESPONDENCES.                                                          *)
(*                                                                           *)
(* Two function fields l and l' of one variable over an algebraically closed *)
(* valued field k, each with a covering of all its places by one component   *)
(* chart without nodes (curve_one_component_covering of FLT/                 *)
(* mg_cover_one.ml: good reduction; residue curves fb and fb'), and finite   *)
(* embeddings of l into l' over k that are morphisms of the charts           *)
(* (component_chart_morphism of FLT/mg_cover_corr_defs.ml), with their       *)
(* residue maps of fb into fb'. Divisors of l are pulled back to l' and      *)
(* divisors of l' are pushed forward to l (FLT/curvepushpull.ml), and        *)
(* likewise on the residue curves along the residue maps. The specialization *)
(* curve_chart_sp of FLT/mg_cover_one.ml sends the class of a divisor        *)
(* to the class of its reduction. Nothing here is special to modular         *)
(* curves; the Hecke correspondences of modular curves at a prime of good    *)
(* reduction are to be instances.                                            *)
(*                                                                           *)
(*  CURVE_CHART_PULLBACK_REDUCTION  the reduction of the pull back of a      *)
(*     divisor of l is the pull back, along the residue map, of its          *)
(*     reduction (COMPONENT_CHART_MORPHISM_PULLBACK of FLT/                  *)
(*     mg_cover_corr.ml with empty sets of nodes).                           *)
(*  CURVE_CHART_PUSHFORWARD_REDUCTION  the reduction of the push forward of  *)
(*     a divisor of l' is the push forward, along the residue map, of its    *)
(*     reduction (the places have degree 1 and every place lies in the       *)
(*     domain of the chart: COMPONENT_CHART_MORPHISM_PUSHFORWARD_PLACE).     *)
(*  CURVE_CHART_CORRESPONDENCE_REDUCTION  hence for two morphisms (al,ph)    *)
(*     and (be,ps) the reduction of the image of a divisor under the         *)
(*     correspondence "pull back along al, push forward along be" is the     *)
(*     image of its reduction under the correspondence "pull back along ph,  *)
(*     push forward along ps" of the residue curve.                          *)
(*  CURVE_CHART_CORRESPONDENCE_SP  THE SPECIALIZATION COMMUTES WITH THE      *)
(*     CORRESPONDENCE: for a class y of Pic0 of l the specialization of the  *)
(*     image of y (CURVE_PIC0_CORRESPONDENCE of FLT/curvepushpull.ml)        *)
(*     is the image of the specialization of y under the correspondence of   *)
(*     Pic0 of the residue curve. Asked: the fundamental identity of al and  *)
(*     of ph, and that principal divisors push forward to principal          *)
(*     divisors along be and along ps.                                       *)
(*                                                                           *)
(* The file needs FLT/mg_cover_one_push.ml (for COMPONENT_CHART_             *)
(* MORPHISM_BASE_PLACES: a morphism of charts over the identity of k); its   *)
(* text is read with num on top, then real, then int, and the interface and  *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_cover_one_corr_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_one_push.ml";;
type_invention_error := true;;

let mg_cover_one_corr_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* THE REDUCTIONS OF A PULL BACK AND OF A PUSH FORWARD.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The reduction of the pull back of a divisor is the pull back, along the   *)
(* residue map, of its reduction.                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_PULLBACK_REDUCTION = prove
 (`!k l (l':D ring) (h:A->B) h' v abv (fb:C ring) s (fb':E ring) s'
    w r dom pm w' r' dom' pm' al ph.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     curve_one_component_covering (k,l') h' (v,abv) (fb',s') (w',r')
       (dom',pm') /\
     finite_extension (l,l') al /\
     (!c. c IN ring_carrier k ==> al(h c) = h' c) /\
     finite_extension (fb,fb') ph /\
     component_chart_morphism (l,fb) (w,r) (dom,pm) (w',r') (dom',pm')
       (al,ph)
     ==> !d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P})
             ==> curve_chart_reduction (dom',pm')
                   (curve_divisor_pullback (k,l,l') h al d) =
                 curve_divisor_pullback
                   (subfield_generated fb (IMAGE s v),fb,fb') I ph
                   (curve_chart_reduction (dom,pm) d)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp fe sl fp mor" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE) THEN
  USE_THEN "cov" (ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS) THEN
  USE_THEN "cov" (ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_DISCS) THEN
  USE_THEN "covp" (ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `l':D ring`; `h':A->D`; `fb':E ring`;
    `s':A->E`; `w':D->bool`; `r':D->E`; `dom':(D->bool)->bool`;
    `pm':(D->bool)->(E->bool)`; `al:B->D`; `ph:C->E`]
   COMPONENT_CHART_MORPHISM_BASE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `{}:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `l':D ring`; `h':A->D`; `fb':E ring`;
    `s':A->E`; `w':D->bool`; `r':D->E`; `dom':(D->bool)->bool`;
    `{}:(E->bool)->bool`; `pm':(D->bool)->(E->bool)`; `al:B->D`;
    `ph:C->E`] COMPONENT_CHART_MORPHISM_PULLBACK) THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of the push forward of a divisor of the upper field is the  *)
(* push forward, along the residue map, of its reduction.                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_PUSHFORWARD_REDUCTION = prove
 (`!k l (l':D ring) (h:A->B) h' v abv (fb:C ring) s (fb':E ring) s'
    w r dom pm w' r' dom' pm' be ps.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     curve_one_component_covering (k,l') h' (v,abv) (fb',s') (w',r')
       (dom',pm') /\
     finite_extension (l,l') be /\
     (!c. c IN ring_carrier k ==> be(h c) = h' c) /\
     finite_extension (fb,fb') ps /\
     component_chart_morphism (l,fb) (w,r) (dom,pm) (w',r') (dom',pm')
       (be,ps)
     ==> !d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l') h' P})
             ==> curve_chart_reduction (dom,pm)
                   (curve_divisor_pushforward (l,l') be d) =
                 curve_divisor_pushforward (fb,fb') ps
                   (curve_chart_reduction (dom',pm') d)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov covp fe sl fp mor" THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 0 (CONJUNCTS
    (MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th)))) THEN
  USE_THEN "covp" (fun th ->
    LABEL_TAC "plp" (MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th) THEN
    LABEL_TAC "pmp" (el 4 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP
      (MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS th))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `l':D ring`; `h':A->D`; `fb':E ring`;
    `s':A->E`; `w':D->bool`; `r':D->E`; `dom':(D->bool)->bool`;
    `pm':(D->bool)->(E->bool)`; `be:B->D`; `ps:C->E`]
   COMPONENT_CHART_MORPHISM_BASE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC FREE_ABELIAN_GROUP_INDUCT THEN
  REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_LINEAR; CURVE_CHART_REDUCTION_0;
              CURVE_CHART_REDUCTION_SUB] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `P:D->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_place (subfield_generated fb' (IMAGE (s':A->E) v),fb') I
      ((pm':(D->bool)->(E->bool)) P) /\ P IN dom'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "pmp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `l':D ring`; `fb':E ring`; `w':D->bool`;
    `r':D->E`; `dom':(D->bool)->bool`; `pm':(D->bool)->(E->bool)`;
    `be:B->D`; `ps:C->E`; `P:D->bool`]
   COMPONENT_CHART_MORPHISM_PUSHFORWARD_PLACE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* A CORRESPONDENCE: PULL BACK ALONG al, PUSH FORWARD ALONG be.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* On divisors: the reduction of the image of a divisor is the image of its  *)
(* reduction under the correspondence of the residue curve.                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_CORRESPONDENCE_REDUCTION = prove
 (`!k l (l':D ring) (h:A->B) h' v abv (fb:C ring) s (fb':E ring) s'
    w r dom pm w' r' dom' pm' al be ph ps.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     curve_one_component_covering (k,l') h' (v,abv) (fb',s') (w',r')
       (dom',pm') /\
     finite_extension (l,l') al /\ finite_extension (l,l') be /\
     (!c. c IN ring_carrier k ==> al(h c) = h' c) /\
     (!c. c IN ring_carrier k ==> be(h c) = h' c) /\
     finite_extension (fb,fb') ph /\ finite_extension (fb,fb') ps /\
     component_chart_morphism (l,fb) (w,r) (dom,pm) (w',r') (dom',pm')
       (al,ph) /\
     component_chart_morphism (l,fb) (w,r) (dom,pm) (w',r') (dom',pm')
       (be,ps)
     ==> !d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P})
             ==> curve_chart_reduction (dom,pm)
                   (curve_divisor_pushforward (l,l') be
                     (curve_divisor_pullback (k,l,l') h al d)) =
                 curve_divisor_pushforward (fb,fb') ps
                   (curve_divisor_pullback
                     (subfield_generated fb (IMAGE s v),fb,fb') I ph
                     (curve_chart_reduction (dom,pm) d))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov covp fea feb sla slb fph fps mora morb" THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL CURVE_CHART_PULLBACK_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPEC_ALL CURVE_CHART_PUSHFORWARD_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 0 (CONJUNCTS
    (MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(al:B->D) o (h:A->B)`; `h':A->D`]
    CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[o_THM];
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`;
                 `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE SPECIALIZATION COMMUTES WITH THE CORRESPONDENCE: for a class y of     *)
(* Pic0 of l the specialization of the image of y is the image, under the    *)
(* correspondence of Pic0 of the residue curve, of the specialization of y.  *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_CORRESPONDENCE_SP = prove
 (`!k l (l':D ring) (h:A->B) h' v abv (fb:C ring) s (fb':E ring) s'
    w r dom pm w' r' dom' pm' al be ph ps.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     curve_one_component_covering (k,l') h' (v,abv) (fb',s') (w',r')
       (dom',pm') /\
     finite_extension (l,l') al /\ finite_extension (l,l') be /\
     (!c. c IN ring_carrier k ==> al(h c) = h' c) /\
     (!c. c IN ring_carrier k ==> be(h c) = h' c) /\
     finite_extension (fb,fb') ph /\ finite_extension (fb,fb') ps /\
     component_chart_morphism (l,fb) (w,r) (dom,pm) (w',r') (dom',pm')
       (al,ph) /\
     component_chart_morphism (l,fb) (w,r) (dom,pm) (w',r') (dom',pm')
       (be,ps) /\
     curve_fundamental_identity (k,l,l') h al /\
     curve_pushforward_principal (k,l,l') h be /\
     curve_fundamental_identity
       (subfield_generated fb (IMAGE s v),fb,fb') I ph /\
     curve_pushforward_principal
       (subfield_generated fb (IMAGE s v),fb,fb') I ps
     ==> !y. y IN group_carrier(curve_pic0 (k,l) h)
             ==> curve_chart_sp (dom,pm)
                  (right_coset
                    (free_abelian_group {P | curve_place (k,l) h P})
                    (curve_principal_divisors (k,l) h INTER
                     {c | curve_divisor_degree (k,l) h c = &0})
                    (curve_divisor_pushforward (l,l') be
                      (curve_divisor_pullback (k,l,l') h al
                        (@d. d IN y)))) =
                 right_coset
                  (free_abelian_group
                    {z | curve_place
                          (subfield_generated fb (IMAGE s v),fb) I z})
                  (curve_principal_divisors
                    (subfield_generated fb (IMAGE s v),fb) I INTER
                   {c | curve_divisor_degree
                         (subfield_generated fb (IMAGE s v),fb) I c = &0})
                  (curve_divisor_pushforward (fb,fb') ps
                    (curve_divisor_pullback
                      (subfield_generated fb (IMAGE s v),fb,fb') I ph
                      (@d. d IN curve_chart_sp (dom,pm) y)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov covp fea feb sla slb fph fps mora morb fi pp fir ppr" THEN
  MP_TAC(SPEC_ALL CURVE_CHART_CORRESPONDENCE_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "red") THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 0 (CONJUNCTS
    (MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE th)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `l':D ring`; `h':A->D`; `fb':E ring`;
    `s':A->E`; `w':D->bool`; `r':D->E`; `dom':(D->bool)->bool`;
    `pm':(D->bool)->(E->bool)`; `al:B->D`; `ph:C->E`]
   COMPONENT_CHART_MORPHISM_BASE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `l':D ring`; `h':A->D`; `fb':E ring`;
    `s':A->E`; `w':D->bool`; `r':D->E`; `dom':(D->bool)->bool`;
    `pm':(D->bool)->(E->bool)`; `be:B->D`; `ps:C->E`]
   COMPONENT_CHART_MORPHISM_BASE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* the correspondence on the classes of l *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `al:B->D`;
                 `be:B->D`] CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL
   [USE_THEN "fi" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] th]) THEN
    USE_THEN "pp" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_pushforward_principal] th]) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    DISCH_THEN(LABEL_TAC "cl" o CONJUNCT2)] THEN
  (* the correspondence on the classes of the residue curve *)
  SUBGOAL_THEN
   `!c. c IN ring_carrier (subfield_generated fb (IMAGE (s:A->C) v))
        ==> (ps:C->E) (I c) = ph (I c)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_IMAGE; I_THM] THEN X_GEN_TAC `c:C` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `fb':E ring`; `I:C->C`; `ph:C->E`; `ps:C->E`]
    CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL
   [USE_THEN "fir" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_fundamental_identity] th]) THEN
    USE_THEN "ppr" (fun th ->
      REWRITE_TAC[REWRITE_RULE[curve_pushforward_principal] th]) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    DISCH_THEN(LABEL_TAC "clr" o CONJUNCT2)] THEN
  (* a class is the class of a divisor of degree 0 *)
  X_GEN_TAC `y:(B->bool)frag->bool` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_PIC0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  ASM_INSTANCES_TAC ["cl",SPEC `d:(B->bool)frag`] [] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "cov" (fun th -> REWRITE_TAC[MATCH_MP CURVE_CHART_SP th]) THEN
  (* the reduction of d is a divisor of degree 0 of the residue curve *)
  USE_THEN "cov" (fun th -> MP_TAC(MATCH_MP CURVE_CHART_REDUCTION_DIVISOR
   (CONJ th (ASSUME
     `(d:(B->bool)frag) IN
      group_carrier
       (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_INSTANCES_TAC
   ["clr",SPEC
     `curve_chart_reduction
       ((dom:(B->bool)->bool),(pm:(B->bool)->(C->bool))) d`] [] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  USE_THEN "red" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := mg_cover_one_corr_saved_interface;;
type_invention_error := mg_cover_one_corr_saved_tie;;
