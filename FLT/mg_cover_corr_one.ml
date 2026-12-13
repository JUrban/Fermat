(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH ONE COMPONENT: COMPATIBLE INTEGERS GIVE A   *)
(* MORPHISM OF CHARTS.                                                       *)
(*                                                                           *)
(* Two function fields l and l' of one variable over an algebraically closed *)
(* valued field k, each with a covering of all its places by one component   *)
(* chart without nodes (curve_one_component_covering of FLT/                 *)
(* mg_cover_one.ml: good reduction), and a finite embedding al of l into l'  *)
(* over an automorphism tg of k that keeps the absolute value. The predicate *)
(* component_chart_morphism of FLT/mg_cover_corr_defs.ml asks that           *)
(*  - al maps the integers w of the lower chart into the integers w' of the  *)
(*    upper chart, and the upper residue of al f is the image of the residue *)
(*    of f under an embedding ph of the residue curves;                      *)
(*  - every place of l' restricts along al to a place of l, and the lower    *)
(*    reduction of the restriction is the restriction along ph of the upper  *)
(*    reduction.                                                             *)
(* Here the second clause is PROVED from the first (CURVE_ONE_COMPONENT_     *)
(* COVERING_CHART_MORPHISM) when ph is finite, al and ph satisfy the         *)
(* fundamental identity (sum of e f = n) and have the same degree, and the   *)
(* group of divisor classes of degree 0 of l is divisible (so it is when k   *)
(* has characteristic 0: CURVE_PIC0_DIVISIBLE of FLT/curveabelthm.ml).       *)
(* So an instance has to compare functions, not places. The equality of the  *)
(* degrees is needed: for the projective line with its standard chart and    *)
(* the map t |-> t^2 - p t^3, of degree 3 with the reduction t^2 of degree   *)
(* 2, the second clause fails at the place t = 1/p.                          *)
(*                                                                           *)
(* How the proof goes. This is the case without nodes of COMPONENT_CHART_    *)
(* RESTRICT_OF_INTEGERS of FLT/mg_cover_corr_charts.ml (the counting         *)
(* argument on the places with a given reduction). That theorem asks, for    *)
(* every place x of the lower residue curve, for a place of l that does not  *)
(* reduce to x: the residue curve has infinitely many places (CURVE_OVER_    *)
(* PLACES_INFINITE), so there is a place x2 other than x, and a place of l   *)
(* that reduces to x2 (COMPONENT_CHART_DISCS_LIFT).                          *)
(*                                                                           *)
(* The file needs FLT/mg_cover_corr_charts.ml and FLT/                       *)
(* mg_cover_one.ml; its text is read with num on top, then real, then int,   *)
(* and the interface and type_invention_error are restored at the end.       *)
(* ========================================================================= *)

let mg_cover_corr_one_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_corr_charts.ml";;
needs "FLT/mg_cover_one.ml";;
type_invention_error := true;;

let mg_cover_corr_one_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* THE THEOREM. Two coverings with one component over one valued field; al   *)
(* a finite embedding of the lower field into the upper field over an        *)
(* automorphism tg of the base that keeps the absolute value; ph a finite    *)
(* embedding of the residue curves. If the class group of degree 0 of the    *)
(* lower field is divisible, the integers of the charts and their residues   *)
(* are compatible, and al and ph satisfy the fundamental identity with one   *)
(* common degree, then (al,ph) is a morphism of the charts.                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_ONE_COMPONENT_COVERING_CHART_MORPHISM = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm
    (l':D ring) h' (fb':E ring) s' w' r' dom' pm' al ph tg.
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     curve_one_component_covering (k,l') h' (v,abv) (fb',s') (w',r')
       (dom',pm') /\
     (!n x. ~(n = 0) /\ x IN group_carrier(curve_pic0 (k,l) h)
            ==> ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                    group_pow (curve_pic0 (k,l) h) y n = x) /\
     finite_extension (l,l') al /\ ring_automorphism k tg /\
     (!c. c IN ring_carrier k ==> al(h c) = h'(tg c)) /\
     (!c. c IN ring_carrier k ==> abv(tg c) = abv c) /\
     finite_extension (fb,fb') ph /\
     (!f. f IN w ==> al f IN w' /\ r'(al f) = ph(r f)) /\
     curve_fundamental_identity (k,l,l') h al /\
     curve_fundamental_identity
       (subfield_generated fb (IMAGE s v),fb,fb') I ph /\
     extension_degree (fb,fb') ph = extension_degree (l,l') al
     ==> component_chart_morphism (l,fb) (w,r) (dom,pm) (w',r') (dom',pm')
           (al,ph)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov covp dv fal aut sl av fph mint fi fib deg" THEN
  REWRITE_TAC[component_chart_morphism] THEN
  CONJ_TAC THENL [USE_THEN "mint" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "covp" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE) THEN
  (* tg maps the unit ball onto itself and the base field onto itself *)
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `tg:A->A`]
    ABSOLUTE_VALUE_AUTOMORPHISM_UNIT_BALL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (tg:A->A) (ring_carrier k) = ring_carrier k`
  (LABEL_TAC "tgk") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM o
      GEN_REWRITE_RULE I [ring_automorphism]) THEN
    SIMP_TAC[ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((al:B->D) o (h:A->B)) (ring_carrier k) =
    IMAGE (h':A->D) (ring_carrier k)`
  ASSUME_TAC THENL
   [REMOVE_THEN "tgk" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x. x IN s ==> (f1:M->N) x = f2 x) ==> IMAGE f1 s = IMAGE f2 s`) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `l':D ring`;
                 `(al:B->D) o (h:A->B)`; `h':A->D`]
    CURVE_PLACE_CONG_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the constants and the places of the upper residue curve *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `{}:(B->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `l':D ring`; `h':A->D`; `fb':E ring`;
    `s':A->E`; `w':D->bool`; `r':D->E`; `{}:(D->bool)->bool`;
    `pm':(D->bool)->(E->bool)`; `al:B->D`; `ph:C->E`; `tg:A->A`]
   COMPONENT_CHART_MORPHISM_CONSTANTS) THEN
  ASM_REWRITE_TAC[component_chart_morphism; NOT_IN_EMPTY] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`fb:C ring`; `fb':E ring`; `s:A->C`; `s':A->E`;
                 `v:A->bool`; `ph:C->E`; `tg:A->A`]
    COMPONENT_CHART_MORPHISM_RESIDUE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the charts and the discs *)
  USE_THEN "cov" (ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS) THEN
  USE_THEN "covp" (ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_CHARTS) THEN
  USE_THEN "cov" (ASSUME_TAC o
    MATCH_MP CURVE_ONE_COMPONENT_COVERING_DISCS) THEN
  MATCH_MP_TAC COMPONENT_CHART_RESTRICT_OF_INTEGERS THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `h:A->B`; `v:A->bool`; `s:A->C`; `w:B->bool`;
    `r:B->C`; `{}:(C->bool)->bool`; `l':D ring`; `h':A->D`;
    `fb':E ring`; `s':A->E`; `w':D->bool`; `r':D->E`;
    `{}:(E->bool)->bool`] THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
  (* a place of l that does not reduce to x *)
  X_GEN_TAC `x:C->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`]
   CURVE_OVER_PLACES_INFINITE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "cov" (ACCEPT_TAC o CONJUNCT1 o
        MATCH_MP CURVE_ONE_COMPONENT_COVERING_RESIDUE_CURVE);
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `x:C->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`{y | curve_place
           (subfield_generated fb (IMAGE (s:A->C) v),fb) I y}`;
    `{x:C->bool}`] INFINITE_DIFF_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_SING] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INFINITE_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_DIFF; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:C->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `{}:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `x2:C->bool`]
   COMPONENT_CHART_DISCS_LIFT) THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `P2:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `P2:B->bool` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "cov" (fun th ->
    REWRITE_TAC[GSYM(MATCH_MP CURVE_ONE_COMPONENT_COVERING_PLACES th)]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_corr_one_saved_interface;;
type_invention_error := mg_cover_corr_one_saved_tie;;
