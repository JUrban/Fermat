(* ========================================================================= *)
(* A MORPHISM OF CHARTS OF COVERINGS WITH ONE COMPONENT IN CHARACTERISTIC 0. *)
(*                                                                           *)
(* For two coverings with one component of function fields over one valued   *)
(* field k (the good reduction of two curves), a finite embedding al of the  *)
(* function fields and a finite embedding ph of the residue curves that are  *)
(* compatible on the integers of the charts form a morphism of charts when   *)
(* the classes of degree 0 of the lower curve are divisible, both maps       *)
(* satisfy the fundamental identity, and the degrees agree (the theorem of   *)
(* FLT/mg_cover_corr_one.ml). In characteristic 0, for al over the           *)
(* identity of k and ph separable, the first two conditions hold:            *)
(*                                                                           *)
(*  CURVE_ONE_COMPONENT_COVERING_CHART_MORPHISM_CHAR0: al finite and fixing  *)
(*     the constants, ph finite and separable, compatible integers, equal    *)
(*     degrees ==> (al,ph) is a morphism of charts.                          *)
(*                                                                           *)
(* The text is priority-robust (numerals read as natural numbers); the       *)
(* interface and type_invention_error are restored at the end.               *)
(* ========================================================================= *)

let mg_cover_corr_one_char0_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_corr_one.ml";;
type_invention_error := false;;
needs "FLT/curveabelthm.ml";;
type_invention_error := true;;

let mg_cover_corr_one_char0_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Two coverings with one component over a valued field k of characteristic  *)
(* 0; al a finite embedding of the function fields that fixes the constants, *)
(* ph a finite separable embedding of the residue curves of the same degree, *)
(* compatible on the integers of the charts. Then (al,ph) is a morphism of   *)
(* charts: the place maps commute with the restrictions of places. (The      *)
(* theorem of FLT/mg_cover_corr_one.ml with the identity on k; the           *)
(* group of divisor classes of degree 0 is divisible in characteristic 0,    *)
(* and both fundamental identities hold by separability.)                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_ONE_COMPONENT_COVERING_CHART_MORPHISM_CHAR0 = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom pm
    (l':D ring) h' (fb':E ring) s' w' r' dom' pm' al ph.
     ring_char k = 0 /\
     curve_one_component_covering (k,l) h (v,abv) (fb,s) (w,r) (dom,pm) /\
     curve_one_component_covering (k,l') h' (v,abv) (fb',s') (w',r')
       (dom',pm') /\
     finite_extension (l,l') al /\
     (!c. c IN ring_carrier k ==> al(h c) = h' c) /\
     finite_extension (fb,fb') ph /\ separable_extension (fb,fb') ph /\
     (!f. f IN w ==> al f IN w' /\ r'(al f) = ph(r f)) /\
     extension_degree (fb,fb') ph = extension_degree (l,l') al
     ==> component_chart_morphism (l,fb) (w,r) (dom,pm) (w',r') (dom',pm')
           (al,ph)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ch0 cov cov' fal alc fph sph rg deg" THEN
  USE_THEN "cov" (MP_TAC o MATCH_MP CURVE_ONE_COMPONENT_COVERING_BASE) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "fe" (el 0 ths) THEN LABEL_TAC "ac0" (el 1 ths) THEN
    LABEL_TAC "co" (el 2 ths) THEN LABEL_TAC "fg" (el 3 ths)) THEN
  (* the classes of degree 0 of the lower field are divisible *)
  SUBGOAL_THEN
   `!n x. ~(n = 0) /\ x IN group_carrier(curve_pic0 (k,l) (h:A->B))
          ==> ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                  group_pow (curve_pic0 (k,l) h) y n = x`
  (LABEL_TAC "div") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PIC0_DIVISIBLE THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        FIELD_EXTENSION_CHAR0_PERFECT) THEN
      ASM_REWRITE_TAC[];
      MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]];
    ALL_TAC] THEN
  (* the two fundamental identities: both maps are separable *)
  SUBGOAL_THEN `curve_fundamental_identity (k,l,l') (h:A->B) (al:B->D)`
  (LABEL_TAC "fia") THENL
   [MATCH_MP_TAC CURVE_FUNDAMENTAL_IDENTITY_SEPARABLE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    USE_THEN "fe" (MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_fundamental_identity
     (subfield_generated fb (IMAGE (s:A->C) v),fb,fb') I (ph:C->E)`
  (LABEL_TAC "fip") THENL
   [MATCH_MP_TAC CURVE_FUNDAMENTAL_IDENTITY_SEPARABLE THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    USE_THEN "fph" (MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_ONE_COMPONENT_COVERING_CHART_MORPHISM THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `s:A->C`;
    `l':D ring`; `h':A->D`; `fb':E ring`; `s':A->E`; `I:A->A`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "cov" ACCEPT_TAC;
    USE_THEN "cov'" ACCEPT_TAC;
    USE_THEN "div" ACCEPT_TAC;
    USE_THEN "fal" ACCEPT_TAC;
    REWRITE_TAC[RING_AUTOMORPHISM_I];
    REWRITE_TAC[I_THM] THEN USE_THEN "alc" ACCEPT_TAC;
    REWRITE_TAC[I_THM];
    USE_THEN "fph" ACCEPT_TAC;
    USE_THEN "rg" ACCEPT_TAC;
    USE_THEN "fia" ACCEPT_TAC;
    USE_THEN "fip" ACCEPT_TAC;
    USE_THEN "deg" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_corr_one_char0_saved_interface;;
type_invention_error := mg_cover_corr_one_char0_saved_tie;;
