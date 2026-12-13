(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: LEMMAS FOR THE TRANSPORT OF *)
(* THE GLUING DATA UNDER A CORRESPONDENCE AS A MAP OF THE GLUED PIC0.        *)
(*                                                                           *)
(* General lemmas: CURVE_HAS_VALUE_FORMS, CURVE_HAS_VALUE_RESTRICT.          *)
(*                                                                           *)
(* The file needs FLT/mg_cover_corr_units.ml; its text is read with num      *)
(* on top, then real, then int, and the interface and type_invention_error   *)
(* are restored at the end.                                                  *)
(* ========================================================================= *)

let mg_cover_corr_transport_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_corr_units.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
type_invention_error := true;;

let mg_cover_corr_transport_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Two forms of "the function f has the value c at the place w": that of     *)
(* curve_glued_principal and that of CURVE_HAS_VALUE_NORM_FIBRE.             *)
(* ------------------------------------------------------------------------- *)

let CURVE_HAS_VALUE_FORMS = prove
 (`!k l (h:A->B) w f c.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        f IN ring_carrier l /\ c IN ring_carrier k
        ==> (f IN w /\
             (h c = f \/ ~(ring_inv l (ring_sub l (h c) f) IN w)) <=>
             f = h c \/ &0 < curve_ord l w (ring_sub l f (h c)))`,
  let lemma = prove
   (`!(r:B ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_sub r x y = ring_neg r (ring_sub r y x)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`; `c:A`]
    cgp_near_one) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) c`; `f:B`] lemma) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_sub l f ((h:A->B) c)`] CURVE_ORD_NEG) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ARITH `&1 <= (x:int) <=> &0 < x`] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The value of the image of a function under an embedding j at a place w    *)
(* over a place of the lower field: if f has the value c at the restriction  *)
(* of w, then j f has at w the value c, the constants being carried up by    *)
(* any embedding j2 that agrees with j on them.                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_HAS_VALUE_RESTRICT = prove
 (`!k l l' (h:A->B) (j:B->D) (j2:B->D) w f c.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        curve_place (k,l) h {z | z IN ring_carrier l /\ j z IN w} /\
        curve_place (k,l') (j o h) w /\
        (!a. a IN ring_carrier k ==> j (h a) = j2 (h a)) /\
        f IN ring_carrier l /\ c IN ring_carrier k /\
        (f = h c \/
         &0 < curve_ord l {z | z IN ring_carrier l /\ j z IN w}
                        (ring_sub l f (h c)))
        ==> j f = (j2 o h) c \/
            &0 < curve_ord l' w (ring_sub l' (j f) ((j2 o h) c))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe fj pr pw ag fc ck hv" THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->D)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `((j2:B->D) o (h:A->B)) c = (j:B->D) (h c)` SUBST1_TAC THENL
   [REWRITE_TAC[o_THM] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "ag" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "hv" DISJ_CASES_TAC THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[]; DISJ2_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`] RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:B`; `(h:A->B) c`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `j:B->D`;
                 `{z | z IN ring_carrier l /\ (j:B->D) z IN w}`; `w:D->bool`;
                 `ring_sub l f ((h:A->B) c)`] CURVE_ORD_RESTRICT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `j:B->D`;
                 `{z | z IN ring_carrier l /\ (j:B->D) z IN w}`; `w:D->bool`]
    CURVE_RAMIFICATION_INDEX_POS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC INT_LT_MUL THEN ASM_REWRITE_TAC[INT_OF_NUM_LT]);;


(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_corr_transport_saved_interface;;
type_invention_error := mg_cover_corr_transport_saved_tie;;
