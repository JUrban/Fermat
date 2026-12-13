(* ========================================================================= *)
(* Curves: a function that is, at every place, a unit times an n-th power    *)
(* has a divisor d of degree 0 with n d = its divisor.                       *)
(*                                                                           *)
(* CURVE_ORD_UNIT_POW_MULTIPLE: ord_w (e z^n) = n ord_w z for a unit e of    *)
(* the place w.                                                              *)
(* CURVE_DIVISOR_NTH_PART: if n divides ord_w x at every place w, the        *)
(* divisor dx of x is n d for the divisor d with d(w) = dx(w) div n (it has  *)
(* finite support inside that of dx), and n deg d = deg dx = 0.              *)
(* CURVE_DIVISOR_OF_LOCAL_POWERS: the two together.                          *)
(*                                                                           *)
(* The file needs FLT/mg_g6_dict_level.ml (for the curve library).           *)
(* ========================================================================= *)

let mg_g6_dict_divisor_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_dict_level.ml";;
type_invention_error := mg_g6_dict_divisor_saved_tie;;

let mg_g6_dict_divisor_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. The order of a unit times a power.                             *)
(* ========================================================================= *)

let CURVE_ORD_UNIT_POW_MULTIPLE = prove
 (`!k l (h:A->B) w e z n.
        curve_place (k,l) h w /\ z IN ring_carrier l /\ ~(z = ring_0 l) /\
        e IN w /\ ~(e = ring_0 l) /\ ring_inv l e IN w
        ==> curve_ord l w (ring_mul l e (ring_pow l z n)) =
            &n * curve_ord l w z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(e:B) IN ring_carrier l` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `e:B`;
    `ring_pow l (z:B) n`] CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `z:B`; `n:num`]
    CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `e:B`]
    CURVE_PLACE_UNIT_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ADD_LID]);;

(* ========================================================================= *)
(* Section 2. The n-th part of a divisor.                                    *)
(* ========================================================================= *)

let CURVE_DIVISOR_NTH_PART = prove
 (`!k l (h:A->B) x n.
        curve_has_principal_divisors (k,l) h /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\ ~(n = 0) /\
        (!w. curve_place (k,l) h w ==> ?m. curve_ord l w x = &n * m)
        ==> ?d. d IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
                (!w. curve_place (k,l) h w
                     ==> &n * dest_frag d w = curve_ord l w x) /\
                curve_divisor_degree (k,l) h d = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "div"))))) THEN
  REWRITE_TAC[curve_has_principal_divisors] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `dx:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "sup") (CONJUNCTS_THEN2 (LABEL_TAC "ord")
     (LABEL_TAC "deg")))) THEN
  ABBREV_TAC
   `d = mk_frag (\w:B->bool. dest_frag (dx:(B->bool)frag) w div &n)` THEN
  SUBGOAL_THEN
   `dest_frag (d:(B->bool)frag) =
    \w. dest_frag (dx:(B->bool)frag) w div &n`
  (LABEL_TAC "dv") THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support (dx:(B->bool)frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
    X_GEN_TAC `w:B->bool` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_DIV_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:B->bool. dest_frag (dx:(B->bool)frag) w =
                &n * dest_frag (d:(B->bool)frag) w`
  (LABEL_TAC "mul") THENL
   [X_GEN_TAC `w:B->bool` THEN
    USE_THEN "dv" (fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THENL
     [USE_THEN "ord" (fun th ->
        FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
      USE_THEN "div" (fun th ->
        FIRST_ASSUM(X_CHOOSE_THEN `m:int` SUBST1_TAC o MATCH_MP th)) THEN
      ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ];
      SUBGOAL_THEN `dest_frag (dx:(B->bool)frag) w = &0` SUBST1_TAC THENL
       [USE_THEN "sup" MP_TAC THEN
        REWRITE_TAC[SUBSET; frag_support; IN_ELIM_THM] THEN
        ASM_MESON_TAC[];
        REWRITE_TAC[INT_DIV_ZERO; INT_MUL_RZERO]]];
    ALL_TAC] THEN
  REMOVE_THEN "dv" (K ALL_TAC) THEN
  EXISTS_TAC `d:(B->bool)frag` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `frag_support (dx:(B->bool)frag)` THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "sup" ACCEPT_TAC] THEN
    REWRITE_TAC[SUBSET; frag_support; IN_ELIM_THM] THEN
    X_GEN_TAC `w:B->bool` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    USE_THEN "mul" (fun th ->
      REWRITE_TAC[th; INT_ENTIRE; INT_OF_NUM_EQ]) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    USE_THEN "mul" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "ord" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `&n:int`; `d:(B->bool)frag`]
      CURVE_DIVISOR_DEGREE_CMUL) THEN
    SUBGOAL_THEN `frag_cmul (&n) (d:(B->bool)frag) = dx` SUBST1_TAC THENL
     [REWRITE_TAC[FRAG_EQ; DEST_FRAG_CMUL; FUN_EQ_THM] THEN
      USE_THEN "mul" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "deg" SUBST1_TAC THEN DISCH_THEN(MP_TAC o SYM) THEN
    REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ] THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Section 3. Locally a unit times an n-th power.                            *)
(* ========================================================================= *)

let CURVE_DIVISOR_OF_LOCAL_POWERS = prove
 (`!k l (h:A->B) x n.
        curve_has_principal_divisors (k,l) h /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\ ~(n = 0) /\
        (!w. curve_place (k,l) h w
             ==> ?z e. z IN ring_carrier l /\ e IN w /\ ~(e = ring_0 l) /\
                       ring_inv l e IN w /\
                       x = ring_mul l e (ring_pow l z n))
        ==> ?d. d IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
                (!w. curve_place (k,l) h w
                     ==> &n * dest_frag d w = curve_ord l w x) /\
                curve_divisor_degree (k,l) h d = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_DIVISOR_NTH_PART THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `e:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "X"))))))) THEN
  EXISTS_TAC `curve_ord l (w:B->bool) (z:B)` THEN
  USE_THEN "X" SUBST1_TAC THEN
  MATCH_MP_TAC CURVE_ORD_UNIT_POW_MULTIPLE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `~(x:B = ring_0 l)` THEN USE_THEN "X" SUBST1_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(e:B) IN ring_carrier l` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_ZERO; RING_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_dict_divisor_saved_interface;;
type_invention_error := mg_g6_dict_divisor_saved_tie;;
