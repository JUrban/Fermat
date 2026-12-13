(* ========================================================================= *)
(* The diamond automorphisms of X_H(M) form a group.                         *)
(*                                                                           *)
(* The diamond automorphism <d> of the function field of X_H(M) over a field *)
(* k depends only on d modulo M (DIAMOND_AUT_H_BAR_CONG: the defining        *)
(* property does), <1> is the identity (DIAMOND_AUT_H_BAR_ONE: it is an      *)
(* idempotent bijection, by the multiplicativity <d d'> = <d> <d'>), and so  *)
(* every <d> has a diamond automorphism <d'> as its inverse, d d' = 1 mod M  *)
(* (DIAMOND_AUT_H_BAR_INVERSE).                                              *)
(* ========================================================================= *)

let mg_red_diainv_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ops_diamond.ml";;
type_invention_error := true;;

let mg_red_diainv_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

let DIAMOND_AUT_H_BAR_CONG = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) d e.
        (d == e) (mod M) ==> diamond_aut_h_bar (k:B ring) (h:real->B) M
            (H:int->bool) d = diamond_aut_h_bar (k:B ring) (h:real->B) M
            (H:int->bool) e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(coprime(d,M) <=> coprime(e:num,M)) /\
    (!a:int. (a == &d) (mod &M) <=> (a == &e) (mod &M))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [POP_ASSUM MP_TAC THEN
      MESON_TAC[NUMBER_RULE
        `!d e m:num. (d == e) (mod m) /\ coprime(d,m) ==> coprime(e,m)`;
       NUMBER_RULE `!d e m:num. (d == e) (mod m) ==> (e == d) (mod m)`];
      POP_ASSUM(MP_TAC o REWRITE_RULE[num_congruent]) THEN
      MESON_TAC[INTEGER_RULE
        `!a d e m:int. (d == e) (mod m) /\ (a == d) (mod m)
                       ==> (a == e) (mod m)`;
       INTEGER_RULE `!d e m:int. (d == e) (mod m) ==> (e == d) (mod m)`]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[diamond_aut_h_bar; is_diamond_aut_h_bar]);;

let DIAMOND_AUT_H_BAR_ONE = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool).
        field k /\ ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
        zmod_unit_subgroup M {n | &n IN H}
        ==> diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) 1 = I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(1,M)` ASSUME_TAC THENL
   [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `1`]
    EXISTS_IS_DIAMOND_AUT_H_BAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP PERMUTES_INJECTIVE) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `1`; `1`]
    DIAMOND_AUT_H_BAR_MUL) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC
        `x:((1->num)->B)#((1->num)->B)->bool` THEN
    MP_TAC(AP_THM th `x:((1->num)->B)#((1->num)->B)->bool`)) THEN
  ASM_REWRITE_TAC[o_THM; I_THM] THEN MESON_TAC[]);;

let DIAMOND_AUT_H_BAR_INVERSE = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) d.
        field k /\ ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
        zmod_unit_subgroup M {n | &n IN H} /\ coprime(d,M)
        ==> ?d'. coprime(d',M) /\
                 diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) d o
                     diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool)
                     d' = I /\
                 diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) d' o
                     diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) d
                     = I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`; `1`; `M:num`] CONG_SOLVE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `d':num`) THEN EXISTS_TAC `d':num` THEN
  SUBGOAL_THEN `coprime(d':num,M)` ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`;
                 `d:num`; `d':num`] DIAMOND_AUT_H_BAR_MUL) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`;
                 `d':num`; `d:num`] DIAMOND_AUT_H_BAR_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`]
    DIAMOND_AUT_H_BAR_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONJ_TAC THEN MATCH_MP_TAC DIAMOND_AUT_H_BAR_CONG THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[]);;

the_interface := mg_red_diainv_saved_interface;;
type_invention_error := mg_red_diainv_saved_tie;;
