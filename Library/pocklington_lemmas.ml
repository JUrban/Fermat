(* ========================================================================= *)
(* Lemmas on multiplicative orders and on powers modulo a prime that the     *)
(* proofs of this repository use beside Library/pocklington.ml.              *)
(* ========================================================================= *)

needs "Library/pocklington.ml";;

let ORDER_EXP_DIVIDES_COFACTOR = prove
 (`!n a e f. order n a divides e * f ==> order n (a EXP f) divides e`,
  REWRITE_TAC[ORDER_EXP_DIVIDES]);;

let INT_PRIME_NOT_DIVIDES_POW_PRED_ADD_1 = prove
 (`!p (c:int). prime p /\ ~(p = 2) ==> ~(&p divides c pow (p - 1) + &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `3 <= p /\ ODD p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC;
      ASM_MESON_TAC[PRIME_ODD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:int) pow (p - 1) = &(num_of_int(abs c) EXP (p - 1))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `?q. p - 1 = 2 * q` (X_CHOOSE_THEN `q:num` SUBST1_TAC) THENL
     [UNDISCH_TAC `ODD p` THEN REWRITE_TAC[ODD_EXISTS] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
      EXISTS_TAC `m:num` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    REWRITE_TAC[GSYM INT_POW_POW; INT_POW2_ABS];
    ALL_TAC] THEN
  SPEC_TAC(`num_of_int(abs c)`,`m:num`) THEN GEN_TAC THEN
  REWRITE_TAC[INT_OF_NUM_ADD; GSYM num_divides] THEN
  ASM_CASES_TAC `(p:num) divides m` THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(p:num) divides 1` MP_TAC THENL
     [MATCH_MP_TAC DIVIDES_ADD_REVR THEN EXISTS_TAC `m EXP (p - 1)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_REXP THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `3 <= p` THEN ARITH_TAC;
      REWRITE_TAC[DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `p:num`] FERMAT_LITTLE_PRIME) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM]; ALL_TAC] THEN
  SPEC_TAC(`m EXP (p - 1)`,`a:num`) THEN GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(p:num) divides 2` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(a == 1) (mod p)`; `(p:num) divides a + 1`] THEN
    CONV_TAC NUMBER_RULE;
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    MAP_EVERY UNDISCH_TAC [`3 <= p`] THEN ARITH_TAC]);;
