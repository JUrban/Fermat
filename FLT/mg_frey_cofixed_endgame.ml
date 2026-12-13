(* ========================================================================= *)
(* The cases at p for the triple of sizes of the quotient of a Frey curve.   *)
(*                                                                           *)
(* FREY_TRIPLE_ENDGAME: for a solution (a,b,c,p) as in frey_package, p >= 7, *)
(* there are no pairwise coprime integers Ya, Yb, Yc with Ya + Yb + Yc = 0   *)
(* whose absolute values are abs a^(p^2), abs b^(p^2) / 2^(4p-4),            *)
(* abs c^(p^2) up to powers of p, when a prime p dividing one of a, b, c     *)
(* divides neither of the two other sizes (the labelling at p). With the     *)
(* labelling, two of the three sizes have no factor p                        *)
(* (INT_PRIME_POWER_CANCEL_ABS, _ABS_2), and the end-game lemma of the slot  *)
(* of the third applies (FREY_ENDGAME_D_A, FREY_ENDGAME_D_B,                 *)
(* FREY_ENDGAME_D_C).                                                        *)
(*                                                                           *)
(* No new constant.                                                          *)
(* ========================================================================= *)

let mg_frey_cofixed_endgame_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Elliptic/freypkg.ml";;
type_invention_error := false;;
needs "FLT/mg_frey_cofixed_int.ml";;
type_invention_error := false;;
needs "FLT/mg_frey_endgame_d.ml";;

let mg_frey_cofixed_endgame_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The cases at p: with the labelling at p, two of the three sizes have no   *)
(* factor p, and the end-game lemma of the slot of the third applies.        *)
(* ------------------------------------------------------------------------- *)

let FREY_TRIPLE_ENDGAME = prove
 (`!a b c p (Ya:int) (Yb:int) (Yc:int).
        frey_package (a,b,c,p) /\ 7 <= p /\
        Ya + Yb + Yc = &0 /\
        coprime(Ya,Yb) /\ coprime(Yb,Yc) /\ coprime(Yc,Ya) /\
        (?i u. abs Ya * &p pow i = abs a pow (p EXP 2) * &p pow u) /\
        (?i u. &2 pow (4 * p - 4) * abs Yb * &p pow i =
               abs b pow (p EXP 2) * &p pow u) /\
        (?i u. abs Yc * &p pow i = abs c pow (p EXP 2) * &p pow u) /\
        ((&p:int) divides a ==> ~(&p divides Yb) /\ ~(&p divides Yc)) /\
        ((&p:int) divides b ==> ~(&p divides Ya) /\ ~(&p divides Yc)) /\
        ((&p:int) divides c ==> ~(&p divides Ya) /\ ~(&p divides Yb))
        ==> F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[frey_package] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 2)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `7 <= p` THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `!da db dc ya yb yc exa exb exc.
        (~(da /\ db) /\ ~(da /\ dc) /\ ~(db /\ dc)) /\
        ~(ya /\ yb) /\ ~(yb /\ yc) /\ ~(yc /\ ya) /\
        (da ==> ~yb /\ ~yc) /\ (db ==> ~ya /\ ~yc) /\ (dc ==> ~ya /\ ~yb) /\
        (~ya /\ ~da ==> exa) /\ (~yb /\ ~db ==> exb) /\
        (~yc /\ ~dc ==> exc) /\
        ~(exb /\ exc) /\ ~(exa /\ exc) /\ ~(exa /\ exb)
        ==> F`) THEN
  MAP_EVERY EXISTS_TAC
   [`(&p:int) divides a`; `(&p:int) divides b`; `(&p:int) divides c`;
    `(&p:int) divides Ya`; `(&p:int) divides Yb`; `(&p:int) divides Yc`;
    `abs(Ya:int) = abs a pow (p EXP 2)`;
    `&2 pow (4 * p - 4) * abs(Yb:int) = abs b pow (p EXP 2)`;
    `abs(Yc:int) = abs c pow (p EXP 2)`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`; `p:num`]
      INT_PRIME_DIVIDES_FERMAT_TRIPLE) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`; `p:num`]
      INT_PRIME_DIVIDES_FERMAT_TRIPLE) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`; `p:num`]
      INT_PRIME_DIVIDES_FERMAT_TRIPLE) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MATCH_MP_TAC INT_PRIME_NOT_DIVIDES_COPRIME THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC INT_PRIME_NOT_DIVIDES_COPRIME THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC INT_PRIME_NOT_DIVIDES_COPRIME THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    STRIP_TAC THEN MATCH_MP_TAC INT_PRIME_POWER_CANCEL_ABS THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN MATCH_MP_TAC INT_PRIME_POWER_CANCEL_ABS_2 THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN MATCH_MP_TAC INT_PRIME_POWER_CANCEL_ABS THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`; `Ya:int`; `Yb:int`;
                  `Yc:int`] FREY_ENDGAME_D_A) THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`; `Ya:int`; `Yb:int`;
                  `Yc:int`] FREY_ENDGAME_D_B) THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `a:int`; `b:int`; `c:int`; `Ya:int`; `Yb:int`;
                  `Yc:int`] FREY_ENDGAME_D_C) THEN ASM_REWRITE_TAC[]]);;

the_interface := mg_frey_cofixed_endgame_saved_interface;;
type_invention_error := mg_frey_cofixed_endgame_saved_tie;;
