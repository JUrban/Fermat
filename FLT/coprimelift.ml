(* ========================================================================= *)
(* Lifting a pair of integers that is coprime modulo n to a coprime pair.    *)
(* If x c + y d + z n = 1 for some integers x, y, z then there are integers  *)
(* c' == c and d' == d (mod n) with coprime(c',d')                           *)
(* (INT_EXISTS_COPRIME_CONG_PAIR). Proof: for c != 0 shift d by a multiple   *)
(* of n (INT_COPRIME_ADD_MUL_EXISTS of Library/sl2z.ml); for c = 0 take the  *)
(* pair (n,d).                                                               *)
(* ========================================================================= *)

needs "Library/sl2z.ml";;

(* ------------------------------------------------------------------------- *)
(* A unimodular triple (c,d,n) lifts to a coprime pair (c',d') with          *)
(* c' == c and d' == d modulo n.                                             *)
(* ------------------------------------------------------------------------- *)

let INT_EXISTS_COPRIME_CONG_PAIR = prove
 (`!n c d:int.
     (?x y z. x * c + y * d + z * n = &1)
     ==> ?c' d'. (c' == c) (mod n) /\ (d' == d) (mod n) /\ coprime(c',d')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
    (X_CHOOSE_TAC `z:int`))) THEN
  ASM_CASES_TAC `c:int = &0` THENL
   [MAP_EVERY EXISTS_TAC [`n:int`; `d:int`] THEN
    UNDISCH_TAC `(x:int) * c + (y:int) * d + (z:int) * n = &1` THEN
    ASM_REWRITE_TAC[] THEN INTEGER_TAC;
    MP_TAC(ISPECL [`c:int`; `d:int`; `n:int`] INT_COPRIME_ADD_MUL_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(x:int) * c + (y:int) * d + (z:int) * n = &1` THEN
      INTEGER_TAC;
      DISCH_THEN(X_CHOOSE_TAC `t:int`) THEN
      MAP_EVERY EXISTS_TAC [`c:int`; `d + (t:int) * n`] THEN
      ASM_REWRITE_TAC[] THEN INTEGER_TAC]]);;
