(* ========================================================================= *)
(* A congruence for the binomial coefficients of p - 1 modulo a prime p that *)
(* the proofs of this repository use beside Library/binomial.ml.             *)
(* ========================================================================= *)

needs "Library/binomial.ml";;

let INT_BINOM_PRIME_PRED_CONG = prove
 (`!p j. prime p /\ j < p
         ==> (&p:int) divides ((-- &1) pow j * &(binom(p - 1,j)) - &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `j:num`] INT_CONG_BINOM_PRIME_PRED) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(-- &1:int) pow j * (-- &1) pow j = &1` MP_TAC THENL
   [REWRITE_TAC[GSYM INT_POW_MUL] THEN
    REWRITE_TAC[INT_ARITH `-- &1 * -- &1:int = &1`; INT_POW_ONE];
    SPEC_TAC(`(-- &1:int) pow j`,`e:int`) THEN
    SPEC_TAC(`&(binom(p - 1,j)):int`,`b:int`) THEN
    INTEGER_TAC]);;
