(* ========================================================================= *)
(* Lemmas on the prime factors of a number and on coprimality that the       *)
(* proofs of this repository use beside Library/prime.ml.                    *)
(* ========================================================================= *)

needs "Library/prime.ml";;

let FINITE_PRIME_FACTORS = prove
 (`!n. ~(n = 0) ==> FINITE {p | prime p /\ p divides n}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{p:num | p divides n}` THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
  SET_TAC[]);;

let COPRIME_DIV_NONZERO = prove
 (`!n q. coprime(q,n DIV q) ==> ~(q = 0)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `q = 0` THEN
  ASM_REWRITE_TAC[DIV_ZERO; COPRIME_0; ARITH_EQ]);;
