(* ========================================================================= *)
(* A lemma on integer powers of the negative of a complex number that the    *)
(* proofs of this repository use beside Multivariate/complex_algebra.ml.     *)
(* ========================================================================= *)

needs "Multivariate/complex_algebra.ml";;

let COMPLEX_ZPOW_NEG_ARG = prove
 (`!z n. complex_zpow (--z) n =
         complex_zpow (--Cx(&1)) n * complex_zpow z n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_ZPOW_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;
