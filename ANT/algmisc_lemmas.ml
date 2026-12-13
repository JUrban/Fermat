(* ========================================================================= *)
(* Lemmas on initial segments of the natural numbers and on powers of a real *)
(* number below one that the proofs of this repository use beside            *)
(* ANT/algmisc.ml.                                                           *)
(* ========================================================================= *)

needs "ANT/algmisc.ml";;

let NUMSEG_LT_SUC_INSERT = prove
 (`!n. {k:num | k < SUC n} = n INSERT {k | k < n}`,
  REWRITE_TAC[NUMSEG_CLAUSES_LT]);;

let REAL_POW_EQ_EXPONENT_LT1 = prove
 (`!x:real m n. &0 < x /\ x < &1 /\ x pow m = x pow n ==> m = n`,
  MESON_TAC[REAL_POW_INJ; REAL_LT_REFL]);;
