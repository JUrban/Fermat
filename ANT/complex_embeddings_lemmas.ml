(* ========================================================================= *)
(* Lemmas on the ring of algebraic integers in the complex numbers that the  *)
(* proofs of this repository use beside ANT/complex_embeddings.ml.           *)
(* ========================================================================= *)

needs "ANT/complex_embeddings.ml";;

let RING_OF_INTEGERS_COMPLEX_INT = prove
 (`!n. Cx(real_of_int n) IN ring_carrier(ring_of_integers complex_ring)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `n:int`] RING_OF_INT_IN_RING_OF_INTEGERS) THEN
  REWRITE_TAC[COMPLEX_RING_OF_INT]);;

let RING_OF_INTEGERS_COMPLEX_SUB = prove
 (`!x y. ring_sub (ring_of_integers complex_ring) x y = x - y`,
  REWRITE_TAC[RING_OF_INTEGERS; ring_sub; COMPLEX_RING_CLAUSES; complex_sub]);;
