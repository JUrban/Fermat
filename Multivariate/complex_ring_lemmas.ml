(* ========================================================================= *)
(* A lemma on the values of an additive character of a ring on sums that the *)
(* proofs of this repository use beside Multivariate/complex_ring.ml.        *)
(* ========================================================================= *)

needs "Multivariate/complex_ring.ml";;

let ADDITIVE_CHARACTER_RING_SUM = prove
 (`!r (f:A->complex).
        f(ring_0 r) = Cx(&1) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> f(ring_add r x y) = f x * f y)
        ==> !(h:K->A) k.
                FINITE k /\ (!i. i IN k ==> h i IN ring_carrier r)
                ==> f(ring_sum r k h) = cproduct k (f o h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; CPRODUCT_CLAUSES; o_THM; RING_SUM]);;
