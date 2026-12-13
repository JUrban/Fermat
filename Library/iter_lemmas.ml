(* ========================================================================= *)
(* Lemmas on iterates of functions that commute or agree on a set that the   *)
(* proofs of this repository use beside Library/iter.ml.                     *)
(* ========================================================================= *)

needs "Library/iter.ml";;

let ITER_COMMUTE_ON = prove
 (`!s (f:A->A) q.
        (!x. x IN s ==> f x IN s /\ q x IN s /\ f(q x) = q(f x))
        ==> !m x. x IN s
                  ==> ITER m f (q x) = q(ITER m f x) /\ ITER m f x IN s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `q:A->A`; `f:A->A`; `f:A->A`]
    ITER_INTERTWINE_INVARIANT) THEN
  ASM_SIMP_TAC[]);;

let ITER_EQ_ON = prove
 (`!s f q. (!x. x IN s ==> (f:A->A) x = q x /\ q x IN s)
           ==> !m x. x IN s ==> ITER m f x = ITER m q x /\ ITER m q x IN s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `\x:A. x`; `q:A->A`; `f:A->A`]
    ITER_INTERTWINE_INVARIANT) THEN
  ASM_SIMP_TAC[]);;
