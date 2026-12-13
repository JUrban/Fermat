(* ========================================================================= *)
(* A lemma on bounds for a product and a sum under a nonarchimedean absolute *)
(* value that the proofs of this repository use beside                       *)
(* ANT/dedekind_absolute.ml.                                                 *)
(* ========================================================================= *)

needs "ANT/dedekind_absolute.ml";;

let NONARCHIMEDEAN_ABSOLUTE_VALUE_MUL_ADD_BOUND = prove
 (`!k (f:A->real) x y b.
        nonarchimedean_absolute_value k f /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> (f(ring_mul k x y) <= b * b /\ f(ring_add k x y) <= b <=>
             f x <= b /\ f y <= b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
  SUBGOAL_THEN
   `&0 <= (f:A->real) x /\ &0 <= f y /\ &0 <= f(ring_add k x y)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_POS; RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((f:A->real) y < f x ==> f(ring_add k x y) = f x) /\
    ((f:A->real) x < f y ==> f(ring_add k x y) = f y) /\
    f(ring_add k x y) <= max (f x) (f y)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [DISCH_TAC THEN
      MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      SUBGOAL_THEN `ring_add k x y:A = ring_add k y x` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_ADD_SYM]; ALL_TAC] THEN
      MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= (b:real)` THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  EQ_TAC THEN STRIP_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[REAL_LE_MUL2] THEN ASM_REAL_ARITH_TAC] THEN
  MP_TAC(ISPECL [`b:real`; `(f:A->real) x`; `b:real`; `(f:A->real) y`]
    REAL_LT_MUL2) THEN
  ASM_REAL_ARITH_TAC);;
