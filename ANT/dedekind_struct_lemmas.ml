(* ========================================================================= *)
(* A lemma on divisibility among finitely many elements of a discrete        *)
(* valuation ring that the proofs of this repository use beside              *)
(* ANT/dedekind_struct.ml.                                                   *)
(* ========================================================================= *)

needs "ANT/dedekind_struct.ml";;

let DVR_FINITE_DIVISIBLE_MAX = prove
 (`!r (c:num->A) n.
        DVR r /\ ~(n = 0) /\ (!i. i < n ==> c i IN ring_carrier r)
        ==> ?i0. i0 < n /\ !j. j < n ==> ring_divides r (c j) (c i0)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[NOT_SUC] THEN
  STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[LT] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[RING_DIVIDES_REFL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`r:A ring`; `(c:num->A) i0`; `(c:num->A) n`]
         DVR_DIVIDES_TOTAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    STRIP_TAC] THENL
   [EXISTS_TAC `n:num` THEN REWRITE_TAC[LT] THEN X_GEN_TAC `j:num` THEN
    STRIP_TAC THENL
     [ASM_REWRITE_TAC[RING_DIVIDES_REFL] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC RING_DIVIDES_TRANS THEN EXISTS_TAC `(c:num->A) i0` THEN
      ASM_SIMP_TAC[]];
    EXISTS_TAC `i0:num` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LT] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[]]);;
