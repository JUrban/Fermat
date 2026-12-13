(* ========================================================================= *)
(* Tensor products of reduced algebras over a perfect field are reduced, and *)
(* of domains over an algebraically closed field are domains (pure algebra). *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 16 theorems of this file are kept.   *)

needs "Algebra/nullstellensatz.ml";;
needs "FLT/heckereduced.ml";;

let TENSOR_RING_SUM_INL_INR = prove
 (`!(k:A ring) (s:B ring) (t:C ring) h j z.
      ring_homomorphism(k,s) h /\ ring_homomorphism(k,t) j /\
      z IN ring_carrier(tensor_ring (k,s,t) (h,j))
      ==> ?c a. FINITE c /\ c SUBSET ring_carrier t /\
                (!y. a y IN ring_carrier s) /\
                (!y. ~(y IN c) ==> a y = ring_0 s) /\
                z = ring_sum (tensor_ring (k,s,t) (h,j)) c
                     (\y. ring_mul (tensor_ring (k,s,t) (h,j))
                            (tensor_ring_inl (k,s,t) (h,j) (a y))
                            (tensor_ring_inr (k,s,t) (h,j) y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(s:B ring,(tensor_ring (k:A ring,s:B ring,t:C
    ring) (h:A->B,j:A->C))) (tensor_ring_inl (k,s,t) (h,j))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
    RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
    REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  SUBGOAL_THEN `ring_homomorphism(t:C ring,(tensor_ring (k:A ring,s:B ring,t:C
    ring) (h:A->B,j:A->C))) (tensor_ring_inr (k,s,t) (h,j))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_MUL;
    REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  SUBGOAL_THEN `!x w. x IN ring_carrier s /\ w IN ring_carrier t ==> ring_mul
    (tensor_ring (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C))
    ((tensor_ring_inl (k,s,t) (h,j)) x) ((tensor_ring_inr (k,s,t) (h,j)) w) IN
    ring_carrier (tensor_ring (k,s,t) (h,j))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(?c (a:C->B). FINITE c /\ c SUBSET ring_carrier t /\ (!y. a y
    IN ring_carrier s) /\ (!y. ~(y IN c) ==> a y = ring_0 s) /\ ring_0
    (tensor_ring (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C)) = ring_sum
    (tensor_ring (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C)) c (\y. ring_mul
    (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) (a y))
    ((tensor_ring_inr (k,s,t) (h,j)) y)))` (LABEL_TAC "z0") THENL
   [MAP_EVERY EXISTS_TAC [`{}:C->bool`; `\y:C. ring_0 (s:B ring)`] THEN
    REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; RING_SUM_CLAUSES; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x w. x IN ring_carrier s /\ w IN ring_carrier t ==> (?c
    (a:C->B). FINITE c /\ c SUBSET ring_carrier t /\ (!y. a y IN ring_carrier
    s) /\ (!y. ~(y IN c) ==> a y = ring_0 s) /\ ring_mul (tensor_ring (k:A
    ring,s:B ring,t:C ring) (h:A->B,j:A->C)) ((tensor_ring_inl (k,s,t) (h,j))
    x) ((tensor_ring_inr (k,s,t) (h,j)) w) = ring_sum (tensor_ring (k:A
    ring,s:B ring,t:C ring) (h:A->B,j:A->C)) c (\y. ring_mul (tensor_ring
    (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) (a y)) ((tensor_ring_inr
    (k,s,t) (h,j)) y)))` (LABEL_TAC "pt") THENL
   [REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`{w:C}`; `\y:C. if y = w then (x:B) else ring_0 s`]
      THEN
    REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_SING] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_SING; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier s ==> (?c (a:C->B). FINITE c /\ c SUBSET
    ring_carrier t /\ (!y. a y IN ring_carrier s) /\ (!y. ~(y IN c) ==> a y =
    ring_0 s) /\ (tensor_ring_inl (k,s,t) (h,j)) x = ring_sum (tensor_ring
    (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C)) c (\y. ring_mul (tensor_ring
    (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) (a y)) ((tensor_ring_inr
    (k,s,t) (h,j)) y)))` (LABEL_TAC "gl") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul (tensor_ring (k:A ring,s:B ring,t:C ring)
      (h:A->B,j:A->C)) ((tensor_ring_inl (k,s,t) (h,j)) x) ((tensor_ring_inr
      (k,s,t) (h,j)) (ring_1 t)) = (tensor_ring_inl (k,s,t) (h,j)) x` (fun th
      -> USE_THEN "pt" (MP_TAC o REWRITE_RULE[th] o SPECL [`x:B`; `ring_1 (t:C
      ring)`])) THENL
     [ASM_SIMP_TAC[RING_MUL_RID]; ASM_REWRITE_TAC[RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN ring_carrier t ==> (?c (a:C->B). FINITE c /\ c SUBSET
    ring_carrier t /\ (!y. a y IN ring_carrier s) /\ (!y. ~(y IN c) ==> a y =
    ring_0 s) /\ (tensor_ring_inr (k,s,t) (h,j)) w = ring_sum (tensor_ring
    (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C)) c (\y. ring_mul (tensor_ring
    (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) (a y)) ((tensor_ring_inr
    (k,s,t) (h,j)) y)))` (LABEL_TAC "gr") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul (tensor_ring (k:A ring,s:B ring,t:C ring)
      (h:A->B,j:A->C)) ((tensor_ring_inl (k,s,t) (h,j)) (ring_1 s))
      ((tensor_ring_inr (k,s,t) (h,j)) w) = (tensor_ring_inr (k,s,t) (h,j)) w`
      (fun th -> USE_THEN "pt" (MP_TAC o REWRITE_RULE[th] o SPECL [`ring_1
      (s:B ring)`; `w:C`])) THENL
     [ASM_SIMP_TAC[RING_MUL_LID]; ASM_REWRITE_TAC[RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(?c (a:C->B). FINITE c /\ c SUBSET ring_carrier t /\ (!y. a y
    IN ring_carrier s) /\ (!y. ~(y IN c) ==> a y = ring_0 s) /\ ring_1
    (tensor_ring (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C)) = ring_sum
    (tensor_ring (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C)) c (\y. ring_mul
    (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) (a y))
    ((tensor_ring_inr (k,s,t) (h,j)) y)))` (LABEL_TAC "one") THENL
   [SUBGOAL_THEN `ring_mul (tensor_ring (k:A ring,s:B ring,t:C ring)
     (h:A->B,j:A->C)) ((tensor_ring_inl (k,s,t) (h,j)) (ring_1 s))
     ((tensor_ring_inr (k,s,t) (h,j)) (ring_1 t)) = ring_1 (tensor_ring
     (k,s,t) (h,j))` (fun th -> USE_THEN "pt" (MP_TAC o REWRITE_RULE[th] o
     SPECL [`ring_1 (s:B ring)`; `ring_1 (t:C ring)`])) THENL
     [ASM_SIMP_TAC[RING_MUL_LID; RING_1]; ASM_REWRITE_TAC[RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z1 z2. (?c (a:C->B). FINITE c /\ c SUBSET ring_carrier t /\
    (!y. a y IN ring_carrier s) /\ (!y. ~(y IN c) ==> a y = ring_0 s) /\ z1 =
    ring_sum (tensor_ring (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C)) c (\y.
    ring_mul (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) (a
    y)) ((tensor_ring_inr (k,s,t) (h,j)) y))) /\ (?c (a:C->B). FINITE c /\ c
    SUBSET ring_carrier t /\ (!y. a y IN ring_carrier s) /\ (!y. ~(y IN c) ==>
    a y = ring_0 s) /\ z2 = ring_sum (tensor_ring (k:A ring,s:B ring,t:C ring)
    (h:A->B,j:A->C)) c (\y. ring_mul (tensor_ring (k,s,t) (h,j))
    ((tensor_ring_inl (k,s,t) (h,j)) (a y)) ((tensor_ring_inr (k,s,t) (h,j))
    y))) ==> (?c (a:C->B). FINITE c /\ c SUBSET ring_carrier t /\ (!y. a y IN
    ring_carrier s) /\ (!y. ~(y IN c) ==> a y = ring_0 s) /\ ring_add
    (tensor_ring (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C)) z1 z2 =
    ring_sum (tensor_ring (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C)) c (\y.
    ring_mul (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) (a
    y)) ((tensor_ring_inr (k,s,t) (h,j)) y)))` (LABEL_TAC "add") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c1:C->bool` (X_CHOOSE_THEN `a1:C->B` STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `c2:C->bool` (X_CHOOSE_THEN `a2:C->B` STRIP_ASSUME_TAC)))
       THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl))) THEN
    MAP_EVERY EXISTS_TAC [`(c1:C->bool) UNION c2`; `\y:C. ring_add (s:B ring)
      ((a1:C->B) y) ((a2:C->B) y)`] THEN
    ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
    SUBGOAL_THEN `!y:C. y IN c1 UNION c2 ==> y IN ring_carrier t` ASSUME_TAC
      THENL
     [REWRITE_TAC[IN_UNION] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_add (tensor_ring (k:A ring,s:B ring,t:C ring)
      (h:A->B,j:A->C)) (ring_sum (tensor_ring (k,s,t) (h,j)) ((c1:C->bool)
      UNION c2) (\y. ring_mul (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl
      (k,s,t) (h,j)) ((a1:C->B) y)) ((tensor_ring_inr (k,s,t) (h,j)) y)))
      (ring_sum (tensor_ring (k,s,t) (h,j)) (c1 UNION c2) (\y. ring_mul
      (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) ((a2:C->B)
      y)) ((tensor_ring_inr (k,s,t) (h,j)) y)))` THEN
    CONJ_TAC THENL
     [BINOP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET_UNION] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      ASM_SIMP_TAC[GSYM RING_SUM_ADD; FINITE_UNION] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:C) IN ring_carrier t` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD_RDISTRIB]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z1. (?c (a:C->B). FINITE c /\ c SUBSET ring_carrier t /\ (!y.
    a y IN ring_carrier s) /\ (!y. ~(y IN c) ==> a y = ring_0 s) /\ z1 =
    ring_sum (tensor_ring (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C)) c (\y.
    ring_mul (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) (a
    y)) ((tensor_ring_inr (k,s,t) (h,j)) y))) ==> (?c (a:C->B). FINITE c /\ c
    SUBSET ring_carrier t /\ (!y. a y IN ring_carrier s) /\ (!y. ~(y IN c) ==>
    a y = ring_0 s) /\ ring_neg (tensor_ring (k:A ring,s:B ring,t:C ring)
    (h:A->B,j:A->C)) z1 = ring_sum (tensor_ring (k:A ring,s:B ring,t:C ring)
    (h:A->B,j:A->C)) c (\y. ring_mul (tensor_ring (k,s,t) (h,j))
    ((tensor_ring_inl (k,s,t) (h,j)) (a y)) ((tensor_ring_inr (k,s,t) (h,j))
    y)))` (LABEL_TAC "neg") THENL
   [GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:C->bool` (X_CHOOSE_THEN `a1:C->B`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`c1:C->bool`; `\y:C. ring_neg (s:B ring) ((a1:C->B)
      y)`] THEN
    ASM_SIMP_TAC[RING_NEG; RING_NEG_0] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
    ASM_SIMP_TAC[GSYM RING_SUM_NEG] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier t` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `!(g:C->bool) f. FINITE g /\ (!i. i IN g ==> (?c (a:C->B).
    FINITE c /\ c SUBSET ring_carrier t /\ (!y. a y IN ring_carrier s) /\ (!y.
    ~(y IN c) ==> a y = ring_0 s) /\ f i = ring_sum (tensor_ring (k:A ring,s:B
    ring,t:C ring) (h:A->B,j:A->C)) c (\y. ring_mul (tensor_ring (k,s,t)
    (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) (a y)) ((tensor_ring_inr (k,s,t)
    (h,j)) y)))) ==> (?c (a:C->B). FINITE c /\ c SUBSET ring_carrier t /\ (!y.
    a y IN ring_carrier s) /\ (!y. ~(y IN c) ==> a y = ring_0 s) /\ ring_sum
    (tensor_ring (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C)) g f = ring_sum
    (tensor_ring (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C)) c (\y. ring_mul
    (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) (a y))
    ((tensor_ring_inr (k,s,t) (h,j)) y)))` (LABEL_TAC "psum") THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[NOT_IN_EMPTY; RING_SUM_CLAUSES] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN USE_THEN "z0" ACCEPT_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `f (x:C) IN ring_carrier (tensor_ring (k:A ring,s:B ring,t:C
      ring) (h:A->B,j:A->C))` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `x:C`) THEN REWRITE_TAC[IN_INSERT] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[RING_SUM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
    USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z1 z2. (?c (a:C->B). FINITE c /\ c SUBSET ring_carrier t /\
    (!y. a y IN ring_carrier s) /\ (!y. ~(y IN c) ==> a y = ring_0 s) /\ z1 =
    ring_sum (tensor_ring (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C)) c (\y.
    ring_mul (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) (a
    y)) ((tensor_ring_inr (k,s,t) (h,j)) y))) /\ (?c (a:C->B). FINITE c /\ c
    SUBSET ring_carrier t /\ (!y. a y IN ring_carrier s) /\ (!y. ~(y IN c) ==>
    a y = ring_0 s) /\ z2 = ring_sum (tensor_ring (k:A ring,s:B ring,t:C ring)
    (h:A->B,j:A->C)) c (\y. ring_mul (tensor_ring (k,s,t) (h,j))
    ((tensor_ring_inl (k,s,t) (h,j)) (a y)) ((tensor_ring_inr (k,s,t) (h,j))
    y))) ==> (?c (a:C->B). FINITE c /\ c SUBSET ring_carrier t /\ (!y. a y IN
    ring_carrier s) /\ (!y. ~(y IN c) ==> a y = ring_0 s) /\ ring_mul
    (tensor_ring (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C)) z1 z2 =
    ring_sum (tensor_ring (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C)) c (\y.
    ring_mul (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) (a
    y)) ((tensor_ring_inr (k,s,t) (h,j)) y)))` (LABEL_TAC "mul") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c1:C->bool` (X_CHOOSE_THEN `a1:C->B`
       (STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET])))
     (X_CHOOSE_THEN `c2:C->bool` (X_CHOOSE_THEN `a2:C->B`
       (STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET])))) THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl))) THEN
    SUBGOAL_THEN `ring_mul (tensor_ring (k:A ring,s:B ring,t:C ring)
      (h:A->B,j:A->C)) (ring_sum (tensor_ring (k,s,t) (h,j)) c1 (\y. ring_mul
      (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) ((a1:C->B)
      y)) ((tensor_ring_inr (k,s,t) (h,j)) y))) (ring_sum (tensor_ring (k,s,t)
      (h,j)) c2 (\y. ring_mul (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl
      (k,s,t) (h,j)) ((a2:C->B) y)) ((tensor_ring_inr (k,s,t) (h,j)) y))) =
      ring_sum (tensor_ring (k,s,t) (h,j)) c1 (\u. ring_sum (tensor_ring
      (k,s,t) (h,j)) c2 (\v. ring_mul (tensor_ring (k,s,t) (h,j)) (ring_mul
      (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) (a1 u))
      ((tensor_ring_inr (k,s,t) (h,j)) u)) (ring_mul (tensor_ring (k,s,t)
      (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) (a2 v)) ((tensor_ring_inr
      (k,s,t) (h,j)) v))))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_SUM_RMUL; RING_SUM] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(u:C) IN ring_carrier t` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM RING_SUM_LMUL];
      ALL_TAC] THEN
    USE_THEN "psum" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:C` THEN DISCH_TAC THEN BETA_TAC THEN
    USE_THEN "psum" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:C` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `(u:C) IN ring_carrier t /\ (v:C) IN ring_carrier t`
      STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (tensor_ring (k:A ring,s:B ring,t:C ring)
      (h:A->B,j:A->C)) (ring_mul (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl
      (k,s,t) (h,j)) ((a1:C->B) u)) ((tensor_ring_inr (k,s,t) (h,j)) u))
      (ring_mul (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j))
      ((a2:C->B) v)) ((tensor_ring_inr (k,s,t) (h,j)) v)) = ring_mul
      (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j)) (ring_mul s
      (a1 u) (a2 v))) ((tensor_ring_inr (k,s,t) (h,j)) (ring_mul t u v))`
      SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(RING_RULE `ring_mul r (ring_mul r a b) (ring_mul r c d) =
        ring_mul r (ring_mul r a c) (ring_mul r (b:A) d)`) THEN
      ASM_SIMP_TAC[];
      USE_THEN "pt" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier(subring_generated (tensor_ring (k:A
    ring,s:B ring,t:C ring) (h:A->B,j:A->C)) (IMAGE (tensor_ring_inl (k,s,t)
    (h,j)) (ring_carrier s) UNION IMAGE (tensor_ring_inr (k,s,t) (h,j))
    (ring_carrier t))) ==> (?c (a:C->B). FINITE c /\ c SUBSET ring_carrier t
    /\ (!y. a y IN ring_carrier s) /\ (!y. ~(y IN c) ==> a y = ring_0 s) /\ x
    = ring_sum (tensor_ring (k:A ring,s:B ring,t:C ring) (h:A->B,j:A->C)) c
    (\y. ring_mul (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j))
    (a y)) ((tensor_ring_inr (k,s,t) (h,j)) y)))` MP_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN BETA_TAC THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_UNION; IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[] THENL
       [USE_THEN "gl" MATCH_MP_TAC; USE_THEN "gr" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "z0" ACCEPT_TAC; USE_THEN "one" ACCEPT_TAC;
      USE_THEN "neg" ACCEPT_TAC; USE_THEN "add" ACCEPT_TAC;
      USE_THEN "mul" ACCEPT_TAC];
    MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `j:A->C`]
      TENSOR_RING_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let TENSOR_RING_INDEPENDENT_SUM = prove
 (`!(k:A ring) (s:B ring) (t:C ring) h j z.
        field k /\ ring_homomorphism(k,s) h /\ ring_homomorphism(k,t) j /\
        z IN ring_carrier(tensor_ring (k,s,t) (h,j))
        ==> ?b a. FINITE b /\ ring_independent (k,t) j b /\
                  (!y. y IN b ==> a y IN ring_carrier s) /\
                  z = ring_sum (tensor_ring (k,s,t) (h,j)) b
                        (\y. ring_mul (tensor_ring (k,s,t) (h,j))
                               (tensor_ring_inl (k,s,t) (h,j) (a y))
                               (tensor_ring_inr (k,s,t) (h,j) y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(s:B ring,(tensor_ring (k:A ring,s:B ring,t:C
    ring) (h:A->B,j:A->C))) (tensor_ring_inl (k,s,t) (h,j))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUM;
    REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  SUBGOAL_THEN `ring_homomorphism(t:C ring,(tensor_ring (k:A ring,s:B ring,t:C
    ring) (h:A->B,j:A->C))) (tensor_ring_inr (k,s,t) (h,j))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
   [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUM;
    REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ]
    RING_HOMOMORPHISM_IN_CARRIER) (ASSUME t)))
   [`ring_homomorphism(k:A ring,s:B ring) h`; `ring_homomorphism(k:A ring,t:C
     ring) j`] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier (k:A ring) ==> (tensor_ring_inr (k,s,t)
    (h,j)) ((j:A->C) c) = (tensor_ring_inl (k,s,t) (h,j)) ((h:A->B) c)`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[TENSOR_RING_INL_INR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `j:A->C`]
    TENSOR_RING_SUM_INL_INR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:C->bool` (X_CHOOSE_THEN `w:C->B`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`ring_matroid (k:A ring,t:C ring) (j:A->C)`; `c:C->bool`]
    MATROID_SUBSET_CONTAINS_BASIS) THEN
  ASM_SIMP_TAC[RING_MATROID; RING_MATROID_INDEPENDENT] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(b:C->bool) /\ b SUBSET ring_carrier t` STRIP_ASSUME_TAC
    THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `c:C->bool`;
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `c:C->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN c ==> ?d. (!x. x IN b ==> d x IN ring_carrier k) /\ y
    = ring_sum t b (\x. ring_mul t ((j:A->C)(d x)) x)` MP_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:C) IN ring_span (k,t) (j:A->C) b` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`j:A->C`; `k:A ring`; `t:C ring`; `c:C->bool`]
        RING_SPAN_SUPERSET) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`j:A->C`; `k:A ring`; `t:C ring`; `b:C->bool`]
        RING_SPAN_FINITE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:C->C->A` (fun th ->
    let th1 = UNDISCH(SPEC `y:C` th) in
    ASSUME_TAC(GEN `y:C` (DISCH `(y:C) IN c` (CONJUNCT1 th1))) THEN
    LABEL_TAC "d2" (GEN `y:C` (DISCH `(y:C) IN c` (SYM(CONJUNCT2 th1)))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  MAP_EVERY EXISTS_TAC [`b:C->bool`; `\x:C. ring_sum (s:B ring) c (\y.
    ring_mul s ((w:C->B) y) ((h:A->B)((d:C->C->A) y x)))`] THEN
  ASM_REWRITE_TAC[RING_SUM] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_sum (tensor_ring (k:A ring,s:B ring,t:C ring)
    (h:A->B,j:A->C)) b (\x. ring_sum (tensor_ring (k,s,t) (h,j)) c (\y.
    ring_mul (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j))
    (ring_mul s ((w:C->B) y) ((h:A->B)((d:C->C->A) y x)))) ((tensor_ring_inr
    (k,s,t) (h,j)) x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    BETA_TAC THEN
    SUBGOAL_THEN `(x:C) IN ring_carrier t /\ (!y. y IN c ==> ring_mul s
      ((w:C->B) y) ((h:A->B)((d:C->C->A) y x)) IN ring_carrier s)`
      STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_SUM_RMUL; o_DEF];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_sum (tensor_ring (k:A ring,s:B ring,t:C ring)
    (h:A->B,j:A->C)) c (\y. ring_sum (tensor_ring (k,s,t) (h,j)) b (\x.
    ring_mul (tensor_ring (k,s,t) (h,j)) ((tensor_ring_inl (k,s,t) (h,j))
    (ring_mul s ((w:C->B) y) ((h:A->B)((d:C->C->A) y x)))) ((tensor_ring_inr
    (k,s,t) (h,j)) x)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`(tensor_ring (k:A ring,s:B ring,t:C ring)
     (h:A->B,j:A->C))`; `\x y. ring_mul (tensor_ring (k:A ring,s:B ring,t:C
     ring) (h:A->B,j:A->C)) ((tensor_ring_inl (k,s,t) (h,j)) (ring_mul s
     ((w:C->B) y) ((h:A->B)((d:C->C->A) y x)))) ((tensor_ring_inr (k,s,t)
     (h,j)) x)`; `b:C->bool`; `c:C->bool`] RING_SUM_SWAP) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(x:C) IN ring_carrier t /\ (d:C->C->A) y x IN ring_carrier
        k` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_MUL];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  BETA_TAC THEN
  REMOVE_THEN "d2" (MP_TAC o SPEC `y:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [GSYM th]) THEN
  SUBGOAL_THEN `!x. x IN b ==> ring_mul t ((j:A->C)((d:C->C->A) y x)) x IN
    ring_carrier t` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[o_DEF; GSYM RING_SUM_LMUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  BETA_TAC THEN
  SUBGOAL_THEN `(x:C) IN ring_carrier t /\ (d:C->C->A) y x IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC]);;
