(* ========================================================================= *)
(* Towers of primitive roots of unity of prime-power order in an             *)
(* algebraically closed field. For a prime l that is nonzero in the          *)
(* algebraically closed field k there is a sequence z n of elements of k     *)
(* with z n of order exactly l^n and (z (n + 1))^l = z n                     *)
(* (ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_TOWER). Proof: z 1 is a        *)
(* primitive l-th root of unity and z (n + 2) is any l-th root of z (n + 1); *)
(* if y^l has order l^(n + 1) then y has order l^(n + 2).                    *)
(* ========================================================================= *)

needs "Library/fieldtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* A tower of primitive roots of unity of orders l^n, each an l-th root of   *)
(* the one before (l prime and nonzero in k).                                *)
(* ------------------------------------------------------------------------- *)

let ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_TOWER = prove
 (`!(k:A ring) (l:num).
     algebraically_closed_field k /\ prime l /\ ~(ring_of_num k l = ring_0 k)
     ==> ?z:num->A.
           (!n. z n IN ring_carrier k /\ ring_order k (z n) = l EXP n) /\
           (!n. ring_pow k (z(SUC n)) l = z n)`,
  let lemma = prove
   (`!(k:A ring) (l:num) (n:num) (y:A).
       y IN ring_carrier k /\ ring_order k (ring_pow k y l) = l EXP SUC n
       ==> ring_order k y = l EXP SUC(SUC n)`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[RING_ORDER_UNIQUE; RING_POW; RING_POW_POW] THEN
    DISCH_THEN(LABEL_TAC "H") THEN X_GEN_TAC `m:num` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `(l:num) EXP SUC (n:num) divides (m:num)` MP_TAC THENL
       [USE_THEN "H" (fun th -> REWRITE_TAC[GSYM th]) THEN
        ONCE_REWRITE_TAC[MULT_SYM] THEN
        ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      REMOVE_THEN "H" (MP_TAC o SPEC `(l:num) EXP (n:num) * (q:num)`) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[EXP; MULT_ASSOC]) THEN
      REWRITE_TAC[EXP; MULT_ASSOC] THEN ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`(l:num) EXP (n:num)`,`e:num`) THEN CONV_TAC NUMBER_RULE;
      DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST1_TAC o
        REWRITE_RULE[divides]) THEN
      REMOVE_THEN "H" (MP_TAC o SPEC `(l:num) EXP SUC (n:num) * (q:num)`) THEN
      REWRITE_TAC[EXP; MULT_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC NUMBER_RULE]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((l:num) = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `?r:A->A. !c:A. c IN ring_carrier (k:A ring)
                 ==> r c IN ring_carrier k /\ ring_pow k (r c) l = c`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN
    ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT];
    ALL_TAC] THEN
  MP_TAC(prove_recursive_functions_exist num_RECURSION
   `(z:num->A) 0 = ring_1 (k:A ring) /\
    !n. z(SUC n) = if n = 0 then (w:A) else (r:A->A)(z n)`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:num->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. (z:num->A) n IN ring_carrier k /\ ring_order k (z n) = l EXP n`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[RING_1; RING_ORDER_UNIQUE; RING_POW_ONE; EXP; DIVIDES_1];
      ALL_TAC] THEN
    ASM_CASES_TAC `(n:num) = 0` THENL
     [ASM_REWRITE_TAC[EXP; MULT_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN `(z:num->A)(SUC n) = (r:A->A)(z n)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
    UNDISCH_TAC
     `(z:num->A)(SUC m) IN ring_carrier (k:A ring) /\
      ring_order k (z(SUC m)) = (l:num) EXP SUC m` THEN
    SPEC_TAC(`(z:num->A)(SUC m)`,`x:A`) THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC lemma THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`; `l:num`] RING_ORDER_DIVIDES) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL]);;
