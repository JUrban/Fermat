(* ========================================================================= *)
(* Tate's local additive characters: the standard local character of a       *)
(* number field is nontrivial at every nonzero prime, and every nontrivial   *)
(* additive character of Q_p that is trivial on some ball c * Z_p is the     *)
(* standard character of Q_p twisted by a unit.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "FLT/adelicfourier.ml";;

(* T1: for a number field k and a nonzero prime p of its integers, the       *)
(* standard local character of the completion k_p is not trivial.            *)

let STANDARD_LOCAL_CHARACTER_NE_ONE =
  let HOM_IMAGE = prove
   (`!r s (f:A->B) x.
    ring_homomorphism(r,s) f /\ x IN IMAGE f (ring_carrier r)
    ==> x IN ring_carrier s`,
    REWRITE_TAC[ring_homomorphism; SUBSET] THEN MESON_TAC[]) in
  let COPRIME_IN = prove
   (`!(q:A ring) p l1 l2.
    prime_ideal (ring_of_integers q) p /\ ~(l1 = 0) /\ coprime(l1,l2) /\
    ring_of_num q l1 IN p /\ ring_of_num q l2 IN p
    ==> F`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`l1:num`; `l2:num`] BEZOUT_ADD_STRONG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:num`; `u:num`; `v:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[NUMBER_RULE
       `coprime(a:num,b) /\ d divides a /\ d divides b ==> d = 1`];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL_ALT] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
     ASSUME_TAC THENL
     [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC]
       THEN
    SUBGOAL_THEN `ring_1(ring_of_integers q:A ring) IN p` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_1(ring_of_integers q:A ring) =
        ring_sub (ring_of_integers q)
         (ring_mul (ring_of_integers q) (ring_of_num q l1)
           (ring_of_num (ring_of_integers q) u))
         (ring_mul (ring_of_integers q) (ring_of_num q l2)
           (ring_of_num (ring_of_integers q) v))`
       SUBST1_TAC THENL
       [FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
        SIMP_TAC[RING_OF_NUM; RING_1; RING_RULE
         `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                    ==> ring_sub r (ring_add r x y) x = y`];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_REWRITE_TAC[] THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[RING_OF_NUM]];
      ALL_TAC] THEN
    UNDISCH_TAC `~(p = ring_carrier(ring_of_integers q:A ring))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z = ring_mul (ring_of_integers q) (ring_1(ring_of_integers q))
                        (z:A)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LID];
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]) in
  let VAL_DIVIDES = prove
   (`!(q:A ring) p l n m.
    number_field q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\ ~(m = 0) /\
    &n * dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q l) <=
    dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m)
    ==> l EXP n divides m`,
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
      [REWRITE_TAC[EXP; DIVIDES_1]; ALL_TAC]) THEN
    (X_GEN_TAC `m:num` THEN STRIP_TAC) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
    (SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
      ASSUME_TAC THENL
      [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC])
        THEN
    (SUBGOAL_THEN `ring_0(ring_of_integers q) = ring_0(q:A ring)`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
      [ASM_REWRITE_TAC[GSYM RING_OF_NUM_0]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ring_of_num q k IN ring_carrier(ring_of_integers q:A
      ring)`
      ASSUME_TAC THENL
      [GEN_TAC THEN MP_TAC(ISPECL [`ring_of_integers q:A ring`; `k:num`]
         RING_OF_NUM) THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ~(k = 0) ==> ~(ring_of_num q k = ring_0(q:A ring))`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO];
        ALL_TAC]) THEN
    (SUBGOAL_THEN
      `!k. ~(k = 0)
           ==> (ring_of_num q k IN p <=>
                &0 < dedekind_valuation (ring_of_integers q,q) I p
                       (ring_of_num q k:A))` ASSUME_TAC THENL
      [REPEAT STRIP_TAC THEN
       MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
         `p:A->bool`; `ring_of_num q k:A`] DEDEKIND_VALUATION_PRIME_IDEAL) THEN
       ASM_SIMP_TAC[I_THM]; ALL_TAC]) THEN
    (SUBGOAL_THEN
      `&0 < dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q l:A)`
      ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC]) THEN
    (SUBGOAL_THEN
      `&0 < dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m:A)`
      ASSUME_TAC THENL
      [MATCH_MP_TAC INT_LTE_TRANS THEN
       EXISTS_TAC `&(SUC n) * dedekind_valuation (ring_of_integers q,q) I p
                     (ring_of_num q l:A)` THEN
       ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_LT_MUL THEN
       ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_0]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_of_num q m IN (p:A->bool)` ASSUME_TAC THENL
      [ASM_MESON_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `(l:num) divides m` MP_TAC THENL
      [ASM_MESON_TAC[COPRIME_IN; PRIME_COPRIME_EQ; PRIME_IMP_NZ];
       ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:num` SUBST_ALL_TAC o REWRITE_RULE[divides])
      THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    (REWRITE_TAC[EXP] THEN
     MATCH_MP_TAC(NUMBER_RULE `d divides x ==> (l:num) * d divides l * x`)) THEN
    (FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
    UNDISCH_TAC `&(SUC n) * dedekind_valuation (ring_of_integers q,q) I p
                   (ring_of_num q l:A) <=
                  dedekind_valuation (ring_of_integers q,q) I p
                   (ring_of_num q (l * m1))` THEN
    (MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
       `p:A->bool`; `ring_of_num q l:A`; `ring_of_num q m1:A`]
       DEDEKIND_VALUATION_MUL) THEN
     ASM_SIMP_TAC[RING_OF_NUM; GSYM RING_OF_NUM_MUL] THEN
     REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC)) in
  let PADIC_INTEGRAL_RATIONAL = prove
   (`!(q:A ring) p l c n.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\
    finite_adele_map (ring_of_integers q,q) I
     (ring_div q (ring_of_int q c) (ring_pow q (ring_of_num q l) n)) p
    IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
              {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                     b})
             (ring_carrier(adic_completion_ring (ring_of_integers q) p))
    ==> integer(real_of_int c / &l pow n)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    REPLICATE_TAC 6 DISCH_TAC THEN
    MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC THEN
    SUBGOAL_THEN `!k. ring_of_num q k = ring_0 (q:A ring) <=> k = 0` ASSUME_TAC
      THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(ring_of_integers q,q) (I:A->A)`
     ASSUME_TAC THENL
     [ASM_SMT_TAC[field_of_fractions; ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. ~(m = 0) /\
          &n * dedekind_valuation (ring_of_integers q,q) I p
                 (ring_of_num q l:A) <=
          dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m)
          ==> integer(&m / &l pow n)` ASSUME_TAC THENL
     [X_GEN_TAC `m:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `l EXP n divides m` MP_TAC THENL
       [ASM_MESON_TAC[VAL_DIVIDES]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
      SUBGOAL_THEN `&(l EXP n * k) / &l pow n = &k`
       (fun th -> REWRITE_TAC[th; INTEGER_CLOSED]) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
      MATCH_MP_TAC(REAL_FIELD `~((a:real) = &0) ==> (a * k) / a = k`) THEN
      ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ];
      ALL_TAC] THEN
    REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_FIELD_INTEGRAL; RING_DIV; RING_POW;
                 RING_OF_INT; RING_OF_NUM] THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC) (SPEC `c:int` INT_IMAGE)
      THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG; int_of_num_th; int_neg_th]
      THEN
    REWRITE_TAC[real_div; REAL_MUL_LNEG; INTEGER_NEG] THEN
    REWRITE_TAC[GSYM real_div] THEN
    (ASM_CASES_TAC `m = 0` THENL
      [ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; INTEGER_CLOSED]; ALL_TAC]) THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_NEG_EQ_0; RING_NEG; RING_POW; RING_OF_NUM;
                 INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 DEDEKIND_VALUATION_DIV; DEDEKIND_VALUATION_POW;
                 DEDEKIND_VALUATION_NEG] THEN
    INT_ARITH_TAC) in
  let PRIME_UNIQUE = prove
   (`!(q:A ring) p l1 l2.
    prime_ideal (ring_of_integers q) p /\
    prime l1 /\ ring_of_num q l1 IN p /\
    prime l2 /\ ring_of_num q l2 IN p
    ==> l1 = l2`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `coprime(l1:num,l2)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DISTINCT_PRIME_COPRIME]; ALL_TAC] THEN
    MP_TAC(SPECL [`l1:num`; `l2:num`] BEZOUT_ADD_STRONG) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:num`; `u:num`; `v:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[NUMBER_RULE
       `coprime(a:num,b) /\ d divides a /\ d divides b ==> d = 1`];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL_ALT] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
     ASSUME_TAC THENL
     [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC]
       THEN
    SUBGOAL_THEN `ring_1(ring_of_integers q:A ring) IN p` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_1(ring_of_integers q:A ring) =
        ring_sub (ring_of_integers q)
         (ring_mul (ring_of_integers q) (ring_of_num q l1)
           (ring_of_num (ring_of_integers q) u))
         (ring_mul (ring_of_integers q) (ring_of_num q l2)
           (ring_of_num (ring_of_integers q) v))`
       SUBST1_TAC THENL
       [FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
        SIMP_TAC[RING_OF_NUM; RING_1; RING_RULE
         `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                    ==> ring_sub r (ring_add r x y) x = y`];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_REWRITE_TAC[] THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[RING_OF_NUM]];
      ALL_TAC] THEN
    UNDISCH_TAC `~(p = ring_carrier(ring_of_integers q:A ring))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z = ring_mul (ring_of_integers q) (ring_1(ring_of_integers q))
                        (z:A)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LID];
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]) in
  let SC_LEMMA1 = prove
   (`!(q:A ring) x x' y y'.
    field q /\ x IN ring_carrier q /\ x' IN ring_carrier q /\
    y IN ring_carrier q /\ y' IN ring_carrier q /\
    ~(y = ring_0 q) /\ ~(y' = ring_0 q)
    ==> ring_sub q (ring_div q x y) (ring_div q x' y') =
        ring_div q (ring_sub q (ring_mul q x y') (ring_mul q x' y))
                   (ring_mul q y y')`,
    FIELD_TAC) in
  let SC_LEMMA2 = prove
   (`!(r:C ring) x y z.
    x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
    ==> ring_sub r y z = ring_sub r (ring_sub r x z) (ring_sub r x y)`,
    RING_TAC) in
  let SC_LEMMA3 = prove
   (`!(r:B ring) (s:C ring) t y z.
    ring_homomorphism(r,s) t /\ y IN ring_carrier s /\
    z IN ring_carrier s /\
    (?x. x IN ring_carrier s /\
         ring_sub s x y IN IMAGE t (ring_carrier r) /\
         ring_sub s x z IN IMAGE t (ring_carrier r))
    ==> ring_sub s y z IN IMAGE t (ring_carrier r)`,
    (REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:C` (CONJUNCTS_THEN2
        ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC)
          (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)))))))) THEN
    EXISTS_TAC `ring_sub r w u:B` THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_SUB; MATCH_MP RING_HOMOMORPHISM_SUB
      th]) THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
    (MATCH_MP_TAC SC_LEMMA2 THEN ASM_REWRITE_TAC[])) in
  let PADIC_STANDARD_CHARACTER_EQ = prove
   (`!(q:A ring) p l a n x.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\
    x IN ring_carrier(fraction_ring
            (adic_completion_ring (ring_of_integers q) p)) /\
    ring_sub (fraction_ring(adic_completion_ring (ring_of_integers q) p)) x
     (finite_adele_map (ring_of_integers q,q) I
       (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n)) p)
    IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
              {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                     b})
             (ring_carrier(adic_completion_ring (ring_of_integers q) p))
    ==> padic_standard_character q p x =
        cexp(--(Cx(&2 * pi) * ii) * Cx(real_of_int a / &l pow n))`,
    (REPEAT GEN_TAC THEN STRIP_TAC) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
    (SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ~(ring_pow q (ring_of_num q l) k = ring_0 (q:A ring))`
       ASSUME_TAC THENL
       [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                     RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC])
                       THEN
    (MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
                     `p:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB)) THEN
    (SUBGOAL_THEN
       `ring_homomorphism(adic_completion_ring (ring_of_integers q) p,
          fraction_ring(adic_completion_ring (ring_of_integers q) p))
         (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
           {b | ring_regular (adic_completion_ring (ring_of_integers (q:A ring))
             p)
                  b})` ASSUME_TAC THENL
       [SIMP_TAC[fraction_ring; RING_HOMOMORPHISM_FRACTIONATE;
                 RING_MULTSYS_REGULAR]; ALL_TAC]) THEN
    (SUBGOAL_THEN
       `!X:A. finite_adele_map (ring_of_integers q,q) I X p =
              fraction_field_map (ring_of_integers q,q) I
               (fraction_ring(adic_completion_ring (ring_of_integers q) p))
               (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
                 {a | ring_regular (adic_completion_ring (ring_of_integers q) p)
                   a} o
                adic_completion_ring_map (ring_of_integers q) p) X`
       (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
       [GEN_TAC THEN REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM]
         THEN
        ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (REWRITE_TAC[padic_standard_character; LET_DEF; LET_END_DEF] THEN
      ASM_REWRITE_TAC[]) THEN
    SUBGOAL_THEN `(@l'. prime l' /\ ring_of_num q l' IN (p:A->bool)) = l`
       (fun th -> REWRITE_TAC[th]) THENL
    [MATCH_MP_TAC SELECT_UNIQUE THEN
    (X_GEN_TAC `l':num` THEN REWRITE_TAC[] THEN
      EQ_TAC THENL
       [ASM_SMT_TAC[PRIME_UNIQUE];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);
    MATCH_MP_TAC SELECT_UNIQUE THEN
    (X_GEN_TAC `c:complex` THEN REWRITE_TAC[] THEN
      EQ_TAC THENL
       [ALL_TAC;
        DISCH_THEN SUBST1_TAC THEN MAP_EVERY EXISTS_TAC [`a:int`; `n:num`] THEN
        ASM_REWRITE_TAC[]]) THEN
    DISCH_THEN(X_CHOOSE_THEN `a':int` (X_CHOOSE_THEN `n':num`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    (REWRITE_TAC[CEXP_EQ] THEN
      EXISTS_TAC `real_of_int a / &l pow n - real_of_int a' / &l pow n'`) THEN
    (CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[CX_MUL; CX_SUB] THEN CONV_TAC
      COMPLEX_RING]) THEN
    MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`;
                     `a * &(l EXP n') - a' * &(l EXP n):int`; `n + n':num`]
             PADIC_INTEGRAL_RATIONAL) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
       `ring_div q (ring_of_int q (a * &(l EXP n') - a' * &(l EXP n)))
          (ring_pow q (ring_of_num q l) (n + n')) =
        ring_sub q (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l)
          n))
         (ring_div q (ring_of_int q a') (ring_pow q (ring_of_num q l) n')):A`
       SUBST1_TAC THENL
    [(ASM_SIMP_TAC[SC_LEMMA1; RING_OF_INT; RING_POW; RING_OF_NUM] THEN
      ASM_SIMP_TAC[RING_OF_INT_SUB; RING_OF_INT_MUL; RING_OF_INT_OF_NUM;
                   RING_OF_NUM_EXP; RING_POW_ADD; RING_OF_NUM]);
    ASM_SIMP_TAC[RING_DIV; RING_OF_INT; RING_POW;
                   RING_OF_NUM] THEN
    MATCH_MP_TAC SC_LEMMA3 THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_DIV; RING_OF_INT;
                    RING_POW; RING_OF_NUM]];
    (MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC) THEN
    REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; REAL_POW_ADD;
                  GSYM REAL_OF_NUM_POW] THEN
    MATCH_MP_TAC(REAL_FIELD
       `~((u:real) = &0) /\ ~(w = &0) ==> (a * w - b * u) / (u * w) = a / u - b
         / w`) THEN
    ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ]]]) in
  let PRIME_EXISTS = prove
   (`!(q:A ring) p.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)})
    ==> ?l. prime l /\ ring_of_num q l IN p`,
    REPEAT STRIP_TAC THEN
    (MP_TAC(ISPECL [`q:A ring`; `p:A->bool`]
        RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; number_field];
        ALL_TAC]) THEN
    (RULE_ASSUM_TAC(REWRITE_RULE[ring_of_integers; SUBRING_GENERATED]) THEN
      ASM_REWRITE_TAC[ring_of_integers]) THEN
    (DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]) THEN
    (MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      REWRITE_TAC[IN_SING; NOT_IN_EMPTY; SING_SUBSET; EMPTY_SUBSET] THEN
      MESON_TAC[RING_OF_NUM; RING_OF_NUM_SUBRING_GENERATED])) in
  let PADIC_STANDARD_CHARACTER_INTEGRAL = prove
   (`!(q:A ring) p x.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    x IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
              {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                     b})
             (ring_carrier(adic_completion_ring (ring_of_integers q) p))
    ==> padic_standard_character q p x = Cx(&1)`,
    REPEAT STRIP_TAC THEN
    (MP_TAC(ISPECL [`q:A ring`; `p:A->bool`] PRIME_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC))
        THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`; `&0:int`;
         `0`; rand(lhs w)] PADIC_STANDARD_CHARACTER_EQ)) THEN
    (REWRITE_TAC[int_of_num_th; real_pow; REAL_DIV_1; COMPLEX_MUL_RZERO; CEXP_0]
      THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
    (MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
                     `p:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    (SUBGOAL_THEN
       `ring_homomorphism(adic_completion_ring (ring_of_integers q) p,
          fraction_ring(adic_completion_ring (ring_of_integers q) p))
         (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
           {b | ring_regular (adic_completion_ring (ring_of_integers (q:A ring))
             p)
                  b})` ASSUME_TAC THENL
       [SIMP_TAC[fraction_ring; RING_HOMOMORPHISM_FRACTIONATE;
                 RING_MULTSYS_REGULAR]; ALL_TAC]) THEN
    (REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[]) THEN
    ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; ring_pow; ring_div;
                   RING_INV_1; RING_MUL_LZERO; RING_1; RING_0] THEN
    ASSUM_LIST(fun ths -> REWRITE_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_0)
      ths)) THEN
    (FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP HOM_IMAGE (CONJ
        (find (can (MATCH_MP RING_HOMOMORPHISM_FRACTIONATE o K th) o concl)
          [th]) th)))
       ORELSE ALL_TAC) THEN
    ASM_SMT_TAC[HOM_IMAGE; RING_SUB_RZERO]) in
  let Z0 = prove
   (`!r:A ring. ring_0(fraction_ring r) IN
    IMAGE (ring_fractionate r {a | ring_regular r a}) (ring_carrier r)`,
    GEN_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_0(r:A ring)` THEN
    REWRITE_TAC[RING_0] THEN
    MP_TAC(ISPECL [`r:A ring`; `{a | ring_regular (r:A ring) a}`]
      RING_HOMOMORPHISM_FRACTIONATE) THEN
    REWRITE_TAC[RING_MULTSYS_REGULAR; GSYM fraction_ring] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th])) in
  let LEMMA_DATA = prove
   (`!k:A ring l:B ring h p P.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0(ring_of_integers k)}) /\
          prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
          ==> dedekind_domain(ring_of_integers k) /\
              dedekind_domain(ring_of_integers l) /\
              ring_monomorphism(ring_of_integers k,ring_of_integers l) h /\
              ~(P = {ring_0(ring_of_integers l)}) /\
              {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} = p /\
              ~(residue_degree (ring_of_integers k,ring_of_integers l) h P =
                0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      SMT_TAC[]]) in
  let LEMMA_TINT = prove
   (`!k:A ring l:B ring h p P y.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0(ring_of_integers k)}) /\
          prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
          y IN IMAGE (ring_fractionate
                       (adic_completion_ring (ring_of_integers l) P)
                       {a | ring_regular
                             (adic_completion_ring (ring_of_integers l) P) a})
                     (ring_carrier(adic_completion_ring (ring_of_integers l) P))
          ==> algebra_trace
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                fraction_ring(adic_completion_ring (ring_of_integers l) P))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p P) y IN
              IMAGE (ring_fractionate
                      (adic_completion_ring (ring_of_integers k) p)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers k) p) a})
                    (ring_carrier
                      (adic_completion_ring (ring_of_integers k) p))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      LEMMA_DATA) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                   `h:A->B`; `P:B->bool`; `p:A->bool`;
                   `x:num->B->bool`]
      DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MESON_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]) in
  let TLB = prove
   (`!(q:A ring) p l.
       number_field q /\ subfield_generated q {} = q /\
       prime_ideal (ring_of_integers q) p /\
       ~(p = {ring_0(ring_of_integers q)}) /\
       prime l /\ ring_of_num q l IN p
       ==> finite_adele_map (ring_of_integers q,q) I
            (ring_div q (ring_of_int q (&1)) (ring_pow q (ring_of_num q l) 1)) p
           IN ring_carrier(fraction_ring(adic_completion_ring
                                          (ring_of_integers q) p)) /\
           ~(padic_standard_character q p
              (finite_adele_map (ring_of_integers q,q) I
                (ring_div q (ring_of_int q (&1))
                  (ring_pow q (ring_of_num q l) 1)) p) = Cx(&1))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `!k. ~(ring_pow q (ring_of_num q l) k = ring_0 (q:A ring))`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
                   `p:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    ABBREV_TAC `x0 = ring_div q (ring_of_int q (&1))
                      (ring_pow q (ring_of_num q l) 1):A` THEN
    SUBGOAL_THEN `(x0:A) IN ring_carrier q` ASSUME_TAC THENL
     [EXPAND_TAC "x0" THEN MATCH_MP_TAC RING_DIV THEN
      ASM_SIMP_TAC[RING_OF_INT; RING_POW; RING_OF_NUM]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
      MATCH_MP_TAC(SMT[ring_homomorphism; SUBSET; IN_IMAGE]
       `!r s (f:A->B) x. ring_homomorphism(r,s) f /\ x IN ring_carrier r
                         ==> f x IN ring_carrier s`) THEN
      EXISTS_TAC `q:A ring` THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`; `&1:int`; `1`;
      `finite_adele_map (ring_of_integers q,q) I (x0:A) p`]
      PADIC_STANDARD_CHARACTER_EQ) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_REFL; Z0]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[int_of_num_th; REAL_POW_1] THEN
    SUBGOAL_THEN `!x. --(Cx(&2 * pi) * ii) * Cx x = ii * Cx(--(&2 * pi * x))`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[CX_NEG; CX_MUL] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[CEXP_EQ_1; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX; REAL_NEG_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `n = --(&1 / &l)` SUBST_ALL_TAC THENL
     [MP_TAC PI_POS THEN UNDISCH_TAC `--(&2 * pi * &1 / &l) = &2 * n * pi` THEN
      CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MP_TAC(SPEC `--(&1 / &l)` REAL_ABS_INTEGER_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&2 <= (&l:real)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LE; PRIME_GE_2]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &1 / &l /\ &1 / &l < &1` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_LDIV_EQ; REAL_LT_01;
                   REAL_ARITH `&2 <= (x:real) ==> &0 < x`] THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC]) in
  let CP1 = prove
   (`!(f:A->complex) s a c.
    a IN s /\ f a = c /\ (!x. x IN s /\ ~(x = a) ==> f x = Cx(&1))
    ==> cproduct s f = c`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `cproduct {a:A} f` THEN
    (CONJ_TAC THENL
       [MATCH_MP_TAC CPRODUCT_SUPERSET THEN REWRITE_TAC[SING_SUBSET;
                                                        EMPTY_SUBSET; IN_SING;
                                                        NOT_IN_EMPTY]
         THEN ASM_MESON_TAC[];
        ASM_REWRITE_TAC[CPRODUCT_SING]])) in
  let TR0 = prove
   (`!(h:A->B) k l. ring_homomorphism(k,l) h
                    ==> algebra_trace(k,l) h (ring_0 l) = ring_0 k`,
    (* Library/ring_det.ml *)
    ACCEPT_TAC ALGEBRA_TRACE_0) in
  let TLC = prove
   (`!(k:A ring) qq p pp y.
       number_field k /\ qq = subfield_generated k {} /\
       prime_ideal (ring_of_integers k) p /\
       ~(p = {ring_0(ring_of_integers k)}) /\
       pp = {x | x IN ring_carrier(ring_of_integers qq) /\ I x IN p} /\
       y IN ring_carrier(fraction_ring
                          (adic_completion_ring (ring_of_integers k) p))
       ==> standard_local_character k p y =
           padic_standard_character qq pp
            (algebra_trace
              (fraction_ring(adic_completion_ring (ring_of_integers qq) pp),
               fraction_ring(adic_completion_ring (ring_of_integers k) p))
              (adic_completion_field_hom (ring_of_integers qq,ring_of_integers
                k)
                I pp p) y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[standard_local_character; standard_adelic_character] THEN
    SUBGOAL_THEN
     `number_field (subfield_generated (k:A ring) {}) /\
      subfield_generated (subfield_generated k {}) {} =
      subfield_generated k {}`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED; SUBFIELD_GENERATED;
                   SUBFIELD_GENERATED_IDEMPOT];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(subfield_generated (k:A ring) {},k)
        I`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
      REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
      ALL_TAC] THEN
    ABBREV_TAC `q = subfield_generated (k:A ring) {}` THEN
    MP_TAC(ISPECL [`q:A ring`; `k:A ring`; `I:A->A`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `p0 = {x | x IN ring_carrier(ring_of_integers q) /\ (I:A->A) x IN p}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(p0 = {ring_0(q:A ring)})` ASSUME_TAC THENL
     [UNDISCH_TAC `~(p0 = {ring_0(ring_of_integers q:A ring)})` THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    ABBREV_TAC
     `t = algebra_trace
           (fraction_ring(adic_completion_ring (ring_of_integers q) p0),
            fraction_ring(adic_completion_ring (ring_of_integers k) p))
           (adic_completion_field_hom (ring_of_integers q,ring_of_integers k)
             (I:A->A) p0 p) y` THEN
    REWRITE_TAC[adelic_trace; rational_adelic_character] THEN
    MATCH_MP_TAC(COMPLEX_RING `x = Cx(&1) /\ y = c ==> x * y = c`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ_1 THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; INFINITE_ADELE_RING] THEN
      SUBGOAL_THEN
       `vsum (ring_homomorphism_extensions (q,k,complex_ring) ((I:A->A),g))
             (RESTRICTION (complex_embeddings (k:A ring)) (\g. Cx(&0))) =
        Cx(&0)`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `ring_homomorphism_extensions (q,k,complex_ring) ((I:A->A),g) SUBSET
          complex_embeddings (k:A ring)`
        ASSUME_TAC THENL
         [REWRITE_TAC[SUBSET; ring_homomorphism_extensions; complex_embeddings;
                      IN_ELIM_THM] THEN
          MESON_TAC[];
          ALL_TAC] THEN
        REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
        REWRITE_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
        REWRITE_TAC[RE_CX; COMPLEX_MUL_RZERO; CEXP_0]];
      ALL_TAC] THEN
    MATCH_MP_TAC CP1 THEN EXISTS_TAC `p0:A->bool` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RESTRICTION] THEN CONJ_TAC THENL
     [AP_TERM_TAC THEN
      TRANS_TAC EQ_TRANS
       `ring_sum (fraction_ring(adic_completion_ring (ring_of_integers q) p0))
          {P | prime_ideal (ring_of_integers k) P /\ IMAGE (I:A->A) p0 SUBSET P}
          (\P. if P = p then t
               else ring_0(fraction_ring
                            (adic_completion_ring (ring_of_integers q) p0)))`
                              THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `P:A->bool` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`q:A ring`; `k:A ring`; `I:A->A`; `p0:A->bool`;
                       `P:A->bool`] LEMMA_DATA) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC TR0 THEN
        MP_TAC(ISPECL [`q:A ring`; `k:A ring`; `I:A->A`; `p0:A->bool`;
                       `P:A->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[RING_SUM_DELTA] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        EXPAND_TAC "t" THEN REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]];
      X_GEN_TAC `p':A->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC PADIC_STANDARD_CHARACTER_INTEGRAL THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_SUM THEN
      REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS; IN_ELIM_THM] THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`q:A ring`; `k:A ring`; `I:A->A`; `p':A->bool`;
                     `P:A->bool`] LEMMA_DATA) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC LEMMA_TINT THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(P:A->bool = p)` (fun th -> REWRITE_TAC[th; Z0]) THEN
      DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[]]) in
  prove
   (`!(k:A ring) p.
       number_field k /\ prime_ideal (ring_of_integers k) p /\
       ~(p = {ring_0(ring_of_integers k)})
       ==> ?y. y IN ring_carrier
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) p)) /\
               ~(standard_local_character k p y = Cx(&1))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `number_field (subfield_generated (k:A ring) {}) /\
      subfield_generated (subfield_generated k {}) {} =
      subfield_generated k {}`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED; SUBFIELD_GENERATED;
                   SUBFIELD_GENERATED_IDEMPOT];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(subfield_generated (k:A ring) {},k)
        I`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
      REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
      ALL_TAC] THEN
    ABBREV_TAC `q = subfield_generated (k:A ring) {}` THEN
    MP_TAC(ISPECL [`q:A ring`; `k:A ring`; `I:A->A`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `p0 = {x | x IN ring_carrier(ring_of_integers q) /\ (I:A->A) x IN p}` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`q:A ring`; `p0:A->bool`] PRIME_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC)
      THEN
    MP_TAC(ISPECL [`q:A ring`; `p0:A->bool`; `l:num`] TLB) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `t0 = finite_adele_map (ring_of_integers q,q) (I:A->A)
            (ring_div q (ring_of_int q (&1)) (ring_pow q (ring_of_num q l) 1))
            p0` THEN
    STRIP_TAC THEN
    MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
                   `p0:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`;
                   `p:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(p0 = {ring_0(q:A ring)})` ASSUME_TAC THENL
     [UNDISCH_TAC `~(p0 = {ring_0(ring_of_integers q:A ring)})` THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`q:A ring`; `k:A ring`; `I:A->A`; `p0:A->bool`;
                   `p:A->bool`] NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`q:A ring`; `k:A ring`; `I:A->A`; `p0:A->bool`;
                   `p:A->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers q:A ring`; `ring_of_integers k:A ring`;
      `I:A->A`; `p:A->bool`; `p0:A->bool`;
      `ramification_index (ring_of_integers q,ring_of_integers k) (I:A->A) p`;
      `residue_degree (ring_of_integers q,ring_of_integers k) (I:A->A) p`;
      `fraction_ring(adic_completion_ring (ring_of_integers q) (p0:A->bool))`;
      `fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`;
      `adic_completion_field_hom (ring_of_integers q,ring_of_integers k)
         (I:A->A) p0 p`] DEDEKIND_ADIC_COMPLETION_EXTENSION_DEGREE) THEN
    ASM_REWRITE_TAC[adic_completion_field_hom] THEN
    REWRITE_TAC[GSYM adic_completion_field_hom] THEN STRIP_TAC THEN
    ABBREV_TAC
     `h = adic_completion_field_hom (ring_of_integers q,ring_of_integers k)
            (I:A->A) p0 p` THEN
    SUBGOAL_THEN
     `field_extension
       (fraction_ring(adic_completion_ring (ring_of_integers q) p0),
        fraction_ring(adic_completion_ring (ring_of_integers k) p))
       (h:((num->A->bool)#(num->A->bool)->bool)->
          ((num->A->bool)#(num->A->bool)->bool))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_extension
       (fraction_ring(adic_completion_ring (ring_of_integers q) p0),
        fraction_ring(adic_completion_ring (ring_of_integers k) p))
       (h:((num->A->bool)#(num->A->bool)->bool)->
          ((num->A->bool)#(num->A->bool)->bool))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:((num->A->bool)#(num->A->bool)->bool)->
          ((num->A->bool)#(num->A->bool)->bool)`;
       `fraction_ring(adic_completion_ring (ring_of_integers q) (p0:A->bool))`;
       `fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`]
       EXTENSION_DEGREE_EQ_0) THEN
      ASM_REWRITE_TAC[MULT_EQ_0] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:((num->A->bool)#(num->A->bool)->bool)->
          ((num->A->bool)#(num->A->bool)->bool)`;
       `fraction_ring(adic_completion_ring (ring_of_integers q) (p0:A->bool))`;
       `fraction_ring(adic_completion_ring (ring_of_integers k) (p:A->bool))`]
       ALGEBRA_TRACE_SURJECTIVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
      SUBGOAL_THEN `ring_char(q:A ring) = 0` MP_TAC THENL
       [ASM_SMT_TAC[number_field]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `t0:(num->A->bool)#(num->A->bool)->bool` o
      REWRITE_RULE[EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:(num->A->bool)#(num->A->bool)->bool` THEN ASM_REWRITE_TAC[]
      THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A ring`; `p:A->bool`; `p0:A->bool`;
                   `y:(num->A->bool)#(num->A->bool)->bool`] TLC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check (fun th -> lhs(concl th) =
        `t0:(num->A->bool)#(num->A->bool)->bool`)) THEN
    ASM_REWRITE_TAC[]);;
