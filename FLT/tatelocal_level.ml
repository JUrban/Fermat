(* ========================================================================= *)
(* The level of the standard local additive character of Q_p: for every      *)
(* prime p of Z, psi_p is 1 on the integers Z_p and not 1 on p^-1 Z_p, so    *)
(* its level (additive_character_level, for any uniformizer p0) is 0.        *)
(* ========================================================================= *)

needs "FLT/tatelocal_conductor.ml";;

(* L1: additive_character_level (k,nv,p0) (standard_local_character          *)
(* rational_field p) = &0 for the p-adic completion k of Q, nv its           *)
(* normalized absolute value and any p0 with nv p0 = 1 / N(p).               *)

let ADDITIVE_CHARACTER_LEVEL_STANDARD_LOCAL_CHARACTER_RATIONAL =
  (* local copies: FLT/tatelocal_psi.ml (STANDARD_LOCAL_CHARACTER_NE_ONE) *)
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
  (* local copies: FLT/principalseries_span.ml *)
  let PS_QP1 = prove
   (`!(K:A ring) r p k nv.
       number_field K /\ r = ring_of_integers K /\
       prime_ideal r p /\ ~(p = {ring_0 r}) /\
       k = fraction_ring(adic_completion_ring r p) /\
       (!x. nv x =
            if x = ring_0 k then &0
            else &(ideal_norm r p) zpow
                 --(dedekind_valuation (adic_completion_ring r p,k)
                     (ring_fractionate (adic_completion_ring r p)
                       {a | ring_regular (adic_completion_ring r p) a})
                     (ideal_generated (adic_completion_ring r p)
                       (IMAGE (adic_completion_ring_map r p) p))
                     x))
       ==> field k /\
           (!x. x IN ring_carrier k
                ==> &0 <= nv x /\ (nv x = &0 <=> x = ring_0 k)) /\
           (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                  ==> nv(ring_mul k x y) = nv x * nv y) /\
           (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                  ==> nv(ring_add k x y) <= max (nv x) (nv y)) /\
           compact_in
            (mtopology(metric(ring_carrier k,\(x,y). nv(ring_sub k x y))))
            {x | x IN ring_carrier k /\ nv x <= &1} /\
           &1 < (&(ideal_norm r p):real) /\
           FINITE(ring_carrier(quotient_ring r p))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain (r:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(ring_carrier(quotient_ring (r:A ring) p))`
     ASSUME_TAC THENL
     [UNDISCH_TAC `~(p = {ring_0(r:A ring)})` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
      ASM_SMT_TAC[PRIME_IMP_RING_IDEAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 < (&(ideal_norm (r:A ring) p):real)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN MATCH_MP_TAC IDEAL_NORM_GT_1 THEN
      UNDISCH_TAC `prime_ideal (r:A ring) p` THEN
      SIMP_TAC[prime_ideal; proper_ideal; PSUBSET] THEN
      DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th = `r:A ring = ring_of_integers K`)) THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `field(k:((num->A->bool)#(num->A->bool)->bool)ring)`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[FRACTION_FIELD; DVR_IMP_DEDEKIND;
                   DEDEKIND_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `p:A->bool`; `k:((num->A->bool)#(num->A->bool)->bool)ring`;
      `ring_fractionate (adic_completion_ring r p)
         {a | ring_regular (adic_completion_ring (r:A ring) p) a}`;
      `ideal_generated (adic_completion_ring r p)
         (IMAGE (adic_completion_ring_map (r:A ring) p) p)`;
      `(&(ideal_norm (r:A ring) p):real)`;
      `nv:((num->A->bool)#(num->A->bool)->bool)->real`]
     DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
     [ASSUME `FINITE(ring_carrier(quotient_ring (r:A ring) p))`]) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      let t = snd(strip_forall(concl th)) in
      is_eq t &&
      (let l = lhs t in is_var l || is_comb l && is_var(rator l))))) THEN
    SUBGOAL_THEN `absolute_value (k:((num->A->bool)#(num->A->bool)->bool)ring)
      nv`
     ASSUME_TAC THENL
     [MATCH_MP_TAC NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE THEN FIRST_ASSUM
       ACCEPT_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `nonarchimedean_absolute_value
      (k:((num->A->bool)#(num->A->bool)->bool)ring) nv` THEN
    REWRITE_TAC[nonarchimedean_absolute_value; absolute_value] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM absolute_value_metric] THEN
    SUBGOAL_THEN `{x | x IN ring_carrier k /\ nv x <= &1} =
                  mcball (absolute_value_metric k nv)
                    (ring_0 (k:((num->A->bool)#(num->A->bool)->bool)ring),&1)`
     SUBST1_TAC THENL
     [ASM_SIMP_TAC[EXTENSION; IN_ELIM_THM; mcball; ABSOLUTE_VALUE_METRIC_FIELD;
       RING_0;
                   RING_SUB_LZERO; ABSOLUTE_VALUE_NEG] THEN
      X_GEN_TAC `x:(num->A->bool)#(num->A->bool)->bool` THEN
      ASM_CASES_TAC
       `(x:(num->A->bool)#(num->A->bool)->bool) IN ring_carrier k` THEN
      ASM_SIMP_TAC[RING_SUB_LZERO; ABSOLUTE_VALUE_NEG];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      name_of(fst(strip_comb(rhs(concl th)))) = "mcball")) THEN
    FIRST_ASSUM ACCEPT_TAC) in
  let PS_A = `adic_completion_ring (r:A ring) p` in
  let PS_JP = `ring_fractionate (adic_completion_ring (r:A ring) p)
                  {a | ring_regular (adic_completion_ring r p) a}` in
  let PS_MP = `ideal_generated (adic_completion_ring (r:A ring) p)
                  (IMAGE (adic_completion_ring_map r p) p)` in
  let PS_T = `adic_completion_ring_map (r:A ring) p a` in
  let PS_UNIF = prove
   (`!(r:A ring) p k nv.
       dedekind_domain r /\ prime_ideal r p /\ ~(p = {ring_0 r}) /\
       k = fraction_ring(adic_completion_ring r p) /\
       (!x. nv x =
            if x = ring_0 k then &0
            else &(ideal_norm r p) zpow
                 --(dedekind_valuation (adic_completion_ring r p,k)
                     (ring_fractionate (adic_completion_ring r p)
                       {a | ring_regular (adic_completion_ring r p) a})
                     (ideal_generated (adic_completion_ring r p)
                       (IMAGE (adic_completion_ring_map r p) p))
                     x))
       ==> ?p0. p0 IN ring_carrier k /\ nv p0 = inv(&(ideal_norm r p))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] DEDEKIND_EXISTS_UNIFORMIZER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ ~(a = ring_0 r)` STRIP_ASSUME_TAC
      THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(ring_0 r IN ideal_pow (r:A ring) p 2)` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `a:A`]
      DEDEKIND_ADIC_COMPLETION_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `adic_completion_ring_map (r:A ring) p a IN
        ring_carrier(adic_completion_ring r p) /\
      ~(adic_completion_ring_map (r:A ring) p a =
        ring_0(adic_completion_ring r p))`
     STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (can (term_match []
        `ring_monomorphism(r:A ring,s:B ring) h`) o concl)) THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `prime_ideal (adic_completion_ring (r:A ring) p)
        (ideal_generated (adic_completion_ring r p)
          (IMAGE (adic_completion_ring_map r p) p)) /\
      ~(ideal_generated (adic_completion_ring (r:A ring) p)
          (IMAGE (adic_completion_ring_map r p) p) =
        {ring_0(adic_completion_ring r p)}) /\
      dedekind_domain(adic_completion_ring (r:A ring) p)`
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; DVR_IMP_DEDEKIND] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      DISCH_THEN(MP_TAC o SPEC `adic_completion_ring_map (r:A ring) p a` o
        REWRITE_RULE[EXTENSION]) THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_INC_GEN; IN_SING; NOT_IN_EMPTY; SUBSET;
                   IN_SING; NOT_IN_EMPTY];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_fractionate (adic_completion_ring (r:A ring) p)
        {a | ring_regular (adic_completion_ring r p) a}
        (adic_completion_ring_map r p a) IN
        ring_carrier(fraction_ring(adic_completion_ring r p)) /\
      ~(ring_fractionate (adic_completion_ring (r:A ring) p)
        {a | ring_regular (adic_completion_ring r p) a}
        (adic_completion_ring_map r p a) =
        ring_0(fraction_ring(adic_completion_ring r p)))`
     STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `adic_completion_ring (r:A ring) p`
        RING_MONOMORPHISM_FRACTIONATE) THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [PS_A; `fraction_ring(adic_completion_ring (r:A ring) p)`;
                   PS_JP; PS_MP; PS_T] DEDEKIND_VALUATION_IMAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE]; ALL_TAC]
      THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) &&
       can (term_match [] `ideal_generated (s:B ring) {x}`) (lhs(concl th))
       then REWRITE_TAC[th] else NO_TAC) THEN
    ASM_SIMP_TAC[IDEAL_VALUATION_PRIME] THEN DISCH_TAC THEN
    EXISTS_TAC (mk_comb(PS_JP, PS_T)) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_1]) in
  let PS_QP2 = prove
   (`!(r:A ring) p k nv.
       dedekind_domain r /\ prime_ideal r p /\ ~(p = {ring_0 r}) /\
       &1 < (&(ideal_norm r p):real) /\
       k = fraction_ring(adic_completion_ring r p) /\
       (!x. nv x =
            if x = ring_0 k then &0
            else &(ideal_norm r p) zpow
                 --(dedekind_valuation (adic_completion_ring r p,k)
                     (ring_fractionate (adic_completion_ring r p)
                       {a | ring_regular (adic_completion_ring r p) a})
                     (ideal_generated (adic_completion_ring r p)
                       (IMAGE (adic_completion_ring_map r p) p))
                     x))
       ==> ?p0. p0 IN ring_carrier k /\ nv p0 = inv(&(ideal_norm r p)) /\
                &0 < nv p0 /\ nv p0 < &1 /\
                (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                     ==> ?m. nv x = nv p0 zpow m)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_var(lhs(concl th)))) THEN
    MP_TAC(SPECL [`r:A ring`; `p:A->bool`;
                  `fraction_ring(adic_completion_ring (r:A ring) p)`;
                  `nv:((num->A->bool)#(num->A->bool)->bool)->real`]
      PS_UNIF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `p0:(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `p0:(num->A->bool)#(num->A->bool)->bool` THEN
    UNDISCH_TAC `nv(p0:(num->A->bool)#(num->A->bool)->bool) =
                 (inv(&(ideal_norm (r:A ring) p)):real)` THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_INV_LT_1;
                   REAL_ARITH `&1 < (x:real) ==> &0 < x`];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[REAL_INV_LT_1]; ALL_TAC] THEN
    X_GEN_TAC `x:(num->A->bool)#(num->A->bool)->bool` THEN STRIP_TAC THEN
    EXISTS_TAC
     `dedekind_valuation (adic_completion_ring (r:A ring) p,
                          fraction_ring(adic_completion_ring r p))
       (ring_fractionate (adic_completion_ring r p)
         {a | ring_regular (adic_completion_ring r p) a})
       (ideal_generated (adic_completion_ring r p)
         (IMAGE (adic_completion_ring_map r p) p))
       (x:(num->A->bool)#(num->A->bool)->bool)` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_INV]) in
  let PS_ZLT = prove
   (`!x n. &1 < x ==> (x zpow --n < &1 <=> &0 < n)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `x zpow &0 = &1`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THENL
     [REWRITE_TAC[REAL_ZPOW_NUM; real_pow]; ALL_TAC] THEN
    ASM_CASES_TAC `&0 < (n:int)` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC REAL_ZPOW_MONO_LT THEN ASM_REWRITE_TAC[] THEN
      ASM_INT_ARITH_TAC;
      REWRITE_TAC[REAL_NOT_LT] THEN MATCH_MP_TAC REAL_ZPOW_MONO THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_INT_ARITH_TAC]]) in
  let PS_LT1 = prove
   (`!(r:A ring) p k nv.
       dedekind_domain r /\ prime_ideal r p /\ ~(p = {ring_0 r}) /\
       &1 < (&(ideal_norm r p):real) /\
       k = fraction_ring(adic_completion_ring r p) /\
       (!x. nv x =
            if x = ring_0 k then &0
            else &(ideal_norm r p) zpow
                 --(dedekind_valuation (adic_completion_ring r p,k)
                     (ring_fractionate (adic_completion_ring r p)
                       {a | ring_regular (adic_completion_ring r p) a})
                     (ideal_generated (adic_completion_ring r p)
                       (IMAGE (adic_completion_ring_map r p) p))
                     x))
       ==> !z. z IN ring_carrier(adic_completion_ring r p)
               ==> (nv(ring_fractionate (adic_completion_ring r p)
                        {a | ring_regular (adic_completion_ring r p) a} z) < &1
                    <=> z IN ideal_generated (adic_completion_ring r p)
                           (IMAGE (adic_completion_ring_map r p) p))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] DEDEKIND_EXISTS_UNIFORMIZER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_var(lhs(concl th)))) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ ~(a = ring_0 r)` STRIP_ASSUME_TAC
      THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(ring_0 r IN ideal_pow (r:A ring) p 2)` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `a:A`]
      DEDEKIND_ADIC_COMPLETION_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `adic_completion_ring_map (r:A ring) p a IN
        ring_carrier(adic_completion_ring r p) /\
      ~(adic_completion_ring_map (r:A ring) p a =
        ring_0(adic_completion_ring r p))`
     STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (can (term_match []
        `ring_monomorphism(r:A ring,s:B ring) h`) o concl)) THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `prime_ideal (adic_completion_ring (r:A ring) p)
        (ideal_generated (adic_completion_ring r p)
          (IMAGE (adic_completion_ring_map r p) p)) /\
      ~(ideal_generated (adic_completion_ring (r:A ring) p)
          (IMAGE (adic_completion_ring_map r p) p) =
        {ring_0(adic_completion_ring r p)}) /\
      dedekind_domain(adic_completion_ring (r:A ring) p)`
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; DVR_IMP_DEDEKIND] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      DISCH_THEN(MP_TAC o SPEC `adic_completion_ring_map (r:A ring) p a` o
        REWRITE_RULE[EXTENSION]) THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_INC_GEN; IN_SING; NOT_IN_EMPTY; SUBSET;
                   IN_SING; NOT_IN_EMPTY];
      ALL_TAC] THEN
    X_GEN_TAC `z:num->A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `z = ring_0(adic_completion_ring (r:A ring) p)` THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN
      MP_TAC(ISPEC `adic_completion_ring (r:A ring) p`
        RING_MONOMORPHISM_FRACTIONATE) THEN
      DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_fractionate (adic_completion_ring (r:A ring) p)
        {a | ring_regular (adic_completion_ring r p) a} z =
        ring_0(fraction_ring(adic_completion_ring r p)))`
     ASSUME_TAC THENL
     [MP_TAC(ISPEC `adic_completion_ring (r:A ring) p`
        RING_MONOMORPHISM_FRACTIONATE) THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [PS_A; `fraction_ring(adic_completion_ring (r:A ring) p)`;
                   PS_JP; PS_MP; `z:num->A->bool`]
      DEDEKIND_VALUATION_PRIME_IDEAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE]; ALL_TAC]
      THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[PS_ZLT]) in
  let PS_O = prove
   (`!(r:A ring) p k nv.
       dedekind_domain r /\ prime_ideal r p /\ ~(p = {ring_0 r}) /\
       &1 < (&(ideal_norm r p):real) /\
       k = fraction_ring(adic_completion_ring r p) /\
       (!x. nv x =
            if x = ring_0 k then &0
            else &(ideal_norm r p) zpow
                 --(dedekind_valuation (adic_completion_ring r p,k)
                     (ring_fractionate (adic_completion_ring r p)
                       {a | ring_regular (adic_completion_ring r p) a})
                     (ideal_generated (adic_completion_ring r p)
                       (IMAGE (adic_completion_ring_map r p) p))
                     x))
       ==> {x | x IN ring_carrier k /\ nv x <= &1} =
           IMAGE (ring_fractionate (adic_completion_ring r p)
                   {a | ring_regular (adic_completion_ring r p) a})
                 (ring_carrier(adic_completion_ring r p))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `field(k:((num->A->bool)#(num->A->bool)->bool)ring)`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[FRACTION_FIELD; DVR_IMP_DEDEKIND;
                   DEDEKIND_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `p:A->bool`; `k:((num->A->bool)#(num->A->bool)->bool)ring`;
      `ring_fractionate (adic_completion_ring r p)
         {a | ring_regular (adic_completion_ring (r:A ring) p) a}`;
      `ideal_generated (adic_completion_ring r p)
         (IMAGE (adic_completion_ring_map (r:A ring) p) p)`;
      `(&(ideal_norm (r:A ring) p):real)`;
      `nv:((num->A->bool)#(num->A->bool)->bool)->real`]
     DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      let t = snd(strip_forall(concl th)) in
      is_eq t &&
      (let l = lhs t in is_var l || is_comb l && is_var(rator l))))) THEN
    SUBGOAL_THEN `absolute_value (k:((num->A->bool)#(num->A->bool)->bool)ring)
      nv`
     ASSUME_TAC THENL
     [MATCH_MP_TAC NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE THEN FIRST_ASSUM
       ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      name_of(fst(strip_comb(rhs(concl th)))) = "mcball")) THEN
    ASM_SIMP_TAC[EXTENSION; IN_ELIM_THM; mcball; ABSOLUTE_VALUE_METRIC_FIELD; RING_0;
                 RING_SUB_LZERO; ABSOLUTE_VALUE_NEG] THEN
    X_GEN_TAC `x:(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_CASES_TAC
     `(x:(num->A->bool)#(num->A->bool)->bool) IN ring_carrier k` THEN
    ASM_SIMP_TAC[RING_SUB_LZERO; ABSOLUTE_VALUE_NEG]) in
  (* local copies: FLT/adelicfourier.ml and FLT/tatelocal_psi.ml *)
  let QP0 = prove
   (`subfield_generated rational_field {} = rational_field`,
    (* Library/rational_field.ml *)
    ACCEPT_TAC SUBFIELD_GENERATED_RATIONAL_FIELD_EMPTY) in
  let QPRIME = prove
   (`subfield_generated rational_field {} =
     rational_field`,
    GEN_REWRITE_TAC RAND_CONV [GSYM QP0] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; EMPTY_SUBSET; SING_SUBSET] THEN
    REWRITE_TAC[QP0; RING_0]) in
  let PQ = prove
   (`!v p. prime_ideal (ring_of_integers rational_field) v /\ prime p /\
           &p IN v
           ==> !z. z IN v <=> ?k. integer k /\ z = &p * k`,
    (* Library/rational_field.ml *)
    ACCEPT_TAC RING_OF_INTEGERS_RATIONAL_FIELD_PRIME_IDEAL) in
  let PGEN = prove
   (`!p l. prime_ideal (ring_of_integers rational_field) p /\ prime l /\ &l IN p
           ==> p = ideal_generated (ring_of_integers rational_field) {&l}`,
    (* Library/rational_field.ml *)
    ACCEPT_TAC RING_OF_INTEGERS_RATIONAL_FIELD_PRIME_IDEAL_GENERATED) in
  let LV_ALG = prove
   (`!(k:B ring) (nv:B->real) (f:real->B) y z q.
     field k /\ ring_homomorphism(rational_field,k) f /\
     (!x y. x IN ring_carrier k /\ y IN ring_carrier k
            ==> nv(ring_mul k x y) = nv x * nv y) /\
     (!x. x IN ring_carrier k ==> (nv x = &0 <=> x = ring_0 k)) /\
     rational y /\ rational z /\ y * z = &1 /\ nv(f z) = inv q /\ ~(q = &0)
     ==> nv(f y) = q`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `ring_homomorphism(rational_field,k) (f:real->B)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(nv:B->real)(ring_mul k ((f:real->B) y) (f z)) =
                  nv(ring_1 k)` ASSUME_TAC THENL
     [AP_TERM_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(nv:B->real)(ring_mul k ((f:real->B) y) (f z)) =
                  nv(f y) * nv(f z)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(nv:B->real)(ring_1 k) = nv(ring_1 k) * nv(ring_1 k)`
      ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_1; RING_MUL_LID]; ALL_TAC] THEN
    SUBGOAL_THEN `~((nv:B->real)(ring_1 k) = &0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_1; field]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(q = &0:real)`; `(nv:B->real)((f:real->B) z) = inv q`;
      `(nv:B->real)(ring_mul k ((f:real->B) y) (f z)) = nv(ring_1 k)`;
      `(nv:B->real)(ring_mul k ((f:real->B) y) (f z)) = nv(f y) * nv(f z)`;
      `(nv:B->real)(ring_1 k) = nv(ring_1 k) * nv(ring_1 k)`;
      `~((nv:B->real)(ring_1 k) = &0)`] THEN
    CONV_TAC REAL_FIELD) in
  let LV_NVY = prove
   (`!p k nv l.
     prime_ideal (ring_of_integers rational_field) p /\
     ~(p = {ring_0 (ring_of_integers rational_field)}) /\
     k = fraction_ring(adic_completion_ring (ring_of_integers rational_field)
       p) /\
     (!x. nv x =
          if x = ring_0 k then &0
          else &(ideal_norm (ring_of_integers rational_field) p) zpow
               --(dedekind_valuation ((adic_completion_ring (ring_of_integers
                 rational_field) p),k) (ring_fractionate (adic_completion_ring
                 (ring_of_integers rational_field) p) {a | ring_regular
                 (adic_completion_ring (ring_of_integers rational_field) p) a})
                   (ideal_generated (adic_completion_ring (ring_of_integers
                     rational_field) p) (IMAGE (adic_completion_ring_map
                     (ring_of_integers rational_field) p) p))
                   x)) /\
     prime l /\ ring_of_num rational_field l IN p
     ==> nv (finite_adele_map (ring_of_integers rational_field,rational_field) I
              (ring_div rational_field (ring_of_int rational_field (&1))
                (ring_pow rational_field (ring_of_num rational_field l) 1)) p) =
         &(ideal_norm (ring_of_integers rational_field) p)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    MP_TAC(ISPECL [`rational_field`; `(ring_of_integers rational_field)`;
      `p:real->bool`; `(fraction_ring (adic_completion_ring (ring_of_integers
      rational_field) p))`;
                   `nv:((num->real->bool)#(num->real->bool)->bool)->real`]
                     PS_QP1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT]; STRIP_TAC] THEN
    MP_TAC(ISPEC `rational_field` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `rational_field`;
      `I:real->real`; `p:real->bool`]
           DEDEKIND_ADIC_COMPLETION_FIELD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[I_THM] THEN STRIP_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RATIONAL_FIELD_OPS]) THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `prime l` THEN MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `rational(&l)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `l:num`] RING_OF_NUM) THEN
      REWRITE_TAC[RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&l:real) IN ring_carrier (ring_of_integers rational_field)`
      ASSUME_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_div rational_field (ring_of_int rational_field (&1))
         (ring_pow rational_field (ring_of_num rational_field l) 1) = inv(&l)`
      SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RATIONAL_FIELD_OPS; REAL_POW_1;
                   real_div; REAL_MUL_LID]; ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_adele_map (ring_of_integers rational_field,rational_field) I
        (inv(&l)) p = (fraction_field_map (ring_of_integers
          rational_field,rational_field) I
        (fraction_ring (adic_completion_ring (ring_of_integers rational_field)
          p))
        (ring_fractionate (adic_completion_ring (ring_of_integers
          rational_field) p)
          {a | ring_regular (adic_completion_ring (ring_of_integers
            rational_field) p) a} o
         adic_completion_ring_map (ring_of_integers rational_field) p))
           (inv(&l))` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `rational(&0)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `0`] RING_OF_NUM) THEN
      REWRITE_TAC[RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((fraction_field_map (ring_of_integers
      rational_field,rational_field) I
        (fraction_ring (adic_completion_ring (ring_of_integers rational_field)
          p))
        (ring_fractionate (adic_completion_ring (ring_of_integers
          rational_field) p)
          {a | ring_regular (adic_completion_ring (ring_of_integers
            rational_field) p) a} o
         adic_completion_ring_map (ring_of_integers rational_field) p)) (&l) =
           ring_0 (fraction_ring (adic_completion_ring (ring_of_integers
           rational_field) p)))` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_monomorphism(rational_field,(fraction_ring
       (adic_completion_ring (ring_of_integers rational_field) p)))
       (fraction_field_map (ring_of_integers rational_field,rational_field) I
        (fraction_ring (adic_completion_ring (ring_of_integers rational_field)
          p))
        (ring_fractionate (adic_completion_ring (ring_of_integers
          rational_field) p)
          {a | ring_regular (adic_completion_ring (ring_of_integers
            rational_field) p) a} o
         adic_completion_ring_map (ring_of_integers rational_field) p))` THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
      STRIP_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `(&l:real) = &0` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[REAL_OF_NUM_EQ]]; ALL_TAC] THEN
    SUBGOAL_THEN `(nv:((num->real->bool)#(num->real->bool)->bool)->real)
      ((fraction_field_map (ring_of_integers rational_field,rational_field) I
        (fraction_ring (adic_completion_ring (ring_of_integers rational_field)
          p))
        (ring_fractionate (adic_completion_ring (ring_of_integers
          rational_field) p)
          {a | ring_regular (adic_completion_ring (ring_of_integers
            rational_field) p) a} o
         adic_completion_ring_map (ring_of_integers rational_field) p)) (&l))
           = inv(&(ideal_norm (ring_of_integers rational_field) p))`
      ASSUME_TAC THENL
     [SUBGOAL_THEN `(fraction_field_map (ring_of_integers
       rational_field,rational_field) I
        (fraction_ring (adic_completion_ring (ring_of_integers rational_field)
          p))
        (ring_fractionate (adic_completion_ring (ring_of_integers
          rational_field) p)
          {a | ring_regular (adic_completion_ring (ring_of_integers
            rational_field) p) a} o
         adic_completion_ring_map (ring_of_integers rational_field) p)) (&l) =
           ring_fractionate (adic_completion_ring (ring_of_integers
           rational_field) p) {a | ring_regular (adic_completion_ring
           (ring_of_integers rational_field) p) a}
                      (adic_completion_ring_map (ring_of_integers
                        rational_field) p (&l))` SUBST_ALL_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `p:real->bool`;
        `&l:real`]
        DEDEKIND_ADIC_COMPLETION_VALUATION_FRACTIONATE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[RING_OF_INTEGERS; RATIONAL_FIELD_CLAUSES; REAL_OF_NUM_EQ]
          THEN
        ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MP_TAC(SPECL [`p:real->bool`; `l:num`] PGEN) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o SYM)] THEN
      MP_TAC(ISPECL [`(ring_of_integers rational_field)`; `p:real->bool`;
        `p:real->bool`]
        IDEAL_VALUATION_PRIME) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_1];
      ALL_TAC] THEN
    MATCH_MP_TAC LV_ALG THEN EXISTS_TAC `(fraction_ring (adic_completion_ring
      (ring_of_integers rational_field) p))` THEN EXISTS_TAC `&l:real` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun th -> MESON_TAC[th]);
      MP_TAC(ISPECL [`rational_field`; `&l:real`] RING_INV) THEN
      ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REWRITE_TAC[REAL_OF_NUM_EQ];
      FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `&1 < &(ideal_norm (ring_of_integers rational_field)
        p):real` THEN REAL_ARITH_TAC]) in
  let LV_LV = prove
   (`!(k:A ring) (nv:A->real) p0 (psi:A->complex).
       &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ nv x <= &1 ==> psi x = Cx(&1)) /\
       (?y0. y0 IN ring_carrier k /\ nv y0 <= inv(nv p0) /\
             ~(psi y0 = Cx(&1)))
       ==> additive_character_level (k,nv,p0) psi = (&0:int)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= inv((nv:A->real) p0)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier (k:A ring) /\
          (nv:A->real) x <= inv(nv p0) zpow (&0:int)
          ==> (psi:A->complex) x = Cx(&1)`
     ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ZPOW_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!m:int. (!x. x IN ring_carrier (k:A ring) /\
                   (nv:A->real) x <= inv(nv p0) zpow m
                   ==> (psi:A->complex) x = Cx(&1))
              ==> m <= &0`
     ASSUME_TAC THENL
     [X_GEN_TAC `m:int` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
      UNDISCH_TAC `~((psi:A->complex) y0 = Cx(&1))` THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> free_in `m:int` (concl th)))
      THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv((nv:A->real) p0)` THEN
      ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_ZPOW_1] THEN
      MATCH_MP_TAC REAL_ZPOW_MONO THEN ASM_REWRITE_TAC[] THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[additive_character_level] THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `n:int` THEN BETA_TAC THEN
    EQ_TAC THENL
     [STRIP_TAC THEN REWRITE_TAC[GSYM INT_LE_ANTISYM] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]) in
  let LV_L1C = prove
   (`!r p k nv p0.
     r = ring_of_integers rational_field /\
         prime_ideal r p /\ ~(p = {ring_0 r}) /\
         k = fraction_ring(adic_completion_ring r p) /\
         (!x. nv x =
              if x = ring_0 k then &0
              else &(ideal_norm r p) zpow
                   --(dedekind_valuation (adic_completion_ring r p,k)
                       (ring_fractionate (adic_completion_ring r p)
                         {a | ring_regular (adic_completion_ring r p) a})
                       (ideal_generated (adic_completion_ring r p)
                         (IMAGE (adic_completion_ring_map r p) p))
                       x)) /\
         p0 IN ring_carrier k /\ nv p0 = inv(&(ideal_norm r p):real) /\
         (?y0. y0 IN ring_carrier k /\ nv y0 <= &(ideal_norm r p) /\
               ~(standard_local_character rational_field p y0 = Cx(&1)))
         ==> additive_character_level (k,nv,p0)
               (standard_local_character rational_field p) = (&0:int)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `r:real ring = ring_of_integers rational_field`)) THEN
    MP_TAC(ISPECL [`rational_field`; `ring_of_integers rational_field`;
                   `p:real->bool`;
                     `k:((num->real->bool)#(num->real->bool)->bool) ring`;
                     `nv:((num->real->bool)#(num->real->bool)->bool)->real`]
           PS_QP1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `p:real->bool`;
                   `k:((num->real->bool)#(num->real->bool)->bool) ring`;
                     `nv:((num->real->bool)#(num->real->bool)->bool)->real`]
                     PS_O) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
                   NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN DISCH_TAC] THEN
    SUBGOAL_THEN
     `inv((nv:((num->real->bool)#(num->real->bool)->bool)->real) p0) =
      &(ideal_norm (ring_of_integers rational_field) p)` ASSUME_TAC THENL
     [UNDISCH_TAC `(nv:((num->real->bool)#(num->real->bool)->bool)->real) p0 =
                   inv(&(ideal_norm (ring_of_integers rational_field) p))` THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_INV_INV]; ALL_TAC] THEN
    MATCH_MP_TAC LV_LV THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(nv:((num->real->bool)#(num->real->bool)->bool)->real) p0 =
                   inv(&(ideal_norm (ring_of_integers rational_field) p))` THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_LT_INV THEN
      ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `(nv:((num->real->bool)#(num->real->bool)->bool)->real) p0 =
                   inv(&(ideal_norm (ring_of_integers rational_field) p))` THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_INV_LT_1 THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:((num->real->bool)#(num->real->bool)->bool)` THEN STRIP_TAC
        THEN
      MATCH_MP_TAC STANDARD_LOCAL_CHARACTER_EQ_ONE_OF_INTEGRAL THEN
      REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[]]) in
  let LV_NTV = prove
   (`!p k nv.
     prime_ideal (ring_of_integers rational_field) p /\
     ~(p = {ring_0 (ring_of_integers rational_field)}) /\
     k = fraction_ring(adic_completion_ring (ring_of_integers rational_field)
       p) /\
     (!x. nv x =
          if x = ring_0 k then &0
          else &(ideal_norm (ring_of_integers rational_field) p) zpow
               --(dedekind_valuation ((adic_completion_ring (ring_of_integers
                 rational_field) p),k) (ring_fractionate (adic_completion_ring
                 (ring_of_integers rational_field) p) {a | ring_regular
                 (adic_completion_ring (ring_of_integers rational_field) p) a})
                   (ideal_generated (adic_completion_ring (ring_of_integers
                     rational_field) p) (IMAGE (adic_completion_ring_map
                     (ring_of_integers rational_field) p) p))
                   x))
     ==> ?y0. y0 IN ring_carrier k /\
              nv y0 <= &(ideal_norm (ring_of_integers rational_field) p) /\
              ~(standard_local_character rational_field p y0 = Cx(&1))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    MP_TAC(ISPECL [`rational_field`; `p:real->bool`] PRIME_EXISTS) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; QPRIME] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`rational_field`; `p:real->bool`; `l:num`] TLB) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; QPRIME] THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    EXISTS_TAC
     `finite_adele_map (ring_of_integers rational_field,rational_field) I
       (ring_div rational_field (ring_of_int rational_field (&1))
         (ring_pow rational_field (ring_of_num rational_field l) 1)) p` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(SPECL [`p:real->bool`; `(fraction_ring (adic_completion_ring
        (ring_of_integers rational_field) p))`;
        `nv:((num->real->bool)#(num->real->bool)->bool)->real`; `l:num`]
        LV_NVY) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC THEN
         REWRITE_TAC[REAL_LE_REFL]];
      MP_TAC(SPEC `p:real->bool` STANDARD_LOCAL_CHARACTER_RATIONAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th])]) in
  prove
   (`!r p k nv p0.
      r = ring_of_integers rational_field /\
          prime_ideal r p /\ ~(p = {ring_0 r}) /\
          k = fraction_ring(adic_completion_ring r p) /\
          (!x. nv x =
               if x = ring_0 k then &0
               else &(ideal_norm r p) zpow
                    --(dedekind_valuation (adic_completion_ring r p,k)
                        (ring_fractionate (adic_completion_ring r p)
                          {a | ring_regular (adic_completion_ring r p) a})
                        (ideal_generated (adic_completion_ring r p)
                          (IMAGE (adic_completion_ring_map r p) p))
                        x)) /\
          p0 IN ring_carrier k /\ nv p0 = inv(&(ideal_norm r p):real)
          ==> additive_character_level (k,nv,p0)
                (standard_local_character rational_field p) = (&0:int)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `r:real ring = ring_of_integers rational_field`)) THEN
    MP_TAC(SPECL [`p:real->bool`;
                  `k:((num->real->bool)#(num->real->bool)->bool) ring`;
                  `nv:((num->real->bool)#(num->real->bool)->bool)->real`]
           LV_NTV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `y0:(num->real->bool)#(num->real->bool)->bool`
        STRIP_ASSUME_TAC)] THEN
    MATCH_MP_TAC LV_L1C THEN EXISTS_TAC `ring_of_integers rational_field` THEN
    REPEAT CONJ_TAC THEN TRY REFL_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    EXISTS_TAC `y0:(num->real->bool)#(num->real->bool)->bool` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
