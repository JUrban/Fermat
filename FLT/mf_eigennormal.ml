(* ========================================================================= *)
(* Normalizing a Hecke eigenform with character on Gamma1(M). Let g be a     *)
(* nonzero cusp form of weight k on Gamma1(M) with nebentypus chi whose      *)
(* q-coefficients a_n satisfy the T_p relations (p prime, not dividing M)    *)
(* and the U_q relations (q prime, dividing M) with eigenvalues b. Then      *)
(* a_1 is nonzero, inv(a_1) * g is a normalized eigenform with character     *)
(* chi (gamma1_eigenform_with) and its p-th coefficient is b p. If a_1 = 0,  *)
(* strong induction on n (n = p * m with p a prime factor) gives a_n = 0     *)
(* for every n >= 1, a_0 = 0 for a cusp form, so g = 0 on the upper half     *)
(* plane by uniqueness of q-expansions. The helpers are local lets of the    *)
(* theorem.                                                                  *)
(* ========================================================================= *)

needs "FLT/mf_primitiveform.ml";;

(* ------------------------------------------------------------------------- *)
(* GAMMA1_EIGENFORM_WITH_NORMALIZE. g /= 0 is ~(!z. z IN upper_halfplane ==> *)
(* g z = Cx(&0)); the q-coefficients are qcoefficient (&1); the character    *)
(* value at p mod M is chi p; the weight k is a num, with Cx(&p) pow (k -    *)
(* 1), as in gamma1_eigenform_with.                                          *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_EIGENFORM_WITH_NORMALIZE = prove
 (`!M k (chi:num->complex) (g:complex->complex) (b:num->complex).
        ~(M = 0) /\ gamma1_has_nebentypus M k chi g /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
        (!p n. prime p /\ ~(p divides M)
               ==> qcoefficient (&1) g (p * n) +
                   chi p * Cx(&p) pow (k - 1) *
                   (if p divides
                    n then qcoefficient (&1) g (n DIV p) else Cx(&0)) =
                   b p * qcoefficient (&1) g n) /\
        (!q n. prime q /\ q divides M
               ==> qcoefficient (&1) g (q * n) = b q * qcoefficient (&1) g n)
        ==> ~(qcoefficient (&1) g 1 = Cx(&0)) /\
            gamma1_eigenform_with M k chi
                (\z. inv(qcoefficient (&1) g 1) * g z) /\
            !p. prime p
                ==> qcoefficient (&1) (\z. inv(qcoefficient (&1) g 1) * g z) p
                    = b p`,
  let EN_QCOEFF_0 = prove
   (`!k N (f:complex->complex).
          cusp_form k (congruence_subgroup_1 N) f
              ==> qcoefficient (&1) f 0 = Cx(&0)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[CUSP_FORM_ALT] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> ((\n. qcoefficient (&1) f n * nome (&1) z pow n) sums f z)
              (from 0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC QCOEFF THEN REWRITE_TAC[REAL_LT_01] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cusp_form_mult]) THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o BETA_RULE o SPECL [`sl2_t`; `z:complex`]) THEN
        ASM_REWRITE_TAC[SLASH_T; COMPLEX_MUL_LID] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[GSYM MAT2_TPOW_1; CONGRUENCE_SUBGROUP_1_TRANSLATION];
        MATCH_MP_TAC MODULAR_FORM_MULT_BOUNDED THEN
        MAP_EVERY EXISTS_TAC
        [`k:num`; `congruence_subgroup_1 N`; `\A:mat2. Cx(&1)`] THEN
        MATCH_MP_TAC CUSP_FORM_MULT_IMP_MODULAR_FORM_MULT THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`&1:real`; `f:complex->complex`; `qcoefficient (&1) f`]
      QEXPANSION_VANISHING) THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CUSP_FORM_MULT_VANISHING THEN
    MAP_EVERY EXISTS_TAC
    [`k:num`; `congruence_subgroup_1 N`; `\A:mat2. Cx(&1)`] THEN
    FIRST_ASSUM ACCEPT_TAC) in
  let EN_VANISH = prove
   (`!M k (chi:num->complex) (b:num->complex) (a:num->complex).
       a 1 = Cx(&0) /\
       (!p n. prime p /\ ~(p divides M)
              ==> a(p * n) + chi p * Cx(&p) pow (k - 1) *
                  (if p divides n then a(n DIV p) else Cx(&0)) = b p * a n) /\
       (!q n. prime q /\ q divides M ==> a(q * n) = b q * a n)
       ==> !n. ~(n = 0) ==> a n = Cx(&0)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "T") (LABEL_TAC "U"))) THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(LABEL_TAC "IH") THEN DISCH_TAC THEN
    ASM_CASES_TAC `(n:num) = 1` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o MATCH_MP PRIME_FACTOR)
        THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    SUBGOAL_THEN `2 <= (p:num)` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_GE_2];
        ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    SUBGOAL_THEN `!r. r <= m /\ ~(r = 0) ==> (a:num->complex) r = Cx(&0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REMOVE_THEN "IH" (MP_TAC o SPEC `r:num`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[ARITH_RULE `(m:num) < p * m <=> 1 * m < p * m`] THEN
      REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `(p:num) divides M` THENL
     [REMOVE_THEN "U" (MP_TAC o SPECL [`p:num`; `m:num`]) THEN
      ASM_SIMP_TAC[LE_REFL; COMPLEX_MUL_RZERO];
      REMOVE_THEN "T" (MP_TAC o SPECL [`p:num`; `m:num`]) THEN
      ASM_SIMP_TAC[LE_REFL; COMPLEX_MUL_RZERO] THEN
      COND_CASES_TAC THENL
       [SUBGOAL_THEN `(a:num->complex)(m DIV p) = Cx(&0)` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_SIMP_TAC[DIV_LE; DIV_EQ_0; ARITH_RULE `2 <= (p:num) ==> ~(p = 0)`;
                       NOT_LT] THEN
          ASM_MESON_TAC[DIVIDES_LE];
          CONV_TAC COMPLEX_RING];
        CONV_TAC COMPLEX_RING]]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "T") (LABEL_TAC "U"))))) THEN
  SUBGOAL_THEN `cusp_form k (congruence_subgroup_1 M) (g:complex->complex)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[gamma1_has_nebentypus]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 (g:complex->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_GAMMA1 THEN MAP_EVERY EXISTS_TAC [`k:num`; `M:num`] THEN
    MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(qcoefficient (&1) (g:complex->complex) 1 = Cx(&0))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
    `~(!z. z IN upper_halfplane ==> (g:complex->complex) z = Cx(&0))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC QCOEFF_ZERO_QEXP1 THEN ASM_REWRITE_TAC[]
        THEN
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `(n:num) = 0` THENL
     [ASM_MESON_TAC[EN_QCOEFF_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `k:num`; `chi:num->complex`; `b:num->complex`;
                   `qcoefficient (&1) (g:complex->complex)`] EN_VANISH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p
        ==> qcoefficient (&1) g p =
            b p * qcoefficient (&1) (g:complex->complex) 1`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((p:num) = 1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
    ASM_CASES_TAC `(p:num) divides M` THENL
     [USE_THEN "U" (MP_TAC o SPECL [`p:num`; `1:num`]) THEN
      REWRITE_TAC[MULT_CLAUSES] THEN ASM_REWRITE_TAC[];
      USE_THEN "T" (MP_TAC o SPECL [`p:num`; `1:num`]) THEN
      REWRITE_TAC[MULT_CLAUSES; DIVIDES_ONE] THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. inv(qcoefficient (&1) g 1) * (g:complex->complex) z)
       =
    (\n. inv(qcoefficient (&1) g 1) * qcoefficient (&1) g n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFF_CMUL_QEXP1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[gamma1_eigenform_with] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_MUL_LINV];
    REPEAT STRIP_TAC THEN REMOVE_THEN "T" (MP_TAC o SPECL [`p:num`; `n:num`])
        THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `~(qcoefficient (&1) (g:complex->complex) 1 = Cx(&0))` THEN
    COND_CASES_TAC THEN CONV_TAC COMPLEX_FIELD;
    REPEAT STRIP_TAC THEN REMOVE_THEN "U" (MP_TAC o SPECL [`l:num`; `n:num`])
        THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `~(qcoefficient (&1) (g:complex->complex) 1 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
      [gamma1_has_nebentypus]) THEN
    REWRITE_TAC[gamma1_has_nebentypus; diamond; SLASH_CMUL] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORM_CMUL THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING];
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `~(qcoefficient (&1) (g:complex->complex) 1 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]);;
