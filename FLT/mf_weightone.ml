(* ========================================================================= *)
(* Weight-one cusp forms with the character chi_-3 (n |-> chi_neg_three n):  *)
(* the engine that turns a nonzero weight-one form satisfying the Hecke      *)
(* relations at almost all primes into a normalized form of a larger level   *)
(* whose q-coefficients are a formal Hecke eigensystem.                      *)
(* ========================================================================= *)

needs "Multivariate/paths.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/cauchy.ml";;
needs "FLT/mf_nebentypus.ml";;
needs "FLT/ltcond.ml";;

(* ------------------------------------------------------------------------- *)
(* The weight-one engine. Let f be a weight-one cusp form of level N, with   *)
(* 3 dividing N, for the character chi_-3, not identically zero on the       *)
(* upper half plane, whose q-coefficients satisfy the Hecke relations        *)
(* with eigenvalues a p at the primes p outside a finite set B and prime     *)
(* to N. Depleting f at the bad primes and rescaling by a nonzero            *)
(* coefficient gives, for any finite set t, a level M divisible by 3 and     *)
(* by every nonzero element of t, and a cusp form g on Gamma1(M) with the    *)
(* character chi_-3 whose q-coefficients c form a normalized formal Hecke    *)
(* eigensystem with eigenvalues a p at the primes prime to 3 * M.            *)
(* ------------------------------------------------------------------------- *)

let W1_ENGINE =
  let W1_CUSP_FORM_CHAR_CONG = prove
   (`!k N (chi:num->complex) (chi':num->complex) (f:complex->complex).
          ~(N = 0) /\ (!a. coprime(a,N) ==> chi a = chi' a) /\
          cusp_form_char k N chi f
          ==> cusp_form_char k N chi' f`,
    REPEAT GEN_TAC THEN REWRITE_TAC[CUSP_FORM_CHAR_MULT; cusp_form_mult] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`A:mat2`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[GAMMA0_D_RESIDUE]) in
  let W1_CHI3_DIRICHLET = prove
   (`dirichlet_character 3 (\n. Cx(real_of_int(chi_neg_three n)))`,
    REWRITE_TAC[dirichlet_character; CHI_NEG_THREE_VALUES; CHI_NEG_THREE_MUL;
                int_mul_th; CX_MUL; CX_INJ] THEN
    X_GEN_TAC `n:num` THEN
    MP_TAC(SPECL [`n:num`; `3`] DIVISION) THEN
    REWRITE_TAC[ARITH_EQ] THEN
    ABBREV_TAC `q = n DIV 3` THEN ABBREV_TAC `r = n MOD 3` THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[chi_neg_three] THEN
    SUBGOAL_THEN `(q * 3 + r) MOD 3 = r` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `r = 0 \/ r = 1 \/ r = 2` MP_TAC THENL
     [UNDISCH_TAC `r < 3` THEN ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ; int_of_num_th; int_neg_th] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[ADD_CLAUSES; COPRIME_LMUL; COPRIME_REFL; ARITH_EQ] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    SIMP_TAC[PRIME_COPRIME_EQ; PRIME_CONV `prime 3`; DIVIDES_MOD; ARITH_EQ;
             MOD_MULT_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV) in
  let W1_CHI3_DILATE = prove
   (`!k N0 N d (f:complex->complex).
          ~(N0 = 0) /\ ~(N = 0) /\ ~(d = 0) /\ 3 divides N0 /\
          (N0 * d) divides N /\
          cusp_form_char k N0 (\n. Cx(real_of_int(chi_neg_three n))) f
          ==> cusp_form_char k N (\n. Cx(real_of_int(chi_neg_three n)))
                (\z. f(Cx(&d) * z))`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `chi0 = \a. if coprime(a,N0)
                           then Cx(real_of_int(chi_neg_three a)) else Cx(&0)`
                               THEN
    SUBGOAL_THEN `dirichlet_character N0 (chi0:num->complex)` ASSUME_TAC THENL
     [EXPAND_TAC "chi0" THEN MATCH_MP_TAC DIRICHLET_CHARACTER_LIFT THEN
      EXISTS_TAC `3` THEN ASM_REWRITE_TAC[W1_CHI3_DIRICHLET];
      ALL_TAC] THEN
    SUBGOAL_THEN `(N0:num) divides N` ASSUME_TAC THENL
     [UNDISCH_TAC `((N0:num) * (d:num)) divides (N:num)` THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC CUSP_FORM_CHAR_DILATE_LIFT THEN
    MAP_EVERY EXISTS_TAC [`N0:num`; `chi0:num->complex`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `a:num` THEN DISCH_TAC THEN EXPAND_TAC "chi0" THEN
      SUBGOAL_THEN `coprime(a:num,N0)` (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC COPRIME_DIVISORS THEN
      MAP_EVERY EXISTS_TAC [`a:num`; `N:num`] THEN
      ASM_REWRITE_TAC[DIVIDES_REFL];
      MATCH_MP_TAC W1_CUSP_FORM_CHAR_CONG THEN
      EXISTS_TAC `\n. Cx(real_of_int(chi_neg_three n))` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "chi0" THEN SIMP_TAC[]]) in
  let W1_CHI3_UOP = prove
   (`!k N p (f:complex->complex).
          ~(N = 0) /\ ~(p = 0) /\ 3 divides N /\ p divides N /\
          cusp_form_char k N (\n. Cx(real_of_int(chi_neg_three n))) f
          ==> cusp_form_char k N (\n. Cx(real_of_int(chi_neg_three n)))
                (uop p k f)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `chi0 = \a. if coprime(a,N)
                           then Cx(real_of_int(chi_neg_three a)) else Cx(&0)`
                               THEN
    SUBGOAL_THEN `dirichlet_character N (chi0:num->complex)` ASSUME_TAC THENL
     [EXPAND_TAC "chi0" THEN MATCH_MP_TAC DIRICHLET_CHARACTER_LIFT THEN
      EXISTS_TAC `3` THEN ASM_REWRITE_TAC[W1_CHI3_DIRICHLET];
      ALL_TAC] THEN
    MATCH_MP_TAC W1_CUSP_FORM_CHAR_CONG THEN EXISTS_TAC `chi0:num->complex` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "chi0" THEN SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC UOP_CUSP_FORM_CHAR THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC W1_CUSP_FORM_CHAR_CONG THEN
    EXISTS_TAC `\n. Cx(real_of_int(chi_neg_three n))` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "chi0" THEN SIMP_TAC[]) in
  let W1_CHI3_BASICS = prove
   (`!k N (f:complex->complex).
          ~(N = 0) /\ 3 divides N /\
          cusp_form_char k N (\n. Cx(real_of_int(chi_neg_three n))) f
          ==> qexp1 f /\ cusp_form k (congruence_subgroup_1 N) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `chi0 = \a. if coprime(a,N)
                           then Cx(real_of_int(chi_neg_three a)) else Cx(&0)`
                               THEN
    SUBGOAL_THEN `dirichlet_character N (chi0:num->complex)` ASSUME_TAC THENL
     [EXPAND_TAC "chi0" THEN MATCH_MP_TAC DIRICHLET_CHARACTER_LIFT THEN
      EXISTS_TAC `3` THEN ASM_REWRITE_TAC[W1_CHI3_DIRICHLET];
      ALL_TAC] THEN
    SUBGOAL_THEN `cusp_form_char k N (chi0:num->complex) f` ASSUME_TAC THENL
     [MATCH_MP_TAC W1_CUSP_FORM_CHAR_CONG THEN
      EXISTS_TAC `\n. Cx(real_of_int(chi_neg_three n))` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "chi0" THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_MESON_TAC[QEXP1_CUSP_CHAR; CUSP_FORM_CHAR_GAMMA1]) in
  let W1_CHI3_DEPRIVE = prove
   (`!k N q (f:complex->complex).
          1 <= k /\ ~(N = 0) /\ ~(q = 0) /\ 3 divides N /\
          cusp_form_char k N (\n. Cx(real_of_int(chi_neg_three n))) f
          ==> ?g. cusp_form_char k (N * q * q)
                    (\n. Cx(real_of_int(chi_neg_three n))) g /\
                  qcoefficient (&1) g =
                  (\n. if q divides n then Cx(&0) else qcoefficient (&1) f n)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!M. ~(M = 0) /\ (N:num) divides M
                      ==> cusp_form_char k M
                            (\n. Cx(real_of_int(chi_neg_three n))) f`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`k:num`; `N:num`; `M:num`; `1`; `f:complex->complex`]
             W1_CHI3_DILATE) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_EQ; COMPLEX_MUL_LID; ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((N:num) * (q:num) = 0) /\ ~(N * q * q = 0) /\
                  3 divides N * q /\ 3 divides N * q * q`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MULT_EQ_0] THEN CONJ_TAC THEN
      MATCH_MP_TAC DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `h = uop q k (f:complex->complex)` THEN
    SUBGOAL_THEN `cusp_form_char k ((N:num) * (q:num))
                    (\n. Cx(real_of_int(chi_neg_three n))) h`
    ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN MATCH_MP_TAC W1_CHI3_UOP THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC DIVIDES_LMUL THEN REWRITE_TAC[DIVIDES_REFL];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `cusp_form_char k ((N:num) * (q:num) * q)
                    (\n. Cx(real_of_int(chi_neg_three n)))
                    (\z. (h:complex->complex)(Cx(&q) * z))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC W1_CHI3_DILATE THEN EXISTS_TAC `(N:num) * (q:num)` THEN
      ASM_REWRITE_TAC[GSYM MULT_ASSOC; DIVIDES_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `cusp_form_char k ((N:num) * (q:num) * q)
                    (\n. Cx(real_of_int(chi_neg_three n))) f`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `qexp1 (f:complex->complex) /\ qexp1 (h:complex->complex) /\
                  qexp1 (\z. (h:complex->complex)(Cx(&q) * z)) /\
                  modular_form k (congruence_subgroup_1 N) f`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`k:num`; `N:num`; `f:complex->complex`] W1_CHI3_BASICS) THEN
      MP_TAC(SPECL [`k:num`; `(N:num) * (q:num)`; `h:complex->complex`]
        W1_CHI3_BASICS) THEN
      MP_TAC(SPECL [`k:num`; `(N:num) * (q:num) * q`;
                    `\z. (h:complex->complex)(Cx(&q) * z)`] W1_CHI3_BASICS) THEN
      ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM];
      ALL_TAC] THEN
    SUBGOAL_THEN `qcoefficient (&1) h =
        \n. qcoefficient (&1) f ((q:num) * n)` ASSUME_TAC
        THENL
     [EXPAND_TAC "h" THEN MATCH_MP_TAC GAMMA1_UOP_QCOEFF THEN
      EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `\z. (f:complex->complex) z - h(Cx(&q) * z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORM_CHAR_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`f:complex->complex`; `\z. (h:complex->complex)(Cx(&q) * z)`]
           QEXP1_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MP_TAC(SPECL [`q:num`; `h:complex->complex`] QCOEFF_DILATE_QEXP1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN BETA_TAC THEN
    ASM_CASES_TAC `(q:num) divides n` THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
    FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC o REWRITE_RULE[divides]) THEN
    ASM_SIMP_TAC[DIV_MULT; COMPLEX_SUB_REFL]) in
  let W1_SMOOTH_INDEX = prove
   (`!(c:num->complex) (e:num->complex) (a:num->complex) (Q:num->bool).
          (!p n. prime p /\ ~(p IN Q)
                 ==> c(p * n) +
                     e p * (if p divides n then c(n DIV p) else Cx(&0)) =
                     a p * c n) /\
          (?n. ~(n = 0) /\ ~(c n = Cx(&0)))
          ==> ?s. ~(s = 0) /\ (!p. prime p /\ p divides s ==> p IN Q) /\
                  ~(c s = Cx(&0))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rel")
      (X_CHOOSE_THEN `n0:num` STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
      [NOT_EXISTS_THM; TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`]) THEN
    SUBGOAL_THEN `!n. ~(n = 0) ==> (c:num->complex) n = Cx(&0)`
      (fun th -> ASM_MESON_TAC[th]) THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
    ASM_CASES_TAC `!p. prime p /\ p divides n ==> p IN (Q:num->bool)` THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `(p:num) divides n` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `~(m = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[MULT_CLAUSES; PRIME_GE_2]; ALL_TAC] THEN
    SUBGOAL_THEN `m < (p:num) * m` ASSUME_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `2 * m <= p * m /\ ~(m = 0) ==> m < p * m`) THEN
      ASM_REWRITE_TAC[LE_MULT_RCANCEL];
      ALL_TAC] THEN
    USE_THEN "rel" (MP_TAC o SPECL [`p:num`; `m:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:num->complex) m = Cx(&0)` SUBST1_TAC THENL
     [USE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
         ASM_REWRITE_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `(c:num->complex)(m DIV p) = Cx(&0)` SUBST1_TAC THENL
       [USE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN CONJ_TAC THENL
         [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `m:num` THEN
          ASM_SIMP_TAC[DIV_LE; ARITH_RULE `2 <= p ==> ~(p = 0)`];
          ASM_SIMP_TAC[DIV_EQ_0; ARITH_RULE `2 <= p ==> ~(p = 0)`] THEN
          REWRITE_TAC[NOT_LT] THEN ASM_MESON_TAC[DIVIDES_LE]];
        ALL_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]) in
  let W1_CHI3_DEPRIVE_SET = prove
   (`!Q k N (f:complex->complex).
          FINITE Q /\ (!q. q IN Q ==> prime q) /\
          1 <= k /\ ~(N = 0) /\ 3 divides N /\
          cusp_form_char k N (\n. Cx(real_of_int(chi_neg_three n))) f
          ==> ?M g. ~(M = 0) /\ N divides M /\
                    (!p. prime p ==> (p divides M <=> p divides N \/ p IN Q))
                        /\
                    cusp_form_char k M (\n. Cx(real_of_int(chi_neg_three n))) g
                        /\
                    qcoefficient (&1) g =
                    (\n. if ?q. q IN Q /\ q divides n then Cx(&0)
                         else qcoefficient (&1) f n)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `!q. q IN Q ==> prime q` THEN
    UNDISCH_TAC `FINITE(Q:num->bool)` THEN
    SPEC_TAC(`Q:num->bool`,`Q:num->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY; FUN_EQ_THM] THEN
      MAP_EVERY EXISTS_TAC [`N:num`; `f:complex->complex`] THEN
      ASM_REWRITE_TAC[DIVIDES_REFL];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`q:num`; `Q:num->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num`
      (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`k:num`; `M:num`; `q:num`; `g:complex->complex`]
      W1_CHI3_DEPRIVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[PRIME_IMP_NZ]; ASM_MESON_TAC[DIVIDES_TRANS]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`M * q * q:num`; `h:complex->complex`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M:num` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
      REWRITE_TAC[DIVIDES_REFL];
      X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ; IN_INSERT; DIVIDES_PRIME_PRIME] THEN
      TRY(CONV_TAC TAUT);
      REWRITE_TAC[FUN_EQ_THM; IN_INSERT; RIGHT_OR_DISTRIB; EXISTS_OR_THM;
                  UNWIND_THM2] THEN
      X_GEN_TAC `n:num` THEN ASM_CASES_TAC `(q:num) divides n` THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN ASM_REWRITE_TAC[]]) in
  let W1_FINITE_COMMON_MULTIPLE = prove
   (`!s. FINITE s ==> ?t. ~(t = 0) /\ !l. l IN s /\ ~(l = 0) ==> l divides t`,
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [EXISTS_TAC `1` THEN REWRITE_TAC[NOT_IN_EMPTY; ARITH_EQ]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `s:num->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC)
      STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `x = 0` THENL
     [EXISTS_TAC `t:num` THEN ASM_REWRITE_TAC[IN_INSERT] THEN ASM_MESON_TAC[];
      EXISTS_TAC `x * t:num` THEN ASM_REWRITE_TAC[MULT_EQ_0; IN_INSERT] THEN
      X_GEN_TAC `l:num` THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
        REWRITE_TAC[DIVIDES_REFL];
        MATCH_MP_TAC DIVIDES_LMUL THEN ASM_MESON_TAC[]]]) in
  let W1_DEPLETED_EIGEN = prove
   (`!(c:num->complex) (e:num->complex) (a:num->complex) Q s (d:num->complex).
          (!q. q IN Q ==> prime q) /\
          (!p n. prime p /\ ~(p IN Q)
                 ==> c(p * n) +
                     e p * (if p divides n then c(n DIV p) else Cx(&0)) =
                     a p * c n) /\
          ~(s = 0) /\ (!p. prime p /\ p divides s ==> p IN Q) /\
          ~(c s = Cx(&0)) /\
          (!n. d n = inv(c s) *
                     (if ?q. q IN Q /\ q divides n then Cx(&0) else c(s * n)))
          ==> d 1 = Cx(&1) /\
              (!l n. prime l
                     ==> d(l * n) +
                         (if l IN Q then Cx(&0) else e l) *
                         (if l divides n then d(n DIV l) else Cx(&0)) =
                         d l * d n) /\
              (!p. prime p /\ ~(p IN Q) ==> d p = a p)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "rel") STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `!p. prime p /\ ~(p IN Q) ==> ~(p divides s)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!p q. prime p /\ ~(p IN Q) /\ q IN Q ==> ~(q divides p)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
    SUBGOAL_THEN `!p. prime p /\ ~(p IN Q) ==> (c:num->complex)(s * p) = a p * c
        s`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "rel" (MP_TAC o SPECL [`p:num`; `s:num`])
         THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~((p:num) divides s)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      MATCH_ACCEPT_TAC MULT_SYM;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(?q. q IN Q /\ q divides 1)` (fun th -> REWRITE_TAC[th])
          THENL
       [ASM_MESON_TAC[DIVIDES_ONE; PRIME_1]; ALL_TAC] THEN
      ASM_SIMP_TAC[MULT_CLAUSES; COMPLEX_MUL_LINV];
      ALL_TAC;
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(?q. q IN Q /\ q divides (p:num))` (fun th ->
          REWRITE_TAC[th])
          THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN UNDISCH_TAC `~((c:num->complex) s = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `n:num`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    ASM_CASES_TAC `(l:num) IN Q` THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(?q. q IN Q /\ q divides l * (n:num)) /\ (?q. q IN Q /\ q
          divides
          l)`
        (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[DIVIDES_REFL; DIVIDES_RMUL]; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(?q. q IN Q /\ q divides (l:num))` (fun th ->
        REWRITE_TAC[th])
        THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `?q. q IN Q /\ q divides (n:num)` THENL
     [SUBGOAL_THEN `(?q. q IN Q /\ q divides l * n) /\
                    (l divides n ==> ?q. q IN Q /\ q divides n DIV l)`
      (CONJUNCTS_THEN ASSUME_TAC) THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `prime q /\ ~(q divides l)` STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        CONJ_TAC THENL
         [EXISTS_TAC `q:num` THEN ASM_SIMP_TAC[DIVIDES_LMUL]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o REWRITE_RULE[divides])
            THEN
        EXISTS_TAC `q:num` THEN ASM_SIMP_TAC[DIV_MULT] THEN
        UNDISCH_TAC `(q:num) divides l * m` THEN ASM_SIMP_TAC[PRIME_DIVPROD_EQ];
        ALL_TAC] THEN
      ASM_CASES_TAC `(l:num) divides n` THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(?q. q IN Q /\ q divides (l:num) * n)` (fun th ->
        REWRITE_TAC[th])
        THENL
     [REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `prime q /\ ~(q divides l)` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(q:num) divides l * n` THEN ASM_SIMP_TAC[PRIME_DIVPROD_EQ]
          THEN
      DISCH_TAC THEN UNDISCH_TAC `~(?q. q IN Q /\ q divides (n:num))` THEN
      REWRITE_TAC[] THEN EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:num->complex)(s * l) = a l * c s` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(l:num) divides s * n <=> l divides n` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "rel" (MP_TAC o SPECL [`l:num`; `s * n:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(l:num) divides n` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      SUBGOAL_THEN `(l * m) DIV l = m /\ (s * l * m) DIV l = s * m`
        (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SIMP_TAC[DIV_MULT] THEN
        SUBGOAL_THEN `s * (l:num) * m = l * (s * m)` SUBST1_TAC THENL
         [REWRITE_TAC[MULT_AC]; ASM_SIMP_TAC[DIV_MULT]];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(?q. q IN Q /\ q divides (m:num))` (fun th ->
          REWRITE_TAC[th])
          THENL
       [REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
        UNDISCH_TAC `~(?q. q IN Q /\ q divides (l:num) * m)` THEN
        REWRITE_TAC[] THEN EXISTS_TAC `q:num` THEN ASM_SIMP_TAC[DIVIDES_LMUL];
        ALL_TAC];
      ALL_TAC] THEN
    MP_TAC(ASSUME `(c:num->complex)(s * l) = a l * c s`) THEN
    MP_TAC(ASSUME `~((c:num->complex) s = Cx(&0))`) THEN
    REWRITE_TAC[MULT_AC] THEN CONV_TAC COMPLEX_FIELD) in
  prove
   (`!N (f:complex->complex) B (a:num->complex) t.
          ~(N = 0) /\ 3 divides N /\
          cusp_form_char 1 N (\n. Cx(real_of_int(chi_neg_three n))) f /\
          FINITE B /\
          (!p n. prime p /\ ~(p IN B) /\ ~(p divides N)
                 ==> qcoefficient (&1) f (p * n) +
                     Cx(real_of_int(chi_neg_three p)) *
                     (if p divides
                      n then qcoefficient (&1) f (n DIV p) else Cx(&0))
                         =
                     a p * qcoefficient (&1) f n) /\
          ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\ FINITE t
          ==> ?M g c. ~(M = 0) /\ 3 divides M /\
                      (!l. l IN t /\ ~(l = 0) ==> l divides M) /\
                      cusp_form 1 (congruence_subgroup_1 M) g /\
                      cusp_form_char 1 M (\n. Cx(real_of_int(chi_neg_three n)))
                          g /\
                      (!n. qcoefficient (&1) g n = c n) /\ c 0 = Cx(&0) /\
                      formal_hecke_eigensystem complex_ring
                        (\l. if l divides M then Cx(&0)
                             else Cx(real_of_int(chi_neg_three l))) c /\
                      (!p. prime p /\ ~(p divides 3 * M) ==> c p = a p)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `t:num->bool` W1_FINITE_COMMON_MULTIPLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:num` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `Q = {p | prime p /\ (p IN B \/ p divides N * t0)}` THEN
    SUBGOAL_THEN
     `FINITE(Q:num->bool) /\ (!q. q IN Q ==> prime q) /\ 3 IN Q /\
      (!p. prime p /\ p divides N * t0 ==> p IN Q) /\
      (!p. prime p /\ ~(p IN Q) ==> ~(p IN B) /\ ~(p divides N))`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "qgood"))))) THENL
     [EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `(B:num->bool) UNION {m | m <= N * t0}` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[FINITE_UNION; FINITE_NUMSEG_LE] THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
        X_GEN_TAC `p:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        DISJ2_TAC THEN MP_TAC(SPECL [`p:num`; `N * t0:num`] DIVIDES_LE) THEN
        ASM_REWRITE_TAC[MULT_EQ_0];
        SIMP_TAC[];
        REWRITE_TAC[PRIME_CONV `prime 3`];
        DISJ2_TAC THEN MATCH_MP_TAC DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
        SIMP_TAC[];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
        ASM_REWRITE_TAC[DE_MORGAN_THM] THEN
        MESON_TAC[DIVIDES_RMUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p n. prime p /\ ~(p IN Q)
            ==> qcoefficient (&1) (f:complex->complex) (p * n) +
                Cx(real_of_int(chi_neg_three p)) *
                (if p divides n then qcoefficient (&1) f (n DIV p) else Cx(&0))
                    =
                a p * qcoefficient (&1) f n`
    (LABEL_TAC "relQ") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "qgood" (MP_TAC o SPEC `p:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`1`; `N:num`; `f:complex->complex`] W1_CHI3_BASICS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`qcoefficient (&1) (f:complex->complex)`;
                   `\n. Cx(real_of_int(chi_neg_three n))`;
                   `a:num->complex`; `Q:num->bool`] W1_SMOOTH_INDEX) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [BETA_TAC THEN USE_THEN "relQ" ACCEPT_TAC; ALL_TAC] THEN
      UNDISCH_TAC
      `~(!z. z IN upper_halfplane ==> (f:complex->complex) z = Cx(&0))` THEN
      MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN
      REWRITE_TAC[NOT_EXISTS_THM; DE_MORGAN_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC QCOEFF_ZERO_QEXP1 THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CUSP_FORM_GAMMA1_QCOEFF_0 THEN
        MAP_EVERY EXISTS_TAC [`1`; `N:num`] THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `~(s * N * t0 = 0) /\ 3 divides s * N * t0 /\ N divides s * N * t0 /\
      s divides s * N * t0`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MULT_EQ_0] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC DIVIDES_LMUL THEN MATCH_MP_TAC DIVIDES_RMUL THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC DIVIDES_LMUL THEN MATCH_MP_TAC DIVIDES_RMUL THEN
        REWRITE_TAC[DIVIDES_REFL];
        MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `cusp_form_char 1 (s * N * t0)
                    (\n. Cx(real_of_int(chi_neg_three n))) f`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`1`; `N:num`; `(s:num) * N * t0`; `1`; `f:complex->complex`]
             W1_CHI3_DILATE) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_EQ; COMPLEX_MUL_LID; ETA_AX];
      ALL_TAC] THEN
    MP_TAC(SPECL [`1`; `(s:num) * N * t0`; `s:num`; `f:complex->complex`]
      W1_CHI3_UOP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `s:num`; `1`; `f:complex->complex`]
      GAMMA1_UOP_QCOEFF) THEN
    ASM_SIMP_TAC[LE_REFL; CUSP_FORM_IMP_MODULAR_FORM] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Q:num->bool`; `1`; `(s:num) * N * t0`;
                  `uop s 1 (f:complex->complex)`] W1_CHI3_DEPRIVE_SET) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num`
      (X_CHOOSE_THEN `g0:complex->complex` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `3 divides M` ASSUME_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `(s:num) * N * t0` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`1`; `M:num`; `g0:complex->complex`] W1_CHI3_BASICS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `g = \z. inv(qcoefficient (&1) (f:complex->complex) s) *
                        (g0:complex->complex) z` THEN
    SUBGOAL_THEN
     `!n. qcoefficient (&1) (g:complex->complex) n =
          inv(qcoefficient (&1) (f:complex->complex) s) *
          (if ?q. q IN Q /\ q divides n then Cx(&0)
           else qcoefficient (&1) f (s * n))`
    ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN ASM_SIMP_TAC[QCOEFF_CMUL_QEXP1]; ALL_TAC] THEN
    SUBGOAL_THEN `cusp_form_char 1 M (\n. Cx(real_of_int(chi_neg_three n)))
                    (g:complex->complex)`
    ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN MATCH_MP_TAC CUSP_FORM_CHAR_CMUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`qcoefficient (&1) (f:complex->complex)`;
                   `\n. Cx(real_of_int(chi_neg_three n))`;
                   `a:num->complex`; `Q:num->bool`; `s:num`;
                   `qcoefficient (&1) (g:complex->complex)`] W1_DEPLETED_EIGEN)
                   THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      TRY(BETA_TAC THEN USE_THEN "relQ" ACCEPT_TAC THEN NO_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1")
      (CONJUNCTS_THEN2 (LABEL_TAC "drel") (LABEL_TAC "dp")) o BETA_RULE) THEN
    SUBGOAL_THEN `!l. prime l ==> (l divides M <=> l IN Q)` (LABEL_TAC "mq")
        THENL
     [X_GEN_TAC `l:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(SPECL [`l:num`; `s:num`; `N * t0:num`] PRIME_DIVPROD_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`M:num`; `g:complex->complex`; `qcoefficient (&1) (g:complex->complex)`]
     THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC DIVIDES_TRANS THEN
      EXISTS_TAC `(s:num) * N * t0` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_LMUL THEN MATCH_MP_TAC DIVIDES_LMUL THEN
      ASM_SIMP_TAC[];
      MP_TAC(SPECL [`1`; `M:num`; `g:complex->complex`] W1_CHI3_BASICS) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `?q. q IN Q /\ q divides 0` (fun th -> REWRITE_TAC[th]) THENL
       [EXISTS_TAC `3` THEN ASM_REWRITE_TAC[DIVIDES_0]; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO];
      REWRITE_TAC[formal_hecke_eigensystem; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      BETA_TAC THEN CONJ_TAC THENL [USE_THEN "d1" ACCEPT_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`l:num`; `n:num`] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(l:num) divides M <=> l IN Q` SUBST1_TAC THENL
       [USE_THEN "mq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "drel" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      USE_THEN "dp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN UNDISCH_TAC `~((p:num) divides 3 * M)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_LMUL THEN ASM_SIMP_TAC[]]);;
