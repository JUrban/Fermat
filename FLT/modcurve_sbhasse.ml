(* ========================================================================= *)
(* Let f be a                                                                *)
(* modular form of weight 12 N for SL2(Z) whose q-expansion coefficients     *)
(* are the integers t_n, the coefficients of an integral power series t      *)
(* with t_0 nonzero. Then there is an integer polynomial G of degree N       *)
(* with leading coefficient t_0 such that t = G(j) * D^N as Laurent series   *)
(* over the integers, j being the q-expansion of the modular j-function      *)
(* and D that of the discriminant.                                           *)
(* The Laurent field over Z is laurent_field integer_ring with               *)
(* the constants laurent_const integer_ring; j is modular_jq integer_ring;   *)
(* D is laurent_ofint integer_ring (X * modular_etaunit); t is a power       *)
(* series in the variable 0 with t_n = t (\i. if i = 0 then n else 0);       *)
(* evaluation of G at j is poly_extend.                                      *)
(* ========================================================================= *)

needs "FLT/modcurve_hauptmodul.ml";;
needs "FLT/modcurve_eisen4.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_tatej.ml";;

(* ------------------------------------------------------------------------- *)
(* Proof: f / Delta^N is a polynomial of degree N in j, so f is the sum      *)
(* of c_i E4^(3 i) Delta^(N - i) over i <= N with complex c_i; these         *)
(* q-expansions are integral and start with q^(N - i) with coefficient       *)
(* 1, so the c_i are integers (descending induction) with c_N = t_0;         *)
(* over Z, E4^3 = j D as Laurent series, so t = sum_i c_i j^i D^N.           *)
(* ------------------------------------------------------------------------- *)

let STARBANK_HASSEPOLYDESCENT =
  let hd_pow = prove
   (`!f (a:num->real). qexp1 f /\ qcoefficient (&1) f = (\n. Cx(a n))
       ==> !k. qexp1 (\z. f z pow k) /\
               qcoefficient (&1) (\z. f z pow k) =
                   (\n. Cx(rpowser_pow a k n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC[complex_pow; rpowser_pow] THEN
      SIMP_TAC[QCOEFF_CONST; REAL_LT_01] THEN CONJ_TAC THENL
       [SIMP_TAC[qexp1; QCOEFF_CONST; REAL_LT_01] THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`\n. (if n = 0 then Cx(&1) else Cx(&0)) *
                            nome (&1) z pow n`; `{0}`; `from 0`]
                      SERIES_FINITE_SUPPORT) THEN
        REWRITE_TAC[FROM_0; INTER_UNIV; FINITE_SING; VSUM_SING; IN_SING;
                    IN_UNIV; complex_pow; COMPLEX_MUL_LID] THEN
        SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
        REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
        REWRITE_TAC[]];
      REWRITE_TAC[complex_pow] THEN
      MP_TAC(ISPECL [`f:complex->complex`; `\z. (f:complex->complex) z pow k`]
                    QEXP1_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)
      THEN ASM_REWRITE_TAC[rpowser_pow; rpowser_mul] THEN
      REWRITE_TAC[FUN_EQ_THM; GSYM CX_MUL; VSUM_CX]]) in
  let hd_e4d = prove
   (`qcoefficient (&1) (eisenstein_e 4) =
       (\n. Cx(real_of_int(modular_eisen4 (\i. if i = 0 then n else 0)))) /\
     qcoefficient (&1) modular_discriminant =
       (\n. Cx(real_of_int(ring_mul (powser_ring integer_ring {0})
              (poly_var integer_ring 0) modular_etaunit
              (\i. if i = 0 then n else 0))))`,
    CONJ_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; QCOEFF_E4_SIGMA] THEN
      MP_TAC(CONJUNCT1 TATEJ_RC_EISEN46) THEN REWRITE_TAC[FUN_EQ_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_var integer_ring 0`; `modular_etaunit`] TATEJ_RC_MUL)
    THEN ANTS_TAC THENL
     [REWRITE_TAC[TATEJ_ETAUNIT_CARRIER] THEN
      REWRITE_TAC[POWSER_VAR; IN_SING];
      ALL_TAC] THEN
    REWRITE_TAC[TATEJ_RC_ETAUNIT] THEN REWRITE_TAC[rpowser_mul] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; QCOEFF_DELTA_ETA] THEN X_GEN_TAC `n:num` THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN
     `!i. real_of_int(poly_var integer_ring 0 (\j. if j = 0 then i else 0)) *
          rpowser_pow dedekind_eta_unit 24 (n - i) =
          if i = 1 then rpowser_pow dedekind_eta_unit 24 (n - 1) else &0`
     (fun th -> REWRITE_TAC[th])
    THENL
     [X_GEN_TAC `i:num` THEN
      REWRITE_TAC[poly_var; INTEGER_RING; monomial_var] THEN
      SUBGOAL_THEN
       `(\j:num. if j = 0 then i else 0) = (\j. if j = 0 then 1 else 0) <=>
        i = 1`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN EQ_TAC THENL
         [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[]; SIMP_TAC[]];
        ASM_CASES_TAC `i = 1` THEN
        ASM_REWRITE_TAC[int_of_num_th; REAL_MUL_LID; REAL_MUL_LZERO]];
      REWRITE_TAC[SUM_DELTA; IN_NUMSEG] THEN
      ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]) in
  let hd_qf = prove
   (`!N f. modular_form (12 * N) (group_carrier modular_group) f
       ==> ?c. c N = qcoefficient (&1) f 0 /\
               !n. qcoefficient (&1) f n =
                   vsum (0..N) (\i. c i * Cx(real_of_int
                     (ring_mul (powser_ring integer_ring {0})
                       (ring_pow (powser_ring integer_ring {0}) modular_eisen4
                          (3 * i))
                       (ring_pow (powser_ring integer_ring {0})
                          (ring_mul (powser_ring integer_ring {0})
                             (poly_var integer_ring 0) modular_etaunit)
                                 (N - i))
                       (\j. if j = 0 then n else 0))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!z. (f:complex->complex) z / modular_discriminant z pow N *
                      modular_discriminant z pow N = f z` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC COMPLEX_DIV_RMUL THEN
      REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; ALL_TAC]
      THEN
    MP_TAC(ISPECL
           [`N:num`; `\z. (f:complex->complex) z /
            modular_discriminant z pow N`]
                  LEVEL_ONE_MODFUN_POLY_J) THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:num->complex` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!z. z IN upper_halfplane ==> (f:complex->complex) z =
        vsum (0..N) (\i. c i * (eisenstein_e 4 z pow (3 * i) *
                                modular_discriminant z pow (N - i)))`
                                ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(f:complex->complex) z =
                    vsum (0..N) (\i. c i * klein_j z pow i) *
                        modular_discriminant z pow N`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(CHOOSE_THEN SUBST1_TAC o REWRITE_RULE[LE_EXISTS]) THEN
      REWRITE_TAC[ADD_SUB2; COMPLEX_POW_ADD; klein_j; COMPLEX_POW_DIV;
                  GSYM COMPLEX_POW_POW] THEN
      SUBGOAL_THEN `~(modular_discriminant z pow i = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; CONV_TAC
        COMPLEX_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. qexp1
         (\z. eisenstein_e 4 z pow (3 * i) *
          modular_discriminant z pow (N - i)) /\
          qcoefficient (&1)
              (\z. eisenstein_e 4 z pow (3 * i) *
               modular_discriminant z pow (N - i)) =
          (\n. Cx(real_of_int
             (ring_mul (powser_ring integer_ring {0})
               (ring_pow (powser_ring integer_ring {0}) modular_eisen4 (3 * i))
               (ring_pow (powser_ring integer_ring {0})
                  (ring_mul (powser_ring integer_ring {0})
                     (poly_var integer_ring 0) modular_etaunit) (N - i))
               (\j. if j = 0 then n else 0))))`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`eisenstein_e 4`;
        `\n. real_of_int(modular_eisen4 (\i. if i = 0 then n else 0))`] hd_pow)
      THEN
      MP_TAC(ISPECL [`modular_discriminant`;
        `\n. real_of_int(ring_mul (powser_ring integer_ring {0})
               (poly_var integer_ring 0) modular_etaunit
               (\i. if i = 0 then n else 0))`] hd_pow) THEN
      REWRITE_TAC[hd_e4d; QEXP1_DELTA] THEN
      SIMP_TAC[QEXP1_EISNORM; ARITH] THEN
      DISCH_THEN(STRIP_ASSUME_TAC o SPEC `N - i:num`) THEN
      DISCH_THEN(STRIP_ASSUME_TAC o SPEC `3 * i:num`) THEN
      MP_TAC(ISPECL [`\z. eisenstein_e 4 z pow (3 * i)`;
                     `\z. modular_discriminant z pow (N - i)`] QEXP1_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)
      THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `modular_eisen4 IN ring_carrier(powser_ring integer_ring {0}) /\
        ring_mul (powser_ring integer_ring {0}) (poly_var integer_ring 0)
          modular_etaunit IN ring_carrier(powser_ring integer_ring {0})`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC TATEJ_POWSER0_CARRIER THEN GEN_TAC THEN
          REWRITE_TAC[modular_eisen4] THEN COND_CASES_TAC THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC RING_MUL THEN
          REWRITE_TAC[TATEJ_ETAUNIT_CARRIER; POWSER_VAR; IN_SING]];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`ring_pow (powser_ring integer_ring {0}) modular_eisen4 (3 * i)`;
        `ring_pow (powser_ring integer_ring {0})
           (ring_mul (powser_ring integer_ring {0}) (poly_var integer_ring 0)
              modular_etaunit) (N - i)`] TATEJ_RC_MUL) THEN
      ASM_SIMP_TAC[RING_POW; TATEJ_RC_POW] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN
      ASM_REWRITE_TAC[rpowser_mul; GSYM CX_MUL; VSUM_CX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) f =
      qcoefficient (&1) (\z. vsum (0..N) (\i. c i *
         (\i z. eisenstein_e 4 z pow (3 * i) *
          modular_discriminant z pow (N - i)) i z))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\i z. eisenstein_e 4 z pow (3 * i) *
      modular_discriminant z pow (N - i)`;
      `c:num->complex`; `0..N`] QCOEFF_VSUM_QEXP1) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[]) in
  let hd_int = prove
   (`!N (c:num->complex) (v:num->num->int) (t:num->int).
       (!i n. i <= N /\ n < N - i ==> v i n = &0) /\
       (!i. i <= N ==> v i (N - i) = &1) /\
       (!n. Cx(real_of_int(t n)) =
            vsum (0..N) (\i. c i * Cx(real_of_int(v i n))))
       ==> !i. i <= N ==> ?g. c i = Cx(real_of_int g)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "v0")
      (CONJUNCTS_THEN2 (LABEL_TAC "v1") (LABEL_TAC "id"))) THEN
    SUBGOAL_THEN `!d i. i <= (N:num) /\ N - i = d
        ==> ?g. c i = Cx(real_of_int g)`
     (fun th -> MESON_TAC[th]) THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `!a. (i:num) < a /\ a <= N ==> ?g. c a = Cx(real_of_int g)`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `N - a:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `a:num`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `gg:num->int`) THEN
    ABBREV_TAC `w = \a. if a <= i then &0 else (gg:num->int) a * v a (N - i)`
    THEN
    SUBGOAL_THEN `!m. Cx(real_of_int(isum (0..m) (w:num->int))) =
                      vsum (0..m) (\a. Cx(real_of_int(w a)))` (LABEL_TAC "is")
                          THENL
     [INDUCT_TAC THEN
      ASM_REWRITE_TAC[ISUM_CLAUSES_NUMSEG; VSUM_CLAUSES_NUMSEG; LE_0;
                      int_add_th; CX_ADD];
      ALL_TAC] THEN
    EXISTS_TAC `t (N - i) - isum (0..N) (w:num->int)` THEN
    USE_THEN "id" (MP_TAC o SPEC `N - i:num`) THEN
    SUBGOAL_THEN
     `vsum (0..N) (\a. c a * Cx(real_of_int(v a (N - i)))) =
      vsum (0..N) (\a. (if a = i then c i - Cx(real_of_int((w:num->int) i))
                        else Cx(&0)) + Cx(real_of_int(w a)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN EXPAND_TAC "w" THEN
      ASM_CASES_TAC `a:num = i` THENL
       [ASM_SIMP_TAC[LE_REFL; int_of_num_th] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `(a:num) < i` THENL
       [USE_THEN "v0" (MP_TAC o SPECL [`a:num`; `N - i:num`]) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
        ASM_SIMP_TAC[LT_IMP_LE; int_of_num_th] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      SUBGOAL_THEN `i < (a:num) /\ ~(a <= i)` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[int_mul_th; CX_MUL] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SIMP_TAC[VSUM_ADD; FINITE_NUMSEG; GSYM COMPLEX_VEC_0; VSUM_DELTA] THEN
    REWRITE_TAC[COMPLEX_VEC_0; IN_NUMSEG; LE_0; ASSUME `(i:num) <= N`] THEN
    REMOVE_THEN "is" (fun th -> REWRITE_TAC[GSYM th]) THEN
    EXPAND_TAC "w" THEN REWRITE_TAC[LE_REFL; int_sub_th; CX_SUB; int_of_num_th]
    THEN
    MATCH_ACCEPT_TAC(COMPLEX_RING
     `!c t s:complex. t = c - Cx(&0) + s ==> c = t - s`)) in
  let hd_rlow = prove
   (`!b. b 0 = &0 /\ b 1 = &1
         ==> !k. (!n. n < k ==> rpowser_pow b k n = &0) /\
                 rpowser_pow b k k = &1`,
    GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC[rpowser_pow; LT]; ALL_TAC] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "lo") (LABEL_TAC "top")) THEN
    REWRITE_TAC[rpowser_pow; rpowser_mul] THEN CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_CASES_TAC `j = 0` THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
      SUBGOAL_THEN `(n:num) - j < k` (fun th -> USE_THEN "lo" (fun lo ->
        REWRITE_TAC[MATCH_MP lo th; REAL_MUL_RZERO])) THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[SUM_CLAUSES_LEFT; LE_0; ARITH_RULE `1 <= SUC k`; ADD_CLAUSES] THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID; SUB_0;
                    ARITH_RULE `SUC k - 1 = k`; REAL_MUL_LID] THEN
    MATCH_MP_TAC(REAL_ARITH `(x:real) = &0 ==> &1 + x = &1`) THEN
    MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `SUC k - j < k` (fun th -> USE_THEN "lo" (fun lo ->
      REWRITE_TAC[MATCH_MP lo th; REAL_MUL_RZERO])) THEN
    ASM_ARITH_TAC) in
  let hd_mlow = prove
   (`!a b:num->real k.
          a 0 = &1 /\ (!n. n < k ==> b n = &0) /\ b k = &1
          ==> (!n. n < k ==> rpowser_mul a b n = &0) /\ rpowser_mul a b k = &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rpowser_mul] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(b:num->real) (n - j) = &0`
        (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[SUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES] THEN
    ASM_REWRITE_TAC[SUB_0; REAL_MUL_LID] THEN
    MATCH_MP_TAC(REAL_ARITH `(x:real) = &0 ==> &1 + x = &1`) THEN
    MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(b:num->real) (k - j) = &0`
      (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC) in
  let hd_p0 = prove
   (`!c:num->real. c 0 = &1 ==> !m. rpowser_pow c m 0 = &1`,
    GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[rpowser_pow; rpowser_mul; SUM_SING_NUMSEG; SUB_0;
                    REAL_MUL_LID]) in
  let hd_low = prove
   (`!N i. (!n. n < N - i
                ==> ring_mul (powser_ring integer_ring {0})
                      (ring_pow (powser_ring integer_ring {0}) modular_eisen4
                         (3 * i))
                      (ring_pow (powser_ring integer_ring {0})
                         (ring_mul (powser_ring integer_ring {0})
                            (poly_var integer_ring 0) modular_etaunit) (N - i))
                      (\j. if j = 0 then n else 0) = &0) /\
           ring_mul (powser_ring integer_ring {0})
             (ring_pow (powser_ring integer_ring {0}) modular_eisen4 (3 * i))
             (ring_pow (powser_ring integer_ring {0})
                (ring_mul (powser_ring integer_ring {0})
                   (poly_var integer_ring 0) modular_etaunit) (N - i))
             (\j. if j = 0 then N - i else 0) = &1`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `modular_eisen4 IN ring_carrier(powser_ring integer_ring {0}) /\
      ring_mul (powser_ring integer_ring {0}) (poly_var integer_ring 0)
        modular_etaunit IN ring_carrier(powser_ring integer_ring {0})`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC TATEJ_POWSER0_CARRIER THEN GEN_TAC THEN
        REWRITE_TAC[modular_eisen4] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_MUL THEN
        REWRITE_TAC[TATEJ_ETAUNIT_CARRIER; POWSER_VAR; IN_SING]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_pow (powser_ring integer_ring {0}) modular_eisen4 (3 * i)`;
      `ring_pow (powser_ring integer_ring {0})
         (ring_mul (powser_ring integer_ring {0}) (poly_var integer_ring 0)
            modular_etaunit) (N - i)`] TATEJ_RC_MUL) THEN
    ASM_SIMP_TAC[RING_POW; TATEJ_RC_POW] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[int_eq; int_of_num_th] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC hd_mlow THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[GSYM RIGHT_FORALL_IMP_THM] hd_p0) THEN
      MP_TAC(CONJUNCT1 TATEJ_RC_EISEN46) THEN REWRITE_TAC[FUN_EQ_THM] THEN
      DISCH_THEN(ACCEPT_TAC o REWRITE_RULE[] o SPEC `0`);
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[GSYM RIGHT_FORALL_IMP_THM] hd_rlow) THEN
    REWRITE_TAC[] THEN
    MP_TAC QCOEFF_DELTA_0_1 THEN REWRITE_TAC[CONJUNCT2 hd_e4d; CX_INJ]) in
  let hd_peq = prove
   (`!p q:(num->num)->int.
          p IN ring_carrier(powser_ring integer_ring {0}) /\
          q IN ring_carrier(powser_ring integer_ring {0}) /\
          (!n. p (\i. if i = 0 then n else 0) = q (\i. if i = 0 then n else 0))
          ==> p = q`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `m:num->num` THEN
    ASM_CASES_TAC `!i. ~(i = 0) ==> (m:num->num) i = 0` THENL
     [SUBGOAL_THEN `m = (\i. if i = 0 then (m:num->num) 0 else 0)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[]];
      ASM_SMT_TAC[TATEJ_POWSER0_SUPPORT]]) in
  let hd_cint = prove
   (`!N f (t:(num->num)->int).
       modular_form (12 * N) (group_carrier modular_group) f /\
       t IN ring_carrier(powser_ring integer_ring {0}) /\
       (!n. qcoefficient (&1) f n =
        Cx(real_of_int(t (\i. if i = 0 then n else 0))))
       ==> ?g. g N = t (\i. 0) /\
               t = ring_sum (powser_ring integer_ring {0}) (0..N)
                    (\i. ring_mul (powser_ring integer_ring {0})
                           (poly_const integer_ring (g i))
                           (ring_mul (powser_ring integer_ring {0})
                             (ring_pow (powser_ring integer_ring {0})
                                modular_eisen4 (3 * i))
                             (ring_pow (powser_ring integer_ring {0})
                                (ring_mul (powser_ring integer_ring {0})
                                   (poly_var integer_ring 0) modular_etaunit)
                                (N - i))))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tq"))) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP hd_qf) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "cN") (LABEL_TAC "qf"))) THEN
    MP_TAC(ISPECL [`N:num`; `c:num->complex`;
      `\i n. ring_mul (powser_ring integer_ring {0})
               (ring_pow (powser_ring integer_ring {0}) modular_eisen4 (3 * i))
               (ring_pow (powser_ring integer_ring {0})
                  (ring_mul (powser_ring integer_ring {0})
                     (poly_var integer_ring 0) modular_etaunit) (N - i))
               (\j. if j = 0 then n else 0)`;
      `\n. (t:(num->num)->int) (\i. if i = 0 then n else 0)`] hd_int) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [SIMP_TAC[hd_low]; SIMP_TAC[hd_low];
        X_GEN_TAC `n:num` THEN USE_THEN "tq" (fun th -> REWRITE_TAC[GSYM th])
            THEN
        USE_THEN "qf" (fun th -> REWRITE_TAC[th])];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN `g:num->int` (LABEL_TAC "cg")) THEN
    EXISTS_TAC `g:num->int` THEN CONJ_TAC THENL
     [REWRITE_TAC[int_eq; GSYM CX_INJ] THEN
      USE_THEN "cg" (fun th ->
        REWRITE_TAC[GSYM(MATCH_MP th (SPEC `N:num` LE_REFL))]) THEN
      USE_THEN "cN" SUBST1_TAC THEN
      USE_THEN "tq" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[COND_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_eisen4 IN ring_carrier(powser_ring integer_ring {0}) /\
      ring_mul (powser_ring integer_ring {0}) (poly_var integer_ring 0)
        modular_etaunit IN ring_carrier(powser_ring integer_ring {0})`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC TATEJ_POWSER0_CARRIER THEN GEN_TAC THEN
        REWRITE_TAC[modular_eisen4] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_MUL THEN
        REWRITE_TAC[TATEJ_ETAUNIT_CARRIER; POWSER_VAR; IN_SING]];
      ALL_TAC] THEN
    MATCH_MP_TAC hd_peq THEN ASM_REWRITE_TAC[RING_SUM] THEN
    X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`integer_ring`; `{0:num}`;
      `\i. ring_mul (powser_ring integer_ring {0})
             (poly_const integer_ring ((g:num->int) i))
             (ring_mul (powser_ring integer_ring {0})
               (ring_pow (powser_ring integer_ring {0}) modular_eisen4 (3 * i))
               (ring_pow (powser_ring integer_ring {0})
                  (ring_mul (powser_ring integer_ring {0})
                     (poly_var integer_ring 0) modular_etaunit) (N - i)))`;
      `0..N`] POWSER_SUM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; POWSER_CONST; RING_POW;
                   INTEGER_RING; IN_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `!a p. p IN ring_carrier(powser_ring integer_ring {0})
            ==> ring_mul (powser_ring integer_ring {0})
                  (poly_const integer_ring a) p = \m. a * p m`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[POWSER_RING_CLAUSES] THEN
      MP_TAC(ISPECL [`integer_ring`; `a:int`; `p:(num->num)->int`]
        POWSER_MUL_CONST) THEN
      REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[POWSER_RING_CLAUSES; IN_ELIM_THM])
          THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; INTEGER_RING_SUM] THEN
    REWRITE_TAC[int_eq; int_isum; int_mul_th; GSYM CX_INJ] THEN
    USE_THEN "tq" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "qf" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[GSYM VSUM_CX; CX_MUL] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "cg" (fun th -> ASM_SIMP_TAC[th])) in
  let hd_ofint_hom = prove
   (`!k:A ring.
          ring_homomorphism(powser_ring integer_ring {0},laurent_field k)
                           (laurent_ofint k)`,
    GEN_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC
     `laurent_embed (k:A ring) o
      (\(p:(num->num)->A) (n:1->num).
          if ?m. monomial {0} m /\ (\x:1. m 0) = n
          then p(@m. monomial {0} m /\ (\x:1. m 0) = n) else ring_0 k) o
      (\p:(num->num)->int. (ring_of_int k:int->A) o p)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `powser_ring (k:A ring) {0}` THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_RINGS THEN
          REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
          MP_TAC(BETA_RULE(ISPECL
           [`k:A ring`; `{0}`; `(:1)`; `\m:num->num. (\x:1. m 0)`]
           POWSER_MONOMIAL_EMBEDDING)) THEN
          ANTS_TAC THENL
           [REWRITE_TAC[monomial_mul; monomial_1] THEN CONJ_TAC THENL
             [MESON_TAC[monomial; FINITE_SUBSET; FINITE_1; SUBSET_UNIV];
              REWRITE_TAC[monomial; monomial_vars; SUBSET; IN_ELIM_THM;
                          IN_SING; FUN_EQ_THM] THEN
              SMT_TAC[]];
            SIMP_TAC[ring_monomorphism]]];
        REWRITE_TAC[laurent_embed; laurent_field; fraction_ring] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_FRACTIONATE THEN
        REWRITE_TAC[RING_MULTSYS_REGULAR]];
      X_GEN_TAC `f:(num->num)->int` THEN DISCH_TAC THEN
      REWRITE_TAC[laurent_ofint; o_THM] THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:1->num` THEN
      SUBGOAL_THEN
       `!m:num->num. monomial {0} m /\ (!x:1. m 0 = n x) <=>
                     m = (\i. if i = 0 then n one else 0)`
      ASSUME_TAC THENL
       [X_GEN_TAC `m:num->num` THEN
        REWRITE_TAC[monomial; monomial_vars; SUBSET; IN_ELIM_THM; IN_SING] THEN
        EQ_TAC THENL
         [STRIP_TAC THEN
          REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN X_GEN_TAC `i:num` THEN
          COND_CASES_TAC THEN ASM_SMT_TAC[];
          DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN
          REWRITE_TAC[] THEN
          SUBGOAL_THEN `!x. ~((if x = 0 then n one else 0) = 0) ==> x = 0`
          ASSUME_TAC THENL
           [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{0}` THEN
            REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
            FIRST_ASSUM MATCH_ACCEPT_TAC;
            FIRST_ASSUM MATCH_ACCEPT_TAC;
            MESON_TAC[one]]];
        ASM_REWRITE_TAC[EXISTS_REFL; SELECT_REFL; o_THM]]]) in
  let hd_lrf = prove
   (`!k:A ring.
          integral_domain k
          ==> integral_domain(powser_ring k (:1)) /\
              field(laurent_field k) /\
              ring_monomorphism(powser_ring k (:1),laurent_field k)
                               (laurent_embed k) /\
              poly_var k one IN ring_carrier(powser_ring k (:1)) /\
              ~(poly_var k one = poly_0 k) /\
              laurent_t k IN ring_carrier(laurent_field k) /\
              ~(laurent_t k = ring_0(laurent_field k))`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `integral_domain(powser_ring (k:A ring) (:1))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POWSER_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_monomorphism(powser_ring (k:A ring) (:1),laurent_field k)
                       (laurent_embed k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[laurent_field; laurent_embed; RING_MONOMORPHISM_FRACTIONATE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_var (k:A ring) one IN ring_carrier(powser_ring k (:1)) /\
      ~(poly_var k one = poly_0 k)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[POWSER_VAR_UNIV; GSYM FUN_EQ_COEFF; COEFF_POLY_VAR;
                  COEFF_POLY_0; NOT_FORALL_THM] THEN
      EXISTS_TAC `1:num` THEN ASM_SMT_TAC[integral_domain];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[laurent_field; FRACTION_FIELD]; ALL_TAC] THEN
    REWRITE_TAC[laurent_t] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MP_TAC(ISPECL [`powser_ring (k:A ring) (:1)`; `laurent_field(k:A ring)`;
                     `laurent_embed(k:A ring)`; `poly_var (k:A ring) one`]
             RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[POWSER_RING_CLAUSES]]) in
  let hd_c4z =
    let tj_rc1_clauses = prove
     (`(!(p:(1->num)->int) (q:(1->num)->int).
          (\n. real_of_int(coeff n
             (ring_mul (powser_ring integer_ring (:1)) p q))) =
          rpowser_mul (\n. real_of_int(coeff n p))
                      (\n. real_of_int(coeff n q))) /\
       (!(p:(1->num)->int) (k:num).
          (\n. real_of_int(coeff n
             (ring_pow (powser_ring integer_ring (:1)) p k))) =
          rpowser_pow (\n. real_of_int(coeff n p)) k) /\
       (\n. real_of_int(coeff n (\m:1->num.
           ring_product (powser_ring integer_ring (:1)) (1..m one)
            (\j. ring_sub (powser_ring integer_ring (:1))
                  (ring_1 (powser_ring integer_ring (:1)))
                  (ring_pow (powser_ring integer_ring (:1))
                     (poly_var integer_ring one) j)) m))) = dedekind_eta_unit`,
      (SUBGOAL_THEN `!(f:num->int) (m:num). real_of_int(isum (0..m) f) =
                      sum (0..m) (\i. real_of_int(f i))` ASSUME_TAC THENL
       [GEN_TAC THEN INDUCT_TAC THEN
        ASM_REWRITE_TAC[ISUM_CLAUSES_NUMSEG; SUM_CLAUSES_NUMSEG; LE_0;
                        int_add_th];
        ALL_TAC]) THEN
      (SUBGOAL_THEN
       `!(p:(1->num)->int) (q:(1->num)->int).
          (\n. real_of_int(coeff n
             (ring_mul (powser_ring integer_ring (:1)) p q))) =
          rpowser_mul (\n. real_of_int(coeff n p)) (\n. real_of_int(coeff n q))`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[FUN_EQ_THM; rpowser_mul; POWSER_RING; COEFF_POLY_MUL;
                        INTEGER_RING_SUM; INTEGER_RING; int_mul_th];
        ALL_TAC]) THEN
      (SUBGOAL_THEN
       `(\n. real_of_int(coeff n (ring_1 (powser_ring integer_ring (:1))))) =
        (\n. if n = 0 then &1 else &0)`
      ASSUME_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; POWSER_RING; COEFF_POLY_1; INTEGER_RING] THEN
        GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[int_of_num_th];
        ALL_TAC]) THEN
      (SUBGOAL_THEN
       `!(p:(1->num)->int) (k:num).
          (\n. real_of_int(coeff n
             (ring_pow (powser_ring integer_ring (:1)) p k))) =
          rpowser_pow (\n. real_of_int(coeff n p)) k`
      ASSUME_TAC THENL
       [GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow; rpowser_pow];
        ALL_TAC]) THEN
      (SUBGOAL_THEN
       `(\n. real_of_int(coeff n (\m:1->num.
           ring_product (powser_ring integer_ring (:1)) (1..m one)
            (\j. ring_sub (powser_ring integer_ring (:1))
                  (ring_1 (powser_ring integer_ring (:1)))
                  (ring_pow (powser_ring integer_ring (:1))
                     (poly_var integer_ring one) j)) m))) = dedekind_eta_unit`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `!N. (\n. real_of_int(coeff n
            (ring_product (powser_ring integer_ring (:1)) (1..N)
              (\j. ring_sub (powser_ring integer_ring (:1))
                    (ring_1 (powser_ring integer_ring (:1)))
                    (ring_pow (powser_ring integer_ring (:1))
                       (poly_var integer_ring one) j))))) = eta_partial N`
        MP_TAC THENL
         [INDUCT_TAC THENL
           [ASM_REWRITE_TAC[RING_PRODUCT_CLAUSES_NUMSEG; ARITH_EQ; eta_partial];
            ALL_TAC] THEN
          ASM_REWRITE_TAC[RING_PRODUCT_CLAUSES_NUMSEG; LRW_POWSER1_CARRIER;
            INTEGER_RING; IN_UNIV;
             ARITH_RULE `!n:num. 1 <= SUC n`; eta_partial] THEN
          AP_TERM_TAC THEN
          REWRITE_TAC[FUN_EQ_THM; POWSER_RING_CLAUSES; COEFF_POLY_SUB;
                      COEFF_POLY_1; COEFF_POLY_VARPOW; INTEGER_RING] THEN
          REWRITE_TAC[ring_sub; INTEGER_RING] THEN
          X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THEN
          ASM_REWRITE_TAC[ARITH_RULE `!n:num. (0 = SUC n) <=> F`] THEN
          TRY COND_CASES_TAC THEN
          REWRITE_TAC[INT_NEG_0; INT_ADD_LID; INT_ADD_RID; int_neg_th;
                      int_of_num_th];
          ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[FUN_EQ_THM; dedekind_eta_unit] THEN
          X_GEN_TAC `n:num` THEN MP_TAC(AP_THM (SPEC `n:num` th) `n:num`)) THEN
        REWRITE_TAC[COEFF];
        ALL_TAC]) THEN
      REWRITE_TAC[] THEN ASM_REWRITE_TAC[]) in
    let tj_eisen4_etaunit_to1 = prove
     (`!n. modular_eisen4 (\i. if i = 0 then n else 0) =
           (if n = 0 then (&1:int)
            else &240 * &(nsum {d | d divides n} (\d. d EXP 3))) /\
           modular_etaunit (\i. if i = 0 then n else 0) =
           coeff n (ring_pow (powser_ring integer_ring (:1))
                     (\m:1->num.
                       ring_product (powser_ring integer_ring (:1)) (1..m one)
                        (\j. ring_sub (powser_ring integer_ring (:1))
                              (ring_1 (powser_ring integer_ring (:1)))
                              (ring_pow (powser_ring integer_ring (:1))
                                 (poly_var integer_ring one) j)) m) 24)`,
      GEN_TAC THEN ONCE_REWRITE_TAC[int_eq] THEN CONJ_TAC THENL
       [MP_TAC(AP_THM (CONJUNCT1 TATEJ_RC_EISEN46) `n:num`) THEN BETA_TAC THEN
        DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN
        REWRITE_TAC[int_of_num_th; int_mul_th; divisor_sum];
        MP_TAC(AP_THM TATEJ_RC_ETAUNIT `n:num`) THEN
        REWRITE_TAC[BETA_RULE(REWRITE_RULE[FUN_EQ_THM]
                     (CONJUNCT1(CONJUNCT2 tj_rc1_clauses)))] THEN
        REWRITE_TAC[CONJUNCT2(CONJUNCT2 tj_rc1_clauses)] THEN
        BETA_TAC THEN SIMP_TAC[]]) in
    let tj_laurent_ofint_to1 = prove
     (`!k:A ring.
         laurent_ofint k modular_eisen4 =
         laurent_embed k
          (\m:1->num. ring_of_int k
            (if m one = 0 then (&1:int)
             else &240 * &(nsum {d | d divides m one} (\d. d EXP 3)))) /\
         laurent_ofint k modular_etaunit =
         laurent_embed k
          (\m:1->num. ring_of_int k
            (ring_pow (powser_ring integer_ring (:1))
                     (\m:1->num.
                        ring_product (powser_ring integer_ring (:1)) (1..m one)
                         (\j. ring_sub (powser_ring integer_ring (:1))
                               (ring_1 (powser_ring integer_ring (:1)))
                               (ring_pow (powser_ring integer_ring (:1))
                                  (poly_var integer_ring one) j)) m) 24 m)) /\
         laurent_ofint k (poly_var integer_ring 0) = laurent_t k`,
      GEN_TAC THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[laurent_ofint; tj_eisen4_etaunit_to1];
        REWRITE_TAC[laurent_ofint; tj_eisen4_etaunit_to1; COEFF] THEN
        AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
        BETA_TAC THEN
        SUBGOAL_THEN `(\v:1. (m:1->num) one) = m` (fun th -> REWRITE_TAC[th])
            THEN
        REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one];
        REWRITE_TAC[laurent_ofint; laurent_t] THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
        REWRITE_TAC[poly_var; monomial_var] THEN BETA_TAC THEN
        SUBGOAL_THEN
         `((\i:num. if i = 0 then (m:1->num) one else 0) =
           (\i. if i = 0 then 1 else 0) <=> m one = 1) /\
          (m = (\i:1. if i = one then 1 else 0) <=> m one = 1)`
         (fun th -> REWRITE_TAC[th])
        THENL
         [REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THEN EQ_TAC THENL
           [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[];
            DISCH_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
            DISCH_THEN(MP_TAC o SPEC `one`) THEN REWRITE_TAC[];
            DISCH_TAC THEN X_GEN_TAC `u:1` THEN
            SUBGOAL_THEN `u:1 = one` SUBST1_TAC THENL
             [MESON_TAC[one]; ASM_REWRITE_TAC[]]];
          COND_CASES_TAC THEN
          REWRITE_TAC[INTEGER_RING; RING_OF_INT_1; RING_OF_INT_0]]]) in
    prove
     (`!k:A ring.
            integral_domain k
            ==> ring_pow (laurent_field k) (laurent_ofint k modular_eisen4) 3 =
                ring_mul (laurent_field k) (modular_jq k)
                 (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                    (poly_var integer_ring 0) modular_etaunit))`,
      GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(SPEC `k:A ring` hd_lrf) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `!x:(1->num)->int. x IN ring_carrier(powser_ring integer_ring (:1))`
      ASSUME_TAC THENL
       [REWRITE_TAC[LRW_POWSER1_CARRIER; INTEGER_RING; IN_UNIV]; ALL_TAC] THEN
      ABBREV_TAC
       `E = \X:(1->num)->int.
          laurent_embed (k:A ring) (\m. ring_of_int k (X m))` THEN
      SUBGOAL_THEN
       `ring_homomorphism(powser_ring integer_ring (:1),
                         laurent_field (k:A ring)) E`
      ASSUME_TAC THENL
       [EXPAND_TAC "E" THEN MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
        EXISTS_TAC
         `laurent_embed (k:A ring) o
          (\p:(1->num)->int. (ring_of_int k:int->A) o p)`
        THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN CONJ_TAC THENL
           [MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_RINGS THEN
            REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
            ASM_SMT_TAC[ring_monomorphism]];
          SIMP_TAC[o_DEF]];
        ALL_TAC] THEN
      ABBREV_TAC
       `U = ring_pow (powser_ring integer_ring (:1))
             (\m:1->num.
                ring_product (powser_ring integer_ring (:1)) (1..m one)
                 (\j. ring_sub (powser_ring integer_ring (:1))
                       (ring_1 (powser_ring integer_ring (:1)))
                       (ring_pow (powser_ring integer_ring (:1))
                          (poly_var integer_ring one) j)) m) 24` THEN
      ABBREV_TAC
       `e = \m:1->num. if m one = 0 then (&1:int)
                       else &240 * &(nsum {d | d divides m one}
                                     (\d. d EXP 3))` THEN
      SUBGOAL_THEN
       `laurent_ofint (k:A ring) modular_eisen4 = E e /\
        laurent_ofint k modular_etaunit = E U /\
        laurent_ofint k (poly_var integer_ring 0) = laurent_t k /\
        modular_jq k = ring_div (laurent_field k) (E modular_jnum)
            (laurent_t k)`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "E" THEN EXPAND_TAC "U" THEN EXPAND_TAC "e" THEN BETA_TAC
           THEN
        REWRITE_TAC[tj_laurent_ofint_to1; modular_jq];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_unit (powser_ring integer_ring (:1)) U` ASSUME_TAC
          THENL
       [EXPAND_TAC "U" THEN MATCH_MP_TAC RING_UNIT_POW THEN
        ASM_REWRITE_TAC[RING_UNIT_POWSER_RING] THEN
        REWRITE_TAC[monomial_1; NUMSEG_CLAUSES; ARITH_EQ; RING_PRODUCT_CLAUSES;
                    POWSER_RING_CLAUSES; poly_1; poly_const; RING_UNIT_1];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul (powser_ring integer_ring (:1)) modular_jnum U =
        ring_pow (powser_ring integer_ring (:1)) e 3`
      ASSUME_TAC THENL
       [REWRITE_TAC[modular_jnum] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
        ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_RID];
        ALL_TAC] THEN
      SUBGOAL_THEN
        `!X:(1->num)->int. E X IN ring_carrier(laurent_field (k:A ring))`
      ASSUME_TAC THENL
       [UNDISCH_THEN
         `ring_homomorphism(powser_ring integer_ring (:1),
                           laurent_field (k:A ring)) E`
         (fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul (laurent_field (k:A ring)) (modular_jq k) (laurent_t k) =
        E modular_jnum`
      ASSUME_TAC THENL
       [SUBGOAL_THEN `ring_unit (laurent_field k) (laurent_t (k:A ring))`
        ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
        ASM_REWRITE_TAC[ring_div] THEN
        ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_INV;
            RING_MUL_RID];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul (laurent_field (k:A ring)) (E modular_jnum) (E U) =
        E (ring_mul (powser_ring integer_ring (:1)) modular_jnum U) /\
        E (ring_pow (powser_ring integer_ring (:1)) e 3) =
        ring_pow (laurent_field (k:A ring)) (E e) 3`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW]; ALL_TAC]
           THEN
      SUBGOAL_THEN `modular_jq (k:A ring) IN ring_carrier(laurent_field k)`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_DIV THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_THEN
       `modular_jq (k:A ring) =
        ring_div (laurent_field k) (E modular_jnum) (laurent_t k)`
        (K ALL_TAC) THEN
      MP_TAC(SPEC `k:A ring` hd_ofint_hom) THEN
      DISCH_THEN(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                    POWSER_VAR; IN_SING;
                                    TATEJ_ETAUNIT_CARRIER]) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC] THEN ASM_REWRITE_TAC[]) in
  let hd_lconst = prove
   (`!k:A ring. integral_domain k
                ==> ring_homomorphism(k,laurent_field k) (laurent_const k)`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `laurent_const(k:A ring) = laurent_embed k o poly_const k`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; laurent_const]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN
    MP_TAC(SPEC `k:A ring` hd_lrf) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POWSER_CONST;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM]) in
  let hd_ocon = prove
   (`!c. laurent_ofint integer_ring (poly_const integer_ring c) =
         laurent_const integer_ring c`,
    GEN_TAC THEN
    REWRITE_TAC[laurent_ofint; laurent_const; INTEGER_RING_OF_INT; I_THM] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
    REWRITE_TAC[poly_const; monomial_1; INTEGER_RING] THEN
    SUBGOAL_THEN `((\i. if i = 0 then (m:1->num) one else 0) = (\i. 0)) <=>
                  (m = (\v. 0))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM] THEN EQ_TAC THENL
       [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[];
        DISCH_TAC THEN ASM_REWRITE_TAC[COND_ID]];
      REWRITE_TAC[]]) in
  let hd_gpoly = prove
   (`!N (g:num->int).
       ~(g N = &0)
       ==> (\m:1->num. if m one <= N then g (m one) else &0) IN
             ring_carrier(poly_ring integer_ring (:1)) /\
           poly_deg integer_ring
             (\m:1->num. if m one <= N then g (m one) else &0) = N /\
           (!i. coeff i (\m:1->num. if m one <= N then g (m one) else &0) =
                if i <= N then g i else &0)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!i. coeff i (\m:1->num. if m one <= N then (g:num->int) (m one) else &0) =
          if i <= N then g i else &0`
    (LABEL_TAC "co") THENL [REWRITE_TAC[coeff]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_polynomial integer_ring
        (\m:1->num. if m one <= N then (g:num->int) (m one) else &0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[RING_POLYNOMIAL_COEFF; INTEGER_RING; IN_UNIV] THEN
      USE_THEN "co" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..N` THEN
      REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[RING_POLYNOMIAL];
      MATCH_MP_TAC POLY_DEG_EQ_COEFF THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL_IMP_POWERSERIES] THEN
      USE_THEN "co" (fun th -> REWRITE_TAC[th; INTEGER_RING; LE_REFL]) THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "co" ACCEPT_TAC]) in
  let hd_lz = prove
   (`!N (g:num->int).
       laurent_ofint integer_ring
         (ring_sum (powser_ring integer_ring {0}) (0..N)
           (\i. ring_mul (powser_ring integer_ring {0})
                  (poly_const integer_ring (g i))
                  (ring_mul (powser_ring integer_ring {0})
                    (ring_pow (powser_ring integer_ring {0}) modular_eisen4
                       (3 * i))
                    (ring_pow (powser_ring integer_ring {0})
                       (ring_mul (powser_ring integer_ring {0})
                          (poly_var integer_ring 0) modular_etaunit)
                              (N - i))))) =
       ring_mul (laurent_field integer_ring)
         (ring_sum (laurent_field integer_ring) (0..N)
            (\i. ring_mul (laurent_field integer_ring)
                   (laurent_const integer_ring (g i))
                   (ring_pow (laurent_field integer_ring)
                      (modular_jq integer_ring) i)))
         (ring_pow (laurent_field integer_ring)
            (laurent_ofint integer_ring
               (ring_mul (powser_ring integer_ring {0})
                  (poly_var integer_ring 0) modular_etaunit)) N)`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `modular_eisen4 IN ring_carrier(powser_ring integer_ring {0}) /\
      ring_mul (powser_ring integer_ring {0}) (poly_var integer_ring 0)
        modular_etaunit IN ring_carrier(powser_ring integer_ring {0})`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC TATEJ_POWSER0_CARRIER THEN GEN_TAC THEN
        REWRITE_TAC[modular_eisen4] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_MUL THEN
        REWRITE_TAC[TATEJ_ETAUNIT_CARRIER; POWSER_VAR; IN_SING]];
      ALL_TAC] THEN
    MP_TAC(MATCH_MP hd_lrf INTEGRAL_DOMAIN_INTEGER_RING) THEN STRIP_TAC THEN
    MP_TAC(MATCH_MP hd_c4z INTEGRAL_DOMAIN_INTEGER_RING) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier(powser_ring integer_ring {0})
          ==> laurent_ofint integer_ring x IN
              ring_carrier(laurent_field integer_ring)`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `integer_ring` hd_ofint_hom) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. laurent_const integer_ring c IN
          ring_carrier(laurent_field integer_ring)`
    ASSUME_TAC THENL
     [MP_TAC(MATCH_MP hd_lconst INTEGRAL_DOMAIN_INTEGER_RING) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                  INTEGER_RING; IN_UNIV] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_jq integer_ring IN ring_carrier(laurent_field integer_ring)`
    ASSUME_TAC THENL
     [REWRITE_TAC[modular_jq] THEN MATCH_MP_TAC RING_DIV THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[LRW_POWSER1_CARRIER; INTEGER_RING; IN_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\i. ring_mul (powser_ring integer_ring {0})
            (poly_const integer_ring ((g:num->int) i))
            (ring_mul (powser_ring integer_ring {0})
              (ring_pow (powser_ring integer_ring {0}) modular_eisen4 (3 * i))
              (ring_pow (powser_ring integer_ring {0})
                 (ring_mul (powser_ring integer_ring {0})
                    (poly_var integer_ring 0) modular_etaunit) (N - i)))`;
      `0..N`]
     (MATCH_MP RING_HOMOMORPHISM_SUM (ISPEC `integer_ring` hd_ofint_hom))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW; POWSER_CONST;
                   INTEGER_RING; IN_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    MP_TAC(ISPECL
     [`laurent_field integer_ring`;
      `\i. ring_mul (laurent_field integer_ring)
             (laurent_const integer_ring ((g:num->int) i))
             (ring_pow (laurent_field integer_ring)
                (modular_jq integer_ring) i)`;
      `ring_pow (laurent_field integer_ring)
         (laurent_ofint integer_ring
            (ring_mul (powser_ring integer_ring {0})
               (poly_var integer_ring 0) modular_etaunit)) N`;
      `0..N`] RING_SUM_RMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPEC `integer_ring` hd_ofint_hom) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; RING_MUL; RING_POW; POWSER_CONST;
      INTEGER_RING; IN_UNIV; hd_ocon]) THEN
    ASM_SIMP_TAC[RING_POW_MUL] THEN
    ASM_SIMP_TAC[RING_MUL_POW] THEN
    SUBGOAL_THEN `(N:num) = i + (N - i)`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [th])
    THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW] THEN
    MATCH_MP_TAC(prove
     (`!r a b c d:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                    c IN ring_carrier r /\ d IN ring_carrier r
                    ==> ring_mul r a (ring_mul r (ring_mul r b c) d) =
                        ring_mul r (ring_mul r a b) (ring_mul r c d)`,
      SIMP_TAC[RING_MUL_ASSOC; RING_MUL])) THEN
    ASM_SIMP_TAC[RING_POW]) in
  prove
   (`!N (f:complex->complex) (t:(num->num)->int).
         modular_form (12 * N) (group_carrier modular_group) f /\
         t IN ring_carrier(powser_ring integer_ring {0}) /\
         (!n. qcoefficient (&1) f n = Cx(real_of_int(t
             (\i. if i = 0 then n else 0)))) /\
         ~(t (\i. 0) = &0)
         ==> ?G. G IN ring_carrier(poly_ring integer_ring (:1)) /\
                 poly_deg integer_ring G = N /\
                 G (\v:1. N) = t (\i. 0) /\
                 laurent_ofint integer_ring t =
                 ring_mul (laurent_field integer_ring)
                   (poly_extend (integer_ring,laurent_field integer_ring)
                      (laurent_const integer_ring)
                      (\v. modular_jq integer_ring) G)
                   (ring_pow (laurent_field integer_ring)
                      (laurent_ofint integer_ring
                         (ring_mul (powser_ring integer_ring {0})
                            (poly_var integer_ring 0) modular_etaunit)) N)`,
    X_GEN_TAC `N:num` THEN X_GEN_TAC `f:complex->complex` THEN
    X_GEN_TAC `t:(num->num)->int` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `f:complex->complex`; `t:(num->num)->int`]
      hd_cint) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:num->int`
     (CONJUNCTS_THEN2 (LABEL_TAC "gN") (LABEL_TAC "ts"))) THEN
    SUBGOAL_THEN `~((g:num->int) N = &0)` ASSUME_TAC THENL
     [USE_THEN "gN" SUBST1_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP hd_gpoly) THEN
    EXISTS_TAC `\m:1->num. if m one <= N then (g:num->int) (m one) else &0` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      REWRITE_TAC[LE_REFL] THEN USE_THEN "gN" ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "ts" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    REWRITE_TAC[hd_lz] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(MATCH_MP hd_lrf INTEGRAL_DOMAIN_INTEGER_RING) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `modular_jq integer_ring IN ring_carrier(laurent_field integer_ring)`
    ASSUME_TAC THENL
     [REWRITE_TAC[modular_jq] THEN MATCH_MP_TAC RING_DIV THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[LRW_POWSER1_CARRIER; INTEGER_RING; IN_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `laurent_field integer_ring`;
      `laurent_const integer_ring`; `\v:1. modular_jq integer_ring`;
      `\m:1->num. if m one <= N then (g:num->int) (m one) else &0`]
      POLY_EXTEND_UNIVARIATE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[hd_lconst; INTEGRAL_DOMAIN_INTEGER_RING]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN SIMP_TAC[]);;

