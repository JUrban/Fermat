(* ========================================================================= *)
(* The Weierstrass p-function at an N-torsion point (r t + s) / N of the     *)
(* lattice Z t + Z (N nonzero, r < N, s < N) is a weight 2 modular form for  *)
(* Gamma(N); its slash by A in SL2(Z) is the same function at the torsion    *)
(* point of (r, s) A reduced mod N; and if (r, s) is not (0, 0) it tends,    *)
(* as Im t tends to infinity, to -pi^2/3, plus pi^2 / sin(pi s / N)^2 when   *)
(* r = 0.                                                                    *)
(*                                                                           *)
(* The theorem is WEIERSTRASSP_TORSION_MODULAR_SLASH_LIMIT (the limit as Im  *)
(* t tends to infinity is stated as the difference with the limit tending to *)
(* Cx(&0) at at_im_posinfinity).                                             *)
(*                                                                           *)
(* The helpers WM_ are local lets of the theorem. Route: wp t 0 = 0          *)
(* (WM_ZERO); WP_MOEBIUS gives the slash at (r t + s) / N as wp at (p t +    *)
(* q) / N with (p, q) = (r, s) A (WM_SLASH0); a lattice shift                *)
(* (WP_PERIODIC, TORSION_POINT_NOT_IN_LATTICE) reduces (p, q) mod N          *)
(* (WM_RED), and det A = 1 rules out a reduction to (0, 0) unless            *)
(* r = s = 0 (WM_SLASH); WP_TORSION_QN_HOLOMORPHIC_PERIODIC gives the        *)
(* holomorphy and the bounds (WM_HB), hence the modular form (WM_MF);        *)
(* QEXPANSION_LIMIT with WP_TORSION_QN_EXPANSION gives the limit             *)
(* (2 pi i)^2 wptors_coeff N r s 0 (WM_LIM), evaluated by WM_CONST with      *)
(* zeta^s / (1 - zeta^s)^2 = -1 / (4 sin(pi s / N)^2) (WM_SIN).              *)
(* ========================================================================= *)

needs "FLT/mf_wptorspkg.ml";;

let WEIERSTRASSP_TORSION_MODULAR_SLASH_LIMIT =
  let WM_ZERO = prove
   (`!t. wp t (Cx(&0)) = Cx(&0)`,
    GEN_TAC THEN REWRITE_TAC[wp] THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_EQ THEN EXISTS_TAC `\x:int#int. Cx(&0)` THEN
    REWRITE_TAC[USUMS_ZERO; wpterm; IN_UNIV] THEN
    REWRITE_TAC[COMPLEX_SUB_LZERO; COMPLEX_POW_NEG; ARITH; COMPLEX_SUB_REFL]) in
  let WM_SLASH0 = prove
   (`!N r s A t.
       ~(N = 0) /\ A IN group_carrier modular_group /\ t IN upper_halfplane
       ==> modular_slash (&2) A (\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N))) t =
           wp t ((Cx(real_of_int(&r * A$1$1 + &s * A$2$1)) * t +
                  Cx(real_of_int(&r * A$1$2 + &s * A$2$2))) / Cx(&N))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_SLASH_NUM] THEN
    MP_TAC(SPECL [`A:mat2`; `t:complex`] AUTOMORPHY_FACTOR_NONZERO_MODULAR)
    THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`A:mat2`; `t:complex`;
      `(Cx(real_of_int(&r * (A:mat2)$1$1 + &s * A$2$1)) * t +
        Cx(real_of_int(&r * A$1$2 + &s * A$2$2))) / Cx(&N)`]
      WP_MOEBIUS) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(Cx(&r) * fractional_linear A t + Cx(&s)) / Cx(&N) =
      ((Cx(real_of_int(&r * A$1$1 + &s * A$2$1)) * t +
        Cx(real_of_int(&r * A$1$2 + &s * A$2$2))) / Cx(&N)) /
            automorphy_factor A t`
    SUBST1_TAC THENL
     [REWRITE_TAC[FRACTIONAL_LINEAR_AUTOMORPHY_FACTOR] THEN
      UNDISCH_TAC `~(automorphy_factor A t = Cx(&0))` THEN
      REWRITE_TAC[JFAC_CD; int_add_th; int_mul_th; int_of_num_th;
                  CX_ADD; CX_MUL] THEN
      SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `~(automorphy_factor A t = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD) in
  let WM_RED = prove
   (`!N p q m n t.
       ~(N = 0) /\ t IN upper_halfplane /\ m < N /\ n < N /\
           ~(m = 0 /\ n = 0) /\
       (&N:int) divides (p - &m) /\ (&N:int) divides (q - &n)
       ==> wp t ((Cx(real_of_int p) * t + Cx(real_of_int q)) / Cx(&N)) =
           wp t ((Cx(&m) * t + Cx(&n)) / Cx(&N))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `l:int`) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `k:int`) THEN
    SUBGOAL_THEN
     `(Cx(real_of_int p) * t + Cx(real_of_int q)) / Cx(&N) =
      (Cx(&m) * t + Cx(&n)) / Cx(&N) + mf_lat t (k,l)`
    SUBST1_TAC THENL
     [REWRITE_TAC[mf_lat; FST; SND] THEN
      SUBGOAL_THEN `(p:int) = &m + &N * k /\ (q:int) = &n + &N * l`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [ASM_REWRITE_TAC[GSYM(INT_ARITH `p - m:int = x <=> p = m + x`)];
        ALL_TAC] THEN
      REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; CX_ADD; CX_MUL] THEN
      SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
      CONV_TAC COMPLEX_FIELD;
      MATCH_MP_TAC WP_PERIODIC THEN
      ASM_SIMP_TAC[TORSION_POINT_NOT_IN_LATTICE] THEN
      REWRITE_TAC[IN_LATTICE] THEN MESON_TAC[]]) in
  let WM_SLASH = prove
   (`!N r s A t.
       ~(N = 0) /\ r < N /\ s < N /\ A IN group_carrier modular_group /\
           t IN upper_halfplane
       ==> modular_slash (&2) A (\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N))) t =
           wp t
              ((Cx(&(num_of_int((&r * A$1$1 + &s * A$2$1) rem &N))) * t +
                Cx(&(num_of_int((&r * A$1$2 + &s * A$2$2) rem &N)))) /
               Cx(&N))`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[WM_SLASH0] THEN
    ASM_CASES_TAC `r = 0 /\ s = 0` THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
      REWRITE_TAC[INT_MUL_LZERO; INT_ADD_LID; INT_REM_ZERO;
                  NUM_OF_INT_OF_NUM; int_of_num_th];
      ALL_TAC] THEN
    ABBREV_TAC `p = &r * (A:mat2)$1$1 + &s * A$2$1` THEN
    ABBREV_TAC `q = &r * (A:mat2)$1$2 + &s * A$2$2` THEN
    SUBGOAL_THEN `~(&N:int = &0) /\ &0:int < &N` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:int. &(num_of_int(x rem &N)) = x rem &N` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:int. (&N:int) divides (x - x rem &N)` ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[int_divides] THEN EXISTS_TAC `x div &N` THEN
      MP_TAC(SPECL [`x:int`; `&N:int`] INT_DIVISION) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC WM_RED THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[INT_LT_REM; INT_REM_EQ_0] THEN STRIP_TAC THEN
    UNDISCH_TAC `~(r = 0 /\ s = 0)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(A:mat2)$1$1 * A$2$2 - A$1$2 * A$2$1 = &1`
    ASSUME_TAC THENL
     [MP_TAC(SPEC `A:mat2` IN_SL2Z_DET) THEN ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`A:mat2`,`A:mat2`) THEN
      REWRITE_TAC[FORALL_MAT2; INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&N:int) divides &r /\ (&N:int) divides &s` MP_TAC THENL
     [MP_TAC(INTEGER_RULE
       `!n p q r s a b c d:int.
          r * a + s * c = p /\ r * b + s * d = q /\ a * d - b * c = &1 /\
          n divides p /\ n divides q ==> n divides r /\ n divides s`) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`p:int`; `q:int`; `(A:mat2)$1$1`; `(A:mat2)$1$2`; `(A:mat2)$2$1`;
        `(A:mat2)$2$2`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM num_divides] THEN ASM_MESON_TAC[DIVIDES_LE; NOT_LT]]) in
  let WM_HB = prove
   (`!N r s.
       ~(N = 0) /\ r < N /\ s < N
       ==> (\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N))) holomorphic_on
           upper_halfplane /\
           bounded_at_infinity (\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `r = 0 /\ s = 0` THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; complex_div; WM_ZERO] THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST; BOUNDED_AT_INFINITY_CONST];
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `r:num`; `s:num`]
      WP_TORSION_QN_HOLOMORPHIC_PERIODIC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `c = (Cx(&2) * Cx pi * ii) pow 2` THEN
    SUBGOAL_THEN `~(c = Cx(&0))` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN
      REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_ENTIRE; CX_INJ; II_NZ; PI_NZ;
                  REAL_OF_NUM_EQ; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N))) =
      (\t. c * (\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) / c) t)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN BETA_TAC THEN
      UNDISCH_TAC `~(c = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST];
      MATCH_MP_TAC BOUNDED_AT_INFINITY_CMUL THEN ASM_REWRITE_TAC[]]) in
  let WM_MF = prove
   (`!N r s.
       ~(N = 0) /\ r < N /\ s < N
       ==> modular_form 2 (principal_congruence_subgroup N)
             (\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN
    BETA_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID] THEN
    ASM_SIMP_TAC[WM_HB] THEN
    SUBGOAL_THEN `!x:int. num_of_int(x rem &N) < N` ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
      SUBGOAL_THEN `~(&N:int = &0)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_POS] THEN
      MATCH_MP_TAC INT_LT_REM THEN REWRITE_TAC[INT_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[PRINCIPAL_CONGRUENCE_SUBGROUP_ALT; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[WM_SLASH] THEN
      SUBGOAL_THEN
       `(&r * (A:mat2)$1$1 + &s * A$2$1) rem &N = &r /\
        (&r * A$1$2 + &s * A$2$2) rem &N = &s`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[INT_REM_UNIQUE; INT_POS; INT_ABS_NUM; INT_OF_NUM_LT] THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [ASM_MESON_TAC[INTEGER_RULE
           `!n a c r s:int. (a == &1) (mod n) /\ (c == &0) (mod n)
                            ==> (r * a + s * c == r) (mod n)`];
          ASM_MESON_TAC[INTEGER_RULE
           `!n b d r s:int. (b == &0) (mod n) /\ (d == &1) (mod n)
                            ==> (r * b + s * d == s) (mod n)`]];
        REWRITE_TAC[NUM_OF_INT_OF_NUM]];
      X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`modular_slash (&2) A (\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)))`;
        `\t. wp t
              ((Cx(&(num_of_int((&r * (A:mat2)$1$1 + &s * A$2$1) rem &N))) *
                t +
                Cx(&(num_of_int((&r * A$1$2 + &s * A$2$2) rem &N)))) /
               Cx(&N))`]
       BOUNDED_AT_INFINITY_EQ) THEN
      ASM_SIMP_TAC[WM_SLASH] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[WM_HB]]) in
  let WM_SIN = prove
   (`!N s. 0 < s /\ s < N
           ==> cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s /
               (Cx(&1) - cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s) pow 2 =
               --(Cx(&1) / (Cx(&4) * csin(Cx pi * Cx(&s) / Cx(&N)) pow 2))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s =
      cexp(ii * (Cx pi * Cx(&s) / Cx(&N))) pow 2`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
      REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(cexp(ii * (Cx pi * Cx(&s) / Cx(&N))) pow 2 = Cx(&1))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM CEXP_N] THEN
      SUBGOAL_THEN `Cx(&s) * Cx(&2) * Cx pi * ii / Cx(&N) =
                    Cx(&2) * Cx pi * ii * Cx(&s / &N)` SUBST1_TAC THENL
       [REWRITE_TAC[CX_DIV; complex_div] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_ROOT_UNITY_EQ_1] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[csin; COMPLEX_MUL_LNEG; CEXP_NEG] THEN
    MP_TAC(SPEC `ii * (Cx pi * Cx(&s) / Cx(&N))` CEXP_NZ) THEN
    UNDISCH_TAC `~(cexp(ii * (Cx pi * Cx(&s) / Cx(&N))) pow 2 = Cx(&1))` THEN
    MP_TAC COMPLEX_POW_II_2 THEN
    SPEC_TAC(`cexp(ii * (Cx pi * Cx(&s) / Cx(&N)))`,`w:complex`) THEN
    CONV_TAC COMPLEX_FIELD) in
  let WM_CONST = prove
   (`!N r s.
       ~(N = 0) /\ r < N /\ s < N /\ ~(r = 0 /\ s = 0)
       ==> (Cx(&2) * Cx pi * ii) pow 2 * wptors_coeff N r s 0 =
           --(Cx pi pow 2 / Cx(&3)) +
           (if r = 0 then Cx pi pow 2 / csin(Cx pi * Cx(&s) / Cx(&N)) pow 2
            else Cx(&0))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `wptors_lambert N r s 0 = Cx(&0)` ASSUME_TAC THENL
     [REWRITE_TAC[wptors_lambert] THEN
      SUBGOAL_THEN
       `{x | x IN from 1 CROSS from 1 /\ (N * FST x + r) * SND x = 0} = {} /\
        {x | x IN from 1 CROSS from 1 /\ (N * FST x - r) * SND x = 0} = {} /\
        {x | x IN from 1 CROSS from 1 /\ N * FST x * SND x = 0} = {}`
       (fun th -> REWRITE_TAC[th; VSUM_CLAUSES; COMPLEX_VEC_0]) THENL
       [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; FORALL_PAIR_THM;
                    IN_CROSS; IN_FROM; FST; SND; MULT_EQ_0; ADD_EQ_0;
                    SUB_EQ_0] THEN
        REPEAT STRIP_TAC THEN TRY ASM_ARITH_TAC THEN
        MP_TAC(SPECL [`N:num`; `1`; `p1:num`] LE_MULT_LCANCEL) THEN
        ASM_ARITH_TAC;
        CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[wptors_coeff; DIVIDES_0; COMPLEX_ADD_RID] THEN
    ASM_CASES_TAC `r = 0` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `0 < s` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[WM_SIN] THEN
      ASM_CASES_TAC `csin(Cx pi * Cx(&s) / Cx(&N)) = Cx(&0)` THENL
       [ASM_REWRITE_TAC[COMPLEX_POW_2; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                        complex_div; COMPLEX_INV_0; COMPLEX_NEG_0] THEN
        MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
        MP_TAC COMPLEX_POW_II_2 THEN
        UNDISCH_TAC `~(csin(Cx pi * Cx(&s) / Cx(&N)) = Cx(&0))` THEN
        CONV_TAC COMPLEX_FIELD];
      ASM_SIMP_TAC[DIV_0; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
      MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD]) in
  let WM_LIM = prove
   (`!N r s.
       ~(N = 0) /\ r < N /\ s < N /\ ~(r = 0 /\ s = 0)
       ==> ((\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) -
                 (--(Cx pi pow 2 / Cx(&3)) +
                  (if r = 0
                   then Cx pi pow 2 / csin(Cx pi * Cx(&s) / Cx(&N)) pow 2
                   else Cx(&0)))) --> Cx(&0)) at_im_posinfinity`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `r:num`; `s:num`] WM_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `~((Cx(&2) * Cx pi * ii) pow 2 = Cx(&0))` ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_ENTIRE; CX_INJ; II_NZ; PI_NZ;
                  REAL_OF_NUM_EQ; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) -
           (Cx(&2) * Cx pi * ii) pow 2 * wptors_coeff N r s 0) =
      (\t. (Cx(&2) * Cx pi * ii) pow 2 *
           (\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) /
                (Cx(&2) * Cx pi * ii) pow 2 - wptors_coeff N r s 0) t)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN BETA_TAC THEN
      UNDISCH_TAC `~((Cx(&2) * Cx pi * ii) pow 2 = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC VANISHING_AT_INFINITY_CMUL THEN
    MP_TAC(ISPECL
     [`&N:real`;
      `\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) / (Cx(&2) * Cx pi * ii) pow 2`;
      `wptors_coeff N r s`] QEXPANSION_LIMIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN CONJ_TAC THENL
       [ASM_ARITH_TAC;
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN BETA_TAC THEN
        MATCH_MP_TAC WP_TORSION_QN_EXPANSION THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY] THEN BETA_TAC THEN
    MESON_TAC[REAL_LT_IMP_LE]) in
  prove
   (`!(N:num) (r:num) (s:num).
      ~(N = 0) /\ r < N /\ s < N
      ==> modular_form 2 (principal_congruence_subgroup N)
            (\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N))) /\
          (!A t.
             A IN group_carrier modular_group /\ t IN upper_halfplane
             ==> modular_slash (&2) A
                 (\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N))) t =
                 wp t
                    ((Cx(&(num_of_int
                             ((&r * A$1$1 + &s * A$2$1) rem &N))) * t +
                      Cx(&(num_of_int
                             ((&r * A$1$2 + &s * A$2$2) rem &N)))) /
                     Cx(&N))) /\
          (~(r = 0 /\ s = 0)
           ==> ((\t. wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) -
                     (--(Cx pi pow 2 / Cx(&3)) +
                      (if r = 0
                       then Cx pi pow 2 / csin(Cx pi * Cx(&s) / Cx(&N)) pow 2
                       else Cx(&0)))) --> Cx(&0)) at_im_posinfinity)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[WM_MF; WM_SLASH; WM_LIM]);;
