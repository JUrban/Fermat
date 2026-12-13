(* ======================================================================= *)
(* A primitive f of an h-periodic function g on the upper half-plane       *)
(* that vanishes at infinity is itself h-periodic: f(z + h) - f(z) is      *)
(* constant on the upper half-plane and bounded by e * h high up, for      *)
(* every e > 0.                                                            *)
(*                                                                         *)
(* CUSP_FORM_HECKE_DIAG_INVARIANT_TRANSLATE and                            *)
(* CUSP_FORM_GAMMA0_TRANSLATE_POW_INV_ZERO, after                          *)
(* CUSP_FORM_SLASH_PERIOD_INTEGRAL_ZERO: for q a prime not dividing R and  *)
(* y a cusp form of Gamma0(R) whose slash by diag(q,1) is invariant under  *)
(* Gamma0(R), y is invariant under the translations z |-> z + 1 / q^j (k a *)
(* num; by a Bezout identity b1 q + b2 R = 1, which gives y((z + b2) / q)  *)
(* = q^k y(q z) and so turns each period s of y into s / q^2); and for 1 < *)
(* q a cusp form of Gamma0(R) invariant under every translation z |-> z +  *)
(* 1 / q^j is zero on the upper half-plane (by its q-expansion,            *)
(* QEXPANSION_UNIQUE and QEXPANSION_VANISHING).                            *)
(*                                                                         *)
(* The two REAL_ARITH quotations of the period lemma type their variables  *)
(* as (h:real) and (x:real), so that the proof also replays under the int, *)
(* num and complex priorities.                                             *)
(* ======================================================================= *)
(* Pruned for this repository: 2 of the 5 theorems of this file are kept.    *)

needs "FLT/mf_level1.ml";;
needs "FLT/mf_periods.ml";;

(* ----------------------------------------------------------------------- *)
(* For a cusp form h for Gamma1(M) and A in SL2(Z), modular_slash (&k) A h *)
(* is M-periodic, holomorphic and vanishes at infinity, so a primitive is  *)
(* M-periodic (PRIMITIVE_PERIODIC_OF_VANISHING): the integral of           *)
(* modular_slash (&k) A h over one period of a horizontal line is zero     *)
(* (FTC).                                                                  *)
(* ----------------------------------------------------------------------- *)

let CUSP_FORM_HECKE_DIAG_INVARIANT_TRANSLATE = prove
 (`!R q k (y:complex->complex).
        ~(R = 0) /\ prime q /\ ~(q divides R) /\
            cusp_form k (congruence_subgroup_0 R) y /\
        (!A z. A IN congruence_subgroup_0 R /\ z IN upper_halfplane
               ==> modular_slash (&k) A
                   (modular_slash (&k) (ring_mat2 (&q) (&0) (&0) (&1)) y) z =
                   modular_slash (&k) (ring_mat2 (&q) (&0) (&0) (&1)) y z)
        ==> !j z. z IN upper_halfplane ==> y(z + Cx(inv(&q pow j))) = y z`,
  let PPER_HECKE_DIAG_KEY = prove
   (`!R q k (b1:int) (b2:int) (y:complex->complex).
          ~(R = 0) /\ ~(q = 0) /\ b1 * &q + b2 * &R = &1 /\
          modular_form k (congruence_subgroup_0 R) y /\
          (!A z. A IN congruence_subgroup_0 R /\ z IN upper_halfplane
                 ==> modular_slash (&k) A
                     (modular_slash (&k) (ring_mat2 (&q) (&0) (&0) (&1):mat2)
                      y) z =
                     modular_slash (&k) (ring_mat2 (&q) (&0) (&0) (&1):mat2) y
                         z)
          ==> !z. z IN upper_halfplane
                  ==> y((z + Cx(real_of_int b2)) / Cx(&q)) =
                      Cx(&q) pow k * y(Cx(&q) * z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM(LABEL_TAC "H") THEN
    FIRST_ASSUM(LABEL_TAC "inv" o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID]) THEN
    SUBGOAL_THEN
     `modular_slash (&k) (ring_mat2 (&q) (&0) (&0) (&1):mat2)
         (y:complex->complex) =
      \w. y(Cx(&q) * w)` ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2;
                  FRACTIONAL_LINEAR_MAT2; int_of_num_th] THEN
      BETA_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
                  COMPLEX_DIV_1; COMPLEX_POW_ONE; COMPLEX_INV_1;
                    COMPLEX_MUL_LID];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(Cx(&q) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `~(Cx(&R) * z + Cx(&1) = Cx(&0))` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN
      REWRITE_TAC[IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID] THEN
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ; GSYM IN_UPPER_HALFPLANE];
      ALL_TAC] THEN
    SUBGOAL_THEN `Cx(&q) * (z / (Cx(&R) * z + Cx(&1))) IN
        upper_halfplane` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(ring_mat2 (&1) (&0) (&R) (&1):mat2)`; `z:complex`]
             FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE) THEN
      ANTS_TAC THENL
      [ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_of_num_th; COMPLEX_MUL_LID;
                  COMPLEX_ADD_RID] THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `automorphy_factor (ring_mat2 (&1) (&0) (&R) (&1):mat2) z =
         Cx(&R) * z + Cx(&1) /\
      fractional_linear (ring_mat2 (&1) (&0) (&R) (&1):mat2) z =
          z / (Cx(&R) * z + Cx(&1))`
     STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
                  int_of_num_th; COMPLEX_MUL_LID;
       COMPLEX_ADD_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `automorphy_factor (ring_mat2 b1 b2 (--(&R)) (&q):mat2)
         (Cx(&q) * (z / (Cx(&R) * z + Cx(&1)))) =
      Cx(&q) / (Cx(&R) * z + Cx(&1)) /\
      fractional_linear (ring_mat2 b1 b2 (--(&R)) (&q):mat2)
          (Cx(&q) * (z / (Cx(&R) * z + Cx(&1))))
        =
      (z + Cx(real_of_int b2)) / Cx(&q)`
     STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
                  int_of_num_th; int_neg_th; CX_NEG] THEN
      SUBGOAL_THEN
       `--Cx(&R) * (Cx(&q) * (z / (Cx(&R) * z + Cx(&1)))) + Cx(&q) =
        Cx(&q) / (Cx(&R) * z + Cx(&1))` SUBST1_TAC THENL
       [UNDISCH_TAC `~(Cx(&R) * z + Cx(&1) = Cx(&0))` THEN
         CONV_TAC COMPLEX_FIELD;
        ALL_TAC] THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `Cx(real_of_int b1) * Cx(&q) + Cx(real_of_int b2) * Cx(&R) = Cx(&1)`
       MP_TAC THENL
       [REWRITE_TAC[GSYM CX_MUL; GSYM CX_ADD; CX_INJ] THEN
        UNDISCH_TAC `(b1:int) * &q + b2 * &R = &1` THEN
        DISCH_THEN(MP_TAC o AP_TERM `real_of_int`) THEN
        REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th];
        ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC
       [`~(Cx(&q) = Cx(&0))`; `~(Cx(&R) * z + Cx(&1) = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    USE_THEN "H"
    (MP_TAC o SPECL [`(ring_mat2 (&1) (&0) (&R) (&1):mat2)`; `z:complex`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM;
                      IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
      CONJ_TAC THENL
       [INT_ARITH_TAC; MATCH_ACCEPT_TAC(INTEGER_RULE `!x:int. x divides x`)];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SLASH_APPLY] THEN BETA_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "inv" (MP_TAC o SPECL
     [`(ring_mat2 b1 b2 (--(&R)) (&q):mat2)`; `Cx(&q) *
      (z / (Cx(&R) * z + Cx(&1)))`])
     THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM;
                      IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `(b1:int) * &q + b2 * &R = &1` THEN INT_ARITH_TAC;
        MATCH_ACCEPT_TAC(INTEGER_RULE `!x:int. x divides --x`)];
      ALL_TAC] THEN
    REWRITE_TAC[SLASH_APPLY; COMPLEX_MUL_LID] THEN BETA_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN
    SUBGOAL_THEN
     `~((Cx(&R) * z + Cx(&1)) pow k = Cx(&0)) /\ ~(Cx(&q) pow k = Cx(&0))`
     MP_TAC THENL [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_POW_DIV] THEN
    SPEC_TAC(`(Cx(&R) * z + Cx(&1)) pow k`,`c:complex`) THEN
    SPEC_TAC(`Cx(&q) pow k`,`d:complex`) THEN
    REPEAT GEN_TAC THEN CONV_TAC COMPLEX_FIELD) in
  let PPER_HECKE_DIAG_STEP = prove
   (`!q k b (y:complex->complex) s.
          ~(q = 0) /\
          (!z. z IN upper_halfplane
               ==> y((z + Cx b) / Cx(&q)) = Cx(&q) pow k * y(Cx(&q) * z)) /\
          (!z. z IN upper_halfplane ==> y(z + Cx s) = y z)
          ==> !z. z IN upper_halfplane ==> y(z + Cx(s / &q pow 2)) = y z`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "K") (LABEL_TAC "P"))) THEN
    X_GEN_TAC `v:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(Cx(&q) = Cx(&0)) /\ &0 < (&q:real)` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; REAL_OF_NUM_LT; LT_NZ];
       ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(&q) * v - Cx b IN upper_halfplane /\
      Cx(&q) * (v + Cx(s / &q pow 2)) - Cx b IN upper_halfplane /\
      Cx(&q) * (Cx(&q) * v - Cx b) IN upper_halfplane`
     STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `v IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_SUB; IM_ADD; IM_MUL_CX; IM_CX;
                  REAL_SUB_RZERO; REAL_ADD_RID] THEN
      DISCH_TAC THEN ASM_SIMP_TAC[REAL_LT_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(Cx(&q) * v - Cx b + Cx b) / Cx(&q) = v /\
      (Cx(&q) * (v + Cx(s / &q pow 2)) - Cx b + Cx b) / Cx(&q) =
      v + Cx(s / &q pow 2) /\
      Cx(&q) * (Cx(&q) * (v + Cx(s / &q pow 2)) - Cx b) =
      Cx(&q) * (Cx(&q) * v - Cx b) + Cx s`
     STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[CX_DIV; CX_POW] THEN
      UNDISCH_TAC `~(Cx(&q) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REMOVE_THEN "K" (fun th -> MP_TAC(SPEC `Cx(&q) * v - Cx b` th) THEN
      MP_TAC(SPEC `Cx(&q) * (v + Cx(s / &q pow 2)) - Cx b` th)) THEN
    REMOVE_THEN "P" (MP_TAC o SPEC `Cx(&q) * (Cx(&q) * v - Cx b)`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `modular_form k (congruence_subgroup_0 R) y` ASSUME_TAC THENL
   [ASM_MESON_TAC[CUSP_FORM_IMP_MODULAR_FORM]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `?b1 b2:int. b1 * &q + b2 * &R = &1` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`q:num`; `R:num`] PRIME_COPRIME_EQ) THEN
    ASM_REWRITE_TAC[num_coprime; int_coprime] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `w:int`)) THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `w:int`] THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`R:num`; `q:num`; `k:num`; `b1:int`; `b2:int`;
                `y:complex->complex`] PPER_HECKE_DIAG_KEY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane
      ==> (y:complex->complex)(z + Cx(&1)) = y z`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_MULT_PERIODIC_1 THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `R:num`; `(\A:mat2. Cx(&1))`] THEN
    BETA_TAC THEN ASM_REWRITE_TAC[GSYM MODULAR_FORM_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n m z. z IN upper_halfplane
           ==> (y:complex->complex)(z + Cx(&m / &q pow (2 * n))) = y z`
   ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES; real_pow; REAL_DIV_1] THEN
      INDUCT_TAC THEN REWRITE_TAC[COMPLEX_ADD_RID] THEN
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD; COMPLEX_ADD_ASSOC] THEN
      SUBGOAL_THEN `z + Cx(&m) IN upper_halfplane` ASSUME_TAC THENL
       [UNDISCH_TAC `z IN upper_halfplane` THEN
        REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID];
        ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `m:num` THEN
    MP_TAC(SPECL [`q:num`; `k:num`; `real_of_int b2`; `y:complex->complex`;
                  `(&m / &q pow (2 * n)):real`] PPER_HECKE_DIAG_STEP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(&m:real) / &q pow (2 * SUC n) = (&m / &q pow (2 * n)) / &q
      pow 2`
     SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `2 * SUC n = 2 * n + 2`; REAL_POW_ADD;
                  real_div; REAL_INV_MUL; REAL_MUL_ASSOC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `q EXP j`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&(q EXP j):real) / &q pow (2 * j) = inv(&q pow j)` SUBST1_TAC
    THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_POW; ARITH_RULE `2 * j = j + j`;
                REAL_POW_ADD] THEN
    MATCH_MP_TAC(REAL_FIELD `~((x:real) = &0) ==> x / (x * x) = inv x`) THEN
    ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ];
    DISCH_THEN ACCEPT_TAC]);;

let CUSP_FORM_GAMMA0_TRANSLATE_POW_INV_ZERO = prove
 (`!R q k (y:complex->complex).
        ~(R = 0) /\ 1 < q /\ cusp_form k (congruence_subgroup_0 R) y /\
        (!j z. z IN upper_halfplane ==> y(z + Cx(inv(&q pow j))) = y z)
        ==> !z. z IN upper_halfplane ==> y z = Cx(&0)`,
  let PPER_QNOME1_SHIFT = prove
   (`!z t. nome (&1) (z + Cx t) =
           cexp(Cx(&2) * Cx pi * ii * Cx t) * nome (&1) z`,
    REWRITE_TAC[nome; COMPLEX_DIV_1; GSYM CEXP_ADD] THEN
    REPEAT GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING) in
  let PPER_CEXP_FRAC_NE_1 = prove
   (`!t. &0 < t /\ t < &1 ==> ~(cexp(Cx(&2) * Cx pi * ii * Cx t) = Cx(&1))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `Cx(&2) * Cx pi * ii * Cx t = ii * Cx(&2 * pi * t)`
     SUBST_ALL_TAC THENL
     [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CEXP_EQ_1]) THEN
    REWRITE_TAC[IM_MUL_II; RE_CX] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `t = n:real` SUBST_ALL_TAC THENL
     [MP_TAC PI_POS THEN FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MP_TAC(SPECL [`&0:real`; `n:real`] REAL_LT_INTEGERS) THEN
    ASM_REWRITE_TAC[INTEGER_CLOSED] THEN ASM_REAL_ARITH_TAC) in
  let PPER_LT_EXP_SELF = prove
   (`!q n. 1 < q ==> n < q EXP n`,
    REPEAT STRIP_TAC THEN TRANS_TAC LTE_TRANS `2 EXP n` THEN
    REWRITE_TAC[LT_POW2_REFL] THEN MATCH_MP_TAC EXP_MONO_LE_IMP THEN
    ASM_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `modular_form k (congruence_subgroup_0 R) y` ASSUME_TAC THENL
   [ASM_MESON_TAC[CUSP_FORM_IMP_MODULAR_FORM]; ALL_TAC] THEN
  SUBGOAL_THEN `((y:complex->complex) --> Cx(&0)) at_im_posinfinity` ASSUME_TAC
  THENL
   [ASM_MESON_TAC[CUSP_FORM_ALT; CUSP_FORM_MULT_VANISHING]; ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "qe" o MATCH_MP MODULAR_FORM_GAMMA0_QEXPANSION) THEN
  MATCH_MP_TAC QEXPANSION_EQ_0 THEN
  MAP_EVERY EXISTS_TAC [`&1:real`; `qcoefficient (&1) (y:complex->complex)`]
  THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "qe" ACCEPT_TAC] THEN
  X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
   [MP_TAC(ISPECL [`&1:real`; `y:complex->complex`;
                   `qcoefficient (&1) (y:complex->complex)`]
                   QEXPANSION_VANISHING)
                     THEN
    ASM_REWRITE_TAC[REAL_LT_01];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\m. qcoefficient (&1) y m *
     cexp(Cx(&2) * Cx pi * ii * Cx(inv(&q pow n))) pow m)
     =
    qcoefficient (&1) (y:complex->complex)`
   MP_TAC THENL
   [MATCH_MP_TAC QEXPANSION_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`&1:real`; `y:complex->complex`] THEN
    REWRITE_TAC[REAL_LT_01] THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "qe" ACCEPT_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z + Cx(inv(&q pow n)) IN upper_halfplane` ASSUME_TAC THENL
     [UNDISCH_TAC `z IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "qe" (MP_TAC o SPEC `z + Cx(inv(&q pow n))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `z:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[PPER_QNOME1_SHIFT; COMPLEX_POW_MUL; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `n:num`) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(cexp(Cx(&2) * Cx pi * ii * Cx(inv(&q pow n))) pow n = Cx(&1))`
   MP_TAC THENL
   [REWRITE_TAC[GSYM CEXP_N] THEN
    SUBGOAL_THEN
     `Cx(&n) * Cx(&2) * Cx pi * ii * Cx(inv(&q pow n)) =
      Cx(&2) * Cx pi * ii * Cx(&n / &q pow n)`
     SUBST1_TAC THENL
     [REWRITE_TAC[real_div; CX_MUL] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC PPER_CEXP_FRAC_NE_1 THEN
    SUBGOAL_THEN `&0 < (&q:real) pow n /\ &n < (&q:real) pow n` STRIP_ASSUME_TAC
      THENL
     [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN
      ASM_SIMP_TAC[PPER_LT_EXP_SELF] THEN
      REWRITE_TAC[LT_NZ; EXP_EQ_0] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID]];
    CONV_TAC COMPLEX_RING]);;
