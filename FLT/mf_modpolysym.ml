(* ========================================================================= *)
(* The symmetry of the modular polynomial: for n > 1, Phi_n(x, y) = Phi_n(y, *)
(* x), i.e. modular_polynomial n k i = modular_polynomial n i k              *)
(* (MODULAR_POLYNOMIAL_SYMMETRIC), so the degree of Phi_n in j is at most    *)
(* psi(n) as in x (MODULAR_POLYNOMIAL_DEGREE_J).                             *)
(*                                                                           *)
(*   modpoly_eval, MODPOLY_EVAL_CARD, MODPOLY_EVAL_PRODUCT,                  *)
(*   MODPOLY_EVAL_MONIC, MODPOLY_EVAL_ROOT, MODPOLY_EVAL_FRICKE,             *)
(*   MODPOLY_EVAL_SWAP_SUM and MODPOLY_EVAL_SWAP_FACTOR.                     *)
(*                                                                           *)
(*   COMPLEX_POLYFUN_COEFF_EQ, CARD_HNF_PRIM_LE_MUL, MODPOLY_LEADING_COEFF,  *)
(*   MODPOLY_EVAL_FINITE_ROOTS, JINV_HNF_PRIM_NOT_FIXED,                     *)
(*   MODPOLY_EVAL_DIAGONAL_NONZERO, MODPOLY_EVAL_SWAP_SIGN,                  *)
(*   MODPOLY_EVAL_SYMMETRIC, MODULAR_POLYNOMIAL_SYMMETRIC and                *)
(*   MODULAR_POLYNOMIAL_DEGREE_J.                                            *)
(*                                                                           *)
(* Proofs. With P = modpoly_eval n, P(j(n z), j(z)) = 0, and the Fricke      *)
(* involution z -> -1/(n z) gives P(j(z), j(n z)) = 0. Dividing P(y, x) by   *)
(* the monic P(x, y) over the polynomials in y (POLY_MONIC_DIVISION_CLASS),  *)
(* the remainder vanishes at (j(n z), j(z)) with degree < psi(n) in x, so it *)
(* is zero (MODULAR_POLYNOMIAL_MINIMAL): P(y, x) = P(x, y) H(x, y).          *)
(* Swapping, H(x, y) H(y, x) = 1 off the finitely many roots of P(., y),     *)
(* hence everywhere; H has no zeros, so it is a constant c (FTA) with        *)
(* c^2 = 1, and c = 1 since P(j(z), j(z)) is not identically zero (no M in   *)
(* hnf_prim n fixes j when n > 1, JINV_AFFINE_INVARIANT).                    *)
(* ========================================================================= *)

needs "FLT/mf_cpolyfun.ml";;
needs "FLT/mf_modpolymin.ml";;
let mf_modpolysym_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The two-variable modular polynomial                                       *)
(* modpoly_eval n x y = sum_(k,i) Phi_n[k][i] y^i x^k (indices up to         *)
(* n psi(n)): at y = j(z) the product of the x - j(M z), monic in x, with    *)
(* the root x = j(n z); by the Fricke involution z -> -1/(n z), also         *)
(* P(j(z), j(n z)) = 0.                                                      *)
(* ------------------------------------------------------------------------- *)

let modpoly_eval = new_definition
 `modpoly_eval n (x:complex) (y:complex) =
    vsum (0..n * CARD(hnf_prim n))
     (\k. vsum (0..n * CARD(hnf_prim n))
            (\i. modular_polynomial n k i * y pow i) * x pow k)`;;

let MODPOLY_EVAL_CARD = prove
 (`!n x y. ~(n = 0)
           ==> modpoly_eval n x y =
               vsum (0..CARD(hnf_prim n))
                (\k. vsum (0..n * CARD(hnf_prim n))
                       (\i. modular_polynomial n k i * y pow i) * x pow k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modpoly_eval] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULAR_POLYNOMIAL) THEN
  MATCH_MP_TAC VSUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_NUMSEG; LE_0] THEN CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD(hnf_prim n)` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `x:num = 1 * x`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `CARD(hnf_prim n) < k` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO]]);;

let MODPOLY_EVAL_PRODUCT = prove
 (`!n x z. ~(n = 0) /\ z IN upper_halfplane
           ==> modpoly_eval n x (klein_j z) =
               cproduct (hnf_prim n) (\M. x - klein_j(fractional_linear M z))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODPOLY_EVAL_CARD] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_POLYNOMIAL) THEN
  DISCH_THEN(MP_TAC o SPECL [`x:complex`; `z:complex`] o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let MODPOLY_EVAL_MONIC = prove
 (`!n. ~(n = 0)
       ==> ?K. CARD(hnf_prim n) = SUC K /\
               !x y. modpoly_eval n x y =
                     x pow (SUC K) +
                     vsum (0..K)
                      (\k. vsum (0..n * CARD(hnf_prim n))
                             (\i. modular_polynomial n k i * y pow i) *
                           x pow k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(CARD(hnf_prim n) = 0)` MP_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; FINITE_HNF_PRIM; GSYM MEMBER_NOT_EMPTY] THEN
    ASM_MESON_TAC[HNF_PRIM_DIAG];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `K:num` o
    MATCH_MP (MESON[num_CASES] `~(n = 0) ==> ?m. n = SUC m`)) THEN
  EXISTS_TAC `K:num` THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`n:num`; `x:complex`; `y:complex`] MODPOLY_EVAL_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
  SUBGOAL_THEN
   `vsum (0..n * SUC K) (\i. modular_polynomial n (SUC K) i * y pow i) =
    Cx(&1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP MODULAR_POLYNOMIAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    TRANS_TAC EQ_TRANS
     `vsum (0..n * SUC K) (\i. if i = 0 then Cx(&1) else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
                      COMPLEX_VEC_0];
      REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0]];
    REWRITE_TAC[COMPLEX_MUL_LID] THEN REWRITE_TAC[COMPLEX_ADD_AC]]);;

let MODPOLY_EVAL_ROOT = prove
 (`!n z. ~(n = 0) /\ z IN upper_halfplane
         ==> modpoly_eval n (klein_j(Cx(&n) * z)) (klein_j z) = Cx(&0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODPOLY_EVAL_PRODUCT] THEN
  ASM_SIMP_TAC[CPRODUCT_EQ_0; FINITE_HNF_PRIM] THEN
  EXISTS_TAC `(ring_mat2 (&n) (&0) (&0) (&1):mat2)` THEN
  ASM_SIMP_TAC[HNF_PRIM_DIAG; MOEBIUS_HNF; COMPLEX_ADD_RID; COMPLEX_DIV_1;
               COMPLEX_SUB_REFL]);;

let MODPOLY_EVAL_FRICKE = prove
 (`!n z. ~(n = 0) /\ z IN upper_halfplane
         ==> modpoly_eval n (klein_j z) (klein_j(Cx(&n) * z)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Cx(&n) * z IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ; GSYM IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE; IM_CX]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `w = fractional_linear sl2_s (Cx(&n) * z)` THEN
  SUBGOAL_THEN `w IN upper_halfplane` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[SL2Z_DET_POS; MAT2_S_IN_SL2Z];
    ALL_TAC] THEN
  SUBGOAL_THEN `klein_j(Cx(&n) * z) = klein_j w /\
      klein_j z = klein_j(Cx(&n) * w)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "w" THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC KLEIN_J_FRACTIONAL_LINEAR THEN
      ASM_REWRITE_TAC[MAT2_S_IN_SL2Z];
      SUBGOAL_THEN `Cx(&n) * w = fractional_linear sl2_s z` SUBST1_TAC THENL
       [EXPAND_TAC "w" THEN REWRITE_TAC[FRACTIONAL_LINEAR_S] THEN
        UNDISCH_TAC `~(z = Cx(&0))` THEN UNDISCH_TAC `~(n = 0)` THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
        CONV_TAC COMPLEX_FIELD;
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC KLEIN_J_FRACTIONAL_LINEAR THEN
        ASM_REWRITE_TAC[MAT2_S_IN_SL2Z]]];
    MATCH_MP_TAC MODPOLY_EVAL_ROOT THEN ASM_REWRITE_TAC[]]);;

let MODPOLY_EVAL_SWAP_SUM = prove
 (`!n x y. modpoly_eval n y x =
           vsum (0..n * CARD(hnf_prim n))
            (\i. vsum (0..n * CARD(hnf_prim n))
                   (\k. modular_polynomial n k i * y pow k) * x pow i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modpoly_eval] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhs o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* Dividing P(y, x) by the monic P(x, y) over the polynomials in y, the      *)
(* remainder vanishes at (j(n z), j(z)) and has degree < psi(n), so it is    *)
(* zero (MODULAR_POLYNOMIAL_MINIMAL): P(y, x) = P(x, y) H(x, y).             *)
(* ------------------------------------------------------------------------- *)

let MODPOLY_EVAL_SWAP_FACTOR = prove
 (`!n. ~(n = 0)
       ==> ?H. (!x. cpolyfun (\y. H x y)) /\ (!y. cpolyfun (\x. H x y)) /\
               !x y. modpoly_eval n y x = modpoly_eval n x y * H x y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `K:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "lead")) o MATCH_MP MODPOLY_EVAL_MONIC) THEN
  MP_TAC(ISPECL
   [`cpolyfun`; `K:num`;
    `\k y. vsum (0..n * CARD(hnf_prim n))
             (\i. modular_polynomial n k i * y pow i)`]
   POLY_MONIC_DIVISION_CLASS) THEN
  REWRITE_TAC[CPOLYFUN_SUB; CPOLYFUN_MUL; CPOLYFUN_CONST; CPOLYFUN_NUMSEG] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`n * CARD(hnf_prim n)`;
    `\i y. vsum (0..n * CARD(hnf_prim n))
             (\k. modular_polynomial n k i * y pow k)`]) THEN
  REWRITE_TAC[CPOLYFUN_NUMSEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num->complex->complex`
    (X_CHOOSE_THEN `r:num->complex->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "div"))))) THEN
  SUBGOAL_THEN
   `!x y. modpoly_eval n y x =
          modpoly_eval n x y *
          vsum (0..n * CARD(hnf_prim n))
           (\k. (h:num->complex->complex) k y * x pow k) +
          vsum (0..K) (\k. (r:num->complex->complex) k y * x pow k)`
  (LABEL_TAC "div2") THENL
   [REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [MODPOLY_EVAL_SWAP_SUM] THEN
    USE_THEN "lead" (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV) [th]) THEN
    USE_THEN "div" (ACCEPT_TAC o SPECL [`x:complex`; `y:complex`]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!k y. k <= K ==> (r:num->complex->complex) k y = Cx(&0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:num->complex->complex`; `K:num`]
      CPOLYFUN_NUMSEG_FORM_FAMILY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `L:num` (X_CHOOSE_THEN `c:num->num->complex`
      ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`n:num`; `K:num`; `L:num`; `c:num->num->complex`]
      MODULAR_POLYNOMIAL_MINIMAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM CARD_HNF_PRIM_DEDEKIND_PSI] THEN ARITH_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `vsum (0..K) (\k. (r:num->complex->complex) k (klein_j z) *
                         klein_j(Cx(&n) * z) pow k)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_NUMSEG] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      USE_THEN "div2" (MP_TAC o SPECL [`klein_j(Cx(&n) * z)`; `klein_j z`])
      THEN
      REWRITE_TAC[MATCH_MP MODPOLY_EVAL_ROOT
                   (CONJ (ASSUME `~(n = 0)`) (ASSUME `z IN upper_halfplane`));
                  MATCH_MP MODPOLY_EVAL_FRICKE
                   (CONJ (ASSUME `~(n = 0)`) (ASSUME `z IN upper_halfplane`))]
                   THEN
      CONV_TAC COMPLEX_RING;
      DISCH_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      ASM_SIMP_TAC[IN_NUMSEG; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
    ALL_TAC] THEN
  EXISTS_TAC `\x y. vsum (0..n * CARD(hnf_prim n))
                     (\k. (h:num->complex->complex) k y * x pow k)` THEN
  REWRITE_TAC[CPOLYFUN_NUMSEG] THEN CONJ_TAC THENL
   [GEN_TAC THEN MP_TAC(ISPECL
     [`\k y. (h:num->complex->complex) k y * x pow k`;
      `0..n * CARD(hnf_prim n)`] CPOLYFUN_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`(h:num->complex->complex) i`;
                   `\y:complex. (x:complex) pow i`]
      CPOLYFUN_MUL) THEN
    ASM_REWRITE_TAC[CPOLYFUN_CONST; ETA_AX];
    REPEAT GEN_TAC THEN
    USE_THEN "div2" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    MATCH_MP_TAC(COMPLEX_RING `r = Cx(&0) ==> a * h + r = a * h`) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    ASM_SIMP_TAC[IN_NUMSEG; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]]);;

(* ------------------------------------------------------------------------- *)
(* Coefficient uniqueness, the leading coefficient and the finitely many     *)
(* roots of P(., y).                                                         *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POLYFUN_COEFF_EQ = prove
 (`!N (a:num->complex) b.
        (!x. vsum (0..N) (\i. a i * x pow i) = vsum (0..N) (\i. b i * x pow i))
        ==> !i. i <= N ==> a i = b i`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG; GSYM COMPLEX_SUB_RDISTRIB] THEN
  REWRITE_TAC[COMPLEX_POLYFUN_EQ_0; IN_NUMSEG; LE_0]);;

let CARD_HNF_PRIM_LE_MUL = prove
 (`!n. ~(n = 0) ==> CARD(hnf_prim n) <= n * CARD(hnf_prim n)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `x:num = 1 * x`] THEN
  REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC);;

let MODPOLY_LEADING_COEFF = prove
 (`!n y. ~(n = 0)
         ==> vsum (0..n * CARD(hnf_prim n))
              (\i. modular_polynomial n (CARD(hnf_prim n)) i * y pow i) =
             Cx(&1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP MODULAR_POLYNOMIAL) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..n * CARD(hnf_prim n)) (\i. if i = 0 then Cx(&1) else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
                    COMPLEX_VEC_0];
    REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0]]);;

let MODPOLY_EVAL_FINITE_ROOTS = prove
 (`!n y. ~(n = 0) ==> FINITE {x | modpoly_eval n x y = Cx(&0)}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[modpoly_eval; COMPLEX_POLYFUN_FINITE_ROOTS] THEN
  EXISTS_TAC `CARD(hnf_prim n)` THEN
  ASM_SIMP_TAC[MODPOLY_LEADING_COEFF; IN_NUMSEG; LE_0;
               CARD_HNF_PRIM_LE_MUL] THEN
  REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* For n > 1 no M in hnf_prim n fixes j (JINV_AFFINE_INVARIANT), so          *)
(* P(j(z), j(z)) is nonzero somewhere (HOLOMORPHIC_NONZERO_BALL).            *)
(* ------------------------------------------------------------------------- *)

let JINV_HNF_PRIM_NOT_FIXED = prove
 (`!n M. 1 < n /\ M IN hnf_prim n
         ==> ?z. z IN upper_halfplane /\
             ~(klein_j(fractional_linear M z) = klein_j z)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hnf_prim; IN_ELIM_THM; IN_HECKE_MATRICES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` (X_CHOOSE_THEN `d:num`
      STRIP_ASSUME_TAC))) ASSUME_TAC)) THEN
  REWRITE_TAC[MESON[] `(?z:complex. P z /\ ~Q z) <=> ~(!z. P z ==> Q z)`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(a * d = 0)`
   (STRIP_ASSUME_TAC o REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`&a / &d:real`; `&b / &d:real`] JINV_AFFINE_INVARIANT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN
      ASM_REWRITE_TAC[MOEBIUS_HNF] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN REWRITE_TAC[CX_DIV] THEN UNDISCH_TAC `~(d = 0)` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP (REAL_FIELD `x / y = &1 ==> ~(y = &0) ==> x = y`))
   ASSUME_TAC) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_EQ] THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `b = 0` SUBST_ALL_TAC THENL
   [ASM_CASES_TAC `b = 0` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `&b / &d:real` REAL_ABS_INTEGER_LEMMA) THEN
    ASM_REWRITE_TAC[REAL_DIV_EQ_0; REAL_OF_NUM_EQ; REAL_ABS_DIV;
                    REAL_ABS_NUM] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LT_NZ; REAL_MUL_LID;
                 REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `mat2_primitive M` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[mat2_primitive; RING_MAT2_COMPONENT] THEN
  DISCH_THEN(MP_TAC o SPEC `&d:int`) THEN
  REWRITE_TAC[GSYM num_divides; DIVIDES_ONE; DIVIDES_REFL; DIVIDES_0] THEN
  DISCH_THEN SUBST_ALL_TAC THEN ASM_ARITH_TAC);;

let MODPOLY_EVAL_DIAGONAL_NONZERO = prove
 (`!n. 1 < n ==> ?x. ~(modpoly_eval n x x = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `upper_halfplane`
         (INST_TYPE [`:mat2`,`:A`] HOLOMORPHIC_NONZERO_BALL)) THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `ii:complex` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `hnf_prim n`) THEN
  ASM_SIMP_TAC[FINITE_HNF_PRIM] THEN
  DISCH_THEN(MP_TAC o SPEC `\M:mat2. \z. klein_j z -
             klein_j(fractional_linear M z)`)
  THEN
  ANTS_TAC THENL
   [X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
      REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_KLEIN_J] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_JINV_MOEBIUS THEN
      MATCH_MP_TAC HNF_DET_POS THEN EXISTS_TAC `n:num` THEN
      ASM_MESON_TAC[HNF_PRIM_SUBSET; SUBSET];
      MP_TAC(SPECL [`n:num`; `M:mat2`] JINV_HNF_PRIM_NOT_FIXED) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      SIMP_TAC[COMPLEX_SUB_0] THEN MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` (X_CHOOSE_THEN `r:real`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(z:complex) IN upper_halfplane` ASSUME_TAC THENL
   [UNDISCH_TAC `ball(z:complex,r) SUBSET upper_halfplane` THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  EXISTS_TAC `klein_j z` THEN
  ASM_SIMP_TAC[MODPOLY_EVAL_PRODUCT; CPRODUCT_EQ_0; FINITE_HNF_PRIM;
               NOT_EXISTS_THM] THEN
  X_GEN_TAC `M:mat2` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`z:complex`; `M:mat2`]) THEN
  ASM_REWRITE_TAC[CENTRE_IN_BALL] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The symmetry: H(x, y) H(y, x) = 1, so H has no zeros and is a constant c  *)
(* with c^2 = 1 (FTA); the diagonal gives c = 1. Hence                       *)
(* Phi_n(x, y) = Phi_n(y, x) coefficientwise for n > 1, and the degree of    *)
(* Phi_n in j is at most psi(n).                                             *)
(* ------------------------------------------------------------------------- *)

let MODPOLY_EVAL_SWAP_SIGN = prove
 (`!n. ~(n = 0)
       ==> ?c. c pow 2 = Cx(&1) /\
               !x y. modpoly_eval n y x = c * modpoly_eval n x y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `H:complex->complex->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "Hx") (CONJUNCTS_THEN2 (LABEL_TAC "Hy")
      (LABEL_TAC "sw"))) o MATCH_MP MODPOLY_EVAL_SWAP_FACTOR) THEN
  SUBGOAL_THEN `!x y. (H:complex->complex->complex) x y * H y x = Cx(&1)`
  (LABEL_TAC "hh") THENL
   [X_GEN_TAC `x:complex` THEN X_GEN_TAC `y:complex` THEN
    MP_TAC(ISPEC `\x. Cx(&1) - (H:complex->complex->complex) x y * H y x`
      CPOLYFUN_FINITE_ROOTS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CPOLYFUN_SUB THEN REWRITE_TAC[CPOLYFUN_CONST] THEN
        MATCH_MP_TAC CPOLYFUN_MUL THEN
        USE_THEN "Hx" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "Hy" (fun th -> REWRITE_TAC[th]);
        MATCH_MP_TAC INFINITE_SUPERSET THEN
        EXISTS_TAC `(:complex) DIFF {x | modpoly_eval n x y = Cx(&0)}` THEN
        SIMP_TAC[INFINITE_DIFF_FINITE; EUCLIDEAN_SPACE_INFINITE;
                 MODPOLY_EVAL_FINITE_ROOTS; ASSUME `~(n = 0)`] THEN
        REWRITE_TAC[SUBSET; IN_DIFF; IN_UNIV; IN_ELIM_THM] THEN
        X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
        USE_THEN "sw" (MP_TAC o SPECL [`w:complex`; `y:complex`]) THEN
        USE_THEN "sw" (MP_TAC o SPECL [`y:complex`; `w:complex`]) THEN
        UNDISCH_TAC `~(modpoly_eval n w y = Cx(&0))` THEN
        CONV_TAC COMPLEX_FIELD];
      REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:complex`) THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. (H:complex->complex->complex) x y = H (Cx(&0)) y`
  (LABEL_TAC "cst") THENL
   [GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN X_GEN_TAC `y:complex` THEN
    MP_TAC(ISPEC `\x. (H:complex->complex->complex) x y`
      CPOLYFUN_NO_ROOTS_CONST) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "Hy" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `w:complex` THEN
    USE_THEN "hh" (MP_TAC o SPECL [`w:complex`; `y:complex`]) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. (H:complex->complex->complex) x y = H (Cx(&0)) (Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    USE_THEN "cst" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    USE_THEN "hh" (MP_TAC o SPECL [`Cx(&0)`; `y:complex`]) THEN
    USE_THEN "hh" (MP_TAC o SPECL [`Cx(&0)`; `Cx(&0)`]) THEN
    USE_THEN "cst" (fun th ->
      ONCE_REWRITE_TAC[SPECL [`y:complex`; `Cx(&0)`] th]) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  EXISTS_TAC `(H:complex->complex->complex) (Cx(&0)) (Cx(&0))` THEN
  CONJ_TAC THENL
   [USE_THEN "hh" (MP_TAC o SPECL [`Cx(&0)`; `Cx(&0)`]) THEN
    CONV_TAC COMPLEX_RING;
    REPEAT GEN_TAC THEN
    USE_THEN "sw" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    FIRST_ASSUM(SUBST1_TAC o SPECL [`x:complex`; `y:complex`]) THEN
    REWRITE_TAC[COMPLEX_MUL_SYM]]);;

let MODPOLY_EVAL_SYMMETRIC = prove
 (`!n x y. 1 < n ==> modpoly_eval n y x = modpoly_eval n x y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:complex` STRIP_ASSUME_TAC o
    MATCH_MP MODPOLY_EVAL_SWAP_SIGN) THEN
  SUBGOAL_THEN `c = Cx(&1)` ASSUME_TAC THENL
   [MP_TAC(SPEC `n:num` MODPOLY_EVAL_DIAGONAL_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `w:complex`) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`w:complex`; `w:complex`]) THEN
    UNDISCH_TAC `~(modpoly_eval n w w = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID]]);;

let MODULAR_POLYNOMIAL_SYMMETRIC = prove
 (`!n k i. 1 < n ==> modular_polynomial n k i = modular_polynomial n i k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP MODULAR_POLYNOMIAL) THEN
  DISCH_THEN(LABEL_TAC "zero") THEN
  MP_TAC(SPEC `n:num` CARD_HNF_PRIM_LE_MUL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `k <= n * CARD(hnf_prim n) /\ i <= n * CARD(hnf_prim n)`
  THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC);
    SUBGOAL_THEN
     `modular_polynomial n k i = Cx(&0) /\ modular_polynomial n i k = Cx(&0)`
    (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN USE_THEN "zero" MATCH_MP_TAC THEN ASM_ARITH_TAC] THEN
  SUBGOAL_THEN
   `!y m. m <= n * CARD(hnf_prim n)
          ==> vsum (0..n * CARD(hnf_prim n))
               (\j. modular_polynomial n j m * y pow j) =
              vsum (0..n * CARD(hnf_prim n))
               (\j. modular_polynomial n m j * y pow j)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COMPLEX_POLYFUN_COEFF_EQ THEN REWRITE_TAC[] THEN
    X_GEN_TAC `x:complex` THEN
    MP_TAC(SPECL [`n:num`; `x:complex`; `y:complex`]
      MODPOLY_EVAL_SYMMETRIC) THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MODPOLY_EVAL_SWAP_SUM] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [modpoly_eval] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n * CARD(hnf_prim n)`; `\j. modular_polynomial n j i`;
                 `\j. modular_polynomial n i j`] COMPLEX_POLYFUN_COEFF_EQ) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[]]);;

let MODULAR_POLYNOMIAL_DEGREE_J = prove
 (`!n k i. 1 < n /\ CARD(hnf_prim n) < i
           ==> modular_polynomial n k i = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:num`; `i:num`] MODULAR_POLYNOMIAL_SYMMETRIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP MODULAR_POLYNOMIAL) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
the_interface := mf_modpolysym_saved_interface;;
