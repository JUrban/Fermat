(* ========================================================================= *)
(* Integrality from regularity on X0(N) (a step of the genus lower bound):   *)
(* for a regular differential x.djq of x0_function_field_full complex_ring   *)
(* N, x^6 jq^4 (jq - 1728)^3 is integral over C[jq] and x^(2 psi) jq^(psi    *)
(* + 1) (jq - 1728)^psi over C[1/jq], psi = dedekind_psi N                   *)
(* (X0_FULL_REGDIFF_INTEGRAL). Its local lets give the orders of klein_j w   *)
(* - klein_j z at points z of the upper half-plane (<= 3; <= 2 off j = 0;    *)
(* = 1 off j = 0, 1728), the same bounds for the ramification of jq at the   *)
(* places of X0(N), and the pole bound psi.                                  *)
(* ========================================================================= *)

needs "Multivariate/paths.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/cauchy.ml";;
needs "Library/pocklington.ml";;
needs "100/perfect.ml";;
needs "Library/primitive.ml";;
needs "FLT/modcurve_j1728places.ml";;
needs "FLT/mf_structure.ml";;
needs "FLT/mf_dedpsi.ml";;
needs "FLT/curvekahlerrr.ml";;
needs "FLT/modcurve_diffqexp.ml";;
needs "FLT/mf_levelone_action.ml";;
needs "FLT/mf_ecclass.ml";;

(* ------------------------------------------------------------------------- *)
(* X0_FULL_REGDIFF_INTEGRAL                                                  *)
(* ------------------------------------------------------------------------- *)

let X0_FULL_REGDIFF_INTEGRAL =
  let IMFO_FIX_ARITH =
    let sqge = prove
     (`!(x:real) (t:real). &0 <= t /\ t <= abs x ==> t pow 2 <= x pow 2`,
      REPEAT STRIP_TAC THEN
      SUBST1_TAC(SYM(SPEC `x:real` REAL_POW2_ABS)) THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]) in
    prove
   (`!(a:int) (b:int) (c:int) (d:int) (x:real) (y:real).
          real_of_int c * (&2 * x) = real_of_int a - real_of_int d /\
          real_of_int c * (x pow 2 + y pow 2) = --real_of_int b /\
          a * d - b * c = &1 /\ &0 < y /\ abs x <= &1 / &2 /\
          &1 <= x pow 2 + y pow 2 /\ ~(c = &0)
          ==> (x = &0 /\ y = &1) \/
              (x = -- &1 / &2 /\ y = sqrt(&3) / &2) \/
              (x = &1 / &2 /\ y = sqrt(&3) / &2)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o AP_TERM `real_of_int`) THEN
    REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(real_of_int a + real_of_int d) pow 2 +
      &4 * real_of_int c pow 2 * (y:real) pow 2 = &4`
    ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`real_of_int c * (&2 * x) = real_of_int a - real_of_int d`;
        `real_of_int c * ((x:real) pow 2 + y pow 2) = --real_of_int b`;
        `real_of_int a * real_of_int d - real_of_int b * real_of_int c = &1`]
            THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `&3 / &4 <= (y:real) pow 2 /\ (x:real) pow 2 <= &1 / &4`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `(x:real) pow 2 <= (&1 / &2) pow 2` MP_TAC THENL
       [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
        ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
        CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs(c:int) = &1` ASSUME_TAC THENL
     [MATCH_MP_TAC(INT_ARITH `~(c:int = &0) /\ ~(&2 <= abs c) ==> abs c = &1`)
         THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `&4 <= real_of_int c pow 2` ASSUME_TAC THENL
       [MP_TAC(SPECL [`real_of_int c`; `&2:real`] sqge) THEN
        UNDISCH_TAC `&2 <= abs(c:int)` THEN
        REWRITE_TAC[int_le; int_of_num_th; int_abs_th] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&4 * &3 / &4 <= real_of_int c pow 2 * (y:real) pow 2`
      MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `real_of_int a + real_of_int d` REAL_LE_POW_2) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `real_of_int c pow 2 = &1` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
      ASM_REWRITE_TAC[GSYM int_abs_th; int_of_num_th] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `(real_of_int a + real_of_int d) pow 2 +
      &4 * real_of_int c pow 2 * (y:real) pow 2 = &4` THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs(a + d:int) <= &1` MP_TAC THENL
     [REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
      SUBGOAL_THEN `&4 <= (real_of_int a + real_of_int d) pow 2` MP_TAC THENL
       [MP_TAC(SPECL [`real_of_int a + real_of_int d`; `&2:real`] sqge) THEN
        FIRST_X_ASSUM(MP_TAC o MATCH_MP (INT_ARITH
          `&1 < abs(a + d:int) ==> &2 <= abs(a + d)`)) THEN
        REWRITE_TAC[int_le; int_of_num_th; int_abs_th; int_add_th] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
        MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_TAC o MATCH_MP (INT_ARITH
      `abs(t:int) <= &1 ==> t = &0 \/ abs t = &1`)) THENL
     [FIRST_X_ASSUM(MP_TAC o AP_TERM `real_of_int`) THEN
      REWRITE_TAC[int_add_th; int_of_num_th] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:real) pow 2 = &1` ASSUME_TAC THENL
       [UNDISCH_TAC `(real_of_int a + real_of_int d) pow 2 + &4 * (y:real) pow 2
           = &4` THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(x:real) pow 2 = real_of_int(--(b * c) - &1)` ASSUME_TAC
          THENL
       [REWRITE_TAC[int_sub_th; int_neg_th; int_mul_th; int_of_num_th] THEN
        UNDISCH_TAC `real_of_int c * ((x:real) pow 2 + y pow 2) = --real_of_int
            b` THEN
        UNDISCH_TAC `real_of_int c pow 2 = &1` THEN UNDISCH_TAC `(y:real) pow 2
            = &1` THEN
        CONV_TAC REAL_RING; ALL_TAC] THEN
      SUBGOAL_THEN `--(b * c) - &1:int = &0` ASSUME_TAC THENL
       [MATCH_MP_TAC(INT_ARITH `&0 <= k /\ k < &1 ==> k:int = &0`) THEN
        REWRITE_TAC[int_le; int_lt; int_of_num_th] THEN
        UNDISCH_TAC `(x:real) pow 2 = real_of_int(--(b * c) - &1)` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC; ALL_TAC]
            THEN
      DISJ1_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_RING `(x:real) pow 2 = &0 ==> x = &0`) THEN
        ASM_REWRITE_TAC[int_of_num_th];
        SUBGOAL_THEN `((y:real) - &1) * (y + &1) = &0` MP_TAC THENL
         [UNDISCH_TAC `(y:real) pow 2 = &1` THEN CONV_TAC REAL_RING; ALL_TAC]
             THEN
        REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN `(real_of_int a + real_of_int d) pow 2 = &1` ASSUME_TAC THENL
       [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
        FIRST_X_ASSUM(MP_TAC o AP_TERM `real_of_int`) THEN
        REWRITE_TAC[int_abs_th; int_add_th; int_of_num_th] THEN
        DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `y = sqrt(&3) / &2` ASSUME_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `sqrt(&3) = &2 * y ==> y = sqrt(&3) / &2`) THEN
        MATCH_MP_TAC SQRT_UNIQUE THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC;
          UNDISCH_TAC `(real_of_int a + real_of_int d) pow 2 + &4 * (y:real) pow
              2 = &4` THEN
          ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING];
        ALL_TAC] THEN
      SUBGOAL_THEN `(x:real) pow 2 = &1 / &4` MP_TAC THENL
       [SUBGOAL_THEN `(y:real) pow 2 = &3 / &4` MP_TAC THENL
         [UNDISCH_TAC `(real_of_int a + real_of_int d) pow 2 + &4 * (y:real) pow
             2 = &4` THEN
          ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (REAL_RING
        `(x:real) pow 2 = &1 / &4 ==> x = -- &1 / &2 \/ x = &1 / &2`)) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]]) in
  let imfo_fixfdom = prove
   (`!(A:mat2) (z:complex).
          A IN group_carrier modular_group /\
              z IN modular_fundamental_domain /\ fractional_linear A z = z /\
          ~(A = ring_matrix_1 integer_ring) /\
              ~(A = mat2_neg (ring_matrix_1 integer_ring))
          ==> z = ii \/ z = (--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2) \/
              z = (--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2) + Cx(&1)`,
    REWRITE_TAC[FORALL_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_mat2 (a:int) b c d`; `z:complex`]
           MODULAR_FIXED_POINT_EQUATIONS) THEN
    ANTS_TAC THENL
    [ASM_MESON_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE; SUBSET];
     ALL_TAC] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; COMPLEX_ADD_CNJ;
        COMPLEX_MUL_CNJ;
                GSYM CX_POW; COMPLEX_SQNORM; GSYM CX_MUL; GSYM CX_SUB;
                GSYM CX_NEG; CX_INJ] THEN
    STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP_MAT2;
                                IN_MODULAR_FUNDAMENTAL_DOMAIN]) THEN
    ASM_CASES_TAC `c:int = &0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[int_of_num_th; REAL_MUL_LZERO;
                                  INT_MUL_RZERO; INT_SUB_RZERO]) THEN
      SUBGOAL_THEN `(d:int) = a /\ (b:int) = &0`
       (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
       [REWRITE_TAC[int_eq; int_of_num_th] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(a:int) = &1 \/ a = -- &1` MP_TAC THENL
       [ASM_MESON_TAC[INT_MUL_EQ_1]; ALL_TAC] THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[INTEGER_MATRIX_1_MAT2; mat2_neg; INT_NEG_0])
      THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d:int`; `Re z`; `Im z`]
      IMFO_FIX_ARITH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM COMPLEX_SQNORM] THEN
      MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN SUBST1_TAC(SPEC `z:complex` COMPLEX_EXPAND) THEN
    ASM_REWRITE_TAC[] THENL
     [DISJ1_TAC; DISJ2_TAC THEN DISJ1_TAC; DISJ2_TAC THEN DISJ2_TAC] THEN
    REWRITE_TAC[CX_DIV; CX_NEG] THEN CONV_TAC COMPLEX_FIELD) in
  let imfo_intsq = prove
   (`!(a:int) (c:int).
          a * a + c * c = &1
          ==> (a = &1 \/ a = -- &1) /\ c = &0 \/
              a = &0 /\ (c = &1 \/ c = -- &1)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs(a:int) <= &1 /\ abs(c:int) <= &1` MP_TAC THENL
     [MP_TAC(SPECL [`a:int`; `&1:int`] INT_LE_SQUARE_ABS) THEN
      MP_TAC(SPECL [`c:int`; `&1:int`] INT_LE_SQUARE_ABS) THEN
      REWRITE_TAC[INT_ABS_NUM] THEN
      REPEAT(DISCH_THEN SUBST1_TAC) THEN
      MP_TAC(SPEC `a:int` INT_LE_SQUARE) THEN
      MP_TAC(SPEC `c:int` INT_LE_SQUARE) THEN
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN
     (DISJ_CASES_THEN2 SUBST_ALL_TAC (DISJ_CASES_THEN SUBST_ALL_TAC) o
      MATCH_MP (INT_ARITH `!x:int. abs x <= &1 ==> x = -- &1 \/ x = &0 \/ x =
          &1`))) THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC) in
  let imfo_intrho = prove
   (`!(a:int) (c:int).
          a * a + a * c + c * c = &1
          ==> (a = &1 \/ a = -- &1) /\ c = &0 \/
              a = &0 /\ (c = &1 \/ c = -- &1) \/
              a = &1 /\ c = -- &1 \/ a = -- &1 /\ c = &1`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs(a:int) <= &1 /\ abs(c:int) <= &1` MP_TAC THENL
     [MP_TAC(SPECL [`a:int`; `&1:int`] INT_LE_SQUARE_ABS) THEN
      MP_TAC(SPECL [`c:int`; `&1:int`] INT_LE_SQUARE_ABS) THEN
      REWRITE_TAC[INT_ABS_NUM] THEN
      REPEAT(DISCH_THEN SUBST1_TAC) THEN
      MP_TAC(SPEC `&2 * a + c:int` INT_LE_SQUARE) THEN
      MP_TAC(SPEC `&2 * c + a:int` INT_LE_SQUARE) THEN
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN
     (DISJ_CASES_THEN2 SUBST_ALL_TAC (DISJ_CASES_THEN SUBST_ALL_TAC) o
      MATCH_MP (INT_ARITH `!x:int. abs x <= &1 ==> x = -- &1 \/ x = &0 \/ x =
          &1`))) THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC) in
  let imfo_stabii = prove
   (`CARD {A | A IN group_carrier modular_group /\ fractional_linear A ii = ii}
    <= 4`,
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD
        {(ring_mat2 (&1) (&0) (&0) (&1):mat2),
         (ring_mat2 (-- &1) (&0) (&0) (-- &1):mat2),
                      (ring_mat2 (&0) (-- &1) (&1) (&0):mat2),
                          (ring_mat2 (&0) (&1) (-- &1) (&0):mat2)}`
                          THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY]
         THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_MAT2] THEN
      MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC
          THEN
      MP_TAC(ISPECL [`ring_mat2 (a:int) b c d`; `ii`]
             MODULAR_FIXED_POINT_EQUATIONS) THEN
      ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01] THEN
      REWRITE_TAC[RING_MAT2_COMPONENT; COMPLEX_ADD_CNJ;
          COMPLEX_MUL_CNJ;
                  GSYM CX_POW; COMPLEX_SQNORM; GSYM CX_MUL; GSYM CX_SUB;
                  GSYM CX_NEG; CX_INJ; RE_II; IM_II] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN STRIP_TAC THEN
      SUBGOAL_THEN `(d:int) = a /\ (b:int) = --c`
       (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
       [REWRITE_TAC[int_eq; int_neg_th] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `ring_mat2 (a:int) (--c) c a IN
          group_carrier modular_group` THEN REWRITE_TAC[IN_MODULAR_GROUP_MAT2]
          THEN
      DISCH_THEN(MP_TAC o MATCH_MP imfo_intsq o MATCH_MP (INT_ARITH
       `(a:int) * a - --c * c = &1 ==> a * a + c * c = &1`)) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[IN_INSERT; INT_NEG_0; INT_NEG_NEG];
      SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
      REPEAT COND_CASES_TAC THEN ARITH_TAC]) in
  let imfo_stabrho = prove
   (`CARD {A | A IN group_carrier modular_group /\
               fractional_linear A ((--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)) =
               (--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)} <= 6`,
    ABBREV_TAC `rho = (--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)` THEN
    SUBGOAL_THEN `Re rho = -- &1 / &2 /\ Im rho = sqrt(&3) / &2`
     STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "rho" THEN
      REWRITE_TAC[RE_DIV_CX; IM_DIV_CX; RE_ADD; IM_ADD; RE_NEG; IM_NEG; RE_CX;
                  IM_CX; RE_MUL_II; IM_MUL_II] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(sqrt(&3) / &2) pow 2 = &3 / &4` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_POW_DIV] THEN SIMP_TAC[SQRT_POW_2; REAL_POS] THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < sqrt(&3)` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD
        {(ring_mat2 (&1) (&0) (&0) (&1):mat2),
         (ring_mat2 (-- &1) (&0) (&0) (-- &1):mat2),
                      (ring_mat2 (&0) (-- &1) (&1) (&1):mat2),
                          (ring_mat2 (&0) (&1) (-- &1) (--
                                               &1):mat2),
                      (ring_mat2 (&1) (&1) (-- &1) (&0):mat2),
                          (ring_mat2 (-- &1) (-- &1) (&1) (&0):mat2)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY]
         THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_MAT2] THEN
      MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC
          THEN
      MP_TAC(ISPECL [`ring_mat2 (a:int) b c d`; `rho:complex`]
             MODULAR_FIXED_POINT_EQUATIONS) THEN
      ANTS_TAC THENL
      [ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC]
          THEN
      REWRITE_TAC[RING_MAT2_COMPONENT; COMPLEX_ADD_CNJ;
          COMPLEX_MUL_CNJ;
                  GSYM CX_POW; COMPLEX_SQNORM; GSYM CX_MUL; GSYM CX_SUB;
                  GSYM CX_NEG; CX_INJ] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN STRIP_TAC THEN
      SUBGOAL_THEN `(d:int) = a + c /\ (b:int) = --c`
       (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
       [REWRITE_TAC[int_eq; int_neg_th; int_add_th] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      UNDISCH_TAC `ring_mat2 (a:int) (--c) c (a + c) IN
          group_carrier modular_group` THEN
      REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN
      DISCH_THEN(MP_TAC o MATCH_MP imfo_intrho o MATCH_MP (INT_ARITH
       `(a:int) * (a + c) - --c * c = &1 ==> a * a + a * c + c * c = &1`)) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
      REWRITE_TAC[IN_INSERT];
      SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
      REPEAT COND_CASES_TAC THEN ARITH_TAC]) in
  let imfo_stabconj =
    let mm = prove
     (`!(A:mat2) (C:mat2) (w:complex).
          ring_matrix_det integer_ring A = &1 /\
              ring_matrix_det integer_ring C = &1 /\ w IN upper_halfplane
          ==> fractional_linear (ring_matrix_mul integer_ring A C) w =
              fractional_linear A (fractional_linear C w)`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC)
    and cj = prove
     (`!(B:mat2) (X:mat2).
          ring_matrix_det integer_ring B = &1
          ==> ring_matrix_mul integer_ring B
              (ring_matrix_mul integer_ring
               (ring_matrix_mul integer_ring (mat2_adj B)
                (ring_matrix_mul integer_ring X B))
                                   (mat2_adj B)) = X /\
              ring_matrix_mul integer_ring (mat2_adj B)
                  (ring_matrix_mul integer_ring (ring_matrix_mul integer_ring B
                                   (ring_matrix_mul integer_ring X
                                    (mat2_adj B))) B) = X`,
      REWRITE_TAC[FORALL_MAT2; mat2_adj; INTEGER_MATRIX_MUL_MAT2;
                  INTEGER_MATRIX_DET_MAT2; MAT2_EQ] THEN
      REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
      POP_ASSUM MP_TAC THEN CONV_TAC INT_RING) in
    prove
   (`!(B:mat2) (z:complex).
          B IN group_carrier modular_group /\ z IN upper_halfplane
          ==> CARD
              {A | A IN group_carrier modular_group /\
               fractional_linear A (fractional_linear B z) =
                   fractional_linear B z} =
              CARD
                  {A | A IN group_carrier modular_group /\
                   fractional_linear A z = z}`,
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!w:complex. w IN upper_halfplane
                  ==> fractional_linear (mat2_adj B) (fractional_linear B w) =
                      w /\
                      fractional_linear B (fractional_linear (mat2_adj B) w) =
                          w`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM mm; MAT2_DET_ADJ; MAT2_MUL_ADJ_LEFT; MAT2_MUL_ADJ_RIGHT;
                   FRACTIONAL_LINEAR_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN `fractional_linear B z IN upper_halfplane` ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC BIJECTIONS_CARD_EQ THEN
    EXISTS_TAC `\A:mat2. ring_matrix_mul integer_ring (mat2_adj B)
        (ring_matrix_mul integer_ring A B)` THEN
    EXISTS_TAC `\A:mat2. ring_matrix_mul integer_ring B
        (ring_matrix_mul integer_ring A (mat2_adj B))` THEN
    REWRITE_TAC[IN_ELIM_THM; BETA_THM] THEN REPEAT CONJ_TAC THENL
     [DISJ2_TAC THEN MP_TAC(SPEC `z:complex` FINITE_MODULAR_STABILIZER) THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
      X_GEN_TAC `X:mat2` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[cj; mm; INTEGER_MATRIX_DET_MUL; MAT2_DET_ADJ; INT_MUL_LID];
      X_GEN_TAC `X:mat2` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[cj; mm; INTEGER_MATRIX_DET_MUL; MAT2_DET_ADJ; INT_MUL_LID]])
      in
  let imfo_stabcard = prove
   (`!z:complex.
          z IN upper_halfplane
          ==> CARD
              {A | A IN group_carrier modular_group /\
               fractional_linear A z = z} <= 6 /\
              (~(klein_j z = Cx(&0))
               ==> CARD
                   {A | A IN group_carrier modular_group /\
                    fractional_linear A z = z} <= 4) /\
              (~(klein_j z = Cx(&0)) /\ ~(klein_j z = Cx(&1728))
               ==> CARD
                   {A | A IN group_carrier modular_group /\
                    fractional_linear A z = z} = 2)`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC `z:complex` MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:mat2` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`B:mat2`; `z:complex`] imfo_stabconj) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `klein_j z = klein_j (fractional_linear B z)` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`z:complex`; `fractional_linear B z`] JINV_EQ) THEN
      ANTS_TAC THENL
      [ASM_MESON_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                     SUBSET]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `B:mat2` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `fractional_linear B z IN modular_fundamental_domain` THEN
    SPEC_TAC(`fractional_linear B z`, `w:complex`) THEN GEN_TAC THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2) IN
        upper_halfplane` ASSUME_TAC
        THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_NEG; IM_CX;
                  IM_MUL_II; RE_CX]
         THEN
      MP_TAC(SPEC `&3:real` SQRT_POS_LT) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `sl2_t IN group_carrier modular_group` ASSUME_TAC THENL
     [REWRITE_TAC[sl2_t; IN_MODULAR_GROUP_MAT2] THEN INT_ARITH_TAC; ALL_TAC]
     THEN
    ASM_CASES_TAC `w = ii` THENL
     [ASM_REWRITE_TAC[JINV_I_1728; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
      MP_TAC imfo_stabii THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `w = (--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)` THENL
     [ASM_REWRITE_TAC[JINV_RHO_ZERO; imfo_stabrho]; ALL_TAC] THEN
    ASM_CASES_TAC `w = (--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2) + Cx(&1)` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      REWRITE_TAC[GSYM FRACTIONAL_LINEAR_T] THEN
      MP_TAC(ISPECL [`sl2_t`; `(--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)`]
        imfo_stabconj) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `klein_j ((--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)) =
        klein_j
            (fractional_linear sl2_t
             ((--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)))`
       (SUBST1_TAC o SYM) THENL
       [MP_TAC(ISPECL [`(--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)`;
          `fractional_linear sl2_t ((--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2))`]
          JINV_EQ)
              THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
          ASM_REWRITE_TAC[sl2_t; INTEGER_MATRIX_DET_MAT2] THEN INT_ARITH_TAC;
          ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `sl2_t` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[JINV_RHO_ZERO; imfo_stabrho];
      ALL_TAC] THEN
    SUBGOAL_THEN
    `~(ring_matrix_1 integer_ring = mat2_neg (ring_matrix_1 integer_ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[INTEGER_MATRIX_1_MAT2; mat2_neg; MAT2_EQ] THEN
      INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
    `{A | A IN group_carrier modular_group /\ fractional_linear A w = w} =
        {ring_matrix_1 integer_ring, mat2_neg
        (ring_matrix_1 integer_ring)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
      X_GEN_TAC `A:mat2` THEN EQ_TAC THENL
       [ASM_MESON_TAC[imfo_fixfdom];
        DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
        REWRITE_TAC[MOEBIUS_NEG; FRACTIONAL_LINEAR_ID; MODULAR_GROUP_CARRIER;
                    IN_ELIM_THM;
                    MAT2_DET_NEG;
                    MAT2_DET_ID]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]) in
  let imfo_locfix = prove
   (`!z:complex.
          z IN upper_halfplane
          ==> ?r. &0 < r /\
                  !A w. A IN group_carrier modular_group /\ w IN ball(z,r) /\
                      fractional_linear A w IN ball(z,r)
                        ==> fractional_linear A z = z`,
    GEN_TAC THEN DISCH_TAC THEN ABBREV_TAC `r0 = Im z / &2` THEN
    SUBGOAL_THEN `&0 < (r0:real)` ASSUME_TAC THENL
     [UNDISCH_TAC `z IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `cball(z:complex,r0) SUBSET upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_CBALL; IN_UPPER_HALFPLANE; dist] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MP_TAC(SPEC `z - w:complex` COMPLEX_NORM_GE_RE_IM) THEN
      UNDISCH_TAC `z IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_SUB] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`cball(z:complex,r0)`; `cball(z:complex,r0)`]
      FINITE_SL2Z_MOVING_COMPACT) THEN
    ASM_REWRITE_TAC[COMPACT_CBALL] THEN DISCH_TAC THEN
    ABBREV_TAC `G = {A | A IN group_carrier modular_group /\
                         (?w. w IN cball(z,r0) /\
                          fractional_linear A w IN cball(z,r0)) /\
                         ~(fractional_linear A z = z)}` THEN
    SUBGOAL_THEN `FINITE (G:mat2->bool)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        FINITE_SUBSET)) THEN EXPAND_TAC "G" THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!A. A IN group_carrier modular_group /\ ~(fractional_linear A z = z)
          ==> ?e. &0 < e /\
                  !w. w IN ball(z,e) ==> ~(fractional_linear A w IN ball(z,e))`
    MP_TAC THENL
     [X_GEN_TAC `A:mat2` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(\w. fractional_linear A w) continuous (at z)` MP_TAC THENL
       [SUBGOAL_THEN `(\w. fractional_linear A w) continuous_on
        upper_halfplane` MP_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
          MATCH_MP_TAC HOLOMORPHIC_ON_MOEBIUS THEN
          UNDISCH_TAC `A IN group_carrier modular_group` THEN
          REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN
          INT_ARITH_TAC;
          ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UPPER_HALFPLANE]];
        ALL_TAC] THEN
      REWRITE_TAC[continuous_at] THEN
      DISCH_THEN(MP_TAC o SPEC `dist(fractional_linear A z,z:complex) / &2`)
      THEN
      ASM_SIMP_TAC[REAL_HALF; DIST_POS_LT] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `min d (dist(fractional_linear A z,z:complex) / &2)` THEN
      ASM_SIMP_TAC[REAL_LT_MIN; REAL_HALF; DIST_POS_LT] THEN
      X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[DIST_SYM]; ALL_TAC] THEN
      CONV_TAC NORM_ARITH;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `rr:mat2->real` (LABEL_TAC "rr") o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    MP_TAC(ISPEC `r0 INSERT IMAGE (rr:mat2->real) G` INF_FINITE) THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY] THEN
    ABBREV_TAC `r = inf (r0 INSERT IMAGE (rr:mat2->real) G)` THEN
    REWRITE_TAC[IN_INSERT; FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rin") STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `r:real` THEN CONJ_TAC THENL
     [REMOVE_THEN "rin" DISJ_CASES_TAC THENL
       [ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(X_CHOOSE_THEN `B:mat2` STRIP_ASSUME_TAC) THEN
        UNDISCH_TAC `(B:mat2) IN G` THEN EXPAND_TAC "G" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`A:mat2`; `w:complex`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `fractional_linear A z = (z:complex)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(A:mat2) IN G` ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `w:complex` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_BALL]) THEN REWRITE_TAC[IN_CBALL] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `r <= (rr:mat2->real) A` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "rr" (MP_TAC o SPEC `A:mat2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `w:complex` o CONJUNCT2) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_BALL]) THEN REWRITE_TAC[IN_BALL] THEN
    ASM_REAL_ARITH_TAC) in
  let imfo_root = prove
   (`!(f:complex->complex) (z:complex).
          f analytic_on {z} /\ ~(eventually (\w. f w = Cx(&0)) (at z)) /\
          ~(analytic_order f z = 0)
          ==> ?k r. &0 < r /\ k holomorphic_on ball(z,r) /\
                    (!w. w IN ball(z,r) ==> ~(k w = Cx(&0))) /\
                    (!w. w IN ball(z,r)
                         ==> f w = ((w - z) * k w) pow (analytic_order f z))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `z:complex`] ANALYTIC_ORDER_FACTOR)
        THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
     (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPEC `ball(z:complex,r)` CONTRACTIBLE_IMP_HOLOMORPHIC_LOG) THEN
    SIMP_TAC[CONVEX_IMP_CONTRACTIBLE; CONVEX_BALL] THEN
    DISCH_THEN(MP_TAC o SPEC `g:complex->complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `L:complex->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `\w:complex. cexp(L w / Cx(&(analytic_order (f:complex->complex) z)))` THEN
    EXISTS_TAC `r:real` THEN
    ASM_REWRITE_TAC[CEXP_NZ; BETA_THM] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\w:complex. cexp(L w / Cx(&(analytic_order (f:complex->complex) z)))) =
        cexp o (\w. L w / Cx(&(analytic_order f z)))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CEXP] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX; CX_INJ; REAL_OF_NUM_EQ];
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[COMPLEX_POW_MUL; GSYM CEXP_N; COMPLEX_DIV_LMUL; CX_INJ;
                   REAL_OF_NUM_EQ]]) in
  let imfo_mpts = prove
   (`!(h:complex->complex) (z:complex) (r:real) (m:num).
          &0 < r /\ h holomorphic_on ball(z,r) /\ h z = Cx(&0) /\
          ~(complex_derivative h z = Cx(&0)) /\ ~(m = 0)
          ==> ?w. (!k. k < m ==> w k IN ball(z,r)) /\
                  (!j k. j < m /\ k < m /\ w j = w k ==> j = k) /\
                  (!k. k < m ==> h(w k) pow m = h(w 0) pow m)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:complex->complex`; `ball(z:complex,r)`; `z:complex`]
      HAS_COMPLEX_DERIVATIVE_LOCALLY_INJECTIVE) THEN
    ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:complex->bool` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `u = t INTER ball(z:complex,r)` THEN
    SUBGOAL_THEN `open (u:complex->bool) /\ z IN u /\ u SUBSET ball(z,r)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN
      ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL; IN_INTER; CENTRE_IN_BALL;
                   INTER_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `open(IMAGE (h:complex->complex) u)` MP_TAC THENL
     [MP_TAC(ISPECL [`ball(z:complex,r)`; `h:complex->complex`]
        OPEN_MAPPING_THM) THEN
      ASM_REWRITE_TAC[OPEN_BALL; CONNECTED_BALL] THEN ANTS_TAC THENL
       [DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
        UNDISCH_TAC `open(u:complex->bool)` THEN
        REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
        DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `z + Cx(e / &2) IN u` ASSUME_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
          REWRITE_TAC[IN_BALL; NORM_ARITH `dist(z:complex,z + x) = norm x`;
                      COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN `z + Cx(e / &2) = z` MP_TAC THENL
         [UNDISCH_TAC `z + Cx(e / &2) IN u` THEN EXPAND_TAC "u" THEN
          REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
          ASM_SMT_TAC[CENTRE_IN_BALL];
          REWRITE_TAC[COMPLEX_RING `z + x = z <=> x = Cx(&0)`; CX_INJ] THEN
          ASM_REAL_ARITH_TAC];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
    DISCH_THEN(MP_TAC o SPEC `Cx(&0)`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!k. ?w. w IN u /\
              (h:complex->complex) w =
              Cx(d / &2) * cexp(Cx(&2) * Cx pi * ii * Cx(&k / &m))`
    MP_TAC THENL
     [X_GEN_TAC `k:num` THEN
      SUBGOAL_THEN
       `Cx(d / &2) * cexp(Cx(&2) * Cx pi * ii * Cx(&k / &m)) IN
        IMAGE (h:complex->complex) u` MP_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        REWRITE_TAC[IN_BALL; dist; COMPLEX_SUB_LZERO; NORM_NEG;
            COMPLEX_NORM_MUL;
                    COMPLEX_NORM_CX;
                    NORM_CEXP; RE_MUL_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                    REAL_MUL_RZERO; REAL_EXP_0; REAL_MUL_RID] THEN
        ASM_REAL_ARITH_TAC;
        REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->complex` (LABEL_TAC "w")) THEN
    EXISTS_TAC `w:num->complex` THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SUBSET];
      MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_ROOT_UNITY_EQ) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      SUBGOAL_THEN
       `Cx(d / &2) * cexp(Cx(&2) * Cx pi * ii * Cx(&j / &m)) =
        Cx(d / &2) * cexp(Cx(&2) * Cx pi * ii * Cx(&k / &m))` MP_TAC THENL
       [USE_THEN "w" (fun th -> REWRITE_TAC[GSYM(CONJUNCT2(SPEC_ALL th))]) THEN
        AP_TERM_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[COMPLEX_EQ_MUL_LCANCEL; CX_INJ;
                     REAL_ARITH `&0 < d ==> ~(d / &2 = &0)`]];
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      USE_THEN "w" (fun th -> REWRITE_TAC[CONJUNCT2(SPEC_ALL th)]) THEN
      ASM_SIMP_TAC[COMPLEX_POW_MUL; COMPLEX_ROOT_UNITY]]) in
  let imfo_jnz = prove
   (`!z:complex. z IN upper_halfplane
    ==> ~(eventually (\w. klein_j w - klein_j z = Cx(&0)) (at z)
       )`,
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[EVENTUALLY_AT] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o BETA_RULE) THEN
    MP_TAC OPEN_UPPER_HALFPLANE THEN REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`\w:complex. klein_j w - klein_j z`; `upper_halfplane`;
                   `ball(z:complex,min d e) DELETE z`; `z:complex`]
      ANALYTIC_CONTINUATION) THEN
    REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE; LIMPT_DELETE;
                LIMPT_BALL] THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_KLEIN_J;
                 HOLOMORPHIC_ON_CONST;
                 ETA_AX; REAL_LT_MIN; CENTRE_IN_CBALL; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC(TAUT `(a /\ b) /\ (c ==> F) ==> ~(a /\ b ==> c)`) THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `ball(z:complex,e)` THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[SUBSET; IN_DELETE; IN_BALL; REAL_LT_MIN];
        REWRITE_TAC[IN_DELETE; IN_BALL; REAL_LT_MIN] THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_MESON_TAC[DIST_SYM; DIST_POS_LT]];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `ii` th) THEN
      MP_TAC(SPEC `(--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)` th)) THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01; IM_DIV_CX; IM_ADD;
                IM_NEG; IM_CX;
                IM_MUL_II; RE_CX] THEN
    MP_TAC(SPEC `&3:real` SQRT_POS_LT) THEN
    REWRITE_TAC[REAL_ARITH `&0 < &3:real`] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[REAL_ARITH `&0 < x ==> &0 < (-- &0 + x) / &2`] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> &0 < (-- &0 + x) / &2`] THEN
    REWRITE_TAC[JINV_RHO_ZERO; JINV_I_1728; COMPLEX_SUB_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]) in
  let imfo_hder = prove
   (`!(k:complex->complex) (z:complex) (r:real).
          &0 < r /\ k holomorphic_on ball(z,r)
          ==> (\w. (w - z) * k w) holomorphic_on ball(z,r) /\
              complex_derivative (\w. (w - z) * k w) z = k z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST;
                   ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN `(k:complex->complex) complex_differentiable at z`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `ball(z:complex,r)` THEN
      ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
    MP_TAC(ISPECL [`\w:complex. w - z`; `Cx(&1)`; `k:complex->complex`;
                   `complex_derivative k z`; `z:complex`]
      HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
    REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                COMPLEX_MUL_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`\w:complex. w`; `Cx(&1)`; `\w:complex. (z:complex)`;
                   `Cx(&0)`; `at (z:complex)`] HAS_COMPLEX_DERIVATIVE_SUB) THEN
    ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_ID; HAS_COMPLEX_DERIVATIVE_CONST;
                 COMPLEX_SUB_RZERO; HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE]) in
  let imfo_negne = prove
   (`!A:mat2. A IN group_carrier modular_group ==> ~(mat2_neg A = A)`,
    GEN_TAC THEN MP_TAC(ISPEC `A:mat2` (cases "mat2")) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; mat2_neg;
                INTEGER_MATRIX_DET_MAT2;
                injectivity "mat2";
                INT_ARITH `--(x:int) = x <=> x = &0`] THEN
    STRIP_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `(a:int) * d - b * c = &1` THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC) in
  let imfo_cnt = prove
   (`!(z:complex) (m:num) (w:num->complex) (A:num->mat2).
          z IN upper_halfplane /\
          (!k. k < m
           ==> A k IN group_carrier modular_group /\
               fractional_linear (A k) z = z /\
                         w k = fractional_linear (A k) (w 0)) /\
          (!j k. j < m /\ k < m /\ w j = w k ==> j = k)
          ==> 2 * m <=
              CARD
                  {B | B IN group_carrier modular_group /\
                   fractional_linear B z = z}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!i j. i < m /\ j < m /\ (A:num->mat2) i = A j ==> i = j`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i j. i < m /\ j < m ==> ~((A:num->mat2) i = mat2_neg (A j))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(w:num->complex) i = w j` ASSUME_TAC THENL
       [ASM_SMT_TAC[MOEBIUS_NEG]; ALL_TAC] THEN
      SUBGOAL_THEN `i:num = j` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_MESON_TAC[imfo_negne];
      ALL_TAC] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD(IMAGE (\i. if i < m then (A:num->mat2) i
                                else mat2_neg (A (i - m))) {i | i < 2 * m})`
                                    THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
      REWRITE_TAC[CARD_NUMSEG_LT; FINITE_NUMSEG_LT] THEN
      DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN
      COND_CASES_TAC THEN COND_CASES_TAC THEN STRIP_TAC THENL
       [ASM_MESON_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPECL [`x:num`; `y - m:num`]) THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        FIRST_X_ASSUM(MP_TAC o SPECL [`y:num`; `x - m:num`]) THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        FIRST_X_ASSUM(MP_TAC o AP_TERM `mat2_neg`) THEN
        REWRITE_TAC[MAT2_NEG_NEG] THEN DISCH_TAC THEN
        SUBGOAL_THEN `x - m:num = y - m` MP_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
          ASM_ARITH_TAC]];
      MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `!k. k < m
            ==> (A:num->mat2) k IN group_carrier modular_group /\
                                    fractional_linear (A k) z = z`
        MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> COND_CASES_TAC THEN
          REWRITE_TAC[MAT2_NEG_IN_SL2Z; MOEBIUS_NEG] THEN MATCH_MP_TAC th) THEN
        ASM_ARITH_TAC;
        MATCH_MP_TAC FINITE_MODULAR_STABILIZER THEN ASM_REWRITE_TAC[]]]) in
  let imfo_ordstab = prove
   (`!z:complex. z IN upper_halfplane
                 ==> 2 * analytic_order (\w. klein_j w - klein_j z) z <=
                     CARD
                         {A | A IN group_carrier modular_group /\
                          fractional_linear A z = z}`,
    GEN_TAC THEN DISCH_TAC THEN
    ABBREV_TAC `m = analytic_order (\w. klein_j w - klein_j z) z` THEN
    SUBGOAL_THEN `(\w. klein_j w - klein_j z) analytic_on {z}` ASSUME_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET;
                   HOLOMORPHIC_ON_SUB;
                   HOLOMORPHIC_ON_KLEIN_J; HOLOMORPHIC_ON_CONST; ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(m:num = 0)` ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN MATCH_MP_TAC(ARITH_RULE `0 < (n:num) ==> ~(n = 0)`)
         THEN
      MATCH_MP_TAC ANALYTIC_ORDER_POS THEN
      ASM_SIMP_TAC[imfo_jnz; COMPLEX_SUB_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\w:complex. klein_j w - klein_j z`; `z:complex`] imfo_root)
    THEN
    ASM_SIMP_TAC[imfo_jnz] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:complex->complex` (X_CHOOSE_THEN `r:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "knz") (LABEL_TAC "feq")))))) THEN
    MP_TAC(ISPECL [`k:complex->complex`; `z:complex`; `r:real`] imfo_hder) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `z:complex` imfo_locfix) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r1:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lf"))) THEN
    MP_TAC OPEN_UPPER_HALFPLANE THEN REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~((k:complex->complex) z = Cx(&0))` ASSUME_TAC THENL
     [USE_THEN "knz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\w:complex. (w - z) * k w`; `z:complex`;
                   `min (min (r:real) r1) e`; `m:num`] imfo_mpts) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_MIN; COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `ball(z:complex,r)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_BALL THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->complex` (CONJUNCTS_THEN2 (LABEL_TAC "win")
     (CONJUNCTS_THEN2 (LABEL_TAC "winj") (LABEL_TAC "wpow")))) THEN
    SUBGOAL_THEN `0 < (m:num)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < (m:num) ==> (w:num->complex) i IN ball(z,r) /\
                                w i IN ball(z,r1) /\ w i IN upper_halfplane`
    (LABEL_TAC "wmem") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "win" (MP_TAC o C MP (ASSUME `i < (m:num)`) o SPEC `i:num`) THEN
      REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ball(z:complex,e) SUBSET upper_halfplane` THEN
      REWRITE_TAC[SUBSET; IN_BALL] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < (m:num)
        ==> klein_j((w:num->complex) i) = klein_j(w 0)`
    (LABEL_TAC "jeq") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `klein_j((w:num->complex) i) - klein_j z =
          klein_j(w 0) - klein_j z`
      MP_TAC THENL [ALL_TAC; CONV_TAC COMPLEX_RING] THEN
      USE_THEN "feq" (fun th -> MP_TAC(SPEC `(w:num->complex) i` th) THEN
                                MP_TAC(SPEC `(w:num->complex) 0` th)) THEN
      REPEAT(ANTS_TAC THENL
       [USE_THEN "wmem" (fun th ->
          MP_TAC(MP (SPEC `0:num` th) (ASSUME `0 < (m:num)`)) THEN
          MP_TAC(MP (SPEC `i:num` th) (ASSUME `i < (m:num)`))) THEN
        SIMP_TAC[];
        DISCH_THEN SUBST1_TAC]) THEN
      USE_THEN "wpow" (MP_TAC o C MP (ASSUME `i < (m:num)`) o SPEC `i:num`) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?B:num->mat2. !i. i < (m:num)
        ==> B i IN group_carrier modular_group /\
                                    (w:num->complex) i =
                                        fractional_linear (B i) (w 0)`
    (X_CHOOSE_THEN `B:num->mat2` (LABEL_TAC "B")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`(w:num->complex) 0`; `(w:num->complex) i`] JINV_EQ) THEN
      ANTS_TAC THENL
       [USE_THEN "wmem" (fun th ->
          MP_TAC(MP (SPEC `0:num` th) (ASSUME `0 < (m:num)`)) THEN
          MP_TAC(MP (SPEC `i:num` th) (ASSUME `i < (m:num)`))) THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "jeq" (MP_TAC o C MP (ASSUME `i < (m:num)`) o SPEC `i:num`) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`z:complex`; `m:num`; `w:num->complex`; `B:num->mat2`]
      imfo_cnt) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "B" (MP_TAC o C MP (ASSUME `i < (m:num)`) o SPEC `i:num`) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "lf" MATCH_MP_TAC THEN EXISTS_TAC `(w:num->complex) 0` THEN
    UNDISCH_TAC `(w:num->complex) i = fractional_linear (B i) (w 0)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "wmem" (fun th ->
      MP_TAC(MP (SPEC `0:num` th) (ASSUME `0 < (m:num)`)) THEN
      MP_TAC(MP (SPEC `i:num` th) (ASSUME `i < (m:num)`))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]) in
  let JINV_SUB_ANALYTIC_ORDER_LE = prove
   (`!z:complex.
          z IN upper_halfplane
          ==> 1 <= analytic_order (\w. klein_j w - klein_j z) z /\
              analytic_order (\w. klein_j w - klein_j z) z <= 3 /\
              (~(klein_j z = Cx(&0))
               ==> analytic_order (\w. klein_j w - klein_j z) z <= 2) /\
              (~(klein_j z = Cx(&0)) /\ ~(klein_j z = Cx(&1728))
               ==> analytic_order (\w. klein_j w - klein_j z) z = 1)`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC `z:complex` imfo_stabcard) THEN
    MP_TAC(SPEC `z:complex` imfo_ordstab) THEN
    SUBGOAL_THEN `0 <
        analytic_order (\w. klein_j w - klein_j z) z` MP_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ORDER_POS THEN
      ASM_SIMP_TAC[imfo_jnz; COMPLEX_SUB_REFL] THEN
      MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET;
                   HOLOMORPHIC_ON_SUB;
                   HOLOMORPHIC_ON_KLEIN_J; HOLOMORPHIC_ON_CONST; ETA_AX];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `klein_j z = Cx(&0)` THEN
    ASM_CASES_TAC `klein_j z = Cx(&1728)` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC) in
  let imfo_eord = prove
   (`!(e:num) (m:num) (t:int).
       0 < e /\ &m = &e * t /\ &0 < t
       ==> t <= &m /\ (m = 1 ==> t = &1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (&e - &1) * (t:int)` MP_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN
      ASM_SIMP_TAC[INT_SUB_LE; INT_OF_NUM_LE; INT_LT_IMP_LE] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `&0 < (t:int)` THEN UNDISCH_TAC `&m:int = &e * t` THEN
    ASM_CASES_TAC `(m:num) = 1` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC) in
  let imfo_polearith = prove
   (`!(n:num) (t:int).
       (?e. 0 < e /\ &n * -- &1 = &e * t) /\ &0 < --t
       ==> --t <= &(dedekind_psi n)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC)
      ASSUME_TAC) THEN
    MP_TAC(ISPECL [`e:num`; `n:num`; `--t:int`] imfo_eord) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `n:num` LE_DEDEKIND_PSI) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC) in
  let imfo_pole = prove
   (`!(n:num) (w:((((1->num)->complex)#((1->num)->complex)->bool)->bool)).
       ~(n = 0) /\
       curve_place (complex_ring,x0_function_field_full complex_ring n)
         (laurent_const complex_ring) w /\
       &0 < curve_ord (x0_function_field_full complex_ring n) w
              (ring_inv (x0_function_field_full complex_ring n)
                (modular_jq complex_ring))
       ==> curve_ord (x0_function_field_full complex_ring n) w
              (ring_inv (x0_function_field_full complex_ring n)
                (modular_jq complex_ring)) <= &(dedekind_psi n)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `modular_jq complex_ring IN
                  ring_carrier(x0_function_field_full complex_ring n)`
    ASSUME_TAC THENL
     [SIMP_TAC[X0_FULL_MODULAR_JQ; FIELD_COMPLEX_RING]; ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`;
      `w:((((1->num)->complex)#((1->num)->complex)->bool)->bool)`;
      `modular_jq complex_ring`] CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPEC `n:num` X0_CUSP_PLACE_CONJ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:mat2->(((1->num)->complex)#((1->num)->
        complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool)`
      (CONJUNCTS_THEN2 (LABEL_TAC "S1") (MP_TAC o CONJUNCT2))) THEN
    DISCH_THEN(MP_TAC o SPEC
      `w:((((1->num)->complex)#((1->num)->complex)->bool)->bool)`) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
      (X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
    REMOVE_THEN "S1" (MP_TAC o SPECL [`a:num`; `b:num`; `d:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    SUBGOAL_THEN
     `!y. y IN modular_jq complex_ring INSERT
               IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)
          ==> y IN ring_carrier(subfield_generated
                (x0_function_field_full complex_ring n)
                (modular_jq complex_ring INSERT
                 IMAGE (laurent_const complex_ring)
                   (ring_carrier complex_ring)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_FIELD_EXTENSION) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING] THEN
      SMT_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                SUBSET; FUN_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
        complex)#((1->num)->complex)->bool))
            (ring_mat2 (&a) (&b) (&0) (&d):mat2)
        (modular_jq complex_ring) =
      laurent_qexpand complex_ring n (modular_jq complex_ring)`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. c IN ring_carrier complex_ring
          ==> (sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->
               (((1->num)->complex)#((1->num)->complex)->bool))
               (ring_mat2 (&a) (&b) (&0) (&d):mat2)
                   (laurent_const complex_ring c) =
              laurent_const complex_ring c`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN TRANS_TAC EQ_TRANS
       `laurent_qexpand complex_ring n (laurent_const complex_ring c)` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
        REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN ASM_SMT_TAC[];
        MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN
        ASM_REWRITE_TAC[FIELD_COMPLEX_RING]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_0(x0_function_field_full complex_ring n) =
                  ring_0(laurent_field complex_ring)` MP_TAC THENL
     [REWRITE_TAC[x0_function_field_full; SUBFIELD_GENERATED]; ALL_TAC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)
      THEN
    MP_TAC(ISPEC `complex_ring` LAURENT_ORD_MODULAR_JQ) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`; `modular_jq complex_ring`]
      LAURENT_ORD_QEXPAND) THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING;
      CONJUNCT1(MP (ISPEC `complex_ring` MODULAR_JQ) FIELD_COMPLEX_RING)] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`;
      `(sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
        complex)#((1->num)->complex)->bool))
            (ring_mat2 (&a) (&b) (&0) (&d):mat2)`;
      `modular_jq complex_ring`] LAURENT_EMBEDDING_CURVE_PLACE) THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; X0_FULL_FIELD_EXTENSION; INT_MUL_RNEG;
      INT_MUL_RID; INT_NEG_LT0; INT_OF_NUM_LT; LT_NZ] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPEC `modular_jq complex_ring` o last o CONJUNCTS))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC imfo_polearith THEN CONJ_TAC THENL
     [EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[LT_NZ]; ASM_REWRITE_TAC[]]) in
  let imfo_tl = prove
   (`!(P:complex). P IN upper_halfplane
       ==> ring_sub (laurent_field complex_ring)
           (complex_taylor_laurent klein_j P)
             (laurent_const complex_ring (klein_j P)) =
           complex_taylor_laurent (\w. klein_j w - klein_j P) P`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `laurent_const complex_ring (klein_j P) IN
                  ring_carrier(laurent_field complex_ring)` ASSUME_TAC THENL
     [SIMP_TAC[LAURENT_CONST; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
               IN_UNIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field complex_ring`;
      `complex_taylor_laurent klein_j P`; `laurent_const complex_ring
          (klein_j P)`;
      `complex_taylor_laurent (\w. klein_j w - klein_j P) P`] RING_EQ_SUB_RADD)
      THEN
    ASM_SIMP_TAC[COMPLEX_TAYLOR_LAURENT] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
           [`\w:complex. klein_j w - klein_j P`; `\w:complex. klein_j P`;
      `upper_halfplane`; `P:complex`] COMPLEX_TAYLOR_LAURENT_ADD) THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_SUB;
                 HOLOMORPHIC_ON_KLEIN_J;
      HOLOMORPHIC_ON_CONST; COMPLEX_TAYLOR_LAURENT_CONST; ETA_AX] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; COMPLEX_SUB_ADD]) in
  let imfo_carith = prove
   (`!(m:num) (t:int) (p:bool) (q:bool).
       t <= &m /\ (m = 1 ==> t = &1) /\ m <= 3 /\ (p ==> m <= 2) /\
       (p /\ q ==> m = 1)
       ==> t <= &3 /\ (p ==> t <= &2) /\ (p /\ q ==> t = &1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
    REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LE]) THEN
    ASM_SMT_TAC[INT_LE_TRANS]) in
  let imfo_cram = prove
   (`!(n:num) (c:complex)
      (w:((((1->num)->complex)#((1->num)->complex)->bool)->bool)).
       ~(n = 0) /\
       curve_place (complex_ring,x0_function_field_full complex_ring n)
         (laurent_const complex_ring) w /\
       &0 < curve_ord (x0_function_field_full complex_ring n) w
              (ring_sub (x0_function_field_full complex_ring n)
                (modular_jq complex_ring) (laurent_const complex_ring c))
       ==> curve_ord (x0_function_field_full complex_ring n) w
              (ring_sub (x0_function_field_full complex_ring n)
                (modular_jq complex_ring) (laurent_const complex_ring c))
           <= &3 /\
           (~(c = Cx(&0))
            ==> curve_ord (x0_function_field_full complex_ring n) w
                  (ring_sub (x0_function_field_full complex_ring n)
                    (modular_jq complex_ring) (laurent_const complex_ring c))
                <= &2) /\
           (~(c = Cx(&0)) /\ ~(c = Cx(&1728))
            ==> curve_ord (x0_function_field_full complex_ring n) w
                  (ring_sub (x0_function_field_full complex_ring n)
                    (modular_jq complex_ring) (laurent_const complex_ring c))
                = &1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_CHOOSE_THEN `P:complex` STRIP_ASSUME_TAC
    (SPEC `c:complex` KLEIN_J_SURJECTIVE)
    THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `(klein_j P:complex) IN ring_carrier complex_ring` ASSUME_TAC
    THENL [REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_jq complex_ring IN
        ring_carrier(x0_function_field_full complex_ring n) /\
      laurent_const complex_ring (klein_j P) IN
        ring_carrier(x0_function_field_full complex_ring n)`
    STRIP_ASSUME_TAC THENL
     [SIMP_TAC[X0_FULL_MODULAR_JQ; FIELD_COMPLEX_RING] THEN
      MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_FIELD_EXTENSION) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING] THEN
      ASM_SMT_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                    SUBSET; FUN_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `P:complex`; `klein_j P`] X0_JC_PLACE_POINT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:mat2->(((1->num)->complex)#((1->num)->
        complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool)`
      (CONJUNCTS_THEN2 (LABEL_TAC "S1") (MP_TAC o SPEC
        `w:((((1->num)->complex)#((1->num)->complex)->bool)->bool)`))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:mat2`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    REMOVE_THEN "S1" (MP_TAC o SPEC `M:mat2`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
        complex)#((1->num)->complex)->bool)) M
        (ring_sub (x0_function_field_full complex_ring n)
          (modular_jq complex_ring) (laurent_const complex_ring (klein_j P))) =
      complex_taylor_laurent (\w. klein_j w - klein_j P) P`
    ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
        imfo_tl]);
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_0(x0_function_field_full complex_ring n) =
                  ring_0(laurent_field complex_ring)` MP_TAC THENL
     [REWRITE_TAC[x0_function_field_full; SUBFIELD_GENERATED]; ALL_TAC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
      ASSUME_TAC th THEN REWRITE_TAC[th]) THEN
    MP_TAC(SPEC `P:complex` JINV_SUB_ANALYTIC_ORDER_LE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `0 < analytic_order (\w. klein_j w - klein_j P) P` ASSUME_TAC
    THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`\w:complex. klein_j w - klein_j P`; `P:complex`]
      COMPLEX_TAYLOR_LAURENT_ORD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[imfo_jnz] THEN MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE; SING_SUBSET;
                   HOLOMORPHIC_ON_SUB;
                   HOLOMORPHIC_ON_KLEIN_J; HOLOMORPHIC_ON_CONST; ETA_AX];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `~(ring_sub (x0_function_field_full complex_ring n)
          (modular_jq complex_ring) (laurent_const complex_ring (klein_j P)) =
        ring_0(laurent_field complex_ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`;
      `(sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
        complex)#((1->num)->complex)->bool)) M`;
      `ring_sub (x0_function_field_full complex_ring n)
         (modular_jq complex_ring) (laurent_const complex_ring (klein_j P))`]
      LAURENT_EMBEDDING_PLACE_INDEX) THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; X0_FULL_FIELD_EXTENSION; RING_SUB;
                 INT_OF_NUM_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPEC `ring_sub (x0_function_field_full complex_ring n)
         (modular_jq complex_ring) (laurent_const complex_ring (klein_j P))` o
       last o CONJUNCTS))) THEN
    ASM_SIMP_TAC[RING_SUB] THEN DISCH_TAC THEN
    MATCH_MP_TAC imfo_carith THEN
    EXISTS_TAC `analytic_order (\w. klein_j w - klein_j P) P` THEN
    MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC imfo_eord THEN EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[]]) in
  let X0_FULL_JQ_RAMIFICATION_LE = prove
   (`!(n:num) (c:complex)
      (w:((((1->num)->complex)#((1->num)->complex)->bool)->bool)).
       ~(n = 0) /\ c IN ring_carrier complex_ring /\
       curve_place (complex_ring,x0_function_field_full complex_ring n)
         (laurent_const complex_ring) w
       ==> (&0 < curve_ord (x0_function_field_full complex_ring n) w
                  (ring_sub (x0_function_field_full complex_ring n)
                    (modular_jq complex_ring) (laurent_const complex_ring c))
            ==> curve_ord (x0_function_field_full complex_ring n) w
                  (ring_sub (x0_function_field_full complex_ring n)
                    (modular_jq complex_ring) (laurent_const complex_ring c))
                <= &3 /\
                (~(c = Cx(&0))
                 ==> curve_ord (x0_function_field_full complex_ring n) w
                       (ring_sub (x0_function_field_full complex_ring n)
                         (modular_jq complex_ring)
                         (laurent_const complex_ring c))
                     <= &2) /\
                (~(c = Cx(&0)) /\ ~(c = Cx(&1728))
                 ==> curve_ord (x0_function_field_full complex_ring n) w
                       (ring_sub (x0_function_field_full complex_ring n)
                         (modular_jq complex_ring)
                         (laurent_const complex_ring c))
                     = &1)) /\
           (&0 < curve_ord (x0_function_field_full complex_ring n) w
                  (ring_inv (x0_function_field_full complex_ring n)
                    (modular_jq complex_ring))
            ==> curve_ord (x0_function_field_full complex_ring n) w
                  (ring_inv (x0_function_field_full complex_ring n)
                    (modular_jq complex_ring)) <= &(dedekind_psi n))`,
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[imfo_cram; imfo_pole]) in
  let imfo_dsubc = prove
   (`!k l (h:A->B) f c.
          field_extension (k,l) h /\ f IN ring_carrier l /\ c IN ring_carrier k
          ==> kahler_d (k,l) h (ring_sub l f (h c)) = kahler_d (k,l) h f`,
    (* FLT/curveresthm.ml *)
    ACCEPT_TAC KAHLER_D_SUB_CONST_LOCAL) in
  let imfo_regord = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (t:B) (w:B->bool) (x:B) (f:B).
       ring_char k = 0 /\ field k /\ field_extension (k,l) h /\
       t IN ring_carrier l /\ transcendental_over (k,l) h t /\
       finite_extension
        (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
       separable_extension
        (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
       curve_place (k,l) h w /\ x IN ring_carrier l /\ ~(x = ring_0 l) /\
       f IN w /\
       SND(kahler_module (k,l) h) x (kahler_d (k,l) h t) =
       SND(kahler_module (k,l) h) f (kahler_d (k,l) h (curve_uniformizer l w))
       ==> &0 <= curve_ord l w x +
                 curve_ord l w (curve_kahler_coeff (k,l) h
                   (curve_uniformizer l w) (kahler_d (k,l) h t))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_UNIFORMIZER) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
      `curve_uniformizer (l:B ring) w`; `f:B`]
      CURVE_KAHLER_COEFF_EQ_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
      `x:B`; `kahler_d (k,l) (h:A->B) t`] CURVE_ORD_DIFF_SMUL_CHAR0) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN
      MATCH_MP_TAC KAHLER_D_NONZERO_SEPARABLE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[CURVE_PLACE_ORD_NONNEG]) in
  let imfo_djord = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (t:B) (w:B->bool) (c:A).
       ring_char k = 0 /\ field_extension (k,l) h /\ t IN ring_carrier l /\
       finite_extension
        (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
       curve_place (k,l) h w /\ c IN ring_carrier k
       ==> (&0 < curve_ord l w (ring_sub l t (h c))
            ==> curve_ord l w (curve_kahler_coeff (k,l) h
                  (curve_uniformizer l w) (kahler_d (k,l) h t)) =
                curve_ord l w (ring_sub l t (h c)) - &1) /\
           (curve_ord l w t < &0
            ==> curve_ord l w (curve_kahler_coeff (k,l) h
                  (curve_uniformizer l w) (kahler_d (k,l) h t)) =
                curve_ord l w t - &1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
        `ring_sub l (t:B) (h(c:A))`] CURVE_ORD_DIFF_D_EQ_CHAR0) THEN
      ASM_SIMP_TAC[RING_SUB; imfo_dsubc;
                   INT_ARITH `!x:int. &0 < x ==> ~(x = &0)`];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `w:B->bool`;
        `t:B`] CURVE_ORD_DIFF_D_EQ_CHAR0) THEN
      ASM_SIMP_TAC[INT_ARITH `!x:int. x < &0 ==> ~(x = &0)`]]) in
  let imfo_resid = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (t:B) (w:B->bool).
       field_extension (k,l) h /\ curve_place (k,l) h w /\
       curve_place_degree (k,l) h w = 1 /\ transcendental_over (k,l) h t /\
       t IN w
       ==> ?c. c IN ring_carrier k /\ &0 < curve_ord l w (ring_sub l t (h c))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`]
      CURVE_EVAL_CLOSE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~p /\ (q ==> r) ==> (p \/ q ==> r)`) THEN CONJ_TAC THENL
     [ASM_MESON_TAC[transcendental_over; ALGEBRAIC_OVER_IMAGE;
                    CURVE_EVAL_IN_CARRIER];
      DISCH_TAC THEN EXISTS_TAC `curve_eval (k,l) (h:A->B) w t` THEN
      ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER]]) in
  let imfo_rid = prove
   (`!(l:B ring) (t:B) (a:B) (b:B).
       t IN ring_carrier l /\ a IN ring_carrier l /\ b IN ring_carrier l
       ==> ring_sub l t b = ring_add l (ring_sub l a b) (ring_sub l t a)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let imfo_subord = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (t:B) (w:B->bool) (c:A) (d:A).
       field_extension (k,l) h /\ curve_place (k,l) h w /\
       t IN ring_carrier l /\ transcendental_over (k,l) h t /\
       c IN ring_carrier k /\ d IN ring_carrier k
       ==> (&0 < curve_ord l w (ring_sub l t (h c)) /\ ~(c = d)
            ==> curve_ord l w (ring_sub l t (h d)) = &0) /\
           (curve_ord l w t < &0
            ==> curve_ord l w (ring_sub l t (h d)) = curve_ord l w t)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ (h:A->B) d IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `!e:A. e IN ring_carrier k ==> ~(t = (h:A->B) e)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[transcendental_over; ALGEBRAIC_OVER_IMAGE]; ALL_TAC] THEN
    CONJ_TAC THEN STRIP_TAC THENL
     [SUBGOAL_THEN `ring_sub l t ((h:A->B) d) =
                    ring_add l (h(ring_sub k c d)) (ring_sub l t (h c))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_SUB) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`c:A`; `d:A`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC imfo_rid THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `curve_ord l w ((h:A->B)(ring_sub k c d)) = &0`
      ASSUME_TAC THENL
       [MATCH_MP_TAC CURVE_ORD_CONST THEN EXISTS_TAC `k:A ring` THEN
        ASM_SIMP_TAC[RING_SUB];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
        `(h:A->B)(ring_sub k c d)`; `ring_sub l t ((h:A->B) c)`]
        CURVE_ORD_ADD_SMALL) THEN
      ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_SUB];
        ASM_SMT_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM; ring_monomorphism;
                      RING_HOMOMORPHISM_0; RING_0; RING_SUB; RING_SUB_EQ_0]];
      SUBGOAL_THEN `curve_ord l w (ring_neg l ((h:A->B) d)) = &0`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
          `(h:A->B) d`] CURVE_ORD_NEG) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
          `d:A`] CURVE_ORD_CONST) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[ring_sub] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
        `t:B`; `ring_neg l ((h:A->B) d)`] CURVE_ORD_ADD_SMALL) THEN
      ASM_SIMP_TAC[RING_NEG] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_0; RING_0]]) in
  let imfo_ordA = prove
   (`!(ox:int) (J:int) (K:int) (e:int) (D:int) (p:bool) (q:bool).
       &0 <= ox + D /\ D = e - &1 /\ &0 < e /\ e <= &3 /\
       (p ==> J = e /\ K = &0) /\ (q ==> J = &0 /\ K = e /\ e <= &2) /\
       (~p /\ ~q ==> J = &0 /\ K = &0 /\ e = &1)
       ==> &0 <= &6 * ox + &4 * J + &3 * K`,
    REPEAT GEN_TAC THEN ASM_CASES_TAC `p:bool` THEN
    ASM_CASES_TAC `q:bool` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC) in
  let imfo_ordB = prove
   (`!(ox:int) (J:int) (K:int) (e:int) (D:int) (s:num) (q:bool).
       &0 <= ox + D /\
       ((J = --e /\ K = J /\ D = J - &1 /\ &0 < e /\ e <= &s) \/
        (J = &0 /\ D = e - &1 /\ &0 < e /\ e <= &2 /\ (q ==> K = e) /\
         (~q ==> K = &0 /\ e = &1)))
       ==> &0 <= (&2 * &s) * ox + (&s + &1) * J + &s * K`,
    REPEAT GEN_TAC THEN STRIP_TAC THENL
     [SUBGOAL_THEN `&s * (e + &1) <= &s * (ox:int)` MP_TAC THENL
       [MATCH_MP_TAC INT_LE_LMUL THEN REWRITE_TAC[INT_POS] THEN
        ASM_INT_ARITH_TAC;
        ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC];
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th)))) THEN
      ASM_CASES_TAC `q:bool` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      (SUBGOAL_THEN `&s * (&1 - e) <= &s * (ox:int) /\ &s * e <= &s * &2`
      MP_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC INT_LE_LMUL THEN REWRITE_TAC[INT_POS] THEN
        ASM_INT_ARITH_TAC;
        ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC])]) in
  let imfo_tnz = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (t:B) (d:A).
       field_extension (k,l) h /\ transcendental_over (k,l) h t /\
       t IN ring_carrier l /\ d IN ring_carrier k
       ==> h d IN ring_carrier l /\ ~(ring_sub l t (h d) = ring_0 l) /\
           ~(t = ring_0 l) /\ ring_sub l t (h (ring_0 k)) = t`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(h:A->B) d IN ring_carrier l /\ h (ring_0 k) = ring_0 l /\
                  h (ring_0 k) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0; RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `!e:A. e IN ring_carrier (k:A ring)
                  ==> ~(ring_sub (l:B ring) (t:B) ((h:A->B) e) = ring_0 l)`
    ASSUME_TAC THENL
     [X_GEN_TAC `e:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:A->B) e IN ring_carrier l` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [transcendental_over]) THEN
      ASM_MESON_TAC[ALGEBRAIC_OVER_IMAGE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO] THEN
    ASM_MESON_TAC[RING_0; RING_SUB_RZERO]) in
  let imfo_plA = prove
   (`!(n:num) (x:((1->num)->complex)#((1->num)->complex)->bool) (w:((((1->num)->
       complex)#((1->num)->complex)->bool)->bool)).
       ~(n = 0) /\ x IN ring_carrier (x0_function_field_full complex_ring n) /\
       ~(x = ring_0 (x0_function_field_full complex_ring n)) /\
       curve_place (complex_ring,x0_function_field_full complex_ring n)
         (laurent_const complex_ring) w /\
       modular_jq complex_ring IN w /\
       (?f. f IN w /\
            SND(kahler_module
                  (complex_ring,x0_function_field_full complex_ring n)
                  (laurent_const complex_ring)) x
              (kahler_d (complex_ring,x0_function_field_full complex_ring n)
                (laurent_const complex_ring) (modular_jq complex_ring)) =
            SND(kahler_module
                  (complex_ring,x0_function_field_full complex_ring n)
                  (laurent_const complex_ring)) f
              (kahler_d (complex_ring,x0_function_field_full complex_ring n)
                (laurent_const complex_ring)
                (curve_uniformizer (x0_function_field_full complex_ring n) w)))
       ==> ring_mul (x0_function_field_full complex_ring n)
            (ring_mul (x0_function_field_full complex_ring n)
              (ring_pow (x0_function_field_full complex_ring n) x 6)
              (ring_pow (x0_function_field_full complex_ring n)
                (modular_jq complex_ring) 4))
            (ring_pow (x0_function_field_full complex_ring n)
              (ring_sub (x0_function_field_full complex_ring n)
                (modular_jq complex_ring)
                (laurent_const complex_ring (Cx(&1728)))) 3) IN w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_FIELD_EXTENSION) THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_MODULAR_JQ) THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_JQ_TRANSCENDENTAL) THEN
    MP_TAC(SPEC `n:num` X0_FULL_FINITE_OVER_JQ) THEN
    MP_TAC(SPEC `n:num` X0_FULL_SEPARABLE_OVER_JQ) THEN
    MP_TAC(SPEC `n:num` X0_FULL_CURVE_OVER) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `field (x0_function_field_full complex_ring n)` ASSUME_TAC
    THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `~(Cx(&0) = Cx(&1728))` ASSUME_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]; ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `w:((((1->num)->
          complex)#((1->num)->complex)->bool)->bool)`]
      imfo_resid) THEN
    ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `w:((((1->num)->
          complex)#((1->num)->complex)->bool)->bool)`;
      `x:((1->num)->complex)#((1->num)->complex)->bool`; `f:((1->num)->complex)#
          ((1->num)->complex)->bool`] imfo_regord) THEN
    ASM_REWRITE_TAC[RING_CHAR_COMPLEX_RING; FIELD_COMPLEX_RING] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `w:((((1->num)->
          complex)#((1->num)->complex)->bool)->bool)`;
      `c:complex`] imfo_djord) THEN
    ASM_REWRITE_TAC[RING_CHAR_COMPLEX_RING] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`n:num`; `c:complex`; `w:((((1->num)->complex)#((1->num)->
        complex)->bool)->bool)`]
      X0_FULL_JQ_RAMIFICATION_LE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `Cx(&0)`]
      imfo_tnz) THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `Cx(&1728)`]
      imfo_tnz) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `w:((((1->num)->
          complex)#((1->num)->complex)->bool)->bool)`;
      `c:complex`; `Cx(&0)`] imfo_subord) THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `w:((((1->num)->
          complex)#((1->num)->complex)->bool)->bool)`;
      `c:complex`; `Cx(&1728)`] imfo_subord) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    W(fun (_,g) -> MP_TAC(ISPECL [`complex_ring`;
      `x0_function_field_full complex_ring n`; `laurent_const complex_ring`;
      `w:((((1->num)->complex)#((1->num)->complex)->bool)->bool)`; lhand g]
          CURVE_PLACE_IN_IFF_ORD_NONNEG)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `w:((((1->num)->complex)#((1->num)->complex)
          ->bool)->bool)`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `w:((((1->num)->complex)#((1->num)->complex)
          ->bool)->bool)`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB; FIELD_MUL_EQ_0; FIELD_POW_EQ_0;
                 ARITH_EQ] THEN
    MP_TAC(ISPECL
     [`curve_ord (x0_function_field_full complex_ring n) w (x:((1->num)->
         complex)#((1->num)->complex)->bool)`;
      `curve_ord (x0_function_field_full complex_ring n) (w:((((1->num)->
          complex)#((1->num)->complex)->bool)->bool))
         (modular_jq complex_ring)`;
      `curve_ord (x0_function_field_full complex_ring n) (w:((((1->num)->
          complex)#((1->num)->complex)->bool)->bool))
         (ring_sub (x0_function_field_full complex_ring n)
           (modular_jq complex_ring) (laurent_const complex_ring (Cx(&1728))))`;
      `curve_ord (x0_function_field_full complex_ring n) (w:((((1->num)->
          complex)#((1->num)->complex)->bool)->bool))
         (ring_sub (x0_function_field_full complex_ring n)
           (modular_jq complex_ring) (laurent_const complex_ring c))`;
      `curve_ord (x0_function_field_full complex_ring n) (w:((((1->num)->
          complex)#((1->num)->complex)->bool)->bool))
         (curve_kahler_coeff
           (complex_ring,x0_function_field_full complex_ring n)
           (laurent_const complex_ring)
           (curve_uniformizer (x0_function_field_full complex_ring n) w)
           (kahler_d (complex_ring,x0_function_field_full complex_ring n)
             (laurent_const complex_ring) (modular_jq complex_ring)))`;
      `c = Cx(&0)`; `c = Cx(&1728)`] imfo_ordA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN
      ASM_SMT_TAC[];
      INT_ARITH_TAC]) in
  let imfo_plB = prove
   (`!(n:num) (x:((1->num)->complex)#((1->num)->complex)->bool) (w:((((1->num)->
       complex)#((1->num)->complex)->bool)->bool)).
       ~(n = 0) /\ x IN ring_carrier (x0_function_field_full complex_ring n) /\
       ~(x = ring_0 (x0_function_field_full complex_ring n)) /\
       curve_place (complex_ring,x0_function_field_full complex_ring n)
         (laurent_const complex_ring) w /\
       ring_inv (x0_function_field_full complex_ring n)
         (modular_jq complex_ring) IN w /\
       (?f. f IN w /\
            SND(kahler_module
                  (complex_ring,x0_function_field_full complex_ring n)
                  (laurent_const complex_ring)) x
              (kahler_d (complex_ring,x0_function_field_full complex_ring n)
                (laurent_const complex_ring) (modular_jq complex_ring)) =
            SND(kahler_module
                  (complex_ring,x0_function_field_full complex_ring n)
                  (laurent_const complex_ring)) f
              (kahler_d (complex_ring,x0_function_field_full complex_ring n)
                (laurent_const complex_ring)
                (curve_uniformizer (x0_function_field_full complex_ring n) w)))
       ==> ring_mul (x0_function_field_full complex_ring n)
            (ring_mul (x0_function_field_full complex_ring n)
              (ring_pow (x0_function_field_full complex_ring n) x
                (2 * dedekind_psi n))
              (ring_pow (x0_function_field_full complex_ring n)
                (modular_jq complex_ring) (dedekind_psi n + 1)))
            (ring_pow (x0_function_field_full complex_ring n)
              (ring_sub (x0_function_field_full complex_ring n)
                (modular_jq complex_ring)
                (laurent_const complex_ring (Cx(&1728))))
              (dedekind_psi n)) IN w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_FIELD_EXTENSION) THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_MODULAR_JQ) THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_JQ_TRANSCENDENTAL) THEN
    MP_TAC(SPEC `n:num` X0_FULL_FINITE_OVER_JQ) THEN
    MP_TAC(SPEC `n:num` X0_FULL_SEPARABLE_OVER_JQ) THEN
    MP_TAC(SPEC `n:num` X0_FULL_CURVE_OVER) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `field (x0_function_field_full complex_ring n)` ASSUME_TAC
    THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `~(Cx(&0) = Cx(&1728))` ASSUME_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]; ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `w:((((1->num)->
          complex)#((1->num)->complex)->bool)->bool)`;
      `x:((1->num)->complex)#((1->num)->complex)->bool`; `f:((1->num)->complex)#
          ((1->num)->complex)->bool`] imfo_regord) THEN
    ASM_REWRITE_TAC[RING_CHAR_COMPLEX_RING; FIELD_COMPLEX_RING] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `Cx(&0)`]
      imfo_tnz) THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `Cx(&1728)`]
      imfo_tnz) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `w:((((1->num)->complex)#((1->num)->complex)
          ->bool)->bool)`; `modular_jq complex_ring`]
      CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `w:((((1->num)->complex)#((1->num)->complex)
          ->bool)->bool)`;
      `ring_inv (x0_function_field_full complex_ring n) (modular_jq
          complex_ring)`]
      CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_INV] THEN DISCH_TAC THEN
    W(fun (_,g) -> MP_TAC(ISPECL [`complex_ring`;
      `x0_function_field_full complex_ring n`; `laurent_const complex_ring`;
      `w:((((1->num)->complex)#((1->num)->complex)->bool)->bool)`; lhand g]
          CURVE_PLACE_IN_IFF_ORD_NONNEG)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `w:((((1->num)->complex)#((1->num)->complex)
          ->bool)->bool)`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `w:((((1->num)->complex)#((1->num)->complex)
          ->bool)->bool)`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB; FIELD_MUL_EQ_0; FIELD_POW_EQ_0;
                 ARITH_EQ] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_ADD] THEN
    ASM_CASES_TAC `&0 < --(curve_ord (x0_function_field_full complex_ring n)
        (w:((((1->num)->complex)#((1->num)->complex)->bool)->bool))
                            (modular_jq complex_ring))` THENL
     [FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[INT_NEG_GT0]) THEN
      MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `w:((((1->num)->
          complex)#((1->num)->complex)->bool)->bool)`;
        `Cx(&0)`] imfo_djord) THEN
      ASM_REWRITE_TAC[RING_CHAR_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV]
          THEN
      TRY(DISCH_THEN STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`n:num`; `w:((((1->num)->complex)#((1->num)->complex)->
          bool)->bool)`] imfo_pole) THEN
      ASM_REWRITE_TAC[] THEN TRY DISCH_TAC THEN
      MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `w:((((1->num)->
          complex)#((1->num)->complex)->bool)->bool)`;
        `Cx(&0)`; `Cx(&1728)`] imfo_subord) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      TRY(DISCH_THEN STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`curve_ord (x0_function_field_full complex_ring n)
          (w:((((1->num)->complex)#((1->num)->complex)->bool)->bool)) (x:((1->
          num)->complex)#((1->num)->complex)->bool)`;
        `curve_ord (x0_function_field_full complex_ring n) (w:((((1->num)->
            complex)#((1->num)->complex)->bool)->bool)) (modular_jq
            complex_ring)`;
        `curve_ord (x0_function_field_full complex_ring n) (w:((((1->num)->
            complex)#((1->num)->complex)->bool)->bool))
         (ring_sub (x0_function_field_full complex_ring n)
           (modular_jq complex_ring) (laurent_const complex_ring (Cx(&1728))))`;
        `--(curve_ord (x0_function_field_full complex_ring n) (w:((((1->num)->
            complex)#((1->num)->complex)->bool)->bool))
            (modular_jq complex_ring))`;
        `curve_ord (x0_function_field_full complex_ring n) (w:((((1->num)->
            complex)#((1->num)->complex)->bool)->bool))
         (curve_kahler_coeff
           (complex_ring,x0_function_field_full complex_ring n)
           (laurent_const complex_ring)
           (curve_uniformizer (x0_function_field_full complex_ring n) w)
           (kahler_d (complex_ring,x0_function_field_full complex_ring n)
             (laurent_const complex_ring) (modular_jq complex_ring)))`;
        `dedekind_psi n`; `F`] imfo_ordB) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[INT_NEG_NEG]; REWRITE_TAC[INT_ADD_ASSOC]];
      SUBGOAL_THEN `curve_ord (x0_function_field_full complex_ring n) (w:((((1->
          num)->complex)#((1->num)->complex)->bool)->bool)) (modular_jq
          complex_ring) = &0`
      ASSUME_TAC THENL
       [ASM_MESON_TAC[INT_ARITH `!x:int. &0 <= --x /\ ~(&0 < --x) ==> x = &0`];
        ALL_TAC] THEN
      SUBGOAL_THEN `modular_jq complex_ring IN (w:((((1->num)->complex)#((1->
          num)->complex)->bool)->bool))` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
          `laurent_const complex_ring`; `w:((((1->num)->complex)#((1->num)->
              complex)->bool)->bool)`; `modular_jq complex_ring`]
          CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
        ASM_REWRITE_TAC[INT_LE_REFL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `w:((((1->num)->
          complex)#((1->num)->complex)->bool)->bool)`]
        imfo_resid) THEN
      ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:complex` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `~(c = Cx(&0))` ASSUME_TAC THENL
       [ASM_SMT_TAC[INT_LT_REFL]; ALL_TAC] THEN
      MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `w:((((1->num)->
          complex)#((1->num)->complex)->bool)->bool)`;
        `c:complex`] imfo_djord) THEN
      ASM_REWRITE_TAC[RING_CHAR_COMPLEX_RING] THEN
      TRY(DISCH_THEN STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`n:num`; `c:complex`; `w:((((1->num)->complex)#((1->num)->
          complex)->bool)->bool)`]
        X0_FULL_JQ_RAMIFICATION_LE) THEN
      ASM_REWRITE_TAC[] THEN
      TRY(DISCH_THEN STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `w:((((1->num)->
          complex)#((1->num)->complex)->bool)->bool)`;
        `c:complex`; `Cx(&0)`] imfo_subord) THEN
      MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `w:((((1->num)->
          complex)#((1->num)->complex)->bool)->bool)`;
        `c:complex`; `Cx(&1728)`] imfo_subord) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      TRY(DISCH_THEN STRIP_ASSUME_TAC) THEN TRY(DISCH_THEN STRIP_ASSUME_TAC)
          THEN
      MP_TAC(ISPECL [`curve_ord (x0_function_field_full complex_ring n)
          (w:((((1->num)->complex)#((1->num)->complex)->bool)->bool)) (x:((1->
          num)->complex)#((1->num)->complex)->bool)`;
        `curve_ord (x0_function_field_full complex_ring n) (w:((((1->num)->
            complex)#((1->num)->complex)->bool)->bool)) (modular_jq
            complex_ring)`;
        `curve_ord (x0_function_field_full complex_ring n) (w:((((1->num)->
            complex)#((1->num)->complex)->bool)->bool))
         (ring_sub (x0_function_field_full complex_ring n)
           (modular_jq complex_ring) (laurent_const complex_ring (Cx(&1728))))`;
        `curve_ord (x0_function_field_full complex_ring n) (w:((((1->num)->
            complex)#((1->num)->complex)->bool)->bool))
         (ring_sub (x0_function_field_full complex_ring n)
           (modular_jq complex_ring) (laurent_const complex_ring c))`;
        `curve_ord (x0_function_field_full complex_ring n) (w:((((1->num)->
            complex)#((1->num)->complex)->bool)->bool))
         (curve_kahler_coeff
           (complex_ring,x0_function_field_full complex_ring n)
           (laurent_const complex_ring)
           (curve_uniformizer (x0_function_field_full complex_ring n) w)
           (kahler_d (complex_ring,x0_function_field_full complex_ring n)
             (laurent_const complex_ring) (modular_jq complex_ring)))`;
        `dedekind_psi n`; `c = Cx(&1728)`] imfo_ordB) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_REWRITE_TAC[]; DISJ2_TAC] THEN
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN
        ASM_SMT_TAC[];
        ASM_REWRITE_TAC[INT_ADD_ASSOC]]]) in
  prove
   (`!(n:num) (x:((1->num)->complex)#((1->num)->complex)->bool).
       ~(n = 0) /\ x IN ring_carrier (x0_function_field_full complex_ring n) /\
       SND(kahler_module (complex_ring,x0_function_field_full complex_ring n)
             (laurent_const complex_ring)) x
         (kahler_d (complex_ring,x0_function_field_full complex_ring n)
           (laurent_const complex_ring) (modular_jq complex_ring)) IN
       {om | om IN group_carrier
                    (FST(kahler_module
                          (complex_ring,x0_function_field_full complex_ring n)
                          (laurent_const complex_ring))) /\
             !w. curve_place
                   (complex_ring,x0_function_field_full complex_ring n)
                   (laurent_const complex_ring) w
                 ==> ?f. f IN w /\
                         om = SND(kahler_module
                                   (complex_ring,
                                    x0_function_field_full complex_ring n)
                                   (laurent_const complex_ring)) f
                               (kahler_d
                                 (complex_ring,
                                  x0_function_field_full complex_ring n)
                                 (laurent_const complex_ring)
                                 (curve_uniformizer
                                   (x0_function_field_full complex_ring n)
                                   w))}
       ==> integral_element
            (subring_generated (x0_function_field_full complex_ring n)
              (modular_jq complex_ring INSERT
               IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
             x0_function_field_full complex_ring n) I
            (ring_mul (x0_function_field_full complex_ring n)
              (ring_mul (x0_function_field_full complex_ring n)
                (ring_pow (x0_function_field_full complex_ring n) x 6)
                (ring_pow (x0_function_field_full complex_ring n)
                  (modular_jq complex_ring) 4))
              (ring_pow (x0_function_field_full complex_ring n)
                (ring_sub (x0_function_field_full complex_ring n)
                  (modular_jq complex_ring)
                  (laurent_const complex_ring (Cx(&1728)))) 3)) /\
           integral_element
            (subring_generated (x0_function_field_full complex_ring n)
              (ring_inv (x0_function_field_full complex_ring n)
                 (modular_jq complex_ring) INSERT
               IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
             x0_function_field_full complex_ring n) I
            (ring_mul (x0_function_field_full complex_ring n)
              (ring_mul (x0_function_field_full complex_ring n)
                (ring_pow (x0_function_field_full complex_ring n) x
                  (2 * dedekind_psi n))
                (ring_pow (x0_function_field_full complex_ring n)
                  (modular_jq complex_ring) (dedekind_psi n + 1)))
              (ring_pow (x0_function_field_full complex_ring n)
                (ring_sub (x0_function_field_full complex_ring n)
                  (modular_jq complex_ring)
                  (laurent_const complex_ring (Cx(&1728))))
                (dedekind_psi n)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_FIELD_EXTENSION) THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_MODULAR_JQ) THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_JQ_TRANSCENDENTAL) THEN
    MP_TAC(SPEC `n:num` X0_FULL_FINITE_OVER_JQ) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `field (x0_function_field_full complex_ring n)` ASSUME_TAC
    THENL [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[COMPLEX_RING_CLAUSES; IN_UNIV]
     (ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
      `laurent_const complex_ring`; `modular_jq complex_ring`; `Cx(&1728)`]
      imfo_tnz)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(2 * dedekind_psi n = 0)` ASSUME_TAC THENL
     [MP_TAC(SPEC `n:num` DEDEKIND_PSI_POS) THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC CURVE_INTEGRAL_ADJOIN_OF_PLACES THEN
    EXISTS_TAC `modular_jq complex_ring` THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB; RING_INV] THEN
    X_GEN_TAC `w:((((1->num)->complex)#((1->num)->complex)->bool)->bool)` THEN
        STRIP_TAC THEN
    (ASM_CASES_TAC `x = ring_0 (x0_function_field_full complex_ring n)` THENL
     [ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW; RING_SUB] THEN
      MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring n`;
        `laurent_const complex_ring`; `w:((((1->num)->complex)#((1->num)->
            complex)->bool)->bool)`;
        `ring_0 (x0_function_field_full complex_ring n)`]
        CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[RING_0; CURVE_ORD_0; INT_LE_REFL];
      FIRST [MATCH_MP_TAC imfo_plA; MATCH_MP_TAC imfo_plB] THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]]));;
