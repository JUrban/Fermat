(* ========================================================================= *)
(* The action of SL(2,Z) on the upper half plane: basic facts.               *)
(*                                                                           *)
(* FINITE_SL2Z_MOVING_COMPACT: only finitely many matrices of SL(2,Z) move   *)
(* a point of one compact subset of the upper half plane into another one.   *)
(* IM_MOEBIUS_SL2Z_LE_INV, IM_MOEBIUS_SL2Z_LE_MAX: Im(A z) <= 1 / Im z when  *)
(* the lower left entry of A is nonzero, so Im(A z) <= max(Im z, 1 / Im z).  *)
(* SL2Z_INVARIANT_POLE_COEFF: for w invariant under the weight-2 slash       *)
(* action of SL(2,Z) with a simple-pole expansion c t / (z - t) + g z        *)
(* (g analytic at t) at each t in the upper half plane,                      *)
(* c(A t) = c t for A in SL(2,Z).                                            *)
(*                                                                           *)
(* Helpers are local lets (prefix lvact_). Proofs: the entries of A are      *)
(* bounded through Im(A z) = Im z / |cz + d|^2 and A z (cz + d) = az + b;    *)
(* the pole coefficient is unique, and near t the expansion of w at A t      *)
(* pulls back by A z - A t = (z - t) / (j(A,z) j(A,t)).                      *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

needs "Multivariate/cauchy.ml";;
needs "FLT/mf_group.ml";;
needs "FLT/mf_forms.ml";;

let FINITE_SL2Z_MOVING_COMPACT =
  let lvact_compact_bounds = prove
   (`!K:complex->bool. compact K /\ K SUBSET upper_halfplane
       ==> ?y0 R. &0 < y0 /\ &0 < R /\ !z. z IN K ==> y0 <= Im z /\ norm z <=
           R`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `K:complex->bool = {}` THENL
     [MAP_EVERY EXISTS_TAC [`&1:real`; `R:real`] THEN
      ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`Im`; `K:complex->bool`] CONTINUOUS_ATTAINS_INF) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[linear; o_THM; IM_ADD; IM_CMUL; LIFT_ADD; LIFT_CMUL];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`Im z0`; `R:real`] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `K SUBSET upper_halfplane` THEN
    REWRITE_TAC[SUBSET; IN_UPPER_HALFPLANE] THEN
    ASM_SIMP_TAC[]) in
  let lvact_entry_bounds = prove
   (`!a b c d (z:complex) y0 R y1 R1.
       ring_matrix_det integer_ring(ring_mat2 a b c d) = &1 /\ &0 < y0 /\
           y0 <= Im z /\ norm z <= R /\
       &0 < y1 /\ y1 <= Im(fractional_linear (ring_mat2 a b c d) z) /\
       norm(fractional_linear (ring_mat2 a b c d) z) <= R1
       ==> abs(real_of_int c) * y0 <= R / y1 + &1 /\
           abs(real_of_int a) * y0 <= R1 * (R / y1 + &1) /\
           abs(real_of_int d) <= (R / y1 + &1) + abs(real_of_int c) * R /\
           abs(real_of_int b) <= R1 * (R / y1 + &1) + abs(real_of_int a) * R`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `w = fractional_linear (ring_mat2 a b c d) z` THEN
    ABBREV_TAC `j = automorphy_factor (ring_mat2 a b c d) z` THEN
    ABBREV_TAC `P = (R:real) / y1 + &1` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(j = Cx(&0))` ASSUME_TAC THENL
     [EXPAND_TAC "j" THEN MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `Im w = Im z / norm(j:complex) pow 2` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["w"; "j"] THEN
      MATCH_MP_TAC IM_FRACTIONAL_LINEAR_MODULAR THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < norm(j:complex) pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC]
         THEN
    SUBGOAL_THEN `norm(j:complex) pow 2 * Im w = Im z` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < norm(j:complex) pow 2` THEN
      CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MP_TAC(ISPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN STRIP_TAC THEN
    SUBGOAL_THEN `norm(j:complex) pow 2 <= R / y1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm(j:complex) pow 2 * Im w` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
    SUBGOAL_THEN `norm(j:complex) <= P` ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN ASM_CASES_TAC `norm(j:complex) <= &1` THENL
       [SUBGOAL_THEN `&0 <= (R:real) / y1` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
        SUBGOAL_THEN `norm(j:complex) * &1 <= norm j * norm j` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
          ASM_REAL_ARITH_TAC;
          UNDISCH_TAC `norm(j:complex) pow 2 <= R / y1` THEN
          REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC]]; ALL_TAC] THEN
    SUBGOAL_THEN `w * j = Cx(real_of_int a) * z + Cx(real_of_int b)` MP_TAC
        THENL
     [MAP_EVERY EXPAND_TAC ["w"; "j"] THEN
      REWRITE_TAC[FRACTIONAL_LINEAR_AUTOMORPHY_FACTOR] THEN
      REWRITE_TAC[RING_MAT2_COMPONENT] THEN MATCH_MP_TAC COMPLEX_DIV_RMUL THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `u = Cx(real_of_int a) * z + Cx(real_of_int b)` THEN DISCH_TAC
        THEN
    SUBGOAL_THEN `norm(u:complex) <= R1 * P` ASSUME_TAC THENL
     [SUBGOAL_THEN `norm(u:complex) = norm(w:complex) * norm(j:complex)`
         SUBST1_TAC THENL
       [ASM_REWRITE_TAC[GSYM COMPLEX_NORM_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `Im(j:complex) = real_of_int c * Im z /\ Im(u:complex) =
        real_of_int a * Im z`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "j" THEN
        REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; IM_ADD; IM_MUL_CX; IM_CX] THEN
        REAL_ARITH_TAC;
        UNDISCH_TAC `Cx(real_of_int a) * z + Cx(real_of_int b) = u` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[IM_ADD; IM_MUL_CX; IM_CX] THEN REAL_ARITH_TAC]; ALL_TAC]
            THEN
    SUBGOAL_THEN `abs(real_of_int c) * Im z <= norm(j:complex) /\
                  abs(real_of_int a) * Im z <= norm(u:complex)`
                      STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `j:complex` COMPLEX_NORM_GE_RE_IM) THEN
      MP_TAC(ISPEC `u:complex` COMPLEX_NORM_GE_RE_IM) THEN
      ASM_REWRITE_TAC[REAL_ABS_MUL] THEN
      SUBGOAL_THEN `abs(Im z) = Im z` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]; ALL_TAC] THEN
    SUBGOAL_THEN `abs(real_of_int c) * y0 <= abs(real_of_int c) * Im z /\
                  abs(real_of_int a) * y0 <= abs(real_of_int a) * Im z /\
                  abs(real_of_int c) * norm z <= abs(real_of_int c) * R /\
                  abs(real_of_int a) * norm z <= abs(real_of_int a) * R`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `Cx(real_of_int d) = j - Cx(real_of_int c) * z /\
                  Cx(real_of_int b) = u - Cx(real_of_int a) * z`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "j" THEN REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2] THEN
        CONV_TAC COMPLEX_RING;
        UNDISCH_TAC `Cx(real_of_int a) * z + Cx(real_of_int b) = u` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC COMPLEX_RING]; ALL_TAC] THEN
    SUBGOAL_THEN `norm(Cx(real_of_int d)) <= norm(j:complex) +
        norm(Cx(real_of_int c) * z) /\
                  norm(Cx(real_of_int b)) <= norm(u:complex) +
                      norm(Cx(real_of_int a) * z)`
    MP_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC(NORM_ARITH `!p q r:complex. p = q - r ==> norm p <= norm q
          + norm r`) THEN
      FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    ASM_REAL_ARITH_TAC) in
  prove
   (`!K L. compact K /\ K SUBSET upper_halfplane /\ compact L /\
    L SUBSET upper_halfplane
           ==> FINITE
               {A | A IN group_carrier modular_group /\ ?z. z IN K /\
                fractional_linear A z IN L}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `L:complex->bool` lvact_compact_bounds) THEN
    MP_TAC(SPEC `K:complex->bool` lvact_compact_bounds) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y0:real` (X_CHOOSE_THEN `R:real`
        STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:real` (X_CHOOSE_THEN `R1:real`
        STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC `P = (R:real) / y1 + &1` THEN
    SUBGOAL_THEN `&0 < (P:real) /\ &0 <= R1 * P` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN
      SUBGOAL_THEN `&0 <= (R:real) / y1` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `U = ((P:real) + R1 * P) / y0` THEN
    SUBGOAL_THEN `&0 <= (U:real) /\ &0 <= U * R` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 <= (U:real)` ASSUME_TAC THENL
       [EXPAND_TAC "U" THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_CHOOSE_TAC `n:num` (SPEC `(U:real) + P + R1 * P + U * R`
        REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\x:(int#int)#(int#int).
               ring_mat2 (FST(FST x)) (SND(FST x)) (FST(SND x)) (SND(SND x)))
            ({(a:int,b:int) | abs a <= &n /\ abs b <= &n} CROSS
             {(c:int,d:int) | abs c <= &n /\ abs d <= &n})` THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_INT_BOX] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_MAT2; IN_IMAGE; EXISTS_PAIR_THM;
                IN_CROSS; IN_ELIM_PAIR_THM; MODULAR_GROUP_CARRIER] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`; `y0:real`;
                  `R:real`; `y1:real`; `R1:real`] lvact_entry_bounds) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[int_le; int_abs_th; int_of_num_th] THEN
    SUBGOAL_THEN `abs(real_of_int c) <= U /\ abs(real_of_int a) <= U`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `abs(real_of_int c) * R <= U * R /\ abs(real_of_int a) * R <=
        U * R`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
         ALL_TAC] THEN
    ASM_REAL_ARITH_TAC);;
