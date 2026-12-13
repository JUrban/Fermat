(* ========================================================================= *)
(* The rows and quasi-periods of the Weierstrass zeta function. By           *)
(* absolute convergence, wzeta t z (mf_wzeta.ml) is the sum over c of its    *)
(* rows, and off the lattice the row at c is (WZETA_ROW)                     *)
(*                                                                           *)
(*   pi cot(pi (z - c t)) + [c /= 0] pi cot(pi c t) + z sum_d (c t + d)^-2,  *)
(*                                                                           *)
(* so with E2_ROWS_USUMS (WZETA_COT_USUMS)                                   *)
(*                                                                           *)
(*   wzeta t z = z (pi^2/3) E_2(t) + sum_c wzcot t z c.                      *)
(*                                                                           *)
(* The cot part is 1-periodic in z, and shifting z by t shifts c by 1 in its *)
(* first term, whose limits as c -> +infinity and -infinity are pi i and     *)
(* -pi i. Hence the quasi-periods of 1 and t (WZETA_ETA_1, WZETA_LEGENDRE):  *)
(*                                                                           *)
(*   2 wzeta t (1/2) = (pi^2/3) E_2(t),                                      *)
(*   2 wzeta t (t/2) = t (pi^2/3) E_2(t) - 2 pi i,                           *)
(*                                                                           *)
(* the second being Legendre's relation.                                     *)
(*                                                                           *)
(*   WZETA_ROWS_USUMS, CSIN_PI_EQ_0_WZROW, CSIN_PI_SUB_NZ_WZROW,             *)
(*   CSIN_PI_CT_NZ_WZROW, ZSUMS_INV_INT_WZROW, WZETA_ROW.                    *)
(*                                                                           *)
(*   wzcot, WZETA_COT_USUMS, WZCOT_PERIODIC_1, WZETA_ETA_1.                  *)
(*                                                                           *)
(*   wzcot1, WZCOT_SHIFT_T, QNOME_LIM_WZLEG, COT_QSERIES_LIM_WZLEG,          *)
(*   WZCOT1_LIM_POS_WZLEG, WZCOT1_LIM_NEG_WZLEG, WZCOT1_TELESCOPE_WZLEG,     *)
(*   WZCOT1_ZSUMS_WZLEG, WZETA_LEGENDRE.                                     *)
(*                                                                           *)
(* Proofs. The rows are absolutely convergent, so they are the limits of     *)
(* their symmetric partial sums (USUM_ZSUM), which split into those of       *)
(* 1/(w - d) (pi cot by ZSUMS_COT), of 1/(c t + d) and of z/(c t + d)^2. For *)
(* Legendre's relation the symmetric partial sums of                         *)
(* wzcot1 t z (c - 1) - wzcot1 t z c telescope to                            *)
(* wzcot1 t z (-n - 1) - wzcot1 t z n, and the q-series of the cotangent     *)
(* (COT_QSERIES) gives the limits.                                           *)
(* ========================================================================= *)

needs "FLT/mf_wzeta.ml";;
let mf_wzetarows_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The rows. By absolute convergence wzeta t z is the sum over c of the rows *)
(* sum_d wzterm t z (c,d) (WZETA_ROWS_USUMS). Off the lattice the row at c   *)
(* is pi cot(pi (z - c t)) + [c /= 0] pi cot(pi c t) + z sum_d (c t + d)^-2  *)
(* (WZETA_ROW), from the symmetric sums of 1/(w + n) (ZSUMS_COT, with        *)
(* csin(pi w) /= 0 off the integers) and of 1/d, which vanish.               *)
(* ------------------------------------------------------------------------- *)

let WZETA_ROWS_USUMS = prove
 (`!t z. t IN upper_halfplane
         ==> ((\c. family_sum (:int) (\d. wzterm t z (c,d)))
              family_sums (wzeta t z)) (:int)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:int)`; `(:int)`; `wzterm t z`] FAMILY_SUMS_FST) THEN
  ASM_SIMP_TAC[CROSS_UNIV; WZTERM_USUMMABLE; GSYM wzeta]);;

let CSIN_PI_EQ_0_WZROW = prove
 (`!w. csin(Cx pi * w) = Cx(&0) <=> ?n. integer n /\ w = Cx n`,
  GEN_TAC THEN REWRITE_TAC[CSIN_EQ_0] THEN AP_TERM_TAC THEN ABS_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[CX_MUL] THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_RING);;

let CSIN_PI_SUB_NZ_WZROW = prove
 (`!t z c. ~(z IN lattice t)
           ==> ~(csin(Cx pi * (z - Cx(real_of_int c) * t)) = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CSIN_PI_EQ_0_WZROW; IN_LATTICE] THEN
  CONV_TAC CONTRAPOS_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(c:int,int_of_real n)` THEN REWRITE_TAC[mf_lat; FST; SND] THEN
  SUBGOAL_THEN `real_of_int(int_of_real n) = n` SUBST1_TAC THENL
   [ASM_MESON_TAC[int_rep]; ALL_TAC] THEN
  UNDISCH_TAC `z - Cx(real_of_int c) * t = Cx n` THEN CONV_TAC COMPLEX_RING);;

let CSIN_PI_CT_NZ_WZROW = prove
 (`!t c. t IN upper_halfplane /\ ~(c = &0)
         ==> ~(csin(Cx pi * (Cx(real_of_int c) * t)) = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN STRIP_TAC THEN
  REWRITE_TAC[CSIN_PI_EQ_0_WZROW; NOT_EXISTS_THM] THEN
  X_GEN_TAC `n:real` THEN
  DISCH_THEN(MP_TAC o AP_TERM `Im` o CONJUNCT2) THEN
  REWRITE_TAC[IM_MUL_CX; IM_CX; REAL_ENTIRE] THEN
  UNDISCH_TAC `~(c:int = &0)` THEN REWRITE_TAC[int_eq; int_of_num_th] THEN
  ASM_REAL_ARITH_TAC);;

let ZSUMS_INV_INT_WZROW = prove
 (`zsums (\d. inv(Cx(real_of_int d))) (Cx(&0))`,
  REWRITE_TAC[zsums] THEN
  SUBGOAL_THEN `zfold (\d. inv(Cx(real_of_int d))) = \n. Cx(&0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; zfold] THEN GEN_TAC THEN
    REWRITE_TAC[int_of_num_th; int_neg_th; CX_NEG; COMPLEX_INV_NEG] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_INV_0] THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0]]);;

let WZETA_ROW = prove
 (`!t z c. t IN upper_halfplane /\ ~(z IN lattice t)
           ==> family_sum (:int) (\d. wzterm t z (c,d)) =
               Cx pi * ccos(Cx pi * (z - Cx(real_of_int c) * t)) /
                 csin(Cx pi * (z - Cx(real_of_int c) * t)) +
               (if c = &0 then Cx(&0)
                else Cx pi * ccos(Cx pi * (Cx(real_of_int c) * t)) /
                       csin(Cx pi * (Cx(real_of_int c) * t))) +
               z * family_sum (:int)
                     (\d. inv((Cx(real_of_int c) * t + Cx(real_of_int d))
                              pow 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `family_summable (:int) (\d. wzterm t z (c,d))` ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMMABLE_ROW THEN EXISTS_TAC `(:int)` THEN
    ASM_SIMP_TAC[CROSS_UNIV; WZTERM_USUMMABLE; IN_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC ZSUMS_UNIQUE THEN
  EXISTS_TAC `\d. wzterm t z (c,d)` THEN
  ASM_SIMP_TAC[USUM_ZSUM] THEN
  MATCH_MP_TAC ZSUMS_EQ THEN
  EXISTS_TAC
   `\d. (inv((z - Cx(real_of_int c) * t) + Cx(real_of_int(--d))) +
         inv(Cx(real_of_int c) * t + Cx(real_of_int d))) +
        z * inv((Cx(real_of_int c) * t + Cx(real_of_int d)) pow 2)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:int` THEN REWRITE_TAC[wzterm; mf_lat; FST; SND; int_neg_th;
                                       CX_NEG] THEN
    REWRITE_TAC[COMPLEX_RING `(z - c) + --d:complex = z - (c + d)`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_ADD_ASSOC] THEN
  MATCH_MP_TAC ZSUMS_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC ZSUMS_ADD THEN CONJ_TAC THENL
     [REWRITE_TAC[ZSUMS_NEG_ARG] THEN
      MP_TAC(ISPEC `z - Cx(real_of_int c) * t` ZSUMS_COT) THEN
      ASM_SIMP_TAC[CSIN_PI_SUB_NZ_WZROW] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM];
      COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
        REWRITE_TAC[ZSUMS_INV_INT_WZROW];
        MATCH_MP_TAC ZSUMS_COT THEN ASM_SIMP_TAC[CSIN_PI_CT_NZ_WZROW]]];
    MATCH_MP_TAC ZSUMS_CMUL THEN MATCH_MP_TAC USUM_ZSUM THEN
    REWRITE_TAC[INV_SQUARE_SHIFT_USUMMABLE]]);;

(* ------------------------------------------------------------------------- *)
(* The cot part wzcot t z c of the rows sums to wzeta t z -                  *)
(* z (pi^2/3) E_2(t) (WZETA_COT_USUMS, with E2_ROWS_USUMS). It is 1-periodic *)
(* in z, so the quasi-period of 1 is 2 wzeta t (1/2) = (pi^2/3) E_2(t)       *)
(* (WZETA_ETA_1).                                                            *)
(* ------------------------------------------------------------------------- *)

let wzcot = new_definition
 `wzcot t z (c:int) =
    Cx pi * ccos(Cx pi * (z - Cx(real_of_int c) * t)) /
      csin(Cx pi * (z - Cx(real_of_int c) * t)) +
    (if c = &0 then Cx(&0)
     else Cx pi * ccos(Cx pi * (Cx(real_of_int c) * t)) /
            csin(Cx pi * (Cx(real_of_int c) * t)))`;;

let WZETA_COT_USUMS = prove
 (`!t z. t IN upper_halfplane /\ ~(z IN lattice t)
         ==> ((wzcot t z)
              family_sums (wzeta t z - z * (Cx(pi pow 2 / &3) * mf_e2 t)))
              (:int)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`] WZETA_ROWS_USUMS) THEN
  ASM_SIMP_TAC[WZETA_ROW] THEN DISCH_TAC THEN
  MP_TAC(SPEC `t:complex` E2_ROWS_USUMS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex` o MATCH_MP FAMILY_SUMS_COMPLEX_LMUL)
  THEN
  UNDISCH_TAC
   `((\c. Cx pi * ccos(Cx pi * (z - Cx(real_of_int c) * t)) /
          csin(Cx pi * (z - Cx(real_of_int c) * t)) +
          (if c = &0 then Cx(&0)
           else Cx pi * ccos(Cx pi * (Cx(real_of_int c) * t)) /
                csin(Cx pi * (Cx(real_of_int c) * t))) +
          z * family_sum (:int)
                (\d. inv((Cx(real_of_int c) * t + Cx(real_of_int d)) pow 2)))
     family_sums (wzeta t z)) (:int)` THEN
  REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SUB) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; wzcot] THEN GEN_TAC THEN
  REWRITE_TAC[COMPLEX_RING `((a:complex) + b + c) - c = a + b`]);;

let WZCOT_PERIODIC_1 = prove
 (`!t z. wzcot t (z + Cx(&1)) = wzcot t z`,
  REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN REWRITE_TAC[wzcot] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[COMPLEX_RING
   `Cx pi * ((z + Cx(&1)) - c) = Cx pi * (z - c) + Cx pi`] THEN
  REWRITE_TAC[CSIN_ADD; CCOS_ADD; GSYM CX_SIN; GSYM CX_COS; SIN_PI;
    COS_PI] THEN
  REWRITE_TAC[complex_div; CX_NEG; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID;
              COMPLEX_SUB_RZERO; COMPLEX_MUL_RNEG; COMPLEX_MUL_RID;
              COMPLEX_INV_NEG] THEN
  CONV_TAC COMPLEX_RING);;

let WZETA_ETA_1 = prove
 (`!t. t IN upper_halfplane
       ==> Cx(&2) * wzeta t (Cx(&1) / Cx(&2)) = Cx(pi pow 2 / &3) * mf_e2 t`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `z = --(Cx(&1) / Cx(&2))` THEN
  SUBGOAL_THEN `~(z IN lattice t)` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[HALF_NOT_IN_LATTICE]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z + Cx(&1) IN lattice t)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LATTICE_TRANSLATE; ONE_IN_LATTICE]; ALL_TAC] THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`] WZETA_PERIODIC_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z + Cx(&1)`] WZETA_COT_USUMS) THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`] WZETA_COT_USUMS) THEN
  ASM_REWRITE_TAC[WZCOT_PERIODIC_1] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Legendre's relation. Shifting z by t shifts c by 1 in the first cot term  *)
(* wzcot1 (WZCOT_SHIFT_T), whose limits as c -> +infinity and -infinity are  *)
(* pi i and -pi i (the q-series of the cotangent, COT_QSERIES, with the nome *)
(* -> 0). The symmetric partial sums of the differences telescope, so the    *)
(* quasi-period of t is 2 wzeta t (t/2) = t (pi^2/3) E_2(t) - 2 pi i         *)
(* (WZETA_LEGENDRE).                                                         *)
(* ------------------------------------------------------------------------- *)

let wzcot1 = new_definition
 `wzcot1 t z (c:int) =
    Cx pi * ccos(Cx pi * (z - Cx(real_of_int c) * t)) /
      csin(Cx pi * (z - Cx(real_of_int c) * t))`;;

let WZCOT_SHIFT_T = prove
 (`!t z c. wzcot t (z + t) c - wzcot t z c =
           wzcot1 t z (c - &1) - wzcot1 t z c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[wzcot; wzcot1] THEN
  REWRITE_TAC[int_sub_th; int_of_num_th; CX_SUB] THEN
  REWRITE_TAC[COMPLEX_RING
   `(z + t) - c * t:complex = z - (c - Cx(&1)) * t`] THEN
  REWRITE_TAC[COMPLEX_RING `((a:complex) + b) - (c + b) = a - c`]);;

let QNOME_LIM_WZLEG = prove
 (`!t b. t IN upper_halfplane
         ==> ((\n. nome (&1) (Cx(&n) * t + b)) --> Cx(&0)) sequentially`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[LIM_SEQUENTIALLY; dist; COMPLEX_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&1:real`; `e:real`] QNOME_SMALL) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `(c + abs(Im b)) / Im t` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[IM_ADD; IM_MUL_CX] THEN
  SUBGOAL_THEN `c + abs(Im b) <= &n * Im t` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N:real` THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    REAL_ARITH_TAC]);;

let COT_QSERIES_LIM_WZLEG = prove
 (`!t b. t IN upper_halfplane
         ==> ((\n. --(Cx pi * ii) *
                   (Cx(&1) + Cx(&2) * nome (&1) (Cx(&n) * t + b) /
                             (Cx(&1) - nome (&1) (Cx(&n) * t + b))))
              --> --(Cx pi * ii)) sequentially`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `b:complex` o MATCH_MP QNOME_LIM_WZLEG) THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
   [COMPLEX_RING `--(Cx pi * ii) =
                  --(Cx pi * ii) *
                  (Cx(&1) + Cx(&2) * Cx(&0) / (Cx(&1) - Cx(&0)))`] THEN
  MATCH_MP_TAC LIM_COMPLEX_MUL THEN REWRITE_TAC[LIM_CONST] THEN
  MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC[LIM_CONST] THEN
  MATCH_MP_TAC LIM_COMPLEX_MUL THEN REWRITE_TAC[LIM_CONST] THEN
  MATCH_MP_TAC LIM_COMPLEX_DIV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_SUB THEN ASM_REWRITE_TAC[LIM_CONST];
    REWRITE_TAC[COMPLEX_SUB_RZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]]);;

let WZCOT1_LIM_POS_WZLEG = prove
 (`!t z. t IN upper_halfplane
  ==> ((\n. wzcot1 t z (&n)) --> Cx pi * ii) sequentially`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\n. --(--(Cx pi * ii) *
          (Cx(&1) + Cx(&2) * nome (&1) (Cx(&n) * t + --z) /
                    (Cx(&1) - nome (&1) (Cx(&n) * t + --z))))` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
    MP_TAC(SPEC `(abs(Im z) + &1) / Im t` REAL_ARCH_SIMPLE) THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `Cx(&n) * t + --z IN upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_MUL_CX; IM_NEG] THEN
      SUBGOAL_THEN `abs(Im z) + &1 <= &n * Im t` MP_TAC THENL
       [ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N:real` THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LE];
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `wzcot1 t z (&n) =
      --(Cx pi * ccos(Cx pi * (Cx(&n) * t + --z)) /
         csin(Cx pi * (Cx(&n) * t + --z)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[wzcot1; int_of_num_th] THEN
      REWRITE_TAC[COMPLEX_RING
       `Cx pi * (z - Cx(&n) * t) = --(Cx pi * (Cx(&n) * t + --z))`] THEN
      REWRITE_TAC[CCOS_NEG; CSIN_NEG; complex_div; COMPLEX_INV_NEG] THEN
      CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[COT_QSERIES]];
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM COMPLEX_NEG_NEG] THEN
    MATCH_MP_TAC LIM_NEG THEN ASM_SIMP_TAC[COT_QSERIES_LIM_WZLEG]]);;

let WZCOT1_LIM_NEG_WZLEG = prove
 (`!t z. t IN upper_halfplane
         ==> ((\n. wzcot1 t z (--(&n) - &1)) --> --(Cx pi * ii)) sequentially`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\n. --(Cx pi * ii) *
        (Cx(&1) + Cx(&2) * nome (&1) (Cx(&n) * t + (z + t)) /
                  (Cx(&1) - nome (&1) (Cx(&n) * t + (z + t))))` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
    MP_TAC(SPEC `(abs(Im z) + &1) / Im t` REAL_ARCH_SIMPLE) THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `Cx(&n) * t + (z + t) IN upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_MUL_CX] THEN
      SUBGOAL_THEN `abs(Im z) + &1 <= &n * Im t` MP_TAC THENL
       [ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N:real` THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LE];
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `wzcot1 t z (--(&n) - &1) =
      Cx pi * ccos(Cx pi * (Cx(&n) * t + (z + t))) /
      csin(Cx pi * (Cx(&n) * t + (z + t)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[wzcot1; int_sub_th; int_neg_th; int_of_num_th; CX_SUB;
                  CX_NEG] THEN
      REWRITE_TAC[COMPLEX_RING
       `z - (--Cx(&n) - Cx(&1)) * t = Cx(&n) * t + (z + t)`];
      ASM_SIMP_TAC[COT_QSERIES]];
    ASM_SIMP_TAC[COT_QSERIES_LIM_WZLEG]]);;

let WZCOT1_TELESCOPE_WZLEG = prove
 (`!t z n. vsum(0..n) (zfold (\c. wzcot1 t z (c - &1) - wzcot1 t z c)) =
           wzcot1 t z (--(&n) - &1) - wzcot1 t z (&n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0; zfold; NOT_SUC] THENL
   [REWRITE_TAC[INT_NEG_0; INT_SUB_LZERO];
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN
    REWRITE_TAC[INT_ARITH `(x + &1) - &1:int = x`;
                INT_ARITH `--(x + &1):int = --x - &1`] THEN
    CONV_TAC COMPLEX_RING]);;

let WZCOT1_ZSUMS_WZLEG = prove
 (`!t z. t IN upper_halfplane
         ==> zsums (\c. wzcot1 t z (c - &1) - wzcot1 t z c)
                   (--(Cx(&2) * Cx pi * ii))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[zsums; sums; FROM_0; INTER_UNIV] THEN
  REWRITE_TAC[WZCOT1_TELESCOPE_WZLEG] THEN
  SUBGOAL_THEN `--(Cx(&2) * Cx pi * ii) = --(Cx pi * ii) - Cx pi * ii`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC LIM_SUB THEN
  ASM_SIMP_TAC[WZCOT1_LIM_POS_WZLEG; WZCOT1_LIM_NEG_WZLEG]);;

let WZETA_LEGENDRE = prove
 (`!t. t IN upper_halfplane
       ==> Cx(&2) * wzeta t (t / Cx(&2)) =
           t * (Cx(pi pow 2 / &3) * mf_e2 t) - Cx(&2) * Cx pi * ii`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `z = --(t / Cx(&2))` THEN
  SUBGOAL_THEN `~(z IN lattice t)` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[HALF_T_NOT_IN_LATTICE]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z + t IN lattice t)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LATTICE_TRANSLATE; T_IN_LATTICE]; ALL_TAC] THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`] WZETA_PERIODIC_T) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`] WZETA_COT_USUMS) THEN
  MP_TAC(SPECL [`t:complex`; `(z:complex) + t`] WZETA_COT_USUMS) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SUB) THEN
  DISCH_THEN(MP_TAC o MATCH_MP USUMS_ZSUMS) THEN
  REWRITE_TAC[WZCOT_SHIFT_T] THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`] WZCOT1_ZSUMS_WZLEG) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP ZSUMS_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;
the_interface := mf_wzetarows_saved_interface;;
