(* ========================================================================= *)
(* Level one: the Eisenstein series G_k, the quasi-modular E_2, and Delta.   *)
(*                                                                           *)
(* eisenstein_g k z is the sum of (cz+d)^-k over (c,d) in Z^2, taken as an   *)
(* unordered sum. It converges absolutely for k >= 3, since                  *)
(* max(|c|,|d|) <= K(z)|cz+d| and the square shell max(|c|,|d|) = N has 8N  *)
(* points. Reindexing along (c,d) -> (d,-c) gives the S-law. Grouping by c,  *)
(* then the Lipschitz formula and Lambert regrouping, give the q-expansion   *)
(*   G_k = 2 zeta(k) + 2 (-2 pi i)^k/(k-1)! sum_{n>=1} sigma_{k-1}(n) q^n    *)
(* for even k >= 4. Hence G_k is a modular form of weight k for SL2(Z).      *)
(*                                                                           *)
(* G_2 is the iterated sum over c of the sums over d; it equals (pi^2/3) E_2 *)
(* with E_2 = 1 - 24 sum sigma(n) q^n. Comparing the two orders of summation *)
(* gives G_2(-1/z) = z^2 G_2(z) - 2 pi i z: the difference                   *)
(* (cz+d)^-2 - (1/(cz+d) - 1/(cz+d+1)) is absolutely summable, and the       *)
(* telescoping part contributes a cotangent difference that tends to         *)
(* -2 pi i/z. Delta = q exp(24 sum log(1 - q^n)) has logarithmic derivative  *)
(* 2 pi i E_2. So Delta(-1/z) / (z^12 Delta(z)) has zero derivative on the   *)
(* connected upper half-plane, and is 1 at z = i. With its q-expansion this  *)
(* makes Delta a nonvanishing cusp form of weight 12 with leading           *)
(* coefficient 1.                                                            *)
(* ========================================================================= *)

needs "FLT/mf_analysis.ml";;
let mf_level1_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The lower bound max(|c|,|d|) <= K(z) |cz + d| on the upper half-plane.    *)
(* ------------------------------------------------------------------------- *)

let eisK = new_definition
 `eisK z = &2 + (&1 + &2 * Re z pow 2) / Im z pow 2`;;

let EISK_GE_2 = prove
 (`!z. &0 < Im z ==> &2 <= eisK z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eisK; REAL_LE_ADDR] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  MP_TAC(SPEC `Re z` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

let NORM_EIS_LOWER = prove
 (`!z c d. &0 < Im z
           ==> max (abs c) (abs d) <= eisK z * norm(Cx c * z + Cx d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `norm(Cx c * z + Cx d) pow 2 = (c * Re z + d) pow 2 + (c * Im z) pow 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_SQNORM; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX;
                RE_CX; IM_CX; REAL_ADD_RID];
    ALL_TAC] THEN
  ABBREV_TAC `w = (&1 + &2 * Re z pow 2) / Im z pow 2` THEN
  SUBGOAL_THEN `w * Im z pow 2 = &1 + &2 * Re z pow 2 /\ &0 <= w`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN CONJ_TAC THENL
     [UNDISCH_TAC `&0 < Im z` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MP_TAC(SPEC `Re z` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `c pow 2 + d pow 2 <= eisK z * norm(Cx c * z + Cx d) pow 2`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[eisK] THEN
    MP_TAC(SPECL [`w:real`; `(c * Re z + d) pow 2`] REAL_LE_MUL) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
    MP_TAC(SPEC `(c * Re z + d) + c * Re z` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `c * Im z` REAL_LE_POW_2) THEN
    SUBGOAL_THEN
     `w * (c * Im z) pow 2 = c pow 2 * (&1 + &2 * Re z pow 2)` MP_TAC
    THENL
     [UNDISCH_TAC `w * Im z pow 2 = &1 + &2 * Re z pow 2` THEN
      CONV_TAC REAL_RING;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MP_TAC(SPEC `z:complex` EISK_GE_2) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(c:real) pow 2 +
      (d:real) pow 2` THEN
  CONJ_TAC THENL
   [MP_TAC(REAL_ARITH
     `max (abs c) (abs d) = abs c \/ max (abs c) (abs d) = abs d`) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[REAL_POW2_ABS] THEN
    MP_TAC(SPEC `c:real` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `d:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `eisK z * norm(Cx c * z + Cx d) pow 2` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN
  MP_TAC(SPEC `z:complex` EISK_GE_2) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_POW_2] THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&1 * k <= k * k ==> k <= k * k`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Absolute summability over Z^2 from a max(|c|,|d|)^(-k) bound, k >= 3.     *)
(* ------------------------------------------------------------------------- *)

let USUMMABLE_SHELL_BOUND = prove
 (`!f:int#int->real^N B k.
        3 <= k /\
        (!x. norm(f x) <=
             B * inv(max (abs(real_of_int(FST x))) (abs(real_of_int(SND x)))
                     pow k))
        ==> family_summable (:int#int) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(&1:int,&0:int)`) THEN
    REWRITE_TAC[int_of_num_th; REAL_ABS_NUM] THEN
    REWRITE_TAC[REAL_ARITH `max (&1) (&0) = &1`; REAL_POW_ONE; REAL_INV_1;
                REAL_MUL_RID] THEN
    MP_TAC(ISPEC `(f:int#int->real^N)(&1,&0)` NORM_POS_LE) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `\x:int#int. num_of_int(max (abs(FST x)) (abs(SND x)))`
    FAMILY_SUMMABLE_PARTITION) THEN
  MAP_EVERY EXISTS_TAC
   [`(:num)`; `\i. &8 * B * inv(&i pow 2)`;
    `&8 * B * real_infsum (from 0) (\i. inv(&i pow 2))`] THEN
  REWRITE_TAC[IN_UNIV; SUBSET_UNIV] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `t:int#int->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:int#int. x IN t ==> max (abs(FST x)) (abs(SND x)) = &i`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:int#int` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `t SUBSET {x:int#int | num_of_int(max (abs(FST x))
           (abs(SND x))) = i}` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `x:int#int`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN t ==> norm((f:int#int->real^N) x) <= B * inv(&i pow k)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:int#int` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:int#int`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:int#int`) THEN
      REWRITE_TAC[GSYM int_abs_th; GSYM int_max_th] THEN
      ASM_REWRITE_TAC[int_of_num_th];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&(CARD(t:int#int->bool)) * B * inv(&i pow k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_BOUND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `i = 0` THENL
     [ASM_REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; REAL_INV_0; REAL_MUL_RZERO] THEN
      COND_CASES_TAC THENL [ASM_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&8 * B * &i * inv(&i pow k)` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * c:real = (a * c) * b`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o
        MATCH_MP (ARITH_RULE `~(i = 0) ==> i = SUC(i - 1)`)) THEN
      REWRITE_TAC[GSYM CARD_INT_SHELL] THEN MATCH_MP_TAC CARD_SUBSET THEN
      REWRITE_TAC[FINITE_INT_SHELL] THEN ASM SET_TAC[];
      REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
        [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      MATCH_MP_TAC NUM_POW_INV_BOUND THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `J:num->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[SUM_LMUL] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
      [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM_GEN THEN
    ASM_SIMP_TAC[SUBSET; IN_FROM; LE_0; REAL_LE_INV_EQ; REAL_LE_POW_2;
                 REAL_SUMMABLE_ZETA_INTEGER; LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The Eisenstein series and its absolute convergence.                       *)
(* ------------------------------------------------------------------------- *)

let EIS_TERM_BOUND = prove
 (`!z c d k. &0 < Im z
             ==> norm(inv((Cx c * z + Cx d) pow k)) <=
                 eisK z pow k * inv(max (abs c) (abs d) pow k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_POW] THEN
  ASM_CASES_TAC `max (abs c) (abs d) = &0` THENL
   [SUBGOAL_THEN `c = &0 /\ d = &0` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_NORM_CX;
                    REAL_ABS_NUM] THEN
    ASM_CASES_TAC `k = 0` THEN
    ASM_REWRITE_TAC[real_pow; REAL_POW_ZERO; REAL_INV_1; REAL_INV_0;
                    REAL_MUL_RZERO; REAL_MUL_LID; REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`z:complex`; `c:real`; `d:real`] NORM_EIS_LOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < max (abs c) (abs d)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(Cx c * z + Cx d)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LT_LE; NORM_POS_LE] THEN DISCH_TAC THEN
    UNDISCH_TAC `max (abs c) (abs d) <= eisK z * norm(Cx c * z + Cx d)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_POW_INV; GSYM REAL_POW_MUL] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN
  REWRITE_TAC[REAL_LE_INV_EQ; NORM_POS_LE; GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ]);;

let EISENSTEIN_USUMMABLE = prove
 (`!k z. 3 <= k /\ z IN upper_halfplane
         ==> family_summable (:int#int)
               (\x. inv((Cx(real_of_int(FST x)) * z +
                         Cx(real_of_int(SND x))) pow k))`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC USUMMABLE_SHELL_BOUND THEN
  MAP_EVERY EXISTS_TAC [`eisK z pow k`; `k:num`] THEN
  ASM_SIMP_TAC[EIS_TERM_BOUND]);;

let EISENSTEIN_G_ALT = prove
 (`!k z. eisenstein_g k z =
    family_sum (:int#int)
         (\x. inv((Cx(real_of_int(FST x)) * z +
                   Cx(real_of_int(SND x))) pow k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eisenstein_g] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let EISENSTEIN_USUMS = prove
 (`!k z. 3 <= k /\ z IN upper_halfplane
         ==> ((\x. inv((Cx(real_of_int(FST x)) * z +
                        Cx(real_of_int(SND x))) pow k))
              family_sums (eisenstein_g k z)) (:int#int)`,
  SIMP_TAC[EISENSTEIN_G_ALT; USUMS_USUM; EISENSTEIN_USUMMABLE]);;

let EISENSTEIN_S = prove
 (`!k z. 3 <= k /\ z IN upper_halfplane
         ==> eisenstein_g k (--inv z) = z pow k * eisenstein_g k z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE; IM_CX; REAL_LT_REFL]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [EISENSTEIN_G_ALT] THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MP_TAC(SPECL [`k:num`; `z:complex`] EISENSTEIN_USUMS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(:int#int) = IMAGE (\x:int#int. SND x,--FST x) (:int#int)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th])
  THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; FORALL_PAIR_THM; EXISTS_PAIR_THM;
                PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
    MAP_EVERY EXISTS_TAC [`--b:int`; `a:int`] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUMS_REINDEX o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN INT_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z pow k` o MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_UNIV; o_THM; int_neg_th; CX_NEG] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  SUBGOAL_THEN
   `Cx(real_of_int a) * --inv z + Cx(real_of_int b) =
    (Cx(real_of_int b) * z + --Cx(real_of_int a)) * inv z`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_INV_MUL; COMPLEX_POW_INV;
              COMPLEX_INV_INV] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The rows of the double sum: c /= 0 gives lip k (|c| z), c = 0 gives 2 *)
(* zeta.                                                                 *)
(* ------------------------------------------------------------------------- *)

let zetak = new_definition
 `zetak k = real_infsum (from 1) (\n. inv(&n pow k))`;;

let ZETAK_SUMS = prove
 (`!k. 2 <= k ==> ((\n. inv(&n pow k)) real_sums zetak k) (from 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[zetak] THEN
  MP_TAC(SPECL [`1`; `k:num`] REAL_SUMMABLE_ZETA_INTEGER) THEN
  ASM_REWRITE_TAC[GSYM REAL_SUMS_INFSUM] THEN
  DISCH_THEN(MP_TAC o SPEC `0` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    REAL_SUMS_OFFSET_REV)) THEN
  REWRITE_TAC[ARITH; NUMSEG_SING; SUM_SING; REAL_POW_ZERO] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= k ==> ~(k = 0)`; REAL_INV_0; REAL_ADD_RID]);;

let RIEMANN_ZETA_NUM_ZETAK = prove
 (`!k. 2 <= k ==> riemann_zeta(Cx(&k)) = Cx(zetak k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`\n. inv(Cx(&n) pow k)`; `from 1`] THEN
  ASM_SIMP_TAC[RIEMANN_ZETA_NUM_SUMS] THEN
  MP_TAC(SPEC `k:num` ZETAK_SUMS) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_SUMS_COMPLEX; o_DEF; CX_INV; CX_POW] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
    SUMS_OFFSET)) THEN
  REWRITE_TAC[ARITH_RULE `0 < 1 /\ 0 <= 1`; SUB_REFL; VSUM_SING_NUMSEG] THEN
  SUBGOAL_THEN `Cx(&0) pow k = Cx(&0)` SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_INV_0; COMPLEX_SUB_RZERO]);;

let QNOME_1_CMUL_NUM = prove
 (`!n z. nome (&1) (Cx(&n) * z) = nome (&1) z pow n`,
  REWRITE_TAC[nome; COMPLEX_DIV_1; GSYM CEXP_N] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let UHP_CMUL_NUM = prove
 (`!n z. 1 <= n /\ z IN upper_halfplane ==> Cx(&n) * z IN upper_halfplane`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
  ASM_ARITH_TAC);;

let EIS_ROW_NZ = prove
 (`!k z c l.
        EVEN k /\
        ((\d. inv((Cx(real_of_int c) * z + Cx(real_of_int d)) pow k))
         family_sums l) (:int)
        ==> lip k (Cx(&(num_of_int(abs c))) * z) = l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[lip] THEN
  MATCH_MP_TAC ZSUM_UNIQUE THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP USUMS_ZSUMS) THEN
  SUBGOAL_THEN `&(num_of_int(abs c)) = abs(real_of_int c)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_abs_th] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN REWRITE_TAC[INT_ABS_POS];
    ALL_TAC] THEN
  DISJ_CASES_TAC(REAL_ARITH `&0 <= real_of_int c \/ real_of_int c < &0`) THENL
   [ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `x < &0 ==> abs x = --x`] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ZSUMS_NEG_ARG] THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ZSUMS_EQ) THEN
  X_GEN_TAC `n:int` THEN REWRITE_TAC[int_neg_th; CX_NEG] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[COMPLEX_RING `--a * z + --b = --(a * z + b):complex`] THEN
  ASM_REWRITE_TAC[COMPLEX_POW_NEG]);;

let EIS_ROW_0 = prove
 (`!k z l.
        4 <= k /\ EVEN k /\
        ((\d. inv((Cx(real_of_int(&0)) * z + Cx(real_of_int d)) pow k))
         family_sums l) (:int)
        ==> l = Cx(&2 * zetak k)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP USUMS_ZSUMS) THEN REWRITE_TAC[zsums] THEN
  SUBGOAL_THEN
   `zfold (\d. inv((Cx(real_of_int(&0)) * z + Cx(real_of_int d)) pow k)) =
    Cx o (\n. &2 * inv(&n pow k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; zfold; o_THM; int_of_num_th; int_neg_th] THEN
    X_GEN_TAC `n:num` THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; CX_NEG;
                COMPLEX_POW_NEG] THEN
    ASM_REWRITE_TAC[GSYM CX_POW; GSYM CX_INV; GSYM CX_ADD; CX_INJ] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_POW_ZERO; CX_INJ] THENL
     [ASM_SIMP_TAC[ARITH_RULE `4 <= k ==> ~(k = 0)`; REAL_INV_0; CX_INJ;
                   REAL_MUL_RZERO];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`Cx o (\n. &2 * inv(&n pow k))`; `from 0`] THEN
  ASM_REWRITE_TAC[GSYM REAL_SUMS_COMPLEX] THEN
  MATCH_MP_TAC REAL_SERIES_LMUL THEN MATCH_MP_TAC ZETAK_SUMS THEN
  ASM_ARITH_TAC);;

let EIS_ROW_USUMS = prove
 (`!k z c. 3 <= k /\ z IN upper_halfplane
           ==> ((\d. inv((Cx(real_of_int c) * z + Cx(real_of_int d)) pow k))
                family_sums (family_sum (:int)
                              (\d. inv((Cx(real_of_int c) * z +
                                        Cx(real_of_int d)) pow k)))) (:int)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC USUMS_USUM THEN
  MP_TAC(ISPECL [`(:int)`; `(:int)`;
    `\x:int#int. inv((Cx(real_of_int(FST x)) * z + Cx(real_of_int(SND x)))
                     pow k)`; `c:int`] FAMILY_SUMMABLE_ROW) THEN
  ASM_SIMP_TAC[CROSS_UNIV; IN_UNIV; EISENSTEIN_USUMMABLE]);;

let EISENSTEIN_LIP_SERIES = prove
 (`!k z. 4 <= k /\ EVEN k /\ z IN upper_halfplane
         ==> ((\n. if n = 0 then Cx(&2 * zetak k)
                   else Cx(&2) * lip k (Cx(&n) * z))
              sums eisenstein_g k z) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:int)`; `(:int)`;
    `\x:int#int. inv((Cx(real_of_int(FST x)) * z + Cx(real_of_int(SND x)))
                     pow k)`] FAMILY_SUMS_FST) THEN
  REWRITE_TAC[CROSS_UNIV; GSYM EISENSTEIN_G_ALT] THEN ANTS_TAC THENL
   [MATCH_MP_TAC EISENSTEIN_USUMMABLE THEN ASM_REWRITE_TAC[] THEN
     ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP USUMS_ZSUMS) THEN REWRITE_TAC[zsums] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[zfold] THEN
  SUBGOAL_THEN
   `!c. ((\d. inv((Cx(real_of_int c) * z + Cx(real_of_int d)) pow k))
         family_sums (family_sum (:int)
                  (\d.
                   inv((Cx(real_of_int c) * z + Cx(real_of_int d)) pow k))))
         (:int)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC EIS_ROW_USUMS THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC EIS_ROW_0 THEN EXISTS_TAC `z:complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. family_sum (:int)
          (\d. inv((Cx(real_of_int c) * z + Cx(real_of_int d)) pow k)) =
        lip k (Cx(&(num_of_int(abs c))) * z)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC EIS_ROW_NZ THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Lambert regrouping: sum_n sum_m m^j q^(nm) = sum_N sigma_j(N) q^N.        *)
(* ------------------------------------------------------------------------- *)

let NUM_LE_MULT_L = prove
 (`!a b. 1 <= a ==> b <= a * b`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `b = 1 * b`] THEN
  ASM_REWRITE_TAC[LE_MULT_RCANCEL]);;

let NUM_LE_MULT_R = prove
 (`!a b. 1 <= b ==> a <= a * b`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `a = a * 1`] THEN
  ASM_REWRITE_TAC[LE_MULT_LCANCEL]);;

let REAL_QSERIES_POW_SUMMABLE = prove
 (`!k r. abs r < &1 ==> real_summable (from 1) (\n. &n pow k * r pow n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_SUMMABLE_COMPLEX; o_DEF; CX_MUL; CX_POW] THEN
  MATCH_MP_TAC QSERIES_POW_SUMMABLE THEN ASM_REWRITE_TAC[COMPLEX_NORM_CX]);;

let LAMBERT_FIBRE_INJ = prove
 (`!N x y. x IN {x:num#num | x IN from 1 CROSS from 1 /\ FST x * SND x = N} /\
           y IN {x:num#num | x IN from 1 CROSS from 1 /\ FST x * SND x = N} /\
           SND x = SND y
           ==> x = y`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; IN_FROM; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `a:num`; `b:num`; `c:num`; `d:num`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[EQ_MULT_RCANCEL; ARITH_RULE `1 <= b ==> ~(b = 0)`]);;

let LAMBERT_FIBRE_IMAGE = prove
 (`!N. ~(N = 0)
       ==> IMAGE SND {x:num#num | x IN from 1 CROSS from 1 /\
                      FST x * SND x = N} =
           {m | m divides N}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM; IN_CROSS;
              IN_FROM; divides] THEN
  X_GEN_TAC `m:num` THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[MULT_SYM];
    DISCH_THEN(X_CHOOSE_TAC `t:num`) THEN
    MAP_EVERY EXISTS_TAC [`t:num`; `m:num`] THEN
    UNDISCH_TAC `~(N = 0)` THEN ASM_REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    REWRITE_TAC[MULT_SYM]]);;

let FINITE_LAMBERT_FIBRE = prove
 (`!N. FINITE {x:num#num | x IN from 1 CROSS from 1 /\ FST x * SND x = N}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `(1..N) CROSS (1..N)` THEN
  SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; IN_FROM;
              IN_NUMSEG] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[NUM_LE_MULT_L; NUM_LE_MULT_R]);;

let LAMBERT_FIBRE = prove
 (`!j q N. ~(N = 0)
         ==> family_sum
             {x:num#num | x IN from 1 CROSS from 1 /\ FST x * SND x = N}
                  (\x. Cx(&(SND x)) pow j * q pow (FST x * SND x)) =
             Cx(&(divisor_sum j N)) * q pow N`,
  REPEAT STRIP_TAC THEN SIMP_TAC[FAMILY_SUM_FINITE; FINITE_LAMBERT_FIBRE] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_LAMBERT_FIBRE] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[divisor_sum] THEN
  ASM_SIMP_TAC[REAL_OF_NUM_SUM; FINITE_DIVISORS; GSYM VSUM_CX] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_POW; CX_POW] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
    LAMBERT_FIBRE_IMAGE th)]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_LAMBERT_FIBRE] THEN MESON_TAC[LAMBERT_FIBRE_INJ];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

let LAMBERT_FIBRE_BOUNDS = prove
 (`!N x. x IN {x:num#num | x IN from 1 CROSS from 1 /\ FST x * SND x = N}
         ==> 1 <= FST x /\ 1 <= SND x /\ FST x * SND x = N /\
             FST x <= N /\ SND x <= N`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; IN_FROM] THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `a:num`; `b:num`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[NUM_LE_MULT_L; NUM_LE_MULT_R]);;

let LAMBERT_USUMMABLE = prove
 (`!j q. norm q < &1
         ==> family_summable (from 1 CROSS from 1)
               (\x:num#num. Cx(&(SND x)) pow j * q pow (FST x * SND x))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `\x:num#num. FST x * SND x` FAMILY_SUMMABLE_PARTITION)
  THEN
  MAP_EVERY EXISTS_TAC
   [`from 1`; `\N. &N pow (j + 1) * norm(q:complex) pow N`;
    `real_infsum (from 1) (\N. &N pow (j + 1) * norm(q:complex) pow N)`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `b:num` THEN
    ASM_SIMP_TAC[NUM_LE_MULT_L];
    MAP_EVERY X_GEN_TAC [`N:num`; `t:num#num->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x. x IN t
          ==> 1 <= FST x /\ 1 <= SND x /\ FST x * SND x = N /\
              FST x <= N /\ SND(x:num#num) <= N`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:num#num` THEN DISCH_TAC THEN
      MATCH_MP_TAC LAMBERT_FIBRE_BOUNDS THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `&(CARD(t:num#num->bool)) * (&N pow j * norm(q:complex) pow N)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_BOUND THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:num#num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:num#num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
                  REAL_ABS_NUM] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&N * (&N pow j * norm(q:complex) pow N)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_POS; NORM_POS_LE] THEN
      REWRITE_TAC[REAL_OF_NUM_LE] THEN
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `CARD(IMAGE SND (t:num#num->bool))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE `a:num = b ==> b <= a`) THEN
        MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
        MAP_EVERY X_GEN_TAC [`x:num#num`; `y:num#num`] THEN STRIP_TAC THEN
        MATCH_MP_TAC LAMBERT_FIBRE_INJ THEN EXISTS_TAC `N:num` THEN
        ASM SET_TAC[];
        GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_1] THEN
        MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_NUMSEG] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG] THEN
        ASM_SIMP_TAC[]];
      REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN REAL_ARITH_TAC];
    X_GEN_TAC `J:num->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM_GEN THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_POS; NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_QSERIES_POW_SUMMABLE THEN
    ASM_REWRITE_TAC[REAL_ABS_NORM]]);;

let LAMBERT_SERIES = prove
 (`!j q. norm q < &1
         ==> ?L. ((\N. Cx(&(divisor_sum j N)) * q pow N) sums L) (from 1) /\
                 ((\n. infsum (from 1) (\m. Cx(&m) pow j * (q pow n) pow m))
                  sums L) (from 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `j:num` o MATCH_MP LAMBERT_USUMMABLE) THEN
  EXISTS_TAC
   `family_sum (from 1 CROSS from 1)
         (\x:num#num. Cx(&(SND x)) pow j * q pow (FST x * SND x))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\x:num#num. FST x * SND x`; `from 1 CROSS from 1`; `from 1`;
      `\x:num#num. Cx(&(SND x)) pow j * q pow (FST x * SND x)`]
     FAMILY_SUMS_PARTITION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[FORALL_PAIR_THM;
         IN_CROSS; IN_FROM] THEN
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `b:num` THEN
      ASM_SIMP_TAC[NUM_LE_MULT_L];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `N:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC LAMBERT_FIBRE THEN ASM_ARITH_TAC;
    MP_TAC(ISPECL
     [`from 1`; `from 1`;
      `\x:num#num. Cx(&(SND x)) pow j * q pow (FST x * SND x)`]
      FAMILY_SUMS_FST) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_POW_POW] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN
    MP_TAC(ISPECL
     [`from 1`; `from 1`;
      `\x:num#num. Cx(&(SND x)) pow j * q pow (FST x * SND x)`; `n:num`]
     FAMILY_SUMMABLE_ROW) THEN
    ASM_REWRITE_TAC[IN_FROM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP USUM_SERIES) THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion and modularity of the Eisenstein series.                  *)
(* ------------------------------------------------------------------------- *)

let eiscoeff = new_definition
 `eiscoeff k n =
    if n = 0 then Cx(&2 * zetak k)
    else Cx(&2) * (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) *
         Cx(&(divisor_sum (k - 1) n))`;;

let EISENSTEIN_QEXPANSION = prove
 (`!k z. 4 <= k /\ EVEN k /\ z IN upper_halfplane
         ==> ((\n. eiscoeff k n * nome (&1) z pow n) sums eisenstein_g k z)
             (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k - 1`; `nome (&1) z`] LAMBERT_SERIES) THEN
  ASM_SIMP_TAC[NORM_QNOME_1_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `((\n. Cx(&2) * lip k (Cx(&n) * z)) sums
     (Cx(&2) * (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) * L))
    (from 1)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `Cx(&2) * (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1)))` o
     MATCH_MP SERIES_COMPLEX_LMUL) THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LIPSCHITZ; UHP_CMUL_NUM; ARITH_RULE `4 <= k ==> 2 <= k`] THEN
    REWRITE_TAC[qps; QNOME_1_CMUL_NUM; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `z:complex`] EISENSTEIN_LIP_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP
             (REWRITE_RULE[IMP_CONJ] SUMS_OFFSET)) THEN
  REWRITE_TAC[ARITH; NUMSEG_SING; VSUM_SING] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `eisenstein_g k z - Cx(&2 * zetak k) =
    Cx(&2) * (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) * L`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`\n. Cx(&2) * lip k (Cx(&n) * z)`; `from 1`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      (ONCE_REWRITE_RULE[CONJ_SYM] SUMS_EQ))) THEN
    REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. eiscoeff k n * nome (&1) z pow n) sums
     (Cx(&2) * (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) * L))
    (from 1)`
  MP_TAC THENL
   [MP_TAC(SPEC
     `Cx(&2) * (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1)))`
     (MATCH_MP SERIES_COMPLEX_LMUL (ASSUME
       `((\N. Cx(&(divisor_sum (k - 1) N)) * nome (&1) z pow N) sums L)
        (from 1)`))) THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[eiscoeff; ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `0` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    SUMS_OFFSET_REV)) THEN
  REWRITE_TAC[ARITH; NUMSEG_SING; VSUM_SING; eiscoeff; complex_pow] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC
   `eisenstein_g k z - Cx(&2 * zetak k) =
    Cx(&2) * (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) * L` THEN
  CONV_TAC COMPLEX_RING);;

let EISENSTEIN_MODULAR_FORM = prove
 (`!k. 4 <= k /\ EVEN k
  ==> modular_form k (group_carrier modular_group) (eisenstein_g k)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_FORM_LEVEL_ONE_FROM_QEXPANSION THEN
  EXISTS_TAC `eiscoeff k` THEN
  ASM_SIMP_TAC[EISENSTEIN_QEXPANSION; EISENSTEIN_S;
               ARITH_RULE `4 <= k ==> 3 <= k`]);;

(* ------------------------------------------------------------------------- *)
(* Telescoping sums over Z, and the cotangent at infinity.                   *)
(* ------------------------------------------------------------------------- *)

let VSUM_ZFOLD_TELESCOPE = prove
 (`!f:int->complex n.
        vsum (0..n) (zfold (\d. f d - f(d + &1))) = f(--(&n)) - f(&n + &1)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[NUMSEG_SING; VSUM_SING; zfold; INT_NEG_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0; zfold; NOT_SUC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC;
              INT_ARITH `--(&n + &1) + &1:int = --(&n)`] THEN
  CONV_TAC COMPLEX_RING);;

let ZSUMS_TELESCOPE = prove
 (`!f:int->complex l.
        ((\n. f(--(&n)) - f(&n + &1)) --> l) sequentially
        ==> zsums (\d. f d - f(d + &1)) l`,
  REWRITE_TAC[zsums; sums; FROM_0; INTER_UNIV; VSUM_ZFOLD_TELESCOPE]);;

let CCOT_LIM = prove
 (`!a. Im a < &0
       ==> ((\n. ccos(Cx(&n) * a) / csin(Cx(&n) * a)) --> ii) sequentially`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `u = cexp(--(Cx(&2) * ii * a))` THEN
  SUBGOAL_THEN `norm(u:complex) < &1` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[NORM_CEXP; RE_NEG; RE_MUL_CX;
       RE_MUL_II] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\n. ii * (Cx(&1) + u pow n) / (Cx(&1) - u pow n)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(Cx(&1) - u pow n = Cx(&0))` ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_SUB_0] THEN
      DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
      REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      MATCH_MP_TAC(REAL_ARITH `x < &1 ==> ~(&1 = x)`) THEN
      MATCH_MP_TAC REAL_POW_1_LT THEN
      ASM_REWRITE_TAC[NORM_POS_LE] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `u pow n * cexp(ii * (Cx(&n) * a)) pow 2 = Cx(&1)` MP_TAC THENL
     [EXPAND_TAC "u" THEN REWRITE_TAC[GSYM CEXP_N; GSYM CEXP_ADD] THEN
      REWRITE_TAC[GSYM CEXP_0] THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[ccos; csin; COMPLEX_MUL_LNEG; CEXP_NEG] THEN
    MP_TAC(SPEC `ii * (Cx(&n) * a)` CEXP_NZ) THEN
    UNDISCH_TAC `~(Cx(&1) - u pow n = Cx(&0))` THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. ii * (Cx(&1) + u pow n) / (Cx(&1) - u pow n)) -->
     ii * (Cx(&1) + Cx(&0)) / (Cx(&1) - Cx(&0))) sequentially`
  MP_TAC THENL
   [MATCH_MP_TAC LIM_COMPLEX_LMUL THEN MATCH_MP_TAC LIM_COMPLEX_DIV THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LIM_ADD THEN ASM_SIMP_TAC[LIM_CONST; LIM_POWN];
      MATCH_MP_TAC LIM_SUB THEN ASM_SIMP_TAC[LIM_CONST; LIM_POWN];
      REWRITE_TAC[COMPLEX_SUB_RZERO; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]];
    REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_SUB_RZERO; COMPLEX_DIV_1;
                COMPLEX_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* sum_{c in Z} 1/(cz + w) as a cotangent.                                   *)
(* ------------------------------------------------------------------------- *)

let tfun = new_definition
 `tfun z w = zsum (\c. inv(Cx(real_of_int c) * z + w))`;;

let ZSUMS_INV_LINEAR = prove
 (`!z w. ~(z = Cx(&0)) /\ ~(csin(Cx pi * (w / z)) = Cx(&0))
         ==> zsums (\c. inv(Cx(real_of_int c) * z + w))
                   (Cx pi / z * ccos(Cx pi * (w / z)) /
                     csin(Cx pi * (w / z)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `inv z:complex` o MATCH_MP ZSUMS_CMUL o
    MATCH_MP ZSUMS_COT) THEN
  SUBGOAL_THEN
   `Cx pi / z * ccos(Cx pi * (w / z)) / csin(Cx pi * (w / z)) =
    inv z * (Cx pi * ccos(Cx pi * (w / z)) / csin(Cx pi * (w / z)))`
  SUBST1_TAC THENL [REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
                    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ZSUMS_EQ) THEN
  X_GEN_TAC `c:int` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `Cx(real_of_int c) * z + w = z * (w / z + Cx(real_of_int c))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[COMPLEX_INV_MUL]]);;

let ZSUMS_INV_LINEAR_0 = prove
 (`!z. zsums (\c. inv(Cx(real_of_int c) * z + Cx(&0))) (Cx(&0))`,
  GEN_TAC THEN REWRITE_TAC[zsums] THEN
  SUBGOAL_THEN
   `zfold (\c. inv(Cx(real_of_int c) * z + Cx(&0))) = \n. vec 0`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; zfold; int_of_num_th; int_neg_th; CX_NEG] THEN
    GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; COMPLEX_INV_0;
                COMPLEX_VEC_0; COMPLEX_MUL_LNEG; COMPLEX_INV_NEG] THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0]]);;

let CSIN_PI_INT_DIV_UHP = prove
 (`!z m. z IN upper_halfplane /\ ~(m = &0)
         ==> ~(csin(Cx pi * (Cx(real_of_int m) / z)) = Cx(&0))`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; CSIN_EQ_0] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[IM_CX]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(real_of_int m) = Cx n * z` MP_TAC THENL
   [UNDISCH_TAC `Cx pi * Cx(real_of_int m) / z = Cx(n * pi)` THEN
    REWRITE_TAC[CX_MUL] THEN UNDISCH_TAC `~(z = Cx(&0))` THEN
    MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN
  REWRITE_TAC[IM_CX; IM_MUL_CX] THEN DISCH_TAC THEN
  SUBGOAL_THEN `n = &0` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `&0 = n * Im z` THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `Cx pi * Cx(real_of_int m) / z = Cx(&0 * pi)` THEN
  REWRITE_TAC[REAL_MUL_LZERO; complex_div; COMPLEX_ENTIRE; CX_INJ; PI_NZ;
              COMPLEX_INV_EQ_0] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ASM_REWRITE_TAC[]);;

let IM_PI_DIV_UHP = prove
 (`!z. z IN upper_halfplane ==> Im(Cx pi / z) < &0`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; complex_div; IM_MUL_CX] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH `p * x < &0 <=> &0 < p * --x`] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN
  ASM_REWRITE_TAC[PI_POS; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0]);;

let TFUN_VALUE = prove
 (`!z m. z IN upper_halfplane /\ ~(m = &0)
         ==> tfun z (Cx(real_of_int m)) =
             Cx pi / z * ccos(Cx pi * (Cx(real_of_int m) / z)) /
             csin(Cx pi * (Cx(real_of_int m) / z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tfun] THEN MATCH_MP_TAC ZSUM_UNIQUE THEN
  MATCH_MP_TAC ZSUMS_INV_LINEAR THEN
  ASM_SIMP_TAC[CSIN_PI_INT_DIV_UHP; UPPER_HALFPLANE_NONZERO]);;

let TFUN_ZSUMS = prove
 (`!z m. z IN upper_halfplane
         ==> zsums (\c. inv(Cx(real_of_int c) * z + Cx(real_of_int m)))
                   (tfun z (Cx(real_of_int m)))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m:int = &0` THENL
   [ASM_REWRITE_TAC[int_of_num_th; tfun] THEN
    MP_TAC(SPEC `z:complex` ZSUMS_INV_LINEAR_0) THEN MESON_TAC[ZSUM_UNIQUE];
    ASM_SIMP_TAC[TFUN_VALUE] THEN MATCH_MP_TAC ZSUMS_INV_LINEAR THEN
    ASM_SIMP_TAC[CSIN_PI_INT_DIV_UHP; UPPER_HALFPLANE_NONZERO]]);;

let COMPLEX_PI_DIV_SWAP = prove
 (`!x z. Cx pi * (x / z) = x * (Cx pi / z)`,
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let TFUN_TELESCOPE = prove
 (`!z. z IN upper_halfplane
       ==> zsums (\d. tfun z (Cx(real_of_int d)) -
                      tfun z (Cx(real_of_int(d + &1))))
                 (--(Cx(&2) * Cx pi * ii) / z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IM_PI_DIV_UHP) THEN
  MP_TAC(ISPECL [`\d:int. tfun z (Cx(real_of_int d))`;
                 `--(Cx(&2) * Cx pi * ii) / z`] ZSUMS_TELESCOPE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\n. Cx pi / z *
        (--(ccos(Cx(&n) * (Cx pi / z)) / csin(Cx(&n) * (Cx pi / z))) -
         ccos(Cx(&(n + 1)) * (Cx pi / z)) /
             csin(Cx(&(n + 1)) * (Cx pi / z)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`z:complex`; `--(&n):int`] TFUN_VALUE) THEN
    MP_TAC(SPECL [`z:complex`; `&n + &1:int`] TFUN_VALUE) THEN
    ASM_SIMP_TAC[INT_NEG_EQ_0; INT_OF_NUM_EQ; INT_ARITH `~(&n + &1:int = &0)`;
                 ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[int_neg_th; int_of_num_th; int_add_th; CX_NEG;
                REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[COMPLEX_PI_DIV_SWAP] THEN
    REWRITE_TAC[COMPLEX_MUL_LNEG; CCOS_NEG; CSIN_NEG; complex_div;
                COMPLEX_INV_NEG] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `--(Cx(&2) * Cx pi * ii) / z = Cx pi / z * (--ii - ii)`
  SUBST1_TAC THENL [REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
                    ALL_TAC] THEN
  MATCH_MP_TAC LIM_COMPLEX_LMUL THEN MATCH_MP_TAC LIM_SUB THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_NEG THEN MATCH_MP_TAC CCOT_LIM THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`\n. ccos(Cx(&n) * (Cx pi / z)) / csin(Cx(&n) * (Cx pi / z))`;
      `ii`; `1`] SEQ_OFFSET) THEN
    ASM_SIMP_TAC[CCOT_LIM]]);;

(* ------------------------------------------------------------------------- *)
(* G_2 as an iterated sum over Z, and its q-expansion.                       *)
(* ------------------------------------------------------------------------- *)

let ZSUMS_INV_SQUARE_INT = prove
 (`zsums (\d. inv(Cx(real_of_int d) pow 2)) (Cx(pi pow 2 / &3))`,
  REWRITE_TAC[zsums] THEN
  SUBGOAL_THEN
   `zfold (\d. inv(Cx(real_of_int d) pow 2)) = Cx o (\n. &2 * inv(&n pow 2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; zfold; o_THM; int_of_num_th;
                int_neg_th; CX_NEG] THEN
    X_GEN_TAC `n:num` THEN
    REWRITE_TAC[COMPLEX_POW_NEG; ARITH; GSYM CX_POW; GSYM CX_INV;
                GSYM CX_ADD; CX_INJ] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[CX_INJ] THEN
    REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; REAL_INV_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_SUMS_COMPLEX] THEN
  SUBGOAL_THEN `pi pow 2 / &3 = &2 * pi pow 2 / &6` SUBST1_TAC THENL
   [REAL_ARITH_TAC; MATCH_MP_TAC REAL_SERIES_LMUL THEN REWRITE_TAC[ZETA_2]]);;

let E2_ROW_NZ = prove
 (`!z c. z IN upper_halfplane /\ ~(c = &0)
         ==> zsums (\d. inv((Cx(real_of_int c) * z + Cx(real_of_int d)) pow 2))
                   (lip 2 (Cx(&(num_of_int(abs c))) * z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&(num_of_int(abs c)) = abs(real_of_int c)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_abs_th] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN REWRITE_TAC[INT_ABS_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`1`; `Cx(abs(real_of_int c)) * z`] LIP_DERIVATIVE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LE_REFL] THEN UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[GSYM REAL_ABS_NZ] THEN
    ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH] THEN DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISJ_CASES_TAC(REAL_ARITH `&0 <= real_of_int c \/ real_of_int c < &0`) THENL
   [ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `x < &0 ==> abs x = --x`] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ZSUMS_NEG_ARG] THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ZSUMS_EQ) THEN
  X_GEN_TAC `n:int` THEN REWRITE_TAC[int_neg_th; CX_NEG] THEN
  AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let E2_ROW_0 = prove
 (`!z. zsums (\d. inv((Cx(real_of_int(&0)) * z + Cx(real_of_int d)) pow 2))
             (Cx(pi pow 2 / &3))`,
  REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
              ZSUMS_INV_SQUARE_INT]);;

let eisenstein2 = new_definition
 `eisenstein2 z =
    zsum (\c. zsum (\d. inv((Cx(real_of_int c) * z +
        Cx(real_of_int d)) pow 2)))`;;

let E2_ROW_ZSUM = prove
 (`!z c. z IN upper_halfplane
         ==> zsum (\d. inv((Cx(real_of_int c) * z +
           Cx(real_of_int d)) pow 2)) =
             if c = &0 then Cx(pi pow 2 / &3)
             else lip 2 (Cx(&(num_of_int(abs c))) * z)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN MATCH_MP_TAC ZSUM_UNIQUE THEN
  ASM_SIMP_TAC[E2_ROW_NZ; E2_ROW_0]);;

let mf_e2 = new_definition
 `mf_e2 z = Cx(&1) -
         Cx(&24) * infsum (from 1) (\n. Cx(&(divisor_sum 1 n)) * nome
             (&1) z pow n)`;;

let FACT_ONE = prove
 (`FACT 1 = 1`,
  CONV_TAC(LAND_CONV(RAND_CONV num_CONV)) THEN REWRITE_TAC[FACT] THEN
  ARITH_TAC);;

let EISENSTEIN2_E2 = prove
 (`!z. z IN upper_halfplane
       ==> zsums (\c. zsum (\d. inv((Cx(real_of_int c) * z +
                                     Cx(real_of_int d)) pow 2)))
                 (Cx(pi pow 2 / &3) * mf_e2 z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`1`; `nome (&1) z`] LAMBERT_SERIES) THEN
  ASM_SIMP_TAC[NORM_QNOME_1_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `mf_e2 z = Cx(&1) - Cx(&24) * L` SUBST1_TAC THENL
   [REWRITE_TAC[mf_e2] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[zsums] THEN
  SUBGOAL_THEN
   `zfold (\c. zsum (\d. inv((Cx(real_of_int c) * z +
                               Cx(real_of_int d)) pow 2))) =
    \n. if n = 0 then Cx(pi pow 2 / &3)
        else Cx(&2) * (--(Cx(&2) * Cx pi * ii)) pow 2 *
             infsum (from 1) (\m. Cx(&m) pow 1 * (nome (&1) z pow n) pow m)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    ASM_SIMP_TAC[zfold; E2_ROW_ZSUM] THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_NEG_EQ_0; INT_OF_NUM_EQ; INT_ABS_NEG; INT_ABS_NUM;
                NUM_OF_INT_OF_NUM] THEN
    ASM_SIMP_TAC[LIPSCHITZ; UHP_CMUL_NUM; LE_REFL;
                 ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN
    REWRITE_TAC[ARITH; FACT_ONE; COMPLEX_DIV_1; qps; QNOME_1_CMUL_NUM] THEN
    REWRITE_TAC[COMPLEX_RING `a + a:complex = Cx(&2) * a`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. if n = 0 then Cx(pi pow 2 / &3)
          else Cx(&2) * (--(Cx(&2) * Cx pi * ii)) pow 2 *
               infsum (from 1)
                 (\m. Cx(&m) pow 1 * (nome (&1) z pow n) pow m))
     sums ((Cx(&2) * (--(Cx(&2) * Cx pi * ii)) pow 2) * L)) (from 1)`
  MP_TAC THENL
   [MP_TAC(SPEC `Cx(&2) * (--(Cx(&2) * Cx pi * ii)) pow 2`
     (MATCH_MP SERIES_COMPLEX_LMUL (ASSUME
       `((\n. infsum (from 1) (\m. Cx(&m) pow 1 * (nome (&1) z pow n) pow m))
         sums L) (from 1)`))) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `0` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    SUMS_OFFSET_REV)) THEN
  REWRITE_TAC[ARITH; NUMSEG_SING; VSUM_SING] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[real_div; CX_MUL; CX_POW; CX_INV] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let EISENSTEIN2_VALUE = prove
 (`!z. z IN upper_halfplane ==> eisenstein2 z = Cx(pi pow 2 / &3) * mf_e2 z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eisenstein2] THEN
  MATCH_MP_TAC ZSUM_UNIQUE THEN ASM_SIMP_TAC[EISENSTEIN2_E2]);;

(* ------------------------------------------------------------------------- *)
(* The auxiliary family e = A - b is absolutely summable over Z^2.           *)
(* ------------------------------------------------------------------------- *)

let USUMMABLE_MODIFY_POINT = prove
 (`!s f:A->real^N a.
        family_summable s (\x. if x = a then vec 0 else f x)
            ==> family_summable s f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  EXISTS_TAC `B + norm((f:A->real^N) a)` THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y + c ==> y <= B ==> x <= B + c`) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum u (\x. norm(if x = a then vec 0 else (f:A->real^N) x) +
               (if x = a then norm(f a) else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[NORM_0; REAL_ADD_LID; REAL_ADD_RID; REAL_LE_REFL];
    ASM_SIMP_TAC[SUM_ADD; SUM_DELTA; REAL_LE_LADD] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL; NORM_POS_LE]]);;

let E2_AUX_BOUND = prove
 (`!z c d. z IN upper_halfplane /\ ~(c = &0 /\ d = &0)
           ==> norm(inv((Cx(real_of_int c) * z + Cx(real_of_int d)) pow 2) -
                    (inv(Cx(real_of_int c) * z + Cx(real_of_int d)) -
                     inv(Cx(real_of_int c) * z + Cx(real_of_int(d + &1))))) <=
               (&2 * eisK z pow 3) *
               inv(max (abs(real_of_int c)) (abs(real_of_int d)) pow 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  MP_TAC(SPEC `z:complex` EISK_GE_2) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= max (abs(real_of_int c)) (abs(real_of_int d))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_abs_th; GSYM int_max_th; GSYM int_of_num_th;
                GSYM int_le] THEN
    UNDISCH_TAC `~(c:int = &0 /\ d:int = &0)` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(real_of_int c) * z + Cx(real_of_int(d + &1)) =
    (Cx(real_of_int c) * z + Cx(real_of_int d)) + Cx(&1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_add_th; int_of_num_th; CX_ADD] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`z:complex`; `real_of_int c`; `real_of_int d`]
    NORM_EIS_LOWER) THEN
  MP_TAC(SPECL [`z:complex`; `real_of_int c`; `real_of_int d + &1`]
    NORM_EIS_LOWER) THEN
  ASM_REWRITE_TAC[CX_ADD; COMPLEX_ADD_ASSOC] THEN
  ABBREV_TAC `w = Cx(real_of_int c) * z + Cx(real_of_int d)` THEN
  ABBREV_TAC `m = max (abs(real_of_int c)) (abs(real_of_int d))` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < norm(w:complex)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LT_LE; NORM_POS_LE] THEN DISCH_TAC THEN
    UNDISCH_TAC `m <= eisK z * norm(w:complex)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `w + Cx(&1) = Cx(&0)` THENL
   [SUBGOAL_THEN `c:int = &0 /\ d:int = --(&1)` STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP (COMPLEX_RING
        `w + Cx(&1) = Cx(&0) ==> w = --Cx(&1)`)) THEN
      EXPAND_TAC "w" THEN
      REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX;
                  IM_CX; RE_NEG; IM_NEG; REAL_ADD_RID; REAL_NEG_0] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `real_of_int c = &0`
       (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; REAL_MUL_LZERO;
                                              REAL_ADD_LID]) THEN
                  ASSUME_TAC th) THENL
       [ASM_MESON_TAC[REAL_ENTIRE; REAL_LT_REFL]; ALL_TAC] THEN
      REWRITE_TAC[int_eq; int_of_num_th; int_neg_th] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `max (abs(real_of_int c)) (abs(real_of_int d)) = m` THEN
    ASM_REWRITE_TAC[int_of_num_th; int_neg_th] THEN
    REWRITE_TAC[REAL_ARITH `max (abs(&0)) (abs(--(&1))) = &1`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `w = --Cx(&1)` SUBST1_TAC THENL
     [UNDISCH_TAC `w + Cx(&1) = Cx(&0)` THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_RING `--Cx(&1) + Cx(&1) = Cx(&0)`; COMPLEX_INV_0;
                COMPLEX_POW_NEG; ARITH; COMPLEX_POW_ONE; COMPLEX_INV_1;
                COMPLEX_INV_NEG; REAL_POW_ONE; REAL_INV_1; REAL_MUL_RID] THEN
    REWRITE_TAC[COMPLEX_RING `Cx(&1) - (--Cx(&1) - Cx(&0)) = Cx(&2)`;
                COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    MATCH_MP_TAC(REAL_ARITH `&1 <= k ==> &2 <= &2 * k`) THEN
    MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `m <= &2 * max (abs(real_of_int c)) (abs(real_of_int d + &1))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `~(c:int = &0 /\ d + &1:int = &0)` MP_TAC THENL
     [STRIP_TAC THEN UNDISCH_TAC `~(w + Cx(&1) = Cx(&0))` THEN
      REWRITE_TAC[] THEN EXPAND_TAC "w" THEN
      FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (INT_ARITH
        `d + &1:int = &0 ==> d = --(&1)`)) THEN
      FIRST_X_ASSUM SUBST1_TAC THEN
      REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    EXPAND_TAC "m" THEN
    REWRITE_TAC[GSYM int_abs_th; GSYM int_max_th; GSYM int_of_num_th;
                GSYM int_add_th; GSYM int_mul_th; GSYM int_le] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(w pow 2) - (inv w - inv(w + Cx(&1))) = inv(w pow 2 * (w + Cx(&1)))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(w + Cx(&1) = Cx(&0))` THEN
    UNDISCH_TAC `&0 < norm(w:complex)` THEN
    REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
  ABBREV_TAC `K = eisK z` THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `inv((m / K) pow 2 * (m / (&2 * K)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC REAL_LT_DIV THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_DIV THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
          ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&2 <= k ==> &0 < k`] THEN
          ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&2 <= k ==> &0 <
          &2 * k`] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `&2 * max (abs(real_of_int c))
            (abs(real_of_int d + &1))` THEN
        ASM_REWRITE_TAC[] THEN
        ONCE_REWRITE_TAC[REAL_ARITH `n * &2 * k = &2 * (k * n)`] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]]];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    SUBGOAL_THEN `~(m = &0) /\ ~(K = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]]);;

let E2_AUX_USUMMABLE = prove
 (`!z. z IN upper_halfplane
       ==> family_summable (:int#int)
             (\x. inv((Cx(real_of_int(FST x)) * z +
                       Cx(real_of_int(SND x))) pow 2) -
                  (inv(Cx(real_of_int(FST x)) * z + Cx(real_of_int(SND x))) -
                   inv(Cx(real_of_int(FST x)) * z +
                       Cx(real_of_int(SND x + &1)))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC USUMMABLE_MODIFY_POINT THEN
  EXISTS_TAC `(&0:int,&0:int)` THEN
  MATCH_MP_TAC USUMMABLE_SHELL_BOUND THEN
  MAP_EVERY EXISTS_TAC [`&2 * eisK z pow 3`; `3`] THEN
  REWRITE_TAC[LE_REFL; FORALL_PAIR_THM; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`c:int`; `d:int`] THEN COND_CASES_TAC THENL
   [REWRITE_TAC[NORM_0] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN MP_TAC(SPEC `z:complex` EISK_GE_2) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
      ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LE THEN
      REAL_ARITH_TAC];
    ASM_SIMP_TAC[E2_AUX_BOUND]]);;

(* ------------------------------------------------------------------------- *)
(* The two orders of summation, and the transformation law of G_2.           *)
(* ------------------------------------------------------------------------- *)

let ZSUMS_TELESCOPE_INV = prove
 (`!a. zsums (\d. inv(a + Cx(real_of_int d)) -
   inv(a + Cx(real_of_int(d + &1))))
             (Cx(&0))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`\d:int. inv(a + Cx(real_of_int d))`; `Cx(&0)`]
    ZSUMS_TELESCOPE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[int_neg_th; int_add_th; int_of_num_th; CX_NEG; CX_ADD] THEN
  SUBGOAL_THEN `Cx(&0) = --Cx(&0) - Cx(&0)` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC LIM_SUB THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\n. inv(a + --Cx(&n))) = (\n. --inv(Cx(&n) + --a))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; GSYM COMPLEX_INV_NEG] THEN GEN_TAC THEN
      AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC LIM_NEG THEN REWRITE_TAC[LIM_INV_N_OFFSET]];
    SUBGOAL_THEN
     `(\n. inv(a + Cx(&n) + Cx(&1))) = (\n. inv(Cx(&n) + (a + Cx(&1))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[LIM_INV_N_OFFSET]]]);;

let USUMMABLE_COL = prove
 (`!s t f:A#B->real^N j.
        family_summable (s CROSS t) f /\ j IN t
            ==> family_summable s (\i. f(i,j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\i:A. i,(j:B)`; `s:A->bool`; `f:A#B->real^N`]
    FAMILY_SUMMABLE_REINDEX) THEN
  ANTS_TAC THENL [SIMP_TAC[PAIR_EQ]; REWRITE_TAC[o_DEF]] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
  EXISTS_TAC `(s:A->bool) CROSS (t:B->bool)` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS]);;

let e2aux = new_definition
 `e2aux z =
    \x:int#int.
      inv((Cx(real_of_int(FST x)) * z + Cx(real_of_int(SND x))) pow 2) -
      (inv(Cx(real_of_int(FST x)) * z + Cx(real_of_int(SND x))) -
       inv(Cx(real_of_int(FST x)) * z + Cx(real_of_int(SND x + &1))))`;;

let E2AUX_USUMMABLE = prove
 (`!z. z IN upper_halfplane ==> family_summable (:int#int) (e2aux z)`,
  REWRITE_TAC[e2aux; E2_AUX_USUMMABLE]);;

let E2_ROW_ZSUMS = prove
 (`!z c. z IN upper_halfplane
         ==> zsums (\d. inv((Cx(real_of_int c) * z + Cx(real_of_int d)) pow 2))
                   (zsum (\d. inv((Cx(real_of_int c) * z +
                                   Cx(real_of_int d)) pow 2)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ZSUMS_ZSUM THEN
    REWRITE_TAC[zsummable] THEN
  ASM_CASES_TAC `c:int = &0` THEN ASM_REWRITE_TAC[] THENL
   [MESON_TAC[E2_ROW_0]; ASM_MESON_TAC[E2_ROW_NZ]]);;

let E2_ROW_AUX = prove
 (`!z c. z IN upper_halfplane
         ==> family_sum (:int) (\d. e2aux z (c,d)) =
             zsum (\d. inv((Cx(real_of_int c) * z +
               Cx(real_of_int d)) pow 2))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ZSUMS_UNIQUE THEN
  EXISTS_TAC `\d. e2aux z (c,d)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC USUM_ZSUM THEN
    MP_TAC(ISPECL [`(:int)`; `(:int)`; `e2aux z`; `c:int`] FAMILY_SUMMABLE_ROW)
    THEN
    ASM_SIMP_TAC[CROSS_UNIV; IN_UNIV; E2AUX_USUMMABLE];
    ALL_TAC] THEN
  MP_TAC(SPEC `Cx(real_of_int c) * z` ZSUMS_TELESCOPE_INV) THEN
  MP_TAC(SPECL [`z:complex`; `c:int`] E2_ROW_ZSUMS) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ZSUMS_SUB) THEN
  REWRITE_TAC[COMPLEX_SUB_RZERO; e2aux]);;

let E2_VALUE_AUX = prove
 (`!z. z IN upper_halfplane
  ==> eisenstein2 z = family_sum (:int#int) (e2aux z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eisenstein2] THEN
  MATCH_MP_TAC ZSUM_UNIQUE THEN
  MP_TAC(ISPECL [`(:int)`; `(:int)`; `e2aux z`] FAMILY_SUMS_FST) THEN
  ASM_SIMP_TAC[CROSS_UNIV; E2AUX_USUMMABLE] THEN
  DISCH_THEN(MP_TAC o MATCH_MP USUMS_ZSUMS) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ZSUMS_EQ) THEN
  ASM_SIMP_TAC[E2_ROW_AUX]);;

let E2_COL_ZSUMS = prove
 (`!z m. z IN upper_halfplane
         ==> zsums (\c. inv((Cx(real_of_int c) * z + Cx(real_of_int m)) pow 2))
                   (family_sum (:int) (\c. e2aux z (c,m)) +
                    (tfun z (Cx(real_of_int m)) -
                     tfun z (Cx(real_of_int(m + &1)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `zsums (\c. inv(Cx(real_of_int c) * z + Cx(real_of_int m)) -
               inv(Cx(real_of_int c) * z + Cx(real_of_int(m + &1))))
          (tfun z (Cx(real_of_int m)) - tfun z (Cx(real_of_int(m + &1))))`
  MP_TAC THENL
   [MATCH_MP_TAC ZSUMS_SUB THEN ASM_SIMP_TAC[TFUN_ZSUMS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `zsums (\c. e2aux z (c,m)) (family_sum (:int) (\c. e2aux z (c,m)))`
  MP_TAC THENL
   [MATCH_MP_TAC USUM_ZSUM THEN
    MP_TAC(ISPECL [`(:int)`; `(:int)`; `e2aux z`; `m:int`] USUMMABLE_COL) THEN
    ASM_SIMP_TAC[CROSS_UNIV; IN_UNIV; E2AUX_USUMMABLE];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP ZSUMS_ADD) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ZSUMS_EQ) THEN
  X_GEN_TAC `c:int` THEN REWRITE_TAC[e2aux] THEN CONV_TAC COMPLEX_RING);;

let E2_COLS_SUM = prove
 (`!z. z IN upper_halfplane
       ==> zsums (\m. zsum (\c. inv((Cx(real_of_int c) * z +
                                     Cx(real_of_int m)) pow 2)))
                 (family_sum (:int#int) (e2aux z) + --(Cx(&2) * Cx pi * ii) /
                  z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:int)`; `(:int)`; `e2aux z`] FAMILY_SUMS_SND) THEN
  ASM_SIMP_TAC[CROSS_UNIV; E2AUX_USUMMABLE] THEN
  DISCH_THEN(MP_TAC o MATCH_MP USUMS_ZSUMS) THEN
  DISCH_THEN(MP_TAC o MATCH_MP ZSUMS_ADD o C CONJ
    (MATCH_MP TFUN_TELESCOPE (ASSUME `(z:complex) IN upper_halfplane`))) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ZSUMS_EQ) THEN
  X_GEN_TAC `m:int` THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ZSUM_UNIQUE THEN
  ASM_SIMP_TAC[E2_COL_ZSUMS]);;

let EISENSTEIN2_S = prove
 (`!z. z IN upper_halfplane
       ==> eisenstein2(--inv z) =
           z pow 2 * eisenstein2 z - Cx(&2) * Cx pi * ii * z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP UPPER_HALFPLANE_NONZERO) THEN
  ASM_SIMP_TAC[E2_VALUE_AUX] THEN
  GEN_REWRITE_TAC LAND_CONV [eisenstein2] THEN MATCH_MP_TAC ZSUM_UNIQUE THEN
  MP_TAC(SPEC `z:complex` E2_COLS_SUM) THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM ZSUMS_NEG_ARG] THEN
  DISCH_THEN(MP_TAC o SPEC `z pow 2` o MATCH_MP ZSUMS_CMUL) THEN
  SUBGOAL_THEN
   `z pow 2 * (family_sum (:int#int) (e2aux z) + --(Cx(&2) * Cx pi * ii) / z) =
    z pow 2 * family_sum (:int#int) (e2aux z) - Cx(&2) * Cx pi * ii * z`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ZSUMS_EQ) THEN
  X_GEN_TAC `c:int` THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ZSUM_UNIQUE THEN
  MP_TAC(SPECL [`z:complex`; `--c:int`] E2_COL_ZSUMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z pow 2` o MATCH_MP ZSUMS_CMUL o
    MATCH_MP (MESON[ZSUMS_ZSUM; zsummable; ZSUM_UNIQUE]
      `zsums f l ==> zsums f (zsum f)`)) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ZSUMS_EQ) THEN
  X_GEN_TAC `d:int` THEN REWRITE_TAC[int_neg_th; CX_NEG] THEN
  SUBGOAL_THEN
   `Cx(real_of_int c) * --inv z + Cx(real_of_int d) =
    (Cx(real_of_int d) * z + --Cx(real_of_int c)) * inv z`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_INV_MUL; COMPLEX_POW_INV;
              COMPLEX_INV_INV] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The log-product L(w) = sum_{n>=1} log(1 - w^n) on the unit disc.          *)
(* ------------------------------------------------------------------------- *)

let NORM_CLOG_1_SUB_LE = prove
 (`!u. norm u < &1 ==> norm(clog(Cx(&1) - u)) <= norm u / (&1 - norm u)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`0`; `--u:complex`] TAYLOR_CLOG) THEN
  ASM_REWRITE_TAC[NORM_NEG; VSUM_CLAUSES_NUMSEG; ARITH; VECTOR_SUB_RZERO;
                  REAL_POW_1; GSYM complex_sub]);;

let LDELTA_TERM_BOUND = prove
 (`!w r n. norm w <= r /\ r < &1 /\ 1 <= n
           ==> norm(clog(Cx(&1) - w pow n)) <= r pow n / (&1 - r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= r` ASSUME_TAC THENL
   [MP_TAC(ISPEC `w:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
     ALL_TAC] THEN
  SUBGOAL_THEN `norm((w:complex) pow n) <= r pow n /\ r pow n <= r`
  STRIP_ASSUME_TAC
  THENL
   [REWRITE_TAC[COMPLEX_NORM_POW] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN
      MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm((w:complex) pow n) / (&1 - norm(w pow n))`
      THEN CONJ_TAC THENL
   [MATCH_MP_TAC NORM_CLOG_1_SUB_LE THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[NORM_POS_LE; REAL_LE_INV_EQ] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]]);;

let HAS_COMPLEX_DERIVATIVE_LOG_FACTOR = prove
 (`!n x. 1 <= n /\ norm x < &1
         ==> ((\x. clog(Cx(&1) - x pow n)) has_complex_derivative
              (--(Cx(&n) * x pow (n - 1)) / (Cx(&1) - x pow n))) (at x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `norm((x:complex) pow n) < &1` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_POW] THEN MATCH_MP_TAC REAL_POW_1_LT THEN
    ASM_REWRITE_TAC[NORM_POS_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Re(Cx(&1) - x pow n)` ASSUME_TAC THENL
   [REWRITE_TAC[RE_SUB; RE_CX] THEN
    MP_TAC(SPEC `(x:complex) pow n` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&1) - x pow n = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(Cx(&1) - x pow n = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let ldelta = new_definition
 `ldelta w = infsum (from 1) (\n. clog(Cx(&1) - w pow n))`;;

let dldelta = new_definition
 `dldelta w =
    infsum (from 1) (\n. --(Cx(&n) * w pow (n - 1)) / (Cx(&1) - w pow n))`;;

let LDELTA_DERIVATIVE = prove
 (`!w. norm w < &1
       ==> ((\n. clog(Cx(&1) - w pow n)) sums ldelta w) (from 1) /\
           ((\n. --(Cx(&n) * w pow (n - 1)) / (Cx(&1) - w pow n)) sums
            dldelta w) (from 1) /\
           (ldelta has_complex_derivative dldelta w) (at w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `r = (norm(w:complex) + &1) / &2` THEN
  SUBGOAL_THEN `norm(w:complex) < r /\ r < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n x. clog(Cx(&1) - x pow n)`;
    `\n x. --(Cx(&n) * x pow (n - 1)) / (Cx(&1) - x pow n)`;
    `ball(Cx(&0),r)`; `from 1`; `\n. r pow n / (&1 - r)`]
   SERIES_AND_DERIVATIVE_COMPARISON) THEN
  REWRITE_TAC[OPEN_BALL; IN_FROM; IN_BALL_CX0] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`n:num`; `x:complex`] THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LOG_FACTOR THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      EXISTS_TAC `lift(real_infsum (from 1) (\n. r pow n / (&1 - r)))` THEN
      REWRITE_TAC[GSYM REAL_SUMS; REAL_SUMS_INFSUM] THEN
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_SUMMABLE_RMUL THEN
      MATCH_MP_TAC REAL_SUMMABLE_GP THEN
      MP_TAC(ISPEC `w:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
      EXISTS_TAC `0` THEN MAP_EVERY X_GEN_TAC [`n:num`; `x:complex`] THEN
      STRIP_TAC THEN MATCH_MP_TAC LDELTA_TERM_BOUND THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `g':complex->complex` ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `w:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!x. norm x < r ==> ldelta x = (g:complex->complex) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:complex` THEN DISCH_TAC THEN REWRITE_TAC[ldelta] THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:complex`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `dldelta w = (g':complex->complex) w` SUBST1_TAC THENL
   [REWRITE_TAC[dldelta] THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT THEN
  MAP_EVERY EXISTS_TAC [`g:complex->complex`; `r - norm(w:complex)`] THEN
  ASM_REWRITE_TAC[REAL_SUB_LT] THEN X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `dist(y:complex,w) < r - norm w` THEN CONV_TAC NORM_ARITH);;

(* ------------------------------------------------------------------------- *)
(* Lambert regrouping in the other order, and q L'(q) = -sum sigma(n) q^n.   *)
(* ------------------------------------------------------------------------- *)

let LAMBERT_DSIGMA_SUMS = prove
 (`!j q. norm q < &1
         ==> ((\N. Cx(&(divisor_sum j N)) * q pow N) sums
              family_sum (from 1 CROSS from 1)
                   (\x:num#num. Cx(&(SND x)) pow j * q pow (FST x * SND x)))
             (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:num#num. FST x * SND x`; `from 1 CROSS from 1`; `from 1`;
    `\x:num#num. Cx(&(SND x)) pow j * q pow (FST x * SND x)`]
   FAMILY_SUMS_PARTITION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LAMBERT_USUMMABLE] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `b:num` THEN
    ASM_SIMP_TAC[NUM_LE_MULT_L];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `N:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC LAMBERT_FIBRE THEN ASM_ARITH_TAC);;

let LAMBERT_SND_SUMS = prove
 (`!j q. norm q < &1
         ==> ((\m. Cx(&m) pow j * (q pow m / (Cx(&1) - q pow m))) sums
              family_sum (from 1 CROSS from 1)
                   (\x:num#num. Cx(&(SND x)) pow j * q pow (FST x * SND x)))
             (from 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `j:num` o MATCH_MP LAMBERT_USUMMABLE) THEN
  MP_TAC(ISPECL
   [`from 1`; `from 1`;
    `\x:num#num. Cx(&(SND x)) pow j * q pow (FST x * SND x)`] FAMILY_SUMS_SND)
    THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `m:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`\n. Cx(&m) pow j * q pow (n * m)`; `from 1`] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`from 1`; `from 1`;
      `\x:num#num. Cx(&(SND x)) pow j * q pow (FST x * SND x)`; `m:num`]
     USUMMABLE_COL) THEN
    ASM_REWRITE_TAC[IN_FROM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP USUM_SERIES) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  SUBGOAL_THEN `norm((q:complex) pow m) < &1` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_POW] THEN MATCH_MP_TAC REAL_POW_1_LT THEN
    ASM_REWRITE_TAC[NORM_POS_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`1`; `(q:complex) pow m`] SUMS_GP) THEN
  ASM_REWRITE_TAC[COMPLEX_POW_1; COMPLEX_POW_POW; MULT_CLAUSES] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN REWRITE_TAC[MULT_SYM]);;

let Q_DLDELTA = prove
 (`!q. norm q < &1
       ==> q * dldelta q =
           --infsum (from 1) (\n. Cx(&(divisor_sum 1 n)) * q pow n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`1`; `q:complex`] LAMBERT_DSIGMA_SUMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o MATCH_MP INFSUM_UNIQUE) THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`\n. --(Cx(&n) pow 1 * (q pow n / (Cx(&1) - q pow n)))`; `from 1`] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `q:complex` LDELTA_DERIVATIVE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `q:complex` o MATCH_MP SERIES_COMPLEX_LMUL o
      CONJUNCT1 o CONJUNCT2) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP
      (ARITH_RULE `1 <= n ==> n = SUC(n - 1)`)) THEN
    REWRITE_TAC[SUC_SUB1; complex_pow; COMPLEX_POW_1; complex_div] THEN
    CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC SERIES_NEG THEN MATCH_MP_TAC LAMBERT_SND_SUMS THEN
    ASM_REWRITE_TAC[]]);;

let E2_DLDELTA = prove
 (`!z. z IN upper_halfplane
       ==> mf_e2 z = Cx(&1) + Cx(&24) * nome (&1) z * dldelta(nome (&1) z)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[Q_DLDELTA; NORM_QNOME_1_LT; mf_e2] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Delta = q exp(24 L(q)) and its logarithmic derivative 2 pi i E_2.         *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DISCRIMINANT_LDELTA = prove
 (`!z. modular_discriminant z =
       nome (&1) z * cexp(Cx(&24) * ldelta(nome (&1) z))`,
  REWRITE_TAC[MODULAR_DISCRIMINANT_NOME_CEXP; ldelta]);;

let HAS_COMPLEX_DERIVATIVE_DELTA = prove
 (`!z. z IN upper_halfplane
       ==> (modular_discriminant has_complex_derivative
            (Cx(&2) * Cx pi * ii * mf_e2 z * modular_discriminant z)) (at z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `norm(nome (&1) z) < &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORM_QNOME_1_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\w. ldelta(nome (&1) w)) has_complex_derivative
     (dldelta(nome (&1) z) * (Cx(&2) * Cx pi * ii * nome (&1) z))) (at z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\w. nome (&1) w`; `ldelta`;
                   `Cx(&2) * Cx pi * ii * nome (&1) z`;
                   `dldelta(nome (&1) z)`; `z:complex`]
      COMPLEX_DIFF_CHAIN_AT) THEN
    ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_QNOME_1; LDELTA_DERIVATIVE; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\w. cexp(Cx(&24) * ldelta(nome (&1) w))) has_complex_derivative
     (cexp(Cx(&24) * ldelta(nome (&1) z)) *
      (Cx(&24) *
       (dldelta(nome (&1) z) * (Cx(&2) * Cx pi * ii * nome (&1) z)))))
    (at z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\w. Cx(&24) * ldelta(nome (&1) w)`; `cexp`;
                   `Cx(&24) * (dldelta(nome (&1) z) *
                               (Cx(&2) * Cx pi * ii * nome (&1) z))`;
                   `cexp(Cx(&24) * ldelta(nome (&1) z))`; `z:complex`]
      COMPLEX_DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF; HAS_COMPLEX_DERIVATIVE_CEXP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_discriminant =
       \z. nome (&1) z * cexp(Cx(&24) * ldelta(nome (&1) z))`
  SUBST1_TAC THENL
  [REWRITE_TAC[FUN_EQ_THM; MODULAR_DISCRIMINANT_LDELTA]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\w. nome (&1) w`; `Cx(&2) * Cx pi * ii * nome (&1) z`;
                 `\w. cexp(Cx(&24) * ldelta(nome (&1) w))`;
                 `cexp(Cx(&24) * ldelta(nome (&1) z)) *
                  (Cx(&24) *
                   (dldelta(nome (&1) z) *
                    (Cx(&2) * Cx pi * ii * nome (&1) z)))`;
                 `z:complex`] HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
  ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_QNOME_1] THEN
  MATCH_MP_TAC(MESON[]
   `d = d' ==> (f has_complex_derivative d) net
               ==> (f has_complex_derivative d') net`) THEN
  ASM_SIMP_TAC[E2_DLDELTA] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The S-law Delta(-1/z) = z^12 Delta(z), via psi' = 0 and psi(i) = 1.       *)
(* ------------------------------------------------------------------------- *)

let UHP_NEG_INV = prove
 (`!z. z IN upper_halfplane ==> --inv z IN upper_halfplane`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM FRACTIONAL_LINEAR_S] THEN
  MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
  ASM_REWRITE_TAC[sl2_s; INTEGER_MATRIX_DET_MAT2] THEN
  INT_ARITH_TAC);;

let E2_S = prove
 (`!z. z IN upper_halfplane
       ==> mf_e2(--inv z) = z pow 2 * mf_e2 z - Cx(&6) * ii * z / Cx pi`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP UHP_NEG_INV) THEN
  MP_TAC(SPEC `z:complex` EISENSTEIN2_S) THEN
  ASM_SIMP_TAC[EISENSTEIN2_VALUE] THEN
  REWRITE_TAC[CX_DIV; CX_POW] THEN
  MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN CONV_TAC COMPLEX_FIELD);;

let HAS_COMPLEX_DERIVATIVE_DELTA_S = prove
 (`!z. z IN upper_halfplane
       ==> ((\z. modular_discriminant(--inv z)) has_complex_derivative
            (Cx(&2) * Cx pi * ii * mf_e2(--inv z) *
             modular_discriminant(--inv z) *
             inv(z pow 2))) (at z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP UPPER_HALFPLANE_NONZERO) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP UHP_NEG_INV) THEN
  MP_TAC(ISPECL
         [`\z:complex. --inv z`; `modular_discriminant`;
          `inv(z pow 2):complex`;
                 `Cx(&2) * Cx pi * ii * mf_e2(--inv z) *
                     modular_discriminant(--inv z)`;
                 `z:complex`] COMPLEX_DIFF_CHAIN_AT) THEN
  ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_DELTA; o_DEF] THEN
  ANTS_TAC THENL
   [COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[COMPLEX_MUL_ASSOC]]);;

let DELTA_S = prove
 (`!z. z IN upper_halfplane
  ==> modular_discriminant(--inv z) = z pow 12 * modular_discriminant z`,
  SUBGOAL_THEN
   `?c. !z. z IN upper_halfplane
       ==> modular_discriminant(--inv z) /
           (z pow 12 * modular_discriminant z) = c`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_CONSTANT THEN
    REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP UPPER_HALFPLANE_NONZERO) THEN
    MP_TAC(ISPECL
     [`\z. modular_discriminant(--inv z)`;
      `Cx(&2) * Cx pi * ii * mf_e2(--inv z) * modular_discriminant(--inv z) *
          inv(z pow 2)`;
      `\z. z pow 12 * modular_discriminant z`;
      `z pow 12 * Cx(&2) * Cx pi * ii * mf_e2 z * modular_discriminant z +
       (Cx(&12) * z pow 11) * modular_discriminant z`;
      `z:complex`] HAS_COMPLEX_DERIVATIVE_DIV_AT) THEN
    ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_DELTA_S; COMPLEX_ENTIRE;
                 COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO] THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`\z:complex. z pow 12`; `Cx(&12) * z pow 11`;
                     `modular_discriminant`; `Cx(&2) * Cx pi * ii * mf_e2 z *
                         modular_discriminant z`;
                     `z:complex`] HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
      ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_DELTA; ETA_AX] THEN
      ANTS_TAC THENL [COMPLEX_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
                      CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      MATCH_MP_TAC(MESON[]
       `d = d' ==> (f has_complex_derivative d) net
                   ==> (f has_complex_derivative d') net`) THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `d = d' ==> (f has_complex_derivative d) net
                 ==> (f has_complex_derivative d') net`) THEN
    ASM_SIMP_TAC[E2_S] THEN
    MP_TAC(SPEC `--inv z` MODULAR_DISCRIMINANT_NONZERO) THEN
    MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN
    MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
  SUBGOAL_THEN `c = Cx(&1)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ii`) THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01] THEN
    SUBGOAL_THEN `--inv ii = ii /\ ii pow 12 = Cx(&1)`
        (fun th -> REWRITE_TAC[th])
    THENL
     [REWRITE_TAC[COMPLEX_INV_II; COMPLEX_NEG_NEG] THEN
      REWRITE_TAC[COMPLEX_POW_II_2; ARITH_RULE `12 = 2 * 6`;
                  GSYM COMPLEX_POW_POW]
      THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(SPEC `ii` MODULAR_DISCRIMINANT_NONZERO) THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP UPPER_HALFPLANE_NONZERO) THEN
  MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
  UNDISCH_TAC `~(z = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of Delta, and Delta as a cusp form of weight 12.          *)
(* ------------------------------------------------------------------------- *)

let deltag = new_definition
 `deltag w = w * cexp(Cx(&24) * ldelta w)`;;

let HAS_COMPLEX_DERIVATIVE_DELTAG = prove
 (`!w. norm w < &1
       ==> (deltag has_complex_derivative
            (w * (cexp(Cx(&24) * ldelta w) * (Cx(&24) * dldelta w)) +
             Cx(&1) * cexp(Cx(&24) * ldelta w))) (at w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `deltag = \w. w * cexp(Cx(&24) * ldelta w)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; deltag]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_MUL_AT THEN
  REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_ID] THEN
  MP_TAC(ISPECL [`\w. Cx(&24) * ldelta w`; `cexp`; `Cx(&24) * dldelta w`;
                 `cexp(Cx(&24) * ldelta w)`; `w:complex`]
    COMPLEX_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[o_DEF; HAS_COMPLEX_DERIVATIVE_CEXP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
  REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[LDELTA_DERIVATIVE]);;

let HOLOMORPHIC_DELTAG = prove
 (`deltag holomorphic_on ball(Cx(&0),&1)`,
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_BALL; IN_BALL_CX0] THEN
  MESON_TAC[HAS_COMPLEX_DERIVATIVE_DELTAG]);;

let DELTA_QEXPANSION = prove
 (`!z. z IN upper_halfplane
       ==> ((\n. higher_complex_derivative n deltag (Cx(&0)) /
                 Cx(&(FACT n)) * nome (&1) z pow n)
            sums modular_discriminant z) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`deltag`; `Cx(&0)`; `nome (&1) z`; `&1`]
    HOLOMORPHIC_POWER_SERIES) THEN
  ASM_SIMP_TAC[HOLOMORPHIC_DELTAG; IN_BALL_CX0; NORM_QNOME_1_LT;
               COMPLEX_SUB_RZERO] THEN
  REWRITE_TAC[deltag; MODULAR_DISCRIMINANT_LDELTA]);;

let DELTA_CUSP_FORM = prove
 (`cusp_form 12 (group_carrier modular_group) modular_discriminant`,
  MATCH_MP_TAC CUSP_FORM_LEVEL_ONE_FROM_QEXPANSION THEN
  EXISTS_TAC `\n. higher_complex_derivative n deltag (Cx(&0)) /
                  Cx(&(FACT n))` THEN
  REWRITE_TAC[DELTA_QEXPANSION; DELTA_S] THEN
  REWRITE_TAC[higher_complex_derivative; FACT; COMPLEX_DIV_1; deltag;
              COMPLEX_MUL_LZERO]);;

let LDELTA_0 = prove
 (`ldelta(Cx(&0)) = Cx(&0)`,
  MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`\n. clog(Cx(&1) - Cx(&0) pow n)`; `from 1`] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `Cx(&0)` LDELTA_DERIVATIVE) THEN
    SIMP_TAC[COMPLEX_NORM_0; REAL_LT_01];
    ALL_TAC] THEN
  MATCH_MP_TAC SUMS_EQ THEN EXISTS_TAC `\n:num. Cx(&0)` THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_FROM; COMPLEX_POW_ZERO] THEN
    SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`; COMPLEX_SUB_RZERO; CLOG_1];
    REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0]]);;

let DELTA_COEFF_1 = prove
 (`higher_complex_derivative 1 deltag (Cx(&0)) / Cx(&(FACT 1)) = Cx(&1)`,
  REWRITE_TAC[HIGHER_COMPLEX_DERIVATIVE_1; FACT_ONE; COMPLEX_DIV_1] THEN
  MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
  MAP_EVERY EXISTS_TAC [`deltag`; `Cx(&0)`] THEN CONJ_TAC THENL
   [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE;
                complex_differentiable] THEN
    MP_TAC(SPEC `Cx(&0)` HAS_COMPLEX_DERIVATIVE_DELTAG) THEN
    REWRITE_TAC[COMPLEX_NORM_0; REAL_LT_01] THEN MESON_TAC[];
    MP_TAC(SPEC `Cx(&0)` HAS_COMPLEX_DERIVATIVE_DELTAG) THEN
    REWRITE_TAC[COMPLEX_NORM_0; REAL_LT_01; LDELTA_0] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_LID; COMPLEX_MUL_LID]]);;
the_interface := mf_level1_saved_interface;;
