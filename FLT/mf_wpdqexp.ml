(* ========================================================================= *)
(* The q-expansion of wp' and Tate's coordinates X, Y.                       *)
(*                                                                           *)
(*   LIP_3_COT, LIP_3_ZSUMS, LIP_3_EXP, LIP_3_NEG and LIP_3_QPS: lip 3 off   *)
(*   the integers in closed form, pi^3 cos(pi w)/sin(pi w)^3 =               *)
(*   -(2 pi i)^3/2 u(1+u)/(1-u)^3 with u = e^(2 pi i w), odd, and on the     *)
(*   upper half-plane -(2 pi i)^3/2 qps 2 w.                                 *)
(*                                                                           *)
(*   WPD_ROWS, WPD_ROW, WPD_ROW_PAIR, WPD_LAMBERT_SERIES and WPD_QEXPANSION: *)
(*   for |Im z| < Im t and z off the lattice,                                *)
(*     (2 pi i)^-3 wpd t z = u(1+u)/(1-u)^3 + sum_(n>=1) wpdqcoeff u n q^n,  *)
(*   wpdqcoeff u n = sum_(d|n) d^2 (u^d - u^-d).                             *)
(*                                                                           *)
(*   tate_x, tate_y, TATEYCOEFF, TATE_X_QEXPANSION, TATE_Y_QEXPANSION and    *)
(*   TATE_XY_QEXPANSION_EQ: X = (2 pi i)^-2 wp - 1/12 and                    *)
(*   Y = ((2 pi i)^-3 wp' - X)/2 have the expansions                         *)
(*     X = u/(1-u)^2 + sum_n sum_(d|n) d (u^d + u^-d - 2) q^n,               *)
(*     Y = u^2/(1-u)^3 + sum_n tateycoeff u n q^n,                           *)
(*   tateycoeff u n = sum_(d|n) (d(d-1)/2 u^d - d(d+1)/2 u^-d + d)           *)
(*   (Silverman, Advanced Topics, V.1.1).                                    *)
(*                                                                           *)
(* Proofs. As for wp: wpd t z is an absolutely convergent lattice sum,       *)
(* row m is -2 lip 3 (z - m t), and lip 3 is -(2 pi i)^3/2 qps 2 on the      *)
(* upper half-plane (LIPSCHITZ), odd, and in closed form off the integers    *)
(* by differentiating LIP_2_COT (LIP_DERIVATIVE_GEN). The double series      *)
(* is absolutely summable for |q| < |u| < 1/|q|                              *)
(* (LAMBERT_POW_USUMMABLE_GEN) and is regrouped by n = m d. Then             *)
(* Y - u^2/(1-u)^3 is half the difference of the two expansions, since       *)
(* (u(1+u)/(1-u)^3 - u/(1-u)^2)/2 = u^2/(1-u)^3 for u /= 1                   *)
(* (LATTICE_QNOME_NE_1).                                                     *)
(* ========================================================================= *)

needs "FLT/mf_wpqexp.ml";;
let mf_wpdqexp_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* lip 3 in closed form: pi^3 cos(pi w)/sin(pi w)^3 off the integers, by     *)
(* differentiating lip 2 = pi^2/sin(pi w)^2 ((lip 2)' = -2 lip 3), hence     *)
(* -(2 pi i)^3/2 u(1+u)/(1-u)^3; on the upper half-plane the Lipschitz form  *)
(* -(2 pi i)^3/2 qps 2 w; lip 3 is odd.                                      *)
(* ------------------------------------------------------------------------- *)

let LIP_3_COT = prove
 (`!w. ~(csin(Cx pi * w) = Cx(&0))
       ==> zsums (\n. inv((w + Cx(real_of_int n)) pow 3))
                 (Cx pi pow 3 * ccos(Cx pi * w) / csin(Cx pi * w) pow 3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `{y | ~(csin(Cx pi * y) = Cx(&0))}` OPEN_CONTAINS_BALL) THEN
  REWRITE_TAC[OPEN_CSIN_PI_NZ; IN_ELIM_THM; SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`2`; `w:complex`; `d:real`] LIP_DERIVATIVE_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC CSIN_PI_NZ_SHIFT THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `lip 3 w = Cx pi pow 3 * ccos(Cx pi * w) / csin(Cx pi * w) pow 3`
   (fun th -> ASM_REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN
   `((\y. lip 2 y) has_complex_derivative
     (--(Cx(&2) * Cx pi pow 3 * ccos(Cx pi * w) / csin(Cx pi * w) pow 3)))
    (at w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\y. Cx pi pow 2 / csin(Cx pi * y) pow 2`; `d:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[lip] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC ZSUM_UNIQUE THEN
      MATCH_MP_TAC LIP_2_COT THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_BALL] THEN ASM_MESON_TAC[DIST_SYM];
      COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(csin(Cx pi * w) = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y. lip 2 y`; `w:complex`;
                 `--Cx(&2) * lip 3 w`;
                 `--(Cx(&2) * Cx pi pow 3 * ccos(Cx pi * w) /
                    csin(Cx pi * w) pow 3)`]
    COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let LIP_3_ZSUMS = prove
 (`!w. ~(csin(Cx pi * w) = Cx(&0))
       ==> zsums (\n. inv((w + Cx(real_of_int n)) pow 3)) (lip 3 w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lip] THEN MATCH_MP_TAC ZSUMS_ZSUM THEN
  REWRITE_TAC[zsummable] THEN ASM_MESON_TAC[LIP_3_COT]);;

let LIP_3_EXP = prove
 (`!z. ~(csin(Cx pi * z) = Cx(&0))
       ==> lip 3 z = --((Cx(&2) * Cx pi * ii) pow 3 / Cx(&2)) *
                     nome (&1) z * (Cx(&1) + nome (&1) z) /
                     (Cx(&1) - nome (&1) z) pow 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `z:complex` LIP_3_ZSUMS) THEN
  MP_TAC(SPEC `z:complex` LIP_3_COT) THEN ASM_REWRITE_TAC[IMP_IMP] THEN
  ONCE_REWRITE_TAC[CONJ_SYM] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP ZSUMS_UNIQUE) THEN
  SUBGOAL_THEN `nome (&1) z = cexp(ii * (Cx pi * z)) pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[nome; COMPLEX_POW_2; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  UNDISCH_TAC `~(csin(Cx pi * z) = Cx(&0))` THEN
  REWRITE_TAC[csin; ccos; COMPLEX_MUL_LNEG; CEXP_NEG] THEN
  MP_TAC(SPEC `ii * (Cx pi * z)` CEXP_NZ) THEN
  SPEC_TAC(`cexp(ii * (Cx pi * z))`,`v:complex`) THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let LIP_3_NEG = prove
 (`!w. ~(csin(Cx pi * w) = Cx(&0)) ==> lip 3 (--w) = --(lip 3 w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(csin(Cx pi * --w) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_RNEG; CSIN_NEG; COMPLEX_NEG_EQ_0];
    ALL_TAC] THEN
  MP_TAC(SPEC `--w:complex` LIP_3_ZSUMS) THEN
  MP_TAC(SPEC `--w:complex` LIP_3_COT) THEN ASM_REWRITE_TAC[IMP_IMP] THEN
  ONCE_REWRITE_TAC[CONJ_SYM] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP ZSUMS_UNIQUE) THEN
  MP_TAC(SPEC `w:complex` LIP_3_ZSUMS) THEN
  MP_TAC(SPEC `w:complex` LIP_3_COT) THEN ASM_REWRITE_TAC[IMP_IMP] THEN
  ONCE_REWRITE_TAC[CONJ_SYM] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP ZSUMS_UNIQUE) THEN
  REWRITE_TAC[COMPLEX_MUL_RNEG; CSIN_NEG; CCOS_NEG] THEN
  UNDISCH_TAC `~(csin(Cx pi * w) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let LIP_3_QPS = prove
 (`!w. w IN upper_halfplane
       ==> lip 3 w = --((Cx(&2) * Cx pi * ii) pow 3 / Cx(&2)) * qps 2 w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`3`; `w:complex`] LIPSCHITZ) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; FACT; MULT_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of wp': row m of the lattice sum is -2 lip 3 (z - m t);   *)
(* rows m and -m together give (2 pi i)^3 (qps 2 (m t + z) -                 *)
(* qps 2 (m t - z)), and the double series regrouped by n = m d gives        *)
(* (2 pi i)^-3 wp'(z) = u(1+u)/(1-u)^3 +                                     *)
(* sum_n sum_(d|n) d^2 (u^d - u^-d) q^n.                                     *)
(* ------------------------------------------------------------------------- *)

let WPD_ROWS = prove
 (`!t z. t IN upper_halfplane
         ==> zsums (\m. family_sum (:int) (\n. wpdterm t z (m,n))) (wpd t z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC USUMS_ZSUMS THEN REWRITE_TAC[wpd] THEN
  MP_TAC(ISPECL [`(:int)`; `(:int)`; `wpdterm t z`] FAMILY_SUMS_FST) THEN
  REWRITE_TAC[CROSS_UNIV] THEN ASM_SIMP_TAC[WPDTERM_USUMMABLE]);;

let WPD_ROW = prove
 (`!t z m. t IN upper_halfplane /\ ~(z IN lattice t)
           ==> family_sum (:int) (\n. wpdterm t z (m,n)) =
               --Cx(&2) * lip 3 (z - Cx(real_of_int m) * t)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ZSUMS_UNIQUE THEN
  EXISTS_TAC `\n. wpdterm t z (m,n)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC USUM_ZSUM THEN
    MP_TAC(ISPECL [`(:int)`; `(:int)`; `wpdterm t z`; `m:int`]
           FAMILY_SUMMABLE_ROW) THEN
    ASM_SIMP_TAC[CROSS_UNIV; WPDTERM_USUMMABLE; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[wpdterm] THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
   [`--Cx(&2)`; `\n. inv((z - mf_lat t (m,n)) pow 3)`] ZSUMS_CMUL)) THEN
  ONCE_REWRITE_TAC[GSYM ZSUMS_NEG_ARG] THEN
  MP_TAC(SPEC `z - Cx(real_of_int m) * t` LIP_3_ZSUMS) THEN
  ASM_SIMP_TAC[CSIN_PI_LATTICE] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ZSUMS_EQ) THEN
  REWRITE_TAC[mf_lat; int_neg_th; CX_NEG] THEN GEN_TAC THEN
  AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let WPD_ROW_PAIR = prove
 (`!t z k. abs(Im z) < Im t /\ ~(z IN lattice t) /\ 1 <= k
           ==> family_sum (:int) (\n. wpdterm t z (&k,n)) +
               family_sum (:int) (\n. wpdterm t z (--(&k),n)) =
               (Cx(&2) * Cx pi * ii) pow 3 *
               (qps 2 (Cx(&k) * t + z) - qps 2 (Cx(&k) * t - z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t IN upper_halfplane /\ Cx(&k) * t + z IN upper_halfplane /\
      Cx(&k) * t - z IN upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_SUB; IM_MUL_CX] THEN
    SUBGOAL_THEN `Im t <= &k * Im t` MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(csin(Cx pi * (Cx(&k) * t - z)) = Cx(&0))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`t:complex`; `z:complex`; `&k:int`] CSIN_PI_LATTICE) THEN
    ASM_REWRITE_TAC[int_of_num_th] THEN
    REWRITE_TAC[COMPLEX_RING `Cx pi * (z - k * t) = --(Cx pi * (k * t - z))`;
                CSIN_NEG; COMPLEX_NEG_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[WPD_ROW] THEN
  REWRITE_TAC[int_of_num_th; int_neg_th; CX_NEG] THEN
  SUBGOAL_THEN `z - Cx(&k) * t = --(Cx(&k) * t - z)` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  SUBGOAL_THEN `z - --Cx(&k) * t = Cx(&k) * t + z` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SIMP_TAC[LIP_3_NEG; LIP_3_QPS] THEN CONV_TAC COMPLEX_RING);;

let WPD_LAMBERT_SERIES = prove
 (`!t z. abs(Im z) < Im t /\ ~(z IN lattice t)
         ==> ((\k. qps 2 (Cx(&k) * t + z) - qps 2 (Cx(&k) * t - z))
              sums (wpd t z / (Cx(&2) * Cx pi * ii) pow 3 -
                    nome (&1) z * (Cx(&1) + nome (&1) z) /
                    (Cx(&1) - nome (&1) z) pow 3)) (from 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `wrow = \m. family_sum (:int) (\n. wpdterm t z (m,n))` THEN
  SUBGOAL_THEN `((zfold wrow) sums (wpd t z - wrow(&0))) (from 1)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`t:complex`; `z:complex`] WPD_ROWS) THEN
    ASM_REWRITE_TAC[zsums] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`zfold wrow`; `wpd t z`; `0`; `1`] SUMS_OFFSET) THEN
    ASM_REWRITE_TAC[ARITH; VSUM_SING_NUMSEG] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[VSUM_SING_NUMSEG; zfold];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(wrow:int->complex)(&0) =
    (Cx(&2) * Cx pi * ii) pow 3 *
    nome (&1) z * (Cx(&1) + nome (&1) z) / (Cx(&1) - nome (&1) z) pow 3`
  ASSUME_TAC THENL
   [EXPAND_TAC "wrow" THEN BETA_TAC THEN
    MP_TAC(SPECL [`t:complex`; `z:complex`; `&0:int`] WPD_ROW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO] THEN
    MP_TAC(SPECL [`t:complex`; `z:complex`; `&0:int`] CSIN_PI_LATTICE) THEN
    ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO] THEN
    SIMP_TAC[LIP_3_EXP] THEN DISCH_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `wpd t z / (Cx(&2) * Cx pi * ii) pow 3 -
    nome (&1) z * (Cx(&1) + nome (&1) z) / (Cx(&1) - nome (&1) z) pow 3 =
    inv((Cx(&2) * Cx pi * ii) pow 3) * (wpd t z - (wrow:int->complex)(&0))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC `\k. inv((Cx(&2) * Cx pi * ii) pow 3) * zfold wrow k` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN REWRITE_TAC[ETA_AX] THEN
    FIRST_ASSUM ACCEPT_TAC] THEN
  X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[zfold; LE_1] THEN EXPAND_TAC "wrow" THEN BETA_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`; `k:num`] WPD_ROW_PAIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let LAMBERT_POW_USUMMABLE_GEN = prove
 (`!e v q. norm q < &1 /\ norm q * norm v < &1
         ==> family_summable (from 1 CROSS from 1)
               (\x:num#num. v pow (SND x) * Cx(&(SND x)) pow e *
                            q pow (FST x * SND x))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `r = max (&1) (norm(v:complex))` THEN
  SUBGOAL_THEN `&1 <= r /\ norm(v:complex) <= r /\ r * norm(q:complex) < &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[real_max] THEN COND_CASES_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC USUMMABLE_NORM_LE THEN
  EXISTS_TAC `\x:num#num. Cx(&(SND x)) pow e *
                          Cx(r * norm(q:complex)) pow (FST x * SND x)` THEN
  EXISTS_TAC `&1:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LAMBERT_USUMMABLE THEN REWRITE_TAC[COMPLEX_NORM_CX] THEN
    MP_TAC(ISPEC `q:complex` NORM_POS_LE) THEN
    SUBGOAL_THEN `&0 <= r * norm(q:complex)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `j:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
              REAL_ABS_NUM; REAL_MUL_LID; REAL_ABS_MUL; REAL_ABS_NORM] THEN
  SUBGOAL_THEN `abs r = r` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_REFL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `norm(v:complex) pow j <= r pow (k * j)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(r:real) pow j` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_SIMP_TAC[NUM_LE_MULT_L]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  MP_TAC(SPECL [`norm(q:complex)`; `k * j:num`] REAL_POW_LE) THEN
  REWRITE_TAC[NORM_POS_LE] THEN
  MP_TAC(SPECL [`&j:real`; `e:num`] REAL_POW_LE) THEN
  REWRITE_TAC[REAL_POS] THEN
  SPEC_TAC(`norm(q:complex) pow (k * j)`,`Q:real`) THEN
  SPEC_TAC(`(&j:real) pow e`,`J:real`) THEN
  SPEC_TAC(`(r:real) pow (k * j)`,`R:real`) THEN
  SPEC_TAC(`norm(v:complex) pow j`,`V:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(R:real) * (J:real) * (Q:real)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL];
    REWRITE_TAC[REAL_MUL_AC; REAL_LE_REFL]]);;

let WPD_LAMBERT_USUMMABLE = prove
 (`!u q. norm q < &1 /\ norm q * norm u < &1 /\ norm q * norm(inv u) < &1
         ==> family_summable (from 1 CROSS from 1)
               (\x:num#num. (u pow (SND x) - inv u pow (SND x)) *
                            Cx(&(SND x)) pow 2 * q pow (FST x * SND x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:num#num. (u pow (SND x) - inv u pow (SND x)) *
                 Cx(&(SND x)) pow 2 * q pow (FST x * SND x)) =
    (\x. (\x:num#num. u pow (SND x) * Cx(&(SND x)) pow 2 *
                      q pow (FST x * SND x)) x +
         (\x. --Cx(&1) *
              (\x:num#num. inv u pow (SND x) * Cx(&(SND x)) pow 2 *
                           q pow (FST x * SND x)) x) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC USUMMABLE_ADD THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[LAMBERT_POW_USUMMABLE_GEN];
    MATCH_MP_TAC USUMMABLE_COMPLEX_LMUL THEN
    ASM_SIMP_TAC[LAMBERT_POW_USUMMABLE_GEN]]);;

let wpdqcoeff = new_definition
 `wpdqcoeff u n =
    vsum {d | d divides n} (\d. Cx(&d) pow 2 * (u pow d - inv u pow d))`;;

let WPDQCOEFF_DSIGGEN = prove
 (`!u n. wpdqcoeff u n = dsiggen (\m d. u pow d - inv u pow d) 2 n`,
  REWRITE_TAC[wpdqcoeff; dsiggen] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let WPD_QEXPANSION_TERM = prove
 (`!t z n. abs(Im z) < Im t /\ 1 <= n
           ==> ((\m. (nome (&1) z pow m - inv(nome (&1) z) pow m) *
                     Cx(&m) pow 2 * (nome (&1) t pow n) pow m) sums
                (qps 2 (Cx(&n) * t + z) - qps 2 (Cx(&n) * t - z))) (from 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Cx(&n) * t + z IN upper_halfplane /\
      Cx(&n) * t - z IN upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_SUB; IM_MUL_CX] THEN
    SUBGOAL_THEN `Im t <= &n * Im t` MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\m. Cx(&m) pow 2 * nome (&1) (Cx(&n) * t + z) pow m -
        Cx(&m) pow 2 * nome (&1) (Cx(&n) * t - z) pow m` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[complex_sub; NOME_ADD; QNOME_1_NEG; QNOME_1_CMUL_NUM] THEN
    REWRITE_TAC[GSYM complex_sub; COMPLEX_POW_MUL] THEN
    CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC SERIES_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC QPS_SUMS THEN ASM_REWRITE_TAC[]]);;

let WPD_QEXPANSION = prove
 (`!t z. abs(Im z) < Im t /\ ~(z IN lattice t)
         ==> ((\n. wpdqcoeff (nome (&1) z) n * nome (&1) t pow n) sums
              (wpd t z / (Cx(&2) * Cx pi * ii) pow 3 -
               nome (&1) z * (Cx(&1) + nome (&1) z) /
               (Cx(&1) - nome (&1) z) pow 3)) (from 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WP_QEXPANSION_NORMS) THEN
  MP_TAC(ISPECL
   [`\k:num j:num. nome (&1) z pow j - inv(nome (&1) z) pow j`;
    `2`; `nome (&1) t`] LAMBERT_SERIES_USUMMABLE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC WPD_LAMBERT_USUMMABLE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:complex`
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `L = wpd t z / (Cx(&2) * Cx pi * ii) pow 3 -
        nome (&1) z * (Cx(&1) + nome (&1) z) /
        (Cx(&1) - nome (&1) z) pow 3`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SERIES_UNIQUE THEN
    EXISTS_TAC `\k. qps 2 (Cx(&k) * t + z) - qps 2 (Cx(&k) * t - z)` THEN
    EXISTS_TAC `from 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUMS_EQ THEN
      EXISTS_TAC
       `\n. infsum (from 1)
              (\m. (nome (&1) z pow m - inv(nome (&1) z) pow m) *
                   Cx(&m) pow 2 * (nome (&1) t pow n) pow m)` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN
      DISCH_TAC THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
      MATCH_MP_TAC WPD_QEXPANSION_TERM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC WPD_LAMBERT_SERIES THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[WPDQCOEFF_DSIGGEN]]);;

(* ------------------------------------------------------------------------- *)
(* Tate's coordinates X = (2 pi i)^-2 wp - 1/12 and                          *)
(* Y = ((2 pi i)^-3 wp' - X)/2 and their q-expansions:                       *)
(* X = u/(1-u)^2 + sum_n sum_(d|n) d (u^d + u^-d - 2) q^n,                   *)
(* Y = u^2/(1-u)^3 + sum_n sum_(d|n) (d(d-1)/2 u^d - d(d+1)/2 u^-d + d) q^n  *)
(* (Silverman, Advanced Topics, V.1.1).                                      *)
(* ------------------------------------------------------------------------- *)

let tate_x = new_definition
 `tate_x t z = wp t z / (Cx(&2) * Cx pi * ii) pow 2 - Cx(&1) / Cx(&12)`;;

let tate_y = new_definition
 `tate_y t z =
    (wpd t z / (Cx(&2) * Cx pi * ii) pow 3 - tate_x t z) / Cx(&2)`;;

let tateycoeff = new_definition
 `tateycoeff u n =
    vsum {d | d divides n}
      (\d. Cx(&d) * (Cx(&d) - Cx(&1)) / Cx(&2) * u pow d -
           Cx(&d) * (Cx(&d) + Cx(&1)) / Cx(&2) * inv u pow d + Cx(&d))`;;

let TATEYCOEFF = prove
 (`!u n. 1 <= n
         ==> tateycoeff u n = (wpdqcoeff u n - wpqcoeff u n) / Cx(&2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {d | d divides n}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_DIVISORS THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tateycoeff; wpdqcoeff; wpqcoeff; complex_div] THEN
  ASM_SIMP_TAC[GSYM VSUM_SUB; GSYM VSUM_COMPLEX_RMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let TATE_X_QEXPANSION = prove
 (`!t z. abs(Im z) < Im t /\ ~(z IN lattice t)
         ==> ((\n. wpqcoeff (nome (&1) z) n * nome (&1) t pow n) sums
              (tate_x t z - nome (&1) z / (Cx(&1) - nome (&1) z) pow 2))
             (from 1)`,
  REWRITE_TAC[tate_x; WP_QEXPANSION]);;

let LATTICE_QNOME_NE_1 = prove
 (`!t z. ~(z IN lattice t) ==> ~(nome (&1) z = Cx(&1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`; `&0:int`] CSIN_PI_LATTICE) THEN
  ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO] THEN
  SUBGOAL_THEN `nome (&1) z = cexp(ii * (Cx pi * z)) pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[nome; COMPLEX_POW_2; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[csin; COMPLEX_MUL_LNEG; CEXP_NEG] THEN
  MP_TAC(SPEC `ii * (Cx pi * z)` CEXP_NZ) THEN
  SPEC_TAC(`cexp(ii * (Cx pi * z))`,`v:complex`) THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let TATE_Y_QEXPANSION = prove
 (`!t z. abs(Im z) < Im t /\ ~(z IN lattice t)
         ==> ((\n. tateycoeff (nome (&1) z) n * nome (&1) t pow n) sums
              (tate_y t z -
               nome (&1) z pow 2 / (Cx(&1) - nome (&1) z) pow 3))
             (from 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tate_y t z - nome (&1) z pow 2 / (Cx(&1) - nome (&1) z) pow 3 =
    inv(Cx(&2)) *
    ((wpd t z / (Cx(&2) * Cx pi * ii) pow 3 -
      nome (&1) z * (Cx(&1) + nome (&1) z) /
      (Cx(&1) - nome (&1) z) pow 3) -
     (tate_x t z - nome (&1) z / (Cx(&1) - nome (&1) z) pow 2))`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`t:complex`; `z:complex`] LATTICE_QNOME_NE_1) THEN
    ASM_REWRITE_TAC[tate_y] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\n. inv(Cx(&2)) *
        (wpdqcoeff (nome (&1) z) n * nome (&1) t pow n -
         wpqcoeff (nome (&1) z) n * nome (&1) t pow n)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TATEYCOEFF] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN MATCH_MP_TAC SERIES_SUB THEN
    ASM_SIMP_TAC[WPD_QEXPANSION; TATE_X_QEXPANSION]]);;

let TATE_XY_QEXPANSION_EQ = prove
 (`!t z. abs(Im z) < Im t /\ ~(z IN lattice t)
         ==> tate_x t z =
             nome (&1) z / (Cx(&1) - nome (&1) z) pow 2 +
             infsum (from 1)
               (\n. wpqcoeff (nome (&1) z) n * nome (&1) t pow n) /\
             tate_y t z =
             nome (&1) z pow 2 / (Cx(&1) - nome (&1) z) pow 3 +
             infsum (from 1)
               (\n. tateycoeff (nome (&1) z) n * nome (&1) t pow n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`] TATE_Y_QEXPANSION) THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`] TATE_X_QEXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o MATCH_MP INFSUM_UNIQUE)) THEN
  CONV_TAC COMPLEX_RING);;
the_interface := mf_wpdqexp_saved_interface;;
