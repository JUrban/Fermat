(* ========================================================================= *)
(* Periodization on the real line (stage (a) of the route to Poisson         *)
(* summation on the line by periodization). The decay class: f:real->complex *)
(* with norm(f y) <= C * inv((1 + abs y) pow 2) for all y.                   *)
(* LINE_SHIFT_DECAY_LE: for abs x <= 1/2 and an integer n, the weight        *)
(* inv((1 + abs(x + n)) pow 2) is at most 4 times inv((1 + abs n) pow 2).    *)
(* USUMMABLE_INT_DECAY2: the weights inv((1 + abs n) pow 2) are summable     *)
(* over the integers, in the sense of family_summable of Multivariate/       *)
(* family_sums.ml (fibres of n -> abs n and the zeta(2) comparison).         *)
(* LINE_PERIODIZATION_USUMMABLE: for f in the decay class the integer        *)
(* translates f(x + n) are summable over n, so that the periodization        *)
(* F(x) = family_sum (:int) (\n. f(x + n)) is defined (comparison with the   *)
(* weights, as 1 + abs n <= (1 + abs x) * (1 + abs(x + n))).                 *)
(* LINE_PERIODIZATION_CONTINUOUS: if f is also continuous then so is F (the  *)
(* tail of the weights off a finite set bounds the tails of the translates   *)
(* uniformly for abs(y - x) <= 1).                                           *)
(* LINE_PERIODIZATION_PERIODIC: F(x + 1) = F(x), by reindexing n -> n + 1.   *)
(* 100/fourier.ml (for the Fourier-series stage of the route) is loaded      *)
(* under real priority inside the saved-interface wrapper.                   *)
(* PERIODIC_FEJER_CESARO_ZERO_REAL, PERIODIC_FEJER_CESARO_ZERO: for g        *)
(* continuous and 1-periodic, the Cesaro means of the symmetric partial sums *)
(* of its Fourier series at 0 (Fejer means) tend to g(0); a real form        *)
(* (cosine sums) and a complex form (the coefficients are integrals over     *)
(* [-1/2,1/2], the symmetric sums are taken through zfold).                  *)
(* LINE_PERIODIZATION_FOURIER_COEFF: for f continuous in the decay class the *)
(* k-th Fourier coefficient of F over [-1/2,1/2] is the Fourier transform    *)
(* of f at k: the sums over abs n <= N integrate to the integral over        *)
(* [-(N + 1/2),N + 1/2]; dominated convergence on both sides.                *)
(* POISSON_SUMMATION_LINE: if moreover the values of the Fourier transform   *)
(* of f at the integers are summable, then so are the values f(n), and the   *)
(* two sums agree (Fejer at 0 for F, Cesaro means of a convergent sequence). *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 9 theorems of this file are kept.    *)

needs "Multivariate/gamma.ml";;
needs "Multivariate/lpspaces.ml";;
needs "FLT/mf_analysis.ml";;
let linepoisson_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
needs "100/fourier.ml";;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Integer weights and their shifts.                                         *)
(* ------------------------------------------------------------------------- *)

let USUMMABLE_INT_DECAY2 = prove
 (`family_summable (:int) (\n. Cx(inv((&1 + abs(real_of_int n)) pow 2)))`,
  SUBGOAL_THEN `!i:num. &0 <= inv((&1 + &i) pow 2):real` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LE THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `real_summable (from 0) (\i. inv((&1 + &i) pow 2):real)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC `\k:num. inv(&k pow 2):real` THEN
    SIMP_TAC[REAL_SUMMABLE_ZETA_INTEGER; LE_REFL] THEN
    EXISTS_TAC `1` THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_FROM; GE] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= y ==> abs x <= (y:real)`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN
      ASM_SIMP_TAC[REAL_OF_NUM_LT; ARITH_RULE `1 <= k ==> 0 < k`];
      MATCH_MP_TAC REAL_POW_LE2 THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `\n:int. num_of_int(abs n)` FAMILY_SUMMABLE_PARTITION)
  THEN
  MAP_EVERY EXISTS_TAC
   [`(:num)`; `\i:num. &2 * inv((&1 + &i) pow 2):real`;
    `&2 * real_infsum (from 0) (\i. inv((&1 + &i) pow 2):real)`] THEN
  REWRITE_TAC[IN_UNIV; SUBSET_UNIV] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `t:int->bool`] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIV] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&(CARD(t:int->bool)) * inv((&1 + &i) pow 2):real` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_BOUND THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:int` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:int`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `&(num_of_int(abs x)):real = abs(real_of_int x)`
      SUBST1_TAC THENL
       [ONCE_REWRITE_TAC[GSYM int_of_num_th] THEN
        SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; int_abs_th];
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> abs x <= (x:real)`) THEN
      REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LE THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD {&i:int,--(&i)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET THEN
        REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; SUBSET; IN_INSERT;
                    NOT_IN_EMPTY] THEN
        X_GEN_TAC `x:int` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:int`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC;
        SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
        COND_CASES_TAC THEN ARITH_TAC]];
    X_GEN_TAC `J:num->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_POS] THEN
    FIRST_ASSUM(MP_TAC o
      MATCH_MP (ISPEC `\x:num. x` UPPER_BOUND_FINITE_SET)) THEN
    REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum(0..N) (\i. inv((&1 + &i) pow 2):real)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; LE_0];
      MP_TAC(ISPECL [`\i. inv((&1 + &i) pow 2):real`; `from 0`; `N:num`]
        REAL_PARTIAL_SUMS_LE_INFSUM) THEN
      ASM_REWRITE_TAC[FROM_INTER_NUMSEG]]]);;

(* ------------------------------------------------------------------------- *)
(* The periodization of a function of the decay class.                       *)
(* ------------------------------------------------------------------------- *)

let LINE_PERIODIZATION_USUMMABLE = prove
 (`!f:real->complex C.
     (!y. norm(f y) <= C * inv((&1 + abs y) pow 2))
     ==> !x. family_summable (:int) (\n. f(x + real_of_int n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (C:real)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0:real`) THEN
    REWRITE_TAC[REAL_ABS_0; REAL_ADD_RID; REAL_POW_ONE; REAL_INV_1;
                REAL_MUL_RID] THEN
    MESON_TAC[NORM_POS_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  MP_TAC USUMMABLE_INT_DECAY2 THEN
  REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; SUBSET_UNIV] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  EXISTS_TAC `(C:real) * (&1 + abs x) pow 2 * B` THEN
  X_GEN_TAC `t:int->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum t (\n:int. C * (&1 + abs x) pow 2 *
                   norm(Cx(inv((&1 + abs(real_of_int n)) pow 2))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:int` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `C * inv((&1 + abs(x + real_of_int n)) pow 2)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
    SUBGOAL_THEN
     `!a b c:real. &1 <= a /\ &1 <= b /\ &1 <= c /\ c <= a * b
                   ==> inv(b pow 2) <= a pow 2 * abs(inv(c pow 2))`
    MATCH_MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `inv(b pow 2) = a pow 2 * inv((a * b) pow 2):real`
      SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`&1 <= (a:real)`; `&1 <= (b:real)`] THEN
        CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      SIMP_TAC[REAL_POW_LE; REAL_ARITH `&1 <= a ==> &0 <= (a:real)`;
               ASSUME `&1 <= (a:real)`] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y /\ &0 <= y ==> x <= abs(y:real)`) THEN
      REWRITE_TAC[REAL_LE_INV_EQ] THEN
      CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_POW_LE THEN
                      ASM_REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
      REWRITE_TAC[REAL_ARITH `&1 <= &1 + abs(y:real)`] THEN
      MATCH_MP_TAC(REAL_ARITH
       `!p q r:real. &0 <= p * q /\ r <= p + q
                     ==> &1 + r <= (&1 + p) * (&1 + q)`) THEN
      SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS] THEN REAL_ARITH_TAC];
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_ARITH `&0 <= &1 + abs(x:real)`]]);;

(* ------------------------------------------------------------------------- *)
(* Fejer means of a continuous 1-periodic function at 0.                     *)
(* ------------------------------------------------------------------------- *)

let PERIODIC_FEJER_CESARO_ZERO_REAL = prove
 (`!g:real->real.
     g real_continuous_on (:real) /\ (!x:real. g(x + &1) = g x)
     ==> ((\n:num. inv(&n + &1) *
                   sum(0..n) (\m:num. sum(0..m)
                     (\j:num. if j = 0
                          then real_integral
                                 (real_interval[--(&1 / &2),&1 / &2]) g
                          else &2 * real_integral
                                 (real_interval[--(&1 / &2),&1 / &2])
                                 (\x:real. g x * cos(&2 * pi * &j * x)))))
          ---> g(&0)) sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &2 * pi` ASSUME_TAC THENL
   [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:real->real. h real_continuous_on (:real)
       ==> ((\u:real. h(u / (&2 * pi))) has_real_integral
            ((&2 * pi) *
             real_integral (real_interval[--(&1 / &2),&1 / &2]) h))
           (real_interval[--pi,pi])`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real->real`;
      `real_integral (real_interval[--(&1 / &2),&1 / &2]) (h:real->real)`;
      `--(&1 / &2)`; `&1 / &2`; `inv(&2 * pi)`] HAS_REAL_INTEGRAL_STRETCH) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_INV_EQ_0; REAL_LT_IMP_NZ] THEN
      MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      ASM_MESON_TAC[REAL_CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_INV_INV; IMAGE_STRETCH_REAL_INTERVAL;
                 REAL_INTERVAL_EQ_EMPTY; REAL_LT_IMP_LE;
                 REAL_ARITH `~(&1 / &2 < --(&1 / &2))`] THEN
    MATCH_MP_TAC(MESON[]
     `!f g:real->real y1 y2 s1 s2.
        f = g /\ y1 = y2 /\ s1 = s2
        ==> (f has_real_integral y1) s1 ==> (g has_real_integral y2) s2`) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real` THEN
      AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < x:real ==> abs x = x`;
                   REAL_INV_INV];
      AP_TERM_TAC THEN REWRITE_TAC[CONS_11; PAIR_EQ] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:num c:real h:real->real.
       h real_continuous_on (:real) /\
       (!u:real. trigonometric_set k u * g(u / (&2 * pi)) =
                 c * h(u / (&2 * pi)))
       ==> fourier_coefficient (\u:real. g(u / (&2 * pi))) k =
           c * (&2 * pi) *
           real_integral (real_interval[--(&1 / &2),&1 / &2]) h`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[fourier_coefficient; orthonormal_coefficient; l2product] THEN
    MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL(ISPECL [`\u:real. (g:real->real)(u / (&2 * pi))`; `&0:real`]
    FOURIER_FEJER_CESARO_SUMMABLE_SIMPLE)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`\u:real. u / (&2 * pi)`; `g:real->real`; `(:real)`]
        REAL_CONTINUOUS_ON_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[real_div] THEN
        SIMP_TAC[REAL_CONTINUOUS_ON_RMUL; REAL_CONTINUOUS_ON_ID];
        ASM_MESON_TAC[REAL_CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
      X_GEN_TAC `x:real` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x + &2 * pi) / (&2 * pi) = x / (&2 * pi) + &1`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < &2 * pi` THEN CONV_TAC REAL_FIELD;
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP REAL_SEQ_OFFSET) THEN
  REWRITE_TAC[real_div; REAL_MUL_LZERO] THEN
  MATCH_MP_TAC(MESON[]
   `!a b:num->real l net. a = b ==> (a ---> l) net ==> (b ---> l) net`) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[ADD_SUB; GSYM REAL_OF_NUM_ADD; real_div] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  X_GEN_TAC `m:num` THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[] THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; SUM_SING_NUMSEG] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`0`; `inv(sqrt(&2 * pi))`; `g:real->real`]) THEN
    ASM_REWRITE_TAC[trigonometric_set; REAL_MUL_LZERO; COS_0; real_div;
                    REAL_MUL_LID] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPEC `&2 * pi` SQRT_POW_2) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `&0 < sqrt(&2 * pi)` MP_TAC THENL
     [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `2 * SUC m = SUC(SUC(2 * m))`] THEN
  ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; NOT_SUC] THEN
  REWRITE_TAC[ARITH_RULE `SUC(2 * m) = 2 * m + 1 /\
                          SUC(SUC(2 * m)) = 2 * m + 2`] THEN
  REWRITE_TAC[trigonometric_set; REAL_MUL_RZERO; SIN_0; COS_0;
              real_div; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_RID] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`2 * m + 2`; `inv(sqrt pi)`;
    `\x:real. (g:real->real) x * cos(&2 * pi * &(SUC m) * x)`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`\x:real. &2 * pi * &(SUC m) * x`; `cos`; `(:real)`]
        REAL_CONTINUOUS_ON_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      SIMP_TAC[REAL_CONTINUOUS_ON_LMUL; REAL_CONTINUOUS_ON_ID;
               REAL_CONTINUOUS_ON_COS];
      X_GEN_TAC `u:real` THEN
      REWRITE_TAC[trigonometric_set; real_div; ADD1] THEN
      SUBGOAL_THEN `&2 * pi * &(m + 1) * u * inv(&2 * pi) = &(m + 1) * u`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < &2 * pi` THEN CONV_TAC REAL_FIELD;
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC `pi` SQRT_POW_2) THEN
  MP_TAC PI_POS THEN SIMP_TAC[REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `&0 < sqrt pi` MP_TAC THENL
   [SIMP_TAC[SQRT_POS_LT; PI_POS]; ALL_TAC] THEN
  REWRITE_TAC[ADD1] THEN CONV_TAC REAL_FIELD);;

let PERIODIC_FEJER_CESARO_ZERO =
  let A2H_CONTINUITY = prove
   (`(!q:real->complex s.
        (!x:real. (q --> q x) (atreal x))
        ==> (\x:real^1. q(drop x)) continuous_on s) /\
     (!r:real s.
        (\x:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(drop x * r))))
        continuous_on s) /\
     (!a:real s.
        (\x:real^1. Cx(cos(&2 * pi * a * drop x))) continuous_on s)`,
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
     [DISCH_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN REWRITE_TAC[CONTINUOUS_AT] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `drop(y:real^1)`) THEN
      REWRITE_TAC[LIM_ATREAL_AT; LIFT_DROP; o_DEF];
      REWRITE_TAC[CX_MUL] THEN
      MP_TAC(ISPECL [`\x:real^1. --((Cx(&2) * Cx pi) * ii * Cx(drop x) * Cx r)`;
                     `cexp`; `s:real^1->bool`] CONTINUOUS_ON_COMPOSE) THEN
      REWRITE_TAC[o_DEF; CONTINUOUS_ON_CEXP] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_ON_NEG THEN
      REPEAT(MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL) THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_RMUL THEN
      MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID];
      REWRITE_TAC[CX_COS; CX_MUL] THEN
      MP_TAC(ISPECL [`\x:real^1. Cx(&2) * Cx pi * Cx a * Cx(drop x)`;
                     `ccos`; `s:real^1->bool`] CONTINUOUS_ON_COMPOSE) THEN
      REWRITE_TAC[o_DEF; CONTINUOUS_ON_CCOS] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT(MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL) THEN
      MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID]]) in
  let A2H_ZFOLD_COEFF = prove
   (`!g:real->complex a b j.
       (!x:real. (g --> g x) (atreal x))
       ==> zfold (\k:int. integral (interval[lift a,lift b])
                    (\x:real^1. g(drop x) *
                       cexp(--(Cx(&2 * pi) * ii *
                               Cx(drop x * real_of_int k))))) j =
           if j = 0
           then integral (interval[lift a,lift b]) (\x:real^1. g(drop x))
           else Cx(&2) *
                integral (interval[lift a,lift b])
                  (\x:real^1. g(drop x) * Cx(cos(&2 * pi * &j * drop x)))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[zfold] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[int_of_num_th; REAL_MUL_RZERO; COMPLEX_MUL_RZERO;
                  COMPLEX_NEG_0; CEXP_0; COMPLEX_MUL_RID];
      ALL_TAC] THEN
    REWRITE_TAC[int_of_num_th; int_neg_th] THEN
    SUBGOAL_THEN
     `!y:real c:real.
        cexp(--(Cx(&2 * pi) * ii * Cx(y * c))) +
        cexp(--(Cx(&2 * pi) * ii * Cx(y * --c))) =
        Cx(&2) * Cx(cos(&2 * pi * c * y))`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      SUBGOAL_THEN
       `--(Cx(&2 * pi) * ii * Cx(y * c)) = ii * --Cx(&2 * pi * c * y) /\
        --(Cx(&2 * pi) * ii * Cx(y * --c)) = ii * Cx(&2 * pi * c * y)`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[CX_MUL; CX_NEG] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      REWRITE_TAC[CEXP_EULER; CCOS_NEG; CSIN_NEG; CX_COS] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) INTEGRAL_ADD o lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_SIMP_TAC[A2H_CONTINUITY];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    W(MP_TAC o PART_MATCH (rand o rand) INTEGRAL_COMPLEX_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_SIMP_TAC[A2H_CONTINUITY];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^1` THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_ADD_LDISTRIB] THEN CONV_TAC COMPLEX_RING) in
  let A2H_RE_IM_LIM = prove
   (`(!net:(real)net g:real->complex l.
        (g --> l) net
        ==> ((\x. Re(g x)) ---> Re l) net /\ ((\x. Im(g x)) ---> Im l) net) /\
     (!g:real->complex.
        (!x:real. (g --> g x) (atreal x))
        ==> (\x. Re(g x)) real_continuous_on (:real) /\
            (\x. Im(g x)) real_continuous_on (:real))`,
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[tendsto; tendsto_real] THEN
      DISCH_TAC THEN CONJ_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      X_GEN_TAC `x:real` THEN REWRITE_TAC[dist; GSYM RE_SUB; GSYM IM_SUB] THEN
      MESON_TAC[COMPLEX_NORM_GE_RE_IM; REAL_LET_TRANS];
      DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
      SIMP_TAC[REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT; REAL_OPEN_UNIV;
               IN_UNIV; REAL_CONTINUOUS_ATREAL] THEN
      ASM_MESON_TAC[]]) in
  let A2H_RE_IM_INTEGRAL = prove
   (`!f:real^1->complex a b.
       f continuous_on interval[lift a,lift b]
       ==> Re(integral (interval[lift a,lift b]) f) =
           real_integral (real_interval[a,b]) (\x. Re(f(lift x))) /\
           Im(integral (interval[lift a,lift b]) f) =
           real_integral (real_interval[a,b]) (\x. Im(f(lift x)))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRABLE_INTEGRAL o
      MATCH_MP INTEGRABLE_CONTINUOUS) THEN
    CONJ_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    REWRITE_TAC[HAS_REAL_INTEGRAL; o_DEF; LIFT_DROP] THENL
     [MP_TAC(ISPECL [`f:real^1->complex`;
        `integral (interval[lift a,lift b]) (f:real^1->complex)`;
        `interval[lift a,lift(b:real)]`; `\z:complex. lift(Re z)`]
        HAS_INTEGRAL_LINEAR);
      MP_TAC(ISPECL [`f:real^1->complex`;
        `integral (interval[lift a,lift b]) (f:real^1->complex)`;
        `interval[lift a,lift(b:real)]`; `\z:complex. lift(Im z)`]
        HAS_INTEGRAL_LINEAR)] THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[linear; RE_ADD; RE_CMUL; IM_ADD; IM_CMUL; LIFT_ADD;
                LIFT_CMUL]) in
  prove
   (`!g:real->complex.
       (!x:real. (g --> g x) (atreal x)) /\ (!x:real. g(x + &1) = g x)
       ==> ((\n:num. inv(&n + &1) %
                     vsum(0..n) (\m:num. vsum(0..m)
                       (zfold (\k:int.
                          integral (interval[lift(--(&1 / &2)),lift(&1 / &2)])
                            (\x:real^1. g(drop x) *
                               cexp(--(Cx(&2 * pi) * ii *
                                       Cx(drop x * real_of_int k))))))))
            --> g(&0)) sequentially`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!s:num->complex l.
        ((\n. Re(s n)) ---> Re l) sequentially /\
        ((\n. Im(s n)) ---> Im l) sequentially
        ==> (s --> l) sequentially`
    MATCH_MP_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[REALLIM_COMPLEX; o_DEF] THEN
      DISCH_THEN(fun th -> MP_TAC(MATCH_MP LIM_ADD (CONJ (CONJUNCT1 th)
        (MATCH_MP (INST [`ii`,`c:complex`] (SPEC_ALL LIM_COMPLEX_LMUL))
                  (CONJUNCT2 th))))) THEN
      REWRITE_TAC[GSYM COMPLEX_EXPAND; ETA_AX];
      ALL_TAC] THEN
    REWRITE_TAC[RE_CMUL; IM_CMUL] THEN
    SIMP_TAC[RE_VSUM; IM_VSUM; FINITE_NUMSEG] THEN
    ASM_SIMP_TAC[A2H_ZFOLD_COEFF] THEN
    REWRITE_TAC[COND_RAND; RE_MUL_CX; IM_MUL_CX] THEN
    ASM_SIMP_TAC[A2H_RE_IM_INTEGRAL; CONTINUOUS_ON_COMPLEX_MUL;
                 A2H_CONTINUITY] THEN
    REWRITE_TAC[LIFT_DROP; RE_MUL_CX; IM_MUL_CX] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPEC `\x:real. Re((g:real->complex) x)`
        PERIODIC_FEJER_CESARO_ZERO_REAL);
      MP_TAC(ISPEC `\x:real. Im((g:real->complex) x)`
        PERIODIC_FEJER_CESARO_ZERO_REAL)] THEN
    ASM_SIMP_TAC[A2H_RE_IM_LIM]);;

(* ------------------------------------------------------------------------- *)
(* Fourier coefficients of the periodization; Poisson summation.             *)
(* ------------------------------------------------------------------------- *)

the_interface := linepoisson_saved_interface;;
