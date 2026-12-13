(* ========================================================================= *)
(* The Jacobi theta function of two variables, its functional equation and   *)
(* the Jacobi triple product.                                                *)
(*                                                                           *)
(*   jacobi_theta2 z t = the sum over all integers n of                      *)
(*                       exp(2 pi i n z + pi i n^2 t)                        *)
(*                                                                           *)
(* , the sum of a family over (:int) in the sense of                         *)
(* Multivariate/family_sums.ml, as jacobi_theta of Modular/theta.ml is.      *)
(*                                                                           *)
(* Main theorems:                                                            *)
(*   FAMILY_SUMS_JACOBI_THETA2   the family has the sum jacobi_theta2 z t    *)
(*                               when Im t > 0                               *)
(*   HOLOMORPHIC_ON_JACOBI_THETA2_COMPOSE                                    *)
(*                               w |-> jacobi_theta2 (f w) (g w) is          *)
(*                               holomorphic for holomorphic f, g with       *)
(*                               Im(g w) > 0                                 *)
(*   JACOBI_THETA2_NEG, JACOBI_THETA2_ADD_1, JACOBI_THETA2_ADD_TAU,          *)
(*   JACOBI_THETA2_ADD_INT_TAU   evenness and the quasi-periods 1 and t      *)
(*   JACOBI_THETA2_FUNCTIONAL_EQUATION, JACOBI_THETA2_INVERSION              *)
(*                               the transformation under t |-> -1/t: from   *)
(*                               THETA_INVERSION_EVEN (Multivariate/         *)
(*                               poisson_summation.ml) for real z and t on   *)
(*                               the imaginary axis, by analytic             *)
(*                               continuation in z and then in t             *)
(*   GAUSS_BINOMIAL_THEOREM      the q-binomial theorem (q_pochhammer,       *)
(*                               gauss_binomial with GAUSS_BINOMIAL_PASCAL)  *)
(*   JACOBI_TRIPLE_PRODUCT       the partial products over 0..m of the       *)
(*                               triple product tend to jacobi_theta2 z t:   *)
(*                               the finite form JACOBI_TRIPLE_FINITE from   *)
(*                               the q-binomial theorem, then dominated      *)
(*                               convergence over the integers               *)
(*   JACOBI_THETA2_EQ_TPROD      the same with lim sequentially (the         *)
(*                               infinite product is the limit of the        *)
(*                               products over 0..m)                         *)
(*                                                                           *)
(* Loading: the order of the needs lines and the calls of prioritize         *)
(* between them are chosen so that in a fresh load every file is read under  *)
(* the order of the numeral priorities that a fresh load of the first of     *)
(* these lines that reads it gives it. type_invention_error is off for the   *)
(* needs lines and on for the text, which is read with the complex numbers   *)
(* first; the interface and the flag are restored at the end.                *)
(* ========================================================================= *)
(* Pruned for this repository: 49 of the 51 theorems of this file are kept.  *)

let mg_theta2_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Multivariate/poisson_summation.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "Multivariate/qseries.ml";;
type_invention_error := true;;

let mg_theta2_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The definition, the norm of a term and a summable majorant.               *)
(* ------------------------------------------------------------------------- *)

let jacobi_theta2 = new_definition
 `jacobi_theta2 z t =
    family_sum (:int)
      (\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z +
                Cx pi * ii * Cx(real_of_int n) pow 2 * t))`;;

let NORM_JACOBI_THETA2_TERM = prove
 (`!n z t. norm(cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z +
                     Cx pi * ii * Cx(real_of_int n) pow 2 * t)) =
           exp(--(&2 * pi * real_of_int n * Im z +
                  pi * real_of_int n pow 2 * Im t))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NORM_CEXP; RE_ADD; GSYM CX_POW; RE_MUL_CX; RE_MUL_II;
              IM_MUL_CX] THEN
  AP_TERM_TAC THEN CONV_TAC REAL_RING);;

let FAMILY_SUMMABLE_GAUSSIAN_MAJORANT = prove
 (`!Bv c. &0 < c
         ==> family_summable (:int)
               (\n. lift(exp(&2 * pi * Bv * abs(real_of_int n) -
                             pi * c * real_of_int n pow 2)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ISPECL [`f:int->real^1`; `0`; `0`] FAMILY_SUMMABLE_INT] THEN
  REWRITE_TAC[NORM_LIFT; REAL_ABS_EXP; int_neg_th; int_of_num_th;
              REAL_ABS_NEG; REAL_ABS_NUM; REAL_POW_NEG; ARITH] THEN
  SUBGOAL_THEN
   `real_summable (from 0) (\k. exp(&2 * pi * Bv * &k - pi * c * &k pow 2))`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[REAL_SUMMABLE; o_DEF] THEN SIMP_TAC[]] THEN
  MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\k. exp(-- &1) pow k` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_SUMMABLE_GP THEN REWRITE_TAC[REAL_ABS_EXP] THEN
    MP_TAC(SPECL [`-- &1`; `&0`] REAL_EXP_MONO_LT) THEN
    REWRITE_TAC[REAL_EXP_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < pi * c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; PI_POS]; ALL_TAC] THEN
  MP_TAC(SPEC `(&2 * pi * Bv + &1) / (pi * c)` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[GE; IN_FROM] THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_EXP; GSYM REAL_EXP_N; REAL_EXP_MONO_LE] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= n * ((pi * c) * n - (&2 * pi * Bv + &1))
    ==> &2 * pi * Bv * n - pi * c * n pow 2 <= n * -- &1`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS; REAL_SUB_LE] THEN
  TRANS_TAC REAL_LE_TRANS `&N * (pi * c)` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LE; REAL_LT_IMP_LE]);;

let JACOBI_THETA2_TERM_BOUND = prove
 (`!n z t Bv c.
        abs(Im z) <= Bv /\ c <= Im t
        ==> norm(cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z +
                      Cx pi * ii * Cx(real_of_int n) pow 2 * t)) <=
            exp(&2 * pi * Bv * abs(real_of_int n) -
                pi * c * real_of_int n pow 2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[NORM_JACOBI_THETA2_TERM; REAL_EXP_MONO_LE] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= pi * (&2 * (b0 + a) + (r - p))
    ==> --(&2 * pi * a + pi * r) <= &2 * pi * b0 - pi * p`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[PI_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `abs(a) <= b0 ==> &0 <= &2 * (b0 + a)`) THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    REWRITE_TAC[REAL_ARITH `(x:real) * t - c * x = x * (t - c)`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC]);;

let FAMILY_SUMMABLE_JACOBI_THETA2 = prove
 (`!z t. &0 < Im t
         ==> family_summable (:int)
              (\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z +
                        Cx pi * ii * Cx(real_of_int n) pow 2 * t))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\n. exp(&2 * pi * abs(Im z) * abs(real_of_int n) -
                      pi * Im t * real_of_int n pow 2)` THEN
  ASM_SIMP_TAC[FAMILY_SUMMABLE_GAUSSIAN_MAJORANT] THEN
  X_GEN_TAC `n:int` THEN DISCH_TAC THEN
  MATCH_MP_TAC JACOBI_THETA2_TERM_BOUND THEN REWRITE_TAC[REAL_LE_REFL]);;

let FAMILY_SUMS_JACOBI_THETA2 = prove
 (`!z t. &0 < Im t
         ==> ((\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z +
                        Cx pi * ii * Cx(real_of_int n) pow 2 * t))
              family_sums jacobi_theta2 z t) (:int)`,
  REWRITE_TAC[jacobi_theta2; FAMILY_SUMS_FAMILY_SUM] THEN
  REWRITE_TAC[FAMILY_SUMMABLE_JACOBI_THETA2]);;

let HOLOMORPHIC_ON_CEXP_COMPOSE = prove
 (`!f s. f holomorphic_on s ==> (\w. cexp(f w)) holomorphic_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. cexp((f:complex->complex) w)) = cexp o f`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_CEXP]);;

(* Holomorphy of expressions built from constants, the variable, +, -, *,   *)
(* negation, powers and cexp (and functions known to be holomorphic).        *)

let HOLOMORPHIC_ARITH_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC HOLOMORPHIC_ON_CONST;
    MATCH_ACCEPT_TAC HOLOMORPHIC_ON_ID;
    MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC;
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC;
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC;
    MATCH_MP_TAC HOLOMORPHIC_ON_NEG;
    MATCH_MP_TAC HOLOMORPHIC_ON_POW;
    MATCH_MP_TAC HOLOMORPHIC_ON_CEXP_COMPOSE]) THEN
  ASM_REWRITE_TAC[ETA_AX];;

(* ------------------------------------------------------------------------- *)
(* Holomorphy along holomorphic curves (w |-> (f w, g w)) with Im(g w) > 0:  *)
(* the symmetric partial sums converge uniformly near each point.            *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_ON_JACOBI_THETA2_COMPOSE = prove
 (`!f gf s. open s /\ f holomorphic_on s /\ gf holomorphic_on s /\
           (!w. w IN s ==> &0 < Im(gf w))
           ==> (\w. jacobi_theta2 (f w) (gf w)) holomorphic_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_UNIFORM_SEQUENCE THEN
  EXISTS_TAC
   `\k w. vsum {n:int | -- &k <= n /\ n <= &k}
            (\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) *
                      (f:complex->complex) w +
                      Cx pi * ii * Cx(real_of_int n) pow 2 *
                      (gf:complex->complex) w))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
    REWRITE_TAC[FINITE_INT_SEG] THEN X_GEN_TAC `n:int` THEN DISCH_TAC THEN
    HOLOMORPHIC_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) continuous (at x) /\
                (gf:complex->complex) continuous (at x)`
  MP_TAC THENL
   [ASM_MESON_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT;
                  HOLOMORPHIC_ON_IMP_CONTINUOUS_ON];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `&1`)
   (MP_TAC o SPEC `Im((gf:complex->complex) x) / &2`)) THEN
  ASM_SIMP_TAC[REAL_LT_01; REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `dg:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `df:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:complex` o
    GEN_REWRITE_RULE I [OPEN_CONTAINS_CBALL]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d0 (min (df / &2) (dg / &2))` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; REAL_HALF] THEN CONJ_TAC THENL
   [TRANS_TAC SUBSET_TRANS `cball(x:complex,d0)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_CBALL THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`(:int)`;
    `\w n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) *
                (f:complex->complex) w +
                Cx pi * ii * Cx(real_of_int n) pow 2 * gf w)`;
    `\n. exp(&2 * pi * (norm((f:complex->complex) x) + &1) *
             abs(real_of_int n) -
             pi * (Im((gf:complex->complex) x) / &2) *
             real_of_int n pow 2)`;
    `e:real`] FAMILY_SUM_COMPARISON_UNIFORM) THEN
  ASM_SIMP_TAC[FAMILY_SUMMABLE_GAUSSIAN_MAJORANT; REAL_HALF] THEN
  REWRITE_TAC[SUBSET_UNIV; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\n:int. num_of_int(abs n)`; `t:int->bool`]
    UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `Kv:num`) THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `Kv:num` THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN X_GEN_TAC `w:complex` THEN
  REWRITE_TAC[IN_CBALL] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM dist; jacobi_theta2] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`w:complex`; `{n:int | -- &k <= n /\ n <= &k}`]) THEN
  REWRITE_TAC[FINITE_INT_SEG] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `dist(w:complex,x) < df /\ dist(w,x) < dg`
  STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:int` THEN MATCH_MP_TAC JACOBI_THETA2_TERM_BOUND THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `(f:complex->complex) w` COMPLEX_NORM_GE_RE_IM) THEN
      SUBGOAL_THEN `dist((f:complex->complex) w,f x) < &1` MP_TAC THENL
       [ASM_SIMP_TAC[]; CONV_TAC NORM_ARITH];
      MP_TAC(SPEC `(gf:complex->complex) w - gf x` COMPLEX_NORM_GE_RE_IM) THEN
      SUBGOAL_THEN `dist((gf:complex->complex) w,gf x) <
                    Im((gf:complex->complex) x) / &2` MP_TAC THENL
       [ASM_SIMP_TAC[]; REWRITE_TAC[dist; IM_SUB] THEN REAL_ARITH_TAC]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `n:int` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:int`) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    UNDISCH_TAC `Kv:num <= k` THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Reindexing the family: the function is even and has period 1 in z, and    *)
(* a shift of z by t gives the factor exp(-pi i (t + 2 z)).                  *)
(* ------------------------------------------------------------------------- *)

let JACOBI_THETA2_NEG = prove
 (`!z t. jacobi_theta2 (--z) t = jacobi_theta2 z t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jacobi_theta2] THEN
  MP_TAC(ISPECL
   [`\n:int. --n`; `(:int)`;
    `\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z +
              Cx pi * ii * Cx(real_of_int n) pow 2 * t)`]
   FAMILY_SUM_BIJECTION) THEN
  REWRITE_TAC[IN_UNIV; o_DEF] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:int` THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    CONJ_TAC THENL [EXISTS_TAC `--y:int` THEN INT_ARITH_TAC; INT_ARITH_TAC];
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; int_neg_th; CX_NEG] THEN GEN_TAC THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING]);;

let JACOBI_THETA2_ADD_TAU = prove
 (`!z t. &0 < Im t
         ==> jacobi_theta2 (z + t) t =
             cexp(--(Cx pi * ii * (t + Cx(&2) * z))) * jacobi_theta2 z t`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [jacobi_theta2] THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MP_TAC(SPECL [`z:complex`; `t:complex`] FAMILY_SUMS_JACOBI_THETA2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\n:int. n + &1`; `(:int)`;
    `\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z +
              Cx pi * ii * Cx(real_of_int n) pow 2 * t)`;
    `jacobi_theta2 z t`] FAMILY_SUMS_BIJECTION) THEN
  REWRITE_TAC[IN_UNIV; o_DEF] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:int` THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    CONJ_TAC THENL [EXISTS_TAC `y - &1:int` THEN INT_ARITH_TAC;
                    INT_ARITH_TAC];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  DISCH_THEN(MP_TAC o
    SPEC `cexp(--(Cx pi * ii * (t + Cx(&2) * z)))` o
    MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  REWRITE_TAC[IN_UNIV] THEN X_GEN_TAC `n:int` THEN
  REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_add_th; int_of_num_th; CX_ADD] THEN
  CONV_TAC COMPLEX_RING);;

let JACOBI_THETA2_ADD_INT_TAU = prove
 (`!z t j. &0 < Im t
           ==> jacobi_theta2 (z + Cx(real_of_int j) * t) t =
               cexp(--(Cx pi * ii * (Cx(real_of_int j) pow 2 * t +
                                     Cx(&2) * Cx(real_of_int j) * z))) *
               jacobi_theta2 z t`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [jacobi_theta2] THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MP_TAC(SPECL [`z:complex`; `t:complex`] FAMILY_SUMS_JACOBI_THETA2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\n:int. n + j`; `(:int)`;
    `\n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * z +
              Cx pi * ii * Cx(real_of_int n) pow 2 * t)`;
    `jacobi_theta2 z t`] FAMILY_SUMS_BIJECTION) THEN
  REWRITE_TAC[IN_UNIV; o_DEF] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:int` THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    CONJ_TAC THENL [EXISTS_TAC `y - j:int` THEN INT_ARITH_TAC;
                    INT_ARITH_TAC];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  DISCH_THEN(MP_TAC o
    SPEC `cexp(--(Cx pi * ii * (Cx(real_of_int j) pow 2 * t +
                               Cx(&2) * Cx(real_of_int j) * z)))` o
    MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  REWRITE_TAC[IN_UNIV] THEN X_GEN_TAC `n:int` THEN
  REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_add_th; CX_ADD] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* A family over the integers as a series that pairs n >= 0 with -n - 1.     *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMS_INT_SHIFTED_SERIES = prove
 (`!f:int->real^N l.
        (f family_sums l) (:int)
        ==> ((\n. f(&n) + f(-- &n - &1)) sums l) (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `family_summable (:int) (f:int->real^N)` ASSUME_TAC THENL
   [REWRITE_TAC[family_summable] THEN EXISTS_TAC `l:real^N` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `l:real^N = infsum (from 0) (\n. (f:int->real^N)(&n)) +
               infsum (from 1) (\n. f(--(&n)))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_UNIQUE) THEN
    MATCH_MP_TAC FAMILY_SUM_INT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [SPECL [`f:int->real^N`; `0`; `1`]
      FAMILY_SUMMABLE_INT]) THEN
  DISCH_THEN(CONJUNCTS_THEN
    (ASSUME_TAC o MATCH_MP SERIES_LIFT_ABSCONV_IMP_CONV)) THEN
  MATCH_MP_TAC SERIES_ADD THEN ASM_REWRITE_TAC[SUMS_INFSUM] THEN
  MP_TAC(ISPECL [`1`; `\n. (f:int->real^N)(--(&n))`;
                 `infsum (from 1) (\n. (f:int->real^N)(--(&n)))`; `0`]
    SUMS_REINDEX) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; SUMS_INFSUM] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; INT_ARITH `--(n + &1):int = --n - &1`]);;

(* ------------------------------------------------------------------------- *)
(* The functional equation for real z and t on the imaginary axis: both      *)
(* sides of THETA_INVERSION_EVEN (Multivariate/poisson_summation.ml) are     *)
(* values of the theta function.                                             *)
(* ------------------------------------------------------------------------- *)

let JACOBI_THETA2_REAL_LEFT = prove
 (`!t a. &0 < t
         ==> jacobi_theta2 (Cx a) (ii * Cx(inv t)) =
             Cx(&1 + &2 * real_infsum (from 1)
                  (\n. exp(--(pi * &n pow 2 / t)) * cos(&2 * pi * &n * a)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o SPEC `a:real` o
    MATCH_MP THETA_INVERSION_EVEN) THEN
  REWRITE_TAC[GSYM REAL_SUMS_INFSUM; REAL_SUMS_COMPLEX; o_DEF] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&2)` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MP_TAC(SPECL [`Cx a`; `ii * Cx(inv t)`] FAMILY_SUMS_JACOBI_THETA2) THEN
  ASM_REWRITE_TAC[IM_MUL_II; RE_CX; REAL_LT_INV_EQ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_INT_SERIES) THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG; COMPLEX_MUL_LZERO;
              COMPLEX_MUL_RZERO; COMPLEX_POW_ZERO; ARITH; COMPLEX_ADD_LID;
              CEXP_0] THEN
  SUBGOAL_THEN
   `!n. cexp(Cx(&2) * Cx pi * ii * Cx(&n) * Cx a +
             Cx pi * ii * Cx(&n) pow 2 * ii * Cx(inv t)) +
        cexp(Cx(&2) * Cx pi * ii * --Cx(&n) * Cx a +
             Cx pi * ii * (--Cx(&n)) pow 2 * ii * Cx(inv t)) =
        Cx(&2) * Cx(exp(--(pi * &n pow 2 / t)) * cos(&2 * pi * &n * a))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `Cx(&2) * Cx pi * ii * Cx(&n) * Cx a +
      Cx pi * ii * Cx(&n) pow 2 * ii * Cx(inv t) =
      Cx(--(pi * &n pow 2 / t)) + ii * Cx(&2 * pi * &n * a) /\
      Cx(&2) * Cx pi * ii * --Cx(&n) * Cx a +
      Cx pi * ii * (--Cx(&n)) pow 2 * ii * Cx(inv t) =
      Cx(--(pi * &n pow 2 / t)) + ii * Cx(--(&2 * pi * &n * a))`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL
     [REWRITE_TAC[real_div; CX_NEG; CX_MUL; CX_POW] THEN
      MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[CEXP_ADD; CEXP_EULER; GSYM CX_EXP; GSYM CX_COS;
                GSYM CX_SIN; COS_NEG; SIN_NEG] THEN
    REWRITE_TAC[CX_NEG; CX_MUL] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SERIES_UNIQUE) THEN
    REWRITE_TAC[CX_ADD; CX_MUL] THEN CONV_TAC COMPLEX_RING]);;

let JACOBI_THETA2_REAL_RIGHT = prove
 (`!t a. &0 < t
         ==> cexp(--(Cx pi * Cx t * Cx a pow 2)) *
             jacobi_theta2 (ii * Cx t * Cx a) (ii * Cx t) =
             Cx(inv(sqrt t) *
                (&1 + &2 * real_infsum (from 1)
                  (\n. exp(--(pi * &n pow 2 / t)) * cos(&2 * pi * &n * a))))`,
  let lemma = prove
   (`!t a m. cexp(--(Cx pi * Cx t * Cx a pow 2)) *
             cexp(Cx(&2) * Cx pi * ii * Cx m * ii * Cx t * Cx a +
                  Cx pi * ii * Cx m pow 2 * ii * Cx t) =
             Cx(exp(--(pi * t * (m + a) pow 2)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[CX_EXP; GSYM CEXP_ADD] THEN
    AP_TERM_TAC THEN REWRITE_TAC[CX_NEG; CX_MUL; CX_POW; CX_ADD] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o SPEC `a:real` o
    MATCH_MP THETA_INVERSION_EVEN) THEN
  REWRITE_TAC[REAL_SUMS_COMPLEX; o_DEF] THEN
  MP_TAC(SPECL [`ii * Cx t * Cx a`; `ii * Cx t`]
    FAMILY_SUMS_JACOBI_THETA2) THEN
  ASM_REWRITE_TAC[IM_MUL_II; RE_CX] THEN
  DISCH_THEN(MP_TAC o SPEC `cexp(--(Cx pi * Cx t * Cx a pow 2))` o
    MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_INT_SHIFTED_SERIES) THEN
  REWRITE_TAC[int_neg_th; int_sub_th; int_of_num_th; lemma] THEN
  REWRITE_TAC[REAL_RING `(-- n - &1 + a) pow 2 = (n + &1 - a) pow 2`;
              GSYM CX_ADD; IMP_IMP] THEN
  DISCH_THEN(ACCEPT_TAC o MATCH_MP SERIES_UNIQUE));;

let JACOBI_THETA2_INVERSION_REAL = prove
 (`!t a. &0 < t
         ==> jacobi_theta2 (Cx a) (ii * Cx(inv t)) =
             Cx(sqrt t) * cexp(--(Cx pi * Cx t * Cx a pow 2)) *
             jacobi_theta2 (ii * Cx t * Cx a) (ii * Cx t)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[JACOBI_THETA2_REAL_LEFT; JACOBI_THETA2_REAL_RIGHT] THEN
  REWRITE_TAC[GSYM CX_MUL; CX_INJ; REAL_MUL_ASSOC] THEN
  ASM_SIMP_TAC[REAL_MUL_RINV; SQRT_POS_LT; REAL_LT_IMP_NZ; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Analytic continuation in z (t on the imaginary axis).                     *)
(* ------------------------------------------------------------------------- *)

let JACOBI_THETA2_INVERSION_IMAGINARY_AXIS = prove
 (`!t. &0 < t
       ==> !z. jacobi_theta2 z (ii * Cx(inv t)) =
               Cx(sqrt t) * cexp(--(Cx pi * Cx t * z pow 2)) *
               jacobi_theta2 (ii * Cx t * z) (ii * Cx t)`,
  GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  MP_TAC(ISPECL
   [`\z. jacobi_theta2 z (ii * Cx(inv t)) -
         Cx(sqrt t) * cexp(--(Cx pi * Cx t * z pow 2)) *
         jacobi_theta2 (ii * Cx t * z) (ii * Cx t)`;
    `(:complex)`; `{Cx a | a IN (:real)}`; `Cx(&0)`]
   ANALYTIC_CONTINUATION) THEN
  REWRITE_TAC[IN_UNIV; OPEN_UNIV; CONNECTED_UNIV; SUBSET_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\z:complex. z`; `\z:complex. ii * Cx(inv t)`;
                     `(:complex)`] HOLOMORPHIC_ON_JACOBI_THETA2_COMPOSE) THEN
      ASM_REWRITE_TAC[OPEN_UNIV; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST;
                      IN_UNIV; IM_MUL_II; RE_CX; REAL_LT_INV_EQ];
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [HOLOMORPHIC_ARITH_TAC;
        MP_TAC(ISPECL [`\z:complex. ii * Cx t * z`; `\z:complex. ii * Cx t`;
                       `(:complex)`] HOLOMORPHIC_ON_JACOBI_THETA2_COMPOSE) THEN
        ASM_REWRITE_TAC[OPEN_UNIV; HOLOMORPHIC_ON_CONST; IN_UNIV; IM_MUL_II;
                        RE_CX] THEN
        DISCH_THEN MATCH_MP_TAC THEN HOLOMORPHIC_ARITH_TAC]];
    REWRITE_TAC[LIMPT_APPROACHABLE; EXISTS_IN_GSPEC; IN_UNIV] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `e / &2` THEN
    REWRITE_TAC[CX_INJ; dist; COMPLEX_SUB_RZERO; COMPLEX_NORM_CX] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV] THEN X_GEN_TAC `a:real` THEN
    REWRITE_TAC[COMPLEX_SUB_0] THEN
    MATCH_MP_TAC JACOBI_THETA2_INVERSION_REAL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Analytic continuation in t: the functional equation.                      *)
(* ------------------------------------------------------------------------- *)

let OPEN_CONNECTED_UPPER_HALF = prove
 (`open {t | &0 < Im t} /\ connected {t | &0 < Im t}`,
  REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_IM_GT] THEN
  MATCH_MP_TAC CONVEX_CONNECTED THEN REWRITE_TAC[CONVEX_HALFSPACE_IM_GT]);;

let UPPER_HALF_NZ = prove
 (`!t. &0 < Im t ==> ~(t = Cx(&0))`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IM_CX; REAL_LT_REFL]);;

let HOLOMORPHIC_ON_JACOBI_THETA2_INVERSE = prove
 (`!z. (\t. inv(csqrt(--ii * t)) * cexp(--(Cx pi * ii * z pow 2 / t)) *
            jacobi_theta2 (z / t) (--inv t))
       holomorphic_on {t | &0 < Im t}`,
  GEN_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
    REWRITE_TAC[CSQRT_EQ_0; COMPLEX_ENTIRE; COMPLEX_NEG_EQ_0; II_NZ] THEN
    SIMP_TAC[IN_ELIM_THM; UPPER_HALF_NZ] THEN
    MP_TAC(ISPECL [`\t:complex. --ii * t`; `csqrt`; `{t | &0 < Im t}`;
                   `{w | &0 < Re w}`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [HOLOMORPHIC_ARITH_TAC;
      MATCH_MP_TAC HOLOMORPHIC_ON_CSQRT THEN SIMP_TAC[IN_ELIM_THM];
      REWRITE_TAC[IN_ELIM_THM; COMPLEX_MUL_LNEG; RE_NEG; RE_MUL_II;
                  REAL_NEG_NEG]];
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_CEXP_COMPOSE THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_NEG THEN
    REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
           REWRITE_TAC[HOLOMORPHIC_ON_CONST]) THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
    SIMP_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID; IN_ELIM_THM;
             UPPER_HALF_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t:complex. z / t`; `\t:complex. --inv t`;
                 `{t | &0 < Im t}`] HOLOMORPHIC_ON_JACOBI_THETA2_COMPOSE) THEN
  REWRITE_TAC[OPEN_CONNECTED_UPPER_HALF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; IM_NEG; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
    SIMP_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID; IN_ELIM_THM;
             UPPER_HALF_NZ];
    MATCH_MP_TAC HOLOMORPHIC_ON_NEG THEN
    MP_TAC(ISPECL [`\t:complex. t`; `{t | &0 < Im t}`]
      HOLOMORPHIC_ON_INV) THEN
    SIMP_TAC[HOLOMORPHIC_ON_ID; IN_ELIM_THM; UPPER_HALF_NZ; ETA_AX]]);;

let JACOBI_THETA2_FUNCTIONAL_EQUATION = prove
 (`!z t. &0 < Im t
         ==> jacobi_theta2 z t =
             inv(csqrt(--ii * t)) * cexp(--(Cx pi * ii * z pow 2 / t)) *
             jacobi_theta2 (z / t) (--inv t)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  MP_TAC(ISPECL
   [`\t. jacobi_theta2 z t -
         inv(csqrt(--ii * t)) * cexp(--(Cx pi * ii * z pow 2 / t)) *
         jacobi_theta2 (z / t) (--inv t)`;
    `{t | &0 < Im t}`; `{ii * Cx s | &0 < s}`; `ii`]
   ANALYTIC_CONTINUATION) THEN
  REWRITE_TAC[OPEN_CONNECTED_UPPER_HALF; IN_ELIM_THM; IM_II; REAL_LT_01] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
    REWRITE_TAC[HOLOMORPHIC_ON_JACOBI_THETA2_INVERSE] THEN
    MP_TAC(ISPECL
     [`\t:complex. z:complex`; `\t:complex. t`; `{t | &0 < Im t}`]
     HOLOMORPHIC_ON_JACOBI_THETA2_COMPOSE) THEN
    REWRITE_TAC[OPEN_CONNECTED_UPPER_HALF; HOLOMORPHIC_ON_CONST;
                HOLOMORPHIC_ON_ID; IN_ELIM_THM];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM; IM_MUL_II; RE_CX];
    REWRITE_TAC[LIMPT_APPROACHABLE; EXISTS_IN_GSPEC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `&1 + e / &2` THEN
    ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN REWRITE_TAC[dist] THEN
    REWRITE_TAC[COMPLEX_RING `ii * x - ii = ii * (x - Cx(&1))`;
                GSYM CX_SUB] THEN
    REWRITE_TAC[COMPLEX_ENTIRE; II_NZ; CX_INJ; COMPLEX_NORM_MUL;
                COMPLEX_NORM_II; COMPLEX_NORM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `w:complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[COMPLEX_SUB_0] THEN
  SUBGOAL_THEN
   `--ii * ii * Cx s = Cx s /\
    Cx pi * ii * z pow 2 / (ii * Cx s) = Cx pi * Cx(inv s) * z pow 2 /\
    z / (ii * Cx s) = --(ii * Cx(inv s) * z) /\
    --inv(ii * Cx s) = ii * Cx(inv s)`
   (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[CX_INV] THEN
    SUBGOAL_THEN `~(Cx s = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; ALL_TAC] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[CSQRT_CX; REAL_LT_IMP_LE; JACOBI_THETA2_NEG; GSYM CX_INV;
               GSYM SQRT_INV] THEN
  MP_TAC(SPEC `inv s:real` JACOBI_THETA2_INVERSION_IMAGINARY_AXIS) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ; REAL_INV_INV] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[SPEC `z:complex` th]));;

(* The same, solved for the transformed function (the form used for the      *)
(* action of the inversion on products).                                     *)

let JACOBI_THETA2_INVERSION = prove
 (`!z t. &0 < Im t
         ==> jacobi_theta2 (z / t) (--inv t) =
             csqrt(--ii * t) * cexp(Cx pi * ii * z pow 2 / t) *
             jacobi_theta2 z t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV)
   [SPEC `z:complex` (MATCH_MP (ONCE_REWRITE_RULE[SWAP_FORALL_THM]
      JACOBI_THETA2_FUNCTIONAL_EQUATION) th)]) THEN
  SUBGOAL_THEN `~(csqrt(--ii * t) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CSQRT_EQ_0; COMPLEX_ENTIRE; COMPLEX_NEG_EQ_0; II_NZ] THEN
    ASM_SIMP_TAC[UPPER_HALF_NZ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Cx pi * ii * z pow 2 / t`;
                `--(Cx pi * ii * z pow 2 / t)`] CEXP_ADD) THEN
  REWRITE_TAC[COMPLEX_ADD_RINV; CEXP_0] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The q-Pochhammer symbols (q;q)_n and the Gaussian binomial coefficients,  *)
(* with the Pascal rule.                                                     *)
(* ------------------------------------------------------------------------- *)

let q_pochhammer = new_definition
 `q_pochhammer (q:complex) n = cproduct (1..n) (\i. Cx(&1) - q pow i)`;;

let gauss_binomial = new_definition
 `gauss_binomial q n k =
    if k <= n
    then q_pochhammer q n / (q_pochhammer q k * q_pochhammer q (n - k))
    else Cx(&0)`;;

let Q_POCHHAMMER_CLAUSES = prove
 (`(!q. q_pochhammer q 0 = Cx(&1)) /\
   (!q n. q_pochhammer q (SUC n) =
          q_pochhammer q n * (Cx(&1) - q pow (SUC n)))`,
  REWRITE_TAC[q_pochhammer; CPRODUCT_CLAUSES_NUMSEG; ARITH_EQ;
              ARITH_RULE `1 <= SUC n`]);;

let Q_POCHHAMMER_NONZERO = prove
 (`!q. (!i. 1 <= i ==> ~(q pow i = Cx(&1)))
       ==> !n. ~(q_pochhammer q n = Cx(&0))`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[Q_POCHHAMMER_CLAUSES; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0] THEN
  ASM_MESON_TAC[ARITH_RULE `1 <= SUC n`]);;

let GAUSS_BINOMIAL_0 = prove
 (`!q n. (!i. 1 <= i ==> ~(q pow i = Cx(&1)))
         ==> gauss_binomial q n 0 = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP Q_POCHHAMMER_NONZERO) THEN
  ASM_SIMP_TAC[gauss_binomial; LE_0; SUB_0; Q_POCHHAMMER_CLAUSES;
               COMPLEX_MUL_LID; COMPLEX_DIV_REFL]);;

let GAUSS_BINOMIAL_REFL = prove
 (`!q n. (!i. 1 <= i ==> ~(q pow i = Cx(&1)))
         ==> gauss_binomial q n n = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP Q_POCHHAMMER_NONZERO) THEN
  ASM_SIMP_TAC[gauss_binomial; LE_REFL; SUB_REFL; Q_POCHHAMMER_CLAUSES;
               COMPLEX_MUL_RID; COMPLEX_DIV_REFL]);;

let GAUSS_BINOMIAL_LT = prove
 (`!q n k. n < k ==> gauss_binomial q n k = Cx(&0)`,
  SIMP_TAC[gauss_binomial; GSYM NOT_LT]);;

let GAUSS_BINOMIAL_PASCAL = prove
 (`!q n k. (!i. 1 <= i ==> ~(q pow i = Cx(&1)))
           ==> gauss_binomial q (SUC n) (SUC k) =
               gauss_binomial q n (SUC k) +
               q pow (n - k) * gauss_binomial q n k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP Q_POCHHAMMER_NONZERO) THEN
  ASM_CASES_TAC `n:num < k` THENL
   [ASM_SIMP_TAC[gauss_binomial; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID;
      ARITH_RULE `n < k ==> ~(SUC k <= SUC n) /\ ~(SUC k <= n) /\
                            ~(k <= n)`];
    ALL_TAC] THEN
  ASM_CASES_TAC `k:num = n` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `SUC n`) THEN
    FIRST_ASSUM(MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[gauss_binomial; LE_REFL; SUB_REFL; complex_pow;
                ARITH_RULE `~(SUC n <= n)`; Q_POCHHAMMER_CLAUSES] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `k:num < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[gauss_binomial; LE_SUC; LT_IMP_LE; SUB_SUC;
               ARITH_RULE `k < n ==> SUC k <= n`] THEN
  FIRST_ASSUM(MP_TAC o SPEC `SUC k`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `n - k:num`) THEN
  SUBGOAL_THEN
   `q_pochhammer q (n - k) =
    q_pochhammer q (n - SUC k) * (Cx(&1) - q pow (n - k))`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`q:complex`; `n - SUC k`]
      (CONJUNCT2 Q_POCHHAMMER_CLAUSES)) THEN
    ASM_SIMP_TAC[ARITH_RULE `k < n ==> SUC(n - SUC k) = n - k`];
    ALL_TAC] THEN
  REWRITE_TAC[Q_POCHHAMMER_CLAUSES] THEN
  SUBGOAL_THEN `q pow (SUC n) = q pow (n - k) * q pow (SUC k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Gauss (Rothe) q-binomial theorem, with q = Q^2 so that the exponents  *)
(* k (k - 1) / 2 of q are the exponents k (k - 1) of Q.                      *)
(* ------------------------------------------------------------------------- *)

let VSUM_NUMSEG_SHIFT_LEFT = prove
 (`!f:num->complex n. vsum(0..n+1) f = f 0 + vsum(0..n) (\i. f(i + 1))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`f:num->complex`; `0`; `n + 1`] VSUM_CLAUSES_LEFT) THEN
  REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VSUM_OFFSET]);;

let VSUM_NUMSEG_PASCAL_STEP = prove
 (`!f gf:num->complex c n.
        (!i. i <= n + 1 ==> gf(i + 1) = f(i + 1) + c * f i) /\
        f(n + 2) = Cx(&0) /\ gf 0 = f 0
        ==> vsum(0..n+2) gf = vsum(0..n+1) f * (Cx(&1) + c)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `n + 2 = (n + 1) + 1`] THEN
  GEN_REWRITE_TAC LAND_CONV [VSUM_NUMSEG_SHIFT_LEFT] THEN
  MP_TAC(ISPECL [`\i. (gf:num->complex)(i + 1)`;
                 `\i. (f:num->complex)(i + 1) + c * f i`; `0`; `n + 1`]
    VSUM_EQ_NUMSEG) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[VSUM_ADD_NUMSEG] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN
   `vsum(0..n+1) (\i. (f:num->complex)(i + 1)) = vsum(0..n) (\i. f(i + 1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD1; VSUM_CLAUSES_NUMSEG; LE_0] THEN
    ASM_REWRITE_TAC[ARITH_RULE `SUC(SUC n) = n + 2`; COMPLEX_ADD_RID];
    ONCE_REWRITE_TAC[VSUM_NUMSEG_SHIFT_LEFT] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING]);;

let TRIANGULAR_STEP = prove
 (`!i. SUC i * i = i * (i - 1) + 2 * i`,
  INDUCT_TAC THEN REWRITE_TAC[SUC_SUB1; MULT_CLAUSES; ADD_CLAUSES] THEN
  ARITH_TAC);;

let GAUSS_BINOMIAL_THEOREM = prove
 (`!Q. (!i. 1 <= i ==> ~((Q pow 2) pow i = Cx(&1)))
       ==> !t n. cproduct (0..n) (\j. Cx(&1) + t * Q pow (2 * j)) =
                 vsum (0..n+1)
                  (\k. gauss_binomial (Q pow 2) (n + 1) k *
                       Q pow (k * (k - 1)) * t pow k)`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; ARITH_RULE `0 + 1 = SUC 0`;
                VSUM_CLAUSES_NUMSEG; LE_0] THEN
    ASM_SIMP_TAC[GAUSS_BINOMIAL_0; GAUSS_BINOMIAL_REFL] THEN
    REWRITE_TAC[SUC_SUB1; MULT_CLAUSES; ADD_CLAUSES; complex_pow] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; LE_0] THEN
  REWRITE_TAC[ARITH_RULE `SUC n + 1 = n + 2`] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_NUMSEG_PASCAL_STEP THEN
  ASM_SIMP_TAC[GAUSS_BINOMIAL_0; GAUSS_BINOMIAL_LT; COMPLEX_MUL_LZERO;
               ARITH_RULE `n + 1 < n + 2`] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `n + 2 = SUC(SUC n)`; GSYM ADD1] THEN
  ASM_SIMP_TAC[GAUSS_BINOMIAL_PASCAL] THEN
  REWRITE_TAC[SUC_SUB1; complex_pow; COMPLEX_POW_POW] THEN
  SUBGOAL_THEN
   `Q pow (2 * (SUC n - i)) * Q pow (SUC i * i) =
    Q pow (2 * SUC n) * Q pow (i * (i - 1))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_ADD; TRIANGULAR_STEP] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `i <= n + 1` THEN ARITH_TAC;
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The finite form of the triple product: the q-binomial theorem with        *)
(* Q = exp(pi i t) and t_G = exp(2 pi i z - (2 m + 1) pi i t), the factors   *)
(* j = m - i and j = i + m + 1 taken together.                               *)
(* ------------------------------------------------------------------------- *)

let NORM_CEXP_PI_II_LT_1 = prove
 (`!t. &0 < Im t ==> norm(cexp(Cx pi * ii * t)) < &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[NORM_CEXP; RE_MUL_CX; RE_MUL_II] THEN
  MP_TAC(SPECL [`pi * --Im t`; `&0`] REAL_EXP_MONO_LT) THEN
  REWRITE_TAC[REAL_EXP_0] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_ARITH `pi * --x < &0 <=> &0 < pi * x`] THEN
  ASM_SIMP_TAC[REAL_LT_MUL; PI_POS]);;

let COMPLEX_POW_NE_1 = prove
 (`!q i. norm q < &1 /\ 1 <= i ==> ~(q pow i = Cx(&1))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  MATCH_MP_TAC(REAL_ARITH `x < &1 ==> ~(x = &1)`) THEN
  MATCH_MP_TAC REAL_POW_1_LT THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN ASM_ARITH_TAC);;

let NORM_CEXP_PI_II_POW_2_LT_1 = prove
 (`!t. &0 < Im t ==> norm(cexp(Cx pi * ii * t) pow 2) < &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_POW] THEN
  MATCH_MP_TAC REAL_POW_1_LT THEN
  ASM_SIMP_TAC[NORM_POS_LE; NORM_CEXP_PI_II_LT_1; ARITH_EQ]);;

let CEXP_PI_II_POW_2_POW_NE_1 = prove
 (`!t. &0 < Im t
       ==> !i. 1 <= i ==> ~((cexp(Cx pi * ii * t) pow 2) pow i = Cx(&1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`cexp(Cx pi * ii * t) pow 2`; `i:num`] COMPLEX_POW_NE_1) THEN
  ASM_SIMP_TAC[NORM_CEXP_PI_II_POW_2_LT_1]);;

let CPRODUCT_NUMSEG_FOLD = prove
 (`!f:num->complex m.
        cproduct (0..2 * m + 1) f =
        cproduct (0..m) (\i. f(m - i) * f(i + m + 1))`,
  REPEAT GEN_TAC THEN SIMP_TAC[CPRODUCT_MUL; FINITE_NUMSEG] THEN
  SUBGOAL_THEN `0..2 * m + 1 = (0..m) UNION (m + 1..m + (m + 1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 * m + 1 = m + (m + 1)`] THEN
    MATCH_MP_TAC NUMSEG_ADD_SPLIT THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[CPRODUCT_UNION; FINITE_NUMSEG; DISJOINT_NUMSEG;
           ARITH_RULE `m < m + 1`] THEN
  BINOP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [CPRODUCT_REFLECT] THEN
    REWRITE_TAC[LT; SUB_0];
    MP_TAC(INST [`m:num`,`n:num`]
     (ISPECL [`f:num->complex`; `0`; `m + 1`] CPRODUCT_OFFSET)) THEN
    REWRITE_TAC[ADD_CLAUSES]]);;

let CPRODUCT_CEXP_ARITH = prove
 (`!a b m. cproduct (0..m)
            (\i. cexp(a - (Cx(&2) * Cx(&i) + Cx(&1)) * b)) =
           cexp(Cx(&m + &1) * a - Cx(&m + &1) pow 2 * b)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; LE_0] THENL
   [AP_TERM_TAC THEN REWRITE_TAC[REAL_ADD_LID] THEN CONV_TAC COMPLEX_RING;
    ASM_REWRITE_TAC[GSYM CEXP_ADD; GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING]);;

let REAL_OF_NUM_TRIANGULAR = prove
 (`!k. &(k * (k - 1)) = &k pow 2 - &k`,
  INDUCT_TAC THEN
  REWRITE_TAC[SUC_SUB1; MULT_CLAUSES; GSYM REAL_OF_NUM_SUC;
              GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD] THEN
  CONV_TAC REAL_RING);;

let CEXP_PAIR_FACTOR = prove
 (`!x1 x2 y u v.
        x1 = y /\ x2 = u /\ v = --y
        ==> (Cx(&1) + cexp x1) * (Cx(&1) + cexp x2) =
            cexp y * ((Cx(&1) + cexp u) * (Cx(&1) + cexp v))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[CEXP_NEG] THEN MP_TAC(SPEC `y:complex` CEXP_NZ) THEN
  CONV_TAC COMPLEX_FIELD);;

let JACOBI_TRIPLE_SUM_TERM = prove
 (`!z t m k b.
     b * cexp(Cx pi * ii * t) pow (k * (k - 1)) *
     cexp(Cx(&2) * Cx pi * ii * z -
          (Cx(&2) * Cx(&m) + Cx(&1)) * Cx pi * ii * t) pow k =
     cexp(Cx(&m + &1) * Cx(&2) * Cx pi * ii * z -
          Cx(&m + &1) pow 2 * Cx pi * ii * t) *
     b * cexp(Cx(&2) * Cx pi * ii * Cx(&k - (&m + &1)) * z +
              Cx pi * ii * Cx(&k - (&m + &1)) pow 2 * t)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING
   `x * y = d * w ==> b * x * y = d * b * w`) THEN
  REWRITE_TAC[GSYM CEXP_N; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[REAL_OF_NUM_TRIANGULAR; CX_SUB; CX_ADD; CX_POW] THEN
  CONV_TAC COMPLEX_RING);;

let JACOBI_TRIPLE_FOLD = prove
 (`!z t m.
     cproduct (0..2 * m + 1)
      (\j. Cx(&1) +
           cexp(Cx(&2) * Cx pi * ii * z -
                (Cx(&2) * Cx(&m) + Cx(&1)) * Cx pi * ii * t) *
           cexp(Cx pi * ii * t) pow (2 * j)) =
     cexp(Cx(&m + &1) * Cx(&2) * Cx pi * ii * z -
          Cx(&m + &1) pow 2 * Cx pi * ii * t) *
     cproduct (0..m)
      (\n. (Cx(&1) + cexp(Cx pi * ii * (Cx(&2) * Cx(&n) + Cx(&1)) * t +
                          Cx(&2) * Cx pi * ii * z)) *
           (Cx(&1) + cexp(Cx pi * ii * (Cx(&2) * Cx(&n) + Cx(&1)) * t -
                          Cx(&2) * Cx pi * ii * z)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CPRODUCT_NUMSEG_FOLD] THEN
  REWRITE_TAC[GSYM CPRODUCT_CEXP_ARITH] THEN
  SIMP_TAC[GSYM CPRODUCT_MUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM CEXP_N; GSYM CEXP_ADD] THEN
  MATCH_MP_TAC CEXP_PAIR_FACTOR THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD;
               GSYM REAL_OF_NUM_SUB; CX_ADD; CX_SUB; CX_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let JACOBI_TRIPLE_FINITE = prove
 (`!z t m.
     &0 < Im t
     ==> cproduct (0..m)
          (\n. (Cx(&1) + cexp(Cx pi * ii * (Cx(&2) * Cx(&n) + Cx(&1)) * t +
                              Cx(&2) * Cx pi * ii * z)) *
               (Cx(&1) + cexp(Cx pi * ii * (Cx(&2) * Cx(&n) + Cx(&1)) * t -
                              Cx(&2) * Cx pi * ii * z))) =
         vsum (0..2 * m + 2)
          (\k. gauss_binomial (cexp(Cx pi * ii * t) pow 2) (2 * m + 2) k *
               cexp(Cx(&2) * Cx pi * ii * Cx(&k - (&m + &1)) * z +
                    Cx pi * ii * Cx(&k - (&m + &1)) pow 2 * t))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CEXP_PI_II_POW_2_POW_NE_1) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`cexp(Cx(&2) * Cx pi * ii * z -
          (Cx(&2) * Cx(&m) + Cx(&1)) * Cx pi * ii * t)`;
    `2 * m + 1`] o MATCH_MP GAUSS_BINOMIAL_THEOREM) THEN
  REWRITE_TAC[JACOBI_TRIPLE_FOLD; JACOBI_TRIPLE_SUM_TERM;
              ARITH_RULE `(2 * m + 1) + 1 = 2 * m + 2`] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL; CEXP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the passage to the limit: sequences with shifted indices, the  *)
(* q-Pochhammer symbols are bounded and bounded away from 0, and sums over   *)
(* symmetric intervals of integers.                                          *)
(* ------------------------------------------------------------------------- *)

let LIM_SEQUENTIALLY_SHIFTED_INDEX = prove
 (`!f:num->real^N l a Kv.
        (f --> l) sequentially /\ (!m. m <= a m + Kv)
        ==> ((\m. f(a m)) --> l) sequentially`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LIM_SEQUENTIALLY] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + Kv:num` THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_ARITH_TAC);;

let Q_POCHHAMMER_LIM = prove
 (`!q. norm q < &1
       ==> (q_pochhammer q --> euler_function q) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `q:complex` EULER_FUNCTION_PRODUCT) THEN
  ASM_REWRITE_TAC[GSYM q_pochhammer; ETA_AX]);;

let Q_POCHHAMMER_BOUNDS = prove
 (`!q. norm q < &1
       ==> ?Bv. &0 < Bv /\
               !n. norm(q_pochhammer q n) <= Bv /\
                   norm(inv(q_pochhammer q n)) <= Bv`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP Q_POCHHAMMER_LIM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP EULER_FUNCTION_NONZERO) THEN
  MP_TAC(ISPECL [`sequentially`; `\n:num. Cx(&1)`; `q_pochhammer q`;
                 `Cx(&1)`; `euler_function q`] LIM_COMPLEX_DIV) THEN
  ASM_REWRITE_TAC[LIM_CONST] THEN
  DISCH_THEN(MP_TAC o MATCH_MP CONVERGENT_IMP_BOUNDED) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CONVERGENT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_UNIV; complex_div;
              COMPLEX_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b1 + b2:real` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN GEN_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `n:num`)) THEN ASM_REAL_ARITH_TAC);;

let VSUM_INT_SYMMETRIC_SEG = prove
 (`!f:int->complex M.
        vsum {l:int | -- &M <= l /\ l <= &M} f =
        vsum (0..2 * M) (\k. f(&k - &M))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{l:int | -- &M <= l /\ l <= &M} =
    IMAGE (\k:num. (&k:int) - &M) (0..2 * M)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `l:int` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `num_of_int(l + &M)` THEN
      SUBGOAL_THEN `&(num_of_int(l + &M)):int = l + &M` ASSUME_TAC THENL
       [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL] THEN
      ASM_INT_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `k:num`
        (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL] THEN
      MP_TAC(SPEC `k:num` INT_POS) THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\k:num. (&k:int) - &M`; `f:int->complex`; `0..2 * M`]
    VSUM_IMAGE) THEN
  REWRITE_TAC[FINITE_NUMSEG; o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[INT_ARITH `x - m:int = y - m <=> x = y`; INT_OF_NUM_EQ] THEN
  SIMP_TAC[]);;

let FAMILY_SUM_INT_SYMMETRIC_SEG = prove
 (`!f:int->complex M.
        (!l. ~(-- &M <= l /\ l <= &M) ==> f l = Cx(&0))
        ==> family_sum (:int) f = vsum (0..2 * M) (\k. f(&k - &M))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VSUM_INT_SYMMETRIC_SEG] THEN
  MP_TAC(ISPECL [`(:int)`; `{l:int | -- &M <= l /\ l <= &M}`;
                 `f:int->complex`] FAMILY_SUM_SUPERSET) THEN
  ASM_SIMP_TAC[SUBSET_UNIV; IN_UNIV; IN_ELIM_THM; COMPLEX_VEC_0] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC FAMILY_SUM_FINITE THEN
  REWRITE_TAC[FINITE_INT_SEG]);;

let Q_POCHHAMMER_CEXP = prove
 (`!t m. cproduct (0..m)
          (\n. Cx(&1) -
               cexp(Cx(&2) * Cx pi * ii * (Cx(&n) + Cx(&1)) * t)) =
         q_pochhammer (cexp(Cx pi * ii * t) pow 2) (m + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[q_pochhammer] THEN
  MP_TAC(INST [`m:num`,`n:num`]
   (ISPECL [`\i. Cx(&1) - (cexp(Cx pi * ii * t) pow 2) pow i`; `0`; `1`]
      CPRODUCT_OFFSET)) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  REWRITE_TAC[COMPLEX_POW_POW; GSYM CEXP_N] THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD; CX_MUL; CX_ADD] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The partial products of the triple product as sums over all integers,     *)
(* with coefficients that tend to 1 and are bounded.                         *)
(* ------------------------------------------------------------------------- *)

let JACOBI_TRIPLE_PARTIAL_PRODUCT = prove
 (`!z t m.
     &0 < Im t
     ==> cproduct (0..m)
          (\n. (Cx(&1) - cexp(Cx(&2) * Cx pi * ii * (Cx(&n) + Cx(&1)) * t)) *
               (Cx(&1) + cexp(Cx pi * ii * (Cx(&2) * Cx(&n) + Cx(&1)) * t +
                              Cx(&2) * Cx pi * ii * z)) *
               (Cx(&1) + cexp(Cx pi * ii * (Cx(&2) * Cx(&n) + Cx(&1)) * t -
                              Cx(&2) * Cx pi * ii * z))) =
         family_sum (:int)
          (\l. (if -- &(m + 1) <= l /\ l <= &(m + 1)
                then q_pochhammer (cexp(Cx pi * ii * t) pow 2) (m + 1) *
                     q_pochhammer (cexp(Cx pi * ii * t) pow 2) (2 * (m + 1)) /
                     (q_pochhammer (cexp(Cx pi * ii * t) pow 2)
                        (num_of_int(&(m + 1) + l)) *
                      q_pochhammer (cexp(Cx pi * ii * t) pow 2)
                        (num_of_int(&(m + 1) - l)))
                else Cx(&0)) *
               cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int l) * z +
                    Cx pi * ii * Cx(real_of_int l) pow 2 * t))`,
  REPEAT STRIP_TAC THEN
  W(fun (_,w) -> MP_TAC(ISPECL [rand(rand w); `m + 1`]
      FAMILY_SUM_INT_SYMMETRIC_SEG)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[COMPLEX_MUL_LZERO]; DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV
   [MATCH_MP CPRODUCT_MUL (SPECL [`0`; `m:num`] FINITE_NUMSEG)] THEN
  ASM_SIMP_TAC[JACOBI_TRIPLE_FINITE; Q_POCHHAMMER_CEXP] THEN
  REWRITE_TAC[ARITH_RULE `2 * (m + 1) = 2 * m + 2`] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `-- &(m + 1):int <= &k - &(m + 1) /\ &k - &(m + 1):int <= &(m + 1)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [UNDISCH_TAC `k <= 2 * m + 2` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD;
                GSYM INT_OF_NUM_MUL] THEN
    MP_TAC(SPEC `k:num` INT_POS) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(m + 1) + (&k - &(m + 1)):int = &k /\
    &(m + 1) - (&k - &(m + 1)):int = &((2 * m + 2) - k)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; int_sub_th; int_of_num_th;
              GSYM REAL_OF_NUM_ADD] THEN
  ASM_REWRITE_TAC[gauss_binomial; COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The Jacobi triple product, by dominated convergence.                      *)
(* ------------------------------------------------------------------------- *)

let JACOBI_TRIPLE_PRODUCT = prove
 (`!z t.
     &0 < Im t
     ==> ((\m. cproduct (0..m)
           (\n. (Cx(&1) -
                 cexp(Cx(&2) * Cx pi * ii * (Cx(&n) + Cx(&1)) * t)) *
                (Cx(&1) + cexp(Cx pi * ii * (Cx(&2) * Cx(&n) + Cx(&1)) * t +
                               Cx(&2) * Cx pi * ii * z)) *
                (Cx(&1) + cexp(Cx pi * ii * (Cx(&2) * Cx(&n) + Cx(&1)) * t -
                               Cx(&2) * Cx pi * ii * z))))
          --> jacobi_theta2 z t) sequentially`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[JACOBI_TRIPLE_PARTIAL_PRODUCT] THEN
  REWRITE_TAC[jacobi_theta2] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORM_CEXP_PI_II_POW_2_LT_1) THEN
  ABBREV_TAC `q = cexp(Cx pi * ii * t) pow 2` THEN
  FIRST_ASSUM(X_CHOOSE_THEN `Bv:real` STRIP_ASSUME_TAC o
    MATCH_MP Q_POCHHAMMER_BOUNDS) THEN
  MATCH_MP_TAC FAMILY_SUM_DOMINATED_CONVERGENCE THEN
  EXISTS_TAC
   `\l. (Bv * Bv * Bv * Bv) *
        exp(&2 * pi * abs(Im z) * abs(real_of_int l) -
            pi * Im t * real_of_int l pow 2)` THEN
  REWRITE_TAC[IN_UNIV] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC FAMILY_SUMMABLE_CMUL THEN
    ASM_SIMP_TAC[FAMILY_SUMMABLE_GAUSSIAN_MAJORANT];
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN REWRITE_TAC[] THEN
    X_GEN_TAC `m:num` THEN X_GEN_TAC `l:int` THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
     [COND_CASES_TAC THENL
       [REWRITE_TAC[complex_div; COMPLEX_INV_MUL; COMPLEX_NORM_MUL] THEN
        REPEAT(MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC) THEN
        ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_MUL];
        REWRITE_TAC[COMPLEX_NORM_0] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
        REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC JACOBI_THETA2_TERM_BOUND THEN REWRITE_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  X_GEN_TAC `l:int` THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM COMPLEX_MUL_LID] THEN
  MATCH_MP_TAC LIM_COMPLEX_RMUL THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\m. q_pochhammer q (m + 1) * q_pochhammer q (2 * (m + 1)) /
        (q_pochhammer q (num_of_int(&(m + 1) + l)) *
         q_pochhammer q (num_of_int(&(m + 1) - l)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    EXISTS_TAC `num_of_int(abs l)` THEN X_GEN_TAC `m:num` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `-- &(m + 1):int <= l /\ l <= &(m + 1)`
     (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `num_of_int(abs l) <= m` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP EULER_FUNCTION_NONZERO) THEN
  SUBGOAL_THEN
   `Cx(&1) = euler_function q * euler_function q /
             (euler_function q * euler_function q)`
  SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  let SHIFT_TAC a k =
    MP_TAC(ISPECL [`q_pochhammer q`; `euler_function q`; a; k]
      LIM_SEQUENTIALLY_SHIFTED_INDEX) THEN
    ASM_SIMP_TAC[Q_POCHHAMMER_LIM] THEN DISCH_THEN MATCH_MP_TAC in
  let INDEX_TAC =
    X_GEN_TAC `m:num` THEN
    MP_TAC(SPEC `abs l:int` INT_OF_NUM_OF_INT) THEN
    REWRITE_TAC[INT_ABS_POS] THEN
    W(fun (_,w) -> let a = lhand(rand(rand w)) in
        MP_TAC(SPEC a INT_POS) THEN
        ASM_CASES_TAC (mk_comb(mk_comb(`(<=):int->int->bool`,`&0:int`),
                               rand a)) THENL
         [FIRST_ASSUM(MP_TAC o MATCH_MP INT_OF_NUM_OF_INT); ALL_TAC]) THEN
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN
    INT_ARITH_TAC in
  MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC THENL
   [SHIFT_TAC `\m:num. m + 1` `0` THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LIM_COMPLEX_DIV THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE] THEN CONJ_TAC THENL
   [SHIFT_TAC `\m:num. 2 * (m + 1)` `0` THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC THENL
   [SHIFT_TAC `\m:num. num_of_int(&(m + 1) + l)` `num_of_int(abs l)` THEN
    INDEX_TAC;
    SHIFT_TAC `\m:num. num_of_int(&(m + 1) - l)` `num_of_int(abs l)` THEN
    INDEX_TAC]);;

the_interface := mg_theta2_saved_interface;;
type_invention_error := mg_theta2_saved_tie;;
