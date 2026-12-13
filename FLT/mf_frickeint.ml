(* ========================================================================= *)
(* The integrality of the Fricke functions: the level-N structure package    *)
(* with the integrality of the                                               *)
(* q^(1/N)-coefficients of the Fricke functions as a ring statement and      *)
(* their holomorphy. With zeta = e^(2 pi i/N), q_N = e^(2 pi i t/N), q =     *)
(* q_N^N and zcyclo N = Z[zeta_N]:                                           *)
(*                                                                           *)
(*   FRICKE_FUNCTION_QEXPANSION_INTEGRAL: for 0 <= r, s < N not both 0,      *)
(*     31104 N^2 q f_(r/N,s/N)(t) = sum_n c_n q_N^n on the upper half plane, *)
(*   with every c_n in Z[zeta_N];                                            *)
(*   that is, the q_N-coefficients of f_(r/N,s/N) lie in                     *)
(*   (1/(31104 N^2)) Z[zeta_N], from q_N^(-N) on.                            *)
(*                                                                           *)
(*   LEVEL_N_STRUCTURE_PACKAGE_INTEGRAL: for integers r, s not both          *)
(*   divisible by N, f_(r/N,s/N) is holomorphic on the upper half plane,     *)
(*   invariant under Gamma(N), and at every cusp A in SL2(Z) 31104 N^2 q     *)
(*   f_(r/N,s/N)(A t) is a power series in q_N with coefficients in          *)
(*   Z[zeta_N].                                                              *)
(*                                                                           *)
(*   FRICKE_FUNCTION_QEXPANSION_INTEGRAL.                                    *)
(*                                                                           *)
(*   INTEGER_REAL_OF_INT_DIV_NUM, FRICKE_FUNCTION_TORSION_REDUCE.            *)
(*                                                                           *)
(*   FRICKE_FUNCTION_QEXPANSION_INTEGRAL_INT,                                *)
(*   FRICKE_FUNCTION_CUSP_QEXPANSION_INTEGRAL, CX_31104_NZ,                  *)
(*   FRICKE_FUNCTION_HOLOMORPHIC, FRICKE_FUNCTION_CUSP_BOUNDED.              *)
(*                                                                           *)
(*   LEVEL_N_STRUCTURE_PACKAGE_INTEGRAL.                                     *)
(*                                                                           *)
(* Proofs. f_a = -(E4 E6 / (2592 Delta)) W with W =                          *)
(* wp t ((r t + s)/N) / (2 pi i)^2 (FRICKE_FUNCTION_EISNORM), so 31104 N^2 q *)
(* f_a = -(q E4 E6 / Delta)(12 N^2 W). The first factor is a power series in *)
(* q = q_N^N with integer coefficients (QE4E6_DIV_DELTA_INTEGRAL of          *)
(* mf_zcyclo.ml), the second one in q_N with coefficients in Z[zeta_N]       *)
(* (WP_TORSION_QN_INTEGRAL of mf_wptorsqn.ml), and QEXPANSION_MUL multiplies *)
(* them. Other a in (1/N) Z^2 off Z^2 reduce to 0 <= r, s < N by             *)
(* FRICKE_FUNCTION_SHIFT, and the cusps by FRICKE_FUNCTION_SL2Z (a A stays   *)
(* off Z^2 since A is invertible mod N). The holomorphy and the boundedness  *)
(* at the cusps come from the expansions (QEXPANSION_HOLOMORPHIC,            *)
(* QEXPANSION_BOUNDED).                                                      *)
(* ========================================================================= *)

needs "FLT/mf_wptorsqn.ml";;
let mf_frickeint_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The integrality of the Fricke functions at the N-torsion points           *)
(* (FRICKE_FUNCTION_QEXPANSION_INTEGRAL): for 0 <= r, s < N not both 0,      *)
(* 31104 N^2 q f_(r/N,s/N) is a power series in q_N with coefficients in     *)
(* Z[zeta_N] on the upper half plane. With A = q E4 E6 / Delta = sum a_n q^n *)
(* (QE4E6_DIV_DELTA_INTEGRAL, a series in q_N by SUMS_DILATE) and 12 N^2 W   *)
(* (WP_TORSION_QN_INTEGRAL), 31104 N^2 q f_(r/N,s/N) = -A (12 N^2 W)         *)
(* (FRICKE_FUNCTION_EISNORM, 31104 = 12 * 2592), and the product of the two  *)
(* q_N-series is their Cauchy product (QEXPANSION_MUL).                      *)
(* ------------------------------------------------------------------------- *)

let FRICKE_FUNCTION_QEXPANSION_INTEGRAL = prove
 (`!N r s. r < N /\ s < N /\ ~(r = 0 /\ s = 0)
           ==> ?c. (!n. zcyclo N (c n)) /\
                   !t. t IN upper_halfplane
                       ==> ((\n. c n * nome (&N) t pow n) sums
                            (Cx(&31104 * &N pow 2) * nome (&1) t *
                             fricke_function (&r / &N,&s / &N) t)) (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC QE4E6_DIV_DELTA_INTEGRAL THEN
  MP_TAC(SPECL [`N:num`; `r:num`; `s:num`] WP_TORSION_QN_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!t. t IN upper_halfplane
        ==> ((\m. (if N divides m then Cx((a:num->real)(m DIV N))
                   else Cx(&0)) * nome (&N) t pow m) sums
             (nome (&1) t *
              (eisenstein_e 4 t * eisenstein_e 6 t) / modular_discriminant t))
               (from 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\n. Cx((a:num->real) n) * nome (&1) t pow n`;
                   `nome (&1) t *
                       (eisenstein_e 4 t * eisenstein_e 6 t) /
                           modular_discriminant t`;
                   `N:num`] SUMS_DILATE) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO] THEN
    SUBGOAL_THEN `nome (&1) t = nome (&N) t pow N` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM QNOME_1_POW]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_POW_POW] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[DIVIDES_DIV_MULT; MULT_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&N:real`;
    `\t. nome (&1) t *
        (eisenstein_e 4 t * eisenstein_e 6 t) / modular_discriminant t`;
    `\t. Cx(&12 * &N pow 2) * wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) /
         (Cx(&2) * Cx pi * ii) pow 2`;
    `\m. if N divides m then Cx((a:num->real)(m DIV N)) else Cx(&0)`;
    `b:num->complex`] QEXPANSION_MUL) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1] THEN DISCH_TAC THEN
  EXISTS_TAC
   `\n. --vsum(0..n) (\i. (if N divides i then Cx((a:num->real)(i DIV N))
                           else Cx(&0)) * (b:num->complex)(n - i))` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC ZCYCLO_NEG THEN
    MATCH_MP_TAC ZCYCLO_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC ZCYCLO_MUL THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[ZCYCLO_INTEGER; ZCYCLO_NUM];
    ALL_TAC] THEN
  X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SERIES_NEG) THEN
  SUBGOAL_THEN
   `Cx(&31104 * &N pow 2) * nome (&1) t *
    fricke_function (&r / &N,&s / &N) t =
    --((nome (&1) t *
        (eisenstein_e 4 t * eisenstein_e 6 t) / modular_discriminant t) *
       (Cx(&12 * &N pow 2) * wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) /
        (Cx(&2) * Cx pi * ii) pow 2))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FRICKE_FUNCTION_EISNORM; FST; SND] THEN
    SUBGOAL_THEN
     `Cx(&r / &N) * t + Cx(&s / &N) = (Cx(&r) * t + Cx(&s)) / Cx(&N)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_DIV] THEN UNDISCH_TAC `~(N = 0)` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[CX_MUL; CX_POW] THEN
    MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
    MP_TAC COMPLEX_POW_II_2 THEN
    MP_TAC(SPEC `t:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  REWRITE_TAC[COMPLEX_MUL_LNEG]);;

(* ------------------------------------------------------------------------- *)
(* Every a in (1/N) Z^2 off Z^2 reduces to a torsion representative: for     *)
(* integers r, s not both divisible by N, f_(r/N,s/N) = f_(r'/N,s'/N) with   *)
(* r' = r rem N, s' = s rem N (FRICKE_FUNCTION_TORSION_REDUCE, by            *)
(* FRICKE_FUNCTION_SHIFT).                                                   *)
(* ------------------------------------------------------------------------- *)

let INTEGER_REAL_OF_INT_DIV_NUM = prove
 (`!N x. ~(N = 0) ==> (integer(real_of_int x / &N) <=> (&N:int) divides x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[int_divides] THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> EXISTS_TAC `int_of_real(real_of_int x / &N)` THEN
      MP_TAC(GEN_REWRITE_RULE I [int_rep] th)) THEN
    REWRITE_TAC[int_eq; int_mul_th; int_of_num_th] THEN
    UNDISCH_TAC `~(N = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST1_TAC) THEN
    REWRITE_TAC[int_mul_th; int_of_num_th] THEN
    SUBGOAL_THEN `(&N * real_of_int k) / &N = real_of_int k` SUBST1_TAC THENL
     [UNDISCH_TAC `~(N = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
      CONV_TAC REAL_FIELD;
      REWRITE_TAC[INTEGER_REAL_OF_INT]]]);;

let FRICKE_FUNCTION_TORSION_REDUCE = prove
 (`!N r s.
        ~(N = 0) /\ ~((&N:int) divides r /\ (&N:int) divides s)
        ==> num_of_int(r rem &N) < N /\ num_of_int(s rem &N) < N /\
            ~(num_of_int(r rem &N) = 0 /\ num_of_int(s rem &N) = 0) /\
            !t. t IN upper_halfplane
                ==> fricke_function (real_of_int r / &N,real_of_int s / &N) t =
                    fricke_function (&(num_of_int(r rem &N)) / &N,
                                     &(num_of_int(s rem &N)) / &N) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:int`; `&N:int`] INT_DIVISION) THEN
  MP_TAC(SPECL [`s:int`; `&N:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&(num_of_int(r rem &N)) = r rem &N /\
                &(num_of_int(s rem &N)) = s rem &N`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((&N:int) divides (r rem &N) <=> (&N:int) divides r) /\
    ((&N:int) divides (s rem &N) <=> (&N:int) divides s)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `~((&N:int) divides r /\ (&N:int) divides s)` THEN
    UNDISCH_TAC `(&N:int) divides (r rem &N) <=> (&N:int) divides r` THEN
    UNDISCH_TAC `(&N:int) divides (s rem &N) <=> (&N:int) divides s` THEN
    ASM_REWRITE_TAC[INTEGER_RULE `!n:int. n divides &0`] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(num_of_int(r rem &N)) = real_of_int(r rem &N) /\
    &(num_of_int(s rem &N)) = real_of_int(s rem &N)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th]; ALL_TAC] THEN
  SUBGOAL_THEN
   `real_of_int r / &N = real_of_int(r rem &N) / &N + real_of_int(r div &N) /\
    real_of_int s / &N = real_of_int(s rem &N) / &N + real_of_int(s div &N)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th] THEN
    UNDISCH_TAC `~(N = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC FRICKE_FUNCTION_SHIFT THEN
  ASM_REWRITE_TAC[INTEGER_REAL_OF_INT] THEN
  ASM_SIMP_TAC[INTEGER_REAL_OF_INT_DIV_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Consequences: the expansion for all integers r, s not both divisible by N *)
(* (FRICKE_FUNCTION_QEXPANSION_INTEGRAL_INT); at every cusp, since f_a(A t)  *)
(* = f_(a A)(t) and a A lies in (1/N) Z^2 off Z^2 for A in SL2(Z)            *)
(* (FRICKE_FUNCTION_CUSP_QEXPANSION_INTEGRAL); the holomorphy of f_a on the  *)
(* upper half plane (FRICKE_FUNCTION_HOLOMORPHIC, from                       *)
(* QEXPANSION_HOLOMORPHIC), and q f_a(A t) is bounded at infinity, a pole of *)
(* order at most N in q_N at every cusp (FRICKE_FUNCTION_CUSP_BOUNDED).      *)
(* ------------------------------------------------------------------------- *)

let FRICKE_FUNCTION_QEXPANSION_INTEGRAL_INT = prove
 (`!N r s. ~(N = 0) /\ ~((&N:int) divides r /\ (&N:int) divides s)
           ==> ?c. (!n. zcyclo N (c n)) /\
                   !t. t IN upper_halfplane
                       ==> ((\n. c n * nome (&N) t pow n) sums
                            (Cx(&31104 * &N pow 2) * nome (&1) t *
                             fricke_function (real_of_int r / &N,
                                              real_of_int s / &N) t))
                           (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `r:int`; `s:int`] FRICKE_FUNCTION_TORSION_REDUCE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `num_of_int(r rem &N)`; `num_of_int(s rem &N)`]
         FRICKE_FUNCTION_QEXPANSION_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:num->complex` THEN ASM_SIMP_TAC[]);;

let FRICKE_FUNCTION_CUSP_QEXPANSION_INTEGRAL = prove
 (`!N r s A.
        ~(N = 0) /\ ~((&N:int) divides r /\ (&N:int) divides s) /\
            A IN group_carrier modular_group
        ==> ?c. (!n. zcyclo N (c n)) /\
                !t. t IN upper_halfplane
                    ==> ((\n. c n * nome (&N) t pow n) sums
                         (Cx(&31104 * &N pow 2) * nome (&1) t *
                          fricke_function (real_of_int r / &N,
                                           real_of_int s / &N)
                                          (fractional_linear A t))) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `r * (A:mat2)$1$1 + s * A$2$1`;
                `r * (A:mat2)$1$2 + s * A$2$2`]
         FRICKE_FUNCTION_QEXPANSION_INTEGRAL_INT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((&N:int) divides r /\ (&N:int) divides s)` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN
    UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
    SPEC_TAC(`A:mat2`,`A:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->complex` THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `t:complex` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FRICKE_FUNCTION_SL2Z] THEN
  SUBGOAL_THEN
   `fricke_index_act (real_of_int r / &N,real_of_int s / &N) A =
    (real_of_int(r * A$1$1 + s * A$2$1) / &N,
     real_of_int(r * A$1$2 + s * A$2$2) / &N)`
  SUBST1_TAC THENL
   [REWRITE_TAC[fricke_index_act; PAIR_EQ; int_add_th; int_mul_th] THEN
    UNDISCH_TAC `~(N = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[]]);;

let CX_31104_NZ = prove
 (`!N. ~(N = 0) ==> ~(Cx(&31104 * &N pow 2) = Cx(&0))`,
  REWRITE_TAC[CX_INJ; REAL_ENTIRE; REAL_POW_EQ_0; REAL_OF_NUM_EQ] THEN
  ARITH_TAC);;

let FRICKE_FUNCTION_HOLOMORPHIC = prove
 (`!N r s. ~(N = 0) /\ ~((&N:int) divides r /\ (&N:int) divides s)
           ==> (fricke_function (real_of_int r / &N,real_of_int s / &N))
               holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `r:int`; `s:int`]
         FRICKE_FUNCTION_QEXPANSION_INTEGRAL_INT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(\t. Cx(&31104 * &N pow 2) * nome (&1) t *
         fricke_function (real_of_int r / &N,real_of_int s / &N) t)
    holomorphic_on upper_halfplane`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QEXPANSION_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`&N:real`; `c:num->complex`] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1];
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
  EXISTS_TAC
   `\t. (Cx(&31104 * &N pow 2) * nome (&1) t *
         fricke_function (real_of_int r / &N,real_of_int s / &N) t) /
        (Cx(&31104 * &N pow 2) * nome (&1) t)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`&1:real`; `t:complex`] NOME_NZ) THEN
    MP_TAC(SPEC `N:num` CX_31104_NZ) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[COMPLEX_ENTIRE; NOME_NZ; CX_31104_NZ] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_QNOME]]);;

let FRICKE_FUNCTION_CUSP_BOUNDED = prove
 (`!N r s A.
        ~(N = 0) /\ ~((&N:int) divides r /\ (&N:int) divides s) /\
            A IN group_carrier modular_group
        ==> bounded_at_infinity
             (\t. nome (&1) t *
                  fricke_function (real_of_int r / &N,real_of_int s / &N)
                                  (fractional_linear A t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `r:int`; `s:int`; `A:mat2`]
         FRICKE_FUNCTION_CUSP_QEXPANSION_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `bounded_at_infinity
     (\t. Cx(&31104 * &N pow 2) * nome (&1) t *
          fricke_function (real_of_int r / &N,real_of_int s / &N)
                          (fractional_linear A t))`
  MP_TAC THENL
   [MATCH_MP_TAC QEXPANSION_BOUNDED THEN
    MAP_EVERY EXISTS_TAC [`&N:real`; `c:num->complex`] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(Cx(&31104 * &N pow 2))` o
    MATCH_MP BOUNDED_AT_INFINITY_CMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `t:complex` THEN REWRITE_TAC[] THEN
  MP_TAC(SPEC `N:num` CX_31104_NZ) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The level-N structure package with integrality                            *)
(* (LEVEL_N_STRUCTURE_PACKAGE_INTEGRAL): for a = (r/N, s/N) off Z^2, f_a is  *)
(* holomorphic on the upper half plane, invariant under Gamma(N), and at     *)
(* every cusp 31104 N^2 q f_a(A t) is a power series in q_N with             *)
(* coefficients in Z[zeta_N].                                                *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_STRUCTURE_PACKAGE_INTEGRAL = prove
 (`!N r s.
        ~(N = 0) /\ ~((&N:int) divides r /\ (&N:int) divides s)
        ==> fricke_function (real_of_int r / &N,real_of_int s / &N)
            holomorphic_on upper_halfplane /\
            (!A t. A IN principal_congruence_subgroup N /\ t IN upper_halfplane
                   ==> fricke_function (real_of_int r / &N,real_of_int s / &N)
                                       (fractional_linear A t) =
                       fricke_function (real_of_int r / &N,real_of_int s / &N)
                                       t) /\
            (!A. A IN group_carrier modular_group
                 ==> ?c. (!n. zcyclo N (c n)) /\
                         !t. t IN upper_halfplane
                             ==> ((\n. c n * nome (&N) t pow n) sums
                                  (Cx(&31104 * &N pow 2) * nome (&1) t *
                                   fricke_function (real_of_int r / &N,
                                                    real_of_int s / &N)
                                                   (fractional_linear A t)))
                                                       (from 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FRICKE_FUNCTION_HOLOMORPHIC;
               FRICKE_FUNCTION_CUSP_QEXPANSION_INTEGRAL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_FUNCTION_GAMMAN THEN
  ASM_SIMP_TAC[INTEGER_REAL_OF_INT_DIV_NUM]);;
the_interface := mf_frickeint_saved_interface;;
