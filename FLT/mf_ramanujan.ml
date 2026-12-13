(* ========================================================================= *)
(* Hecke eigenforms, integrality of tau, and Ramanujan's congruence mod 691. *)
(*                                                                           *)
(* The divisor sums satisfy the Hecke relation                               *)
(*   sum_{e | (n,N)} e^s sigma_s(nN/e^2) = sigma_s(n) sigma_s(N)             *)
(* (DSIGMA_HECKE, by an explicit gcd bijection), so E_k is an eigenform of   *)
(* every T_n with eigenvalue sigma_{k-1}(n) (HECKE_EISNORM). For any         *)
(* normalized eigenform the eigenvalues are the coefficients, which are      *)
(* multiplicative and satisfy the recursion at prime powers                  *)
(* (HECKE_EIGENFORM_QCOEFF, HECKE_EIGENFORM_MULTIPLICATIVE).                 *)
(*                                                                           *)
(* zqexp f says that f has a q-expansion with integer coefficients; this is  *)
(* closed under sums, products and integer multiples. With E4 = 1 + 240 F    *)
(* and E6 = 1 - 504 G,                                                       *)
(*   Delta = (3 E4 - 2 E6 - 1)/1728 + 100 F^2 + 8000 F^3 - 147 G^2,          *)
(* and 12 divides 5 sigma_3(n) + 7 sigma_5(n), so Delta has integral         *)
(* coefficients (ZQEXP_DELTA) and tauz n is tau(n) as an integer (TAUZ).     *)
(*                                                                           *)
(* The cusp form E12 - E4 E8 equals (eisconst 12 - 720) Delta. With          *)
(* tau(2) = -24, its coefficient of q^2 gives eisconst 12 = 65520/691        *)
(* (EISCONST_12) and zeta(12) = 691 pi^12 / 638512875 (ZETA_12), and then    *)
(* Ramanujan's congruence tau(n) == sigma_11(n) (mod 691) (RAMANUJAN_691).   *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 43 theorems of this file are kept.  *)

needs "FLT/mf_hecke.ml";;
let mf_ramanujan_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Hecke relation for divisor sums.                                      *)
(* ------------------------------------------------------------------------- *)

let GCD_COPRIME_FACTORS = prove
 (`!x y. ~(y = 0)
         ==> ?x1 y1. ~(gcd(x,y) = 0) /\ x = gcd(x,y) * x1 /\
                     y = gcd(x,y) * y1 /\ coprime(x1,y1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `y:num`] GCD_COPRIME_EXISTS) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  ASM_REWRITE_TAC[GCD_ZERO] THEN MESON_TAC[MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Functions with integral q-expansions.                                     *)
(* ------------------------------------------------------------------------- *)

let zqexp = new_definition
 `zqexp f <=>
    ?a. (!n. integer(a n)) /\
        !z. z IN upper_halfplane
            ==> ((\n. Cx(a n) * nome (&1) z pow n) sums f z) (from 0)`;;

let ZQEXP_SERIES = prove
 (`!f c. (!n. ?x. integer x /\ c n = Cx x) /\
         (!z. z IN upper_halfplane
          ==> ((\n. c n * nome (&1) z pow n) sums f z) (from 0))
         ==> zqexp f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[zqexp] THEN
  EXISTS_TAC `\n. Re((c:num->complex) n)` THEN
  SUBGOAL_THEN `!n. integer(Re((c:num->complex) n)) /\ Cx(Re(c n)) = c n`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC o
      SPEC `n:num`) THEN
    ASM_REWRITE_TAC[RE_CX];
    ASM_REWRITE_TAC[ETA_AX]]);;

let ZQEXP_MODULAR_FORM = prove
 (`!k f. modular_form k (group_carrier modular_group) f /\
         (!n. ?x. integer x /\ qcoefficient (&1) f n = Cx x)
         ==> zqexp f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ZQEXP_SERIES THEN
  EXISTS_TAC `qcoefficient (&1) f` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULAR_FORM_LEVEL_ONE_QEXPANSION THEN
  EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]);;

let ZQEXP_QCOEFF = prove
 (`!f. zqexp f ==> !n. ?x. integer x /\ qcoefficient (&1) f n = Cx x`,
  GEN_TAC THEN REWRITE_TAC[zqexp] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `qcoefficient (&1) f = \n. Cx((a:num->real) n)` SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN ASM_REWRITE_TAC[REAL_LT_01];
    GEN_TAC THEN EXISTS_TAC `(a:num->real) n` THEN ASM_REWRITE_TAC[]]);;

let ZQEXP_EQ = prove
 (`!f g. zqexp f /\ (!z. z IN upper_halfplane ==> f z = g z) ==> zqexp g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zqexp] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  EXISTS_TAC `a:num->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o C MATCH_MP (ASSUME `z IN upper_halfplane`))
  THEN
  ASM_SIMP_TAC[]);;

let ZQEXP_ADD = prove
 (`!f g. zqexp f /\ zqexp g ==> zqexp (\z. f z + g z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zqexp] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\n. (a:num->real) n + b n` THEN
  ASM_SIMP_TAC[INTEGER_ADD; CX_ADD; COMPLEX_ADD_RDISTRIB] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_ADD THEN ASM_SIMP_TAC[]);;

let ZQEXP_SUB = prove
 (`!f g. zqexp f /\ zqexp g ==> zqexp (\z. f z - g z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zqexp] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\n. (a:num->real) n - b n` THEN
  ASM_SIMP_TAC[INTEGER_SUB; CX_SUB; COMPLEX_SUB_RDISTRIB] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_SUB THEN ASM_SIMP_TAC[]);;

let ZQEXP_CMUL = prove
 (`!c f. integer c /\ zqexp f ==> zqexp (\z. Cx c * f z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zqexp] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\n. c * (a:num->real) n` THEN
  ASM_SIMP_TAC[INTEGER_MUL; CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  ASM_SIMP_TAC[]);;

let ZQEXP_MUL = prove
 (`!f g. zqexp f /\ zqexp g ==> zqexp (\z. f z * g z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[zqexp] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\n. sum(0..n) (\i. (a:num->real) i * b(n - i))` THEN
  ASM_SIMP_TAC[INTEGER_SUM; INTEGER_MUL] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`&1`; `f:complex->complex`; `g:complex->complex`;
                 `\n. Cx((a:num->real) n)`; `\n. Cx((b:num->real) n)`]
    QEXPANSION_MUL) THEN
  ASM_SIMP_TAC[REAL_LT_01] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM CX_MUL; VSUM_CX]);;

(* ------------------------------------------------------------------------- *)
(* Shifting off the constant term of a q-series.                             *)
(* ------------------------------------------------------------------------- *)

let SUMS_QNOME_CONST = prove
 (`!c h z. ((\n. (if n = 0 then c else Cx(&0)) * nome h z pow n) sums c)
           (from 0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\n. (if n = 0 then c else Cx(&0)) * nome h z pow n`;
                 `{0}`; `from 0`] SERIES_FINITE_SUPPORT) THEN
  SUBGOAL_THEN `{0} INTER from 0 = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; IN_FROM] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_SING; IN_SING; VSUM_SING; complex_pow;
              COMPLEX_MUL_RID] THEN
  ANTS_TAC THENL
   [SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]; REWRITE_TAC[]]);;

let SUMS_QNOME_SHIFT_DIV = prove
 (`!c d l h z.
        ((\n. c n * nome h z pow n) sums l) (from 0)
        ==> ((\n. (if n = 0 then Cx(&0) else c n / d) * nome h z pow n)
             sums ((l - c 0) / d)) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(c:num->complex) 0`; `h:real`; `z:complex`]
    SUMS_QNOME_CONST) THEN
  UNDISCH_TAC `((\n. c n * nome h z pow n) sums l) (from 0)` THEN
  REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP SERIES_SUB) THEN
  DISCH_THEN(MP_TAC o SPEC `d:complex` o MATCH_MP SERIES_COMPLEX_DIV) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] SUMS_EQ)) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[COMPLEX_SUB_REFL; complex_div; COMPLEX_MUL_LZERO];
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Delta has integral q-expansion: with E4 = 1 + 240 F and E6 = 1 - 504 G,   *)
(*   Delta = (3 E4 - 2 E6 - 1)/1728 + 100 F^2 + 8000 F^3 - 147 G^2,          *)
(* and the first term has coefficients (5 sigma_3(n) + 7 sigma_5(n)) / 12.   *)
(* ------------------------------------------------------------------------- *)

let EISNCOEFF_6 = prove
 (`!n. eisncoeff 6 n =
       if n = 0 then Cx(&1) else --Cx(&504 * &(divisor_sum 5 n))`,
  REWRITE_TAC[eisncoeff; EISCONST_6; CX_MUL; COMPLEX_MUL_LNEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let DIVIDES_12_SIGMA_3_5 = prove
 (`!n. ~(n = 0) ==> 12 divides 5 * divisor_sum 3 n + 7 * divisor_sum 5 n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!d. 12 divides 5 * d EXP 3 + 7 * d EXP 5` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[DIVIDES_MOD] THEN
    SUBGOAL_THEN
     `(5 * d EXP 3 + 7 * d EXP 5) MOD 12 =
      (5 * (d MOD 12) EXP 3 + 7 * (d MOD 12) EXP 5) MOD 12`
    SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
      ONCE_REWRITE_TAC[GSYM MOD_MULT_RMOD] THEN REWRITE_TAC[MOD_EXP_MOD];
      ALL_TAC] THEN
    SUBGOAL_THEN `d MOD 12 < 12` MP_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC(`d MOD 12`,`r:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[divisor_sum; GSYM NSUM_LMUL] THEN
  ASM_SIMP_TAC[GSYM NSUM_ADD; FINITE_DIVISORS] THEN
  MATCH_MP_TAC DIVIDES_NSUM THEN ASM_SIMP_TAC[FINITE_DIVISORS]);;

let ZQEXP_EISNORM_4 = prove
 (`zqexp (eisenstein_e 4)`,
  MATCH_MP_TAC ZQEXP_MODULAR_FORM THEN EXISTS_TAC `4` THEN
  SIMP_TAC[EISNORM_MODULAR_FORM; QCOEFF_EISNORM; ARITH] THEN
  GEN_TAC THEN REWRITE_TAC[EISNCOEFF_4_8] THEN COND_CASES_TAC THEN
  REWRITE_TAC[CX_INJ; REAL_OF_NUM_MUL] THEN MESON_TAC[INTEGER_CLOSED]);;

let ZQEXP_EISNORM_6 = prove
 (`zqexp (eisenstein_e 6)`,
  MATCH_MP_TAC ZQEXP_MODULAR_FORM THEN EXISTS_TAC `6` THEN
  SIMP_TAC[EISNORM_MODULAR_FORM; QCOEFF_EISNORM; ARITH] THEN
  GEN_TAC THEN REWRITE_TAC[EISNCOEFF_6] THEN COND_CASES_TAC THEN
  REWRITE_TAC[GSYM CX_NEG; CX_INJ; REAL_OF_NUM_MUL] THEN
  MESON_TAC[INTEGER_CLOSED]);;

let ZQEXP_EISNORM_4_F = prove
 (`zqexp (\z. (eisenstein_e 4 z - Cx(&1)) / Cx(&240))`,
  MATCH_MP_TAC ZQEXP_SERIES THEN
  EXISTS_TAC `\n. if n = 0 then Cx(&0) else eisncoeff 4 n / Cx(&240)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[EISNCOEFF_4_8] THEN COND_CASES_TAC THENL
     [MESON_TAC[INTEGER_CLOSED]; ALL_TAC] THEN
    EXISTS_TAC `&(divisor_sum 3 n)` THEN
    REWRITE_TAC[INTEGER_CLOSED; GSYM CX_DIV; CX_INJ] THEN
    CONV_TAC REAL_FIELD;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`eisncoeff 4`; `Cx(&240)`; `eisenstein_e 4 z`; `&1`;
                   `z:complex`] SUMS_QNOME_SHIFT_DIV) THEN
    ASM_SIMP_TAC[EISNORM_QEXPANSION; ARITH; EISNCOEFF_0]]);;

let ZQEXP_EISNORM_6_G = prove
 (`zqexp (\z. (eisenstein_e 6 z - Cx(&1)) / --Cx(&504))`,
  MATCH_MP_TAC ZQEXP_SERIES THEN
  EXISTS_TAC `\n. if n = 0 then Cx(&0) else eisncoeff 6 n / --Cx(&504)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[EISNCOEFF_6] THEN COND_CASES_TAC THENL
     [MESON_TAC[INTEGER_CLOSED]; ALL_TAC] THEN
    EXISTS_TAC `&(divisor_sum 5 n)` THEN
    REWRITE_TAC[INTEGER_CLOSED; GSYM CX_NEG; GSYM CX_DIV; CX_INJ] THEN
    CONV_TAC REAL_FIELD;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`eisncoeff 6`; `--Cx(&504)`; `eisenstein_e 6 z`; `&1`;
                   `z:complex`] SUMS_QNOME_SHIFT_DIV) THEN
    ASM_SIMP_TAC[EISNORM_QEXPANSION; ARITH; EISNCOEFF_0]]);;

let ZQEXP_EISNORM_4_6_H = prove
 (`zqexp
  (\z. (Cx(&3) * eisenstein_e 4 z - Cx(&2) * eisenstein_e 6 z - Cx(&1)) /
              Cx(&1728))`,
  MATCH_MP_TAC ZQEXP_SERIES THEN
  EXISTS_TAC `\n. if n = 0 then Cx(&0)
                  else (Cx(&3) * eisncoeff 4 n - Cx(&2) * eisncoeff 6 n) /
                       Cx(&1728)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[EISNCOEFF_4_8; EISNCOEFF_6] THEN
    COND_CASES_TAC THENL [MESON_TAC[INTEGER_CLOSED]; ALL_TAC] THEN
    MP_TAC(SPEC `n:num` DIVIDES_12_SIGMA_3_5) THEN
    ASM_REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` MP_TAC) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL;
                GSYM REAL_OF_NUM_ADD] THEN
    DISCH_TAC THEN EXISTS_TAC `&q` THEN REWRITE_TAC[INTEGER_CLOSED] THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_SUB; GSYM CX_DIV;
                CX_INJ] THEN
    UNDISCH_TAC
     `&5 * &(divisor_sum 3 n) + &7 * &(divisor_sum 5 n) = &12 * &q` THEN
    CONV_TAC REAL_FIELD;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\n. Cx(&3) * eisncoeff 4 n - Cx(&2) * eisncoeff 6 n`; `Cx(&1728)`;
      `Cx(&3) * eisenstein_e 4 z -
          Cx(&2) * eisenstein_e 6 z`; `&1`; `z:complex`]
     SUMS_QNOME_SHIFT_DIV) THEN
    REWRITE_TAC[EISNCOEFF_0; COMPLEX_MUL_RID] THEN
    REWRITE_TAC[GSYM CX_SUB; REAL_ARITH `&3 - &2 = &1`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`4`; `z:complex`] EISNORM_QEXPANSION) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(MP_TAC o SPEC `Cx(&3)` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
    MP_TAC(ISPECL [`6`; `z:complex`] EISNORM_QEXPANSION) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(MP_TAC o SPEC `Cx(&2)` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
    REWRITE_TAC[IMP_IMP] THEN ONCE_REWRITE_TAC[CONJ_SYM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SERIES_SUB) THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ_ALT] SUMS_EQ)) THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;

let DELTA_INTEGRAL_DECOMP = prove
 (`!z. z IN upper_halfplane
       ==> modular_discriminant z =
           (Cx(&3) * eisenstein_e 4 z - Cx(&2) * eisenstein_e 6 z - Cx(&1)) /
           Cx(&1728) +
           Cx(&100) * ((eisenstein_e 4 z - Cx(&1)) / Cx(&240)) *
                      ((eisenstein_e 4 z - Cx(&1)) / Cx(&240)) +
           Cx(&8000) * ((eisenstein_e 4 z - Cx(&1)) / Cx(&240)) *
                       ((eisenstein_e 4 z - Cx(&1)) / Cx(&240)) *
                       ((eisenstein_e 4 z - Cx(&1)) / Cx(&240)) -
           Cx(&147) * ((eisenstein_e 6 z - Cx(&1)) / --Cx(&504)) *
                      ((eisenstein_e 6 z - Cx(&1)) / --Cx(&504))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
  CONV_TAC COMPLEX_FIELD);;

let ZQEXP_DELTA = prove
 (`zqexp modular_discriminant`,
  MATCH_MP_TAC ZQEXP_EQ THEN
  EXISTS_TAC
   `\z. (Cx(&3) * eisenstein_e 4 z - Cx(&2) * eisenstein_e 6 z - Cx(&1)) /
        Cx(&1728) +
        Cx(&100) * ((eisenstein_e 4 z - Cx(&1)) / Cx(&240)) *
                   ((eisenstein_e 4 z - Cx(&1)) / Cx(&240)) +
        Cx(&8000) * ((eisenstein_e 4 z - Cx(&1)) / Cx(&240)) *
                    ((eisenstein_e 4 z - Cx(&1)) / Cx(&240)) *
                    ((eisenstein_e 4 z - Cx(&1)) / Cx(&240)) -
        Cx(&147) * ((eisenstein_e 6 z - Cx(&1)) / --Cx(&504)) *
                   ((eisenstein_e 6 z - Cx(&1)) / --Cx(&504))` THEN
  SIMP_TAC[DELTA_INTEGRAL_DECOMP] THEN
  REPEAT((MATCH_MP_TAC ZQEXP_ADD ORELSE MATCH_MP_TAC ZQEXP_SUB ORELSE
          MATCH_MP_TAC ZQEXP_CMUL ORELSE MATCH_MP_TAC ZQEXP_MUL) THEN
         REWRITE_TAC[INTEGER_CLOSED] THEN TRY CONJ_TAC) THEN
  REWRITE_TAC[ZQEXP_EISNORM_4_F; ZQEXP_EISNORM_6_G; ZQEXP_EISNORM_4_6_H]);;

let RTAU_INTEGER = prove
 (`!n. ?x. integer x /\ rtau n = Cx x`,
  REWRITE_TAC[rtau] THEN MATCH_MP_TAC ZQEXP_QCOEFF THEN
  REWRITE_TAC[ZQEXP_DELTA]);;

let tauz = new_definition
 `tauz n = int_of_real(Re(rtau n))`;;

let TAUZ = prove
 (`!n. rtau n = Cx(real_of_int(tauz n))`,
  GEN_TAC THEN REWRITE_TAC[tauz] THEN
  X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC (SPEC `n:num` RTAU_INTEGER) THEN
  ASM_REWRITE_TAC[RE_CX] THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[int_rep]);;

(* ------------------------------------------------------------------------- *)
(* tau(2) = -24, from 1728 Delta = E4 E8 - E6^2.                             *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_EISNORM_4_8 = prove
 (`modular_form 12 (group_carrier modular_group)
  (\z. eisenstein_e 4 z * eisenstein_e 8 z)`,
  SUBST1_TAC(ARITH_RULE `12 = 4 + 8`) THEN
  MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN
  SIMP_TAC[EISNORM_MODULAR_FORM; ETA_AX; ARITH]);;

let RTAU_2 = prove
 (`rtau 2 = --Cx(&24)`,
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. Cx(&1728) * modular_discriminant z) =
    qcoefficient (&1)
        (\z. eisenstein_e 4 z * eisenstein_e 8 z -
         eisenstein_e 6 z * eisenstein_e 6 z)`
  MP_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    SIMP_TAC[MODULAR_DISCRIMINANT_EISENSTEIN_E] THEN
    SIMP_TAC[GSYM EISNORM_4_SQUARED] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`12`; `\z. eisenstein_e 4 z * eisenstein_e 8 z`;
                 `\z. eisenstein_e 6 z * eisenstein_e 6 z`]
                 QCOEFF_LEVEL_ONE_SUB)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_EISNORM_4_8] THEN
    SUBST1_TAC(ARITH_RULE `12 = 6 + 6`) THEN
    MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN
    SIMP_TAC[EISNORM_MODULAR_FORM; ETA_AX; ARITH];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`12`; `Cx(&1728)`; `modular_discriminant`]
         QCOEFF_LEVEL_ONE_CMUL) THEN
  REWRITE_TAC[MODULAR_FORM_DELTA] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o C AP_THM `2`) THEN
  SIMP_TAC[QCOEFF_EISNORM_MUL; ARITH] THEN
  REWRITE_TAC[GSYM rtau; VSUM_NUMSEG_012] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EISNCOEFF_0; EISNCOEFF_1; EISNCOEFF_2; EISCONST_4;
              EISCONST_6; EISCONST_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_FIELD);;

let TAUZ_2 = prove
 (`tauz 2 = -- &24`,
  MP_TAC(SPEC `2` TAUZ) THEN REWRITE_TAC[RTAU_2] THEN
  REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN
  ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_neg_th; int_of_num_th] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Ramanujan's congruence tau(n) == sigma_11(n) (mod 691).                   *)
(* ------------------------------------------------------------------------- *)

let ZQEXP_EISNORM_8 = prove
 (`zqexp (eisenstein_e 8)`,
  MATCH_MP_TAC ZQEXP_MODULAR_FORM THEN EXISTS_TAC `8` THEN
  SIMP_TAC[EISNORM_MODULAR_FORM; QCOEFF_EISNORM; ARITH] THEN
  GEN_TAC THEN REWRITE_TAC[EISNCOEFF_4_8] THEN COND_CASES_TAC THEN
  REWRITE_TAC[CX_INJ; REAL_OF_NUM_MUL] THEN MESON_TAC[INTEGER_CLOSED]);;
the_interface := mf_ramanujan_saved_interface;;
