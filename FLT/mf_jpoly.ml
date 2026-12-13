(* ========================================================================= *)
(* Level-one modular functions are polynomials in j. A modular function of   *)
(* level one with a pole of order at most m at the cusp is a holomorphic f   *)
(* on the upper half-plane with f(A z) = f(z) for A in SL2(Z) and q^m f      *)
(* bounded at infinity.                                                      *)
(*                                                                           *)
(*   LEVEL_ONE_MODULAR_FUNCTION_POLY_J: these f are exactly the polynomials  *)
(*   sum_(i<=m) c_i j^i on the upper half-plane; JINV_POLY_UNIQUE: the c_i   *)
(*   are unique.                                                             *)
(*                                                                           *)
(*   LEVEL_ONE_MODULAR_FUNCTION_POLY_J_INTEGRAL: q^m f has an integral       *)
(*   q-expansion exactly when the c_i are integers.                          *)
(*                                                                           *)
(*   LEVEL_ONE_MODFUN_POLY_J: if f Delta^m is in M_(12m)(SL2(Z)), then       *)
(*   f = sum_(i<=m) c_i j^i with c_m the constant coefficient of             *)
(*   f Delta^m; LEVEL_ONE_MODFUN_POLY_J_INTEGRAL with integer c_i;           *)
(*   JINV_POLY_MODULAR_FORM: the converse.                                   *)
(*                                                                           *)
(* Proofs. Induction on m. For m = 0, f is a constant                        *)
(* (LEVEL_ONE_WEIGHT_ZERO_CONST). For m + 1, with a the constant coefficient *)
(* of f Delta^(m+1), f Delta^(m+1) - a E4^(3m+3) is a cusp form whose        *)
(* quotient by Delta is (f - a j^(m+1)) Delta^m (LEVEL_ONE_MODFUN_STEP,      *)
(* CUSP_FORM_DIV_DELTA, j = E4^3/Delta). Division of an integral cusp form   *)
(* by Delta keeps integral coefficients (ZQEXP_CUSP_FORM_DIV_DELTA, by       *)
(* ZMULTIPLE_DELTA_DIV with m = 1). Uniqueness: q j tends to 1 at infinity   *)
(* (QJ_LIMIT), so j is unbounded and takes infinitely many values            *)
(* (INFINITE_IMAGE_JINV), and a polynomial with infinitely many roots is     *)
(* zero (COMPLEX_POLYFUN_FINITE_ROOTS). For a modular function f, f Delta^m  *)
(* = (q^m f) (Delta/q)^m is a modular form (MODULAR_FUNCTION_DELTA_POW), and *)
(* conversely q^m j^i = q^(m-i) (q j)^i for i <= m (QNOME_POW_JINV_POLY,     *)
(* QJ_BOUNDED, ZQEXP_QJ).                                                    *)
(* ========================================================================= *)

needs "FLT/mf_jexpansion.ml";;
let mf_jpoly_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Division of an integral cusp form by Delta keeps integral coefficients.   *)
(* ------------------------------------------------------------------------- *)

let ZQEXP_CUSP_FORM_DIV_DELTA = prove
 (`!k f. cusp_form k (group_carrier modular_group) f /\ 12 <= k /\ zqexp f
         ==> zqexp (\z. f z / modular_discriminant z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `modular_form (k - 12) (group_carrier modular_group)
      (\z. f z / modular_discriminant z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_DIV_DELTA THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) f =
    \n. vsum(0..n)
        (\i. rtau i *
         qcoefficient (&1) (\z. f z / modular_discriminant z) (n - i))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `qcoefficient (&1) f =
         qcoefficient (&1)
             (\z. modular_discriminant z *
              (\z. f z / modular_discriminant z) z)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`12`; `k - 12`; `modular_discriminant`;
                   `\z. (f:complex->complex) z / modular_discriminant z`]
           QCOEFF_LEVEL_ONE_MUL) THEN
    ASM_REWRITE_TAC[MODULAR_FORM_DELTA] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[rtau];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ZQEXP_QCOEFF) THEN
  ASM_REWRITE_TAC[GSYM ZMULTIPLE_ONE] THEN DISCH_TAC THEN
  MATCH_MP_TAC ZQEXP_MODULAR_FORM THEN EXISTS_TAC `k - 12` THEN
  ASM_REWRITE_TAC[GSYM ZMULTIPLE_ONE] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`&1:int`;
                 `qcoefficient (&1)
                     (\z. (f:complex->complex) z / modular_discriminant z)`;
                 `SUC n`] ZMULTIPLE_DELTA_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* One step of the reduction: if f Delta^(m+1) is a modular form of weight   *)
(* 12 (m + 1) with constant coefficient a, then f Delta^(m+1) - a E4^(3m+3)  *)
(* is a cusp form, and its quotient by Delta is (f - a j^(m+1)) Delta^m.     *)
(* ------------------------------------------------------------------------- *)

let LEVEL_ONE_MODFUN_STEP = prove
 (`!m f a.
        modular_form (12 * SUC m) (group_carrier modular_group)
            (\z. f z * modular_discriminant z pow SUC m) /\
        qcoefficient (&1) (\z. f z * modular_discriminant z pow SUC m) 0 = a
        ==> cusp_form (12 * SUC m) (group_carrier modular_group)
              (\z. f z * modular_discriminant z pow SUC m -
                   a * eisenstein_e 4 z pow (3 * SUC m)) /\
            modular_form (12 * m) (group_carrier modular_group)
              (\z. (f z - a * klein_j z pow SUC m) *
               modular_discriminant z pow m) /\
            (!z. z IN upper_halfplane
                 ==> (f z * modular_discriminant z pow SUC m -
                      a * eisenstein_e 4 z pow (3 * SUC m)) /
                          modular_discriminant z =
                     (f z - a * klein_j z pow SUC m) *
                         modular_discriminant z pow m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_form (12 * SUC m) (group_carrier modular_group)
       (\z. eisenstein_e 4 z pow (3 * SUC m))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `12 * SUC m = (3 * SUC m) * 4` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MODULAR_FORM_POW THEN
    SIMP_TAC[ETA_AX; EISNORM_MODULAR_FORM; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==>
        (f z * modular_discriminant z pow SUC m -
         a * eisenstein_e 4 z pow (3 * SUC m)) /
            modular_discriminant z =
            (f z - a * klein_j z pow SUC m) * modular_discriminant z pow m`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[klein_j; COMPLEX_POW_DIV; GSYM COMPLEX_POW_POW] THEN
    MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    REWRITE_TAC[complex_pow] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cusp_form (12 * SUC m) (group_carrier modular_group)
      (\z. f z * modular_discriminant z pow SUC m -
       a * eisenstein_e 4 z pow (3 * SUC m))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL
     [`12 * SUC m`;
      `\z. f z * modular_discriminant z pow SUC m -
          a * eisenstein_e 4 z pow (3 * SUC m)`]
     MODULAR_FORM_LEVEL_ONE_CUSP) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC MODULAR_FORM_SUB THEN ASM_SIMP_TAC[MODULAR_FORM_CMUL];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`12 * SUC m`; `\z. f z * modular_discriminant z pow SUC m`;
                   `\z. a * eisenstein_e 4 z pow (3 * SUC m)`]
           QCOEFF_LEVEL_ONE_SUB) THEN
    ASM_SIMP_TAC[MODULAR_FORM_CMUL] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`12 * SUC m`; `a:complex`;
                   `\z. eisenstein_e 4 z pow (3 * SUC m)`]
           QCOEFF_LEVEL_ONE_CMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`4`; `eisenstein_e 4`; `3 * SUC m`] QCOEFF_LEVEL_ONE_POW_0)
    THEN
    SIMP_TAC[EISNORM_MODULAR_FORM; ARITH; ETA_AX] THEN
    DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[QCOEFF_EISNORM; ARITH; eisncoeff; COMPLEX_POW_ONE] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
    [`12 * SUC m`;
     `\z. f z * modular_discriminant z pow SUC m -
         a * eisenstein_e 4 z pow (3 * SUC m)`]
    CUSP_FORM_DIV_DELTA) THEN
  ASM_REWRITE_TAC[ARITH_RULE `12 <= 12 * SUC m`;
                  ARITH_RULE `12 * SUC m - 12 = 12 * m`] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC MODULAR_FORM_EQ THEN
  ASM_REWRITE_TAC[SUBSET_REFL]);;

(* ------------------------------------------------------------------------- *)
(* If f Delta^m is a modular form of weight 12 m for SL2(Z), then f is a     *)
(* polynomial in j of degree at most m on the upper half-plane,              *)
(* whose coefficient of j^m is                                               *)
(* the constant coefficient of f Delta^m.                                    *)
(* ------------------------------------------------------------------------- *)

let LEVEL_ONE_MODFUN_POLY_J = prove
 (`!m f. modular_form (12 * m) (group_carrier modular_group)
  (\z. f z * modular_discriminant z pow m)
         ==> ?c. c m =
             qcoefficient (&1) (\z. f z * modular_discriminant z pow m) 0 /\
                 !z. z IN upper_halfplane
                     ==> f z = vsum (0..m) (\i. c i * klein_j z pow i)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; complex_pow; COMPLEX_MUL_RID; ETA_AX] THEN
    GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LEVEL_ONE_WEIGHT_ZERO_CONST) THEN
    DISCH_THEN(X_CHOOSE_TAC `a:complex`) THEN
    EXISTS_TAC `\i:num. (a:complex)` THEN
    ASM_SIMP_TAC[NUMSEG_SING; VSUM_SING; complex_pow; COMPLEX_MUL_RID] THEN
    SUBGOAL_THEN `qcoefficient (&1) f =
        qcoefficient (&1) (\z. a)` SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[];
      SIMP_TAC[QCOEFF_CONST; REAL_LT_01]];
    ALL_TAC] THEN
  X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
  ABBREV_TAC `a =
      qcoefficient (&1) (\z. f z * modular_discriminant z pow SUC m) 0` THEN
  MP_TAC(SPECL [`m:num`; `f:complex->complex`; `a:complex`]
    LEVEL_ONE_MODFUN_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\z. f z - a * klein_j z pow SUC m`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` (ASSUME_TAC o CONJUNCT2)) THEN
  EXISTS_TAC `\i. if i = SUC m then a else (c:num->complex) i` THEN
  REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vsum (0..m) (\i. (if i = SUC m then a else (c:num->complex) i) *
                     klein_j z pow i) =
    vsum (0..m) (\i. c i * klein_j z pow i)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    SIMP_TAC[ARITH_RULE `i <= m ==> ~(i = SUC m)`];
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* With integral coefficients: if moreover f Delta^m has integer             *)
(* q-coefficients, then f is a polynomial in j with integer coefficients.    *)
(* ------------------------------------------------------------------------- *)

let LEVEL_ONE_MODFUN_POLY_J_INTEGRAL = prove
 (`!m f. modular_form (12 * m) (group_carrier modular_group)
  (\z. f z * modular_discriminant z pow m) /\
         zqexp (\z. f z * modular_discriminant z pow m)
         ==> ?c. (!i. integer(c i)) /\
                 !z. z IN upper_halfplane
                     ==> f z = vsum (0..m) (\i. Cx(c i) * klein_j z pow i)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; complex_pow; COMPLEX_MUL_RID; ETA_AX] THEN
    GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0` o MATCH_MP ZQEXP_QCOEFF) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `a:complex` o
      MATCH_MP LEVEL_ONE_WEIGHT_ZERO_CONST) THEN
    SUBGOAL_THEN `qcoefficient (&1) f =
        qcoefficient (&1) (\z. a)` SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[QCOEFF_CONST; REAL_LT_01] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i:num. (x:real)` THEN
    ASM_SIMP_TAC[NUMSEG_SING; VSUM_SING; complex_pow; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  X_GEN_TAC `f:complex->complex` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `0` o MATCH_MP ZQEXP_QCOEFF) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`m:num`; `f:complex->complex`; `Cx x`]
    LEVEL_ONE_MODFUN_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `zqexp
       (\z. (f z - Cx x * klein_j z pow SUC m) * modular_discriminant z pow m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ZQEXP_EQ THEN
    EXISTS_TAC `\z. (f z * modular_discriminant z pow SUC m -
                     Cx x * eisenstein_e 4 z pow (3 * SUC m)) /
                         modular_discriminant z` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC ZQEXP_CUSP_FORM_DIV_DELTA THEN
    EXISTS_TAC `12 * SUC m` THEN
    ASM_REWRITE_TAC[ARITH_RULE `12 <= 12 * SUC m`] THEN
    MATCH_MP_TAC ZQEXP_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ZQEXP_CMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ZQEXP_POW THEN REWRITE_TAC[ETA_AX; ZQEXP_EISNORM_4];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\z. f z - Cx x * klein_j z pow SUC m`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i. if i = SUC m then x else (c:num->real) i` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vsum (0..m) (\i. Cx(if i = SUC m then x else (c:num->real) i) *
                     klein_j z pow i) =
    vsum (0..m) (\i. Cx(c i) * klein_j z pow i)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    SIMP_TAC[ARITH_RULE `i <= m ==> ~(i = SUC m)`];
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Conversely a polynomial in j of degree at most m times Delta^m is a       *)
(* modular form of weight 12 m, since j^i Delta^m = E4^(3 i) Delta^(m - i).  *)
(* ------------------------------------------------------------------------- *)

let JINV_POLY_MODULAR_FORM = prove
 (`!m c. modular_form (12 * m) (group_carrier modular_group)
           (\z. vsum (0..m) (\i. c i * klein_j z pow i) *
            modular_discriminant z pow m)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`12 * m`; `group_carrier modular_group`;
                 `\i z. eisenstein_e 4 z pow (3 * i) *
                     modular_discriminant z pow (m - i)`;
                 `c:num->complex`; `0..m`] MODULAR_FORM_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `12 * m = (3 * i) * 4 + (m - i) * 12` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_POW THEN
    SIMP_TAC[ETA_AX; EISNORM_MODULAR_FORM; MODULAR_FORM_DELTA; ARITH];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC MODULAR_FORM_EQ THEN
  REWRITE_TAC[SUBSET_REFL] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[klein_j; COMPLEX_POW_DIV; COMPLEX_POW_POW] THEN
  SUBGOAL_THEN `modular_discriminant z pow m =
      modular_discriminant z pow (m - i) * modular_discriminant z pow i`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(modular_discriminant z pow i = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; ALL_TAC] THEN
  SPEC_TAC(`modular_discriminant z pow i`,`w:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* q, Delta / q and j at infinity: q and Delta / q are bounded, q j tends to *)
(* 1, so j is unbounded on the upper half-plane                              *)
(* and takes infinitely many values.                                         *)
(* ------------------------------------------------------------------------- *)

let BOUNDED_AT_INFINITY_QNOME_1 = prove
 (`bounded_at_infinity (nome (&1))`,
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT; NORM_NOME; REAL_DIV_1] THEN
  MAP_EVERY EXISTS_TAC [`&1`; `&0`] THEN X_GEN_TAC `z:complex` THEN
  DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_EXP_0] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE; REAL_NEG_LE0] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[PI_POS_LE]);;

let BOUNDED_AT_INFINITY_DELTA_DIV_Q = prove
 (`bounded_at_infinity (\z. modular_discriminant z / nome (&1) z)`,
  MATCH_MP_TAC QEXPANSION_BOUNDED THEN
  MAP_EVERY EXISTS_TAC [`&1`;
    `qcoefficient (&1) (\z. modular_discriminant z / nome (&1) z)`] THEN
  REWRITE_TAC[REAL_LT_01] THEN
  MP_TAC(CONJUNCT1 QEXP1_DELTA_DIV_Q) THEN REWRITE_TAC[qexp1]);;

let QJ_LIMIT = prove
 (`?c. &0 < c /\
       !z. c <= Im z ==> norm(nome (&1) z * klein_j z - Cx(&1)) < &1 / &2`,
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC JINV_QEXPANSION THEN
  MP_TAC(ISPECL [`&1`; `\z. nome (&1) z * klein_j z`;
                 `\n. Cx((a:num->real) n)`] QEXPANSION_LIMIT) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &2`) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; REWRITE_TAC[]]);;

let JINV_UNBOUNDED = prove
 (`!B. ?z. z IN upper_halfplane /\ B <= norm(klein_j z)`,
  GEN_TAC THEN X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC QJ_LIMIT THEN
  ABBREV_TAC `y = max c (abs B / pi) + &1` THEN
  SUBGOAL_THEN `&0 < y /\ c <= y /\ abs B / pi <= y` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs B <= pi * y` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ; PI_POS];
    ALL_TAC] THEN
  EXISTS_TAC `ii * Cx y` THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ii * Cx y`) THEN
  ASM_REWRITE_TAC[IM_MUL_II; RE_CX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Cx(&1)`;
                 `nome (&1) (ii * Cx y) * klein_j (ii * Cx y)`]
         NORM_TRIANGLE_SUB) THEN
  ONCE_REWRITE_TAC[NORM_SUB] THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; COMPLEX_NORM_MUL;
              NORM_NOME; IM_MUL_II; RE_CX; REAL_DIV_1] THEN
  ABBREV_TAC `J = norm(klein_j(ii * Cx y))` THEN
  ABBREV_TAC `ee = exp(--(&2 * pi * y))` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 / &2 < (ee:real) * J` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `&2 * pi * y` REAL_EXP_NEG_MUL) THEN
  MP_TAC(SPEC `&2 * pi * y` REAL_EXP_LE_X) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`exp(&2 * pi * y)`,`ef:real`) THEN
  X_GEN_TAC `ef:real` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(J:real) = (ee * J) * ef` SUBST1_TAC THENL
   [UNDISCH_TAC `ef * ee = &1` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 / &2 * (ef:real)` THEN
  CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]);;

let INFINITE_IMAGE_JINV = prove
 (`INFINITE (IMAGE klein_j upper_halfplane)`,
  REWRITE_TAC[INFINITE] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `b + &1` JINV_UNBOUNDED) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of a polynomial in j are unique.                         *)
(* ------------------------------------------------------------------------- *)

let JINV_POLY_UNIQUE = prove
 (`!m c d. (!z. z IN upper_halfplane
                ==> vsum (0..m) (\i. c i * klein_j z pow i) =
                    vsum (0..m) (\i. d i * klein_j z pow i))
           ==> !i. i <= m ==> c i = d i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~FINITE {x | vsum (0..m) (\i. (c i - d i) * x pow i) = Cx(&0)}`
  MP_TAC THENL
   [DISCH_TAC THEN MP_TAC INFINITE_IMAGE_JINV THEN REWRITE_TAC[INFINITE] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{x | vsum (0..m) (\i. (c i - d i) * x pow i) = Cx(&0)}` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
    ASM_SIMP_TAC[VSUM_SUB; FINITE_NUMSEG; COMPLEX_SUB_REFL];
    REWRITE_TAC[COMPLEX_POLYFUN_FINITE_ROOTS; NOT_EXISTS_THM; IN_NUMSEG;
                LE_0; COMPLEX_SUB_0] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Modular functions of level one: a holomorphic function on the upper       *)
(* half-plane invariant                                                      *)
(* under SL2(Z) with q^m f bounded at infinity (a pole of order at most m at *)
(* the cusp) is exactly a polynomial in j of degree at most m. With integral *)
(* q-expansions on both sides, the coefficients are integers.                *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNCTION_DELTA_POW = prove
 (`!m f. f holomorphic_on upper_halfplane /\
         (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
          ==> f(fractional_linear A z) = f z) /\
         bounded_at_infinity (\z. nome (&1) z pow m * f z)
         ==> modular_form (12 * m) (group_carrier modular_group)
             (\z. f z * modular_discriminant z pow m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_FORM_LEVEL_ONE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
    REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_MODULAR_DISCRIMINANT];
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SLASH_APPLY; MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR] THEN
    REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW] THEN
    SUBGOAL_THEN `~(automorphy_factor A z pow (12 * m) = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_POW_EQ_0; AUTOMORPHY_FACTOR_NONZERO_MODULAR];
      ALL_TAC] THEN
    SPEC_TAC(`automorphy_factor A z pow (12 * m)`,`w:complex`) THEN
    CONV_TAC COMPLEX_FIELD;
    SUBGOAL_THEN
     `bounded_at_infinity (\z. (nome (&1) z pow m * f z) *
                               (modular_discriminant z / nome (&1) z) pow m)`
    MP_TAC THENL
     [MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BOUNDED_AT_INFINITY_POW THEN
      REWRITE_TAC[BOUNDED_AT_INFINITY_DELTA_DIV_Q];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC BOUNDED_AT_INFINITY_EQ THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_POW_DIV] THEN
    SUBGOAL_THEN `~(nome (&1) z pow m = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; ALL_TAC] THEN
    SPEC_TAC(`nome (&1) z pow m`,`w:complex`) THEN
    CONV_TAC COMPLEX_FIELD]);;

let QNOME_POW_JINV_POLY = prove
 (`!m c z. nome (&1) z pow m * vsum (0..m) (\i. c i * klein_j z pow i) =
           vsum (0..m) (\i. c i * nome (&1) z pow (m - i) *
                            (nome (&1) z * klein_j z) pow i)`,
  REPEAT GEN_TAC THEN SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_POW_MUL] THEN
  SUBGOAL_THEN
   `nome (&1) z pow m = nome (&1) z pow (m - i) * nome (&1) z pow i`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    CONV_TAC COMPLEX_RING]);;

let LEVEL_ONE_MODULAR_FUNCTION_POLY_J = prove
 (`!m f. f holomorphic_on upper_halfplane /\
         (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
          ==> f(fractional_linear A z) = f z) /\
         bounded_at_infinity (\z. nome (&1) z pow m * f z) <=>
         ?c. !z. z IN upper_halfplane
             ==> f z = vsum (0..m) (\i. c i * klein_j z pow i)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP MODULAR_FUNCTION_DELTA_POW) THEN
    DISCH_THEN(MP_TAC o MATCH_MP LEVEL_ONE_MODFUN_POLY_J) THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `c:num->complex`) THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
      EXISTS_TAC `\z. vsum (0..m) (\i. c i * klein_j z pow i)` THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL
             [`\i z. (c:num->complex) i * klein_j z pow i`; `upper_halfplane`;
                     `0..m`] HOLOMORPHIC_ON_VSUM) THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_KLEIN_J];
      MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `fractional_linear A z IN upper_halfplane` ASSUME_TAC THENL
       [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
        SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
        ALL_TAC] THEN
      ASM_SIMP_TAC[KLEIN_J_FRACTIONAL_LINEAR];
      MP_TAC(ISPECL
       [`\i z. (c:num->complex) i *
               nome (&1) z pow (m - i) * (nome (&1) z * klein_j z) pow i`;
        `0..m`] BOUNDED_AT_INFINITY_VSUM) THEN
      REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC BOUNDED_AT_INFINITY_CMUL THEN
        MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN CONJ_TAC THEN
        MATCH_MP_TAC BOUNDED_AT_INFINITY_POW THEN
        REWRITE_TAC[ETA_AX; BOUNDED_AT_INFINITY_QNOME_1; QJ_BOUNDED];
        ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC BOUNDED_AT_INFINITY_EQ THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[QNOME_POW_JINV_POLY]]]);;

let ZQEXP_QNOME_1 = prove
 (`zqexp (nome (&1))`,
  MATCH_MP_TAC ZQEXP_SERIES THEN
  EXISTS_TAC `\n. if n = 1 then Cx(&1) else Cx(&0)` THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [EXISTS_TAC `&1`; EXISTS_TAC `&0`] THEN
    REWRITE_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\n. (if n = 1 then Cx(&1) else Cx(&0)) *
                      nome (&1) z pow n`;
                 `{1}`; `from 0`] SERIES_FINITE_SUPPORT) THEN
  SUBGOAL_THEN `{1} INTER from 0 = {1}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; IN_FROM] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_SING; IN_SING; VSUM_SING; COMPLEX_POW_1;
              COMPLEX_MUL_LID] THEN
  ANTS_TAC THENL
   [SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]; REWRITE_TAC[]]);;

let ZQEXP_DELTA_DIV_Q = prove
 (`zqexp (\z. modular_discriminant z / nome (&1) z)`,
  MATCH_MP_TAC ZQEXP_SERIES THEN EXISTS_TAC `\n. rtau(n + 1)` THEN
  REWRITE_TAC[RTAU_INTEGER] THEN
  MP_TAC QEXP1_DELTA_DIV_Q THEN REWRITE_TAC[qexp1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN REWRITE_TAC[]);;

let ZQEXP_QJ = prove
 (`zqexp (\z. nome (&1) z * klein_j z)`,
  REWRITE_TAC[zqexp] THEN MP_TAC JINV_QEXPANSION THEN MESON_TAC[]);;

let ZQEXP_VSUM_NUMSEG = prove
 (`!m (c:num->real) (u:num->complex->complex).
        (!i. i <= m ==> integer(c i) /\ zqexp(u i))
        ==> zqexp (\z. vsum (0..m) (\i. Cx(c i) * u i z))`,
  INDUCT_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THENL
   [MATCH_MP_TAC ZQEXP_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    MATCH_MP_TAC ZQEXP_ADD THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC ZQEXP_CMUL THEN REWRITE_TAC[ETA_AX] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]]);;

let LEVEL_ONE_MODULAR_FUNCTION_POLY_J_INTEGRAL = prove
 (`!m f. f holomorphic_on upper_halfplane /\
         (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
          ==> f(fractional_linear A z) = f z) /\
         zqexp (\z. nome (&1) z pow m * f z) <=>
         ?c. (!i. integer(c i)) /\
             !z. z IN upper_halfplane
                 ==> f z = vsum (0..m) (\i. Cx(c i) * klein_j z pow i)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN MATCH_MP_TAC LEVEL_ONE_MODFUN_POLY_J_INTEGRAL THEN
    SUBGOAL_THEN `bounded_at_infinity (\z. nome (&1) z pow m * f z)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `zqexp (\z. nome (&1) z pow m * f z)` THEN
      REWRITE_TAC[zqexp] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC QEXPANSION_BOUNDED THEN
      MAP_EVERY EXISTS_TAC [`&1`; `\n. Cx((a:num->real) n)`] THEN
      ASM_REWRITE_TAC[REAL_LT_01];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MODULAR_FUNCTION_DELTA_POW] THEN
    MATCH_MP_TAC ZQEXP_EQ THEN
    EXISTS_TAC `\z. (nome (&1) z pow m * f z) *
                    (modular_discriminant z / nome (&1) z) pow m` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ZQEXP_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ZQEXP_POW THEN REWRITE_TAC[ZQEXP_DELTA_DIV_Q];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_POW_DIV] THEN
      SUBGOAL_THEN `~(nome (&1) z pow m = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; ALL_TAC] THEN
      SPEC_TAC(`nome (&1) z pow m`,`w:complex`) THEN
      CONV_TAC COMPLEX_FIELD];
    DISCH_THEN(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `f holomorphic_on upper_halfplane /\
      (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
       ==> f(fractional_linear A z) = f z) /\
      bounded_at_infinity (\z. nome (&1) z pow m * f z)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[LEVEL_ONE_MODULAR_FUNCTION_POLY_J] THEN
      EXISTS_TAC `\i. Cx((c:num->real) i)` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC ZQEXP_EQ THEN
    EXISTS_TAC `\z. vsum (0..m)
                     (\i. Cx((c:num->real) i) * nome (&1) z pow (m - i) *
                          (nome (&1) z * klein_j z) pow i)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`m:num`; `c:num->real`;
        `\i z. nome (&1) z pow (m - i) * (nome (&1) z * klein_j z) pow i`]
       ZQEXP_VSUM_NUMSEG) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC ZQEXP_MUL THEN CONJ_TAC THEN MATCH_MP_TAC ZQEXP_POW THEN
      REWRITE_TAC[ETA_AX; ZQEXP_QNOME_1; ZQEXP_QJ];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[QNOME_POW_JINV_POLY]]]);;
the_interface := mf_jpoly_saved_interface;;
