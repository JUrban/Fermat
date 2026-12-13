(* ========================================================================= *)
(* The Siegel functions siegel_fun N r s (FLT/modcurve_siegelfun.ml):        *)
(* their theta function form, holomorphy, the shifts of the indices by the   *)
(* level and the action of SL2(Z).                                           *)
(*                                                                           *)
(* The theorems are SIEGEL_UNIT_DIFFERENTIABLE_ON_SIEGEL_FUN,                *)
(* SIEGEL_UNIT_SIEGEL_FUN_ADD_LEVEL, SIEGEL_FUN_SPECIAL_LINEAR_GROUP_SMUL    *)
(* and SIEGEL_UNIT_PROD_SIEGEL_FUN_POW_SL_SMUL. (The indices are integers,   *)
(* reduced by "rem &N" where a product runs over the numbers 0..N-1. The     *)
(* upper half plane is the set upper_halfplane, and differentiability on it  *)
(* is holomorphic_on.)                                                       *)
(*                                                                           *)
(* Route: SIEGEL_FUN_THETA: siegel_fun N r s z times the Euler function of   *)
(* exp(2 pi i z) is an exponential times jacobi_theta2 (FLT/                 *)
(* mg_theta2.ml), by the Jacobi triple product. Holomorphy and the shifts    *)
(* of r and s by N come from the properties of jacobi_theta2; the action of  *)
(* T is SIEGEL_FUN_ADD_1, the action of S is SIEGEL_FUN_INVERSION (the       *)
(* functional equation of jacobi_theta2 and of the eta function, Modular/    *)
(* eta.ml), and a general matrix follows by SL2Z_INDUCT. The twelfth roots   *)
(* of unity disappear in the powers 12 N e (SIEGEL_FUN_POW_REM,              *)
(* SIEGEL_PROD_SL2Z), and Gamma_1(N) fixes the products whose exponents are  *)
(* invariant under s |-> s + r (SIEGEL_PROD_GAMMA1).                         *)
(*                                                                           *)
(* General lemmas: CEXP_PI_II, CEXP_2_PI_II_INTEGER, CEXP_NEG_PI_II_HALF,    *)
(* CEXP_ADD_PI_II, NORM_CEXP_2_PI_II_LT_1, CEXP_POW_EQ_1,                    *)
(* NUMSEG_MOD_ADD_PERMUTES, MAT2_MUL_COMPONENTS.                             *)
(*                                                                           *)
(* Loading: the order of the needs lines and the calls of prioritize         *)
(* between them are chosen so that in a fresh load every file is read under  *)
(* the order of the numeral priorities that a fresh load of the first of     *)
(* these lines that reads it gives it (Library/integer.ml and Library/       *)
(* isum.ml are named for this reason only). type_invention_error is off for  *)
(* the needs lines and on for the text, which is read with the complex       *)
(* numbers first; the interface and the flag are restored at the end.        *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 27 theorems of this file are kept.  *)

let mg_siegel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_theta2.ml";;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_int();;
type_invention_error := false;;
needs "Library/integer.ml";;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
prioritize_int();;
type_invention_error := false;;
needs "Library/isum.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "Modular/eta.ml";;
type_invention_error := false;;
needs "FLT/modcurve_siegelfun.ml";;
type_invention_error := false;;
needs "FLT/mf_group.ml";;
type_invention_error := true;;

let mg_siegel_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Values of the exponential.                                                *)
(* ------------------------------------------------------------------------- *)

let CEXP_PI_II = prove
 (`cexp(Cx pi * ii) = --Cx(&1)`,
  ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN REWRITE_TAC[CEXP_II_PI]);;

let CEXP_2_PI_II_INTEGER = prove
 (`!n. integer n ==> cexp(Cx(&2) * Cx pi * ii * Cx n) = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP CEXP_INTEGER_2PI) THEN
  AP_TERM_TAC THEN REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING);;

let CEXP_NEG_PI_II_HALF = prove
 (`cexp(--(Cx pi * ii / Cx(&2))) = --ii`,
  SUBGOAL_THEN `--(Cx pi * ii / Cx(&2)) = ii * Cx(--(pi / &2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_NEG; CX_DIV] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; COS_NEG; SIN_NEG;
              COS_PI2; SIN_PI2] THEN
  REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING);;

let NORM_CEXP_2_PI_II_LT_1 = prove
 (`!z. &0 < Im z ==> norm(cexp(Cx(&2) * Cx pi * ii * z)) < &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[NORM_CEXP; RE_MUL_CX; RE_MUL_II] THEN
  MP_TAC(SPECL [`&2 * pi * --Im z`; `&0`] REAL_EXP_MONO_LT) THEN
  REWRITE_TAC[REAL_EXP_0] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_ARITH `&2 * pi * --x < &0 <=> &0 < pi * x`] THEN
  ASM_SIMP_TAC[REAL_LT_MUL; PI_POS]);;

let CEXP_TRIPLE_FACTOR = prove
 (`!a1 a2 a3 b1 b2 b3.
        a1 = b1 /\ a2 = b2 + Cx pi * ii /\ a3 = b3 - Cx pi * ii
        ==> (Cx(&1) - cexp a1) * (Cx(&1) + cexp a2) * (Cx(&1) + cexp a3) =
            (Cx(&1) - cexp b1) * (Cx(&1) - cexp b2) * (Cx(&1) - cexp b3)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[complex_sub; CEXP_ADD; CEXP_NEG; CEXP_PI_II] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The product of the Siegel function against the triple product: with       *)
(* P m = (q;q)_m, for all m                                                  *)
(*   prod_{n<=m} (1 - q^(n+1)) (1 - q^n u) (1 - q^(n+1)/u) (1 - q^(m+1) u)   *)
(*     = P(m+1) (1 - u) prod_{n<=m} (1 - q^(n+1) u) (1 - q^(n+1)/u),         *)
(* and the limit of this relation.                                           *)
(* ------------------------------------------------------------------------- *)

let SIEGEL_PRODUCT_REL = prove
 (`!q u m.
     cproduct (0..m)
      (\n. (Cx(&1) - q pow (SUC n)) *
           (Cx(&1) - q pow n * u) * (Cx(&1) - q pow (SUC n) * inv u)) *
     (Cx(&1) - q pow (SUC m) * u) =
     q_pochhammer q (SUC m) * (Cx(&1) - u) *
     cproduct (0..m)
      (\n. (Cx(&1) - q pow (SUC n) * u) * (Cx(&1) - q pow (SUC n) * inv u))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; LE_0; Q_POCHHAMMER_CLAUSES] THENL
   [REWRITE_TAC[complex_pow] THEN CONV_TAC COMPLEX_RING;
    POP_ASSUM MP_TAC THEN REWRITE_TAC[Q_POCHHAMMER_CLAUSES] THEN
    CONV_TAC COMPLEX_RING]);;

let SIEGEL_PRODUCT_LIMIT = prove
 (`!q u th.
     norm q < &1 /\
     ((\m. cproduct (0..m)
            (\n. (Cx(&1) - q pow (SUC n)) *
                 (Cx(&1) - q pow n * u) * (Cx(&1) - q pow (SUC n) * inv u)))
      --> th) sequentially
     ==> (Cx(&1) - u) *
         lim sequentially
          (\m. cproduct (0..m)
                (\n. (Cx(&1) - q pow (SUC n) * u) *
                     (Cx(&1) - q pow (SUC n) * inv u))) *
         euler_function q = th`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP Q_POCHHAMMER_LIM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP EULER_FUNCTION_NONZERO) THEN
  SUBGOAL_THEN `!i. 1 <= i ==> ~((q:complex) pow i = Cx(&1))` ASSUME_TAC THENL
   [ASM_MESON_TAC[COMPLEX_POW_NE_1]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP Q_POCHHAMMER_NONZERO) THEN
  SUBGOAL_THEN
   `((\m. q_pochhammer q (SUC m)) --> euler_function q) sequentially`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`q_pochhammer q`; `euler_function q`; `SUC`; `0`]
      LIM_SEQUENTIALLY_SHIFTED_INDEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\m. Cx(&1) - (q:complex) pow (SUC m) * u) --> Cx(&1)) sequentially`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`sequentially`; `\m:num. Cx(&1)`;
                   `\m. (q:complex) pow (SUC m) * u`; `Cx(&1)`; `Cx(&0)`]
      LIM_SUB) THEN
    REWRITE_TAC[LIM_CONST; COMPLEX_SUB_RZERO] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC LIM_NULL_COMPLEX_RMUL THEN
    MP_TAC(ISPECL [`\n. (q:complex) pow n`; `Cx(&0)`; `SUC`; `0`]
      LIM_SEQUENTIALLY_SHIFTED_INDEX) THEN
    ASM_SIMP_TAC[LIM_POWN] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(fun th1 ->
    MP_TAC(MATCH_MP LIM_COMPLEX_MUL (CONJ th th1)))) THEN
  REWRITE_TAC[SIEGEL_PRODUCT_REL; COMPLEX_MUL_RID] THEN
  ASM_CASES_TAC `u = Cx(&1)` THENL
   [ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO;
                    COMPLEX_MUL_RZERO] THEN
    DISCH_TAC THEN MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
    EXISTS_TAC `\x:num. Cx(&0)` THEN
    ASM_REWRITE_TAC[LIM_CONST; TRIVIAL_LIMIT_SEQUENTIALLY];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `lim sequentially
     (\m. cproduct (0..m)
           (\n. (Cx(&1) - q pow (SUC n) * u) *
                (Cx(&1) - q pow (SUC n) * inv u))) =
    th / (euler_function q * (Cx(&1) - u))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC TENDSTO_LIM THEN REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC
     `\m. (q_pochhammer q (SUC m) * (Cx(&1) - u) *
           cproduct (0..m)
            (\n. (Cx(&1) - q pow (SUC n) * u) *
                 (Cx(&1) - q pow (SUC n) * inv u))) /
          (q_pochhammer q (SUC m) * (Cx(&1) - u))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `m:num` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(q_pochhammer q (SUC m) = Cx(&0)) /\
                    ~(Cx(&1) - u = Cx(&0))`
      MP_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_SUB_0] THEN ASM_MESON_TAC[];
        CONV_TAC COMPLEX_FIELD];
      MATCH_MP_TAC LIM_COMPLEX_DIV THEN
      ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0] THEN
      MATCH_MP_TAC LIM_COMPLEX_RMUL THEN ASM_REWRITE_TAC[]];
    UNDISCH_TAC `~(u = Cx(&1))` THEN
    UNDISCH_TAC `~(euler_function q = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Siegel function in terms of the theta function and Euler's function.  *)
(* ------------------------------------------------------------------------- *)

let SIEGEL_FUN_THETA = prove
 (`!N r s z.
     &0 < Im z
     ==> siegel_fun N r s z * euler_function(cexp(Cx(&2) * Cx pi * ii * z)) =
         --(cexp(Cx pi * ii * Cx(real_of_int s) *
                 (Cx(real_of_int r) - Cx(&N)) / Cx(&N) pow 2) *
            cexp(Cx pi * ii *
                 ((Cx(real_of_int r) / Cx(&N)) pow 2 -
                  Cx(real_of_int r) / Cx(&N) + Cx(&1) / Cx(&6)) * z) *
            jacobi_theta2
             ((Cx(real_of_int r) * z + Cx(real_of_int s)) / Cx(&N) +
              (Cx(&1) - z) / Cx(&2)) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[siegel_fun; GSYM ADD1] THEN
  ABBREV_TAC `v = (Cx(real_of_int r) * z + Cx(real_of_int s)) / Cx(&N)` THEN
  MP_TAC(ISPECL
   [`cexp(Cx(&2) * Cx pi * ii * z)`; `cexp(Cx(&2) * Cx pi * ii * v)`;
    `jacobi_theta2 (v + (Cx(&1) - z) / Cx(&2)) z`] SIEGEL_PRODUCT_LIMIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NORM_CEXP_2_PI_II_LT_1] THEN
    MP_TAC(SPECL [`v + (Cx(&1) - z) / Cx(&2)`; `z:complex`]
      JACOBI_TRIPLE_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM CEXP_N; GSYM CEXP_NEG; GSYM CEXP_ADD;
                GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
    MATCH_MP_TAC CEXP_TRIPLE_FACTOR THEN CONV_TAC COMPLEX_FIELD;
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC COMPLEX_RING]);;

let SIEGEL_FUN_0 = prove
 (`!r s z. siegel_fun 0 r s z = Cx(&0)`,
  REWRITE_TAC[siegel_fun; complex_div; COMPLEX_INV_0; COMPLEX_MUL_RZERO;
              CEXP_0; COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* The Siegel functions are holomorphic on the upper half-plane.             *)
(* ------------------------------------------------------------------------- *)

let SIEGEL_UNIT_DIFFERENTIABLE_ON_SIEGEL_FUN = prove
 (`!N r s. (siegel_fun N r s) holomorphic_on upper_halfplane`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
  EXISTS_TAC
   `\z. --(cexp(Cx pi * ii * Cx(real_of_int s) *
                (Cx(real_of_int r) - Cx(&N)) / Cx(&N) pow 2) *
           cexp(Cx pi * ii *
                ((Cx(real_of_int r) / Cx(&N)) pow 2 -
                 Cx(real_of_int r) / Cx(&N) + Cx(&1) / Cx(&6)) * z) *
           jacobi_theta2
            ((Cx(real_of_int r) * z + Cx(real_of_int s)) / Cx(&N) +
             (Cx(&1) - z) / Cx(&2)) z) /
        euler_function(cexp(Cx(&2) * Cx pi * ii * z))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `r:int`; `s:int`; `z:complex`]
      SIEGEL_FUN_THETA) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `cexp(Cx(&2) * Cx pi * ii * z)` EULER_FUNCTION_NONZERO) THEN
    ASM_SIMP_TAC[NORM_CEXP_2_PI_II_LT_1] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_NEG THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
     [HOLOMORPHIC_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\z. (Cx(real_of_int r) * z + Cx(real_of_int s)) / Cx(&N) +
           (Cx(&1) - z) / Cx(&2)`;
      `\z:complex. z`; `upper_halfplane`] HOLOMORPHIC_ON_JACOBI_THETA2_COMPOSE)
      THEN
    REWRITE_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_ID; IN_UPPER_HALFPLANE]
    THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[complex_div] THEN
    HOLOMORPHIC_ARITH_TAC;
    MP_TAC(ISPECL
     [`\z. cexp(Cx(&2) * Cx pi * ii * z)`; `euler_function`; `upper_halfplane`;
      `ball(Cx(&0),&1)`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
    REWRITE_TAC[o_DEF; HOLOMORPHIC_ON_EULER_FUNCTION] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [HOLOMORPHIC_ARITH_TAC;
      REWRITE_TAC[IN_UPPER_HALFPLANE; IN_BALL; dist; COMPLEX_SUB_LZERO;
                  NORM_NEG] THEN
      REWRITE_TAC[NORM_CEXP_2_PI_II_LT_1]];
    SIMP_TAC[IN_UPPER_HALFPLANE; EULER_FUNCTION_NONZERO;
             NORM_CEXP_2_PI_II_LT_1]]);;

(* ------------------------------------------------------------------------- *)
(* Shifts of the indices by multiples of the level.                          *)
(* ------------------------------------------------------------------------- *)

let SIEGEL_FUN_ADD_LEVEL_S = prove
 (`!N r s j z.
     siegel_fun N r (s + j * &N) z =
     cexp(Cx pi * ii * Cx(real_of_int j) *
          (Cx(real_of_int r) - Cx(&N)) / Cx(&N)) *
     siegel_fun N r s z`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `N = 0` THENL
   [ASM_REWRITE_TAC[SIEGEL_FUN_0; COMPLEX_MUL_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[siegel_fun; int_add_th; int_mul_th; int_of_num_th;
              CX_ADD; CX_MUL] THEN
  SUBGOAL_THEN
   `cexp(Cx(&2) * Cx pi * ii *
         (Cx(real_of_int r) * z +
          Cx(real_of_int s) + Cx(real_of_int j) * Cx(&N)) / Cx(&N)) =
    cexp(Cx(&2) * Cx pi * ii *
         (Cx(real_of_int r) * z + Cx(real_of_int s)) / Cx(&N))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `Cx(&2) * Cx pi * ii *
      (Cx(real_of_int r) * z +
       Cx(real_of_int s) + Cx(real_of_int j) * Cx(&N)) / Cx(&N) =
      Cx(&2) * Cx pi * ii *
      (Cx(real_of_int r) * z + Cx(real_of_int s)) / Cx(&N) +
      Cx(&2) * Cx pi * ii * Cx(real_of_int j)`
    SUBST1_TAC THENL
     [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD;
      SIMP_TAC[CEXP_ADD; CEXP_2_PI_II_INTEGER; INTEGER_REAL_OF_INT;
               COMPLEX_MUL_RID]];
    ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `a1 = c * a2 ==> --a1 * e * r = c * --a2 * e * r`) THEN
  REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

let SIEGEL_FUN_ADD_LEVEL_R = prove
 (`!N r s j z.
     ~(N = 0) /\ &0 < Im z
     ==> siegel_fun N (r + j * &N) s z =
         cexp(--(Cx pi * ii * Cx(real_of_int j) *
                 (Cx(real_of_int s) / Cx(&N) + Cx(&1)))) *
         siegel_fun N r s z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `cexp(Cx(&2) * Cx pi * ii * z)` EULER_FUNCTION_NONZERO) THEN
  ASM_SIMP_TAC[NORM_CEXP_2_PI_II_LT_1] THEN
  MP_TAC(SPECL [`N:num`; `r + j * &N:int`; `s:int`; `z:complex`]
    SIEGEL_FUN_THETA) THEN
  MP_TAC(SPECL [`N:num`; `r:int`; `s:int`; `z:complex`] SIEGEL_FUN_THETA) THEN
  ASM_REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; CX_ADD; CX_MUL] THEN
  SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((Cx(real_of_int r) + Cx(real_of_int j) * Cx(&N)) * z +
     Cx(real_of_int s)) / Cx(&N) + (Cx(&1) - z) / Cx(&2) =
    ((Cx(real_of_int r) * z + Cx(real_of_int s)) / Cx(&N) +
     (Cx(&1) - z) / Cx(&2)) + Cx(real_of_int j) * z`
  SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[JACOBI_THETA2_ADD_INT_TAU] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `a' * e' * c = f * a * e
    ==> (x * p = --(a * e * t)
         ==> x' * p = --(a' * e' * c * t)
             ==> ~(p = Cx(&0)) ==> x' = f * x)`) THEN
  REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The translation z |-> z + 1 and the inversion z |-> -1/z.                 *)
(* ------------------------------------------------------------------------- *)

let SIEGEL_FUN_ADD_1 = prove
 (`!N r s z.
     siegel_fun N r s (z + Cx(&1)) =
     cexp(Cx pi * ii / Cx(&6)) * siegel_fun N r (r + s) z`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `N = 0` THENL
   [ASM_REWRITE_TAC[SIEGEL_FUN_0; COMPLEX_MUL_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[siegel_fun; int_add_th; CX_ADD] THEN
  SUBGOAL_THEN
   `cexp(Cx(&2) * Cx pi * ii * (z + Cx(&1))) =
    cexp(Cx(&2) * Cx pi * ii * z) /\
    (Cx(real_of_int r) * (z + Cx(&1)) + Cx(real_of_int s)) / Cx(&N) =
    (Cx(real_of_int r) * z + Cx(real_of_int r) + Cx(real_of_int s)) /
    Cx(&N)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_ADD_LDISTRIB; CEXP_ADD] THEN
      SIMP_TAC[CEXP_2_PI_II_INTEGER; INTEGER_CLOSED; COMPLEX_MUL_RID];
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `a1 * ev1 = c * a2 * ev2 ==> --a1 * ev1 * r = c * --a2 * ev2 * r`) THEN
  REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

let SIEGEL_FUN_INVERSION = prove
 (`!N r s z.
     &0 < Im z
     ==> siegel_fun N r s (--inv z) = --ii * siegel_fun N s (--r) z`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `N = 0` THENL
   [ASM_REWRITE_TAC[SIEGEL_FUN_0; COMPLEX_MUL_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Im(--inv z)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IM_NEG; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&N) = Cx(&0)) /\ ~(z = Cx(&0))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_OF_NUM_EQ; UPPER_HALF_NZ]; ALL_TAC] THEN
  MP_TAC(SPEC `z:complex` MODULAR_ETA_INVERSION) THEN
  MP_TAC(SPECL [`N:num`; `s:int`; `--r:int`; `z:complex`]
    SIEGEL_FUN_THETA) THEN
  MP_TAC(SPECL [`N:num`; `r:int`; `s:int`; `--inv z`] SIEGEL_FUN_THETA) THEN
  ASM_SIMP_TAC[MODULAR_ETA_EULER_FUNCTION] THEN
  ASM_REWRITE_TAC[nome; COMPLEX_DIV_1; int_neg_th; CX_NEG] THEN
  ABBREV_TAC
   `w = (Cx(real_of_int s) * z + --Cx(real_of_int r)) / Cx(&N) +
        (Cx(&1) - z) / Cx(&2)` THEN
  SUBGOAL_THEN
   `(Cx(real_of_int r) * --inv z + Cx(real_of_int s)) / Cx(&N) +
    (Cx(&1) - --inv z) / Cx(&2) = (w + z) / z`
  SUBST1_TAC THENL
   [EXPAND_TAC "w" THEN UNDISCH_TAC `~(z = Cx(&0))` THEN
    UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[JACOBI_THETA2_INVERSION; JACOBI_THETA2_ADD_TAU] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `a1 * ev1 * gf * h * k' = --ii * a2 * ev2 * k /\
    ~(k = Cx(&0)) /\ ~(c = Cx(&0)) /\ ~(p = Cx(&0)) /\ ~(p' = Cx(&0))
    ==> (x * p' = --(a1 * ev1 * c * gf * h * t)
         ==> y * p = --(a2 * ev2 * t)
             ==> k' * p' = c * k * p ==> x = --ii * y)`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM CEXP_NEG_PI_II_HALF] THEN
    REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN EXPAND_TAC "w" THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN
    UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[CEXP_NZ];
    REWRITE_TAC[CSQRT_EQ_0; COMPLEX_ENTIRE; COMPLEX_NEG_EQ_0; II_NZ] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC EULER_FUNCTION_NONZERO THEN
    ASM_SIMP_TAC[NORM_CEXP_2_PI_II_LT_1];
    MATCH_MP_TAC EULER_FUNCTION_NONZERO THEN
    ASM_SIMP_TAC[NORM_CEXP_2_PI_II_LT_1]]);;

(* ------------------------------------------------------------------------- *)
(* The action of SL2(Z): by induction on the generators S and T.             *)
(* ------------------------------------------------------------------------- *)

let MAT2_MUL_COMPONENTS = prove
 (`!(Av:mat2) (Bv:mat2).
     (ring_matrix_mul integer_ring Av Bv)$1$1 =
         Av$1$1 * Bv$1$1 + Av$1$2 * Bv$2$1 /\
     (ring_matrix_mul integer_ring Av Bv)$1$2 =
         Av$1$1 * Bv$1$2 + Av$1$2 * Bv$2$2 /\
     (ring_matrix_mul integer_ring Av Bv)$2$1 =
         Av$2$1 * Bv$1$1 + Av$2$2 * Bv$2$1 /\
     (ring_matrix_mul integer_ring Av Bv)$2$2 =
         Av$2$1 * Bv$1$2 + Av$2$2 * Bv$2$2`,
  REWRITE_TAC[FORALL_MAT2; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT]);;

let SIEGEL_INDEX_ADJ = prove
 (`!Av r s.
     ring_matrix_det integer_ring Av = &1
     ==> (r * (mat2_adj Av)$1$1 + s * (mat2_adj Av)$2$1) * Av$1$1 +
         (r * (mat2_adj Av)$1$2 + s * (mat2_adj Av)$2$2) * Av$2$1 = r /\
         (r * (mat2_adj Av)$1$1 + s * (mat2_adj Av)$2$1) * Av$1$2 +
         (r * (mat2_adj Av)$1$2 + s * (mat2_adj Av)$2$2) * Av$2$2 = s`,
  REWRITE_TAC[FORALL_MAT2; mat2_adj; INTEGER_MATRIX_DET_MAT2;
              RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN CONV_TAC INT_RING);;

let SIEGEL_FUN_SPECIAL_LINEAR_GROUP_SMUL = prove
 (`!N Av. Av IN group_carrier modular_group
         ==> ?muv. muv pow 12 = Cx(&1) /\
                  !r s z. z IN upper_halfplane
                          ==> siegel_fun N r s (fractional_linear Av z) =
                              muv * siegel_fun N
                                    (r * Av$1$1 + s * Av$2$1)
                                    (r * Av$1$2 + s * Av$2$2) z`,
  GEN_TAC THEN MATCH_MP_TAC SL2Z_INDUCT THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `--ii` THEN CONJ_TAC THENL
     [MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    REWRITE_TAC[FRACTIONAL_LINEAR_S; IN_UPPER_HALFPLANE; sl2_s;
                RING_MAT2_COMPONENT] THEN
    SIMP_TAC[SIEGEL_FUN_INVERSION] THEN
    REWRITE_TAC[INT_ARITH
     `r * &0 + s * &1:int = s /\ r * -- &1 + s * &0:int = --r`];
    EXISTS_TAC `cexp(Cx pi * ii / Cx(&6))` THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM CEXP_N] THEN
      SUBGOAL_THEN `Cx(&12) * Cx pi * ii / Cx(&6) =
                    Cx(&2) * Cx pi * ii * Cx(&1)`
      SUBST1_TAC THENL
       [CONV_TAC COMPLEX_FIELD;
        SIMP_TAC[CEXP_2_PI_II_INTEGER; INTEGER_CLOSED]];
      REWRITE_TAC[FRACTIONAL_LINEAR_T; sl2_t; RING_MAT2_COMPONENT;
                  SIEGEL_FUN_ADD_1] THEN
      REWRITE_TAC[INT_ARITH
       `r * &1 + s * &0:int = r /\ r * &1 + s * &1:int = r + s`]];
    MAP_EVERY X_GEN_TAC [`Av:mat2`; `Bv:mat2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `muv:complex` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `nu:complex` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `muv * nu:complex` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_MUL_LID] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (Av:mat2) = &1 /\
        ring_matrix_det integer_ring (Bv:mat2) = &1` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `Av IN group_carrier modular_group` THEN
      UNDISCH_TAC `Bv IN group_carrier modular_group` THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `fractional_linear (ring_matrix_mul integer_ring Av Bv) z =
        fractional_linear Av (fractional_linear Bv z) /\
                  fractional_linear Bv z IN upper_halfplane`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS; MATCH_MP_TAC
        FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE] THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
    REWRITE_TAC[MAT2_MUL_COMPONENTS] THEN BINOP_TAC THEN
    CONV_TAC INT_RING;
    X_GEN_TAC `Av:mat2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `muv:complex` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `inv muv:complex` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_INV; COMPLEX_INV_1]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (Av:mat2) = &1` ASSUME_TAC THENL
     [UNDISCH_TAC `Av IN group_carrier modular_group` THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `fractional_linear (mat2_adj Av) z IN upper_halfplane /\
                  fractional_linear Av (fractional_linear (mat2_adj Av) z) = z`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
        ASM_REWRITE_TAC[MAT2_DET_ADJ] THEN
        INT_ARITH_TAC;
        MP_TAC(SPECL [`Av:mat2`; `mat2_adj Av`; `z:complex`]
          FRACTIONAL_LINEAR_MUL_POS) THEN
        ASM_SIMP_TAC[MAT2_DET_ADJ; MAT2_MUL_ADJ_RIGHT; FRACTIONAL_LINEAR_ID]
        THEN
        ANTS_TAC THENL [INT_ARITH_TAC; DISCH_THEN(ACCEPT_TAC o SYM)]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`r * (mat2_adj Av)$1$1 + s * (mat2_adj Av)$2$1`;
      `r * (mat2_adj Av)$1$2 + s * (mat2_adj Av)$2$2`;
      `fractional_linear (mat2_adj Av) z`]) THEN
    ASM_SIMP_TAC[SIEGEL_INDEX_ADJ] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `~(muv = Cx(&0))` MP_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `Cx(&0) pow 12 = Cx(&1)` THEN
      REWRITE_TAC[COMPLEX_POW_ZERO; ARITH; CX_INJ] THEN REAL_ARITH_TAC;
      CONV_TAC COMPLEX_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* Products of 12 N-th powers: the indices count modulo N, SL2(Z) acts       *)
(* through the indices, and Gamma_1(N) fixes the products with exponents     *)
(* invariant under s |-> s + r.                                              *)
(* ------------------------------------------------------------------------- *)

let CEXP_POW_EQ_1 = prove
 (`!x n. (?m. integer m /\ Cx(&n) * x = Cx(&2) * Cx pi * ii * Cx m)
         ==> cexp x pow n = Cx(&1)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM CEXP_N; CEXP_2_PI_II_INTEGER]);;

let MG_INTEGER_CLOSED_TAC =
  REWRITE_TAC[INTEGER_NEG] THEN
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC INTEGER_REAL_OF_INT;
    MATCH_MP_TAC INTEGER_MUL THEN CONJ_TAC;
    MATCH_MP_TAC INTEGER_SUB THEN CONJ_TAC;
    MATCH_MP_TAC INTEGER_ADD THEN CONJ_TAC]) THEN
  REWRITE_TAC[INTEGER_CLOSED];;

let SIEGEL_FUN_POW_REM = prove
 (`!N r s z k.
     ~(N = 0) /\ &0 < Im z
     ==> siegel_fun N (r rem &N) (s rem &N) z pow (12 * N * k) =
         siegel_fun N r s z pow (12 * N * k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  MP_TAC(SPECL [`r:int`; `&N:int`] INT_DIVISION) THEN
  MP_TAC(SPECL [`s:int`; `&N:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
  MAP_EVERY ABBREV_TAC
   [`s1 = s rem &N`; `j2 = s div &N`; `r1 = r rem &N`; `j1 = r div &N`] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[INT_ARITH `j * n + r:int = r + j * n`] THEN
  REWRITE_TAC[SIEGEL_FUN_ADD_LEVEL_S] THEN
  ASM_SIMP_TAC[SIEGEL_FUN_ADD_LEVEL_R] THEN REWRITE_TAC[COMPLEX_POW_MUL] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `a = Cx(&1) /\ b = Cx(&1) ==> x = a * b * x`) THEN
  CONJ_TAC THEN MATCH_MP_TAC CEXP_POW_EQ_1 THENL
   [EXISTS_TAC
     `&6 * &k * real_of_int j2 * (real_of_int(r1 + j1 * &N) - &N)`;
    EXISTS_TAC `--(&6 * &k * real_of_int j1 * (real_of_int s1 + &N))`] THEN
  (CONJ_TAC THENL [MG_INTEGER_CLOSED_TAC; ALL_TAC] THEN
   REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; CX_NEG; CX_SUB; CX_ADD] THEN
   UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD));;

let SIEGEL_PROD_SL2Z = prove
 (`!N (e:num->num->num) Bv z.
     ~(N = 0) /\ Bv IN group_carrier modular_group /\ z IN upper_halfplane
     ==> cproduct (0..N-1) (\r. cproduct (0..N-1) (\s.
           siegel_fun N (&r) (&s) (fractional_linear Bv z) pow
               (12 * N * e r s))) =
         cproduct (0..N-1) (\r. cproduct (0..N-1) (\s.
           siegel_fun N ((&r * Bv$1$1 + &s * Bv$2$1) rem &N)
                        ((&r * Bv$1$2 + &s * Bv$2$2) rem &N)
                        z pow (12 * N * e r s)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `Bv:mat2`] SIEGEL_FUN_SPECIAL_LINEAR_GROUP_SMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `muv:complex` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `s:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[SIEGEL_FUN_POW_REM] THEN
  REWRITE_TAC[COMPLEX_POW_MUL] THEN
  SUBGOAL_THEN `(muv:complex) pow (12 * N * e (r:num) (s:num)) = Cx(&1)`
   (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_POW_POW; COMPLEX_POW_ONE]);;

let NUMSEG_MOD_ADD_PERMUTES = prove
 (`!N a. ~(N = 0)
         ==> IMAGE (\s. (s + a) MOD N) (0..N-1) = 0..N-1 /\
             (!x y. x IN 0..N-1 /\ y IN 0..N-1 /\
                    (x + a) MOD N = (y + a) MOD N ==> x = y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_NUMSEG; LE_0; GSYM CONG; CONG_ADD_RCANCEL_EQ] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG; LE_0] THEN
      X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`x + a:num`; `N:num`] DIVISION) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[FINITE_NUMSEG]]]);;

let SIEGEL_EXPONENT_INVARIANT = prove
 (`!N (e:num->num->num).
     (!r s. r < N /\ s < N ==> e r ((s + r) MOD N) = e r s)
     ==> !j r s. r < N /\ s < N ==> e r ((s + r * j) MOD N) = e r s`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "inv") THEN INDUCT_TAC THENL
   [SIMP_TAC[MULT_CLAUSES; ADD_CLAUSES; MOD_LT]; ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(s + r * SUC j) MOD N = ((s + r * j) MOD N + r) MOD N`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`s + r * j:num`; `r:num`; `N:num`] MOD_ADD_MOD) THEN
    ASM_SIMP_TAC[MOD_LT] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MULT_CLAUSES] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(e:num->num->num) r ((s + r * j) MOD N)` THEN
  CONJ_TAC THENL
   [USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MOD_LT_EQ];
    USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let GAMMA1_SIEGEL_INDEX = prove
 (`!N G r s.
     ~(N = 0) /\ G IN congruence_subgroup_1 N /\ r < N /\ s < N
     ==> (&r * G$1$1 + &s * G$2$1) rem &N = &r /\
         (&r * G$1$2 + &s * G$2$2) rem &N =
         &((s + r * num_of_int(G$1$2 rem &N)) MOD N)`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; IN_GAMMA1; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `r:num`; `s:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&(num_of_int(b rem &N)):int = b rem &N` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS `&r rem &N:int` THEN CONJ_TAC THENL
     [REWRITE_TAC[INT_REM_EQ] THEN
      UNDISCH_TAC `((a:int) == &1) (mod &N)` THEN
      UNDISCH_TAC `&N divides (c:int)` THEN
      MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
       [(`&s:int`,`s':int`); (`&r:int`,`r':int`); (`&N:int`,`n:int`)] THEN
      CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[INT_OF_NUM_REM; MOD_LT]];
    REWRITE_TAC[INT_REM_EQ] THEN
    MP_TAC(SPECL [`b:int`; `&N:int`] INT_REM_REM) THEN
    REWRITE_TAC[INT_REM_EQ] THEN
    UNDISCH_TAC `((d:int) == &1) (mod &N)` THEN
    MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
     [(`b rem &N:int`,`b':int`); (`&s:int`,`s':int`); (`&r:int`,`r':int`);
      (`&N:int`,`n:int`)] THEN
    CONV_TAC INTEGER_RULE]);;

let SIEGEL_PROD_GAMMA1 = prove
 (`!N (e:num->num->num) G z.
     ~(N = 0) /\
     (!r s. r < N /\ s < N ==> e r ((s + r) MOD N) = e r s) /\
     G IN congruence_subgroup_1 N /\ z IN upper_halfplane
     ==> cproduct (0..N-1) (\r. cproduct (0..N-1) (\s.
           siegel_fun N (&r) (&s) (fractional_linear G z) pow
               (12 * N * e r s))) =
         cproduct (0..N-1) (\r. cproduct (0..N-1) (\s.
           siegel_fun N (&r) (&s) z pow (12 * N * e r s)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `G IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA1_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[SIEGEL_PROD_SL2Z] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `r:num` THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(r:num) < N` ASSUME_TAC THENL
   [UNDISCH_TAC `r <= N - 1` THEN UNDISCH_TAC `~(N = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `j = num_of_int((G:mat2)$1$2 rem &N)` THEN
  TRANS_TAC EQ_TRANS
   `cproduct (0..N-1)
     (\s. siegel_fun N (&r) (&((s + r * j) MOD N)) z pow
          (12 * N * (e:num->num->num) r ((s + r * j) MOD N)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `s:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(s:num) < N` ASSUME_TAC THENL
     [UNDISCH_TAC `s <= N - 1` THEN UNDISCH_TAC `~(N = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `G:mat2`; `r:num`; `s:num`]
      GAMMA1_SIEGEL_INDEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(SPECL [`N:num`; `e:num->num->num`]
      SIEGEL_EXPONENT_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `r * j:num`] NUMSEG_MOD_ADD_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\s. (s + r * j) MOD N`;
    `\t. siegel_fun N (&r) (&t) z pow (12 * N * (e:num->num->num) r t)`;
    `0..N-1`] CPRODUCT_IMAGE) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

the_interface := mg_siegel_saved_interface;;
type_invention_error := mg_siegel_saved_tie;;
