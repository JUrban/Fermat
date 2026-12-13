(* ======================================================================= *)
(* Level-one modular forms of the small weights 4, 6, 12 and 14 by their   *)
(* first q-coefficients: a_1 = 240 a_0 in weight 4, a_1 = -504 a_0 in      *)
(* weight 6, a cusp form of weight 12 is a_1 Delta, and weight 14 has no   *)
(* nonzero form with a_0 = 0.                                              *)
(* Level one inside Gamma0(N), weight-2 cusp forms of level Gamma0(1)      *)
(* and the integral q-expansions with constant term 1 in every weight      *)
(* 4a + 6b.                                                                *)
(* ======================================================================= *)
(* Pruned for this repository: 2 of the 8 theorems of this file are kept.    *)

needs "FLT/mf_etaunit.ml";;

(* ----------------------------------------------------------------------- *)
(* Level one inside Gamma0(N): since Gamma0(1) = SL2(Z), a level-one form  *)
(* is a form for every Gamma0(N) (N = 0 included), and a cusp form of      *)
(* weight 2 and level Gamma0(1) vanishes on the upper half plane           *)
(* (weight 2 < 12).                                                        *)
(* ----------------------------------------------------------------------- *)

let MODULAR_FORM_LEVEL_ONE_SUBGROUP = prove
 (`!k G f. G SUBSET group_carrier modular_group /\
  modular_form k (group_carrier modular_group) f ==> modular_form k G f`,
  REWRITE_TAC[MODULAR_FORM_ALT] THEN MESON_TAC[MODULAR_FORM_MULT_SUBSET]);;

(* ----------------------------------------------------------------------- *)
(* E4^a E6^b: in every weight 4a + 6b there is a level-one form whose      *)
(* q-coefficients are integers, with constant term 1. Integer-valued       *)
(* coefficient sequences are closed under the Cauchy product of            *)
(* QCOEFF_LEVEL_ONE_MUL, and E4, E6 and the constant 1 have them.          *)
(* ----------------------------------------------------------------------- *)

let LEVEL_ONE_INTEGRAL_QEXP_CONST_1 =
  let vsum_int = prove
 (`!(f:num->complex) s.
        FINITE s /\ (!i. i IN s ==> ?m. f i = Cx(real_of_int m))
        ==> ?m. vsum s f = Cx(real_of_int m)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `&0:int` THEN
    REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; int_of_num_th];
    MAP_EVERY X_GEN_TAC [`x:num`; `s:num->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m1:int`) ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `m2:int`) THEN
    EXISTS_TAC `m1 + m2:int` THEN
    ASM_SIMP_TAC[VSUM_CLAUSES; int_add_th; CX_ADD]]) in
  let cauchy_int = prove
 (`!(a:num->complex) b n.
        (!i. ?m. a i = Cx(real_of_int m)) /\ (!i. ?m. b i = Cx(real_of_int m))
        ==> ?m. vsum(0..n) (\i. a i * b(n - i)) = Cx(real_of_int m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC vsum_int THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN BETA_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `m2:int` o SPEC `n - i:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `m1:int` o SPEC `i:num`) THEN
  EXISTS_TAC `m1 * m2:int` THEN ASM_REWRITE_TAC[int_mul_th; CX_MUL]) in
  let int_mul = prove
 (`!k l f g.
     (modular_form k (group_carrier modular_group) f /\
      qcoefficient (&1) f 0 = Cx(&1) /\
      (!n. ?m. qcoefficient (&1) f n = Cx(real_of_int m))) /\
     (modular_form l (group_carrier modular_group) g /\
      qcoefficient (&1) g 0 = Cx(&1) /\
      (!n. ?m. qcoefficient (&1) g n = Cx(real_of_int m)))
     ==> modular_form (k + l) (group_carrier modular_group) (\z. f z * g z) /\
         qcoefficient (&1) (\z. f z * g z) 0 = Cx(&1) /\
         (!n. ?m. qcoefficient (&1) (\z. f z * g z) n = Cx(real_of_int m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULAR_FORM_PRODUCT] THEN
  MP_TAC(ISPECL [`k:num`; `l:num`; `f:complex->complex`; `g:complex->complex`]
         QCOEFF_LEVEL_ONE_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NUMSEG_SING; VSUM_SING; SUB_REFL] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID];
    GEN_TAC THEN MATCH_MP_TAC cauchy_int THEN ASM_REWRITE_TAC[]]) in
  let const_int = prove
 (`modular_form 0 (group_carrier modular_group) (\z. Cx(&1)) /\
  qcoefficient (&1) (\z. Cx(&1)) 0 = Cx(&1) /\
   (!n. ?m. qcoefficient (&1) (\z. Cx(&1)) n = Cx(real_of_int m))`,
  SIMP_TAC[MODULAR_FORM_CONST; QCOEFF_CONST; REAL_LT_01] THEN
  GEN_TAC THEN COND_CASES_TAC THENL
   [EXISTS_TAC `&1:int`; EXISTS_TAC `&0:int`] THEN
  REWRITE_TAC[int_of_num_th]) in
  let e4_int = prove
 (`modular_form 4 (group_carrier modular_group) (eisenstein_e 4) /\
  qcoefficient (&1) (eisenstein_e 4) 0 = Cx(&1) /\
   (!n. ?m. qcoefficient (&1) (eisenstein_e 4) n = Cx(real_of_int m))`,
  SIMP_TAC[EISNORM_MODULAR_FORM; QCOEFF_EISNORM; ARITH; EISNCOEFF_4_8] THEN
  GEN_TAC THEN COND_CASES_TAC THENL
   [EXISTS_TAC `&1:int`; EXISTS_TAC `&240 * &(divisor_sum 3 n):int`] THEN
  REWRITE_TAC[int_of_num_th; int_mul_th]) in
  let e6_int = prove
 (`modular_form 6 (group_carrier modular_group) (eisenstein_e 6) /\
  qcoefficient (&1) (eisenstein_e 6) 0 = Cx(&1) /\
   (!n. ?m. qcoefficient (&1) (eisenstein_e 6) n = Cx(real_of_int m))`,
  SIMP_TAC[EISNORM_MODULAR_FORM; QCOEFF_EISNORM; ARITH; EISNCOEFF_6] THEN
  GEN_TAC THEN COND_CASES_TAC THENL
   [EXISTS_TAC `&1:int`; EXISTS_TAC `--(&504 * &(divisor_sum 5 n)):int`] THEN
  REWRITE_TAC[int_of_num_th; int_mul_th; int_neg_th; CX_NEG]) in
  prove
 (`!a b. ?E. modular_form (4 * a + 6 * b) (group_carrier modular_group) E /\
  qcoefficient (&1) E 0 = Cx(&1) /\
            (!n. ?m. qcoefficient (&1) E n = Cx(real_of_int m))`,
  INDUCT_TAC THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `\z:complex. Cx(&1)` THEN
      REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; const_int];
      FIRST_X_ASSUM(X_CHOOSE_TAC `E:complex->complex`) THEN
      EXISTS_TAC `\z. eisenstein_e 6 z * (E:complex->complex) z` THEN
      REWRITE_TAC[ARITH_RULE `4 * 0 + 6 * SUC b = 6 + (4 * 0 + 6 * b)`] THEN
      MATCH_MP_TAC int_mul THEN ASM_REWRITE_TAC[ETA_AX; e6_int]];
    GEN_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `E:complex->complex` o SPEC `b:num`) THEN
    EXISTS_TAC `\z. eisenstein_e 4 z * (E:complex->complex) z` THEN
    REWRITE_TAC[ARITH_RULE `4 * SUC a + 6 * b = 4 + (4 * a + 6 * b)`] THEN
    MATCH_MP_TAC int_mul THEN ASM_REWRITE_TAC[ETA_AX; e4_int]]);;
