(* ========================================================================= *)
(* Level one: structure of the spaces M_k, identities, and j.                *)
(*                                                                           *)
(* LEVEL_ONE_WEIGHT_ZERO_CONST: a form of weight 0 is constant, by the       *)
(* maximum modulus principle for its q-expansion function on a disc that     *)
(* contains the image of the fundamental domain. LEVEL_ONE_STURM: a form in  *)
(* M_k whose q-coefficients vanish for 12n <= k is zero, since f^12 /        *)
(* Delta^k then lies in M_0 and tends to 0 at infinity.                      *)
(*                                                                           *)
(* With linearity and the Cauchy product of q-expansions this gives: M_k = 0 *)
(* for odd k and for k = 2; S_k = 0 for k < 12; S_12 = C Delta; S_k = Delta  *)
(* M_{k-12}; and M_k = C E_k + S_k, where E_k = G_k / (2 zeta(k)). Comparing *)
(* coefficients in E4^2 = E8 and E4 E6 = E10 gives the constants 240, 480    *)
(* and -504, hence zeta(4) = pi^4/90 and zeta(6) = pi^6/945, and also        *)
(* 1728 Delta = E4^3 - E6^2 and sigma_7 = sigma_3 + 120 sigma_3 * sigma_3.   *)
(*                                                                           *)
(* LEVEL_ONE_DIMENSION: the first mfdim k coefficients of a form in M_k can  *)
(* be prescribed arbitrarily and determine the form. Here mfdim k is         *)
(* floor(k/12) + 1 for even k, except floor(k/12) when k == 2 (mod 12),      *)
(* and 0 for odd k. A triangular basis is E_{k-12j} Delta^j with E_0 = 1.    *)
(* Finally the modular invariant j = E4^3 / Delta is SL2(Z)-invariant and    *)
(* takes every complex value (KLEIN_J_SURJECTIVE).                           *)
(* ========================================================================= *)
(* Pruned for this repository: 79 of the 98 theorems of this file are kept.  *)

needs "FLT/mf_level1.ml";;
let mf_structure_saved_interface = !the_interface;;
(* The library's modular invariant j.                                        *)
needs "Modular/klein_j.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Modular forms of weight 0 for SL2(Z) are constant.                        *)
(* ------------------------------------------------------------------------- *)

let QNOME_FDOM_LE = prove
 (`!w. w IN modular_fundamental_domain ==> norm(nome (&1) w) <= exp(--pi)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[NORM_NOME; REAL_EXP_MONO_LE; REAL_DIV_1] THEN
  REWRITE_TAC[REAL_LE_NEG2] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `pi * &1 <= pi * (&2 * y) ==> pi <= &2 *
    pi * y`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC);;

let MODULAR_FORM_0_INVARIANT = prove
 (`!f A z. modular_form 0 (group_carrier modular_group) f /\
  A IN group_carrier modular_group /\ z IN upper_halfplane
           ==> f(fractional_linear A z) = f z`,
  REWRITE_TAC[MODULAR_FORM_LEVEL_ONE] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`A:mat2`; `z:complex`]) THEN
  ASM_REWRITE_TAC[SLASH_APPLY; complex_pow; COMPLEX_INV_1; COMPLEX_MUL_LID]);;

let LEVEL_ONE_WEIGHT_ZERO_CONST = prove
 (`!f. modular_form 0 (group_carrier modular_group) f
  ==> ?c. !z. z IN upper_halfplane ==> f z = c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[MODULAR_FORM_LEVEL_ONE]) THEN
  SUBGOAL_THEN
   `!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
       ==> (f:complex->complex)(fractional_linear A z) = f z`
  ASSUME_TAC THENL [ASM_MESON_TAC[MODULAR_FORM_0_INVARIANT]; ALL_TAC] THEN
  MP_TAC(SPECL [`&1`; `f:complex->complex`] QEXPANSION_FUNCTION_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_01] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM FRACTIONAL_LINEAR_T] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[MAT2_T_IN_SL2Z];
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `exp(--pi) < &1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LT] THEN MP_TAC PI_POS THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\w. norm((g:complex->complex) w)`;
                 `cball(Cx(&0),exp(--pi))`] CONTINUOUS_ATTAINS_SUP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPACT_CBALL; CBALL_EQ_EMPTY; o_DEF] THEN CONJ_TAC THENL
     [MP_TAC(SPEC `--pi` REAL_EXP_POS_LT) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ball(Cx(&0),&1)` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
    REWRITE_TAC[SUBSET; IN_CBALL; IN_BALL] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:complex` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!w. w IN ball(Cx(&0),&1) ==> norm((g:complex->complex) w) <= norm(g q0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `w = Cx(&0)` THENL
     [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[CENTRE_IN_CBALL] THEN MP_TAC(SPEC `--pi`
        REAL_EXP_POS_LT) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `mf_qlog (&1) w IN upper_halfplane /\
        nome (&1) (mf_qlog (&1) w) = w`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[QLOG_UHP; QNOME_QLOG; REAL_LT_01]; ALL_TAC] THEN
    MP_TAC(SPEC `mf_qlog (&1) w` MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `A:mat2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(g:complex->complex) w =
         g(nome (&1) (fractional_linear A (mf_qlog (&1) w)))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM th]) THEN
      ASM_SMT_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE; SUBSET];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; IN_CBALL_0] THEN
    MATCH_MP_TAC QNOME_FDOM_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:complex->complex`; `ball(Cx(&0),&1)`; `ball(Cx(&0),&1)`;
                 `q0:complex`] MAXIMUM_MODULUS_PRINCIPLE) THEN
  ASM_REWRITE_TAC[OPEN_BALL; CONNECTED_BALL; SUBSET_REFL] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `q0 IN cball(Cx(&0),exp(--pi))` THEN
    REWRITE_TAC[IN_BALL; IN_CBALL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN EXISTS_TAC `c:complex` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_MESON_TAC[QNOME_IN_BALL; REAL_LT_01]);;

(* ------------------------------------------------------------------------- *)
(* Shifting q-expansions: order of vanishing at infinity.                    *)
(* ------------------------------------------------------------------------- *)

let SUMS_ZERO_PREFIX = prove
 (`!f:num->real^N l m.
        (f sums l) (from 0) /\ (!n. n < m ==> f n = vec 0)
        ==> (f sums l) (from m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sums] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\n. vsum (from m INTER (0..n)) (f:num->real^N)) =
    (\n. vsum (from 0 INTER (0..n)) f)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_FROM; LE_0; IN_NUMSEG] THEN
    ASM_MESON_TAC[NOT_LE];
    ASM_REWRITE_TAC[]]);;

let QEXPANSION_SHIFT = prove
 (`!h f a m.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!n. n < m ==> a n = Cx(&0))
        ==> !z. z IN upper_halfplane
                ==> ((\n. a(n + m) * nome h z pow n) sums
                     (f z / nome h z pow m)) (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(nome h z pow m = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `((\n. a n * nome h z pow n) sums f z) (from m)` MP_TAC THENL
   [MATCH_MP_TAC SUMS_ZERO_PREFIX THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `\n. (a:num->complex) n * nome h z pow n`;
                 `(f:complex->complex) z`; `0`] SUMS_REINDEX) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  DISCH_TAC THEN MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\n. inv(nome h z pow m) * (a(n + m) * nome h z pow (n + m))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_POW_ADD] THEN
    UNDISCH_TAC `~(nome h z pow m = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    SUBGOAL_THEN
     `(f:complex->complex) z / nome h z pow m = inv(nome h z pow m) * f z`
    SUBST1_TAC THENL
     [REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]]);;

let QEXPANSION_ORDER_BOUND = prove
 (`!h f a m.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!n. n < m ==> a n = Cx(&0))
        ==> ?c B. &0 < c /\
                  !z. c <= Im z ==> norm(f z) <= B * norm(nome h z) pow m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `\z. (f:complex->complex) z / nome h z pow m`;
                 `\n. (a:num->complex)(n + m)`] QEXPANSION_LIMIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QEXPANSION_SHIFT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `&1`) THEN REWRITE_TAC[REAL_LT_01; ADD_CLAUSES] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN STRIP_TAC THEN
  EXISTS_TAC `norm((a:num->complex) m) + &1` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(nome h z pow m = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm((f:complex->complex) z) =
    norm(f z / nome h z pow m) * norm(nome h z) pow m`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_POW; GSYM COMPLEX_NORM_MUL] THEN
    AP_TERM_TAC THEN UNDISCH_TAC `~(nome h z pow m = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
  UNDISCH_TAC `norm((f:complex->complex) z / nome h z pow m - a m) < &1` THEN
  CONV_TAC NORM_ARITH);;

let DELTA_BELOW = prove
 (`?c. &0 < c /\ !z. c <= Im z
  ==> norm(nome (&1) z) / &2 <= norm(modular_discriminant z)`,
  MP_TAC(ISPECL [`&1`; `\z. modular_discriminant z / nome (&1) z pow 1`;
                 `\n. higher_complex_derivative (n + 1) deltag (Cx(&0)) /
                      Cx(&(FACT(n + 1)))`] QEXPANSION_LIMIT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_LT_01] THEN
    MP_TAC(ISPECL [`&1`; `modular_discriminant`;
                   `\n. higher_complex_derivative n deltag (Cx(&0)) /
                        Cx(&(FACT n))`; `1`] QEXPANSION_SHIFT) THEN
    REWRITE_TAC[REAL_LT_01; DELTA_QEXPANSION] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ARITH_RULE `n < 1 <=> n = 0`] THEN GEN_TAC THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[higher_complex_derivative; FACT; COMPLEX_DIV_1; deltag;
                  COMPLEX_MUL_LZERO];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &2`) THEN
  REWRITE_TAC[ADD_CLAUSES; DELTA_COEFF_1; COMPLEX_POW_1] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`&1`; `z:complex`] NOME_NZ) THEN
  SPEC_TAC(`nome (&1) z`,`q:complex`) THEN GEN_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN DISCH_TAC THEN
  SUBGOAL_THEN `norm(modular_discriminant z) =
      norm(modular_discriminant z / q) * norm(q:complex)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `~(norm(q:complex) = &0)` THEN
    REWRITE_TAC[COMPLEX_NORM_ZERO] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&1 / &2 * q <= x * q ==> q / &2 <= x * q`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  UNDISCH_TAC `norm(modular_discriminant z / q - Cx(&1)) < &1 / &2` THEN
  MP_TAC(SPEC `&1` COMPLEX_NORM_CX) THEN REWRITE_TAC[REAL_ABS_NUM] THEN
  CONV_TAC NORM_ARITH);;

(* ------------------------------------------------------------------------- *)
(* The Sturm bound at level one, via f^12 / Delta^k in M_0.                  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_LEVEL_ONE_TRANSFORM = prove
 (`!k f A z. modular_form k (group_carrier modular_group) f /\
  A IN group_carrier modular_group /\ z IN upper_halfplane
             ==> f(fractional_linear A z) = automorphy_factor A z pow k * f z`,
  REWRITE_TAC[MODULAR_FORM_LEVEL_ONE] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`A:mat2`; `z:complex`]) THEN
  ASM_REWRITE_TAC[SLASH_APPLY] THEN
  SUBGOAL_THEN `~(automorphy_factor A z pow k = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_POW_EQ_0; AUTOMORPHY_FACTOR_NONZERO_MODULAR];
    CONV_TAC COMPLEX_FIELD]);;

let LEVEL_ONE_STURM = prove
 (`!k f. modular_form k (group_carrier modular_group) f /\
         (!n. 12 * n <= k ==> qcoefficient (&1) f n = Cx(&0))
         ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) holomorphic_on
      upper_halfplane` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULAR_FORM_LEVEL_ONE]; ALL_TAC] THEN
  ABBREV_TAC `m = k DIV 12 + 1` THEN
  SUBGOAL_THEN `k + 1 <= 12 * m /\ !n. n < m ==> 12 * n <= k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN MP_TAC(SPECL [`k:num`; `12`] DIVISION) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `f:complex->complex`]
    MODULAR_FORM_LEVEL_ONE_QEXPANSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`&1`; `f:complex->complex`; `qcoefficient (&1) f`; `m:num`]
    QEXPANSION_ORDER_BOUND) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[REAL_LT_01]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `B:real`
    STRIP_ASSUME_TAC)) THEN
  X_CHOOSE_THEN `c2:real` STRIP_ASSUME_TAC DELTA_BELOW THEN
  ABBREV_TAC `ff =
      \z. (f:complex->complex) z pow 12 / modular_discriminant z pow k` THEN
  SUBGOAL_THEN
   `!z. max (&1) (max c1 c2) <= Im z
        ==> norm((ff:complex->complex) z) <=
            (B pow 12 * &2 pow k) * norm(nome (&1) z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:complex) IN upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < norm(nome (&1) z) /\ norm(nome (&1) z) < &1`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NORM_QNOME_1_LT] THEN
      REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0; NOME_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm((f:complex->complex) z) <= B * norm(nome (&1) z) pow m /\
      norm(nome (&1) z) / &2 <= norm(modular_discriminant z)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `r = norm(nome (&1) z)` THEN
    EXPAND_TAC "ff" THEN
    REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(B pow 12 * (r:real) pow (k + 1)) / (r pow k / &2 pow k)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[NORM_POS_LE];
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(B * (r:real) pow m) pow 12` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[REAL_POW_MUL; REAL_POW_POW] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
           [REWRITE_TAC[ARITH_RULE `12 = 6 * 2`; GSYM REAL_POW_POW;
                        REAL_LE_POW_2];
            MATCH_MP_TAC REAL_POW_MONO_INV THEN
            ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[] THEN
            ASM_REAL_ARITH_TAC]];
        REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LE THEN
        REWRITE_TAC[NORM_POS_LE];
        MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_LT_INV_EQ] THEN
          CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[GSYM real_div; GSYM REAL_POW_DIV] THEN
          MATCH_MP_TAC REAL_POW_LE2 THEN
          CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]]]];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
      SUBGOAL_THEN `~(r pow k = &0) /\ ~(&2 pow k = &0)` MP_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_NZ THEN ASM_REAL_ARITH_TAC;
        CONV_TAC REAL_FIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_form 0 (group_carrier modular_group) ff` MP_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_LEVEL_ONE] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "ff" THEN MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      SIMP_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO] THEN
      CONJ_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      ASM_REWRITE_TAC[HOLOMORPHIC_ON_MODULAR_DISCRIMINANT; ETA_AX];
      MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
      REWRITE_TAC[SLASH_APPLY; complex_pow; COMPLEX_INV_1;
        COMPLEX_MUL_LID] THEN
      EXPAND_TAC "ff" THEN
      ASM_SIMP_TAC[MODULAR_FORM_LEVEL_ONE_TRANSFORM;
                   MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR] THEN
      REWRITE_TAC[COMPLEX_POW_MUL] THEN
      SUBGOAL_THEN `(automorphy_factor A z pow 12) pow k =
          (automorphy_factor A z pow k) pow 12`
      SUBST1_TAC THENL
       [REWRITE_TAC[COMPLEX_POW_POW] THEN REWRITE_TAC[MULT_SYM]; ALL_TAC] THEN
      SUBGOAL_THEN `~(automorphy_factor A z pow k = Cx(&0)) /\
          ~(modular_discriminant z pow k = Cx(&0))`
      MP_TAC THENL
       [ASM_SIMP_TAC[COMPLEX_POW_EQ_0; AUTOMORPHY_FACTOR_NONZERO_MODULAR;
                     MODULAR_DISCRIMINANT_NONZERO];
        CONV_TAC COMPLEX_FIELD];
      REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
      MAP_EVERY EXISTS_TAC [`B pow 12 * &2 pow k`; `max (&1) (max c1 c2)`] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(B pow 12 * &2 pow k) * norm(nome (&1) z)` THEN
      ASM_SIMP_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [REWRITE_TAC[ARITH_RULE `12 = 6 * 2`; GSYM REAL_POW_POW;
                      REAL_LE_POW_2];
          MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC NORM_QNOME_1_LT THEN
        REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex` o
    MATCH_MP LEVEL_ONE_WEIGHT_ZERO_CONST) THEN
  SUBGOAL_THEN `c = Cx(&0)` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
    REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
    ABBREV_TAC `K = B pow 12 * &2 pow k` THEN
    MP_TAC(SPECL [`&1`; `norm(c:complex) / (abs K + &1)`] QNOME_SMALL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_LT_01] THEN MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c3:real` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `y = max c3 (max (&1) (max c1 c2))` THEN
    SUBGOAL_THEN `&1 <= y /\ c3 <= y /\ max (&1) (max c1 c2) <= y`
    STRIP_ASSUME_TAC THENL [EXPAND_TAC "y" THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `Im(ii * Cx y) = y` ASSUME_TAC THENL
     [REWRITE_TAC[IM_MUL_II; RE_CX]; ALL_TAC] THEN
    SUBGOAL_THEN `(ff:complex->complex)(ii * Cx y) = c` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `norm(c:complex) <= K * norm(nome (&1) (ii * Cx y))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ii * Cx y`) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `t = norm(nome (&1) (ii * Cx y))` THEN
    SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH `&0 < abs k + &1`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= t` ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `K * t <= (abs K + &1) * t` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "ff" THEN
  REWRITE_TAC[complex_div; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0;
              COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Closure properties of spaces of modular and cusp forms.                   *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_IMP_MODULAR_FORM = prove
 (`!k G f. cusp_form k G f ==> modular_form k G f`,
  SIMP_TAC[CUSP_FORM_ALT; MODULAR_FORM_ALT;
           CUSP_FORM_MULT_IMP_MODULAR_FORM_MULT]);;

let MODULAR_FORM_HOLOMORPHIC = prove
 (`!k G f. modular_form k G f ==> f holomorphic_on upper_halfplane`,
  SIMP_TAC[MODULAR_FORM]);;

let MODULAR_FORM_ADD = prove
 (`!k G f g. modular_form k G f /\ modular_form k G g
             ==> modular_form k G (\z. f z + g z)`,
  SIMP_TAC[MODULAR_FORM_ALT; MODULAR_FORM_MULT_ADD]);;

let MODULAR_FORM_CMUL = prove
 (`!k G c f. modular_form k G f ==> modular_form k G (\z. c * f z)`,
  SIMP_TAC[MODULAR_FORM_ALT; MODULAR_FORM_MULT_CMUL]);;

let MODULAR_FORM_SUB = prove
 (`!k G f g. modular_form k G f /\ modular_form k G g
             ==> modular_form k G (\z. f z - g z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. (f:complex->complex) z - g z) =
                (\z. f z + (\z. --Cx(&1) * g z) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC MODULAR_FORM_ADD THEN ASM_SIMP_TAC[MODULAR_FORM_CMUL]]);;

let CUSP_FORM_ADD = prove
 (`!k G f g. cusp_form k G f /\ cusp_form k G g
             ==> cusp_form k G (\z. f z + g z)`,
  SIMP_TAC[CUSP_FORM_ALT; CUSP_FORM_MULT_ADD]);;

let CUSP_FORM_CMUL = prove
 (`!k G c f. cusp_form k G f ==> cusp_form k G (\z. c * f z)`,
  SIMP_TAC[CUSP_FORM_ALT; CUSP_FORM_MULT_CMUL]);;

let CUSP_FORM_SUB = prove
 (`!k G f g. cusp_form k G f /\ cusp_form k G g
             ==> cusp_form k G (\z. f z - g z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. (f:complex->complex) z - g z) =
                (\z. f z + (\z. --Cx(&1) * g z) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC CUSP_FORM_ADD THEN ASM_SIMP_TAC[CUSP_FORM_CMUL]]);;

let MODULAR_FORM_PRODUCT = prove
 (`!k l G f g. modular_form k G f /\ modular_form l G g
               ==> modular_form (k + l) G (\z. f z * g z)`,
  REWRITE_TAC[MODULAR_FORM_ALT] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `l:num`; `G:mat2->bool`; `\A:mat2. Cx(&1)`;
                 `\A:mat2. Cx(&1)`; `f:complex->complex`;
                 `g:complex->complex`] MODULAR_FORM_MULT_PRODUCT) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID]);;

let CUSP_MODULAR_FORM_PRODUCT = prove
 (`!k l G f g. modular_form k G f /\ cusp_form l G g
               ==> cusp_form (k + l) G (\z. f z * g z)`,
  REWRITE_TAC[MODULAR_FORM_ALT; CUSP_FORM_ALT] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `l:num`; `G:mat2->bool`; `\A:mat2. Cx(&1)`;
                 `\A:mat2. Cx(&1)`; `f:complex->complex`;
                 `g:complex->complex`] CUSP_MODULAR_FORM_MULT_PRODUCT) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID]);;

let MODULAR_FORM_CONST = prove
 (`!G c. modular_form 0 G (\z. c)`,
  REWRITE_TAC[MODULAR_FORM; MODULAR_SLASH_NUM; complex_pow; COMPLEX_INV_1;
              COMPLEX_MUL_LID; HOLOMORPHIC_ON_CONST;
              BOUNDED_AT_INFINITY_CONST]);;

let MODULAR_FORM_POW = prove
 (`!k G f n. modular_form k G f ==> modular_form (n * k) G (\z. f z pow n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  REWRITE_TAC[MULT_CLAUSES; complex_pow; MODULAR_FORM_CONST] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN
  ASM_REWRITE_TAC[]);;

let MODULAR_FORM_MULT_EQ = prove
 (`!k G m f g.
        G SUBSET group_carrier modular_group /\
            (!z. z IN upper_halfplane ==> f z = g z)
        ==> (modular_form_mult k G m f <=> modular_form_mult k G m g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
       ==> modular_slash (&k) A f z = modular_slash (&k) A g z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[SLASH_APPLY] THEN AP_TERM_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[INT_LT_01];
    ALL_TAC] THEN
  REWRITE_TAC[modular_form_mult] THEN BINOP_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_TRANSFORM]; ALL_TAC] THEN
  BINOP_TAC THENL
   [ASM_SMT_TAC[SUBSET];
    AP_TERM_TAC THEN ABS_TAC THEN
    ASM_CASES_TAC `(A:mat2) IN group_carrier modular_group` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_EQ THEN ASM_SIMP_TAC[]]);;

let CUSP_FORM_MULT_EQ = prove
 (`!k G m f g.
        G SUBSET group_carrier modular_group /\
            (!z. z IN upper_halfplane ==> f z = g z)
        ==> (cusp_form_mult k G m f <=> cusp_form_mult k G m g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
       ==> modular_slash (&k) A f z = modular_slash (&k) A g z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[SLASH_APPLY] THEN AP_TERM_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[INT_LT_01];
    ALL_TAC] THEN
  REWRITE_TAC[cusp_form_mult] THEN BINOP_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_TRANSFORM]; ALL_TAC] THEN
  BINOP_TAC THENL
   [ASM_SMT_TAC[SUBSET];
    AP_TERM_TAC THEN ABS_TAC THEN
    ASM_CASES_TAC `(A:mat2) IN group_carrier modular_group` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC VANISHING_AT_INFINITY_EQ THEN ASM_SIMP_TAC[]]);;

let MODULAR_FORM_EQ = prove
 (`!k G f g. G SUBSET group_carrier modular_group /\
  (!z. z IN upper_halfplane ==> f z = g z)
             ==> (modular_form k G f <=> modular_form k G g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_FORM_ALT] THEN
  MATCH_MP_TAC MODULAR_FORM_MULT_EQ THEN ASM_REWRITE_TAC[]);;

let CUSP_FORM_EQ = prove
 (`!k G f g. G SUBSET group_carrier modular_group /\
  (!z. z IN upper_halfplane ==> f z = g z)
             ==> (cusp_form k G f <=> cusp_form k G g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CUSP_FORM_ALT] THEN
  MATCH_MP_TAC CUSP_FORM_MULT_EQ THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Odd weight: the element -I kills everything unless the multiplier agrees. *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_MULT_NEG_ID = prove
 (`!k G m f. modular_form_mult k G m f /\
  mat2_neg (ring_matrix_1 integer_ring) IN G /\
             ~(m(mat2_neg (ring_matrix_1 integer_ring)) = (--Cx(&1)) pow k)
             ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REWRITE_TAC[modular_form_mult] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
                [`mat2_neg (ring_matrix_1 integer_ring)`; `z:complex`]) THEN
  ASM_REWRITE_TAC[SLASH_NEG; SLASH_ID; COMPLEX_EQ_MUL_RCANCEL] THEN
  ASM_MESON_TAC[]);;

let MODULAR_FORM_LEVEL_ONE_ODD = prove
 (`!k f. modular_form k (group_carrier modular_group) f /\ ODD k
  ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REWRITE_TAC[MODULAR_FORM_ALT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_FORM_MULT_NEG_ID THEN
  MAP_EVERY EXISTS_TAC
  [`k:num`; `group_carrier modular_group`; `\A:mat2. Cx(&1)`] THEN
  ASM_REWRITE_TAC[MAT2_NEG_IN_SL2Z; MAT2_ID_IN_SL2Z; COMPLEX_POW_NEG;
                  COMPLEX_POW_ONE; GSYM NOT_ODD] THEN
  REWRITE_TAC[COMPLEX_EQ; RE_NEG; RE_CX; IM_NEG; IM_CX] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Linearity and products of q-expansions.                                   *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_ADD = prove
 (`!h f g a b.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. z IN upper_halfplane
         ==> ((\n. b n * nome h z pow n) sums g z) (from 0))
        ==> qcoefficient h (\z. f z + g z) = \n. a n + b n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN
  MATCH_MP_TAC SERIES_ADD THEN ASM_SIMP_TAC[]);;

let QCOEFF_SUB = prove
 (`!h f g a b.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. z IN upper_halfplane
         ==> ((\n. b n * nome h z pow n) sums g z) (from 0))
        ==> qcoefficient h (\z. f z - g z) = \n. a n - b n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
  MATCH_MP_TAC SERIES_SUB THEN ASM_SIMP_TAC[]);;

let QCOEFF_CMUL = prove
 (`!h f a c.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> qcoefficient h (\z. c * f z) = \n. c * a n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[]);;

let QEXPANSION_ABSCONV = prove
 (`!h f a z.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        z IN upper_halfplane
        ==> summable (from 0) (\n. lift(norm(a n * nome h z pow n)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `norm(nome h z) < &1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`h:real`; `z:complex`] QNOME_IN_BALL) THEN
    ASM_REWRITE_TAC[IN_BALL_CX0];
    ALL_TAC] THEN
  ABBREV_TAC `w = Cx((norm(nome h z) + &1) / &2)` THEN
  SUBGOAL_THEN `norm(nome h z) < norm(w:complex) /\ norm(w:complex) < &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[COMPLEX_NORM_CX] THEN
    MP_TAC(ISPEC `nome h z` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`]
    QSERIES_SUMS_BALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN
  ASM_REWRITE_TAC[IN_BALL_CX0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:num->complex`; `from 0`; `nome h z`; `w:complex`]
    POWER_SERIES_CONV_IMP_ABSCONV) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[summable]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `real_summable (from 0) (\n. norm((a:num->complex) n * nome h z pow n))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_SUMMABLE_COMPLEX; o_DEF];
    REWRITE_TAC[REAL_SUMMABLE; o_DEF]]);;

let QEXPANSION_MUL = prove
 (`!h f g a b.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. z IN upper_halfplane
         ==> ((\n. b n * nome h z pow n) sums g z) (from 0))
        ==> !z. z IN upper_halfplane
                ==> ((\n. vsum(0..n) (\i. a i * b(n - i)) * nome h z pow n)
                     sums (f z * g z)) (from 0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\n. vsum(0..n) (\i. ((a:num->complex) i * nome h z pow i) *
                        ((b:num->complex)(n - i) * nome h z pow
                          (n - i)))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `nome h z pow n = nome h z pow i * nome h z pow (n - i)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      CONV_TAC COMPLEX_RING];
    MP_TAC(ISPECL [`\n. (a:num->complex) n * nome h z pow n`;
                   `\n. (b:num->complex) n * nome h z pow n`;
                   `(f:complex->complex) z`; `(g:complex->complex) z`]
      SERIES_COMPLEX_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN DISJ1_TAC THEN MATCH_MP_TAC QEXPANSION_ABSCONV THEN
    EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[]]);;

let QCOEFF_MUL = prove
 (`!h f g a b.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. z IN upper_halfplane
         ==> ((\n. b n * nome h z pow n) sums g z) (from 0))
        ==> qcoefficient h (\z. f z * g z) =
            \n. vsum(0..n) (\i. a i * b(n - i))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QEXPANSION_MUL THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same for level one forms, with their own coefficients.                *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_LEVEL_ONE_SUB = prove
 (`!k f g. modular_form k (group_carrier modular_group) f /\
  modular_form k (group_carrier modular_group) g
           ==> qcoefficient (&1) (\z. f z - g z) =
               \n. qcoefficient (&1) f n - qcoefficient (&1) g n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_SUB THEN
  REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THEN
  MATCH_MP_TAC MODULAR_FORM_LEVEL_ONE_QEXPANSION THEN
  EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]);;

let QCOEFF_LEVEL_ONE_CMUL = prove
 (`!k c f. modular_form k (group_carrier modular_group) f
           ==> qcoefficient (&1) (\z. c * f z) =
               \n. c * qcoefficient (&1) f n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_CMUL THEN
  REWRITE_TAC[REAL_LT_01] THEN
  MATCH_MP_TAC MODULAR_FORM_LEVEL_ONE_QEXPANSION THEN
  EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]);;

let QCOEFF_LEVEL_ONE_MUL = prove
 (`!k l f g. modular_form k (group_carrier modular_group) f /\
  modular_form l (group_carrier modular_group) g
             ==> qcoefficient (&1) (\z. f z * g z) =
                 \n. vsum(0..n)
                     (\i. qcoefficient (&1) f i *
                      qcoefficient (&1) g (n - i))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_MUL THEN
  REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THEN
  MATCH_MP_TAC MODULAR_FORM_LEVEL_ONE_QEXPANSION THEN ASM_MESON_TAC[]);;

let QCOEFF_DELTA = prove
 (`qcoefficient (&1) modular_discriminant =
   \n. higher_complex_derivative n deltag (Cx(&0)) / Cx(&(FACT n))`,
  MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01; DELTA_QEXPANSION]);;

let QCOEFF_DELTA_0_1 = prove
 (`qcoefficient (&1) modular_discriminant 0 = Cx(&0) /\
  qcoefficient (&1) modular_discriminant 1 = Cx(&1)`,
  REWRITE_TAC[QCOEFF_DELTA; DELTA_COEFF_1] THEN
  REWRITE_TAC[higher_complex_derivative; FACT; COMPLEX_DIV_1; deltag;
              COMPLEX_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* Consequences of the Sturm bound at level one.                             *)
(* ------------------------------------------------------------------------- *)

let LEVEL_ONE_STURM_EQ = prove
 (`!k f g. modular_form k (group_carrier modular_group) f /\
  modular_form k (group_carrier modular_group) g /\
           (!n. 12 * n <= k ==> qcoefficient (&1) f n = qcoefficient (&1) g n)
           ==> !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `\z. (f:complex->complex) z - g z`]
    LEVEL_ONE_STURM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORM_SUB THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`k:num`; `f:complex->complex`; `g:complex->complex`]
        QCOEFF_LEVEL_ONE_SUB) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[COMPLEX_SUB_REFL]];
    REWRITE_TAC[COMPLEX_SUB_0]]);;

let MODULAR_FORM_LEVEL_ONE_CUSP = prove
 (`!k f. modular_form k (group_carrier modular_group) f
         ==>
         (cusp_form k (group_carrier modular_group) f
          <=> qcoefficient (&1) f 0 = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_FORM_LEVEL_ONE_QEXPANSION) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`&1`; `f:complex->complex`; `qcoefficient (&1) f`]
    QEXPANSION_VANISHING) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_FORM_LEVEL_ONE]) THEN
  ASM_REWRITE_TAC[CUSP_FORM_LEVEL_ONE]);;

let CUSP_FORM_LEVEL_ONE_QCOEFF_0 = prove
 (`!k f. cusp_form k (group_carrier modular_group) f
  ==> qcoefficient (&1) f 0 = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `f:complex->complex`]
    MODULAR_FORM_LEVEL_ONE_CUSP) THEN
  ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM]);;

let CUSP_FORM_LEVEL_ONE_SMALL = prove
 (`!k f. cusp_form k (group_carrier modular_group) f /\ k < 12
  ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LEVEL_ONE_STURM THEN
  EXISTS_TAC `k:num` THEN ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `n = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC CUSP_FORM_LEVEL_ONE_QCOEFF_0 THEN EXISTS_TAC `k:num` THEN
  ASM_REWRITE_TAC[]);;

let CUSP_FORM_DIV_DELTA = prove
 (`!k f. cusp_form k (group_carrier modular_group) f /\ 12 <= k
         ==> modular_form (k - 12) (group_carrier modular_group)
             (\z. f z / modular_discriminant z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `modular_form k (group_carrier modular_group) f` ASSUME_TAC
  THENL
   [ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM]; ALL_TAC] THEN
  REWRITE_TAC[MODULAR_FORM_LEVEL_ONE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
    REWRITE_TAC[MODULAR_DISCRIMINANT_NONZERO;
                HOLOMORPHIC_ON_MODULAR_DISCRIMINANT] THEN
    ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC];
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SLASH_APPLY; MODULAR_FORM_LEVEL_ONE_TRANSFORM;
                 MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR] THEN
    SUBGOAL_THEN `automorphy_factor A z pow k =
        automorphy_factor A z pow (k - 12) * automorphy_factor A z pow 12`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(automorphy_factor A z pow (k - 12) = Cx(&0)) /\
         ~(automorphy_factor A z pow 12 = Cx(&0)) /\
      ~(modular_discriminant z = Cx(&0))`
    MP_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_POW_EQ_0; AUTOMORPHY_FACTOR_NONZERO_MODULAR;
                   MODULAR_DISCRIMINANT_NONZERO];
      ALL_TAC] THEN
    SPEC_TAC(`automorphy_factor A z pow 12`,`u:complex`) THEN
    SPEC_TAC(`automorphy_factor A z pow (k - 12)`,`v:complex`) THEN
    REPEAT GEN_TAC THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
    MP_TAC(ISPECL [`&1`; `f:complex->complex`; `qcoefficient (&1) f`; `1`]
      QEXPANSION_ORDER_BOUND) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_LT_01; ARITH_RULE `n < 1 <=> n = 0`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULAR_FORM_LEVEL_ONE_QEXPANSION THEN
        EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
        GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC CUSP_FORM_LEVEL_ONE_QCOEFF_0 THEN
        EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_1] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `B:real`
      STRIP_ASSUME_TAC)) THEN
    X_CHOOSE_THEN `c2:real` STRIP_ASSUME_TAC DELTA_BELOW THEN
    MAP_EVERY EXISTS_TAC [`&2 * B`; `max c1 c2`] THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < norm(nome (&1) z)` ASSUME_TAC THENL
     [REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0; NOME_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `norm((f:complex->complex) z) <= B * norm(nome (&1) z) /\
      norm(nome (&1) z) / &2 <= norm(modular_discriminant z)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < norm(modular_discriminant z)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 <= B * norm(nome (&1) z)` MP_TAC THENL
       [MP_TAC(ISPEC `(f:complex->complex) z` NORM_POS_LE) THEN
        ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_LE_MUL_EQ]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `B * norm(nome (&1) z)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `(&2 * B) * d = B * (&2 * d)`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Normalized Eisenstein series E_k = G_k / (2 zeta(k)).                     *)
(* ------------------------------------------------------------------------- *)

let ZETAK_GE_1 = prove
 (`!k. 2 <= k ==> &1 <= zetak k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ZETAK_SUMS) THEN
  MP_TAC(ISPECL [`\n. inv(&n pow k)`; `from 0`; `{1}`]
    REAL_PARTIAL_SUMS_LE_INFSUM_GEN) THEN
  REWRITE_TAC[FINITE_SING; SING_SUBSET; IN_FROM; LE_0; SUM_SING] THEN
  REWRITE_TAC[REAL_POW_ONE; REAL_INV_1; REAL_LE_INV_EQ] THEN
  ANTS_TAC THENL
   [SIMP_TAC[REAL_POW_LE; REAL_POS] THEN ASM_MESON_TAC[real_summable];
    ASM_MESON_TAC[REAL_INFSUM_UNIQUE]]);;

let EISENSTEIN_E_EISENSTEIN_G = prove
 (`!k z. EVEN k /\ 4 <= k /\ z IN upper_halfplane
         ==> eisenstein_e k z = eisenstein_g k z / Cx(&2 * zetak k)`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EISENSTEIN_G_EISENSTEIN_E] THEN
  MP_TAC(SPEC `k:num` RIEMANN_ZETA_NUM_NONZERO) THEN
  ASM_SIMP_TAC[RIEMANN_ZETA_NUM_ZETAK; ARITH_RULE `4 <= k ==> 2 <= k`] THEN
  REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_FIELD);;

let eisconst = new_definition
 `eisconst k = (--(Cx(&2) * Cx pi * ii)) pow k /
               (Cx(&(FACT(k - 1))) * Cx(zetak k))`;;

let eisncoeff = new_definition
 `eisncoeff k n = if n = 0 then Cx(&1)
                  else eisconst k * Cx(&(divisor_sum (k - 1) n))`;;

let EISNORM_QEXPANSION = prove
 (`!k z. 4 <= k /\ EVEN k /\ z IN upper_halfplane
         ==> ((\n. eisncoeff k n * nome (&1) z pow n) sums eisenstein_e k z)
             (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(zetak k) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN
    MATCH_MP_TAC(REAL_ARITH `&1 <= x ==> ~(x = &0)`) THEN
    MATCH_MP_TAC ZETAK_GE_1 THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[EISENSTEIN_E_EISENSTEIN_G] THEN
  SUBGOAL_THEN
   `!n. eisncoeff k n * nome (&1) z pow n =
        (eiscoeff k n * nome (&1) z pow n) / Cx(&2 * zetak k)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[eisncoeff; eiscoeff; eisconst] THEN
    SUBGOAL_THEN `~(Cx(&(FACT(k - 1))) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; FACT_NZ]; ALL_TAC] THEN
    UNDISCH_TAC `~(Cx(zetak k) = Cx(&0))` THEN
    COND_CASES_TAC THEN REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC SERIES_COMPLEX_DIV THEN
      ASM_SIMP_TAC[EISENSTEIN_QEXPANSION]]);;

let QCOEFF_EISNORM = prove
 (`!k. 4 <= k /\ EVEN k ==> qcoefficient (&1) (eisenstein_e k) = eisncoeff k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  ASM_SIMP_TAC[REAL_LT_01; EISNORM_QEXPANSION]);;

let EISNORM_MODULAR_FORM = prove
 (`!k. 4 <= k /\ EVEN k
  ==> modular_form k (group_carrier modular_group) (eisenstein_e k)`,
  SIMP_TAC[modular_form; EISENSTEIN_E_MODULAR_FORM]);;

let MODULAR_FORM_LEVEL_ONE_DECOMP = prove
 (`!k f. modular_form k (group_carrier modular_group) f /\ 4 <= k /\ EVEN k
         ==> cusp_form k (group_carrier modular_group)
             (\z. f z - qcoefficient (&1) f 0 * eisenstein_e k z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `modular_form k (group_carrier modular_group) (eisenstein_e k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EISNORM_MODULAR_FORM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form k (group_carrier modular_group)
       (\z. f z - qcoefficient (&1) f 0 * eisenstein_e k z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULAR_FORM_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_FORM_LEVEL_ONE_CUSP] THEN
  MP_TAC(BETA_RULE(ISPECL [`k:num`; `f:complex->complex`;
     `\z. qcoefficient (&1) f 0 * eisenstein_e k z`] QCOEFF_LEVEL_ONE_SUB))
     THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_FORM_CMUL THEN
    ASM_REWRITE_TAC[ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:num`; `qcoefficient (&1) f 0`; `eisenstein_e k`]
    QCOEFF_LEVEL_ONE_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[QCOEFF_EISNORM; eisncoeff; COMPLEX_MUL_RID; COMPLEX_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Small computations: divisor sums at 1 and 2, factorials, short sums.      *)
(* ------------------------------------------------------------------------- *)

let DIVIDES_TWO_CASES = prove
 (`!d. d divides 2 <=> d = 1 \/ d = 2`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE_STRONG) THEN ARITH_TAC;
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[divides] THENL
     [EXISTS_TAC `2` THEN ARITH_TAC; EXISTS_TAC `1` THEN ARITH_TAC]]);;

let DSIGMA_2 = prove
 (`!k. divisor_sum k 2 = 1 + 2 EXP k`,
  GEN_TAC THEN REWRITE_TAC[divisor_sum; DIVIDES_TWO_CASES] THEN
  REWRITE_TAC[SET_RULE `{d:A | d = a \/ d = b} = {a,b}`] THEN
  SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY; ARITH_EQ; EXP_ONE; ADD_CLAUSES]);;

let FACT_3_5 = prove
 (`FACT 3 = 6 /\ FACT 5 = 120`,
  REWRITE_TAC[FACT; ARITH_RULE
   `5 = SUC 4 /\ 4 = SUC 3 /\ 3 = SUC 2 /\ 2 = SUC 1 /\ 1 = SUC 0`] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let VSUM_NUMSEG_012 = prove
 (`!f:num->real^N.
        vsum(0..0) f = f 0 /\ vsum(0..1) f = f 0 + f 1 /\
        vsum(0..2) f = f 0 + f 1 + f 2`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE `2 = SUC 1 /\ 1 = SUC 0`] THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0; VECTOR_ADD_AC]);;

let EISNCOEFF_0 = prove
 (`!k. eisncoeff k 0 = Cx(&1)`,
  REWRITE_TAC[eisncoeff]);;

let EISNCOEFF_1 = prove
 (`!k. eisncoeff k 1 = eisconst k`,
  REWRITE_TAC[eisncoeff; ARITH_EQ; DIVISOR_SUM_1; COMPLEX_MUL_RID]);;

let EISNCOEFF_2 = prove
 (`!k. eisncoeff k 2 = eisconst k * Cx(&(1 + 2 EXP (k - 1)))`,
  REWRITE_TAC[eisncoeff; ARITH_EQ; DSIGMA_2]);;

let EISCONST_NZ = prove
 (`!k. 2 <= k ==> ~(eisconst k = Cx(&0))`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[eisconst; complex_div; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0;
              COMPLEX_POW_EQ_0; COMPLEX_NEG_EQ_0; CX_INJ; REAL_OF_NUM_EQ;
              FACT_NZ; II_NZ; PI_NZ; ARITH_EQ; DE_MORGAN_THM] THEN
  MP_TAC(SPEC `k:num` ZETAK_GE_1) THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Coefficients of products of normalized Eisenstein series.                 *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_EISNORM_MUL = prove
 (`!a b n. 4 <= a /\ EVEN a /\ 4 <= b /\ EVEN b
           ==> qcoefficient (&1) (\z. eisenstein_e a z * eisenstein_e b z) n =
               vsum(0..n) (\i. eisncoeff a i * eisncoeff b (n - i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:num`; `b:num`; `eisenstein_e a`; `eisenstein_e b`]
    QCOEFF_LEVEL_ONE_MUL) THEN
  ASM_SIMP_TAC[EISNORM_MODULAR_FORM; QCOEFF_EISNORM]);;

let QCOEFF_MUL_EISNORM = prove
 (`!k w f n. modular_form k (group_carrier modular_group) f /\ 4 <= w /\ EVEN w
             ==> qcoefficient (&1) (\z. f z * eisenstein_e w z) n =
                 vsum(0..n) (\i. qcoefficient (&1) f i * eisncoeff w (n - i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `w:num`; `f:complex->complex`; `eisenstein_e w`]
    QCOEFF_LEVEL_ONE_MUL) THEN
  ASM_SIMP_TAC[EISNORM_MODULAR_FORM; QCOEFF_EISNORM]);;

let QCOEFF_CMUL_EISNORM = prove
 (`!c w n. 4 <= w /\ EVEN w
           ==> qcoefficient (&1) (\z. c * eisenstein_e w z) n =
               c * eisncoeff w n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`w:num`; `c:complex`; `eisenstein_e w`] QCOEFF_LEVEL_ONE_CMUL)
  THEN
  ASM_SIMP_TAC[EISNORM_MODULAR_FORM; QCOEFF_EISNORM]);;

(* ------------------------------------------------------------------------- *)
(* E4^2 = E8, hence c_4 = 240, c_8 = 480 and zeta(4) = pi^4 / 90.            *)
(* ------------------------------------------------------------------------- *)

let EISNORM_4_SQUARED = prove
 (`!z. z IN upper_halfplane ==> eisenstein_e 4 z pow 2 = eisenstein_e 8 z`,
  REWRITE_TAC[COMPLEX_POW_2] THEN MATCH_MP_TAC LEVEL_ONE_STURM_EQ THEN
  EXISTS_TAC `8` THEN REPEAT CONJ_TAC THENL
   [SUBST1_TAC(ARITH_RULE `8 = 4 + 4`) THEN
    MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN
    SIMP_TAC[EISNORM_MODULAR_FORM; ETA_AX; ARITH];
    SIMP_TAC[EISNORM_MODULAR_FORM; ETA_AX; ARITH];
    SIMP_TAC[QCOEFF_EISNORM_MUL; QCOEFF_EISNORM; ETA_AX; ARITH] THEN
    REWRITE_TAC[ARITH_RULE `12 * n <= 8 <=> n = 0`] THEN
    GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[VSUM_NUMSEG_012; SUB_0; EISNCOEFF_0; COMPLEX_MUL_LID]]);;

let EISNORM_4_8_COEFFS = prove
 (`!n. vsum(0..n) (\i. eisncoeff 4 i * eisncoeff 4 (n - i)) = eisncoeff 8 n`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. eisenstein_e 4 z * eisenstein_e 4 z) =
       qcoefficient (&1) (eisenstein_e 8)`
  MP_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    REWRITE_TAC[GSYM COMPLEX_POW_2; EISNORM_4_SQUARED];
    DISCH_THEN(MP_TAC o C AP_THM `n:num`) THEN
    SIMP_TAC[QCOEFF_EISNORM_MUL; QCOEFF_EISNORM; ARITH]]);;

let EISCONST_4 = prove
 (`eisconst 4 = Cx(&240)`,
  MP_TAC(SPEC `1` EISNORM_4_8_COEFFS) THEN
  MP_TAC(SPEC `2` EISNORM_4_8_COEFFS) THEN
  REWRITE_TAC[VSUM_NUMSEG_012] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EISNCOEFF_0; EISNCOEFF_1; EISNCOEFF_2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPEC `4` EISCONST_NZ) THEN REWRITE_TAC[ARITH] THEN
  CONV_TAC COMPLEX_FIELD);;

let EISCONST_8 = prove
 (`eisconst 8 = Cx(&480)`,
  MP_TAC(SPEC `1` EISNORM_4_8_COEFFS) THEN
  REWRITE_TAC[VSUM_NUMSEG_012] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EISNCOEFF_0; EISNCOEFF_1; EISCONST_4] THEN
  CONV_TAC COMPLEX_RING);;

let ZETA_4 = prove
 (`zetak 4 = pi pow 4 / &90`,
  MP_TAC EISCONST_4 THEN REWRITE_TAC[eisconst] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[FACT_3_5] THEN
  SUBGOAL_THEN `(--(Cx(&2) * Cx pi * ii)) pow 4 = Cx(&16 * pi pow 4)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL; CX_POW] THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_DIV; CX_INJ] THEN
  MP_TAC(SPEC `4` ZETAK_GE_1) THEN REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(zetak 4 = &0)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* E4 E6 = E10, hence c_6 = -504 and zeta(6) = pi^6 / 945.                   *)
(* ------------------------------------------------------------------------- *)

let EISNORM_4_6 = prove
 (`!z. z IN upper_halfplane
  ==> eisenstein_e 4 z * eisenstein_e 6 z = eisenstein_e 10 z`,
  MATCH_MP_TAC LEVEL_ONE_STURM_EQ THEN
  EXISTS_TAC `10` THEN REPEAT CONJ_TAC THENL
   [SUBST1_TAC(ARITH_RULE `10 = 4 + 6`) THEN
    MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN
    SIMP_TAC[EISNORM_MODULAR_FORM; ETA_AX; ARITH];
    SIMP_TAC[EISNORM_MODULAR_FORM; ETA_AX; ARITH];
    SIMP_TAC[QCOEFF_EISNORM_MUL; QCOEFF_EISNORM; ETA_AX; ARITH] THEN
    REWRITE_TAC[ARITH_RULE `12 * n <= 10 <=> n = 0`] THEN
    GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[VSUM_NUMSEG_012; SUB_0; EISNCOEFF_0; COMPLEX_MUL_LID]]);;

let EISNORM_4_6_COEFFS = prove
 (`!n. vsum(0..n) (\i. eisncoeff 4 i * eisncoeff 6 (n - i)) = eisncoeff 10 n`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. eisenstein_e 4 z * eisenstein_e 6 z) =
       qcoefficient (&1) (eisenstein_e 10)`
  MP_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    REWRITE_TAC[EISNORM_4_6];
    DISCH_THEN(MP_TAC o C AP_THM `n:num`) THEN
    SIMP_TAC[QCOEFF_EISNORM_MUL; QCOEFF_EISNORM; ARITH]]);;

let EISCONST_6 = prove
 (`eisconst 6 = --Cx(&504)`,
  MP_TAC(SPEC `1` EISNORM_4_6_COEFFS) THEN
  MP_TAC(SPEC `2` EISNORM_4_6_COEFFS) THEN
  REWRITE_TAC[VSUM_NUMSEG_012] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EISNCOEFF_0; EISNCOEFF_1; EISNCOEFF_2; EISCONST_4] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_RING);;

let ZETA_6 = prove
 (`zetak 6 = pi pow 6 / &945`,
  MP_TAC EISCONST_6 THEN REWRITE_TAC[eisconst] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[FACT_3_5] THEN
  SUBGOAL_THEN `(--(Cx(&2) * Cx pi * ii)) pow 6 = --Cx(&64 * pi pow 6)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL; CX_POW] THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_DIV; CX_INJ] THEN
  MP_TAC(SPEC `6` ZETAK_GE_1) THEN REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(zetak 6 = &0)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* There are no nonzero modular forms of weight 2 at level one.              *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_WEIGHT_TWO = prove
 (`!f. modular_form 2 (group_carrier modular_group) f
  ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `modular_form 6 (group_carrier modular_group) (\z. f z * eisenstein_e 4 z)
       /\
    modular_form 8 (group_carrier modular_group) (\z. f z * eisenstein_e 6 z)
        /\
    modular_form 4 (group_carrier modular_group) (\z. f z * f z) /\
    modular_form 6 (group_carrier modular_group)
        (\z. qcoefficient (&1) f 0 * eisenstein_e 6 z) /\
    modular_form 8 (group_carrier modular_group)
        (\z. qcoefficient (&1) f 0 * eisenstein_e 8 z)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SUBST1_TAC(ARITH_RULE `6 = 2 + 4`) THEN
      MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN
      ASM_SIMP_TAC[EISNORM_MODULAR_FORM; ETA_AX; ARITH];
      SUBST1_TAC(ARITH_RULE `8 = 2 + 6`) THEN
      MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN
      ASM_SIMP_TAC[EISNORM_MODULAR_FORM; ETA_AX; ARITH];
      SUBST1_TAC(ARITH_RULE `4 = 2 + 2`) THEN
      MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC MODULAR_FORM_CMUL THEN
      SIMP_TAC[EISNORM_MODULAR_FORM; ETA_AX; ARITH];
      MATCH_MP_TAC MODULAR_FORM_CMUL THEN
      SIMP_TAC[EISNORM_MODULAR_FORM; ETA_AX; ARITH]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. qcoefficient (&1) (\z. f z * eisenstein_e 4 z) n =
         vsum(0..n) (\i. qcoefficient (&1) f i * eisncoeff 4 (n - i))) /\
    (!n. qcoefficient (&1) (\z. f z * eisenstein_e 6 z) n =
         vsum(0..n) (\i. qcoefficient (&1) f i * eisncoeff 6 (n - i))) /\
    (!n. qcoefficient (&1) (\z. f z * f z) n =
         vsum(0..n) (\i. qcoefficient (&1) f i * qcoefficient (&1) f (n - i)))
             /\
    (!n. qcoefficient (&1) (\z. qcoefficient (&1) f 0 * eisenstein_e 6 z) n =
         qcoefficient (&1) f 0 * eisncoeff 6 n) /\
    (!n. qcoefficient (&1) (\z. qcoefficient (&1) f 0 * eisenstein_e 8 z) n =
         qcoefficient (&1) f 0 * eisncoeff 8 n)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THENL
     [MATCH_MP_TAC QCOEFF_MUL_EISNORM THEN EXISTS_TAC `2` THEN
      ASM_REWRITE_TAC[ARITH];
      MATCH_MP_TAC QCOEFF_MUL_EISNORM THEN EXISTS_TAC `2` THEN
      ASM_REWRITE_TAC[ARITH];
      MP_TAC(ISPECL [`2`; `2`; `f:complex->complex`; `f:complex->complex`]
        QCOEFF_LEVEL_ONE_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      MATCH_MP_TAC QCOEFF_CMUL_EISNORM THEN REWRITE_TAC[ARITH];
      MATCH_MP_TAC QCOEFF_CMUL_EISNORM THEN REWRITE_TAC[ARITH]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
       ==> f z * eisenstein_e 4 z = qcoefficient (&1) f 0 * eisenstein_e 6 z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LEVEL_ONE_STURM_EQ THEN EXISTS_TAC `6` THEN
    ASM_REWRITE_TAC[ARITH_RULE `12 * n <= 6 <=> n = 0`] THEN
    GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[VSUM_NUMSEG_012; SUB_0; EISNCOEFF_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
       ==> f z * eisenstein_e 6 z = qcoefficient (&1) f 0 * eisenstein_e 8 z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LEVEL_ONE_STURM_EQ THEN EXISTS_TAC `8` THEN
    ASM_REWRITE_TAC[ARITH_RULE `12 * n <= 8 <=> n = 0`] THEN
    GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[VSUM_NUMSEG_012; SUB_0; EISNCOEFF_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `qcoefficient (&1) f 0 = Cx(&0)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `qcoefficient (&1) (\z. f z * eisenstein_e 4 z) 1 =
      qcoefficient (&1) (\z. qcoefficient (&1) f 0 * eisenstein_e 6 z) 1 /\
      qcoefficient (&1) (\z. f z * eisenstein_e 6 z) 1 =
      qcoefficient (&1) (\z. qcoefficient (&1) f 0 * eisenstein_e 8 z) 1`
    MP_TAC THENL
     [CONJ_TAC THEN AP_THM_TAC THEN
      MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[VSUM_NUMSEG_012] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[EISNCOEFF_0; EISNCOEFF_1; EISCONST_4; EISCONST_6;
                EISCONST_8] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane ==> f z * f z = Cx(&0)` MP_TAC THENL
   [MATCH_MP_TAC LEVEL_ONE_STURM THEN EXISTS_TAC `4` THEN
    ASM_REWRITE_TAC[ARITH_RULE `12 * n <= 4 <=> n = 0`] THEN
    GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[VSUM_NUMSEG_012; SUB_0; COMPLEX_MUL_LZERO];
    REWRITE_TAC[COMPLEX_ENTIRE]]);;

(* ------------------------------------------------------------------------- *)
(* 1728 Delta = E4^3 - E6^2.                                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The convolution identity sigma_7 = sigma_3 + 120 sigma_3 * sigma_3.       *)
(* ------------------------------------------------------------------------- *)

let EISNCOEFF_4_8 = prove
 (`(!n. eisncoeff 4 n =
        if n = 0 then Cx(&1) else Cx(&240 * &(divisor_sum 3 n))) /\
   (!n. eisncoeff 8 n =
        if n = 0 then Cx(&1) else Cx(&480 * &(divisor_sum 7 n)))`,
  REWRITE_TAC[eisncoeff; EISCONST_4; EISCONST_8; CX_MUL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients of products vanishing to given orders.                       *)
(* ------------------------------------------------------------------------- *)

let VSUM_CAUCHY_LOW = prove
 (`!a b:num->complex m l.
        (!i. i < m ==> a i = Cx(&0)) /\ (!i. i < l ==> b i = Cx(&0))
        ==> (!n. n < m + l ==> vsum(0..n) (\i. a i * b(n - i)) = Cx(&0)) /\
            vsum(0..m+l) (\i. a i * b((m + l) - i)) = a m * b l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(i:num) < m` THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO] THEN
    SUBGOAL_THEN `(n:num) - i < l`
     (fun th -> ASM_SIMP_TAC[th; COMPLEX_MUL_RZERO]) THEN
    ASM_ARITH_TAC;
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `vsum(0..m+l) (\i. if i = m then a m * b l else Cx(&0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[ARITH_RULE `(m + l) - m:num = l`];
        ASM_CASES_TAC `(i:num) < m` THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO] THEN
        SUBGOAL_THEN `(m + l) - (i:num) < l`
         (fun th -> ASM_SIMP_TAC[th; COMPLEX_MUL_RZERO]) THEN
        ASM_ARITH_TAC];
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_DELTA; IN_NUMSEG; LE_0; LE_ADD]]]);;

let QCOEFF_CONST = prove
 (`!h c. &0 < h ==> qcoefficient h (\z. c) = \n. if n = 0 then c else Cx(&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\n. (if n = 0 then c else Cx(&0)) * nome h z pow n`;
                 `{0}`; `from 0`] SERIES_FINITE_SUPPORT) THEN
  SUBGOAL_THEN `{0} INTER from 0 = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; IN_FROM] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_SING; IN_SING; VSUM_SING; complex_pow;
              COMPLEX_MUL_RID] THEN
  ANTS_TAC THENL
   [SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]; REWRITE_TAC[]]);;

let QCOEFF_DELTA_POW = prove
 (`!j.
  (!n. n < j
   ==> qcoefficient (&1) (\z. modular_discriminant z pow j) n = Cx(&0)) /\
       qcoefficient (&1) (\z. modular_discriminant z pow j) j = Cx(&1)`,
  SUBGOAL_THEN `modular_form 12 (group_carrier modular_group)
      modular_discriminant`
  ASSUME_TAC THENL
   [SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; DELTA_CUSP_FORM]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[LT; complex_pow] THEN SIMP_TAC[QCOEFF_CONST; REAL_LT_01];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
                   [`12`; `j *
                    12`; `modular_discriminant`; `\z. modular_discriminant z
                        pow j`]
    QCOEFF_LEVEL_ONE_MUL)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MODULAR_FORM_POW; ETA_AX]; ALL_TAC] THEN
  REWRITE_TAC[complex_pow] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
         [`qcoefficient (&1) modular_discriminant`; `qcoefficient (&1)
          (\z. modular_discriminant z pow j)`;
                 `1`; `j:num`] VSUM_CAUCHY_LOW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `i < 1 <=> i = 0`; QCOEFF_DELTA_0_1];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[ARITH_RULE `1 + j = SUC j`]) THEN
  ASM_REWRITE_TAC[QCOEFF_DELTA_0_1; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The modular invariant j = E4^3 / Delta takes every complex value.         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Lemmas used by all three chains (moved here from later files).            *)
(* ------------------------------------------------------------------------- *)

let SUM_NORM_PAIR_LE = prove
 (`!f:A->real^N a b. sum {a,b} (\x. norm(f x)) <= norm(f a) + norm(f b)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_ADD_RID] THEN
  MP_TAC(ISPEC `(f:A->real^N) a` NORM_POS_LE) THEN
  MP_TAC(ISPEC `(f:A->real^N) b` NORM_POS_LE) THEN REAL_ARITH_TAC);;

let USUMMABLE_INT_SYM = prove
 (`!f:int->real^N g.
        real_summable (from 0) g /\
        (!n. norm(f(&n)) <= g n /\ norm(f(--(&n))) <= g n)
        ==> family_summable (:int) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. &0 <= (g:num->real) n` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORM_POS_LE; REAL_LE_TRANS]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `\n:int. num_of_int(abs n)` FAMILY_SUMMABLE_PARTITION)
  THEN
  MAP_EVERY EXISTS_TAC
   [`(:num)`; `\i. &2 * (g:num->real) i`; `&2 * real_infsum (from 0) g`] THEN
  REWRITE_TAC[IN_UNIV; SUBSET_UNIV] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `t:int->bool`] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum {&i,--(&i)} (\x. norm((f:int->real^N) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; NORM_POS_LE] THEN
      REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN
      X_GEN_TAC `x:int` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:int`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm((f:int->real^N)(&i)) + norm(f(--(&i)))` THEN
      REWRITE_TAC[SUM_NORM_PAIR_LE] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= g /\ b <= g ==> a + b <= &2 * g`) THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `J:num->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_POS] THEN
    FIRST_ASSUM(MP_TAC o
      MATCH_MP (ISPEC `\x:num. x` UPPER_BOUND_FINITE_SET)) THEN
    REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sum(0..N) (g:num->real)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; LE_0];
      MP_TAC(ISPECL [`g:num->real`; `from 0`; `N:num`]
        REAL_PARTIAL_SUMS_LE_INFSUM) THEN
      ASM_REWRITE_TAC[FROM_INTER_NUMSEG]]]);;

let USUM_UNIV_BIJECTION = prove
 (`!g:A->A f:A->real^N.
        (!x y. g x = g y ==> x = y) /\ (!y. ?x. g x = y)
        ==> family_sum (:A) (f o g) = family_sum (:A) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(:A) = IMAGE (g:A->A) (:A)`
   (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FAMILY_SUM_REINDEX THEN
  ASM_MESON_TAC[]);;

let USUM_NEG = prove
 (`!s f:A->real^N. family_summable s f ==> family_sum s (\x. --f x) =
  --family_sum s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_NEG THEN ASM_SIMP_TAC[USUMS_USUM]);;

let HOLOMORPHIC_ON_NEG_INV_COMP = prove
 (`!f. f holomorphic_on upper_halfplane
  ==> (\z. f(--inv z)) holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. (f:complex->complex)(--inv z)) = f o (\z. --inv z)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
  EXISTS_TAC `upper_halfplane` THEN
  ASM_SIMP_TAC[UHP_NEG_INV] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_NEG THEN
  MP_TAC(ISPECL [`\z:complex. z`; `upper_halfplane`] HOLOMORPHIC_ON_INV) THEN
  REWRITE_TAC[HOLOMORPHIC_ON_ID; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IM_CX]) THEN ASM_REAL_ARITH_TAC);;
the_interface := mf_structure_saved_interface;;
