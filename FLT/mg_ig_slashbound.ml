(* ========================================================================= *)
(* A growth bound at the cusps for a quotient of two modular forms.          *)
(*                                                                           *)
(* Let g and h be modular forms of weight w on a group G containing T, and   *)
(* let X be the Laurent series with X E(h) = E(g) (E the q-expansion). If    *)
(* X^2 J^m (J - 1728)^m is integral over C[1/J], then for every A in SL2(Z)  *)
(* the slash of g (E4^2 E6)^m by A is bounded by a constant times the slash  *)
(* of h Delta^m by A near infinity                                           *)
(* (EVENTUALLY_NORM_SLASH_LE_OF_INTEGRAL_JQ_INV).                            *)
(*                                                                           *)
(* The proof: a monic relation for X^2 J^m (J - 1728)^m with coefficients    *)
(* in C[1/J] becomes, after multiplication by a power J^K, a relation with   *)
(* coefficients that are functions bounded by a multiple of |j|^K where      *)
(* |j| >= 1; evaluated at A z it bounds                                      *)
(* |g(A z)|^2 |j|^m |j - 1728|^m by a constant times |h(A z)|^2; with        *)
(* E4^3 = j Delta, E6^2 = (j - 1728) Delta and E4 bounded at infinity this   *)
(* is the bound (NORM_SLASH_LE_BOUNDED_ENDGAME). It is the proof of          *)
(* EVENTUALLY_NORM_SLASH_LE_OF_ISINTEGRAL_ADJOIN_JQ_INV_POW of               *)
(* FLT/mg_diff_orders.ml with a bound in the place of a small factor.        *)
(* ========================================================================= *)

let mg_ig_slashbound_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_diff_orders.ml";;
needs "FLT/mf_qexp_small_lemmas.ml";;

let mg_ig_slashbound_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

new_type_abbrev("ig2_lc",
  `:((1->num)->complex)#((1->num)->complex)->bool`);;

(* ------------------------------------------------------------------------- *)
(* The endgame.                                                              *)
(* ------------------------------------------------------------------------- *)

let REAL_BOUNDED_ENDGAME_ARITH = prove
 (`!(P:real) E J Cc D Q C Bm.
     &0 <= P /\ &0 <= E /\ &0 <= J /\ &0 <= Cc /\ &0 <= D /\ &0 <= Q /\
     &0 <= C /\ E <= Bm /\ P * (J * Cc) <= C * Q
     ==> P * (E * ((J * D) * (Cc * D))) <=
         (&1 + C * Bm) pow 2 * (Q * (D * D))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `((C * Q) * Bm) * (D * D):real` THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `P * (E * ((J * D) * (Cc * D))) = ((P * (J * Cc)) * E) * (D * D):real`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LE_MUL];
    SUBGOAL_THEN
     `((C * Q) * Bm) * (D * D) = (C * Bm) * (Q * (D * D)):real`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
    SUBGOAL_THEN `&0 <= C * Bm` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC(`C * Bm:real`,`x:real`) THEN GEN_TAC THEN
    MP_TAC(SPEC `x:real` REAL_LE_SQUARE) THEN
    REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC]);;

let COMPLEX_POW_MUL_POW_SQ = prove
 (`!(a:complex) x m. (a * x pow m) pow 2 = a pow 2 * (x pow 2) pow m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let REAL_POW_2_POW = prove
 (`!(x:real) m. (x pow 2) pow m = x pow m * x pow m`,
  REWRITE_TAC[REAL_POW_2; REAL_POW_MUL]);;

let NORM_SLASH_LE_BOUNDED_ENDGAME = prove
 (`!(a:complex) b e4 e6 j dl c m C B.
     e4 pow 3 = j * dl /\ e6 pow 2 = (j - c) * dl /\
     norm a pow 2 * (norm j pow m * norm(j - c) pow m) <= C * norm b pow 2 /\
     &0 <= C /\ norm e4 <= B
     ==> norm(a * (e4 pow 2 * e6) pow m) <=
         (&1 + C * B pow m) * norm(b * dl pow m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `norm(e4:complex)` THEN
    ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL; GSYM COMPLEX_NORM_POW;
              COMPLEX_POW_MUL_POW_SQ] THEN
  SUBGOAL_THEN
   `(e4 pow 2 * e6) pow 2 = e4 * ((j * dl) * ((j - c) * dl)):complex`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`e4 pow 3 = j * dl:complex`; `e6 pow 2 = (j - c) * dl:complex`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; REAL_POW_MUL;
              REAL_POW_2_POW] THEN
  MATCH_MP_TAC REAL_BOUNDED_ENDGAME_ARITH THEN
  ASM_SIMP_TAC[REAL_POW_LE; NORM_POS_LE; REAL_POW_LE2]);;

(* ------------------------------------------------------------------------- *)
(* The comparison at the cusps: X = E(g) / E(h) with X^2 J^m (J - 1728)^m    *)
(* integral over C[1/J].                                                     *)
(* ------------------------------------------------------------------------- *)

let EVENTUALLY_NORM_SLASH_LE_OF_INTEGRAL_JQ_INV = prove
 (`!G wt m (gf:complex->complex) (hf:complex->complex) xs am.
     G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
         sl2_t IN G /\
     1 <= m /\ modular_form wt G gf /\ modular_form wt G hf /\
     ~(!z. z IN upper_halfplane ==> hf z = Cx(&0)) /\
     xs IN ring_carrier(laurent_field complex_ring) /\
     ring_mul (laurent_field complex_ring) xs
       (laurent_embed complex_ring (\i:1->num. qcoefficient (&1) hf (i one))) =
     laurent_embed complex_ring (\i:1->num. qcoefficient (&1) gf (i one)) /\
     integral_element
      (subring_generated (laurent_field complex_ring)
         (ring_inv (laurent_field complex_ring) (modular_jq complex_ring)
          INSERT IMAGE (laurent_const complex_ring) (:complex)),
       laurent_field complex_ring) I
      (ring_mul (laurent_field complex_ring)
        (ring_pow (laurent_field complex_ring) xs 2)
        (ring_mul (laurent_field complex_ring)
          (ring_pow (laurent_field complex_ring)
             (modular_jq complex_ring) m)
          (ring_pow (laurent_field complex_ring)
             (ring_sub (laurent_field complex_ring)
                (modular_jq complex_ring)
                (ring_of_num (laurent_field complex_ring) 1728)) m))) /\
     am IN group_carrier modular_group
     ==> ?cb y0.
           !z. z IN upper_halfplane /\ y0 <= Im z
               ==> norm(modular_slash (&(wt + 14 * m)) am (\z. gf z *
                                       (eisenstein_e 4 z pow 2 *
                                        eisenstein_e 6 z) pow m)
                                           z) <=
                   cb *
                       norm(modular_slash (&(wt + 12 * m)) am
                            (\z. hf z * modular_discriminant z pow m) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_jq complex_ring IN ring_carrier(laurent_field complex_ring) /\
    (!a. laurent_const complex_ring a IN
         ring_carrier(laurent_field complex_ring))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[MODULAR_JQ; FIELD_COMPLEX_RING] THEN
    MP_TAC(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING) THEN
    SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num (laurent_field complex_ring) 1728 =
    laurent_const complex_ring (Cx(&1728))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING))) THEN
    DISCH_THEN(MP_TAC o SPEC `1728`) THEN
    REWRITE_TAC[COMPLEX_RING_OF_NUM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring)
      (ring_pow (laurent_field complex_ring) (modular_jq complex_ring) m)
      (ring_pow (laurent_field complex_ring)
        (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
           (laurent_const complex_ring (Cx(&1728)))) m) IN
    ring_carrier(laurent_field complex_ring) /\
    (!u. u IN upper_halfplane
         ==> ((\k:int. laurent_coeff complex_ring k
                (ring_mul (laurent_field complex_ring)
                  (ring_pow (laurent_field complex_ring)
                     (modular_jq complex_ring) m)
                  (ring_pow (laurent_field complex_ring)
                    (ring_sub (laurent_field complex_ring)
                       (modular_jq complex_ring)
                       (laurent_const complex_ring (Cx(&1728))))
                    m)) *
                nome (&1) (Cx(real_of_int k) * u))
              family_sums (klein_j u pow m * (klein_j u - Cx(&1728)) pow m))
                  (:int))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUB] THEN
    MATCH_MP_TAC HASSUM_QPARAM_MUL_LAURENT THEN
    ASM_SIMP_TAC[REAL_LT_01; RING_POW; RING_SUB] THEN CONJ_TAC THEN
    MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN
    ASM_SIMP_TAC[REAL_LT_01; RING_SUB; HASSUM_JQ_COMPLEX_QPARAM] THEN
    MATCH_MP_TAC HASSUM_QPARAM_SUB_LAURENT THEN
    ASM_REWRITE_TAC[HASSUM_JQ_COMPLEX_QPARAM; HASSUM_QPARAM_LCONST_LAURENT];
    ALL_TAC] THEN
  ABBREV_TAC
   `ts = ring_mul (laurent_field complex_ring)
          (ring_pow (laurent_field complex_ring)
             (modular_jq complex_ring) m)
          (ring_pow (laurent_field complex_ring)
            (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
               (laurent_const complex_ring (Cx(&1728)))) m)` THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP
    INTEGRAL_ELEMENT_SUBRING_GENERATED_RELATION) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `cc:num->ig2_lc` STRIP_ASSUME_TAC)) THEN
  MP_TAC(REWRITE_RULE[COMPLEX_RING_CLAUSES]
   (ISPECL [`n:num`; `cc:num->ig2_lc`] QPARAM_BOUNDED_COMMON_EXPONENT)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:num`
   (X_CHOOSE_THEN `ph:num->complex->complex`
     (X_CHOOSE_THEN `bb:num->real` (LABEL_TAC "cb")))) THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field complex_ring) xs 2 IN
    ring_carrier(laurent_field complex_ring) /\
    ring_pow (laurent_field complex_ring) (modular_jq complex_ring) K IN
    ring_carrier(laurent_field complex_ring) /\
    (!u. u IN upper_halfplane
         ==> ((\k:int. laurent_coeff complex_ring k
                 (ring_pow (laurent_field complex_ring)
                    (modular_jq complex_ring) K) *
                 nome (&1) (Cx(real_of_int k) * u)) family_sums
                     (klein_j u pow K))
              (:int))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN MATCH_MP_TAC HASSUM_QPARAM_POW_LAURENT THEN
    ASM_REWRITE_TAC[REAL_LT_01; HASSUM_JQ_COMPLEX_QPARAM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field complex_ring`;
    `ring_pow (laurent_field complex_ring) (modular_jq complex_ring) K`;
    `ring_mul (laurent_field complex_ring)
       (ring_pow (laurent_field complex_ring) xs 2) ts`;
    `n:num`; `cc:num->ig2_lc`]
   RING_RELATION_MUL_DENOMINATOR) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`G:mat2->bool`; `wt:num`; `gf:complex->complex`; `hf:complex->complex`;
    `xs:ig2_lc`; `ts:ig2_lc`;
    `\u. klein_j u pow m * (klein_j u - Cx(&1728)) pow m`;
    `2`; `n:num`;
    `ring_pow (laurent_field complex_ring) (modular_jq complex_ring) K`;
    `\u. klein_j u pow K`;
    `\i. ring_mul (laurent_field complex_ring)
           (ring_pow (laurent_field complex_ring)
              (modular_jq complex_ring) K) ((cc:num->ig2_lc) i)`;
    `ph:num->complex->complex`]
   QEXP_RELATION_FUNCTION_RELATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL];
    REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rel")] THEN
  MP_TAC(MATCH_MP MODULAR_FORM_MULT_BOUNDED
   (REWRITE_RULE[MODULAR_FORM_ALT]
     (REWRITE_RULE[ARITH] (SPEC `4` EISNORM_MODULAR_FORM)))) THEN
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `B4:real`
   (X_CHOOSE_THEN `y1:real` (LABEL_TAC "y1"))) THEN
  ABBREV_TAC `C = &1 + sum {i | i < n} (\i. abs((bb:num->real) i))` THEN
  SUBGOAL_THEN `&1 <= C` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[REAL_LE_ADDR] THEN
    MATCH_MP_TAC SUM_POS_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; REAL_ABS_POS];
    ALL_TAC] THEN
  X_CHOOSE_THEN `y2:real` (LABEL_TAC "y2") (SPEC `&1:real`
   JINV_NORM_LARGE) THEN
  MAP_EVERY EXISTS_TAC
   [`&1 + C * abs(B4:real) pow m`; `max (y1:real) y2`] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= norm(klein_j z)` ASSUME_TAC THENL
   [USE_THEN "y2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `fractional_linear am z IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(am:mat2) IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
    ALL_TAC] THEN
  SUBGOAL_THEN `klein_j(fractional_linear am z) = klein_j z` ASSUME_TAC THENL
   [MATCH_MP_TAC KLEIN_J_FRACTIONAL_LINEAR THEN ASM_REWRITE_TAC[]; ALL_TAC]
   THEN
  SUBGOAL_THEN `&0 < norm(klein_j z)` ASSUME_TAC THENL
   [UNDISCH_TAC `&1 <= norm(klein_j z)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(klein_j z = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM COMPLEX_NORM_NZ]; ALL_TAC] THEN
  REMOVE_THEN "rel" (MP_TAC o SPEC `fractional_linear am z`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`n:num`;
    `\i. (ph:num->complex->complex) i (fractional_linear am z) /
        klein_j z pow K`;
    `(gf:complex->complex) (fractional_linear am z) pow 2 *
     (klein_j z pow m * (klein_j z - Cx(&1728)) pow m)`;
    `(hf:complex->complex) (fractional_linear am z) pow 2`]
   COMPLEX_HOMOGENEOUS_ROOT_NORM_BOUND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[COMPLEX_FIELD `((a:complex) / b) * c = inv b * (a * c)`;
             VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(k = Cx(&0)) /\ k * p + s = Cx(&0) ==> p + inv k * s = Cx(&0)`) THEN
    ASM_REWRITE_TAC[COMPLEX_POW_EQ_0];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `norm((gf:complex->complex) (fractional_linear am z) pow 2 *
         (klein_j z pow m * (klein_j z - Cx(&1728)) pow m)) <=
    C * norm((hf:complex->complex) (fractional_linear am z) pow 2)`
  MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] REAL_LE_TRANS)) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    EXPAND_TAC "C" THEN REWRITE_TAC[REAL_LE_LADD] THEN
    MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW; REAL_LE_LDIV_EQ;
                 REAL_POW_LT] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(bb:num->real) i * norm(klein_j z) pow K` THEN CONJ_TAC THENL
     [USE_THEN "cb" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `fractional_linear am z` o CONJUNCT2 o
                 CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; NORM_POS_LE; REAL_ABS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(gf:complex->complex) (fractional_linear am z) =
    automorphy_factor am z pow wt * modular_slash (&wt) am gf z /\
    (hf:complex->complex) (fractional_linear am z) =
    automorphy_factor am z pow wt * modular_slash (&wt) am hf z /\
    &0 < (norm(automorphy_factor am z) pow wt) pow 2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`am:mat2`; `z:complex`] AUTOMORPHY_FACTOR_NONZERO_MODULAR)
    THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(automorphy_factor am z pow wt = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_POW_LT; COMPLEX_NORM_NZ] THEN
    REWRITE_TAC[SLASH_APPLY] THEN CONJ_TAC THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(x = Cx(&0)) ==> y = x * inv x * y`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ_ALT] REAL_CANCEL_COMMON_FACTOR) o
    REWRITE_RULE[COMPLEX_POW_MUL; COMPLEX_NORM_MUL; COMPLEX_NORM_POW;
                 REAL_POW_MUL]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`wt:num`; `14`; `m:num`; `am:mat2`; `gf:complex->complex`;
    `\u. eisenstein_e 4 u pow 2 * eisenstein_e 6 u`; `z:complex`]
   SLASH_MUL_INVARIANT_POW) THEN
  MP_TAC(ISPECL
   [`wt:num`; `12`; `m:num`; `am:mat2`; `hf:complex->complex`;
    `modular_discriminant`; `z:complex`]
   SLASH_MUL_INVARIANT_POW) THEN
  MP_TAC(ISPECL
   [`14`; `\u. eisenstein_e 4 u pow 2 *
    eisenstein_e 6 u`; `am:mat2`; `z:complex`]
   LEVEL_ONE_SLASH_INVARIANT) THEN
  MP_TAC(ISPECL [`12`; `modular_discriminant`; `am:mat2`; `z:complex`]
   LEVEL_ONE_SLASH_INVARIANT) THEN
  ASM_REWRITE_TAC[EISNORM_4_SQ_6_MODULAR_FORM; MODULAR_FORM_DELTA] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC NORM_SLASH_LE_BOUNDED_ENDGAME THEN
  MAP_EVERY EXISTS_TAC [`klein_j z`; `Cx(&1728)`] THEN
  ASM_SIMP_TAC[EISNORM_4_6_POW_JINV_DELTA] THEN CONJ_TAC THENL
   [UNDISCH_TAC `&1 <= C` THEN REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `(x:real) <= b ==> x <= abs b`) THEN
    USE_THEN "y1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

remove_type_abbrev "ig2_lc";;
the_interface := mg_ig_slashbound_saved_interface;;
type_invention_error := mg_ig_slashbound_saved_tie;;
