(* ========================================================================= *)
(* Modular forms: the slash operator, modular and cusp forms for subgroups   *)
(* of SL2(Z) with multipliers (characters), and the q-expansion principle.   *)
(*                                                                           *)
(* The slash operator is unnormalized: modular_slash (&k) A f z = f(Az) /    *)
(* (cz+d)^k, which is an exact right action for all integer matrices of      *)
(* positive determinant. A modular form of weight k for a subgroup G with    *)
(* multiplier m is holomorphic on the upper half-plane, satisfies f|A = m(A) *)
(* f for A in G, and every slash by an element of SL2(Z) is bounded as Im z  *)
(* -> oo; cusp forms vanish there instead. Characters of Gamma0(N) enter as  *)
(* the multiplier A |-> chi(d), the character read at num_of_int(d rem &N).  *)
(*                                                                           *)
(* The main results are SLASH_INVARIANT_SL2Z (invariance under S and T gives *)
(* invariance under SL2(Z)), SLASH_PERIODIC_GAMMAN (all cusp widths divide  *)
(* N) and the q-expansion principle QEXPANSION_EXISTS: a holomorphic         *)
(* h-periodic function on the upper half-plane that is bounded at infinity   *)
(* is a power series in q = exp(2 pi i z / h). The proof shows that          *)
(* f(h log(q) / 2 pi i) is a well-defined holomorphic function on the        *)
(* punctured disc (using two branches of the logarithm and periodicity),     *)
(* bounded near 0, and so extends holomorphically. Uniqueness of the         *)
(* coefficients (QEXPANSION_UNIQUE), the limit at infinity, and constructors *)
(* of level one forms from q-series are derived from it.                     *)
(*                                                                           *)
(* Strict periods (cusp widths), after MAT2_CONJ_TPOW_IN_GAMMAN:             *)
(* CONGRUENCE_CONJ_STRICT_PERIOD (any G containing Gamma(N) with ~(N = 0),   *)
(* and its SL2(Z)-conjugates), with GAMMAN_CONJ_SL2Z (Gamma(N) is normal in  *)
(* SL2(Z)) and GAMMAN_SUBSET_SL2Z_CONJ; that 1 is a strict period of         *)
(* Gamma0(N) is the library's CONGRUENCE_SUBGROUP_0_TRANSLATION, loaded by   *)
(* FLT/mf_group.ml.                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 93 of the 97 theorems of this file are kept.  *)

needs "FLT/mf_group.ml";;
let mf_forms_saved_interface = !the_interface;;
(* The library's slash operator, its net at the cusp infinity and its spaces *)
(* of modular forms and cusp forms, for a subgroup and with a character.    *)
needs "Modular/modular_forms.ml";;
needs "Modular/congruence_forms.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The (unnormalized) slash operator.                                        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_NUM = prove
 (`!k f A. modular_slash (&k) A (f:complex->complex) =
        \z. inv(automorphy_factor A z pow k) * f(fractional_linear A z)`,
  REWRITE_TAC[modular_slash; FUN_EQ_THM; COMPLEX_ZPOW_NUM; complex_div] THEN
  REWRITE_TAC[COMPLEX_MUL_SYM]);;

let SLASH_APPLY = prove
 (`!k A f z. modular_slash (&k) A f z =
  inv(automorphy_factor A z pow k) * f(fractional_linear A z)`,
  REWRITE_TAC[MODULAR_SLASH_NUM]);;

let JFAC_NONZERO_UHP = prove
 (`!A z. &0 < ring_matrix_det integer_ring A /\ z IN upper_halfplane
  ==> ~(automorphy_factor A z = Cx(&0))`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`A:mat2`; `z:complex`] AUTOMORPHY_FACTOR_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let SLASH_MUL = prove
 (`!k A B f z.
        &0 < ring_matrix_det integer_ring A /\
            &0 < ring_matrix_det integer_ring B /\ z IN upper_halfplane
        ==> modular_slash (&k) (ring_matrix_mul integer_ring A B) f z =
            modular_slash (&k) B (modular_slash (&k) A f) z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_SLASH_NUM] THEN
  SUBGOAL_THEN `~(ring_matrix_det integer_ring (A:mat2) = &0)` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_MUL_POS; AUTOMORPHY_FACTOR_MUL_POS] THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_INV_MUL] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let SLASH_MUL_SL2Z = prove
 (`!k A B f z.
        A IN group_carrier modular_group /\ B IN group_carrier modular_group /\
            z IN upper_halfplane
        ==> modular_slash (&k) (ring_matrix_mul integer_ring A B) f z =
            modular_slash (&k) B (modular_slash (&k) A f) z`,
  REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SLASH_MUL THEN ASM_REWRITE_TAC[INT_LT_01]);;

let SLASH_ID = prove
 (`!k f. modular_slash (&k) (ring_matrix_1 integer_ring) f = f`,
  REWRITE_TAC[FUN_EQ_THM; MODULAR_SLASH_NUM; AUTOMORPHY_FACTOR_ID;
              FRACTIONAL_LINEAR_ID]
  THEN
  REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_INV_1; COMPLEX_MUL_LID]);;

let SLASH_NEG = prove
 (`!k A f z. modular_slash (&k) (mat2_neg A) f z =
  (--Cx(&1)) pow k * modular_slash (&k) A f z`,
  REWRITE_TAC[MODULAR_SLASH_NUM; JFAC_NEG; MOEBIUS_NEG; COMPLEX_POW_NEG] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_MUL_LID; COMPLEX_INV_NEG] THEN
  CONV_TAC COMPLEX_RING);;

let SLASH_ADD = prove
 (`!k A f g. modular_slash (&k) A (\z. f z + g z) =
  \z. modular_slash (&k) A f z + modular_slash (&k) A g z`,
  REWRITE_TAC[MODULAR_SLASH_NUM; FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);;

let SLASH_CMUL = prove
 (`!k A c f. modular_slash (&k) A (\z. c * f z) =
  \z. c * modular_slash (&k) A f z`,
  REWRITE_TAC[MODULAR_SLASH_NUM; FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);;

let SLASH_0 = prove
 (`!k A. modular_slash (&k) A (\z. Cx(&0)) = \z. Cx(&0)`,
  REWRITE_TAC[MODULAR_SLASH_NUM; FUN_EQ_THM; COMPLEX_MUL_RZERO]);;

let SLASH_PRODUCT = prove
 (`!k l A f g.
        modular_slash (&(k + l)) A (\z. f z * g z) =
            \z. modular_slash (&k) A f z * modular_slash (&l) A g z`,
  REWRITE_TAC[MODULAR_SLASH_NUM; FUN_EQ_THM; COMPLEX_POW_ADD; COMPLEX_INV_MUL]
  THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let SLASH_POW = prove
 (`!k n A f.
        modular_slash (&(n * k)) A (\z. f z pow n) =
            \z. modular_slash (&k) A f z pow n`,
  REWRITE_TAC[MODULAR_SLASH_NUM; FUN_EQ_THM; COMPLEX_POW_MUL] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_POW_INV; COMPLEX_POW_POW] THEN REWRITE_TAC[MULT_AC]);;

let SLASH_TPOW = prove
 (`!k n f z. modular_slash (&k) (ring_mat2 (&1) n (&0) (&1)) f z =
  f(z + Cx(real_of_int n))`,
  REWRITE_TAC[MODULAR_SLASH_NUM; AUTOMORPHY_FACTOR_TRANSLATION;
              FRACTIONAL_LINEAR_TRANSLATION] THEN
  REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_INV_1; COMPLEX_MUL_LID]);;

let SLASH_T = prove
 (`!k f z. modular_slash (&k) sl2_t f z = f(z + Cx(&1))`,
  REWRITE_TAC[GSYM MAT2_TPOW_1; SLASH_TPOW; int_of_num_th]);;

let SLASH_S = prove
 (`!k f z. modular_slash (&k) sl2_s f z = inv(z pow k) * f(--inv z)`,
  REWRITE_TAC[MODULAR_SLASH_NUM; AUTOMORPHY_FACTOR_S; FRACTIONAL_LINEAR_S]);;

let HOLOMORPHIC_ON_JFAC = prove
 (`!A s. (\z. automorphy_factor A z) holomorphic_on s`,
  REWRITE_TAC[FORALL_MAT2; AUTOMORPHY_FACTOR_MAT2] THEN REPEAT GEN_TAC THEN
  SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
           HOLOMORPHIC_ON_ID]);;

let HOLOMORPHIC_ON_MOEBIUS = prove
 (`!A. &0 < ring_matrix_det integer_ring A
  ==> (\z. fractional_linear A z) holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FRACTIONAL_LINEAR_AUTOMORPHY_FACTOR] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_JFAC; JFAC_NONZERO_UHP] THEN
  SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
           HOLOMORPHIC_ON_ID]);;

let HOLOMORPHIC_ON_SLASH = prove
 (`!k A f. &0 < ring_matrix_det integer_ring A /\
  f holomorphic_on upper_halfplane
           ==> modular_slash (&k) A f holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_SLASH_NUM] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_JFAC; COMPLEX_POW_EQ_0;
                 JFAC_NONZERO_UHP];
    SUBGOAL_THEN `(\z. (f:complex->complex)(fractional_linear A z)) =
                  f o (\z. fractional_linear A z)` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
    EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_MOEBIUS;
                 FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]]);;

let SLASH_SLASH_ADJ = prove
 (`!k A f z. A IN group_carrier modular_group /\ z IN upper_halfplane
             ==> modular_slash (&k) (mat2_adj A) (modular_slash (&k) A f) z =
                 f z`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) SLASH_MUL_SL2Z o lhand o snd) THEN
  ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM]) THEN
  ASM_SIMP_TAC[MAT2_MUL_ADJ_RIGHT; SLASH_ID]);;

(* ------------------------------------------------------------------------- *)
(* Behaviour at the cusp infinity.                                           *)
(* ------------------------------------------------------------------------- *)

let bounded_at_infinity = new_definition
 `bounded_at_infinity (f:complex->complex) <=>
        ?B. eventually (\z. norm(f z) <= B) at_im_posinfinity`;;

let BOUNDED_AT_INFINITY_ALT = prove
 (`!f:complex->complex.
        bounded_at_infinity f <=> ?B c. !z. c <= Im z ==> norm(f z) <= B`,
  REWRITE_TAC[bounded_at_infinity; EVENTUALLY_AT_IM_POSINFINITY]);;

let LIM_NULL_AT_IM_POSINFINITY = prove
 (`!f. ((f:complex->complex) --> Cx(&0)) at_im_posinfinity <=>
        !e. &0 < e ==> ?c. !z. c <= Im z ==> norm(f z) <= e`,
  GEN_TAC THEN
  REWRITE_TAC[LIM_AT_IM_POSINFINITY; dist; COMPLEX_SUB_RZERO] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `(e:real) / &2`) THEN
    ASM_REWRITE_TAC[REAL_HALF] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let BOUNDED_AT_INFINITY_CONST = prove
 (`!a. bounded_at_infinity (\z. a)`,
  GEN_TAC THEN REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
  MAP_EVERY EXISTS_TAC [`norm(a:complex)`; `&0`] THEN
  REWRITE_TAC[REAL_LE_REFL]);;

let BOUNDED_AT_INFINITY_ADD = prove
 (`!f g. bounded_at_infinity f /\ bounded_at_infinity g
         ==> bounded_at_infinity (\z. f z + g z)`,
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `B1:real` (X_CHOOSE_TAC `c1:real`))
   (X_CHOOSE_THEN `B2:real` (X_CHOOSE_TAC `c2:real`))) THEN
  MAP_EVERY EXISTS_TAC [`B1 + B2:real`; `max c1 c2:real`] THEN
  REWRITE_TAC[REAL_MAX_LE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x:complex) <= a /\ norm(y:complex) <= b ==> norm(x + y) <=
     a + b`) THEN
  ASM_SIMP_TAC[]);;

let BOUNDED_AT_INFINITY_MUL = prove
 (`!f g. bounded_at_infinity f /\ bounded_at_infinity g
         ==> bounded_at_infinity (\z. f z * g z)`,
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `B1:real` (X_CHOOSE_TAC `c1:real`))
   (X_CHOOSE_THEN `B2:real` (X_CHOOSE_TAC `c2:real`))) THEN
  MAP_EVERY EXISTS_TAC [`abs B1 * abs B2:real`; `max c1 c2:real`] THEN
  REWRITE_TAC[REAL_MAX_LE] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[NORM_POS_LE] THEN
  ASM_MESON_TAC[REAL_ARITH `x <= b ==> x <= abs b`]);;

let BOUNDED_AT_INFINITY_CMUL = prove
 (`!c f. bounded_at_infinity f ==> bounded_at_infinity (\z. c * f z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:complex. c:complex`; `f:complex->complex`]
    BOUNDED_AT_INFINITY_MUL) THEN
  ASM_REWRITE_TAC[BOUNDED_AT_INFINITY_CONST]);;

let BOUNDED_AT_INFINITY_POW = prove
 (`!f n. bounded_at_infinity f ==> bounded_at_infinity (\z. f z pow n)`,
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[complex_pow; BOUNDED_AT_INFINITY_CONST] THEN
  DISCH_TAC THEN MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN
  ASM_SIMP_TAC[ETA_AX]);;

let VANISHING_IMP_BOUNDED_AT_INFINITY = prove
 (`!f. (f --> Cx(&0)) at_im_posinfinity ==> bounded_at_infinity f`,
  REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY; BOUNDED_AT_INFINITY_ALT] THEN
  MESON_TAC[REAL_LT_01]);;

let VANISHING_AT_INFINITY_ADD = prove
 (`!f g. (f --> Cx(&0)) at_im_posinfinity /\ (g --> Cx(&0)) at_im_posinfinity
         ==> ((\z. f z + g z) --> Cx(&0)) at_im_posinfinity`,
  REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `c1:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `c2:real`) THEN
  EXISTS_TAC `max c1 c2:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x:complex) <= e / &2 /\ norm(y:complex) <= e / &2
    ==> norm(x + y) <= e`) THEN
  ASM_SIMP_TAC[]);;

let VANISHING_BOUNDED_AT_INFINITY_MUL = prove
 (`!f g. bounded_at_infinity f /\ (g --> Cx(&0)) at_im_posinfinity
         ==> ((\z. f z * g z) --> Cx(&0)) at_im_posinfinity`,
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT; LIM_NULL_AT_IM_POSINFINITY] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `B:real` (X_CHOOSE_TAC `c1:real`)) ASSUME_TAC) THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / (abs B + &1)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < abs B + &1`] THEN
  DISCH_THEN(X_CHOOSE_TAC `c2:real`) THEN
  EXISTS_TAC `max c1 c2:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(abs B + &1) * e / (abs B + &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    ASM_MESON_TAC[REAL_ARITH `x <= b ==> x <= abs b + &1`];
    ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_ARITH `~(abs B + &1 = &0)`;
                 REAL_LE_REFL]]);;

let VANISHING_AT_INFINITY_CMUL = prove
 (`!c f. (f --> Cx(&0)) at_im_posinfinity
  ==> ((\z. c * f z) --> Cx(&0)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:complex. c:complex`; `f:complex->complex`]
    VANISHING_BOUNDED_AT_INFINITY_MUL) THEN
  ASM_REWRITE_TAC[BOUNDED_AT_INFINITY_CONST]);;

let BOUNDED_AT_INFINITY_EQ = prove
 (`!f g. (!z. z IN upper_halfplane ==> f z = g z)
         ==> (bounded_at_infinity f <=> bounded_at_infinity g)`,
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT; IN_UPPER_HALFPLANE] THEN
  REPEAT STRIP_TAC THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `B:real` (X_CHOOSE_TAC `c:real`)) THEN
  MAP_EVERY EXISTS_TAC [`B:real`; `max c (&1)`] THEN
  REWRITE_TAC[REAL_MAX_LE] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[REAL_ARITH `&1 <= x ==> &0 < x`]);;

let VANISHING_AT_INFINITY_EQ = prove
 (`!f g. (!z. z IN upper_halfplane ==> f z = g z)
         ==>
         ((f --> Cx(&0)) at_im_posinfinity
          <=> (g --> Cx(&0)) at_im_posinfinity)`,
  REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY; IN_UPPER_HALFPLANE] THEN
  REPEAT STRIP_TAC THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN
  EXISTS_TAC `max c (&1)` THEN REWRITE_TAC[REAL_MAX_LE] THEN
  ASM_MESON_TAC[REAL_ARITH `&1 <= x ==> &0 < x`]);;

(* ------------------------------------------------------------------------- *)
(* Modular forms and cusp forms with a multiplier, for a subgroup G.         *)
(* ------------------------------------------------------------------------- *)

let modular_form_mult = new_definition
 `modular_form_mult k (G:mat2->bool) (m:mat2->complex) f <=>
        f holomorphic_on upper_halfplane /\
        (!A z. A IN G /\ z IN upper_halfplane
         ==> modular_slash (&k) A f z = m A * f z) /\
        (!A. A IN group_carrier modular_group
         ==> bounded_at_infinity (modular_slash (&k) A f))`;;

let cusp_form_mult = new_definition
 `cusp_form_mult k (G:mat2->bool) (m:mat2->complex) f <=>
        f holomorphic_on upper_halfplane /\
        (!A z. A IN G /\ z IN upper_halfplane
         ==> modular_slash (&k) A f z = m A * f z) /\
        (!A. A IN group_carrier modular_group
         ==> ((modular_slash (&k) A f) --> Cx(&0)) at_im_posinfinity)`;;

let modular_form = new_definition
 `modular_form k G f <=> f IN modular_forms (&k) G`;;

let MODULAR_FORM_ALT = prove
 (`!k G f. modular_form k G f <=> modular_form_mult k G (\A. Cx(&1)) f`,
  REWRITE_TAC[modular_form; modular_form_mult; IN_MODULAR_FORMS;
              COMPLEX_MUL_LID; bounded_at_infinity]);;

let cusp_form = new_definition
 `cusp_form k G f <=> f IN cusp_forms (&k) G`;;

let CUSP_FORM_ALT = prove
 (`!k G f. cusp_form k G f <=> cusp_form_mult k G (\A. Cx(&1)) f`,
  REWRITE_TAC[cusp_form; cusp_form_mult; IN_CUSP_FORMS; COMPLEX_MUL_LID]);;

let modular_form_char = new_definition
 `modular_form_char k N chi f <=>
        f IN modular_forms_character (&k) N chi`;;

let cusp_form_char = new_definition
 `cusp_form_char k N chi f <=>
        f IN cusp_forms_character (&k) N chi`;;

let MF_BRIDGE_CHARACTER_LAW_GAMMA1 = prove
 (`!k N chi f.
        (!A z. A IN congruence_subgroup_0 N /\ z IN upper_halfplane
               ==> modular_slash (&k) A f z =
                   chi (num_of_int ((A$2$2) rem &N)) * f z)
        ==> !A z. A IN congruence_subgroup_1 N /\ z IN upper_halfplane
            ==> modular_slash (&k) A f z = f z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`A:mat2`; `z:complex`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
                [`(ring_matrix_1 integer_ring:mat2)`; `z:complex`]) THEN
  SUBGOAL_THEN `ring_matrix_1 integer_ring IN congruence_subgroup_0 N /\
      (A:mat2) IN congruence_subgroup_0 N`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[INTEGER_MATRIX_1_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  INT_DIVIDES_0] THEN INT_ARITH_TAC;
      ASM_MESON_TAC[GAMMA1_SUBSET_GAMMA0; SUBSET]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SLASH_ID] THEN
  SUBGOAL_THEN `(chi:num->complex) (num_of_int (((A:mat2)$2$2) rem &N)) =
      (chi:num->complex)
          (num_of_int ((((ring_matrix_1 integer_ring:mat2):mat2)$2$2) rem &N))`
  SUBST1_TAC THENL
   [REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[INT_REM_EQ; INTEGER_MATRIX_1_MAT2; RING_MAT2_COMPONENT] THEN
    UNDISCH_TAC `(A:mat2) IN congruence_subgroup_1 N` THEN
    SIMP_TAC[CONGRUENCE_SUBGROUP_1_ALT; IN_ELIM_THM];
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN ACCEPT_TAC]);;

let MODULAR_FORM_CHAR_MULT = prove
 (`!k N chi f.
        modular_form_char k N chi f <=>
        modular_form_mult k (congruence_subgroup_0 N)
                (\A. chi (num_of_int ((A$2$2) rem &N))) f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[modular_form_char; IN_MODULAR_FORMS_CHARACTER; IN_MODULAR_FORMS;
              modular_form_mult; bounded_at_infinity] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MF_BRIDGE_CHARACTER_LAW_GAMMA1 THEN
  EXISTS_TAC `chi:num->complex` THEN ASM_REWRITE_TAC[]);;

let CUSP_FORM_CHAR_MULT = prove
 (`!k N chi f.
        cusp_form_char k N chi f <=>
        cusp_form_mult k (congruence_subgroup_0 N)
                (\A. chi (num_of_int ((A$2$2) rem &N))) f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cusp_form_char; IN_CUSP_FORMS_CHARACTER; IN_CUSP_FORMS;
              cusp_form_mult] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MF_BRIDGE_CHARACTER_LAW_GAMMA1 THEN
  EXISTS_TAC `chi:num->complex` THEN ASM_REWRITE_TAC[]);;

let CUSP_FORM_MULT_IMP_MODULAR_FORM_MULT = prove
 (`!k G m f. cusp_form_mult k G m f ==> modular_form_mult k G m f`,
  SIMP_TAC[cusp_form_mult; modular_form_mult;
           VANISHING_IMP_BOUNDED_AT_INFINITY]);;

let MODULAR_FORM = prove
 (`!k G f. modular_form k G f <=>
           f holomorphic_on upper_halfplane /\
           (!A z. A IN G /\ z IN upper_halfplane
            ==> modular_slash (&k) A f z = f z) /\
           (!A. A IN group_carrier modular_group
            ==> bounded_at_infinity (modular_slash (&k) A f))`,
  REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID]);;

let CUSP_FORM = prove
 (`!k G f. cusp_form k G f <=>
           f holomorphic_on upper_halfplane /\
           (!A z. A IN G /\ z IN upper_halfplane
            ==> modular_slash (&k) A f z = f z) /\
           (!A. A IN group_carrier modular_group
            ==> ((modular_slash (&k) A f) --> Cx(&0)) at_im_posinfinity)`,
  REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; COMPLEX_MUL_LID]);;

let MODULAR_FORM_MULT_SUBSET = prove
 (`!k G H m f. H SUBSET G /\ modular_form_mult k G m f
               ==> modular_form_mult k H m f`,
  REWRITE_TAC[modular_form_mult; SUBSET] THEN MESON_TAC[]);;

let CUSP_FORM_MULT_SUBSET = prove
 (`!k G H m f. H SUBSET G /\ cusp_form_mult k G m f
               ==> cusp_form_mult k H m f`,
  REWRITE_TAC[cusp_form_mult; SUBSET] THEN MESON_TAC[]);;

let MODULAR_FORM_MULT_ADD = prove
 (`!k G m f g. modular_form_mult k G m f /\ modular_form_mult k G m g
               ==> modular_form_mult k G m (\z. f z + g z)`,
  REWRITE_TAC[modular_form_mult; SLASH_ADD] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD; ETA_AX];
    ASM_SIMP_TAC[COMPLEX_ADD_LDISTRIB];
    MATCH_MP_TAC BOUNDED_AT_INFINITY_ADD THEN ASM_SIMP_TAC[ETA_AX]]);;

let MODULAR_FORM_MULT_CMUL = prove
 (`!k G m c f. modular_form_mult k G m f
               ==> modular_form_mult k G m (\z. c * f z)`,
  REWRITE_TAC[modular_form_mult; SLASH_CMUL] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; ETA_AX];
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC BOUNDED_AT_INFINITY_CMUL THEN ASM_SIMP_TAC[ETA_AX]]);;

let MODULAR_FORM_MULT_0 = prove
 (`!k G m. modular_form_mult k G m (\z. Cx(&0))`,
  REWRITE_TAC[modular_form_mult; SLASH_0; HOLOMORPHIC_ON_CONST;
              COMPLEX_MUL_RZERO; BOUNDED_AT_INFINITY_CONST]);;

let MODULAR_FORM_MULT_PRODUCT = prove
 (`!k l G m1 m2 f g.
        modular_form_mult k G m1 f /\ modular_form_mult l G m2 g
        ==> modular_form_mult (k + l) G (\A. m1 A * m2 A) (\z. f z * g z)`,
  REWRITE_TAC[modular_form_mult; SLASH_PRODUCT] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; ETA_AX];
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN ASM_SIMP_TAC[ETA_AX]]);;

let CUSP_FORM_MULT_ADD = prove
 (`!k G m f g. cusp_form_mult k G m f /\ cusp_form_mult k G m g
               ==> cusp_form_mult k G m (\z. f z + g z)`,
  REWRITE_TAC[cusp_form_mult; SLASH_ADD] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD; ETA_AX];
    ASM_SIMP_TAC[COMPLEX_ADD_LDISTRIB];
    MATCH_MP_TAC VANISHING_AT_INFINITY_ADD THEN ASM_SIMP_TAC[ETA_AX]]);;

let CUSP_FORM_MULT_CMUL = prove
 (`!k G m c f. cusp_form_mult k G m f
               ==> cusp_form_mult k G m (\z. c * f z)`,
  REWRITE_TAC[cusp_form_mult; SLASH_CMUL] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; ETA_AX];
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC VANISHING_AT_INFINITY_CMUL THEN ASM_SIMP_TAC[ETA_AX]]);;

let CUSP_MODULAR_FORM_MULT_PRODUCT = prove
 (`!k l G m1 m2 f g.
        modular_form_mult k G m1 f /\ cusp_form_mult l G m2 g
        ==> cusp_form_mult (k + l) G (\A. m1 A * m2 A) (\z. f z * g z)`,
  REWRITE_TAC[modular_form_mult; cusp_form_mult; SLASH_PRODUCT] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; ETA_AX];
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC VANISHING_BOUNDED_AT_INFINITY_MUL THEN
    ASM_SIMP_TAC[ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* Level one: only the behaviour of f itself at infinity matters.            *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_LEVEL_ONE = prove
 (`!k f. modular_form k (group_carrier modular_group) f <=>
         f holomorphic_on upper_halfplane /\
         (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
          ==> modular_slash (&k) A f z = f z) /\
         bounded_at_infinity f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_FORM] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(ring_matrix_1 integer_ring:mat2)`) THEN
    REWRITE_TAC[MAT2_ID_IN_SL2Z; SLASH_ID];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`modular_slash (&k) A f`; `f:complex->complex`]
      BOUNDED_AT_INFINITY_EQ) THEN
    ASM_SIMP_TAC[]]);;

let CUSP_FORM_LEVEL_ONE = prove
 (`!k f. cusp_form k (group_carrier modular_group) f <=>
         f holomorphic_on upper_halfplane /\
         (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
          ==> modular_slash (&k) A f z = f z) /\
         (f --> Cx(&0)) at_im_posinfinity`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CUSP_FORM] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(ring_matrix_1 integer_ring:mat2)`) THEN
    REWRITE_TAC[MAT2_ID_IN_SL2Z; SLASH_ID];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`modular_slash (&k) A f`; `f:complex->complex`]
      VANISHING_AT_INFINITY_EQ) THEN
    ASM_SIMP_TAC[]]);;

(* A level-one form is a form for Gamma0(N) (MODULAR_FORM_SL2Z_GAMMA0).      *)

let MODULAR_FORM_SL2Z_GAMMA0 = prove
 (`!N k (f:complex->complex).
        ~(N = 0) /\ modular_form k (group_carrier modular_group) f
            ==> modular_form k (congruence_subgroup_0 N) f`,
  REPEAT STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[MODULAR_FORM_ALT] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MODULAR_FORM_MULT_SUBSET) THEN
  ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z]);;

let SLASH_INVARIANT_SL2Z = prove
 (`!k f. (!z. z IN upper_halfplane ==> modular_slash (&k) sl2_s f z = f z) /\
         (!z. z IN upper_halfplane ==> modular_slash (&k) sl2_t f z = f z)
         ==> !A z. A IN group_carrier modular_group /\ z IN upper_halfplane
             ==> modular_slash (&k) A f z = f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC SL2Z_INDUCT THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`A:mat2`; `B:mat2`] THEN STRIP_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[SLASH_MUL_SL2Z] THEN
    SUBGOAL_THEN `fractional_linear B z IN upper_halfplane` ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[INT_LT_01];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [SLASH_APPLY] THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM SLASH_APPLY] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `A:mat2` THEN STRIP_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `fractional_linear (mat2_adj A) z IN
        upper_halfplane` ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[MAT2_DET_ADJ; INT_LT_01];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_slash (&k) (mat2_adj A) f z =
         modular_slash (&k) (mat2_adj A) (modular_slash (&k) A f) z`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC BINOP_CONV [SLASH_APPLY] THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[SLASH_SLASH_ADJ]]]);;

(* ------------------------------------------------------------------------- *)
(* Periodicity: every cusp has width dividing N.                             *)
(* ------------------------------------------------------------------------- *)

let MAT2_CONJ_TPOW_IN_GAMMAN = prove
 (`!N A. A IN group_carrier modular_group
         ==> ring_matrix_mul integer_ring
             (ring_matrix_mul integer_ring A (ring_mat2 (&1) (&N) (&0) (&1)))
                 (mat2_adj A) IN principal_congruence_subgroup N`,
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_MUL_MAT2;
              mat2_adj;
              IN_GAMMAN] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN POP_ASSUM MP_TAC THEN
  (CONV_TAC INT_RING ORELSE INTEGER_TAC));;

let SLASH_PERIODIC_GAMMAN = prove
 (`!k N f A z.
        (!B z. B IN principal_congruence_subgroup N /\ z IN upper_halfplane
         ==> modular_slash (&k) B f z = f z) /\
        A IN group_carrier modular_group /\ z IN upper_halfplane
        ==> modular_slash (&k) A f (z + Cx(&N)) = modular_slash (&k) A f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `modular_slash (&k) A f (z + Cx(&N)) =
                modular_slash (&k) (ring_mat2 (&1) (&N) (&0) (&1):mat2)
                    (modular_slash (&k) A f) z`
  SUBST1_TAC THENL [REWRITE_TAC[SLASH_TPOW; int_of_num_th]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SLASH_MUL_SL2Z; MODULAR_GROUP_TRANSLATION] THEN
  ABBREV_TAC `C =
      ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring A (ring_mat2 (&1) (&N) (&0) (&1):mat2))
              (mat2_adj A)` THEN
  SUBGOAL_THEN `C IN principal_congruence_subgroup N` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN ASM_SIMP_TAC[MAT2_CONJ_TPOW_IN_GAMMAN]; ALL_TAC] THEN
  SUBGOAL_THEN `C IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMAN_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul integer_ring (A:mat2)
      (ring_mat2 (&1) (&N) (&0) (&1):mat2) =
          ring_matrix_mul integer_ring C A` SUBST1_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[MAT2_MUL_ADJ_LEFT; INTEGER_MATRIX_MUL_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SLASH_MUL_SL2Z] THEN
  GEN_REWRITE_TAC BINOP_CONV [SLASH_APPLY] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[INT_LT_01]);;

let MODULAR_FORM_MULT_SLASH_PERIODIC = prove
 (`!k N m f A z.
        modular_form_mult k (congruence_subgroup_0 N) m f /\
        (!B. B IN principal_congruence_subgroup N ==> m B = Cx(&1)) /\
        A IN group_carrier modular_group /\ z IN upper_halfplane
        ==> modular_slash (&k) A f (z + Cx(&N)) = modular_slash (&k) A f z`,
  REWRITE_TAC[modular_form_mult] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SLASH_PERIODIC_GAMMAN THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `B IN congruence_subgroup_0 N` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMAN_SUBSET_GAMMA1; GAMMA1_SUBSET_GAMMA0; SUBSET];
    ASM_SIMP_TAC[COMPLEX_MUL_LID]]);;

let MODULAR_FORM_MULT_PERIODIC_1 = prove
 (`!k N m f z.
        modular_form_mult k (congruence_subgroup_0 N) m f /\
            m sl2_t = Cx(&1) /\ z IN upper_halfplane
        ==> f(z + Cx(&1)) = f z`,
  REWRITE_TAC[modular_form_mult] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`sl2_t`; `z:complex`]) THEN
  ASM_REWRITE_TAC[SLASH_T; COMPLEX_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM MAT2_TPOW_1; CONGRUENCE_SUBGROUP_0_TRANSLATION]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion principle.                                                *)
(* ------------------------------------------------------------------------- *)

let mf_qlog = new_definition
 `mf_qlog h w = Cx h * clog w / (Cx(&2) * Cx pi * ii)`;;

let IN_BALL_CX0 = prove
 (`!w r. w IN ball(Cx(&0),r) <=> norm w < r`,
  REWRITE_TAC[GSYM COMPLEX_VEC_0; IN_BALL_0]);;

let CX_H_PI_NZ = prove
 (`!h. &0 < h ==> ~(Cx h = Cx(&0)) /\ ~(Cx pi = Cx(&0))`,
  SIMP_TAC[CX_INJ; PI_NZ; REAL_LT_IMP_NZ]);;

let QNOME_IN_BALL = prove
 (`!h z. &0 < h /\ z IN upper_halfplane ==> nome h z IN ball(Cx(&0),&1)`,
  REWRITE_TAC[IN_BALL_CX0; NORM_NOME; IN_UPPER_HALFPLANE] THEN
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
  REWRITE_TAC[REAL_EXP_MONO_LT; REAL_NEG_LT0] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[PI_POS; REAL_LT_DIV]);;

let QNOME_ADD_PERIOD = prove
 (`!h z. &0 < h ==> nome h (z + Cx h) = nome h z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nome; CEXP_EQ] THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[INTEGER_CLOSED] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CX_H_PI_NZ) THEN
  REWRITE_TAC[REAL_MUL_LID; CX_MUL] THEN CONV_TAC COMPLEX_FIELD);;

let QNOME_QLOG = prove
 (`!h w. &0 < h /\ ~(w = Cx(&0)) ==> nome h (mf_qlog h w) = w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nome; mf_qlog] THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii * (Cx h * clog w / (Cx(&2) * Cx pi * ii)) / Cx h =
    clog w`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP CX_H_PI_NZ) THEN
    REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[CEXP_CLOG]]);;

let IM_QLOG = prove
 (`!h w. &0 < h /\ ~(w = Cx(&0))
         ==> Im(mf_qlog h w) = --(h * log(norm w) / (&2 * pi))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `mf_qlog h w = --ii * Cx(h / (&2 * pi)) * clog w`
  SUBST1_TAC THENL
   [REWRITE_TAC[mf_qlog; CX_DIV; CX_MUL] THEN
    MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LNEG; IM_NEG; IM_MUL_II; RE_MUL_CX] THEN
  ASM_SIMP_TAC[RE_CLOG] THEN REAL_ARITH_TAC);;

let QLOG_UHP = prove
 (`!h w. &0 < h /\ w IN ball(Cx(&0),&1) /\ ~(w = Cx(&0))
         ==> mf_qlog h w IN upper_halfplane`,
  REWRITE_TAC[IN_BALL_CX0; IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IM_QLOG] THEN REWRITE_TAC[REAL_NEG_GT0] THEN
  REWRITE_TAC[REAL_ARITH `h * x < &0 <=> &0 < h * --x`] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_NEG_GT0] THEN
  SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_MUL; PI_POS; REAL_OF_NUM_LT; ARITH;
           REAL_MUL_LZERO] THEN
  MP_TAC(SPECL [`norm(w:complex)`; `&1`] LOG_MONO_LT_IMP) THEN
  ASM_REWRITE_TAC[LOG_1; COMPLEX_NORM_NZ]);;

let QLOG_QNOME = prove
 (`!h z. &0 < h
         ==> ?n. integer n /\ mf_qlog h (nome h z) = z + Cx(n * h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`clog(nome h z)`; `Cx(&2) * Cx pi * ii * z / Cx h`]
    CEXP_EQ) THEN
  SIMP_TAC[CEXP_CLOG; NOME_NZ; GSYM nome] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `n:real` THEN ASM_REWRITE_TAC[mf_qlog] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CX_H_PI_NZ) THEN
  REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_FIELD);;

let PERIODIC_INTEGER_MULTIPLE = prove
 (`!f:complex->complex h. (!z. z IN upper_halfplane ==> f(z + Cx h) = f z)
         ==> !n z. integer n /\ z IN upper_halfplane
             ==> f(z + Cx(n * h)) = f z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!m z. z IN upper_halfplane
      ==> (f:complex->complex)(z + Cx(&m * h)) = f z`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[REAL_MUL_LZERO; COMPLEX_ADD_RID]; ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z + Cx(&(SUC m) * h) = (z + Cx(&m * h)) + Cx h`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD; CX_MUL] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `z + Cx(&m * h) IN upper_halfplane` ASSUME_TAC THENL
     [UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGER_CASES] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `z + Cx(--(&n') * h) IN upper_halfplane` ASSUME_TAC THENL
   [UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n':num`; `z + Cx(--(&n') * h)`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(z + Cx(--(&n') * h)) + Cx(&n' * h) = z` SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL; CX_NEG] THEN CONV_TAC COMPLEX_RING;
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

let QLOG_HOLOMORPHIC_COMPOSE = prove
 (`!h f. &0 < h /\ f holomorphic_on upper_halfplane /\
         (!z. z IN upper_halfplane ==> f(z + Cx h) = f z)
         ==> (\w. f(mf_qlog h w)) holomorphic_on
             (ball(Cx(&0),&1) DELETE Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_DELETE; OPEN_BALL; IN_DELETE] THEN
  REWRITE_TAC[GSYM complex_differentiable] THEN
  X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) complex_differentiable at (mf_qlog h w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; QLOG_UHP];
    ALL_TAC] THEN
  ASM_CASES_TAC `Im w = &0 ==> &0 < Re w` THENL
   [SUBGOAL_THEN `(\w. f(mf_qlog h w)) = (f:complex->complex) o (mf_qlog h)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_COMPOSE_AT THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `mf_qlog h = \w. Cx h * clog w / (Cx(&2) * Cx pi * ii)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; mf_qlog]; ALL_TAC] THEN
    REWRITE_TAC[complex_div] THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_MUL_AT THEN
    REWRITE_TAC[COMPLEX_DIFFERENTIABLE_CONST] THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_MUL_AT THEN
    REWRITE_TAC[COMPLEX_DIFFERENTIABLE_CONST; ETA_AX] THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_CLOG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_IMP; REAL_NOT_LT]) THEN
  ABBREV_TAC `q2 = \w. Cx h * (clog(--w) + ii * Cx pi) /
                       (Cx(&2) * Cx pi * ii)` THEN
  SUBGOAL_THEN
   `!u. u IN ball(Cx(&0),&1) /\ ~(u = Cx(&0))
        ==> ?n. integer n /\ q2 u = mf_qlog h u + Cx(n * h)`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:complex` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`clog(--u) + ii * Cx pi`; `clog u`] CEXP_EQ) THEN
    ASM_SIMP_TAC[CEXP_ADD; CEXP_CLOG; COMPLEX_NEG_EQ_0; CEXP_II_PI] THEN
    REWRITE_TAC[COMPLEX_RING `--u * --Cx(&1) = u`] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `n:real` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "q2" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[mf_qlog] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CX_H_PI_NZ) THEN
    REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ball(Cx(&0),&1) /\ ~(u = Cx(&0))
        ==> q2 u IN upper_halfplane /\
            (f:complex->complex)(q2 u) = f(mf_qlog h u)`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `mf_qlog h u IN upper_halfplane` ASSUME_TAC THENL
     [ASM_SIMP_TAC[QLOG_UHP]; ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `mf_qlog h (u:complex) IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID];
      MP_TAC(ISPECL [`f:complex->complex`; `h:real`]
        PERIODIC_INTEGER_MULTIPLE) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_TRANSFORM_AT THEN
  EXISTS_TAC `(f:complex->complex) o (q2:complex->complex)` THEN
  EXISTS_TAC `min (norm(w:complex)) (&1 - norm(w:complex))` THEN
  REPEAT CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_BALL_CX0; GSYM COMPLEX_NORM_NZ]) THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `u:complex` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:complex`) THEN ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[IN_BALL_CX0]) THEN
      REWRITE_TAC[IN_BALL_CX0; GSYM COMPLEX_NORM_NZ] THEN
      UNDISCH_TAC `dist(u:complex,w) < min (norm w) (&1 - norm w)` THEN
      CONV_TAC NORM_ARITH;
      SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_COMPOSE_AT THEN CONJ_TAC THENL
   [EXPAND_TAC "q2" THEN REWRITE_TAC[complex_div] THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_MUL_AT THEN
    REWRITE_TAC[COMPLEX_DIFFERENTIABLE_CONST] THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_MUL_AT THEN
    REWRITE_TAC[COMPLEX_DIFFERENTIABLE_CONST] THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_ADD THEN
    REWRITE_TAC[COMPLEX_DIFFERENTIABLE_CONST] THEN
    SUBGOAL_THEN `(\w:complex. clog(--w)) = clog o (\w. --w)` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_COMPOSE_AT THEN
    SIMP_TAC[COMPLEX_DIFFERENTIABLE_NEG; COMPLEX_DIFFERENTIABLE_ID] THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_CLOG THEN
    REWRITE_TAC[RE_NEG; IM_NEG] THEN
    UNDISCH_TAC `~(w:complex = Cx(&0))` THEN
    REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `upper_halfplane` THEN ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE]]);;

let IM_QLOG_GT = prove
 (`!h c w. &0 < h /\ &0 < norm w /\ norm w < exp(--(&2 * pi * c / h))
           ==> c < Im(mf_qlog h w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(w = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM COMPLEX_NORM_NZ]; ALL_TAC] THEN
  ASM_SIMP_TAC[IM_QLOG] THEN
  SUBGOAL_THEN `log(norm(w:complex)) < --(&2 * pi * c / h)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN
    MATCH_MP_TAC LOG_MONO_LT_IMP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x < --c ==> c < --x`) THEN
  SUBGOAL_THEN
   `h * log(norm(w:complex)) / (&2 * pi) =
    (h / (&2 * pi)) * log(norm w) /\
    --c = (h / (&2 * pi)) * --(&2 * pi * c / h)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [MP_TAC PI_NZ THEN UNDISCH_TAC `&0 < h:real` THEN CONV_TAC REAL_FIELD;
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; PI_POS; REAL_OF_NUM_LT; ARITH]]);;

let QEXPANSION_FUNCTION_EXISTS = prove
 (`!h f. &0 < h /\ f holomorphic_on upper_halfplane /\
         (!z. z IN upper_halfplane ==> f(z + Cx h) = f z) /\
         bounded_at_infinity f
         ==> ?g. g holomorphic_on ball(Cx(&0),&1) /\
                 !z. z IN upper_halfplane ==> g(nome h z) = f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\w. (f:complex->complex)(mf_qlog h w)`; `Cx(&0)`;
                 `ball(Cx(&0),&1)`] HOLOMORPHIC_ON_EXTEND_BOUNDED) THEN
  ASM_SIMP_TAC[QLOG_HOLOMORPHIC_COMPOSE; INTERIOR_OPEN; OPEN_BALL;
               CENTRE_IN_BALL; REAL_LT_01] THEN
  MATCH_MP_TAC(TAUT `b /\ (a ==> c) ==> (a <=> b) ==> c`) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[BOUNDED_AT_INFINITY_ALT]) THEN
    DISCH_THEN(X_CHOOSE_THEN `B:real` (X_CHOOSE_TAC `c:real`)) THEN
    EXISTS_TAC `B:real` THEN REWRITE_TAC[EVENTUALLY_AT] THEN
    EXISTS_TAC `exp(--(&2 * pi * c / h))` THEN
    REWRITE_TAC[REAL_EXP_POS_LT; GSYM COMPLEX_VEC_0; DIST_0] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC IM_QLOG_GT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:complex->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `nome h z`) THEN
  ASM_SIMP_TAC[IN_DELETE; QNOME_IN_BALL; NOME_NZ] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:complex`] QLOG_QNOME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:real`
    STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `h:real`]
    PERIODIC_INTEGER_MULTIPLE) THEN
  ASM_SIMP_TAC[]);;

let QEXPANSION_EXISTS = prove
 (`!h f. &0 < h /\ f holomorphic_on upper_halfplane /\
         (!z. z IN upper_halfplane ==> f(z + Cx h) = f z) /\
         bounded_at_infinity f
         ==> ?a. !z. z IN upper_halfplane
                     ==> ((\n. a n * nome h z pow n) sums f z) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `f:complex->complex`]
    QEXPANSION_FUNCTION_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\n. higher_complex_derivative n g (Cx(&0)) / Cx(&(FACT n))` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`g:complex->complex`; `Cx(&0)`; `nome h z`; `&1`]
    HOLOMORPHIC_POWER_SERIES) THEN
  ASM_SIMP_TAC[QNOME_IN_BALL; COMPLEX_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of q-expansions, the coefficient function, limit at infinity.  *)
(* ------------------------------------------------------------------------- *)

let POWER_SERIES_AT_ZERO = prove
 (`!a:num->complex. ((\n. a n * Cx(&0) pow n) sums a 0) (from 0)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`\n. (a:num->complex) n * Cx(&0) pow n`; `{0}`; `from 0`]
    SERIES_FINITE_SUPPORT) THEN
  SUBGOAL_THEN `{0} INTER from 0 = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; IN_FROM] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_SING; IN_SING; VSUM_SING; IN_FROM; LE_0] THEN
  SIMP_TAC[COMPLEX_POW_ZERO; COMPLEX_MUL_RZERO; COMPLEX_VEC_0] THEN
  REWRITE_TAC[complex_pow; COMPLEX_MUL_RID]);;

let QSERIES_SUMS_BALL = prove
 (`!h f a. &0 < h /\
           (!z. z IN upper_halfplane
            ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
           ==> !w. w IN ball(Cx(&0),&1)
                   ==> ((\n. a n * w pow n) sums
                        infsum (from 0) (\n. a n * w pow n)) (from 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUMS_INFSUM] THEN
  ASM_CASES_TAC `w = Cx(&0)` THENL
   [ASM_REWRITE_TAC[summable] THEN MESON_TAC[POWER_SERIES_AT_ZERO];
    ALL_TAC] THEN
  REWRITE_TAC[summable] THEN
  EXISTS_TAC `(f:complex->complex)(mf_qlog h w)` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `mf_qlog h w`) THEN
  ASM_SIMP_TAC[QLOG_UHP; QNOME_QLOG]);;

let QEXPANSION_INFSUM = prove
 (`!h f a. &0 < h /\
           (!z. z IN upper_halfplane
            ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
           ==> !z. z IN upper_halfplane
                   ==> infsum (from 0) (\n. a n * nome h z pow n) = f z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_SIMP_TAC[]);;

let QEXPANSION_UNIQUE = prove
 (`!h f a b.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. z IN upper_halfplane
         ==> ((\n. b n * nome h z pow n) sums f z) (from 0))
        ==> a = b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MP_TAC(ISPECL
   [`\w. infsum (from 0) (\n. (a:num->complex) n * w pow n)`;
    `\w. infsum (from 0) (\n. (b:num->complex) n * w pow n)`;
    `a:num->complex`; `b:num->complex`; `from 0`; `&1`; `&1`;
    `ball(Cx(&0),&1) DELETE Cx(&0)`; `Cx(&0)`] POWER_SERIES_UNIQUE) THEN
  REWRITE_TAC[IN_FROM; LE_0; REAL_LT_01; COMPLEX_SUB_RZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`]
      QSERIES_SUMS_BALL) THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `b:num->complex`]
      QSERIES_SUMS_BALL) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `w = nome h (mf_qlog h w)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[QNOME_QLOG]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`]
      QEXPANSION_INFSUM) THEN
    MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `b:num->complex`]
      QEXPANSION_INFSUM) THEN
    ASM_SIMP_TAC[QLOG_UHP];
    REWRITE_TAC[LIMPT_DELETE; LIMPT_BALL; CENTRE_IN_CBALL] THEN
    REAL_ARITH_TAC]);;

let QNOME_SMALL = prove
 (`!h d. &0 < h /\ &0 < d
         ==> ?c. &0 < c /\ !z. c <= Im z ==> norm(nome h z) < d`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `K = &2 * pi / h` THEN
  SUBGOAL_THEN `&0 < K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; PI_POS; REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. norm(nome h z) = exp(--(K * Im z))` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[NORM_NOME] THEN AP_TERM_TAC THEN
    EXPAND_TAC "K" THEN UNDISCH_TAC `&0 < h:real` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  EXISTS_TAC `max (&1) ((abs(log d) + &1) / K)` THEN
  REWRITE_TAC[REAL_LT_MAX; REAL_LT_01; REAL_MAX_LE] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM(MATCH_MP EXP_LOG (ASSUME `&0 < d`))] THEN
  REWRITE_TAC[REAL_EXP_MONO_LT] THEN
  SUBGOAL_THEN `abs(log d) + &1 <= K * Im z` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `K * (abs(log d) + &1) / K` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ; REAL_LE_REFL];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    REAL_ARITH_TAC]);;

let QEXPANSION_LIMIT = prove
 (`!h f a.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !e. &0 < e ==> ?c. &0 < c /\
                               !z. c <= Im z ==> norm(f z - a 0) < e`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `P = \w. infsum (from 0) (\n. (a:num->complex) n * w pow n)` THEN
  SUBGOAL_THEN `(P:complex->complex) holomorphic_on ball(Cx(&0),&1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POWER_SERIES_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`a:num->complex`; `from 0`] THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO] THEN EXPAND_TAC "P" THEN
    MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`]
      QSERIES_SUMS_BALL) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:complex->complex)(Cx(&0)) = a 0` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
    REWRITE_TAC[POWER_SERIES_AT_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:complex->complex) continuous at (Cx(&0))` MP_TAC THENL
   [MP_TAC(ISPECL [`P:complex->complex`; `ball(Cx(&0),&1)`]
      CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
    ASM_SIMP_TAC[OPEN_BALL; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[CENTRE_IN_BALL; REAL_LT_01];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`h:real`; `d:real`] QNOME_SMALL) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:complex) IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`]
    QEXPANSION_INFSUM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `norm(nome h z) < d` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `!x'. dist (x',Cx(&0)) < d ==> dist ((P:complex->complex) x',a 0) < e` THEN
  DISCH_THEN(MP_TAC o SPEC `nome h z`) THEN
  ASM_REWRITE_TAC[dist; COMPLEX_SUB_RZERO] THEN
  EXPAND_TAC "P" THEN REWRITE_TAC[]);;

let QCOEFF_EXPANSION = prove
 (`!h f a.
  &0 < h /\
  (!z. z IN upper_halfplane ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
           ==> !z. z IN upper_halfplane
                   ==> ((\n. qcoefficient h f n * nome h z pow n) sums f z)
                       (from 0)`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  MATCH_ACCEPT_TAC QSERIES_QCOEFFICIENT);;

let QCOEFF_UNIQUE = prove
 (`!h f a. &0 < h /\
           (!z. z IN upper_halfplane
            ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
           ==> qcoefficient h f = a`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXPANSION_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`h:real`; `f:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QCOEFF_EXPANSION THEN
  EXISTS_TAC `a:num->complex` THEN ASM_REWRITE_TAC[]);;

let QCOEFF = prove
 (`!h f. &0 < h /\ f holomorphic_on upper_halfplane /\
         (!z. z IN upper_halfplane ==> f(z + Cx h) = f z) /\
         bounded_at_infinity f
         ==> !z. z IN upper_halfplane
                 ==> ((\n. qcoefficient h f n * nome h z pow n) sums f z)
                     (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP QEXPANSION_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_TAC `a:num->complex`) THEN
  MATCH_MP_TAC QCOEFF_EXPANSION THEN EXISTS_TAC `a:num->complex` THEN
  ASM_REWRITE_TAC[]);;

let QEXPANSION_BOUNDED = prove
 (`!h f a. &0 < h /\
           (!z. z IN upper_halfplane
            ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
           ==> bounded_at_infinity f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `&1` o MATCH_MP QEXPANSION_LIMIT) THEN
  REWRITE_TAC[REAL_LT_01; BOUNDED_AT_INFINITY_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`norm((a:num->complex) 0) + &1`; `c:real`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NORM_ARITH);;

let QEXPANSION_VANISHING = prove
 (`!h f a. &0 < h /\
           (!z. z IN upper_halfplane
            ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
           ==> ((f --> Cx(&0)) at_im_posinfinity <=> a 0 = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP QEXPANSION_LIMIT) THEN
  REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY] THEN EQ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
    REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `norm((a:num->complex) 0) / &3`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `norm((a:num->complex) 0) / &3`) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_TAC `c2:real`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ii * Cx(max c1 c2)`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ii * Cx(max c1 c2)`) THEN
    REWRITE_TAC[IM_MUL_II; RE_CX] THEN
    REWRITE_TAC[REAL_ARITH `c1 <= max c1 c2 /\ c2 <= max c1 c2`] THEN
    CONV_TAC NORM_ARITH;
    DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
    MESON_TAC[REAL_LT_IMP_LE]]);;

let HOLOMORPHIC_ON_QNOME = prove
 (`!h s. (\z. nome h z) holomorphic_on s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nome] THEN
  SUBGOAL_THEN
   `(\z. cexp(Cx(&2) * Cx pi * ii * z / Cx h)) =
    cexp o (\z. Cx(&2) * Cx pi * ii * z / Cx h)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE THEN
  REWRITE_TAC[HOLOMORPHIC_ON_CEXP] THEN REWRITE_TAC[complex_div] THEN
  REPEAT((MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC) ORELSE
         MATCH_ACCEPT_TAC HOLOMORPHIC_ON_CONST ORELSE
         MATCH_ACCEPT_TAC HOLOMORPHIC_ON_ID));;

let QEXPANSION_HOLOMORPHIC = prove
 (`!h f a. &0 < h /\
           (!z. z IN upper_halfplane
            ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
           ==> f holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `P = \w. infsum (from 0) (\n. (a:num->complex) n * w pow n)` THEN
  SUBGOAL_THEN `(P:complex->complex) holomorphic_on ball(Cx(&0),&1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POWER_SERIES_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`a:num->complex`; `from 0`] THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO] THEN EXPAND_TAC "P" THEN
    MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`]
      QSERIES_SUMS_BALL) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
  EXISTS_TAC `(P:complex->complex) o (\z. nome h z)` THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
    EXISTS_TAC `ball(Cx(&0),&1)` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_QNOME; QNOME_IN_BALL]]);;

let QEXPANSION_PERIODIC = prove
 (`!h f a. &0 < h /\
           (!z. z IN upper_halfplane
            ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
           ==> !z. z IN upper_halfplane ==> f(z + Cx h) = f z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`\n. (a:num->complex) n * nome h z pow n`;
                        `from 0`] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z + Cx h`) THEN
  ASM_SIMP_TAC[QNOME_ADD_PERIOD] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID]);;

let QEXPANSION_EQ_0 = prove
 (`!h f a. (!n. a n = Cx(&0)) /\
           (!z. z IN upper_halfplane
            ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
           ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`\n. (a:num->complex) n * nome h z pow n`;
                        `from 0`] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0]);;

(* ------------------------------------------------------------------------- *)
(* q-expansions of modular forms; constructing level one forms from series.  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_MULT_BOUNDED = prove
 (`!k G m f. modular_form_mult k G m f ==> bounded_at_infinity f`,
  REWRITE_TAC[modular_form_mult] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(ring_matrix_1 integer_ring:mat2)`) THEN
  REWRITE_TAC[MAT2_ID_IN_SL2Z; SLASH_ID]);;

let CUSP_FORM_MULT_VANISHING = prove
 (`!k G m f. cusp_form_mult k G m f ==> (f --> Cx(&0)) at_im_posinfinity`,
  REWRITE_TAC[cusp_form_mult] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(ring_matrix_1 integer_ring:mat2)`) THEN
  REWRITE_TAC[MAT2_ID_IN_SL2Z; SLASH_ID]);;

let MODULAR_FORM_MULT_QEXPANSION = prove
 (`!k N m f. modular_form_mult k (congruence_subgroup_0 N) m f /\
  m sl2_t = Cx(&1)
             ==> !z. z IN upper_halfplane
                     ==>
                     ((\n. qcoefficient (&1) f n * nome (&1) z pow n) sums f z)
                         (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC QCOEFF THEN
  REWRITE_TAC[REAL_LT_01] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[modular_form_mult];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_MULT_PERIODIC_1 THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[MODULAR_FORM_MULT_BOUNDED]]);;

let CUSP_FORM_MULT_QCOEFF_0 = prove
 (`!k N m f. cusp_form_mult k (congruence_subgroup_0 N) m f /\ m sl2_t = Cx(&1)
             ==> qcoefficient (&1) f 0 = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> ((\n. qcoefficient (&1) f n * nome (&1) z pow n) sums f z)
            (from 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_MULT_QEXPANSION THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `m:mat2->complex`] THEN
    ASM_SIMP_TAC[CUSP_FORM_MULT_IMP_MODULAR_FORM_MULT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&1`; `f:complex->complex`; `qcoefficient (&1) f`]
    QEXPANSION_VANISHING) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CUSP_FORM_MULT_VANISHING THEN ASM_MESON_TAC[]);;

let MODULAR_FORM_MULT_SLASH_QEXPANSION = prove
 (`!k N m f A.
        ~(N = 0) /\ modular_form_mult k (congruence_subgroup_0 N) m f /\
        (!B. B IN principal_congruence_subgroup N ==> m B = Cx(&1)) /\
            A IN group_carrier modular_group
        ==> !z. z IN upper_halfplane
                ==> ((\n. qcoefficient (&N) (modular_slash (&k) A f) n *
                          nome (&N) z pow n) sums modular_slash (&k) A f z)
                              (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC QCOEFF THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                                modular_form_mult]) THEN
    ASM_REWRITE_TAC[INT_LT_01];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_MULT_SLASH_PERIODIC THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[modular_form_mult]]);;

let MODULAR_FORM_LEVEL_ONE_QEXPANSION = prove
 (`!k f. modular_form k (group_carrier modular_group) f
         ==> !z. z IN upper_halfplane
                 ==> ((\n. qcoefficient (&1) f n * nome (&1) z pow n) sums f z)
                     (from 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM GAMMA0_1; MODULAR_FORM_ALT] THEN
  DISCH_TAC THEN MATCH_MP_TAC MODULAR_FORM_MULT_QEXPANSION THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `1`; `\A:mat2. Cx(&1)`] THEN
  ASM_REWRITE_TAC[]);;

let MODULAR_FORM_LEVEL_ONE_FROM_QEXPANSION = prove
 (`!k f a.
        (!z. z IN upper_halfplane ==> ((\n. a n * nome (&1) z pow n) sums f z)
          (from 0)) /\
        (!z. z IN upper_halfplane ==> f(--inv z) = z pow k * f z)
        ==> modular_form k (group_carrier modular_group) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_FORM_LEVEL_ONE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC QEXPANSION_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`&1`; `a:num->complex`] THEN
    ASM_REWRITE_TAC[REAL_LT_01];
    MATCH_MP_TAC SLASH_INVARIANT_SL2Z THEN
    REWRITE_TAC[SLASH_S; SLASH_T] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE; IM_CX; REAL_LT_REFL])
        THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LINV; COMPLEX_POW_EQ_0; COMPLEX_MUL_LID];
      MP_TAC(ISPECL [`&1`; `f:complex->complex`; `a:num->complex`]
        QEXPANSION_PERIODIC) THEN
      ASM_REWRITE_TAC[REAL_LT_01]];
    MATCH_MP_TAC QEXPANSION_BOUNDED THEN
    MAP_EVERY EXISTS_TAC [`&1`; `a:num->complex`] THEN
    ASM_REWRITE_TAC[REAL_LT_01]]);;

let CUSP_FORM_LEVEL_ONE_FROM_QEXPANSION = prove
 (`!k f a.
        (!z. z IN upper_halfplane ==> ((\n. a n * nome (&1) z pow n) sums f z)
          (from 0)) /\
        a 0 = Cx(&0) /\
        (!z. z IN upper_halfplane ==> f(--inv z) = z pow k * f z)
        ==> cusp_form k (group_carrier modular_group) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `f:complex->complex`; `a:num->complex`]
    MODULAR_FORM_LEVEL_ONE_FROM_QEXPANSION) THEN
  ASM_REWRITE_TAC[MODULAR_FORM_LEVEL_ONE; CUSP_FORM_LEVEL_ONE] THEN
  SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`&1`; `f:complex->complex`; `a:num->complex`]
    QEXPANSION_VANISHING) THEN
  ASM_REWRITE_TAC[REAL_LT_01]);;
the_interface := mf_forms_saved_interface;;
