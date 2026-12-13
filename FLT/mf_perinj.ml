(* ========================================================================= *)
(* The period map of weight-2 cusp forms on Gamma0(N) is injective: if every *)
(* period eperiod f A, A in Gamma0(N), of f in S_2(Gamma0(N)) vanishes, then *)
(* f = 0 on the upper half-plane (EPERIOD_INJECTIVE).                        *)
(* This is the holomorphic half of the                                       *)
(* injectivity of the Eichler-Shimura map.                                   *)
(*                                                                           *)
(* Bounded primitives at the cusps. For A in SL2(Z), g = f|_2 A is           *)
(* holomorphic, N-periodic and tends to 0 at infinity. So g(z) = G(q) with   *)
(* q = e^(2 pi i z/N), G holomorphic on the unit disc                        *)
(* (QEXPANSION_FUNCTION_EXISTS) and G(0) = 0 (QFUNCTION_VANISHING_0). If R   *)
(* is a primitive of G(t)/t on the disc (POLE_LEMMA), then (N/2 pi i) R(q)   *)
(* is a primitive of g, bounded on Im z >= 1 (CUSP_QPRIMITIVE). Hence        *)
(* z -> cprim f (A z), another primitive of g, is bounded at infinity        *)
(* (CPRIM_SLASH_BOUNDED).                                                    *)
(*                                                                           *)
(* The proof. If all periods vanish, cprim f is Gamma0(N)-invariant          *)
(* (EPERIOD_PRIMITIVE), so it is in M_0(Gamma0(N)). The Sturm bound with     *)
(* k = 0 compares only the coefficient of q^0 (STURM_GAMMA0_EQ,              *)
(* MODULAR_FORM_0_CONST), so cprim f is constant and f, its derivative, is   *)
(* 0.                                                                        *)
(* ========================================================================= *)

needs "FLT/mf_periods.ml";;
let mf_perinj_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* A weight-2 cusp form has a bounded primitive at every cusp.               *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_QNOME = prove
 (`!h z. ((\w. nome h w) has_complex_derivative
          (Cx(&2) * Cx pi * ii / Cx h * nome h z)) (at z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nome] THEN COMPLEX_DIFF_TAC THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let QFUNCTION_VANISHING_0 = prove
 (`!h g f. &0 < h /\ g holomorphic_on ball(Cx(&0),&1) /\
           (!z. z IN upper_halfplane ==> g(nome h z) = f z) /\
               (f --> Cx(&0)) at_im_posinfinity
           ==> g(Cx(&0)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(g:complex->complex) continuous at (Cx(&0))` MP_TAC THENL
   [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `ball(Cx(&0),&1)` THEN
    ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL; REAL_LT_01];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(g:complex->complex)(Cx(&0)) = Cx(&0)` THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e = norm((g:complex->complex)(Cx(&0))) / &2` THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN
    UNDISCH_TAC `~((g:complex->complex)(Cx(&0)) = Cx(&0))` THEN
    REWRITE_TAC[GSYM COMPLEX_NORM_NZ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `(f --> Cx(&0)) at_im_posinfinity` THEN
  REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c1:real`) THEN
  MP_TAC(SPECL [`h:real`; `d:real`] QNOME_SMALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `z = ii * Cx(abs c1 + abs c2 + &1)` THEN
  SUBGOAL_THEN `Im z = abs c1 + abs c2 + &1` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[IM_MUL_II; RE_CX]; ALL_TAC] THEN
  SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `norm(nome h z) < d /\ norm((f:complex->complex) z) <= e`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `dist((g:complex->complex)(nome h z),g(Cx(&0))) < e`
  MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; DIST_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:complex->complex)(nome h z) = f z` SUBST1_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `norm((f:complex->complex) z) <= e` THEN
  UNDISCH_TAC `norm((g:complex->complex)(Cx(&0))) / &2 = e` THEN
  CONV_TAC NORM_ARITH);;

let CUSP_QPRIMITIVE = prove
 (`!h f. &0 < h /\ f holomorphic_on upper_halfplane /\
         (!z. z IN upper_halfplane ==> f(z + Cx h) = f z) /\
             (f --> Cx(&0)) at_im_posinfinity
         ==> ?p.
             (!z. z IN upper_halfplane
              ==> (p has_complex_derivative f z) (at z)) /\
                 ?B. !z. &1 <= Im z ==> norm(p z) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `f:complex->complex`]
         QEXPANSION_FUNCTION_EXISTS) THEN
  ASM_SIMP_TAC[VANISHING_IMP_BOUNDED_AT_INFINITY] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(g:complex->complex)(Cx(&0)) = Cx(&0)` ASSUME_TAC THENL
   [MATCH_MP_TAC QFUNCTION_VANISHING_0 THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `f:complex->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `k = \t. if t = Cx(&0) then complex_derivative g (Cx(&0))
            else ((g:complex->complex) t - g(Cx(&0))) / (t - Cx(&0))` THEN
  SUBGOAL_THEN `(k:complex->complex) holomorphic_on ball(Cx(&0),&1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN MATCH_MP_TAC POLE_LEMMA THEN
    ASM_SIMP_TAC[INTERIOR_OPEN; OPEN_BALL; CENTRE_IN_BALL; REAL_LT_01];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:complex->complex`; `ball(Cx(&0),&1)`;
                 `{}:complex->bool`] HOLOMORPHIC_CONVEX_PRIMITIVE) THEN
  ASM_SIMP_TAC[CONVEX_BALL; FINITE_EMPTY; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
               INTERIOR_OPEN; OPEN_BALL; DIFF_EMPTY] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_BALL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `r:complex->complex`) THEN
  SUBGOAL_THEN
   `!t. t IN ball(Cx(&0),&1) ==> (r has_complex_derivative k t) (at t)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[HAS_COMPLEX_DERIVATIVE_WITHIN_OPEN; OPEN_BALL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx h = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `\z. Cx h / (Cx(&2) * Cx pi * ii) * r(nome h z)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:complex->complex) z =
      Cx h / (Cx(&2) * Cx pi * ii) *
      (k(nome h z) * (Cx(&2) * Cx pi * ii / Cx h * nome h z))`
    SUBST1_TAC THENL
     [EXPAND_TAC "k" THEN REWRITE_TAC[NOME_NZ] THEN
      SUBGOAL_THEN `(g:complex->complex)(nome h z) = f z` SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
      MP_TAC(SPECL [`h:real`; `z:complex`] NOME_NZ) THEN
      MP_TAC II_NZ THEN MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN
      UNDISCH_TAC `~(Cx h = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
    SUBGOAL_THEN
     `(\z. (r:complex->complex)(nome h z)) = r o (\z. nome h z)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_QNOME] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[QNOME_IN_BALL];
    ALL_TAC] THEN
  ABBREV_TAC `rho = exp(--(&2 * pi / h))` THEN
  SUBGOAL_THEN `&0 < rho /\ rho < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LT; REAL_NEG_LT0] THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; PI_POS; REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `bounded(IMAGE (r:complex->complex) (cball(Cx(&0),rho)))`
  MP_TAC THENL
   [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN
    MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN REWRITE_TAC[COMPACT_CBALL] THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT THEN
    EXISTS_TAC `(k:complex->complex) t` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `t IN cball(Cx(&0),rho)` THEN
    REWRITE_TAC[IN_CBALL; IN_BALL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `norm(Cx h / (Cx(&2) * Cx pi * ii)) * B` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[IN_CBALL; GSYM COMPLEX_VEC_0; DIST_0; NORM_NOME] THEN
  EXPAND_TAC "rho" THEN REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
  SUBGOAL_THEN `&2 * pi * Im z / h = (&2 * pi / h) * Im z` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LT_IMP_LE THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; PI_POS; REAL_OF_NUM_LT; ARITH]);;

let CPRIM_SLASH_BOUNDED = prove
 (`!N f A. ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) f /\
  A IN group_carrier modular_group
           ==> bounded_at_infinity (\z. cprim f (fractional_linear A z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `cusp_form 2 (congruence_subgroup_0 N) f`) THEN
  REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; COMPLEX_MUL_LID] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (A:mat2) = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&N`; `modular_slash (&2) A f`] CUSP_QPRIMITIVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ];
      MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_REWRITE_TAC[INT_LT_01];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_MULT_SLASH_PERIODIC THEN
      EXISTS_TAC `\A:mat2. Cx(&1)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CUSP_FORM_MULT_IMP_MODULAR_FORM_MULT THEN
      ASM_REWRITE_TAC[GSYM CUSP_FORM_ALT];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `B:real`))) THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> ((\z. cprim f (fractional_linear A z)) has_complex_derivative
             modular_slash (&2) A f z) (at z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(automorphy_factor A z = Cx(&0)) /\
        fractional_linear A z IN upper_halfplane`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC JFAC_NONZERO_UHP; MATCH_MP_TAC
        FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE] THEN
      ASM_REWRITE_TAC[INT_LT_01];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_slash (&2) A f z =
      f(fractional_linear A z) *
          (Cx(real_of_int(ring_matrix_det integer_ring A)) /
           automorphy_factor A z pow 2)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[SLASH_APPLY; int_of_num_th] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `(\z. cprim f (fractional_linear A z)) =
        cprim f o fractional_linear A`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CPRIM_AT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL
         [`modular_slash (&2) A f`; `\z. cprim f (fractional_linear A z)`;
                `p:complex->complex`] UHP_PRIMITIVE_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
  MAP_EVERY EXISTS_TAC [`B + norm(c:complex)`; `&1`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `cprim f (fractional_linear A z) = p z + c` SUBST1_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH `norm(x) <= B ==> norm(x + c) <= B + norm(c)`) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Injectivity of the period map (Eichler-Shimura, holomorphic half).        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_0_CONST = prove
 (`!G c. modular_form 0 G (\z. c)`,
  (* FLT/mf_structure.ml *)
  ACCEPT_TAC MODULAR_FORM_CONST);;

let EPERIOD_INJECTIVE = prove
 (`!N f. ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) f /\
         (!A. A IN congruence_subgroup_0 N ==> eperiod f A = Cx(&0))
         ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `cusp_form 2 (congruence_subgroup_0 N) f`) THEN
  REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; COMPLEX_MUL_LID] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `modular_form 0 (congruence_subgroup_0 N) (cprim f)` ASSUME_TAC
  THENL
   [REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[holomorphic_on] THEN X_GEN_TAC `z:complex` THEN
      DISCH_TAC THEN EXISTS_TAC `(f:complex->complex) z` THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC CPRIM_AT THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
      REWRITE_TAC[SLASH_APPLY; complex_pow; COMPLEX_INV_1;
                  COMPLEX_MUL_LID] THEN
      MP_TAC(SPECL [`f:complex->complex`; `cprim f`; `A:mat2`; `z:complex`]
             EPERIOD_PRIMITIVE) THEN
      SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
       [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN MATCH_MP_TAC CPRIM THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING];
      X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `modular_slash (&0) A (cprim f) =
          \z. cprim f (fractional_linear A z)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; SLASH_APPLY; complex_pow; COMPLEX_INV_1;
                    COMPLEX_MUL_LID];
        MATCH_MP_TAC CPRIM_SLASH_BOUNDED THEN EXISTS_TAC `N:num` THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `0`; `cprim f`;
                `\z:complex. qcoefficient (&1) (cprim f) 0`] STURM_GAMMA0_EQ)
                THEN
  ASM_REWRITE_TAC[MODULAR_FORM_0_CONST; MULT_CLAUSES; LE; MULT_EQ_0;
                  ARITH_EQ] THEN
  ANTS_TAC THENL
   [SIMP_TAC[QCOEFF_CONST; REAL_LT_01]; DISCH_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
  MAP_EVERY EXISTS_TAC [`cprim f`; `z:complex`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CPRIM_AT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC
  [`\z:complex. qcoefficient (&1) (cprim f) 0`; `upper_halfplane`] THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; HAS_COMPLEX_DERIVATIVE_CONST]);;
the_interface := mf_perinj_saved_interface;;
