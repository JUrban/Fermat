(* ======================================================================= *)
(* Period maps of weight-2 cusp forms for any subgroup G of SL2(Z): the    *)
(* period hom eperiod f of a cusp form f of weight 2 for G is a parabolic  *)
(* hom of G (it vanishes on the parabolic elements of G), and the segment  *)
(* period integral of f from ii to A(ii), A in G, is F(A(ii)) - F(ii) for  *)
(* any primitive F of f on the upper half plane (also for Gamma0(N)).      *)
(* ======================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

needs "FLT/mf_esinj.ml";;

(* For any subgroup G, the period hom of a cusp form of weight 2           *)
(* vanishes on the parabolic elements (local: the trace-2 case).           *)
let PERIOD_MAP_OF_IN_PARABOLIC_HOMS =
  let trace2 = prove
   (`!f A. f holomorphic_on upper_halfplane /\
           (!g. g IN group_carrier modular_group
            ==> ((modular_slash (&2) g f) --> Cx(&0)) at_im_posinfinity) /\
           A IN group_carrier modular_group /\
               (!w. w IN upper_halfplane ==> modular_slash (&2) A f w = f w) /\
           A$1$1 + A$2$2 = &2
           ==> eperiod f A = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `A:mat2` SL2Z_TRACE2_CONJ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:mat2` (X_CHOOSE_THEN `m:int`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
    SUBGOAL_THEN
     `!w. w IN upper_halfplane
          ==> cprim f (fractional_linear g (w + Cx(real_of_int m))) -
              cprim f (fractional_linear g w) =
              eperiod f
                  (ring_matrix_mul integer_ring
                   (ring_matrix_mul integer_ring g
                    (ring_mat2 (&1) m (&0) (&1):mat2)) (mat2_adj g))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`f:complex->complex`; `cprim f`;
                     `ring_matrix_mul integer_ring
                         (ring_matrix_mul integer_ring g
                          (ring_mat2 (&1) m (&0) (&1):mat2)) (mat2_adj g)`;
                     `fractional_linear g w`] EPERIOD_PRIMITIVE) THEN
      ASM_SIMP_TAC[CPRIM; FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS]
      THEN
      DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN
      SUBGOAL_THEN `mat2_adj g IN group_carrier modular_group /\
          (ring_mat2 (&1) m (&0) (&1):mat2) IN group_carrier modular_group`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[MAT2_ADJ_IN_SL2Z; MODULAR_GROUP_TRANSLATION]; ALL_TAC]
       THEN
      ASM_SIMP_TAC[GSYM MOEBIUS_SL2Z_MUL] THEN
      REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
      ASM_SIMP_TAC[MAT2_MUL_ADJ_LEFT; SL2Z_DET; INTEGER_MATRIX_MUL_RID] THEN
      ASM_SIMP_TAC[MOEBIUS_SL2Z_MUL; FRACTIONAL_LINEAR_TRANSLATION];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (g:mat2) = &1` ASSUME_TAC THENL
     [UNDISCH_TAC `(g:mat2) IN group_carrier modular_group` THEN
      REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> ((\z. cprim f (fractional_linear g z)) has_complex_derivative
               modular_slash (&2) g f z) (at z)`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(automorphy_factor g z = Cx(&0)) /\
          fractional_linear g z IN upper_halfplane`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC JFAC_NONZERO_UHP; MATCH_MP_TAC
          FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE] THEN
        ASM_REWRITE_TAC[INT_LT_01];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `modular_slash (&2) g f z =
        f(fractional_linear g z) *
            (Cx(real_of_int(ring_matrix_det integer_ring g)) /
             automorphy_factor g z pow 2)`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[SLASH_APPLY; int_of_num_th] THEN CONV_TAC COMPLEX_FIELD;
        ALL_TAC] THEN
      SUBGOAL_THEN `(\z. cprim f (fractional_linear g z)) =
          cprim f o fractional_linear g`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC CPRIM_AT THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ABBREV_TAC
     `e =
         eperiod f
             (ring_matrix_mul integer_ring
              (ring_matrix_mul integer_ring g
               (ring_mat2 (&1) m (&0) (&1):mat2))
                  (mat2_adj g))` THEN
    ABBREV_TAC `K = norm(Cx(real_of_int m))` THEN
    SUBGOAL_THEN `&0 <= K:real` ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `!d. &0 < d ==> norm(e:complex) <= d` ASSUME_TAC THENL
     [X_GEN_TAC `d:real` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP
                  (ASSUME `(g:mat2) IN group_carrier modular_group`)) THEN
      REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY] THEN
      DISCH_THEN(MP_TAC o SPEC `d / (K + &1)`) THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 <= K:real ==> &0 < K + &1`] THEN
      DISCH_THEN(X_CHOOSE_TAC `c:real`) THEN
      ABBREV_TAC `b = abs(c:real) + &1` THEN
      SUBGOAL_THEN `ii * Cx b IN upper_halfplane` ASSUME_TAC THENL
       [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX] THEN
        EXPAND_TAC "b" THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `norm(e:complex) <= d / (K + &1) * K` MP_TAC THENL
       [MP_TAC(ISPECL
               [`\z. cprim f (fractional_linear g z)`; `modular_slash (&2) g
                f`;
                       `{z:complex | z$2 >= b}`; `d / (K + &1)`]
          COMPLEX_DIFFERENTIABLE_BOUND) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL
           [REWRITE_TAC[CONVEX_HALFSPACE_COMPONENT_GE]; ALL_TAC] THEN
          REWRITE_TAC[IN_ELIM_THM; GSYM IM_DEF] THEN
          X_GEN_TAC `x:complex` THEN DISCH_TAC THEN CONJ_TAC THENL
           [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
            FIRST_X_ASSUM MATCH_MP_TAC THEN
            REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
            EXPAND_TAC "b" THEN ASM_REAL_ARITH_TAC;
            FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "b" THEN
            ASM_REAL_ARITH_TAC];
          ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPECL
          [`ii * Cx b + Cx(real_of_int m)`; `ii * Cx b`]) THEN
        REWRITE_TAC[BETA_THM; IN_ELIM_THM; GSYM IM_DEF; IM_ADD; IM_CX;
                    IM_MUL_II; RE_CX] THEN
        ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[COMPLEX_RING `(a + b) - a:complex = b`];
        ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `(y:real) <= d ==> x <= y ==> x <= d`) THEN
      SUBGOAL_THEN `d / (K + &1) * K = (d * K) / (K + &1)` SUBST1_TAC THENL
       [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ;
                   REAL_ARITH `&0 <= K:real ==> &0 < K + &1`] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `norm(e:complex) / &2`) THEN
    REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
    MP_TAC(ISPEC `e:complex` NORM_POS_LE) THEN REAL_ARITH_TAC) in
  prove
   (`!(G:mat2->bool) (f:complex->complex).
          G subgroup_of modular_group /\ cusp_form 2 G f
          ==> sl2z_parabolic_hom G (eperiod f)`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; COMPLEX_MUL_LID] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(G:mat2->bool) SUBSET
        group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_SL2Z]; ALL_TAC] THEN
    REWRITE_TAC[sl2z_parabolic_hom; sl2z_parabolic] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC EPERIOD_MUL THEN
      ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    X_GEN_TAC `A:mat2` THEN STRIP_TAC THENL
     [MATCH_MP_TAC trace2 THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `eperiod f A = eperiod f (mat2_neg A)` SUBST1_TAC THENL
     [REWRITE_TAC[eperiod; MOEBIUS_NEG]; ALL_TAC] THEN
    MATCH_MP_TAC trace2 THEN
    ASM_REWRITE_TAC[MAT2_NEG_IN_SL2Z; SLASH_NEG] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
      UNDISCH_TAC `(A:mat2)$1$1 + A$2$2 = -- &2` THEN
      SPEC_TAC(`A:mat2`,`A:mat2`) THEN
      REWRITE_TAC[FORALL_MAT2; mat2_neg; RING_MAT2_COMPONENT] THEN
      INT_ARITH_TAC]);;
