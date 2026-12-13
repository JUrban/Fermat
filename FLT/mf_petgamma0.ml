(* ========================================================================= *)
(* The Petersson product of cusp forms for Gamma0(N): additivity in the      *)
(* second argument and definiteness.                                         *)
(*                                                                           *)
(* pet k u v z = u z * cnj(v z) * Cx(Im z pow k) is linear in its first      *)
(* argument, and petersson0 N k f g (mf_petlevel.ml) is the sum of           *)
(* petersson_product (&k) (modular_slash (&k) (g0rep N C) f) (modular_slash  *)
(* (&k) (g0rep N C) g) over the right cosets C of Gamma0(N) in SL2(Z), where *)
(* petersson_product (&k) u v is the integral over                           *)
(* modular_fundamental_domain of pet k u v z / Cx(Im z pow 2).               *)
(*                                                                           *)
(* The conjugate symmetry is PETERSSON0_CNJ (mf_petlevel.ml) and the scaling *)
(* is PETERSSON0_RSCALE (mf_almo.ml). This file adds PETERSSON0_ADD_RIGHT    *)
(* (petersson0 N k f is additive in its second argument) and                 *)
(* PETERSSON0_SELF_EQ_0_EQ (petersson0 N k f f = Cx(&0) exactly when f       *)
(* vanishes on the upper half-plane). The weight k is a num. No priority     *)
(* wrapper is needed, since every term here is typed by its constants.       *)
(*                                                                           *)
(* petersson_on, for a subgroup G of SL2(Z) of finite index (G subgroup_of   *)
(* modular_group /\ FINITE (group_cosets modular_group G), mf_arith.ml): the *)
(* sum over the right cosets C of G in SL2(Z) of petersson_product (&k)      *)
(* (modular_slash (&k) (sl2z_coset_rep G C) f) (modular_slash (&k)           *)
(* (sl2z_coset_rep G C) g); petersson_on (congruence_subgroup_0 N) is        *)
(* petersson0 N (PETERSSON_ON_GAMMA0). Theorems: PETERSSON_ON_ADD_SMUL_CNJ   *)
(* and PETERSSON_ON_SELF_POS_EQ_0.                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 9 theorems of this file are kept.    *)

needs "FLT/mf_newform_transport.ml";;
needs "FLT/mf_gamma02.ml";;
needs "FLT/mf_arith.ml";;

(* ------------------------------------------------------------------------- *)
(* The Petersson product for a subgroup of SL2(Z) of finite index.           *)
(* ------------------------------------------------------------------------- *)

let SL2Z_ARITHMETIC_SLASH_PERIODIC = prove
 (`!G k f A.
        (G subgroup_of modular_group /\ FINITE (group_cosets modular_group G))
            /\ modular_form k G f /\ A IN group_carrier modular_group
        ==> ?h. 1 <= h /\
                !z. z IN upper_halfplane
                    ==> modular_slash (&k) A f (z + Cx(&h)) =
                        modular_slash (&k) A f z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(!i j. i < j
            ==>
            ~(right_coset modular_group G
              (ring_matrix_mul integer_ring A
               (ring_mat2 (&1) (&i) (&0) (&1):mat2))
                  =
                  right_coset modular_group G
                      (ring_matrix_mul integer_ring A
                       (ring_mat2 (&1) (&j) (&0) (&1):mat2))))`
  MP_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\i. right_coset modular_group G
      (ring_matrix_mul integer_ring A (ring_mat2 (&1) (&i) (&0) (&1):mat2))`;
      `0..CARD(group_cosets modular_group G)`] CARD_IMAGE_INJ) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      ASM_MESON_TAC[LT_CASES];
      ALL_TAC] THEN
    REWRITE_TAC[CARD_NUMSEG; SUB_0] THEN
    MATCH_MP_TAC(ARITH_RULE `y <= n ==> ~(y = n + 1)`) THEN
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_GROUP_COSETS] THEN
    ASM_MESON_TAC[MODULAR_GROUP_TRANSLATION; MAT2_MUL_IN_SL2Z];
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC))] THEN
  EXISTS_TAC `j - i:num` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `g =
       ring_matrix_mul integer_ring A
           (ring_matrix_mul integer_ring
            (ring_mat2 (&1) (&(j - i)) (&0) (&1):mat2)
            (mat2_adj A))` THEN
  SUBGOAL_THEN `(g:mat2) IN G` ASSUME_TAC THENL
   [MP_TAC(ISPECL
           [`G:mat2->bool`; `ring_matrix_mul integer_ring (A:mat2)
            (ring_mat2 (&1) (&j) (&0) (&1):mat2)`;
                   `ring_matrix_mul integer_ring (A:mat2)
                       (ring_mat2 (&1) (&i) (&0) (&1):mat2)`] SL2Z_COSET_EQ)
                       THEN
    ASM_SIMP_TAC[MODULAR_GROUP_TRANSLATION; MAT2_MUL_IN_SL2Z] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    EXPAND_TAC "g" THEN
    REWRITE_TAC[MAT2_ADJ_MUL; GSYM MAT2_TPOW_NEG; INTEGER_MATRIX_MUL_ASSOC]
    THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE; INT_SUB] THEN
    REWRITE_TAC[MAT2_TPOW_ADD; INTEGER_MATRIX_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_SL2Z; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul integer_ring (A:mat2)
      (ring_mat2 (&1) (&(j - i)) (&0) (&1):mat2) =
          ring_matrix_mul integer_ring g A`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    ASM_SIMP_TAC[MAT2_MUL_ADJ_LEFT; SL2Z_DET; INTEGER_MATRIX_MUL_RID];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
         [`k:num`; `A:mat2`; `(ring_mat2 (&1) (&(j - i)) (&0) (&1):mat2)`;
                 `f:complex->complex`; `z:complex`] SLASH_MUL) THEN
  ASM_SIMP_TAC[SL2Z_DET_POS; MODULAR_GROUP_TRANSLATION; SLASH_TPOW;
               int_of_num_th] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[SLASH_MUL; SL2Z_DET_POS] THEN
  MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[SL2Z_DET_POS] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  UNDISCH_TAC `modular_form k G f` THEN
  REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN
  DISCH_THEN(MP_TAC o SPECL [`g:mat2`; `w:complex`] o CONJUNCT1 o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID]);;

let CUSP_FORM_ARITHMETIC_SLASH_FDOM = prove
 (`!G k f A.
        (G subgroup_of modular_group /\ FINITE (group_cosets modular_group G))
            /\ cusp_form k G f /\ A IN group_carrier modular_group
        ==> ?M. !w. w IN modular_fundamental_domain
            ==> norm(modular_slash (&k) A f w) pow 2 * Im w pow k <= M`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `modular_form k G f` ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC CUSP_FORM_MULT_IMP_MODULAR_FORM_MULT THEN
    ASM_REWRITE_TAC[GSYM CUSP_FORM_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f holomorphic_on upper_halfplane /\
       ((modular_slash (&k) A f) --> Cx(&0)) at_im_posinfinity`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cusp_form k G f` THEN
    REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `k:num`; `f:complex->complex`; `A:mat2`]
    SL2Z_ARITHMETIC_SLASH_PERIODIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `modular_slash (&k) A f holomorphic_on
      upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_SIMP_TAC[SL2Z_DET_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&h:real`; `modular_slash (&k) A f`] QCOEFF) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; VANISHING_IMP_BOUNDED_AT_INFINITY;
                 ARITH_RULE `1 <= h ==> 0 < h`];
    DISCH_TAC] THEN
  MATCH_MP_TAC PETBOUND_QEXP_FDOM THEN
  MAP_EVERY EXISTS_TAC
  [`&h:real`; `qcoefficient (&h) (modular_slash (&k) A f)`] THEN
  MP_TAC(ISPECL
         [`&h:real`; `modular_slash (&k) A f`; `qcoefficient (&h)
          (modular_slash (&k) A f)`]
    QEXPANSION_VANISHING) THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; ARITH_RULE `1 <= h ==> 0 < h`; ETA_AX]);;

let CUSP_FORM_PETERSSON_BOUNDED_ARITHMETIC = prove
 (`!G k f.
        (G subgroup_of modular_group /\ FINITE (group_cosets modular_group G))
            /\ cusp_form k G f
        ==> ?M. !z. z IN upper_halfplane
            ==> norm(f z) pow 2 * Im z pow k <= M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `k:num`; `f:complex->complex`]
    CUSP_FORM_ARITHMETIC_SLASH_FDOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `MA:mat2->real` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN `G subgroup_of modular_group /\
      FINITE(group_cosets modular_group G)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\C. (MA:mat2->real) (sl2z_coset_rep G C)`;
                 `group_cosets modular_group G`] UPPER_BOUND_FINITE_SET_REAL)
                 THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN EXISTS_TAC `M:real` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `z:complex` MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:mat2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `mat2_adj A`] SL2Z_COSET_REP_COSET) THEN
  ASM_SIMP_TAC[MAT2_ADJ_IN_SL2Z] THEN
  ABBREV_TAC `r = sl2z_coset_rep G (right_coset modular_group G
    (mat2_adj A))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `g:mat2` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `fractional_linear A z IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS]; ALL_TAC]
   THEN
  SUBGOAL_THEN `(g:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_SL2Z; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm((f:complex->complex) z) pow 2 * Im z pow k =
    norm(modular_slash (&k) r f (fractional_linear A z)) pow 2 *
        Im(fractional_linear A z) pow k`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:num`; `mat2_adj A`; `f:complex->complex`;
                   `fractional_linear A z`] NORM_SLASH_SL2Z_PET) THEN
    ASM_SIMP_TAC[MAT2_ADJ_IN_SL2Z; MOEBIUS_ADJ_INVERSE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SLASH_MUL; SL2Z_DET_POS] THEN
    MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[SL2Z_DET_POS] THEN
    X_GEN_TAC `v:complex` THEN DISCH_TAC THEN
    UNDISCH_TAC `cusp_form k G f` THEN
    REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult] THEN
    DISCH_THEN(MP_TAC o SPECL [`g:mat2`; `v:complex`] o CONJUNCT1 o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(MA:mat2->real) r` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `r:mat2` o check (fun th ->
      can (find_term ((=) `MA:mat2->real`)) (concl th) &&
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:mat2`)) THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `right_coset modular_group G (mat2_adj A)`)
    THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_GROUP_COSETS] THEN ASM_MESON_TAC[MAT2_ADJ_IN_SL2Z]]);;

let PET_CUSP_INTEGRABLE_FDOM_ARITHMETIC = prove
 (`!G k f g A B.
        (G subgroup_of modular_group /\ FINITE (group_cosets modular_group G))
            /\ cusp_form k G f /\ cusp_form k G g /\
        &0 < ring_matrix_det integer_ring A /\
            &0 < ring_matrix_det integer_ring B
        ==>
        (\z. pet k (modular_slash (&k) A f) (modular_slash (&k) B g) z /
         Cx(Im z pow 2))
            absolutely_integrable_on modular_fundamental_domain`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`G:mat2->bool`; `k:num`; `f:complex->complex`]
    CUSP_FORM_PETERSSON_BOUNDED_ARITHMETIC) THEN
  MP_TAC(SPECL [`G:mat2->bool`; `k:num`; `g:complex->complex`]
    CUSP_FORM_PETERSSON_BOUNDED_ARITHMETIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `Mg:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `Mf:real`) THEN
  MATCH_MP_TAC PET_INTEGRABLE_FDOM THEN
  MAP_EVERY EXISTS_TAC [`Mf:real`; `Mg:real`] THEN
  SUBGOAL_THEN `f holomorphic_on upper_halfplane /\
      g holomorphic_on upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CUSP_FORM_ALT; cusp_form_mult]; ALL_TAC] THEN
  ASM_SIMP_TAC[PETBOUND_SLASH; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
               HOLOMORPHIC_ON_SLASH]);;

let petersson_on = new_definition
 `petersson_on G k f g =
        vsum (group_cosets modular_group G)
             (\C. petersson_product (&k)
              (modular_slash (&k) (sl2z_coset_rep G C) f)
                  (modular_slash (&k) (sl2z_coset_rep G C) g))`;;

let PETERSSON_ON_ADD_SMUL_CNJ = prove
 (`!G k f g h c.
        (G subgroup_of modular_group /\ FINITE (group_cosets modular_group G))
            /\ cusp_form k G f /\ cusp_form k G g /\
        cusp_form k G h
        ==> petersson_on G k (\z. g z + h z) f =
            petersson_on G k g f + petersson_on G k h f /\
            petersson_on G k (\z. c * g z) f = c * petersson_on G k g f /\
            cnj(petersson_on G k f g) = petersson_on G k g f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `G subgroup_of modular_group /\
      FINITE(group_cosets modular_group G)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v C. cusp_form k G u /\ cusp_form k G v /\
       C IN group_cosets modular_group G
            ==> (\z. pet k (modular_slash (&k) (sl2z_coset_rep G C) u)
                           (modular_slash (&k) (sl2z_coset_rep G C) v) z /
                     Cx(Im z pow 2)) absolutely_integrable_on
                         modular_fundamental_domain`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC PET_CUSP_INTEGRABLE_FDOM_ARITHMETIC THEN
    EXISTS_TAC `G:mat2->bool` THEN
    ASM_MESON_TAC[SL2Z_COSET_REP; SL2Z_DET_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b u1 u2.
        cusp_form k G u1 /\ cusp_form k G u2
        ==> petersson_on G k (\z. a * u1 z + b * u2 z) f =
            a * petersson_on G k u1 f + b * petersson_on G k u2 f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[petersson_on; SLASH_LINEAR_FUN] THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `C:mat2->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC PETERSSON_LINEAR_GEN THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`Cx(&1)`; `Cx(&1)`; `g:complex->complex`; `h:complex->complex`]) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID];
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`c:complex`; `Cx(&0)`; `g:complex->complex`; `g:complex->complex`]) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID];
    REWRITE_TAC[petersson_on] THEN ASM_SIMP_TAC[CNJ_VSUM] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `C:mat2->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC PETERSSON_CNJ_GEN THEN ASM_SIMP_TAC[]]);;

let PETERSSON_ON_SELF_POS_EQ_0 = prove
 (`!G k f.
        (G subgroup_of modular_group /\ FINITE (group_cosets modular_group G))
            /\ cusp_form k G f
        ==> &0 <= Re(petersson_on G k f f) /\
            Im(petersson_on G k f f) = &0 /\
            (petersson_on G k f f = Cx(&0)
             <=> !z. z IN upper_halfplane ==> f z = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `G subgroup_of modular_group /\
      FINITE(group_cosets modular_group G)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!C. C IN group_cosets modular_group G
        ==> petersson_product (&k) (modular_slash (&k) (sl2z_coset_rep G C) f)
            (modular_slash (&k) (sl2z_coset_rep G C) f) =
            Cx(Re(petersson_product (&k)
                  (modular_slash (&k) (sl2z_coset_rep G C) f)
                      (modular_slash (&k) (sl2z_coset_rep G C) f))) /\
            &0 <=
                Re(petersson_product (&k)
                   (modular_slash (&k) (sl2z_coset_rep G C) f)
                       (modular_slash (&k) (sl2z_coset_rep G C) f))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC PETERSSON_SELF_GEN THEN
    MATCH_MP_TAC PET_CUSP_INTEGRABLE_FDOM_ARITHMETIC THEN
    EXISTS_TAC `G:mat2->bool` THEN
    ASM_MESON_TAC[SL2Z_COSET_REP; SL2Z_DET_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `petersson_on G k f f =
    Cx(sum (group_cosets modular_group G)
           (\C.
            Re(petersson_product (&k)
               (modular_slash (&k) (sl2z_coset_rep G C) f)
                   (modular_slash (&k) (sl2z_coset_rep G C) f))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[petersson_on; GSYM VSUM_CX] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `C:mat2->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RE_CX; IM_CX; CX_INJ] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    ABBREV_TAC `C0 =
        right_coset modular_group G (ring_matrix_1 integer_ring)` THEN
    SUBGOAL_THEN `(C0:mat2->bool) IN
        group_cosets modular_group G` ASSUME_TAC THENL
     [EXPAND_TAC "C0" THEN REWRITE_TAC[IN_GROUP_COSETS] THEN
      MESON_TAC[MAT2_ID_IN_SL2Z];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `Re(petersson_product (&k) (modular_slash (&k) (sl2z_coset_rep G C0) f)
         (modular_slash (&k) (sl2z_coset_rep G C0) f)) = &0`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`\C.
        Re(petersson_product (&k) (modular_slash (&k) (sl2z_coset_rep G C) f)
           (modular_slash (&k) (sl2z_coset_rep G C) f))`;
        `group_cosets modular_group G`] SUM_POS_EQ_0) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
         ==> modular_slash (&k) (sl2z_coset_rep G C0) f z = f z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPEC `G:mat2->bool` SL2Z_COSET_REP_ID) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `cusp_form k G f` THEN
      REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult] THEN
      DISCH_THEN(MP_TAC o SPECL [`sl2z_coset_rep G C0`; `z:complex`] o
        CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID];
      ALL_TAC] THEN
    MATCH_MP_TAC PETERSSON_SELF_EQ_0_GEN THEN EXISTS_TAC `k:num` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[CUSP_FORM_ALT; cusp_form_mult];
      MP_TAC(ISPECL [`G:mat2->bool`; `k:num`; `f:complex->complex`;
                     `f:complex->complex`; `(ring_matrix_1 integer_ring:mat2)`;
                     `(ring_matrix_1 integer_ring:mat2)`]
        PET_CUSP_INTEGRABLE_FDOM_ARITHMETIC) THEN
      ASM_REWRITE_TAC[SLASH_ID; MAT2_DET_ID; INT_LT_01];
      TRANS_TAC EQ_TRANS
       `petersson_product (&k) (modular_slash (&k) (sl2z_coset_rep G C0) f)
           (modular_slash (&k) (sl2z_coset_rep G C0) f)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC PETERSSON_EQ THEN ASM_SIMP_TAC[];
        FIRST_ASSUM(MP_TAC o CONJUNCT1 o C MATCH_MP
          (ASSUME `(C0:mat2->bool) IN group_cosets modular_group G`)) THEN
        ASM_REWRITE_TAC[]]];
    DISCH_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN
    X_GEN_TAC `C:mat2->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
         ==> modular_slash (&k) (sl2z_coset_rep G C) f z = Cx(&0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[SLASH_APPLY] THEN
      SUBGOAL_THEN `fractional_linear (sl2z_coset_rep G C) z IN
          upper_halfplane`
        (fun th -> ASM_SIMP_TAC[th; COMPLEX_MUL_RZERO]) THEN
      ASM_MESON_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS;
                    SL2Z_COSET_REP];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `Re(petersson_product (&k) (\z. Cx(&0)) (\z. Cx(&0)))`
    THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN MATCH_MP_TAC PETERSSON_EQ THEN ASM_SIMP_TAC[];
      REWRITE_TAC[PETERSSON_PRODUCT_PET; pet; COMPLEX_MUL_LZERO; complex_div]
      THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; INTEGRAL_0] THEN
      REWRITE_TAC[COMPLEX_VEC_0; RE_CX]]]);;
