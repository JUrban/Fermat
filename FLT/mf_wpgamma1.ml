(* ========================================================================= *)
(* The Weierstrass p-function at the M-torsion point t / M of the lattice Z  *)
(* z + Z (M nonzero, t read mod M), times 12 / (2 pi i)^2, is a weight 2     *)
(* modular form W t for Gamma1(M); its slash by A in Gamma0(M) is W (t d), d *)
(* the lower right entry of A; and for t nonzero mod M its width 1           *)
(* q-coefficient n is 1 + 12 u / (1 - u)^2 at n = 0 (u = zeta^t, zeta =      *)
(* exp(2 pi i / M)) and 12 (sum over d | n of d (zeta^(t d) + zeta^(-t d)) - *)
(* 2 sum over d | n of d) otherwise.                                         *)
(*                                                                           *)
(* The theorem is                                                            *)
(* EXISTS_GAMMA1_TWO_EQ_WEIERSTRASSP_AND_SLASH_AND_QEXPANSION_COEFF (t is a  *)
(* num read mod M: t d is t * num_of_int(A$2$2 rem &M), and W depends on t   *)
(* MOD M only; the slash identity is pointwise on the upper half plane).     *)
(*                                                                           *)
(* The helpers WG_ are local lets of the theorem. Route: W t z = 12 (2 pi    *)
(* i)^-2 wp z (s / M) with s = t MOD M.                                      *)
(* WEIERSTRASSP_TORSION_MODULAR_SLASH_LIMIT at r = 0 gives the Gamma(M) form *)
(* and the slash formula, where M | c kills the first coordinate (WG_INT,    *)
(* WG_SLASH), and d == 1 (mod M) on Gamma1(M) gives the invariance (WG_MF).  *)
(* WP_TORSION_QN_EXPANSION gives the width M coefficients 12 wptors_coeff M  *)
(* 0 s (WG_QM), QCOEFF_WIDTH_PERIODIC the width 1 coefficients 12            *)
(* wptors_coeff M 0 s (M n) (WG_Q1), and the Lambert fibres {(a, d) | a d =  *)
(* n} are the divisors of n (WG_FIB, WG_COEFF).                              *)
(* ========================================================================= *)

needs "FLT/mf_wptorsmod.ml";;

let EXISTS_GAMMA1_TWO_EQ_WEIERSTRASSP_AND_SLASH_AND_QEXPANSION_COEFF =
  let WG_INT = prove
   (`!(M:num) (s:num) (d:int).
       ~(M = 0)
       ==> num_of_int((&s * d) rem &M) = (s * num_of_int(d rem &M)) MOD M`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(&M:int = &0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `&0:int <= d rem &M /\ &0:int <= (&s * d) rem &M`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[INT_REM_POS]; ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; GSYM INT_OF_NUM_REM;
                 GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN REFL_TAC) in
  let WG_SLASH = prove
   (`!(M:num) (t:num) (A:mat2) (z:complex).
       ~(M = 0) /\ A IN congruence_subgroup_0 M /\ z IN upper_halfplane
       ==> modular_slash (&2) A (\z. wp z (Cx(&(t MOD M)) / Cx(&M))) z =
           wp z (Cx(&((t * num_of_int(A$2$2 rem &M)) MOD M)) / Cx(&M))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `A IN group_carrier modular_group /\
        (&M:int) divides A$2$1` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `A IN congruence_subgroup_0 M` THEN
      SIMP_TAC[CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM];
       ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `0:num`; `t MOD M`]
      WEIERSTRASSP_TORSION_MODULAR_SLASH_LIMIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`A:mat2`; `z:complex`] o
               CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; INT_MUL_LZERO;
                    INT_ADD_LID] THEN
    SUBGOAL_THEN `(&(t MOD M) * (A:mat2)$2$1) rem &M = &0` SUBST1_TAC THENL
     [REWRITE_TAC[INT_REM_EQ_0] THEN MATCH_MP_TAC INT_DIVIDES_LMUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[WG_INT; NUM_OF_INT_OF_NUM; COMPLEX_MUL_LZERO;
                 COMPLEX_ADD_LID] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[MOD_MULT_LMOD]) in
  let WG_MF = prove
   (`!(M:num) (t:num).
       ~(M = 0)
       ==> modular_form 2 (congruence_subgroup_1 M)
           (\z. wp z (Cx(&(t MOD M)) / Cx(&M)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `0:num`; `t MOD M`]
      WEIERSTRASSP_TORSION_MODULAR_SLASH_LIMIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; MODULAR_FORM_ALT;
                modular_form_mult] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `A IN congruence_subgroup_0 M` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA1_SUBSET_GAMMA0; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[WG_SLASH] THEN
    SUBGOAL_THEN `(t * num_of_int((A:mat2)$2$2 rem &M)) MOD M = t MOD M`
     (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `(A:mat2)$2$2 rem &M = &1 rem &M` SUBST1_TAC THENL
     [REWRITE_TAC[INT_REM_EQ] THEN
      UNDISCH_TAC `A IN congruence_subgroup_1 M` THEN
      SIMP_TAC[CONGRUENCE_SUBGROUP_1_ALT; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN
    ASM_SIMP_TAC[MOD_MULT_RMOD; MULT_CLAUSES]) in
  let WG_QM = prove
   (`!(M:num) (t:num).
       ~(M = 0) /\ ~(t MOD M = 0)
       ==> qcoefficient (&M)
             (\z. Cx(&12) * inv((Cx(&2) * Cx pi * ii) pow 2) *
                  wp z (Cx(&(t MOD M)) / Cx(&M))) =
           (\m. Cx(&12) * wptors_coeff M 0 (t MOD M) m)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`M:num`; `0:num`; `t MOD M`; `z:complex`]
      WP_TORSION_QN_EXPANSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `Cx(&12)` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING) in
  let WG_Q1 = prove
   (`!(M:num) (t:num) (n:num).
       ~(M = 0) /\ ~(t MOD M = 0)
       ==> qcoefficient (&1)
             (\z. Cx(&12) * inv((Cx(&2) * Cx pi * ii) pow 2) *
                  wp z (Cx(&(t MOD M)) / Cx(&M))) n =
           Cx(&12) * wptors_coeff M 0 (t MOD M) (M * n)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `f = \z. Cx(&12) * inv((Cx(&2) * Cx pi * ii) pow 2) *
                        wp z (Cx(&(t MOD M)) / Cx(&M))` THEN
    SUBGOAL_THEN `modular_form 2 (congruence_subgroup_1 M) f` ASSUME_TAC THENL
     [EXPAND_TAC "f" THEN
      MP_TAC(SPECL [`2:num`; `congruence_subgroup_1 M`;
                    `Cx(&12) * inv((Cx(&2) * Cx pi * ii) pow 2)`;
                    `\z. wp z (Cx(&(t MOD M)) / Cx(&M))`]
             MODULAR_FORM_CMUL) THEN
      SIMP_TAC[WG_MF; ASSUME `~((M:num) = 0)`; COMPLEX_MUL_ASSOC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:complex->complex`; `M:num`; `(M:num) * (n:num)`]
      QCOEFF_WIDTH_PERIODIC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `modular_form 2 (congruence_subgroup_1 M) f` THEN
        SIMP_TAC[MODULAR_FORM_ALT; modular_form_mult];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        MP_TAC(SPECL [`2:num`; `&1:int`; `f:complex->complex`; `z:complex`]
          SLASH_TPOW) THEN
        REWRITE_TAC[int_of_num_th] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        UNDISCH_TAC `modular_form 2 (congruence_subgroup_1 M) f` THEN
        REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN
        DISCH_THEN(MP_TAC o SPECL
                   [`(ring_mat2 (&1) (&1) (&0) (&1):mat2)`; `z:complex`] o
                   CONJUNCT1 o CONJUNCT2) THEN
        ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION; COMPLEX_MUL_LID];
        MATCH_MP_TAC MODULAR_FORM_MULT_BOUNDED THEN
        MAP_EVERY EXISTS_TAC
        [`2:num`; `congruence_subgroup_1 M`; `\A:mat2. Cx(&1)`] THEN
        ASM_REWRITE_TAC[GSYM MODULAR_FORM_ALT]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(M:num) divides M * n /\ (M * n) DIV M = n`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN EXPAND_TAC "f" THEN
    ASM_SIMP_TAC[WG_QM]) in
  let WG_FIB = prove
   (`!(n:num) (g:num->complex).
       ~(n = 0)
       ==> vsum {x:num#num | x IN from 1 CROSS from 1 /\ FST x * SND x = n}
                (\x. g(SND x)) =
           vsum {d | d divides n} g`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM LAMBERT_FIBRE_IMAGE] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_LAMBERT_FIBRE] THEN MESON_TAC[LAMBERT_FIBRE_INJ];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]) in
  let WG_COEFF = prove
   (`!(M:num) (s:num) (n:num).
       ~(M = 0)
       ==> Cx(&12) * wptors_coeff M 0 s (M * n) =
           (if n = 0
            then Cx(&1) + Cx(&12) * cexp(Cx(&2) * Cx pi * ii / Cx(&M)) pow s /
                 (Cx(&1) - cexp(Cx(&2) * Cx pi * ii / Cx(&M)) pow s) pow 2
            else Cx(&12) *
                 (vsum {d | d divides n}
                    (\d. Cx(&d) *
                         (cexp(Cx(&2) * Cx pi * ii / Cx(&M)) pow (s * d) +
                          inv(cexp(Cx(&2) * Cx pi * ii / Cx(&M))) pow
                          (s * d))) -
                  Cx(&2) * vsum {d | d divides n} (\d. Cx(&d))))`,
    let FIB g = BETA_RULE(SPECL [`n:num`; g] WG_FIB) in
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[wptors_coeff; wptors_lambert; ADD_CLAUSES; SUB_0;
                GSYM MULT_ASSOC] THEN
    ASM_REWRITE_TAC[EQ_MULT_LCANCEL; MULT_EQ_0] THEN
    ASM_CASES_TAC `(n:num) = 0` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `{x:num#num | x IN from 1 CROSS from 1 /\ FST x * SND x = 0} = {}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; NOT_IN_EMPTY;
                    IN_CROSS; IN_FROM; MULT_EQ_0] THEN ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0] THEN
      SPEC_TAC(`cexp(Cx(&2) * Cx pi * ii / Cx(&M)) pow s`, `u:complex`) THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[FIB `\d. Cx(&d) *
                         cexp(Cx(&2) * Cx pi * ii / Cx(&M)) pow (s * d)`;
       FIB `\d. Cx(&d) * inv(cexp(Cx(&2) * Cx pi * ii / Cx(&M))) pow (s * d)`;
       FIB `\d. Cx(&d)`] THEN
    ASM_SIMP_TAC[COMPLEX_ADD_LDISTRIB; VSUM_ADD; FINITE_DIVISORS] THEN
    MATCH_MP_TAC(COMPLEX_RING
     `a:complex = a' /\ b:complex = b'
      ==> Cx(&12) * Cx(&0) + Cx(&12) * Cx(&0) + Cx(&12) * a +
          Cx(&12) * (b - Cx(&2) * c) =
          Cx(&12) * ((a' + b') - Cx(&2) * c)`) THEN
    CONJ_TAC THEN REFL_TAC) in
  prove
   (`!M:num.
       ~(M = 0)
       ==> ?W:num->complex->complex.
             (!(t:num) (z:complex).
                z IN upper_halfplane
                ==> W t z =
                    Cx(&12) * inv((Cx(&2) * Cx pi * ii) pow 2) *
                    wp z (Cx(&(t MOD M)) / Cx(&M))) /\
             (!t:num. modular_form 2 (congruence_subgroup_1 M) (W t)) /\
             (!(t:num) (A:mat2) (z:complex).
                A IN congruence_subgroup_0 M /\ z IN upper_halfplane
                ==> modular_slash (&2) A (W t) z =
                     W (t * num_of_int(A$2$2 rem &M)) z) /\
             (!(t:num) (n:num).
                ~(t MOD M = 0)
                ==> qcoefficient (&1) (W t) n =
                    (if n = 0
                     then Cx(&1) +
                          Cx(&12) *
                          cexp(Cx(&2) * Cx pi * ii / Cx(&M)) pow (t MOD M) /
                          (Cx(&1) -
                           cexp(Cx(&2) * Cx pi * ii / Cx(&M)) pow (t MOD M))
                          pow 2
                     else Cx(&12) *
                          (vsum {d | d divides n}
                             (\d. Cx(&d) *
                                  (cexp(Cx(&2) * Cx pi * ii / Cx(&M))
                                   pow ((t MOD M) * d) +
                                   inv(cexp(Cx(&2) * Cx pi * ii / Cx(&M)))
                                   pow ((t MOD M) * d))) -
                           Cx(&2) * vsum {d | d divides n} (\d. Cx(&d)))))`,
    REPEAT STRIP_TAC THEN
    EXISTS_TAC `\(t:num) (z:complex).
                  Cx(&12) * inv((Cx(&2) * Cx pi * ii) pow 2) *
                  wp z (Cx(&(t MOD M)) / Cx(&M))` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `t:num` THEN
      MP_TAC(SPECL [`2:num`; `congruence_subgroup_1 M`;
                    `Cx(&12) * inv((Cx(&2) * Cx pi * ii) pow 2)`;
                    `\z. wp z (Cx(&(t MOD M)) / Cx(&M))`]
             MODULAR_FORM_CMUL) THEN
      SIMP_TAC[WG_MF; ASSUME `~((M:num) = 0)`; COMPLEX_MUL_ASSOC];
      REPEAT STRIP_TAC THEN REWRITE_TAC[SLASH_CMUL] THEN ASM_SIMP_TAC[WG_SLASH];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[WG_Q1; WG_COEFF]]);;
