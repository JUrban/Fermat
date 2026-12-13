(* ========================================================================= *)
(* Rational and integral width-1 q-expansions under the slash action of      *)
(* Gamma0(N). For f in modular_form k (congruence_subgroup_1 N) with         *)
(* rational q-coefficients and A in Gamma0(N), modular_slash (&k) A f has    *)
(* rational q-coefficients; such an f has a nonzero integer multiple with an *)
(* integral q-expansion; and if f has an integral q-expansion, a nonzero     *)
(* integer multiple of modular_slash (&k) A f is again in modular_form k     *)
(* (congruence_subgroup_1 N) with an integral q-expansion. Route: the        *)
(* weights k are split by parity; an even k uses level-one forms with        *)
(* integral q-expansion and constant term 1, an odd k first multiplies by    *)
(* the hexagonal theta series (weight 1, Gamma1(3)); the denominators are    *)
(* bounded by FLT/mf_qbounded.ml. The weight k is a num: negative weights    *)
(* are dropped (there are no such forms here). The helpers RS_ are local     *)
(* lets of the one let below.                                                *)
(* ========================================================================= *)

needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/modcurve_levelfraction.ml";;
needs "FLT/mf_frickeorbit.ml";;
needs "FLT/mf_qcoeffwidth.ml";;
needs "FLT/uhp_monicrel.ml";;
needs "FLT/mf_levelfracstable.ml";;
needs "FLT/mf_cyclorational.ml";;
needs "FLT/localrings.ml";;
needs "FLT/mf_hextheta2.ml";;
needs "FLT/modcurve_x1.ml";;
needs "FLT/mf_levelonesmall.ml";;
needs "FLT/mf_arith.ml";;
needs "FLT/mf_parhoms.ml";;
needs "FLT/mf_qexp_rational.ml";;

(* ------------------------------------------------------------------------- *)
(* The theorems (k : num), in this order:                                    *)
(*   GAMMA0_SLASH_QCOEFF_RATIONAL;                                           *)
(*   GAMMA1_INTEGRAL_QEXP_CMUL_OF_RATIONAL_QCOEFF;                           *)
(*   GAMMA0_SLASH_INTEGRAL_QEXP_CMUL.                                        *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_SLASH_QCOEFF_RATIONAL,
    GAMMA1_INTEGRAL_QEXP_CMUL_OF_RATIONAL_QCOEFF,
    GAMMA0_SLASH_INTEGRAL_QEXP_CMUL =
  let RS_SOLVE = prove
   (`!(K:complex->bool) (p:num->complex) (u:num->complex) (m0:num).
       (!x y. x IN K /\ y IN K ==> x + y IN K /\ x * y IN K /\ x - y IN K) /\
       (!i. i < m0 ==> u i = Cx(&0)) /\ u m0 = Cx(&1) /\ (!i. u i IN K) /\
       (!k. vsum(0..k) (\i. p i * u(k - i)) IN K)
       ==> !n. p n IN K`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
          "c"))))) THEN
    SUBGOAL_THEN
     `!k (F:num->complex). (!i. i <= k ==> F i IN K) ==> vsum(0..k) F IN K`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
      ASM_SMT_TAC[LE_REFL; ARITH_RULE `i <= k ==> i <= SUC k`];
      ALL_TAC] THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "c" (MP_TAC o SPEC `n + m0:num`) THEN
    SUBGOAL_THEN `vsum(0..n + m0) (\i. (p:num->complex) i * u((n + m0) - i)) =
                  vsum(0..n) (\i. p i * u((n + m0) - i))` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`\i. (p:num->complex) i * u((n + m0) - i)`; `0`; `n:num`;
                     `m0:num`] VSUM_ADD_SPLIT) THEN
      REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[VECTOR_ARITH `a + b:complex = a <=> b = vec 0`] THEN
      MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(u:num->complex)((n + m0) - i) = Cx(&0)` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0]];
      ALL_TAC] THEN
    ASM_CASES_TAC `n = 0` THENL
     [ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ADD_CLAUSES; SUB_0; COMPLEX_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\i. (p:num->complex) i * u((n + m0) - i)`; `0`; `n:num`]
           VSUM_CLAUSES_RIGHT) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ARITH_RULE `((n:num) + m0) - n = m0`] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN DISCH_TAC THEN
    SUBGOAL_THEN `vsum(0..n - 1) (\i. (p:num->complex) i * u((n + m0) - i)) IN
        K`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      ASM_MESON_TAC[ARITH_RULE `~((n:num) = 0) /\ i <= n - 1 ==> i < n`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(p:num->complex) n =
      (vsum(0..n - 1) (\i. p i * u((n + m0) - i)) + p n) -
      vsum(0..n - 1) (\i. p i * u((n + m0) - i))` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ASM_MESON_TAC[]]) in
  let RS_QCOEFF_DIV = prove
   (`!(K:complex->bool) (f:complex->complex) (g:complex->complex) (m0:num).
       (!x y. x IN K /\ y IN K ==> x + y IN K /\ x * y IN K /\ x - y IN K) /\
       f holomorphic_on upper_halfplane /\
           (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
       bounded_at_infinity f /\
       g holomorphic_on upper_halfplane /\
           (!z. z IN upper_halfplane ==> g(z + Cx(&1)) = g z) /\
       bounded_at_infinity g /\
       (!i. i < m0 ==> qcoefficient (&1) g i = Cx(&0)) /\
           qcoefficient (&1) g m0 = Cx(&1) /\
       (!i. qcoefficient (&1) g i IN K) /\
           (!k. qcoefficient (&1) (\z. f z * g z) k IN K)
       ==> !n. qcoefficient (&1) f n IN K`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!w:complex->complex.
        w holomorphic_on upper_halfplane /\
            (!z. z IN upper_halfplane ==> w(z + Cx(&1)) = w z) /\
        bounded_at_infinity w
        ==> !z. z IN upper_halfplane
                ==> ((\n. qcoefficient (&1) w n * nome (&1) z pow n) sums w z)
                    (from 0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`&1:real`; `w:complex->complex`] QEXPANSION_EXISTS) THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN
      DISCH_THEN(X_CHOOSE_TAC `a:num->complex`) THEN
      MP_TAC(ISPECL [`&1:real`; `w:complex->complex`; `a:num->complex`]
             QCOEFF_EXPANSION) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[REAL_LT_01] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC RS_SOLVE THEN
    EXISTS_TAC `qcoefficient (&1) (g:complex->complex)` THEN
    EXISTS_TAC `m0:num` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`&1:real`; `f:complex->complex`; `g:complex->complex`;
                   `qcoefficient (&1) (f:complex->complex)`;
                   `qcoefficient (&1) (g:complex->complex)`] QCOEFF_MUL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> X_GEN_TAC `k:num` THEN MP_TAC(AP_THM th `k:num`)) THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]) in
  let RS_SLASH_GAMMA1 = prove
   (`!N k (f:complex->complex) A.
       modular_form k (congruence_subgroup_1 N) f /\
           A IN congruence_subgroup_0 N
       ==> modular_form k (congruence_subgroup_1 N) (modular_slash (&k) A f)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (A:mat2) = &1` ASSUME_TAC THENL
     [ASM_MESON_TAC[SL2Z_DET; GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL
           [`k:num`; `congruence_subgroup_1 N`; `congruence_subgroup_1 N`;
            `A:mat2`;
                   `f:complex->complex`] MODULAR_FORM_SLASH_CONJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z; INT_LT_01] THEN
      X_GEN_TAC `C:mat2` THEN DISCH_TAC THEN
      EXISTS_TAC `ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring A C) (mat2_adj A)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC GAMMA0_MUL_ADJ_GAMMA1 THEN
        SUBGOAL_THEN `(C:mat2) IN congruence_subgroup_0 N` ASSUME_TAC THENL
         [ASM_MESON_TAC[GAMMA1_SUBSET_GAMMA0; SUBSET]; ALL_TAC] THEN
        ASM_SIMP_TAC[GAMMA0_MUL] THEN
        MP_TAC(ISPECL [`N:num`; `A:mat2`; `C:mat2`] MAT2_D_MUL_GAMMA0) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `((C:mat2)$2$2 == &1) (mod &N)` MP_TAC THENL
         [UNDISCH_TAC `(C:mat2) IN congruence_subgroup_1 N` THEN
          SIMP_TAC[CONGRUENCE_SUBGROUP_1_ALT; IN_ELIM_THM];
          ALL_TAC] THEN
        INTEGER_TAC;
        REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
        ASM_SIMP_TAC[MAT2_MUL_ADJ_LEFT; INTEGER_MATRIX_MUL_RID]];
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]]) in
  let RS_WEIGHTS = prove
   (`!k. EVEN k ==> ?m a b. k + 4 * a + 6 * b = 12 * m`,
    GEN_TAC THEN REWRITE_TAC[EVEN_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST1_TAC) THEN
    DISJ_CASES_TAC(SPEC `t:num` EVEN_OR_ODD) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `s:num` SUBST1_TAC o
      REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS]) THENL
     [MAP_EVERY EXISTS_TAC [`2 * s + 1`; `5 * s + 3`; `0`] THEN ARITH_TAC;
      MAP_EVERY EXISTS_TAC [`2 * s + 2`; `5 * s + 4`; `1`] THEN ARITH_TAC]) in
  let RS_G1_FACTS = prove
   (`!N k (f:complex->complex).
       modular_form k (congruence_subgroup_1 N) f
       ==> f holomorphic_on upper_halfplane /\
           (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
           bounded_at_infinity f /\
           (!C z. C IN congruence_subgroup_1 N /\ z IN upper_halfplane
                  ==> f(fractional_linear C z) =
                      automorphy_factor C z pow k * f z)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[MODULAR_FORM_ALT; modular_form_mult];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_TPOW_PERIODIC THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `congruence_subgroup_1 N`] THEN
      ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION];
      ASM_MESON_TAC[MODULAR_FORM_ALT; MODULAR_FORM_MULT_BOUNDED];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:num`; `N:num`; `f:complex->complex`; `C:mat2`;
                     `z:complex`] GAMMA1_INVARIANT) THEN
      ASM_REWRITE_TAC[MODULAR_SLASH_NUM] THEN
      SUBGOAL_THEN `~(automorphy_factor C z pow k = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[COMPLEX_POW_EQ_0; DE_MORGAN_THM] THEN DISJ1_TAC THEN
        MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
        CONJ_TAC THENL
         [ASM_MESON_TAC[SL2Z_DET; GAMMA1_SUBSET_SL2Z; SUBSET;
                        INT_ARITH `~(&1:int = &0)`];
          ASM_MESON_TAC[IN_UPPER_HALFPLANE]];
        CONV_TAC COMPLEX_FIELD]]) in
  let RS_QCOEFF_MUL_IN = prove
   (`!(K:complex->bool) (f:complex->complex) (g:complex->complex).
       (!x y. x IN K /\ y IN K ==> x + y IN K /\ x * y IN K) /\
       f holomorphic_on upper_halfplane /\
           (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
       bounded_at_infinity f /\
       g holomorphic_on upper_halfplane /\
           (!z. z IN upper_halfplane ==> g(z + Cx(&1)) = g z) /\
       bounded_at_infinity g /\
       (!n. qcoefficient (&1) f n IN K) /\ (!n. qcoefficient (&1) g n IN K)
       ==> !n. qcoefficient (&1) (\z. f z * g z) n IN K`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!w:complex->complex.
        w holomorphic_on upper_halfplane /\
            (!z. z IN upper_halfplane ==> w(z + Cx(&1)) = w z) /\
        bounded_at_infinity w
        ==> !z. z IN upper_halfplane
                ==> ((\n. qcoefficient (&1) w n * nome (&1) z pow n) sums w z)
                    (from 0)`
    (LABEL_TAC "sm") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`&1:real`; `w:complex->complex`] QEXPANSION_EXISTS) THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN
      DISCH_THEN(X_CHOOSE_TAC `a:num->complex`) THEN
      MP_TAC(ISPECL [`&1:real`; `w:complex->complex`; `a:num->complex`]
             QCOEFF_EXPANSION) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[REAL_LT_01] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k (F:num->complex). (!i. i <= k ==> F i IN K) ==> vsum(0..k) F IN K`
    (LABEL_TAC "vs") THENL
     [INDUCT_TAC THEN REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
      ASM_SMT_TAC[LE_REFL; ARITH_RULE `i <= k ==> i <= SUC k`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`&1:real`; `f:complex->complex`; `g:complex->complex`;
                   `qcoefficient (&1) (f:complex->complex)`;
                   `qcoefficient (&1) (g:complex->complex)`] QCOEFF_MUL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THEN
      USE_THEN "sm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN
    USE_THEN "vs" MATCH_MP_TAC THEN ASM_SIMP_TAC[]) in
  let RS_KEY = prove
   (`!k m a b (f:complex->complex) E B z.
       12 * m = k + (4 * a + 6 * b) /\
           modular_form (4 * a + 6 * b) (group_carrier modular_group) E /\
       B IN group_carrier modular_group /\ z IN upper_halfplane
       ==>
       ((f(fractional_linear B z) * E(fractional_linear B z)) /
        modular_discriminant(fractional_linear B z) pow m) *
           modular_discriminant z pow m = modular_slash (&k) B f z * E z`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_SLASH_NUM] THEN
    MP_TAC(ISPECL [`4 * a + 6 * b`; `E:complex->complex`; `B:mat2`;
                   `z:complex`] MODULAR_FORM_LEVEL_ONE_TRANSFORM) THEN
    MP_TAC(ISPECL [`B:mat2`; `z:complex`]
           MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    SUBGOAL_THEN `~(automorphy_factor B z = Cx(&0))` ASSUME_TAC THENL
     [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
      ASM_MESON_TAC[SL2Z_DET; IN_UPPER_HALFPLANE; INT_ARITH `~(&1:int = &0)`];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW] THEN
    ASM_REWRITE_TAC[ISPECL [`automorphy_factor B z`; `k:num`; `4 * a + 6 * b`]
                      COMPLEX_POW_ADD] THEN
    SUBGOAL_THEN `~(automorphy_factor B z pow k = Cx(&0)) /\
                  ~(automorphy_factor B z pow (4 * a + 6 * b) = Cx(&0)) /\
                  ~(modular_discriminant z pow m = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; ALL_TAC]
     THEN
    SPEC_TAC(`modular_discriminant z pow m`,`Z:complex`) THEN
    SPEC_TAC(`automorphy_factor B z pow k`,`X:complex`) THEN
    SPEC_TAC(`automorphy_factor B z pow (4 * a + 6 * b)`,`Y:complex`) THEN
    SPEC_TAC(`f(fractional_linear B z):complex`,`U:complex`) THEN
    SPEC_TAC(`E(z:complex):complex`,`V:complex`) THEN
    CONV_TAC COMPLEX_FIELD) in
  let RS_EVEN = prove
   (`!N k (f:complex->complex) A n.
       ~(N = 0) /\ EVEN k /\ modular_form k (congruence_subgroup_1 N) f /\
       (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r) /\
           A IN congruence_subgroup_0 N
       ==> ?r. rational r /\
           qcoefficient (&1) (modular_slash (&k) A f) n = Cx r`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
      STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RS_WEIGHTS) THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `a:num`
      (X_CHOOSE_THEN `b:num` (ASSUME_TAC o MATCH_MP (ARITH_RULE
       `k + 4 * a + 6 * b = 12 * m ==> 12 * m = k + (4 * a + 6 * b)`))))) THEN
    MP_TAC(SPECL [`a:num`; `b:num`] LEVEL_ONE_INTEGRAL_QEXP_CONST_1) THEN
    DISCH_THEN(X_CHOOSE_THEN `E:complex->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!x y. x IN {Cx r | rational r} /\ y IN {Cx r | rational r}
         ==> x + y IN {Cx r | rational r} /\ x * y IN {Cx r | rational r} /\
             x - y IN {Cx r | rational r}` (LABEL_TAC "rk") THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[GSYM CX_ADD; GSYM CX_MUL; GSYM CX_SUB; CX_INJ] THEN
      ASM_SMT_TAC[RATIONAL_ADD; RATIONAL_MUL; RATIONAL_SUB];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. qcoefficient (&1) (E:complex->complex) j IN
        {Cx r | rational r}`
    (LABEL_TAC "eq") THENL
     [X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      FIRST_X_ASSUM(X_CHOOSE_TAC `t:int` o SPEC `j:num`) THEN
      EXISTS_TAC `real_of_int t` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RATIONAL_INTEGER THEN REWRITE_TAC[INTEGER_REAL_OF_INT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group /\
        !C. C IN congruence_subgroup_1 N ==> C IN group_carrier modular_group`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET; GAMMA1_SUBSET_SL2Z] THEN
      MP_TAC(ISPEC `N:num` GAMMA0_SUBSET_SL2Z) THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!z. ~(modular_discriminant z pow m = Cx(&0))`
    (LABEL_TAC "dz") THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; ALL_TAC]
     THEN
    MP_TAC(ISPECL [`N:num`; `k:num`; `f:complex->complex`] RS_G1_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
           [`N:num`; `k:num`; `modular_slash (&k) A (f:complex->complex)`]
      RS_G1_FACTS) THEN ASM_SIMP_TAC[RS_SLASH_GAMMA1] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`4 * a + 6 * b`; `E:complex->complex`]
      MODULAR_FORM_SL2Z_PERIODIC_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!j. qcoefficient (&1)
        (\z. modular_slash (&k) A f z * (E:complex->complex) z) j
                      IN {Cx r | rational r}` (LABEL_TAC "pr") THENL
     [X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`N:num`; `m:num`;
        `\z. ((f:complex->complex) z * E z) /
            modular_discriminant z pow m`; `A:mat2`;
        `j:num`] GAMMA0_MOEBIUS_QCOEFF_RATIONAL) THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX];
            MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN REWRITE_TAC[ETA_AX] THEN
            MESON_TAC[MODULAR_FORM_DELTA; MODULAR_FORM_ALT;
                      modular_form_mult]];
          MAP_EVERY X_GEN_TAC [`C:mat2`; `z:complex`] THEN STRIP_TAC THEN
          MP_TAC(ISPECL [`k:num`; `m:num`; `a:num`; `b:num`;
            `f:complex->complex`; `E:complex->complex`; `C:mat2`; `z:complex`]
            RS_KEY) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
          MP_TAC(ISPECL [`k:num`; `N:num`; `f:complex->complex`; `C:mat2`;
                         `z:complex`] GAMMA1_INVARIANT) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
          MATCH_MP_TAC(COMPLEX_FIELD
            `~(Z = Cx(&0)) /\ L * Z = U ==> L = U / Z`) THEN
          ASM_REWRITE_TAC[];
          X_GEN_TAC `B:mat2` THEN DISCH_TAC THEN
          SUBGOAL_THEN
           `bounded_at_infinity
               (\z. modular_slash (&k) B f z * (E:complex->complex) z)`
          MP_TAC THENL
           [MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN
            ASM_REWRITE_TAC[ETA_AX] THEN
            UNDISCH_TAC `modular_form k (congruence_subgroup_1 N)
                (f:complex->complex)` THEN
            REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN
            DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
              MATCH_MP_TAC)) THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC BOUNDED_AT_INFINITY_EQ THEN
          X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC RS_KEY THEN
          MAP_EVERY EXISTS_TAC [`a:num`; `b:num`] THEN ASM_REWRITE_TAC[];
          X_GEN_TAC `i:num` THEN
          SUBGOAL_THEN
           `qcoefficient (&1)
               (\z. ((f:complex->complex) z * E z) /
                modular_discriminant z pow m *
                           modular_discriminant z pow m) =
                               qcoefficient (&1) (\z. f z * E z)`
          SUBST1_TAC THENL
           [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
            X_GEN_TAC `w:complex` THEN
            DISCH_TAC THEN REWRITE_TAC[] THEN
            USE_THEN "dz" (MP_TAC o SPEC `w:complex`) THEN
            SPEC_TAC(`modular_discriminant w pow m`,`Z:complex`) THEN
            CONV_TAC COMPLEX_FIELD;
            ALL_TAC] THEN
          MP_TAC(ISPECL [`{Cx r | rational r}`; `f:complex->complex`;
                         `E:complex->complex`] RS_QCOEFF_MUL_IN) THEN
          ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]];
        MATCH_MP_TAC(MESON[]
         `a = b ==> (?r. P r /\ a = Cx r) ==> (?r. P r /\ b = Cx r)`) THEN
        AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC RS_KEY THEN MAP_EVERY EXISTS_TAC [`a:num`; `b:num`] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`{Cx r | rational r}`; `modular_slash (&k) A (f:complex->complex)`;
                   `E:complex->complex`; `0`] RS_QCOEFF_DIV) THEN
    ASM_SIMP_TAC[LT] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN MATCH_ACCEPT_TAC) in
  let RS_MOD3 = prove
   (`!d:int. coprime(d,&3) ==> (d == &1) (mod &3) \/ (--d == &1) (mod &3)`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`d:int`; `&3:int`] INT_DIVISION) THEN
    REWRITE_TAC[INT_ARITH `~(&3:int = &0)`; INT_ABS_NUM] THEN
    SPEC_TAC(`d rem &3`,`r:int`) THEN SPEC_TAC(`d div &3`,`q:int`) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(r:int) = &0 \/ r = &1 \/ r = &2` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `&0:int <= r` THEN REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
      UNDISCH_TAC `&j:int < &3` THEN
      REWRITE_TAC[INT_OF_NUM_LT; INT_OF_NUM_EQ] THEN ARITH_TAC;
      UNDISCH_TAC `coprime(d:int,&3)` THEN ASM_REWRITE_TAC[int_coprime] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`)) THEN
      ASM_CASES_TAC `q * x + y:int <= &0` THEN
      POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN INTEGER_TAC;
      DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN INTEGER_TAC]) in
  let RS_LIFT = prove
   (`!N A. ~(N = 0) /\ A IN congruence_subgroup_0 N
           ==> ?B. B IN congruence_subgroup_0 (3 * N) /\
               (B$2$2 == &1) (mod &3) /\
                   ((B$2$2 == A$2$2) (mod &N) \/
                    (B$2$2 == --(A$2$2)) (mod &N))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GAMMA0_COPRIME_D) THEN
    SPEC_TAC(`(A:mat2)$2$2`,`d:int`) THEN GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `?e. coprime(e,&(3 * N)) /\ (e == &1) (mod &3) /\
                      ((e == d) (mod &N) \/ (e == --d) (mod &N))` MP_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
      ASM_CASES_TAC `(&3:int) divides &N` THENL
       [SUBGOAL_THEN `coprime(d:int,&3)` MP_TAC THENL
         [MATCH_MP_TAC(INTEGER_RULE
           `!d n p:int. coprime(d,n) /\ p divides n ==> coprime(d,p)`) THEN
          EXISTS_TAC `&N:int` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        DISCH_THEN(DISJ_CASES_TAC o MATCH_MP RS_MOD3) THENL
         [EXISTS_TAC `d:int` THEN ASM_REWRITE_TAC[INT_CONG_REFL] THEN
          MATCH_MP_TAC(INTEGER_RULE
           `!d n p:int. coprime(d,n) /\ p divides n ==> coprime(d,p * n)`) THEN
          ASM_REWRITE_TAC[];
          EXISTS_TAC `--d:int` THEN ASM_REWRITE_TAC[INT_CONG_REFL] THEN
          MATCH_MP_TAC(INTEGER_RULE
           `!d n p:int. coprime(d,n) /\ p divides n
              ==> coprime(--d,p * n)`) THEN
          ASM_REWRITE_TAC[]];
        SUBGOAL_THEN `coprime(&3:int,&N)` ASSUME_TAC THENL
         [UNDISCH_TAC `~((&3:int) divides &N)` THEN
          REWRITE_TAC[GSYM num_divides; GSYM num_coprime] THEN
          SIMP_TAC[PRIME_COPRIME_EQ; PRIME_3];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`&3:int`; `&N:int`; `&1:int`; `d:int`] (INTEGER_RULE
         `!a b u v:int. coprime(a,b) ==> ?x. (x == u) (mod a) /\
                                             (x == v) (mod b)`)) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `e:int` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(INTEGER_RULE
         `!d e n p:int. coprime(d,n) /\ (e == d) (mod n) /\ (e == &1) (mod p)
                        ==> coprime(e,p * n)`) THEN
        EXISTS_TAC `d:int` THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPECL [`3 * N`; `e:int`] GAMMA0_EXISTS_D) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `B:mat2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `B:mat2` THEN ASM_REWRITE_TAC[]]) in
  let RS_G1_3 = prove
   (`!N B. B IN congruence_subgroup_0 (3 * N) /\ (B$2$2 == &1) (mod &3)
    ==> B IN congruence_subgroup_1 3`,
    GEN_TAC THEN
    REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_GAMMA1;
                RING_MAT2_COMPONENT]
    THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(&3:int) divides c` ASSUME_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
        `!p n c:int. p * n divides c ==> p divides c`) THEN
      EXISTS_TAC `&N:int` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!a b c d p:int. a * d - b * c = &1 /\ p divides c /\ (d == &1) (mod p)
                      ==> (a == &1) (mod p)`) THEN
    MAP_EVERY EXISTS_TAC [`b:int`; `c:int`; `d:int`] THEN ASM_REWRITE_TAC[]) in
  let RS_ODD_SIGN = prove
   (`!N k (f:complex->complex) A B.
       ~EVEN k /\ modular_form k (congruence_subgroup_1 N) f /\
           A IN congruence_subgroup_0 N /\
       B IN congruence_subgroup_0 N /\
       ((B$2$2 == A$2$2) (mod &N) \/ (B$2$2 == --(A$2$2)) (mod &N))
       ==> ?c. (c = Cx(&1) \/ c = --Cx(&1)) /\
               !z. z IN upper_halfplane
                   ==> modular_slash (&k) A f z =
                       c * modular_slash (&k) B f z`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `!C w. C IN congruence_subgroup_1 N /\ w IN upper_halfplane
                        ==> modular_slash (&k) C (f:complex->complex) w =
                            f w` ASSUME_TAC
    THENL [ASM_MESON_TAC[GAMMA1_INVARIANT]; ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [EXISTS_TAC `Cx(&1)` THEN REWRITE_TAC[COMPLEX_MUL_LID] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SLASH_GAMMA0_CONG THEN
      EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `((B:mat2)$2$2 == (A:mat2)$2$2) (mod &N)` THEN
      CONV_TAC(ONCE_DEPTH_CONV SYM_CONV) THEN
      REWRITE_TAC[INTEGER_RULE
        `!x y n:int. (x == y) (mod n) <=> (y == x) (mod n)`];
      EXISTS_TAC `--Cx(&1)` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `mat2_neg A IN congruence_subgroup_0 N /\
                   (mat2_neg A)$2$2 = --(A$2$2)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(A:mat2) IN congruence_subgroup_0 N` THEN
        SPEC_TAC(`A:mat2`,`A:mat2`) THEN
        REWRITE_TAC[FORALL_MAT2; mat2_neg; RING_MAT2_COMPONENT;
                    IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG] THEN
        MATCH_MP_TAC(INTEGER_RULE
          `!n c:int. n divides c ==> n divides --c`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `modular_slash (&k) B f z =
          modular_slash (&k) (mat2_neg A) (f:complex->complex) z`
      SUBST1_TAC THENL
       [MATCH_MP_TAC SLASH_GAMMA0_CONG THEN EXISTS_TAC `N:num` THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SLASH_NEG] THEN
        ASM_REWRITE_TAC[COMPLEX_POW_NEG; COMPLEX_POW_ONE] THEN
        CONV_TAC COMPLEX_RING]]) in
  let RS_ODD = prove
   (`!N k (f:complex->complex) A n.
       ~(N = 0) /\ ~EVEN k /\ modular_form k (congruence_subgroup_1 N) f /\
       (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r) /\
           A IN congruence_subgroup_0 N
       ==> ?r. rational r /\
           qcoefficient (&1) (modular_slash (&k) A f) n = Cx r`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!x y. x IN {Cx r | rational r} /\ y IN {Cx r | rational r}
         ==> x + y IN {Cx r | rational r} /\ x * y IN {Cx r | rational r} /\
             x - y IN {Cx r | rational r}` (LABEL_TAC "rk") THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[GSYM CX_ADD; GSYM CX_MUL; GSYM CX_SUB; CX_INJ] THEN
      ASM_SMT_TAC[RATIONAL_ADD; RATIONAL_MUL; RATIONAL_SUB];
      ALL_TAC] THEN
    MP_TAC EXISTS_WEIGHT_ONE_GAMMA1_THREE_SLASH_FRICKE_EQ_SMUL THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!i. qcoefficient (&1) (g:complex->complex) i IN
        {Cx r | rational r}`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `A:mat2`] RS_LIFT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:mat2` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    SUBGOAL_THEN `!M L. L divides M
        ==> congruence_subgroup_1 M SUBSET congruence_subgroup_1 L` ASSUME_TAC
    THENL
     [REPEAT STRIP_TAC THEN
      REWRITE_TAC[SUBSET; CONGRUENCE_SUBGROUP_1_ALT; IN_ELIM_THM] THEN
      X_GEN_TAC `X:mat2` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(&L:int) divides &M` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[GSYM num_divides]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`M:num`; `L:num`] GAMMA0_MONO) THEN
        ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC(INTEGER_RULE
         `!x y m n:int. (x == y) (mod m) /\ n divides m
            ==> (x == y) (mod n)`) THEN
        EXISTS_TAC `&M:int` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC(INTEGER_RULE
         `!x y m n:int. (x == y) (mod m) /\ n divides m
            ==> (x == y) (mod n)`) THEN
        EXISTS_TAC `&M:int` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `congruence_subgroup_1 (3 * N) SUBSET congruence_subgroup_1 N /\
         congruence_subgroup_1 (3 * N) SUBSET congruence_subgroup_1 3`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MESON_TAC[DIVIDES_LMUL; DIVIDES_RMUL; DIVIDES_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(B:mat2) IN congruence_subgroup_0 N /\
        B IN congruence_subgroup_1 3` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`3 * N`; `N:num`] GAMMA0_MONO) THEN
        REWRITE_TAC[SUBSET] THEN ANTS_TAC THENL
         [MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL]; ALL_TAC] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RS_G1_3 THEN EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `k:num`; `f:complex->complex`; `A:mat2`; `B:mat2`]
      RS_ODD_SIGN) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:complex` (CONJUNCTS_THEN2 ASSUME_TAC
      ASSUME_TAC)) THEN
    SUBGOAL_THEN `modular_form k (congruence_subgroup_1 (3 * N))
        (f:complex->complex) /\
                  modular_form 1 (congruence_subgroup_1 (3 * N))
                      (g:complex->complex)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MODULAR_FORM_ALT] THEN CONJ_TAC THEN
      MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THENL
       [EXISTS_TAC `congruence_subgroup_1 N`; EXISTS_TAC `congruence_subgroup_1
        3`] THEN
      ASM_REWRITE_TAC[GSYM MODULAR_FORM_ALT];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`k:num`; `1`; `congruence_subgroup_1 (3 * N)`;
            `f:complex->complex`;
                   `g:complex->complex`] MODULAR_FORM_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `k:num`; `f:complex->complex`] RS_G1_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`3`; `1`; `g:complex->complex`] RS_G1_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!j. ?r. rational r /\
                          qcoefficient (&1) (\z. (f:complex->complex) z * g z)
                              j =
                            Cx r`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`{Cx r | rational r}`; `f:complex->complex`;
                     `g:complex->complex`] RS_QCOEFF_MUL_IN) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[IN_ELIM_THM];
                      REWRITE_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`3 * N`; `k + 1`; `\z. (f:complex->complex) z * g z`;
                   `B:mat2`] RS_EVEN) THEN
    ASM_REWRITE_TAC[EVEN_ADD; ARITH_EVEN; MULT_EQ_0; ARITH_EQ] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `!z. z IN upper_halfplane
       ==> modular_slash (&k) A f z * (g:complex->complex) z =
           c * modular_slash (&(k + 1)) B (\z. f z * g z) z` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `modular_slash (&1) B (g:complex->complex) z = g z`
       (fun th -> REWRITE_TAC[GSYM th]) THENL
       [MATCH_MP_TAC GAMMA1_INVARIANT THEN EXISTS_TAC `3` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[MODULAR_SLASH_NUM; COMPLEX_POW_ADD; COMPLEX_POW_1;
                  COMPLEX_INV_MUL] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. qcoefficient (&1)
        (\z. modular_slash (&k) A f z * (g:complex->complex) z) j
                      IN {Cx r | rational r}` ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN
      SUBGOAL_THEN `qcoefficient (&1)
          (\z. modular_slash (&k) A f z * (g:complex->complex) z) =
          qcoefficient (&1)
              (\z. c * modular_slash (&(k + 1)) B (\z. f z * g z) z)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`&1:real`;
                     `modular_slash (&(k + 1)) B
                         (\z. (f:complex->complex) z * g z)`;
        `qcoefficient (&1)
            (modular_slash (&(k + 1)) B (\z. (f:complex->complex) z * g z))`;
        `c:complex`] QCOEFF_CMUL) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[REAL_LT_01] THEN
        MP_TAC(ISPECL [`3 * N`; `k + 1`;
          `modular_slash (&(k + 1)) B (\z. (f:complex->complex) z * g z)`]
          RS_G1_FACTS) THEN
        ASM_SIMP_TAC[RS_SLASH_GAMMA1] THEN STRIP_TAC THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`&1:real`;
          `modular_slash (&(k + 1)) B (\z. (f:complex->complex) z * g z)`]
          QEXPANSION_EXISTS) THEN
        ASM_REWRITE_TAC[REAL_LT_01] THEN
        DISCH_THEN(X_CHOOSE_TAC `a:num->complex`) THEN
        MP_TAC(ISPECL [`&1:real`;
          `modular_slash (&(k + 1)) B (\z. (f:complex->complex) z * g z)`;
          `a:num->complex`] QCOEFF_EXPANSION) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[REAL_LT_01] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        can (find_term ((=)
          `modular_slash (&(k + 1)) B (\z. (f:complex->complex) z * g z)`))
            (concl th) && is_forall (concl th) &&
        can (dest_exists o snd o dest_forall) (concl th))) THEN
      DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THENL
       [EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[COMPLEX_MUL_LID];
        EXISTS_TAC `--r:real` THEN
        ASM_SIMP_TAC[RATIONAL_NEG; CX_NEG; COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`N:num`; `k:num`; `modular_slash (&k) A (f:complex->complex)`]
      RS_G1_FACTS) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RS_SLASH_GAMMA1 THEN ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
           [`{Cx r | rational r}`; `modular_slash (&k) A (f:complex->complex)`;
                   `g:complex->complex`; `0`] RS_QCOEFF_DIV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LT]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_ACCEPT_TAC) in
  let thA = prove
   (`!N k f A n.
       ~(N = 0) /\ modular_form k (congruence_subgroup_1 N) f /\
       (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r) /\
           A IN congruence_subgroup_0 N
       ==> ?r. rational r /\
           qcoefficient (&1) (modular_slash (&k) A f) n = Cx r`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `EVEN k` THENL
     [MATCH_MP_TAC RS_EVEN; MATCH_MP_TAC RS_ODD] THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]) in
  let RS_QEXP1 = prove
   (`!w:complex->complex.
        w holomorphic_on upper_halfplane /\
            (!z. z IN upper_halfplane ==> w(z + Cx(&1)) = w z) /\
        bounded_at_infinity w
        ==> qexp1 w`,
    GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[qexp1] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`&1:real`; `w:complex->complex`] QEXPANSION_EXISTS) THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:num->complex`) THEN
    MP_TAC(ISPECL [`&1:real`; `w:complex->complex`; `a:num->complex`]
           QCOEFF_EXPANSION) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_LT_01] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  let RS_BDD_DIV = prove
   (`!(f:complex->complex) (E:complex->complex) (D:real).
        f holomorphic_on upper_halfplane /\
            (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        bounded_at_infinity f /\
        E holomorphic_on upper_halfplane /\
            (!z. z IN upper_halfplane ==> E(z + Cx(&1)) = E z) /\
        bounded_at_infinity E /\ qcoefficient (&1) E 0 = Cx(&1) /\
        (!n. ?t. integer t /\ qcoefficient (&1) E n = Cx t) /\
        (!n. ?j. integer j /\
         Cx D * qcoefficient (&1) (\z. f z * E z) n = Cx j)
        ==> !n. ?j. integer j /\ Cx D * qcoefficient (&1) f n = Cx j`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\z. (f:complex->complex) z * E z) holomorphic_on
        upper_halfplane /\
       (!z. z IN upper_halfplane ==> f(z + Cx(&1)) * E(z + Cx(&1)) = f z * E z)
           /\
       bounded_at_infinity (\z. f z * E z)` ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX];
        ASM_SIMP_TAC[];
        MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN ASM_REWRITE_TAC[ETA_AX]];
      ALL_TAC] THEN
    SUBGOAL_THEN `qexp1 (f:complex->complex)` ASSUME_TAC THENL
     [MATCH_MP_TAC RS_QEXP1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `qexp1 (\z. (f:complex->complex) z * E z)` ASSUME_TAC THENL
     [MATCH_MP_TAC RS_QEXP1 THEN REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`{Cx r | integer r}`; `\z. Cx D * (f:complex->complex) z`;
                   `E:complex->complex`; `0`] RS_QCOEFF_DIV) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN CONJ_TAC THENL
     [REWRITE_TAC[LT; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[GSYM CX_ADD; GSYM CX_MUL; GSYM CX_SUB; CX_INJ] THEN
        ASM_SMT_TAC[INTEGER_ADD; INTEGER_MUL; INTEGER_SUB];
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX];
        ASM_SIMP_TAC[];
        MATCH_MP_TAC BOUNDED_AT_INFINITY_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
        REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
        ASM_SIMP_TAC[QCOEFF_CMUL_QEXP1] THEN ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[QCOEFF_CMUL_QEXP1; IN_ELIM_THM]]) in
  let RS_BDD_EVEN = prove
   (`!N k (f:complex->complex).
       ~(N = 0) /\ EVEN k /\ modular_form k (congruence_subgroup_1 N) f /\
       (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r)
       ==> ?D. integer D /\ ~(D = &0) /\
               !n. ?j. integer j /\ Cx D * qcoefficient (&1) f n = Cx j`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
      STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RS_WEIGHTS) THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `a:num`
      (X_CHOOSE_THEN `b:num` (ASSUME_TAC o MATCH_MP (ARITH_RULE
       `k + 4 * a + 6 * b = 12 * m ==> 12 * m = k + (4 * a + 6 * b)`))))) THEN
    MP_TAC(SPECL [`a:num`; `b:num`] LEVEL_ONE_INTEGRAL_QEXP_CONST_1) THEN
    DISCH_THEN(X_CHOOSE_THEN `E:complex->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!x y. x IN {Cx r | rational r} /\ y IN {Cx r | rational r}
         ==> x + y IN {Cx r | rational r} /\ x * y IN {Cx r | rational r} /\
             x - y IN {Cx r | rational r}` (LABEL_TAC "rk") THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[GSYM CX_ADD; GSYM CX_MUL; GSYM CX_SUB; CX_INJ] THEN
      ASM_SMT_TAC[RATIONAL_ADD; RATIONAL_MUL; RATIONAL_SUB];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. ?t. integer t /\ qcoefficient (&1) (E:complex->complex) n = Cx t`
    (LABEL_TAC "ei") THENL
     [X_GEN_TAC `j:num` THEN
      FIRST_ASSUM(X_CHOOSE_TAC `t:int` o SPEC `j:num`) THEN
      EXISTS_TAC `real_of_int t` THEN ASM_REWRITE_TAC[INTEGER_REAL_OF_INT];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. qcoefficient (&1) (E:complex->complex) j IN
        {Cx r | rational r}`
    (LABEL_TAC "eq") THENL
     [X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "ei" (X_CHOOSE_TAC `t:real` o SPEC `j:num`) THEN
      EXISTS_TAC `t:real` THEN ASM_MESON_TAC[RATIONAL_INTEGER];
      ALL_TAC] THEN
    SUBGOAL_THEN `!C. C IN congruence_subgroup_1 N
        ==> C IN group_carrier modular_group` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET; GAMMA1_SUBSET_SL2Z]; ALL_TAC] THEN
    SUBGOAL_THEN `!z. ~(modular_discriminant z pow m = Cx(&0))`
    (LABEL_TAC "dz") THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; ALL_TAC]
     THEN
    MP_TAC(ISPECL [`N:num`; `k:num`; `f:complex->complex`] RS_G1_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`4 * a + 6 * b`; `E:complex->complex`]
      MODULAR_FORM_SL2Z_PERIODIC_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\z. (f:complex->complex) z * E z) holomorphic_on
        upper_halfplane /\
       (!z. z IN upper_halfplane ==> f(z + Cx(&1)) * E(z + Cx(&1)) = f z * E z)
           /\
       bounded_at_infinity (\z. f z * E z)` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX];
        ASM_SIMP_TAC[];
        MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN ASM_REWRITE_TAC[ETA_AX]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. qcoefficient (&1) (\z. (f:complex->complex) z * E z) j
                      IN {Cx r | rational r}` (LABEL_TAC "pr") THENL
     [MP_TAC(ISPECL [`{Cx r | rational r}`; `f:complex->complex`;
                     `E:complex->complex`] RS_QCOEFF_MUL_IN) THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&N)
         (\z. ((f:complex->complex) z * E z) / modular_discriminant z pow m *
                     modular_discriminant z pow m) =
                         qcoefficient (&N) (\z. f z * E z)`
    (LABEL_TAC "qe") THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      X_GEN_TAC `w:complex` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "dz" (MP_TAC o SPEC `w:complex`) THEN
      SPEC_TAC(`modular_discriminant w pow m`,`Z:complex`) THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. qcoefficient (&N) (\z. (f:complex->complex) z * E z) i =
                      if N divides
                          i then qcoefficient (&1) (\z. f z * E z) (i DIV N)
                      else Cx(&0)` (LABEL_TAC "wd") THENL
     [X_GEN_TAC `i:num` THEN
      MP_TAC(ISPECL [`\z. (f:complex->complex) z * E z`; `N:num`; `i:num`]
        QCOEFF_WIDTH_PERIODIC) THEN
      REWRITE_TAC[] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `m:num`;
      `\z. ((f:complex->complex) z * E z) / modular_discriminant z pow m`]
      GAMMAN_QCOEFF_BOUNDED_DENOMINATORS) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN REWRITE_TAC[ETA_AX] THEN
        MESON_TAC[MODULAR_FORM_DELTA; MODULAR_FORM_ALT; modular_form_mult];
        MAP_EVERY X_GEN_TAC [`C:mat2`; `z:complex`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(C:mat2) IN congruence_subgroup_1 N` ASSUME_TAC THENL
         [ASM_SMT_TAC[GAMMAN_SUBSET_GAMMA1; SUBSET]; ALL_TAC] THEN
        MP_TAC(ISPECL [`k:num`; `m:num`; `a:num`; `b:num`;
          `f:complex->complex`; `E:complex->complex`; `C:mat2`; `z:complex`]
          RS_KEY) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`k:num`; `N:num`; `f:complex->complex`; `C:mat2`;
                       `z:complex`] GAMMA1_INVARIANT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
        MATCH_MP_TAC(COMPLEX_FIELD
          `~(Z = Cx(&0)) /\ L * Z = U ==> L = U / Z`) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `B:mat2` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `bounded_at_infinity
             (\z. modular_slash (&k) B f z * (E:complex->complex) z)`
        MP_TAC THENL
         [MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
          UNDISCH_TAC `modular_form k (congruence_subgroup_1 N)
              (f:complex->complex)` THEN
          REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN
          DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
            MATCH_MP_TAC)) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC BOUNDED_AT_INFINITY_EQ THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RS_KEY THEN
        MAP_EVERY EXISTS_TAC [`a:num`; `b:num`] THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `i:num` THEN REWRITE_TAC[] THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
         [USE_THEN "pr" (MP_TAC o SPEC `i DIV N`) THEN
          REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
          EXISTS_TAC `&0:real` THEN REWRITE_TAC[RATIONAL_NUM]]];
      USE_THEN "qe" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(X_CHOOSE_THEN `D:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `D:real` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RS_BDD_DIV THEN EXISTS_TAC `E:complex->complex` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(N:num) * n`) THEN
      USE_THEN "wd" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `(N:num) divides N * n` (fun th -> REWRITE_TAC[th]) THENL
       [MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]; ASM_SIMP_TAC[DIV_MULT]]]) in
  let RS_BDD_ODD = prove
   (`!N k (f:complex->complex).
       ~(N = 0) /\ ~EVEN k /\ modular_form k (congruence_subgroup_1 N) f /\
       (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r)
       ==> ?D. integer D /\ ~(D = &0) /\
               !n. ?j. integer j /\ Cx D * qcoefficient (&1) f n = Cx j`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `?H:complex->complex.
        modular_form 1 (congruence_subgroup_1 3) H /\
            qcoefficient (&1) H 0 = Cx(&1) /\
        (!n. ?t. integer t /\ qcoefficient (&1) H n = Cx t)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC HEXAGONAL_THETA_MODULAR_FORM_QCOEFF_CARD THEN
      DISCH_THEN(fun th -> EXISTS_TAC (rand(concl(CONJUNCT1 th))) THEN
        MP_TAC th) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[INTEGER_CLOSED];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x y. x IN {Cx r | rational r} /\ y IN {Cx r | rational r}
         ==> x + y IN {Cx r | rational r} /\ x * y IN {Cx r | rational r}`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[GSYM CX_ADD; GSYM CX_MUL; CX_INJ] THEN
      ASM_SMT_TAC[RATIONAL_ADD; RATIONAL_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `!M L. L divides M
        ==> congruence_subgroup_1 M SUBSET congruence_subgroup_1 L` ASSUME_TAC
    THENL
     [REPEAT STRIP_TAC THEN
      REWRITE_TAC[SUBSET; CONGRUENCE_SUBGROUP_1_ALT; IN_ELIM_THM] THEN
      X_GEN_TAC `X:mat2` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(&L:int) divides &M` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[GSYM num_divides]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`M:num`; `L:num`] GAMMA0_MONO) THEN
        ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC(INTEGER_RULE
         `!x y m n:int. (x == y) (mod m) /\ n divides m
            ==> (x == y) (mod n)`) THEN
        EXISTS_TAC `&M:int` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC(INTEGER_RULE
         `!x y m n:int. (x == y) (mod m) /\ n divides m
            ==> (x == y) (mod n)`) THEN
        EXISTS_TAC `&M:int` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `congruence_subgroup_1 (3 * N) SUBSET congruence_subgroup_1 N /\
         congruence_subgroup_1 (3 * N) SUBSET congruence_subgroup_1 3`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MESON_TAC[DIVIDES_LMUL; DIVIDES_RMUL; DIVIDES_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `modular_form k (congruence_subgroup_1 (3 * N))
        (f:complex->complex) /\
                  modular_form 1 (congruence_subgroup_1 (3 * N))
                      (H:complex->complex)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MODULAR_FORM_ALT] THEN CONJ_TAC THEN
      MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THENL
       [EXISTS_TAC `congruence_subgroup_1 N`; EXISTS_TAC `congruence_subgroup_1
        3`] THEN
      ASM_REWRITE_TAC[GSYM MODULAR_FORM_ALT];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`k:num`; `1`; `congruence_subgroup_1 (3 * N)`;
            `f:complex->complex`;
                   `H:complex->complex`] MODULAR_FORM_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `k:num`; `f:complex->complex`] RS_G1_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`3`; `1`; `H:complex->complex`] RS_G1_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!j. ?r. rational r /\
                    qcoefficient (&1) (\z. (f:complex->complex) z * H z) j =
                        Cx r`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`{Cx r | rational r}`; `f:complex->complex`;
                     `H:complex->complex`] RS_QCOEFF_MUL_IN) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_MESON_TAC[RATIONAL_INTEGER];
        REWRITE_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`3 * N`; `k + 1`; `\z. (f:complex->complex) z * H z`]
      RS_BDD_EVEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[EVEN_ADD; ARITH_EVEN; MULT_EQ_0; ARITH_EQ];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `D:real` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RS_BDD_DIV THEN EXISTS_TAC `H:complex->complex` THEN
    ASM_REWRITE_TAC[]) in
  let thB = prove
   (`!N k (f:complex->complex).
       ~(N = 0) /\ modular_form k (congruence_subgroup_1 N) f /\
       (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r)
       ==> ?D p. ~(D = &0) /\
           is_integral_qexp (\z. Cx(real_of_int D) * f z) p`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?D. integer D /\ ~(D = &0) /\
                      !n. ?j. integer j /\ Cx D * qcoefficient (&1) f n = Cx j`
    MP_TAC THENL
     [ASM_CASES_TAC `EVEN k` THENL
       [MATCH_MP_TAC RS_BDD_EVEN; MATCH_MP_TAC RS_BDD_ODD] THEN
      MAP_EVERY EXISTS_TAC [`N:num`; `k:num`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `j:num->real`)))) THEN
    SUBGOAL_THEN `qexp1 (f:complex->complex)` ASSUME_TAC THENL
     [MATCH_MP_TAC RS_QEXP1 THEN ASM_SMT_TAC[RS_G1_FACTS]; ALL_TAC] THEN
    SUBGOAL_THEN `real_of_int(int_of_real D) = D /\
                  !n:num. real_of_int(int_of_real((j:num->real) n)) = j n`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[int_tybij]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`int_of_real D`; `\m:1->num. int_of_real(j(m one))`] THEN
    CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `real_of_int`) THEN
      ASM_REWRITE_TAC[int_of_num_th];
      REWRITE_TAC[IS_INTEGRAL_QEXP] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[QCOEFF_CMUL_QEXP1] THEN ASM_MESON_TAC[]]) in
  let thC = prove
   (`!N k (f:complex->complex) p A.
       ~(N = 0) /\ modular_form k (congruence_subgroup_1 N) f /\
           is_integral_qexp f p /\
       A IN congruence_subgroup_0 N
       ==> ?D f1 p1. ~(D = &0) /\
           modular_form k (congruence_subgroup_1 N) f1 /\
                     is_integral_qexp f1 p1 /\
                     (!z. z IN upper_halfplane
                       ==> f1 z =
                           Cx(real_of_int D) * modular_slash (&k) A f z)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!n. ?r. rational r /\ qcoefficient (&1) (f:complex->complex) n = Cx r`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[IS_INTEGRAL_QEXP]) THEN
      ASM_MESON_TAC[RATIONAL_INTEGER; INTEGER_REAL_OF_INT];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`N:num`; `k:num`; `modular_slash (&k) A (f:complex->complex)`]
      thB) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RS_SLASH_GAMMA1] THEN GEN_TAC THEN
      MATCH_MP_TAC thA THEN
      EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:int` (X_CHOOSE_THEN `p1:(1->num)->int`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`D:int`; `\z. Cx(real_of_int D) *
      modular_slash (&k) A (f:complex->complex) z`;
      `p1:(1->num)->int`] THEN
    ASM_SIMP_TAC[MODULAR_FORM_CMUL; RS_SLASH_GAMMA1] THEN
    MP_TAC(ISPECL [`k:num`; `congruence_subgroup_1 N`; `Cx(real_of_int D)`;
                   `modular_slash (&k) A (f:complex->complex)`]
                   MODULAR_FORM_CMUL) THEN
    ASM_SIMP_TAC[RS_SLASH_GAMMA1]) in
  thA, thB, thC;;
