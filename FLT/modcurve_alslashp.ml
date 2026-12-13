(* ========================================================================= *)
(* Atkin-Lehner slash at a prime p of a modular form for Gamma1(M p):        *)
(* modularity and the q-expansion field of its coefficients.                 *)
(*                                                                           *)
(* Proved here: EXISTS_MODULARFORM_COE_EQ_ATKINLEHNERSLASH_GAMMA1_MUL (for g *)
(* in Gamma0(M) with p | d, z |-> (f|_k g)(p z) is again a modular form for  *)
(* Gamma1(M p)); QCOEFF_ATKINLEHNERSLASH_MEM_ADJOIN_EXP_GAMMA1_EVEN (for     *)
(* even k and f with integral q-expansion, every width-1 coefficient of that *)
(* form lies in Q(zeta_p)).                                                  *)
(*                                                                           *)
(* Route of the second theorem: with w = 12 m - k >= 4 even, G = f E_w /     *)
(* Delta^m is a weight-0 function for Gamma1(M p) whose expansion f E_w is   *)
(* rational, so the adjoin theorem of FLT/mf_qcoeffadjoin.ml puts the        *)
(* width-p coefficients of (f|_k g) E_w in Q(zeta_p); dividing by E_w        *)
(* (constant term 1, rational coefficients by the Bernoulli form) keeps them *)
(* there, and the dilation z -> p z turns width p into width 1. The helpers  *)
(* QAL_ are local lets.                                                      *)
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
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "FLT/mf_arith.ml";;
needs "FLT/mf_zetaeven.ml";;
needs "FLT/modcurve_x1.ml";;
needs "FLT/mf_qcoeffadjoin.ml";;

let EXISTS_MODULARFORM_COE_EQ_ATKINLEHNERSLASH_GAMMA1_MUL =
  let QAL_SLASH_COMP = prove
   (`!p k (g:mat2) (f:complex->complex).
          (\z. modular_slash (&k) g f
           (fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z)) =
          modular_slash (&k)
              (ring_matrix_mul integer_ring g
               (ring_mat2 (&p) (&0) (&0) (&1):mat2))
                  f`,
    REWRITE_TAC[FUN_EQ_THM; FORALL_MAT2; INTEGER_MATRIX_MUL_MAT2;
                SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2]
                THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_MUL_RID; INT_ADD_RID; INT_ADD_LID;
                INT_MUL_LZERO] THEN
    REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_LID; COMPLEX_ADD_RID; COMPLEX_DIV_1;
                COMPLEX_MUL_ASSOC]) in
  let QAL_CONJ = prove
   (`!M p g A.
       prime p /\ ~(M = 0) /\ ~(p divides M) /\ g IN congruence_subgroup_0 M /\
       (&p:int) divides g$2$2 /\ A IN congruence_subgroup_1 (M * p)
       ==> ?B. B IN congruence_subgroup_1 (M * p) /\
               ring_matrix_mul integer_ring
                   (ring_matrix_mul integer_ring g
                    (ring_mat2 (&p) (&0) (&0) (&1):mat2)) A =
               ring_matrix_mul integer_ring B
                   (ring_matrix_mul integer_ring g
                    (ring_mat2 (&p) (&0) (&0) (&1):mat2))`,
    REWRITE_TAC[FORALL_MAT2] THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_1_ALT; CONGRUENCE_SUBGROUP_0_ALT;
                MODULAR_GROUP_CARRIER; IN_ELIM_THM; RING_MAT2_COMPONENT;
                INTEGER_MATRIX_DET_MAT2; INTEGER_MATRIX_MUL_MAT2;
                GSYM INT_OF_NUM_MUL] THEN
    MAP_EVERY X_GEN_TAC [`M:num`; `p:num`; `x:int`; `y:int`; `u:int`; `v:int`;
                         `a:int`; `b:int`; `c:int`; `d:int`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `coprime(&M:int,&p)` ASSUME_TAC THENL
     [ASM_MESON_TAC[num_coprime; COPRIME_SYM; PRIME_COPRIME_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `?t:int. c = (&M * &p) * t` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_divides]; ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    EXISTS_TAC
     `(ring_mat2 ((x * a + y * (&M * t)) * v - (x * (&p * b) + y * d) * u)
       ((x * (&p * b) + y * d) * x - (x * a + y * (&M * t)) * y)
           ((u * a + v * (&M * t)) * v - (u * (&p * b) + v * d) * u)
               ((u * (&p * b) + v * d) * x - (u * a + v * (&M * t)) * y):mat2)`
               THEN
    REWRITE_TAC[IN_ELIM_THM; RING_MAT2_COMPONENT;
                INTEGER_MATRIX_DET_MAT2;
                INTEGER_MATRIX_MUL_MAT2; injectivity "mat2"] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [UNDISCH_TAC `(x:int) * v - y * u = &1` THEN
      UNDISCH_TAC `(a:int) * d - b * (&M * &p) * t = &1` THEN CONV_TAC INT_RING;
      MAP_EVERY UNDISCH_TAC
       [`(x:int) * v - y * u = &1`; `(&M:int) divides u`; `(&p:int) divides v`;
        `((a:int) == &1) (mod (&M * &p))`; `((d:int) == &1) (mod (&M * &p))`;
        `coprime(&M:int,&p)`] THEN
      CONV_TAC INTEGER_RULE]) in
  prove
 (`!p M k (f:complex->complex) g.
     prime p /\ ~(M = 0) /\ ~(p divides M) /\
     modular_form k (congruence_subgroup_1 (M * p)) f /\
         g IN congruence_subgroup_0 M /\
     (&p:int) divides g$2$2
     ==> modular_form k (congruence_subgroup_1 (M * p))
           (\z. modular_slash (&k) g f
            (fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[QAL_SLASH_COMP] THEN
  MP_TAC(ISPECL
         [`k:num`; `congruence_subgroup_1 (M * p)`; `congruence_subgroup_1
          (M * p)`;
                 `ring_matrix_mul integer_ring (g:mat2)
                     (ring_mat2 (&p) (&0) (&0) (&1):mat2)`;
                     `f:complex->complex`]
         MODULAR_FORM_SLASH_CONJ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `ring_matrix_det integer_ring
      (ring_matrix_mul integer_ring g (ring_mat2 (&p) (&0) (&0) (&1):mat2)) =
          &p`
       SUBST1_TAC THENL
       [UNDISCH_TAC `(g:mat2) IN congruence_subgroup_0 M` THEN
        SPEC_TAC(`g:mat2`,`g:mat2`) THEN
        REWRITE_TAC[FORALL_MAT2; CONGRUENCE_SUBGROUP_0_ALT;
                    MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                    INTEGER_MATRIX_DET_MAT2;
                    INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
        CONV_TAC INT_RING;
        REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_MESON_TAC[PRIME_IMP_NZ; LT_NZ]];
      MESON_TAC[GAMMA1_SUBSET_GAMMA0; GAMMA0_SUBSET_SL2Z; SUBSET_TRANS];
      MESON_TAC[GAMMA1_SUBSET_GAMMA0; GAMMA0_SUBSET_SL2Z; SUBSET_TRANS];
      X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN MATCH_MP_TAC QAL_CONJ THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]]);;

let QCOEFF_ATKINLEHNERSLASH_MEM_ADJOIN_EXP_GAMMA1_EVEN =
  let QAL_BERNOULLI_RATIONAL = prove
   (`!n. rational(bernoulli n (&0))`,
    MATCH_MP_TAC num_WF THEN INDUCT_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[ADD1; bernoulli_number; RATIONAL_CLOSED] THEN
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[LT_SUC_LE]) THEN
    MATCH_MP_TAC(el 5 (CONJUNCTS RATIONAL_CLOSED)) THEN
    SIMP_TAC[RATIONAL_CLOSED] THEN
    MATCH_MP_TAC(el 7 (CONJUNCTS RATIONAL_CLOSED)) THEN
    MATCH_MP_TAC RATIONAL_SUM THEN REWRITE_TAC[IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RATIONAL_CLOSED]) in
  let QAL_QCOEFF_MUL_RATIONAL = prove
   (`!(f:complex->complex) (g:complex->complex).
       f holomorphic_on upper_halfplane /\
           (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
       bounded_at_infinity f /\
       g holomorphic_on upper_halfplane /\
           (!z. z IN upper_halfplane ==> g(z + Cx(&1)) = g z) /\
       bounded_at_infinity g /\
       (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r) /\
       (!n. ?r. rational r /\ qcoefficient (&1) g n = Cx r)
       ==> !n. ?r. rational r /\ qcoefficient (&1) (\z. f z * g z) n = Cx r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`&1:real`; `f:complex->complex`; `g:complex->complex`;
                   `qcoefficient (&1) (f:complex->complex)`;
                   `qcoefficient (&1) (g:complex->complex)`] QCOEFF_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[QCOEFF; REAL_LT_01]; DISCH_THEN SUBST1_TAC]
        THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `b:num->real` o REWRITE_RULE[SKOLEM_THM]) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `a:num->real` o REWRITE_RULE[SKOLEM_THM]) THEN
    X_GEN_TAC `n:num` THEN
    EXISTS_TAC `sum(0..n) (\i. (a:num->real) i * b(n - i))` THEN
    ASM_REWRITE_TAC[GSYM CX_MUL; VSUM_CX] THEN
    MATCH_MP_TAC RATIONAL_SUM THEN ASM_SIMP_TAC[RATIONAL_CLOSED]) in
  let QAL_G_MOEBIUS = prove
   (`!k w m (f:complex->complex) A z.
       k + w = 12 * m /\ 4 <= w /\ EVEN w /\
           A IN group_carrier modular_group /\ z IN upper_halfplane
       ==> f(fractional_linear A z) * eisenstein_e w (fractional_linear A z) /
           modular_discriminant (fractional_linear A z) pow m =
           modular_slash (&k) A f z *
               eisenstein_e w z / modular_discriminant z pow m`,
    let lemma = prove
     (`!a x y. ~(a = Cx(&0)) /\ inv a * x = y ==> x = a * y`,
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD) in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(automorphy_factor A z = Cx(&0))` ASSUME_TAC THENL
     [MATCH_MP_TAC JFAC_NONZERO_UHP THEN ASM_MESON_TAC[SL2Z_DET_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN `eisenstein_e w (fractional_linear A z) =
        automorphy_factor A z pow w * eisenstein_e w z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[COMPLEX_POW_EQ_0] THEN
      MP_TAC(SPEC `w:num` EISNORM_MODULAR_FORM) THEN
      ASM_REWRITE_TAC[MODULAR_FORM_LEVEL_ONE; SLASH_APPLY] THEN
      DISCH_THEN(MP_TAC o SPECL [`A:mat2`; `z:complex`] o
                 CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `modular_discriminant (fractional_linear A z) =
        automorphy_factor A z pow 12 * modular_discriminant z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[COMPLEX_POW_EQ_0] THEN
      MP_TAC(MATCH_MP CUSP_FORM_IMP_MODULAR_FORM DELTA_CUSP_FORM) THEN
      REWRITE_TAC[MODULAR_FORM_LEVEL_ONE; SLASH_APPLY] THEN
      DISCH_THEN(MP_TAC o SPECL [`A:mat2`; `z:complex`] o
                 CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SLASH_APPLY; COMPLEX_POW_MUL; COMPLEX_POW_POW] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[COMPLEX_POW_ADD] THEN
    SUBGOAL_THEN `~(automorphy_factor A z pow k = Cx(&0)) /\
        ~(automorphy_factor A z pow w = Cx(&0)) /\
                  ~(modular_discriminant z pow m = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; ALL_TAC]
     THEN
    SPEC_TAC(`automorphy_factor A z pow k`,`a:complex`) THEN
    SPEC_TAC(`automorphy_factor A z pow w`,`b:complex`) THEN
    SPEC_TAC(`modular_discriminant z pow m`,`c:complex`) THEN
    CONV_TAC COMPLEX_FIELD) in
  let QAL_SUBFIELD_CLOSED = prove
   (`!s x y. x IN ring_carrier(subfield_generated complex_ring s) /\
             y IN ring_carrier(subfield_generated complex_ring s)
             ==> x + y IN ring_carrier(subfield_generated complex_ring s) /\
                 x - y IN ring_carrier(subfield_generated complex_ring s) /\
                 x * y IN ring_carrier(subfield_generated complex_ring s)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `s:complex->bool`]
      SUBFIELD_SUBFIELD_GENERATED) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
    MAP_EVERY (fun th ->
      MP_TAC(ISPECL [`complex_ring`;
        `ring_carrier(subfield_generated complex_ring s)`;
        `x:complex`; `y:complex`] th))
     [IN_SUBFIELD_ADD; IN_SUBFIELD_SUB; IN_SUBFIELD_MUL] THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; ring_sub; GSYM complex_sub] THEN
    SIMP_TAC[]) in
  let QAL_SLASH_PERIODIC = prove
   (`!M p k (f:complex->complex) g z.
       modular_form k (congruence_subgroup_1 (M * p)) f /\
           g IN congruence_subgroup_0 M /\ z IN upper_halfplane
       ==> modular_slash (&k) g f (z + Cx(&p)) = modular_slash (&k) g f z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(g:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `?X. X IN congruence_subgroup_1 (M * p) /\
                      ring_matrix_mul integer_ring g
                          (ring_mat2 (&1) (&p) (&0) (&1):mat2) =
                              ring_matrix_mul integer_ring X g`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(g:mat2) IN congruence_subgroup_0 M` THEN
      SPEC_TAC(`g:mat2`,`g:mat2`) THEN
      REWRITE_TAC[FORALL_MAT2; CONGRUENCE_SUBGROUP_1_ALT;
                  CONGRUENCE_SUBGROUP_0_ALT; MODULAR_GROUP_CARRIER;
                  IN_ELIM_THM; RING_MAT2_COMPONENT;
                  INTEGER_MATRIX_DET_MAT2;
                  INTEGER_MATRIX_MUL_MAT2; 
                  GSYM INT_OF_NUM_MUL] THEN
      MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
      STRIP_TAC THEN
      EXISTS_TAC
      `(ring_mat2 (&1 - a * &p * c) (a * a * &p) (--(c * c * &p))
        (&1 + a * &p * c):mat2)` THEN
      REWRITE_TAC[RING_MAT2_COMPONENT; INTEGER_MATRIX_DET_MAT2;
                  INTEGER_MATRIX_MUL_MAT2;
                  injectivity "mat2"] THEN
      REPEAT CONJ_TAC THEN
      FIRST
       [UNDISCH_TAC `(a:int) * d - b * c = &1` THEN CONV_TAC INT_RING;
        CONV_TAC INT_RING;
        UNDISCH_TAC `(&M:int) divides c` THEN CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    SUBGOAL_THEN `z + Cx(&p) =
        fractional_linear (ring_mat2 (&1) (&p) (&0) (&1):mat2) z` SUBST1_TAC
        THENL
     [REWRITE_TAC[FRACTIONAL_LINEAR_TRANSLATION; int_of_num_th]; ALL_TAC] THEN
    SUBGOAL_THEN `modular_slash (&k) g f
        (fractional_linear (ring_mat2 (&1) (&p) (&0) (&1):mat2) z) =
                  modular_slash (&k) (ring_mat2 (&1) (&p) (&0) (&1):mat2)
                      (modular_slash (&k) g f) z` SUBST1_TAC THENL
     [REWRITE_TAC[SLASH_APPLY; AUTOMORPHY_FACTOR_TRANSLATION; COMPLEX_POW_ONE;
                  COMPLEX_INV_1;
                  COMPLEX_MUL_LID];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`k:num`; `g:mat2`; `(ring_mat2 (&1) (&p) (&0) (&1):mat2)`;
            `f:complex->complex`;
                   `z:complex`] SLASH_MUL_SL2Z) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:num`; `X:mat2`; `g:mat2`; `f:complex->complex`;
                   `z:complex`] SLASH_MUL_SL2Z) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[GAMMA1_SUBSET_GAMMA0; GAMMA0_SUBSET_SL2Z; SUBSET];
      DISCH_THEN SUBST1_TAC] THEN
    ONCE_REWRITE_TAC[SLASH_APPLY] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (can (find_term ((=) `modular_form`)) o
                                  concl)) THEN
    REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN
    DISCH_THEN(MP_TAC o SPECL [`X:mat2`; `fractional_linear g z`] o
               CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS;
                 COMPLEX_MUL_LID]) in
  let QAL_EISNORM_QCOEFF_RATIONAL = prove
   (`!w n. 4 <= w /\ EVEN w
           ==> ?r. rational r /\ qcoefficient (&1) (eisenstein_e w) n = Cx r`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[QCOEFF_EISNORM_BERNOULLI] THEN
    COND_CASES_TAC THENL
     [EXISTS_TAC `&1:real` THEN REWRITE_TAC[RATIONAL_CLOSED];
      EXISTS_TAC `--(&2 * &w) / bernoulli w (&0) *
          &(divisor_sum (w - 1) n)` THEN
      REPEAT(FIRST[MATCH_ACCEPT_TAC QAL_BERNOULLI_RATIONAL; REFL_TAC;
                   MATCH_ACCEPT_TAC(CONJUNCT1 RATIONAL_CLOSED); CONJ_TAC;
                   MATCH_MP_TAC(el 4 (CONJUNCTS RATIONAL_CLOSED));
                   MATCH_MP_TAC(el 5 (CONJUNCTS RATIONAL_CLOSED));
                   MATCH_MP_TAC(el 7 (CONJUNCTS RATIONAL_CLOSED))])]) in
  let QAL_MF_GAMMA1_FACTS = prove
   (`!k N (f:complex->complex).
       modular_form k (congruence_subgroup_1 N) f
       ==> f holomorphic_on upper_halfplane /\
           (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
           bounded_at_infinity f`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
             [`k:num`; `congruence_subgroup_1 N`; `f:complex->complex`;
              `1:num`;
                     `z:complex`] MODULAR_FORM_TPOW_PERIODIC) THEN
      ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION];
      SUBGOAL_THEN `f =
          modular_slash (&k) (ring_mat2 (&1) (&0) (&0) (&1):mat2) f` SUBST1_TAC
          THENL
       [REWRITE_TAC[FUN_EQ_THM; SLASH_TPOW; int_of_num_th; COMPLEX_ADD_RID];
        FIRST_X_ASSUM(MP_TAC o
                      REWRITE_RULE[MODULAR_FORM_ALT; modular_form_mult])
            THEN
        SIMP_TAC[MODULAR_GROUP_TRANSLATION]]]) in
  let QAL_ADJOIN_UE = prove
   (`!M p k w m (f:complex->complex) g n.
       ~(M = 0) /\ prime p /\ ~(p divides M) /\
       k + w = 12 * m /\ 4 <= w /\ EVEN w /\
       modular_form k (congruence_subgroup_1 (M * p)) f /\
       (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r) /\
       g IN congruence_subgroup_0 M /\ (&p:int) divides g$2$2
       ==> qcoefficient (&p) (\z. modular_slash (&k) g f z * eisenstein_e w z)
           n IN
           ring_carrier(subfield_generated complex_ring
                          {cexp(Cx(&2) * Cx pi * ii / Cx(&p))})`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(g:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QAL_MF_GAMMA1_FACTS) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[MODULAR_FORM_ALT; modular_form_mult] o
      check (can (find_term ((=) `modular_form`)) o concl)) THEN
    MP_TAC(SPEC `w:num` EISNORM_MODULAR_FORM) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      MATCH_MP MODULAR_FORM_SL2Z_PERIODIC_BOUNDED) THEN
    SUBGOAL_THEN `modular_discriminant holomorphic_on
        upper_halfplane` ASSUME_TAC THENL
     [MESON_TAC[MODULAR_FORM_HOLOMORPHIC; CUSP_FORM_IMP_MODULAR_FORM;
                DELTA_CUSP_FORM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!B z. B IN group_carrier modular_group /\ z IN upper_halfplane
            ==>
            (f(fractional_linear B z) *
             eisenstein_e w (fractional_linear B z) /
                 modular_discriminant (fractional_linear B z) pow m) *
                     modular_discriminant z pow m =
                modular_slash (&k) B f z * eisenstein_e w z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`k:num`; `w:num`; `m:num`; `f:complex->complex`;
                    `B:mat2`; `z:complex`] QAL_G_MOEBIUS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `~(modular_discriminant z pow m = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; ALL_TAC]
       THEN
      SPEC_TAC(`modular_discriminant z pow m`,`c:complex`) THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&p) (\z. modular_slash (&k) g f z * eisenstein_e w z) =
      qcoefficient (&p) (\z. (\z. (f:complex->complex) z * eisenstein_e w z /
                            modular_discriminant z pow m)
                                (fractional_linear g z) *
                                modular_discriminant z pow m)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      BETA_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC QEXPANSION_COEFF_COMP_SMUL_MEM_ADJOIN_EXP_OF_GAMMA1_MUL THEN
    EXISTS_TAC `M:num` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN BETA_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[ETA_AX]; MATCH_MP_TAC HOLOMORPHIC_ON_DIV] THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_POW; ETA_AX; COMPLEX_POW_EQ_0;
                   MODULAR_DISCRIMINANT_NONZERO];
      MAP_EVERY X_GEN_TAC [`C:mat2`; `z:complex`] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`k:num`; `w:num`; `m:num`; `f:complex->complex`;
                    `C:mat2`; `z:complex`] QAL_G_MOEBIUS) THEN
      ANTS_TAC THENL
       [ASM_MESON_TAC[GAMMA1_SUBSET_GAMMA0; GAMMA0_SUBSET_SL2Z; SUBSET];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LID];
      X_GEN_TAC `B:mat2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\z.
        ((f:complex->complex)(fractional_linear B z) *
         eisenstein_e w (fractional_linear B z) /
              modular_discriminant (fractional_linear B z) pow m) *
                  modular_discriminant z pow m`;
        `\z. modular_slash (&k) B (f:complex->complex) z * eisenstein_e w z`]
       BOUNDED_AT_INFINITY_EQ) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN ASM_SIMP_TAC[ETA_AX];
      X_GEN_TAC `j:num` THEN
      SUBGOAL_THEN
       `qcoefficient (&1)
           (\z. (f z * eisenstein_e w z / modular_discriminant z pow m) *
                         modular_discriminant z pow m) =
        qcoefficient (&1) (\z. (f:complex->complex) z * eisenstein_e w z)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        BETA_TAC THEN
        SUBGOAL_THEN `~(modular_discriminant z pow m = Cx(&0))` MP_TAC THENL
         [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; ALL_TAC]
         THEN
        SPEC_TAC(`modular_discriminant z pow m`,`c:complex`) THEN
        CONV_TAC COMPLEX_FIELD;
        ALL_TAC] THEN
      SPEC_TAC(`j:num`,`j:num`) THEN MATCH_MP_TAC QAL_QCOEFF_MUL_RATIONAL THEN
      ASM_SIMP_TAC[QAL_EISNORM_QCOEFF_RATIONAL; ETA_AX]]) in
  let QAL_QCOEFF_DILATE_WIDTH = prove
   (`!p (h:complex->complex).
       ~(p = 0) /\ h holomorphic_on upper_halfplane /\
       (!z. z IN upper_halfplane ==> h(z + Cx(&p)) = h z) /\
           bounded_at_infinity h
       ==> qcoefficient (&1)
           (\z. h(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z)) =
           qcoefficient (&p) h`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[MOEBIUS_HECKE_DIAG_MATRIX] THEN
    MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `nome (&1) z = nome (&p) (Cx(&p) * z)` SUBST1_TAC THENL
     [REWRITE_TAC[nome] THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`&p:real`; `h:complex->complex`] QCOEFF) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
    ASM_MESON_TAC[IN_UPPER_HALFPLANE]) in
  let QAL_VSUM_IN = prove
   (`!(S:complex->bool) s (f:num->complex).
       Cx(&0) IN S /\
       (!x y. x IN S /\ y IN S ==> x + y IN S /\ x - y IN S /\ x * y IN S) /\
       FINITE s /\ (!i. i IN s ==> f i IN S)
       ==> vsum s f IN S`,
    GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REPEAT DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; IN_INSERT] THEN ASM_MESON_TAC[]) in
  let QAL_QCOEFF_DIV_IN = prove
   (`!h (u:complex->complex) (e:complex->complex) (S:complex->bool).
       &0 < h /\
       u holomorphic_on upper_halfplane /\
           (!z. z IN upper_halfplane ==> u(z + Cx h) = u z) /\
       bounded_at_infinity u /\
       e holomorphic_on upper_halfplane /\
           (!z. z IN upper_halfplane ==> e(z + Cx h) = e z) /\
       bounded_at_infinity e /\
       qcoefficient h e 0 = Cx(&1) /\ (!n. qcoefficient h e n IN S) /\
       (!n. qcoefficient h (\z. u z * e z) n IN S) /\ Cx(&0) IN S /\
       (!x y. x IN S /\ y IN S ==> x + y IN S /\ x - y IN S /\ x * y IN S)
       ==> !n. qcoefficient h u n IN S`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n. qcoefficient h (\z. u z * e z) n =
                      vsum(0..n)
                          (\i. qcoefficient h u i * qcoefficient h e (n - i))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:real`; `u:complex->complex`; `e:complex->complex`;
                     `qcoefficient h (u:complex->complex)`;
                     `qcoefficient h (e:complex->complex)`] QCOEFF_MUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[QCOEFF]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC num_WF THEN INDUCT_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `qcoefficient h (u:complex->complex) 0 =
          qcoefficient h (\z. u z * e z)
          0`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[VSUM_SING_NUMSEG; SUB_REFL; COMPLEX_MUL_RID];
        REWRITE_TAC[ASSUME `!n. qcoefficient h
                    (\z. (u:complex->complex) z * e z) n
            IN S`]];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient h u (SUC n) =
      qcoefficient h (\z. u z * e z) (SUC n) -
      vsum(0..n) (\i. qcoefficient h u i * qcoefficient h e (SUC n - i))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0; SUB_REFL; COMPLEX_MUL_RID] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `vsum(0..n)
        (\i. qcoefficient h (u:complex->complex) i * qcoefficient h e
        (SUC n - i)) IN S` ASSUME_TAC THENL
     [MATCH_MP_TAC QAL_VSUM_IN THEN ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LT_SUC_LE];
      ALL_TAC] THEN
    MP_TAC(SPECL [`qcoefficient h (\z. (u:complex->complex) z * e z) (SUC n)`;
                  `vsum(0..n)
                      (\i. qcoefficient h (u:complex->complex) i *
                       qcoefficient h
                      e (SUC n - i))`] (ASSUME `!x y. x IN S /\ y IN S ==> x +
                          y IN S /\ x - y IN S /\ x * (y:complex) IN S`)) THEN
    MP_TAC(SPEC `SUC n`
           (ASSUME `!n. qcoefficient h (\z. (u:complex->complex) z * e
        z) n IN S`)) THEN
    UNDISCH_TAC `vsum(0..n)
        (\i. qcoefficient h (u:complex->complex) i * qcoefficient h e
        (SUC n - i)) IN S` THEN SMT_TAC[]) in
  prove
 (`!p M k (f:complex->complex) g (p0:(1->num)->int) n.
     prime p /\ ~(M = 0) /\ ~(p divides M) /\ EVEN k /\
     modular_form k (congruence_subgroup_1 (M * p)) f /\
         is_integral_qexp f p0 /\
     g IN congruence_subgroup_0 M /\ (&p:int) divides g$2$2
     ==> qcoefficient (&1)
         (\z. modular_slash (&k) g f
          (fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z)) n IN
         ring_carrier(subfield_generated complex_ring
                        {cexp(Cx(&2) * Cx pi * ii / Cx(&p))})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `?w m. 4 <= (w:num) /\ EVEN w /\ (k:num) + w = 12 * (m:num)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC [`12 * ((k:num) DIV 12 + 2) - k`;
                          `(k:num) DIV 12 + 2`] THEN
    ASM_REWRITE_TAC[EVEN_SUB; EVEN_MULT; ARITH] THEN
    MP_TAC(SPECL [`k:num`; `12:num`] DIVISION) THEN
    SPEC_TAC(`(k:num) DIV 12`,`q:num`) THEN
    SPEC_TAC(`(k:num) MOD 12`,`r:num`) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_slash (&k) g (f:complex->complex) holomorphic_on upper_halfplane /\
    (!z. z IN upper_halfplane
     ==> modular_slash (&k) g f (z + Cx(&p)) = modular_slash (&k) g f z) /\
    bounded_at_infinity (modular_slash (&k) g f)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_SIMP_TAC[SL2Z_DET_POS] THEN
      ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`M:num`; `p:num`; `k:num`; `f:complex->complex`;
                    `g:mat2`; `z:complex`] QAL_SLASH_PERIODIC) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `modular_form k (congruence_subgroup_1 (M * p)) f` THEN
      REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC `w:num` EISNORM_MODULAR_FORM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP MODULAR_FORM_SL2Z_PERIODIC_BOUNDED) THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane
      ==> eisenstein_e w (z + Cx(&p)) = eisenstein_e w z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
           [`w:num`; `group_carrier modular_group`; `eisenstein_e w`; `p:num`;
            `z:complex`]
      MODULAR_FORM_TPOW_PERIODIC) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&1:real`; `eisenstein_e w`; `p:num`] QCOEFF_NAT_MUL_WIDTH)
  THEN
  ASM_REWRITE_TAC[REAL_LT_01; REAL_MUL_RID] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. ?r. rational r /\
      qcoefficient (&1) f n = Cx r` ASSUME_TAC THENL
   [UNDISCH_TAC `is_integral_qexp f p0` THEN REWRITE_TAC[IS_INTEGRAL_QEXP] THEN
    DISCH_TAC THEN X_GEN_TAC `j:num` THEN
    EXISTS_TAC `real_of_int((p0:(1->num)->int) (\i:1. (j:num)))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(el 1 (CONJUNCTS RATIONAL_CLOSED)) THEN
    REWRITE_TAC[INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `modular_slash (&k) g (f:complex->complex)`]
    QAL_QCOEFF_DILATE_WIDTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
         [`&p:real`; `modular_slash (&k) g (f:complex->complex)`; `eisenstein_e
          w`;
    `ring_carrier(subfield_generated complex_ring
                    {cexp(Cx(&2) * Cx pi * ii / Cx(&p))})`]
    QAL_QCOEFF_DIV_IN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ];
      ASM_REWRITE_TAC[DIVIDES_0; DIV_0] THEN
      ASM_SIMP_TAC[QCOEFF_EISNORM; EISNCOEFF_0];
      X_GEN_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [MP_TAC(SPECL [`w:num`; `j DIV p`] QAL_EISNORM_QCOEFF_RATIONAL) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[G0R_RATIONAL_IN_SUBFIELD];
        MATCH_MP_TAC G0R_RATIONAL_IN_SUBFIELD THEN
        REWRITE_TAC[RATIONAL_CLOSED]];
      X_GEN_TAC `j:num` THEN
      MP_TAC(SPECL [`M:num`; `p:num`; `k:num`; `w:num`; `m:num`;
                    `f:complex->complex`; `g:mat2`; `j:num`] QAL_ADJOIN_UE) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC G0R_RATIONAL_IN_SUBFIELD THEN REWRITE_TAC[RATIONAL_CLOSED];
      SIMP_TAC[QAL_SUBFIELD_CLOSED]];
    SIMP_TAC[]]);;
