(* ========================================================================= *)
(* Atkin-Lehner slashes of modular forms for Gamma1(M) meet Gamma0(M l):     *)
(* modularity, integrality up to a nonzero integer, and the upper-left       *)
(* diamond relation for Gamma1(M p).                                         *)
(*                                                                           *)
(* For g in Gamma0(M) with l | d(g) and D = diag(l,1), z |-> (f|_k g)(D z)   *)
(* is again a form for Gamma1(M) meet Gamma0(M l) (the helper                *)
(* MODULAR_FORM_ATKINLEHNERSLASH_GAMMA1_INTER_GAMMA0: g D conjugates the     *)
(* group into itself); for p prime not dividing M this group is Gamma1(M)    *)
(* meet Gamma0(p). For even k and f with integral q-expansion the width-l    *)
(* coefficients of (G o g) Delta^m are rational                              *)
(* (GAMMA0_DVD_MOEBIUS_QCOEFF_RATIONAL of FLT/mf_qcoeffdvd.ml, G = f E_w /   *)
(* Delta^m), so dividing by E_w and dilating gives rational width-1          *)
(* coefficients, and GAMMA1_INTEGRAL_QEXP_CMUL_OF_RATIONAL_QCOEFF of         *)
(* FLT/mf_ratslash.ml clears the denominators. The diamond relation comes    *)
(* from an explicit C in Gamma1(M p) with e (g D) = C (g D) e'.              *)
(*                                                                           *)
(* The helpers QAI_ and the copied helpers QAL_ (local lets of               *)
(* FLT/modcurve_alslashp.ml and FLT/modcurve_alslashgal.ml) are local        *)
(* lets.                                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

(* Proved here: EXISTS_MODULARFORM_COE_EQ_ATKINLEHNERSLASH_X1X0_GAMMA0,
   EXISTS_ISINTEGRALQEXP_SMUL_ATKINLEHNERSLASH_OF_EVEN,
   ATKINLEHNERSLASH_SLASH_EQ_SLASH_UPPERLEFT_GAMMA1_MUL. *)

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
needs "100/fourier.ml";;
needs "FLT/mf_arith.ml";;
needs "FLT/mf_zetaeven.ml";;
needs "FLT/modcurve_x1.ml";;
needs "FLT/mf_gamma0counts.ml";;
needs "FLT/mf_gamma0funfield.ml";;
needs "FLT/mf_cyclorational.ml";;
needs "FLT/cyclotomicembed.ml";;
needs "FLT/modcurve_levelfraction.ml";;
needs "FLT/mf_frickeorbit.ml";;
needs "FLT/uhp_monicrel.ml";;
needs "FLT/mf_levelfracstable.ml";;
needs "FLT/mf_qcoeffadjoin.ml";;
needs "FLT/mf_qcoeffdvd.ml";;
needs "FLT/mf_ratslash.ml";;

let MODULAR_FORM_ATKINLEHNERSLASH_GAMMA1_INTER_GAMMA0 =
  let QAI_SLASH_COMP = prove
   (`!l k (g:mat2) (f:complex->complex).
          (\z. modular_slash (&k) g f
           (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) z)) =
          modular_slash (&k)
              (ring_matrix_mul integer_ring g
               (ring_mat2 (&l) (&0) (&0) (&1):mat2))
                  f`,
    REWRITE_TAC[FUN_EQ_THM; FORALL_MAT2; INTEGER_MATRIX_MUL_MAT2;
                SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2]
                THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_MUL_RID; INT_ADD_RID; INT_ADD_LID;
                INT_MUL_LZERO] THEN
    REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_LID; COMPLEX_ADD_RID; COMPLEX_DIV_1;
                COMPLEX_MUL_ASSOC]) in
  let QAI_CONJ = prove
   (`!M l g A.
       g IN congruence_subgroup_0 M /\ (&l:int) divides g$2$2 /\
       A IN congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l)
       ==> ?B. B IN
           congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l) /\
               ring_matrix_mul integer_ring
                   (ring_matrix_mul integer_ring g
                    (ring_mat2 (&l) (&0) (&0) (&1):mat2)) A =
               ring_matrix_mul integer_ring B
                   (ring_matrix_mul integer_ring g
                    (ring_mat2 (&l) (&0) (&0) (&1):mat2))`,
    REWRITE_TAC[FORALL_MAT2; IN_INTER] THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_1_ALT; CONGRUENCE_SUBGROUP_0_ALT;
                MODULAR_GROUP_CARRIER; IN_ELIM_THM; RING_MAT2_COMPONENT;
                INTEGER_MATRIX_DET_MAT2; INTEGER_MATRIX_MUL_MAT2;
                GSYM INT_OF_NUM_MUL] THEN
    MAP_EVERY X_GEN_TAC [`M:num`; `l:num`; `x:int`; `y:int`; `u:int`; `v:int`;
                         `a:int`; `b:int`; `c:int`; `d:int`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `?t:int. c = (&M * &l) * t` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_divides]; ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    EXISTS_TAC
     `(ring_mat2 ((x * a + y * (&M * t)) * v - (x * (&l * b) + y * d) * u)
       ((x * (&l * b) + y * d) * x - (x * a + y * (&M * t)) * y)
           ((u * a + v * (&M * t)) * v - (u * (&l * b) + v * d) * u)
               ((u * (&l * b) + v * d) * x - (u * a + v * (&M * t)) * y):mat2)`
               THEN
    REWRITE_TAC[IN_ELIM_THM; RING_MAT2_COMPONENT;
                INTEGER_MATRIX_DET_MAT2;
                INTEGER_MATRIX_MUL_MAT2; injectivity "mat2"] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [UNDISCH_TAC `(x:int) * v - y * u = &1` THEN
      UNDISCH_TAC `(a:int) * d - b * (&M * &l) * t = &1` THEN CONV_TAC INT_RING;
      MAP_EVERY UNDISCH_TAC
       [`(x:int) * v - y * u = &1`; `(&M:int) divides u`; `(&l:int) divides v`;
        `((a:int) == &1) (mod &M)`; `((d:int) == &1) (mod &M)`] THEN
      CONV_TAC INTEGER_RULE]) in
  prove
 (`!M l k (f:complex->complex) g.
     ~(l = 0) /\
         modular_form k
             (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l)) f /\
     g IN congruence_subgroup_0 M /\ (&l:int) divides g$2$2
     ==> modular_form k
         (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l))
           (\z. modular_slash (&k) g f
            (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[QAI_SLASH_COMP] THEN
  MP_TAC(ISPECL
         [`k:num`; `congruence_subgroup_1 M INTER
          congruence_subgroup_0 (M * l)`;
                 `congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l)`;
                 `ring_matrix_mul integer_ring (g:mat2)
                     (ring_mat2 (&l) (&0) (&0) (&1):mat2)`;
                     `f:complex->complex`]
         MODULAR_FORM_SLASH_CONJ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `ring_matrix_det integer_ring
      (ring_matrix_mul integer_ring g (ring_mat2 (&l) (&0) (&0) (&1):mat2)) =
          &l`
       SUBST1_TAC THENL
       [UNDISCH_TAC `(g:mat2) IN congruence_subgroup_0 M` THEN
        SPEC_TAC(`g:mat2`,`g:mat2`) THEN
        REWRITE_TAC[FORALL_MAT2; CONGRUENCE_SUBGROUP_0_ALT;
                    MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                    INTEGER_MATRIX_DET_MAT2;
                    INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
        CONV_TAC INT_RING;
        REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC];
      MESON_TAC[GAMMA1_SUBSET_GAMMA0; GAMMA0_SUBSET_SL2Z; SUBSET_TRANS;
                INTER_SUBSET];
      MESON_TAC[GAMMA1_SUBSET_GAMMA0; GAMMA0_SUBSET_SL2Z; SUBSET_TRANS;
                INTER_SUBSET];
      X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN MATCH_MP_TAC QAI_CONJ THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]]);;

let EXISTS_ISINTEGRALQEXP_SMUL_ATKINLEHNERSLASH_OF_EVEN =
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
  let QAI_SUB = prove
   (`!M l k (f:complex->complex).
       modular_form k
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l)) f
       ==> modular_form k (congruence_subgroup_1 (M * l)) f`,
    REWRITE_TAC[MODULAR_FORM_ALT] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `congruence_subgroup_1 M INTER
        congruence_subgroup_0 (M * l)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_INTER; CONGRUENCE_SUBGROUP_1_ALT;
                CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM;
                GSYM INT_OF_NUM_MUL] THEN
    MESON_TAC[INTEGER_RULE `!m l c:int. (m * l) divides c ==> m divides c`;
              INTEGER_RULE `!m l a b:int. (a == b) (mod (m * l))
                                          ==> (a == b) (mod m)`]) in
  let QAI_SLASH_PERIODIC = prove
   (`!M l k (f:complex->complex) g z.
       modular_form k
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l)) f /\
               g IN congruence_subgroup_0 M /\
       z IN upper_halfplane
       ==> modular_slash (&k) g f (z + Cx(&l)) = modular_slash (&k) g f z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(g:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `?X. X IN
        congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l) /\
                      ring_matrix_mul integer_ring g
                          (ring_mat2 (&1) (&l) (&0) (&1):mat2) =
                              ring_matrix_mul integer_ring X g`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(g:mat2) IN congruence_subgroup_0 M` THEN
      SPEC_TAC(`g:mat2`,`g:mat2`) THEN
      REWRITE_TAC[FORALL_MAT2; IN_INTER; CONGRUENCE_SUBGROUP_1_ALT;
                  CONGRUENCE_SUBGROUP_0_ALT; MODULAR_GROUP_CARRIER;
                  IN_ELIM_THM;
                  RING_MAT2_COMPONENT; INTEGER_MATRIX_DET_MAT2;
                  INTEGER_MATRIX_MUL_MAT2;
                  GSYM INT_OF_NUM_MUL] THEN
      MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
      STRIP_TAC THEN
      EXISTS_TAC
      `(ring_mat2 (&1 - a * &l * c) (a * a * &l) (--(c * c * &l))
        (&1 + a * &l * c):mat2)` THEN
      REWRITE_TAC[RING_MAT2_COMPONENT; INTEGER_MATRIX_DET_MAT2;
                  INTEGER_MATRIX_MUL_MAT2;
                  injectivity "mat2"] THEN
      REPEAT CONJ_TAC THEN
      FIRST
       [UNDISCH_TAC `(a:int) * d - b * c = &1` THEN CONV_TAC INT_RING;
        CONV_TAC INT_RING;
        UNDISCH_TAC `(&M:int) divides c` THEN CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    SUBGOAL_THEN `z + Cx(&l) =
        fractional_linear (ring_mat2 (&1) (&l) (&0) (&1):mat2) z` SUBST1_TAC
        THENL
     [REWRITE_TAC[FRACTIONAL_LINEAR_TRANSLATION; int_of_num_th]; ALL_TAC] THEN
    SUBGOAL_THEN `modular_slash (&k) g f
        (fractional_linear (ring_mat2 (&1) (&l) (&0) (&1):mat2) z) =
                  modular_slash (&k) (ring_mat2 (&1) (&l) (&0) (&1):mat2)
                      (modular_slash (&k) g f) z` SUBST1_TAC THENL
     [REWRITE_TAC[SLASH_APPLY; AUTOMORPHY_FACTOR_TRANSLATION; COMPLEX_POW_ONE;
                  COMPLEX_INV_1;
                  COMPLEX_MUL_LID];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`k:num`; `g:mat2`; `(ring_mat2 (&1) (&l) (&0) (&1):mat2)`;
            `f:complex->complex`;
                   `z:complex`] SLASH_MUL_SL2Z) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:num`; `X:mat2`; `g:mat2`; `f:complex->complex`;
                   `z:complex`] SLASH_MUL_SL2Z) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[GAMMA1_SUBSET_GAMMA0; GAMMA0_SUBSET_SL2Z; SUBSET;
                    IN_INTER];
      DISCH_THEN SUBST1_TAC] THEN
    ONCE_REWRITE_TAC[SLASH_APPLY] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (can (find_term ((=) `modular_form`)) o
                                  concl)) THEN
    REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN
    DISCH_THEN(MP_TAC o SPECL [`X:mat2`; `fractional_linear g z`] o
               CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS;
                 COMPLEX_MUL_LID]) in
  let QAI_UE_RAT = prove
   (`!M l k w m (f:complex->complex) g n.
       ~(M = 0) /\ ~(l = 0) /\
       k + w = 12 * m /\ 4 <= w /\ EVEN w /\
       modular_form k
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l)) f /\
       (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r) /\
       g IN congruence_subgroup_0 M /\ (&l:int) divides g$2$2
       ==> ?r. rational r /\
               qcoefficient (&l)
                   (\z. modular_slash (&k) g f z * eisenstein_e w z) n =
                   Cx r`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(g:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    MP_TAC(SPECL [`k:num`; `(M:num) * (l:num)`; `f:complex->complex`]
      QAL_MF_GAMMA1_FACTS) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[QAI_SUB]; STRIP_TAC] THEN
    MP_TAC(ASSUME `modular_form k
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l)) f`)
           THEN
    REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN STRIP_TAC THEN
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
     `qcoefficient (&l) (\z. modular_slash (&k) g f z * eisenstein_e w z) =
      qcoefficient (&l) (\z. (\z. (f:complex->complex) z * eisenstein_e w z /
                            modular_discriminant z pow m)
                                (fractional_linear g z) *
                                modular_discriminant z pow m)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      BETA_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC GAMMA0_DVD_MOEBIUS_QCOEFF_RATIONAL THEN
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
      ASM_SIMP_TAC[COMPLEX_MUL_LID; IN_INTER];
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
  prove
 (`!M l k (f:complex->complex) (p0:(1->num)->int) g.
     ~(M = 0) /\ ~(l = 0) /\ EVEN k /\
     modular_form k
         (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l)) f /\
     is_integral_qexp f p0 /\ g IN congruence_subgroup_0 M /\
         (&l:int) divides g$2$2
     ==> ?D p1. ~(D = &0) /\
                is_integral_qexp
                 (\z. Cx(real_of_int D) *
                      modular_slash (&k) g f
                          (fractional_linear
                           (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                           z)) p1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(M:num) * (l:num)`; `k:num`;
    `\z. modular_slash (&k) g (f:complex->complex)
        (fractional_linear (ring_mat2 (&l) (&0) (&0) (&1):mat2) z)`]
    GAMMA1_INTEGRAL_QEXP_CMUL_OF_RATIONAL_QCOEFF) THEN
  CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN CONJ_TAC THENL
   [MATCH_MP_TAC QAI_SUB THEN
    MATCH_MP_TAC MODULAR_FORM_ATKINLEHNERSLASH_GAMMA1_INTER_GAMMA0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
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
     ==> modular_slash (&k) g f (z + Cx(&l)) = modular_slash (&k) g f z) /\
    bounded_at_infinity (modular_slash (&k) g f)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_SIMP_TAC[SL2Z_DET_POS] THEN
      ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`M:num`; `l:num`; `k:num`; `f:complex->complex`;
                    `g:mat2`; `z:complex`] QAI_SLASH_PERIODIC) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `modular_form k
          (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l)) f` THEN
      REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC `w:num` EISNORM_MODULAR_FORM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP MODULAR_FORM_SL2Z_PERIODIC_BOUNDED) THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane
      ==> eisenstein_e w (z + Cx(&l)) = eisenstein_e w z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
           [`w:num`; `group_carrier modular_group`; `eisenstein_e w`; `l:num`;
            `z:complex`]
      MODULAR_FORM_TPOW_PERIODIC) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&1:real`; `eisenstein_e w`; `l:num`] QCOEFF_NAT_MUL_WIDTH)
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
  MP_TAC(SPECL [`l:num`; `modular_slash (&k) g (f:complex->complex)`]
    QAL_QCOEFF_DILATE_WIDTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
         [`&l:real`; `modular_slash (&k) g (f:complex->complex)`; `eisenstein_e
          w`;
    `{z | ?r. rational r /\ z = Cx r}`] QAL_QCOEFF_DIV_IN) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ];
      ASM_REWRITE_TAC[DIVIDES_0; DIV_0] THEN
      ASM_SIMP_TAC[QCOEFF_EISNORM; EISNCOEFF_0];
      X_GEN_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [MP_TAC(SPECL [`w:num`; `j DIV l`] QAL_EISNORM_QCOEFF_RATIONAL) THEN
        ASM_REWRITE_TAC[];
        EXISTS_TAC `&0:real` THEN REWRITE_TAC[RATIONAL_CLOSED]];
      X_GEN_TAC `j:num` THEN
      MP_TAC(SPECL [`M:num`; `l:num`; `k:num`; `w:num`; `m:num`;
                    `f:complex->complex`; `g:mat2`; `j:num`] QAI_UE_RAT) THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `&0:real` THEN REWRITE_TAC[RATIONAL_CLOSED];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[GSYM CX_ADD; GSYM CX_SUB; GSYM CX_MUL; CX_INJ] THEN
      ASM_MESON_TAC[RATIONAL_CLOSED]];
    SIMP_TAC[]]);;
