(* ========================================================================= *)
(* q-coefficients of a Gamma1(M p) form after a Gamma0(M) matrix lie in      *)
(* Q(zeta_p). Let p be a prime not dividing M, G holomorphic on the upper    *)
(* half plane and invariant under Gamma1(M p), with G(B z) * Delta^m         *)
(* bounded at infinity for every B in SL2(Z) and with rational width 1       *)
(* q-coefficients of G * Delta^m. If A is in Gamma0(M) and p divides its     *)
(* lower right entry, then the width p q-coefficients of G(A z) *            *)
(* Delta^m lie in Q(zeta_p), zeta_p = cexp(2 pi i / p).                      *)
(*                                                                           *)
(* Route: as GAMMA0_DVD_MOEBIUS_QCOEFF_RATIONAL (FLT/mf_qcoeffdvd.ml). The   *)
(* width M p coefficients of G * Delta^m are rational (QHQ_QN_RAT); for s    *)
(* coprime to M p with s == 1 (mod p) and a ring homomorphism sg of K =      *)
(* Q(zeta_(M p)) with sg zeta = zeta^s, SL2Z_MOD_SURJECTIVE gives A' with    *)
(* diag(1,s) A' == A diag(1,s) (mod M p) and A' A^-1 in Gamma1(M p)          *)
(* (QHQ_TWIST);                                                              *)
(* GAMMA_INVARIANT_QCOEFF_GALOIS_TRANSPORT and G(A' z) = G(A z) show that sg *)
(* fixes the width M p coefficients of G(A z) * Delta^m, so they lie         *)
(* in Q(zeta_p) by COE_MEM_ADJOIN_EXP_OF_FORALL_RINGHOM_APPLY_EQ (QHQ_FIX);  *)
(* A T^p A^-1 lies in Gamma1(M p) (QHQ_T), so that function has period p     *)
(* (QHQ_PER) and QCOEFF_NAT_MUL_WIDTH gives the width p coefficients.        *)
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
needs "FLT/mf_cyclofixed.ml";;
needs "FLT/mf_gamma0counts.ml";;
needs "FLT/modcurve_levelfraction.ml";;
needs "FLT/mf_frickeorbit.ml";;
needs "FLT/uhp_monicrel.ml";;
needs "FLT/mf_levelfracstable.ml";;
needs "FLT/mf_qexp_rational.ml";;

(* ------------------------------------------------------------------------- *)
(* QEXPANSION_COEFF_COMP_SMUL_MEM_ADJOIN_EXP_OF_GAMMA1_MUL: G composed with  *)
(* the action of A is \z. G(fractional_linear A z), the width p coefficient  *)
(* is qcoefficient (&p), a rational coefficient is Cx r, and Q(zeta_p) is    *)
(* ring_carrier(subfield_generated complex_ring {zp}) with zp = cexp(Cx(&2)  *)
(* * Cx pi * ii / Cx(&p)). The helpers QHQ_ are local lets; QHQ_QN_RAT is a  *)
(* copy of the local let QP_QN_RAT of FLT/mf_qcoeffdvd.ml.                   *)
(* ------------------------------------------------------------------------- *)

let QEXPANSION_COEFF_COMP_SMUL_MEM_ADJOIN_EXP_OF_GAMMA1_MUL =
  let QHQ_QN_RAT = prove
   (`!N m (G:complex->complex) n.
          ~(N = 0) /\ G holomorphic_on upper_halfplane /\
          (!C z. C IN congruence_subgroup_1 N /\ z IN upper_halfplane
           ==> G(fractional_linear C z) = G z) /\
          bounded_at_infinity (\z. G z * modular_discriminant z pow m) /\
          (!n. ?r. rational r /\
           qcoefficient (&1) (\z. G z * modular_discriminant z pow
            m) n = Cx r)
          ==> ?r. rational r /\
              qcoefficient (&N) (\z. G z * modular_discriminant z pow
            m) n = Cx r`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!z. z IN upper_halfplane
        ==> (G:complex->complex)(z + Cx(&1)) = G z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
                    [`(ring_mat2 (&1) (&1) (&0) (&1):mat2)`; `z:complex`]) THEN
      ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION;
                      FRACTIONAL_LINEAR_TRANSLATION;
                      int_of_num_th];
      ALL_TAC] THEN
    SUBGOAL_THEN `modular_form (m * 12) (group_carrier modular_group)
        (\z. modular_discriminant z pow m)`
    MP_TAC THENL
     [MATCH_MP_TAC MODULAR_FORM_POW THEN
      SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; DELTA_CUSP_FORM];
      ALL_TAC] THEN
    REWRITE_TAC[MODULAR_FORM_LEVEL_ONE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!z. z IN upper_halfplane
        ==> modular_discriminant(z + Cx(&1)) pow m =
      modular_discriminant z pow m`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
                    [`(ring_mat2 (&1) (&1) (&0) (&1):mat2)`; `z:complex`]) THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION; SLASH_TPOW; int_of_num_th];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`&1:real`; `\z. (G:complex->complex) z *
            modular_discriminant z pow m`;
                   `N:num`] QCOEFF_NAT_MUL_WIDTH) THEN
    ASM_REWRITE_TAC[REAL_MUL_RID; REAL_LT_01] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX];
        ASM_SIMP_TAC[]];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `n DIV N`) THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `&0:real` THEN REWRITE_TAC[RATIONAL_NUM]]) in
  let QHQ_T = prove
   (`!M p A.
       A IN congruence_subgroup_0 M
       ==> ring_matrix_mul integer_ring
           (ring_matrix_mul integer_ring A
            (ring_mat2 (&1) (&p) (&0) (&1):mat2))
               (mat2_adj A) IN
           congruence_subgroup_1 (M * p)`,
    REWRITE_TAC[FORALL_MAT2; INTEGER_MATRIX_MUL_MAT2; mat2_adj;
                IN_CONGRUENCE_SUBGROUP_0_MAT2;
      IN_GAMMA1; GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INTEGER_RULE) in
  let QHQ_PER = prove
   (`!M p m (G:complex->complex) A.
       G holomorphic_on upper_halfplane /\
       (!C z. C IN congruence_subgroup_1 (M * p) /\ z IN upper_halfplane
        ==> G(fractional_linear C z) = G z) /\
       A IN congruence_subgroup_0 M
       ==> (\z. G(fractional_linear A z) * modular_discriminant z pow m)
           holomorphic_on
           upper_halfplane /\
           (!z. z IN upper_halfplane
                ==> G(fractional_linear A (z + Cx(&p))) *
                    modular_discriminant(z + Cx(&p)) pow m =
                    G(fractional_linear A z) * modular_discriminant z pow m)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `!z. z IN upper_halfplane
        ==> fractional_linear A z IN upper_halfplane` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[IN_SL2Z_DET; INT_ARITH `&0:int < &1`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!B C w. B IN group_carrier modular_group /\
         C IN group_carrier modular_group /\ w IN upper_halfplane
              ==> fractional_linear (ring_matrix_mul integer_ring B C) w =
                  fractional_linear B (fractional_linear C w)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
      ASM_SIMP_TAC[IN_SL2Z_DET; INT_ARITH `~(&1:int = &0) /\ &0:int < &1`];
      ALL_TAC] THEN
    SUBGOAL_THEN `modular_form (m * 12) (group_carrier modular_group)
        (\z. modular_discriminant z pow m)`
    MP_TAC THENL
     [MATCH_MP_TAC MODULAR_FORM_POW THEN
      SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; DELTA_CUSP_FORM];
      ALL_TAC] THEN
    REWRITE_TAC[MODULAR_FORM_LEVEL_ONE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dhol")
      (CONJUNCTS_THEN2 (LABEL_TAC "dinv") ASSUME_TAC)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_MOEBIUS_COMPOSE THEN
        ASM_SIMP_TAC[IN_SL2Z_DET; INT_ARITH `&0:int < &1`];
        USE_THEN "dhol" ACCEPT_TAC];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN BINOP_TAC THENL
       [SUBGOAL_THEN
         `fractional_linear A (z + Cx(&p)) =
          fractional_linear
              (ring_matrix_mul integer_ring
               (ring_matrix_mul integer_ring A
                (ring_mat2 (&1) (&p) (&0) (&1):mat2))
                   (mat2_adj A))
                  (fractional_linear A z)`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MODULAR_GROUP_TRANSLATION;
                       MAT2_ADJ_IN_SL2Z;
                       MOEBIUS_ADJ_INVERSE] THEN
          REWRITE_TAC[FRACTIONAL_LINEAR_TRANSLATION; int_of_num_th];
          ALL_TAC] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[QHQ_T];
        USE_THEN "dinv"
        (MP_TAC o SPECL [`(ring_mat2 (&1) (&p) (&0) (&1):mat2)`; `z:complex`])
        THEN
        REWRITE_TAC[MODULAR_GROUP_TRANSLATION; SLASH_TPOW; int_of_num_th] THEN
        ASM_REWRITE_TAC[]]]) in
  let QHQ_TWIST = prove
   (`!M p s A.
       coprime(s,M * p) /\ (s == 1) (mod p) /\
       A IN congruence_subgroup_0 M /\ (&p:int) divides A$2$2
       ==> ?A'. A' IN group_carrier modular_group /\
                (&(M * p):int) divides (A'$1$1 - A$1$1) /\
                (&(M * p):int) divides (A'$1$2 - &s * A$1$2) /\
                (&(M * p):int) divides (&s * A'$2$1 - A$2$1) /\
                (&(M * p):int) divides (&s * A'$2$2 - &s * A$2$2) /\
                ring_matrix_mul integer_ring A' (mat2_adj A) IN
                    congruence_subgroup_1 (M * p)`,
    REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC [`M:num`; `p:num`; `s:num`; `a:int`; `b:int`;
      `c:int`; `d:int`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `?t:int. (&s * t == &1) (mod &(M * p))` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `coprime(s:num,M * p)` THEN REWRITE_TAC[num_coprime] THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o
      check (fun th -> concl th = `coprime(s:num,M * p)`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[num_congruent]) THEN
    MP_TAC(SPECL [`(M:num) * p`; `a:int`; `&s * b:int`; `t * c:int`; `d:int`]
      SL2Z_MOD_SURJECTIVE) THEN
    ANTS_TAC THENL
     [POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:mat2` MP_TAC) THEN
    SPEC_TAC(`B:mat2`,`B:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
    STRIP_TAC THEN EXISTS_TAC `(ring_mat2 a' b' c' d':mat2)` THEN
    ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT;
                    INTEGER_MATRIX_MUL_MAT2;
      mat2_adj; IN_GAMMA1; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_MUL]) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    REPEAT CONJ_TAC THEN POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC INTEGER_RULE) in
  let QHQ_FIX = prove
   (`!M p m (G:complex->complex) A n.
       ~(M = 0) /\ prime p /\ G holomorphic_on upper_halfplane /\
       (!C z. C IN congruence_subgroup_1 (M * p) /\ z IN upper_halfplane
        ==> G(fractional_linear C z) = G z) /\
       (!B. B IN group_carrier modular_group
            ==> bounded_at_infinity
                (\z. G(fractional_linear B z) * modular_discriminant z pow m))
                    /\
       (!n. ?r. rational r /\
                qcoefficient (&1) (\z. G z * modular_discriminant z pow m) n =
                    Cx r) /\
       A IN congruence_subgroup_0 M /\ (&p:int) divides A$2$2
       ==> qcoefficient (&(M * p))
           (\z. G(fractional_linear A z) * modular_discriminant z pow m)
           n IN
           ring_carrier(subfield_generated complex_ring
                          {cexp(Cx(&2) * Cx pi * ii / Cx(&p))})`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `bounded_at_infinity (\z. (G:complex->complex) z *
      modular_discriminant z pow m)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `(ring_matrix_1 integer_ring:mat2)`) THEN
      REWRITE_TAC[MAT2_ID_IN_SL2Z; FRACTIONAL_LINEAR_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `~(M * p = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `!C z. C IN principal_congruence_subgroup (M * p) /\
        z IN upper_halfplane
                        ==> (G:complex->complex)(fractional_linear C z) = G z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `(M:num) * p` GAMMAN_SUBSET_GAMMA1) THEN
      REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. ?r. rational r /\
                    qcoefficient (&(M * p)) (\z. (G:complex->complex) z *
                      modular_discriminant z pow m) n = Cx r`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC QHQ_QN_RAT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!z. z IN upper_halfplane
        ==> fractional_linear A z IN upper_halfplane` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[IN_SL2Z_DET; INT_ARITH `&0:int < &1`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!B C w. B IN group_carrier modular_group /\
         C IN group_carrier modular_group /\ w IN upper_halfplane
              ==> fractional_linear (ring_matrix_mul integer_ring B C) w =
                  fractional_linear B (fractional_linear C w)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
      ASM_SIMP_TAC[IN_SL2Z_DET; INT_ARITH `~(&1:int = &0) /\ &0:int < &1`];
      ALL_TAC] THEN
    MATCH_MP_TAC(SPECL [`(M:num) * p`; `p:num`]
      COE_MEM_ADJOIN_EXP_OF_FORALL_RINGHOM_APPLY_EQ) THEN
    ASM_REWRITE_TAC[NUMBER_RULE `(p:num) divides M * p`] THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`(M:num) * p`; `m:num`; `G:complex->complex`; `1:num`;
        `\x:complex. x`; `A:mat2`; `A:mat2`]
        GAMMA_INVARIANT_QCOEFF_GALOIS_TRANSPORT) THEN
      ASM_REWRITE_TAC[COPRIME_1; RING_HOMOMORPHISM_INCLUSION; COMPLEX_POW_1;
        INT_MUL_LID; INT_SUB_REFL; INT_DIVIDES_0] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:num`; `sg:complex->complex`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `p:num`; `s:num`; `A:mat2`] QHQ_TWIST) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `A':mat2` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`(M:num) * p`; `m:num`; `G:complex->complex`; `s:num`;
      `sg:complex->complex`; `A:mat2`; `A':mat2`]
      GAMMA_INVARIANT_QCOEFF_GALOIS_TRANSPORT) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `fractional_linear A' z =
         fractional_linear (ring_matrix_mul integer_ring A' (mat2_adj A))
             (fractional_linear A z)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[MAT2_ADJ_IN_SL2Z; MOEBIUS_ADJ_INVERSE]; ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `congruence_subgroup_1 (M * p)`)) (concl th))) THEN
    ASM_SIMP_TAC[]) in
  prove
   (`!M p m (G:complex->complex) A n.
       ~(M = 0) /\ prime p /\ ~(p divides M) /\
           G holomorphic_on upper_halfplane /\
       (!C z. C IN congruence_subgroup_1 (M * p) /\ z IN upper_halfplane
        ==> G(fractional_linear C z) = G z) /\
       (!B. B IN group_carrier modular_group
            ==> bounded_at_infinity
                (\z. G(fractional_linear B z) * modular_discriminant z pow m))
                    /\
       (!n. ?r. rational r /\
                qcoefficient (&1) (\z. G z * modular_discriminant z pow m) n =
                    Cx r) /\
       A IN congruence_subgroup_0 M /\ (&p:int) divides A$2$2
       ==> qcoefficient (&p)
           (\z. G(fractional_linear A z) * modular_discriminant z pow m) n IN
           ring_carrier(subfield_generated complex_ring
                          {cexp(Cx(&2) * Cx pi * ii / Cx(&p))})`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `p:num`; `m:num`; `G:complex->complex`; `A:mat2`]
      QHQ_PER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`&p:real`;
      `\z. (G:complex->complex)(fractional_linear A z) *
          modular_discriminant z pow m`; `M:num`]
      QCOEFF_NAT_MUL_WIDTH) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(M:num) * n`) THEN
    REWRITE_TAC[NUMBER_RULE `(M:num) divides M * n`; REAL_OF_NUM_MUL] THEN
    MP_TAC(SPECL [`M:num`; `n:num`] DIV_MULT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC QHQ_FIX THEN ASM_REWRITE_TAC[]);;
