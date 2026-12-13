(* ========================================================================= *)
(* Galois conjugates of the q-coefficients at the cusp S of a function G     *)
(* invariant under Gamma1(N) whose q-coefficients (times a power of Delta)   *)
(* are rational. For a field L with qbar_setting L and a ring homomorphism   *)
(* iota from L to the complex numbers, the width N q-coefficients of G(S z)  *)
(* Delta(z)^m are iota(a n) for some a n in L, and for an automorphism sigma *)
(* of L acting on the N-th roots of unity as x -> x^c, those of G(S(g z))    *)
(* Delta(z)^m are iota(sigma(a n)) for every g in SL2(Z) with N dividing     *)
(* b(g) and d(g) == c (mod N). Route: the transport                          *)
(* GAMMA_INVARIANT_QCOEFF_GALOIS_TRANSPORT (FLT/mf_qcoeffgalois.ml) with A   *)
(* = S, A' = T^(c(g) d(g)) S g and phi = iota o sigma o iota^-1 on           *)
(* Q(zeta_N), which lies in the image of iota because iota maps the N-th     *)
(* roots of unity of L onto those of the complex numbers. Qbar is a field L  *)
(* of type A ring with qbar_setting L, embedded by iota; q-expansions are    *)
(* qcoefficient at width h; rational coefficients are ?r. rational r /\ c =  *)
(* Cx r; S is ring_mat2 (&0) (-- &1) (&1) (&0).                              *)
(* ========================================================================= *)

needs "FLT/modcurve_levelfraction.ml";;
needs "FLT/mf_frickeorbit.ml";;
needs "FLT/mf_qcoeffwidth.ml";;
needs "FLT/uhp_monicrel.ml";;
needs "FLT/mf_levelfracstable.ml";;
needs "FLT/mf_cyclorational.ml";;
needs "FLT/mf_qexp_rational.ml";;
needs "FLT/qbarclosure.ml";;
needs "FLT/mf_group.ml";;

let QCOEFF_S_MOEBIUS_QBAR_CONJ =
  let fc_cop = prove
   (`!N (g:mat2) c.
        g IN group_carrier modular_group /\ (&N:int) divides g$1$2 /\
            (g$2$2 == &c) (mod &N)
        ==> coprime(c,N)`,
    REPEAT GEN_TAC THEN
    X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int` (X_CHOOSE_THEN `cc:int`
      (X_CHOOSE_THEN `d:int` SUBST1_TAC))) (ISPEC `g:mat2` (cases "mat2")) THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INTEGER_MATRIX_DET_MAT2;
                RING_MAT2_COMPONENT;
                num_coprime] THEN
    CONV_TAC INTEGER_RULE) in
  let fc_mat = prove
   (`!N (g:mat2) c.
        g IN group_carrier modular_group /\ (&N:int) divides g$1$2 /\
            (g$2$2 == &c) (mod &N)
        ==> (ring_mat2 (&1) (g$2$1 * g$2$2) (&0) (&1):mat2) IN
            congruence_subgroup_1 N /\
            ?A'. A' =
                ring_matrix_mul integer_ring
                    (ring_mat2 (&1) (g$2$1 * g$2$2) (&0) (&1):mat2)
                       (ring_matrix_mul integer_ring
                        (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) g) /\
                 A' IN group_carrier modular_group /\
                 (&N:int) divides
                   (A'$1$1 - (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)$1$1) /\
                 (&N:int) divides
                   (A'$1$2 - &c * (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)$1$2)
                       /\
                 (&N:int) divides
                   (&c * A'$2$1 - (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)$2$1)
                       /\
                 (&N:int) divides
                   (&c * A'$2$2 - &c * (ring_mat2 (&0) (-- &1) (&1)
             (&0):mat2)$2$2)`,
    REPEAT GEN_TAC THEN
    X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int` (X_CHOOSE_THEN `cc:int`
      (X_CHOOSE_THEN `d:int` SUBST1_TAC))) (ISPEC `g:mat2` (cases "mat2")) THEN
    REWRITE_TAC[UNWIND_THM1; UNWIND_THM2; MODULAR_GROUP_CARRIER;
                CONGRUENCE_SUBGROUP_1_ALT; CONGRUENCE_SUBGROUP_0_ALT;
                IN_ELIM_THM;
                INTEGER_MATRIX_MUL_MAT2; INTEGER_MATRIX_DET_MAT2;
                RING_MAT2_COMPONENT] THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THEN POP_ASSUM MP_TAC THEN
    CONV_TAC INTEGER_RULE) in
  let fc_zeta = prove
   (`!N (L:A ring) (iota:A->complex).
        ~(N = 0) /\ qbar_setting L /\ ring_homomorphism(L,complex_ring) iota
        ==> ?w. w IN ring_carrier L /\ ring_pow L w N = ring_1 L /\
                iota w = cexp(Cx(&2) * Cx pi * ii / Cx(&N))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`L:A ring`; `N:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; HAS_SIZE] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`L:A ring`; `complex_ring`; `iota:A->complex`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p /\ (q ==> r) ==> p \/ q ==> r`) THEN CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `ring_1 L:A`) THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1
          th]) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; CX_INJ] THEN REAL_ARITH_TAC;
      REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC] THEN
    SUBGOAL_THEN `cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow N = Cx(&1)`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`N:num`; `1`] COMPLEX_ROOT_UNITY) THEN
      ASM_REWRITE_TAC[CX_DIV; complex_div; COMPLEX_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (iota:A->complex)
        {x | x IN ring_carrier L /\ ring_pow L x N = ring_1 L} =
      {z | z pow N = Cx(&1)}`
    MP_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN
      ASM_SIMP_TAC[FINITE_COMPLEX_ROOTS_UNITY; CARD_COMPLEX_ROOTS_UNITY; LE_1]
          THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `x:A` THEN STRIP_TAC THEN
        FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM COMPLEX_RING_POW;
          GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
          MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES];
        W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
        ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `cexp(Cx(&2) * Cx pi * ii / Cx(&N))` o
        REWRITE_RULE[EXTENSION]) THEN
      ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]) in
  let fc_img = prove
   (`!N (L:A ring) (iota:A->complex).
        ~(N = 0) /\ qbar_setting L /\ ring_homomorphism(L,complex_ring) iota
        ==> ring_carrier(subfield_generated complex_ring
                           {cexp(Cx(&2) * Cx pi * ii / Cx(&N))}) SUBSET
            IMAGE iota (ring_carrier L)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SING_SUBSET; IN_IMAGE] THEN
      MP_TAC(SPECL [`N:num`; `L:A ring`; `iota:A->complex`] fc_zeta) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      MP_TAC(ISPECL [`iota:A->complex`; `L:A ring`; `complex_ring`]
        RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
      ASM_SIMP_TAC[FIELD_COMPLEX_RING] THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_MESON_TAC[qbar_setting; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]]) in
  let fc_phi = prove
   (`!N c (L:A ring) (iota:A->complex) (sg:A->A).
        ~(N = 0) /\ qbar_setting L /\ ring_homomorphism(L,complex_ring) iota /\
        ring_automorphism L sg /\
        (!x. x IN ring_carrier L /\ ring_pow L x N = ring_1 L
             ==> sg x = ring_pow L x c)
        ==> ring_homomorphism
             (subring_generated complex_ring
               (ring_carrier(subfield_generated complex_ring
                               {cexp(Cx(&2) * Cx pi * ii / Cx(&N))})),
              complex_ring)
             (\z. iota(sg(@x. x IN ring_carrier L /\ iota x = z))) /\
            iota(sg(@x. x IN ring_carrier L /\
                           iota x = cexp(Cx(&2) * Cx pi * ii / Cx(&N)))) =
            cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow c`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(L:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[qbar_setting; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN ring_carrier L /\ y IN ring_carrier L /\
            (iota:A->complex) x = iota y ==> x = y`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`L:A ring`; `complex_ring`; `iota:A->complex`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `~p /\ (q ==> r) ==> p \/ q ==> r`) THEN CONJ_TAC THENL
       [DISCH_THEN(MP_TAC o SPEC `ring_1 L:A`) THEN
        FIRST_ASSUM(fun th ->
          REWRITE_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES; CX_INJ] THEN REAL_ARITH_TAC;
        REWRITE_TAC[ring_monomorphism] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier L
          ==> (@y. y IN ring_carrier L /\ (iota:A->complex) y = iota x) = x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
      X_GEN_TAC `y:A` THEN BETA_TAC THEN EQ_TAC THENL
       [STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(L,L) (sg:A->A)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[GSYM ring_automorphism]; ALL_TAC] THEN
    ABBREV_TAC
     `K = ring_carrier(subfield_generated complex_ring
                         {cexp(Cx(&2) * Cx pi * ii / Cx(&N))})` THEN
    SUBGOAL_THEN `K SUBSET IMAGE (iota:A->complex) (ring_carrier L)`
    ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN MATCH_MP_TAC fc_img THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `K subring_of complex_ring` ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN MATCH_MP_TAC SUBFIELD_IMP_SUBRING_OF THEN
      MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
      REWRITE_TAC[FIELD_COMPLEX_RING];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_homomorphism(subring_generated complex_ring K,L)
          (\z. @x. x IN ring_carrier L /\ (iota:A->complex) x = z)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING] THEN
        REWRITE_TAC[SUBRING_GENERATED] THEN
        SUBGOAL_THEN
         `K = IMAGE (iota:A->complex)
                {x | x IN ring_carrier L /\ iota x IN K}`
        SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_IMAGE_2; IN_ELIM_THM]
            THEN
        (let th = ASSUME `ring_homomorphism(L,complex_ring) (iota:A->complex)`
            in
          REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_0 th);
                      GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)] THEN
          ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_NEG th);
                       GSYM(MATCH_MP RING_HOMOMORPHISM_ADD th);
                       GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
        ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(\z. iota(sg(@x. x IN ring_carrier L /\ (iota:A->complex) x = z))) =
        iota o (sg:A->A) o (\z. @x. x IN ring_carrier L /\ iota x = z)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `L:A ring` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `L:A ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`N:num`; `L:A ring`; `iota:A->complex`] fc_zeta) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `(iota:A->complex) w = cexp(Cx(&2) * Cx pi * ii / Cx(&N))`
          THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[GSYM COMPLEX_RING_POW] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
        (ASSUME `ring_homomorphism(L,complex_ring) (iota:A->complex)`)]]) in
  let fc_rat = prove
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
  prove
   (`!N m (G:complex->complex) (L:A ring) (iota:A->complex).
         ~(N = 0) /\ G holomorphic_on upper_halfplane /\
         (!C z. C IN congruence_subgroup_1 N /\ z IN upper_halfplane
          ==> G(fractional_linear C z) = G z) /\
         (!B. B IN group_carrier modular_group
              ==> bounded_at_infinity
                  (\z. G(fractional_linear B z) *
                   modular_discriminant z pow m))
                  /\
         (!n. ?r. rational r /\
                  qcoefficient (&1) (\z. G z * modular_discriminant z pow m) n
                      = Cx r) /\
         qbar_setting L /\ ring_homomorphism(L,complex_ring) iota
         ==> ?a:num->A.
               (!n. a n IN ring_carrier L) /\
               (!n. qcoefficient (&N)
                      (\z.
                       G(fractional_linear
                         (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
                         z) *
                           modular_discriminant z pow m) n = iota(a n)) /\
               !(sigma:A->A) c.
                 ring_automorphism L sigma /\
                 (!x. x IN ring_carrier L /\ ring_pow L x N = ring_1 L
                      ==> sigma x = ring_pow L x c)
                 ==> !g n. g IN group_carrier modular_group /\
                     (&N:int) divides g$1$2 /\
                           (g$2$2 == &c) (mod &N)
                           ==> qcoefficient (&N)
                                 (\z.
                                  G(fractional_linear
                                    (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
                                          (fractional_linear g z)) *
                                      modular_discriminant z pow m) n =
                               iota(sigma(a n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!C z. C IN principal_congruence_subgroup N /\ z IN upper_halfplane
            ==> (G:complex->complex)(fractional_linear C z) = G z`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GAMMAN_SUBSET_GAMMA1; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. ?r. rational r /\
              qcoefficient (&N)
                  (\z. (G:complex->complex) z * modular_discriminant z pow m) n
                      =
              Cx r`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC fc_rat THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ASSUME `!B. B IN group_carrier modular_group
         ==> bounded_at_infinity
               (\z. (G:complex->complex)(fractional_linear B z) *
                modular_discriminant z pow m)`) THEN
      DISCH_THEN(MP_TAC o SPEC `(ring_matrix_1 integer_ring:mat2)`) THEN
      REWRITE_TAC[MAT2_ID_IN_SL2Z; FRACTIONAL_LINEAR_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ring_mat2 (&0) (-- &1) (&1) (&0):mat2) IN
        group_carrier modular_group` ASSUME_TAC THENL
     [REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INTEGER_MATRIX_DET_MAT2;
                  RING_MAT2_COMPONENT]
      THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `1`; `L:A ring`; `iota:A->complex`; `I:A->A`]
      fc_phi) THEN
    ASM_SIMP_TAC[RING_AUTOMORPHISM_I; I_THM; RING_POW_1] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`N:num`; `m:num`; `G:complex->complex`; `1`;
      `\z. (iota:A->complex)(@x. x IN ring_carrier L /\ iota x = z)`;
      `(ring_mat2 (&0) (-- &1) (&1) (&0):mat2)`;
      `(ring_mat2 (&0) (-- &1) (&1) (&0):mat2)`]
          GAMMA_INVARIANT_QCOEFF_GALOIS_TRANSPORT) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[COPRIME_1] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN CONV_TAC INTEGER_RULE;
      DISCH_THEN(ASSUME_TAC o GEN `n:num` o CONJUNCT1 o SPEC `n:num`)] THEN
    MP_TAC(SPECL [`N:num`; `L:A ring`; `iota:A->complex`] fc_img) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!n.
         (@x. x IN ring_carrier L /\
          (iota:A->complex) x = qcoefficient (&N) (\z.
         (G:complex->complex)(fractional_linear
                              (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) z) *
             modular_discriminant z pow m) n) IN
          ring_carrier L /\
          iota(@x. x IN ring_carrier L /\
               (iota:A->complex) x = qcoefficient (&N)
              (\z.
               (G:complex->complex)(fractional_linear
                                    (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
                  z) * modular_discriminant z pow m) n) =
                      qcoefficient (&N) (\z.
                      (G:complex->complex)(fractional_linear
                          (ring_mat2 (&0) (-- &1) (&1)
                          (&0):mat2) z) * modular_discriminant z pow m) n`
    ASSUME_TAC THENL
     [GEN_TAC THEN CONV_TAC SELECT_CONV THEN
      MATCH_MP_TAC(SET_RULE
       `!s t y. y IN s /\ s SUBSET IMAGE (f:A->complex) t
                ==> ?x. x IN t /\ f x = y`) THEN
      EXISTS_TAC `ring_carrier(subfield_generated complex_ring {cexp(Cx(&2) *
          Cx pi * ii / Cx(&N))})` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `\n. @x. x IN ring_carrier L /\
         (iota:A->complex) x = qcoefficient (&N) (\z.
         (G:complex->complex)(fractional_linear
                              (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) z) *
             modular_discriminant z pow m) n` THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `sg:A->A` THEN X_GEN_TAC `c:num` THEN STRIP_TAC THEN
    X_GEN_TAC `g:mat2` THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `g:mat2`; `c:num`] fc_cop) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `g:mat2`; `c:num`] fc_mat) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `A':mat2` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`N:num`; `c:num`; `L:A ring`; `iota:A->complex`; `sg:A->A`]
      fc_phi) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`N:num`; `m:num`; `G:complex->complex`; `c:num`;
      `\z. (iota:A->complex)(sg(@x. x IN ring_carrier L /\ iota x = z))`;
      `(ring_mat2 (&0) (-- &1) (&1) (&0):mat2)`; `A':mat2`]
     GAMMA_INVARIANT_QCOEFF_GALOIS_TRANSPORT) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    MATCH_MP_TAC(MESON[] `(x:complex) = y ==> x = z ==> y = z`) THEN
    AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN BETA_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_det integer_ring
         (ring_mat2 (&1) (g$2$1 * g$2$2) (&0) (&1):mat2) =
         &1 /\ ring_matrix_det integer_ring
         (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) = &1 /\
      ring_matrix_det integer_ring
          (ring_matrix_mul integer_ring (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
           g) =
              &1 /\ ring_matrix_det integer_ring g =
          &1`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(g:mat2) IN group_carrier modular_group` THEN
      SPEC_TAC(`g:mat2`,`h:mat2`) THEN
      X_GEN_TAC `h:mat2` THEN
      X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int` (X_CHOOSE_THEN `cc:int`
        (X_CHOOSE_THEN `d:int` SUBST1_TAC))) (ISPEC `h:mat2` (cases "mat2"))
            THEN
      REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INTEGER_MATRIX_MUL_MAT2;
                  INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT] THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `fractional_linear (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
        (fractional_linear g z) IN upper_halfplane`
        ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[INT_LT_01] THEN
      MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[INT_LT_01];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_MUL_POS; INT_LT_01; INT_ARITH
                 `~(&1:int = &0)`] THEN
    MP_TAC(ASSUME `!C z. C IN congruence_subgroup_1 N /\ z IN upper_halfplane
                       ==> (G:complex->complex)(fractional_linear C z) = G z`)
                       THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
