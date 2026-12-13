(* ========================================================================= *)
(* Galois conjugates of the q-coefficients at the Fricke cusp of a modular   *)
(* form f of weight k for Gamma1(M) with rational q-coefficients. For a      *)
(* field L with qbar_setting L and a ring homomorphism iota from L to the    *)
(* complex numbers, the width 1 q-coefficients of f|W,                       *)
(* W = ring_mat2 (&0) (-- &1) (&M) (&0), are iota(a n) for some a n in L,    *)
(* and for an automorphism sigma of L acting on the M-th roots of unity as   *)
(* x -> x^c, those of (f|W)|g are iota(sigma(a n)) for every g in            *)
(* Gamma0(M) with d(g) == c (mod M). Route: even k                           *)
(* from QCOEFF_S_MOEBIUS_QBAR_CONJ (FLT/mf_frickeconj.ml) applied to G = f   *)
(* E4^a E6^b / Delta^m, dividing out E4^a E6^b and using f|W = (f|S)(M z);   *)
(* odd k from the even case at level 3M for f h, h the weight one form of    *)
(* FLT/mf_hextheta2.ml with                                                  *)
(* h|ring_mat2 (&0) (-- &1) (&3) (&0) = -i/sqrt 3 h, dividing out h(M z)     *)
(* and taking every third coefficient; the conjugation uses an exponent of   *)
(* sigma on the 3M-th roots of unity and a lift of g to Gamma0(3M).          *)
(* Qbar is a field L of type A ring with qbar_setting L, embedded by iota;   *)
(* q-expansions are qcoefficient at width h; rational coefficients are ?r.   *)
(* rational r /\ c = Cx r. The slash has no determinant factor: the          *)
(* normalized slash of f by W is M^(k-1) times modular_slash (&k) W f, a     *)
(* rational factor fixed by sigma.                                           *)
(* ========================================================================= *)

needs "FLT/mf_frickeconj.ml";;
needs "FLT/mf_hextheta2.ml";;
needs "FLT/mf_qcoeffwidth.ml";;

let QCOEFF_FRICKE_SLASH_QBAR_CONJ =
  let fc2_wslash = prove
   (`!k (M:num) (f:complex->complex) (z:complex).
       modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f z =
       modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) f
           (Cx(&M) * z)`,
    REWRITE_TAC[MODULAR_SLASH_NUM; AUTOMORPHY_FACTOR_MAT2;
                FRACTIONAL_LINEAR_MAT2;
                int_of_num_th] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
                COMPLEX_MUL_LID]) in
  let fc2_wconj = prove
   (`!k (M:num) (f:complex->complex) (a:int) (b:int) (c:int) (d:int)
      (z:complex).
       modular_slash (&k) (ring_mat2 a b (&M * c) d:mat2)
           (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f) z =
       modular_slash (&k) (ring_mat2 a (&M * b) c d:mat2)
           (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) f)
               (Cx(&M) * z)`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `real_of_int(&M * c) = &M * real_of_int c /\
                  real_of_int(&M * b) = &M * real_of_int b` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_INT_CLAUSES]; ALL_TAC] THEN
    REWRITE_TAC[MODULAR_SLASH_NUM; AUTOMORPHY_FACTOR_MAT2;
                FRACTIONAL_LINEAR_MAT2;
                int_of_num_th] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; CX_MUL]) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
                COMPLEX_MUL_LID] THEN
    SUBGOAL_THEN `(Cx(&M) * Cx(real_of_int c)) * z + Cx(real_of_int d) =
                  Cx(real_of_int c) * Cx(&M) * z + Cx(real_of_int d)`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(&M) * (Cx(real_of_int a) * z + Cx(real_of_int b)) /
      (Cx(real_of_int c) * Cx(&M) * z + Cx(real_of_int d)) =
      (Cx(real_of_int a) * Cx(&M) * z + Cx(&M) * Cx(real_of_int b)) /
      (Cx(real_of_int c) * Cx(&M) * z + Cx(real_of_int d))`
    SUBST1_TAC THENL
     [REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING; REFL_TAC]) in
  let fc2_weights = prove
   (`!k. EVEN k ==> ?m a b. k + 4 * a + 6 * b = 12 * m`,
    GEN_TAC THEN REWRITE_TAC[EVEN_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `i:num` SUBST1_TAC)
     (REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS] (SPEC `j:num` EVEN_OR_ODD)) THENL
     [MAP_EVERY EXISTS_TAC [`i:num`; `2 * i`; `0`] THEN ARITH_TAC;
      MAP_EVERY EXISTS_TAC [`i + 1`; `2 * i + 1`; `1`] THEN ARITH_TAC]) in
  let fc2_lift = prove
   (`!(M:num) (a:int) (b:int) (c:int) (d:int).
       ring_mat2 a b c d IN congruence_subgroup_0 M
       ==> ?e:int. c = &M * e /\
           (ring_mat2 a (&M * b) e d:mat2) IN group_carrier modular_group /\
                   (&M:int) divides (&M * b)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT;
                int_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN `e:int` SUBST1_TAC)) THEN
    DISCH_TAC THEN EXISTS_TAC `e:int` THEN REPEAT CONJ_TAC THENL
     [REFL_TAC;
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      EXISTS_TAC `b:int` THEN REFL_TAC]) in
  let fc2_sg = prove
   (`!(L:A ring) (iota:A->complex) (sg:A->A).
        qbar_setting L /\ ring_homomorphism(L,complex_ring) iota /\
        ring_automorphism L sg
        ==> IMAGE iota (ring_carrier L) subfield_of complex_ring /\
            IMAGE iota (ring_carrier L) subring_of complex_ring /\
            ring_homomorphism
             (subring_generated complex_ring (IMAGE iota (ring_carrier L)),
              complex_ring)
             (\z. iota(sg(@x. x IN ring_carrier L /\ iota x = z))) /\
            (!z. z IN IMAGE iota (ring_carrier L)
                 ==> iota(sg(@x. x IN ring_carrier L /\ iota x = z)) IN
                     IMAGE iota (ring_carrier L)) /\
            (!y. y IN ring_carrier L
                 ==> iota(sg(@x. x IN ring_carrier L /\ iota x = iota y)) =
                     iota(sg y))`,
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
    SUBGOAL_THEN
     `IMAGE (iota:A->complex) (ring_carrier L) subfield_of complex_ring`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`iota:A->complex`; `L:A ring`; `complex_ring`]
        RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
      ASM_SIMP_TAC[FIELD_COMPLEX_RING];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF] THEN
    ABBREV_TAC `K = IMAGE (iota:A->complex) (ring_carrier L)` THEN
    SUBGOAL_THEN `K subring_of complex_ring` ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF]; ALL_TAC] THEN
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
      ALL_TAC] THEN
    EXPAND_TAC "K" THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    EXPAND_TAC "K" THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    UNDISCH_TAC `(x:A) IN ring_carrier L` THEN
    UNDISCH_TAC `ring_homomorphism(L,L) (sg:A->A)` THEN
    REWRITE_TAC[ring_homomorphism] THEN SET_TAC[]) in
  let fc2_width = prove
   (`!M (g:complex->complex).
        ~(M = 0) /\
        (!z. z IN upper_halfplane
             ==> ((\n. qcoefficient (&M) g n * nome (&M) z pow n) sums g z)
                 (from 0))
        ==> qcoefficient (&1) (\z. g(Cx(&M) * z)) = qcoefficient (&M) g`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
    REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `nome (&1) z = nome (&M) (Cx(&M) * z)` SUBST1_TAC THENL
     [REWRITE_TAC[nome] THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `~(Cx(&M) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
    REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_CX] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC) in
  let fc2_sexp = prove
   (`!k M (f:complex->complex) B.
        ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
            B IN group_carrier modular_group
        ==> !z. z IN upper_halfplane
                ==> ((\n. qcoefficient (&M) (modular_slash (&k) B f) n *
                          nome (&M) z pow n) sums modular_slash (&k) B f z)
                              (from 0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULAR_FORM_ALT]) THEN
    REWRITE_TAC[modular_form_mult; COMPLEX_MUL_LID] THEN STRIP_TAC THEN
    MATCH_MP_TAC QCOEFF THEN
    ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(B:mat2) IN group_carrier modular_group` THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SLASH_PERIODIC_GAMMAN THEN
      ASM_MESON_TAC[GAMMAN_SUBSET_GAMMA1; SUBSET]]) in
  let fc2_qe_zmul0, fc2_qe_zpow0, fc2_qe_e, fc2_qe_key, fc2_qe_fe, fc2_qe_en,
      fc2_qe_ratvsum, fc2_fra_solve, fc2_qs_cancel, fc2_qs_div, fc2_qp_sg_rat =
    let QE_ZMUL0 = prove
     (`!f g. zqexp f /\ zqexp g
             ==> qcoefficient (&1) (\z. f z * g z) 0 =
                 qcoefficient (&1) f 0 * qcoefficient (&1) g 0`,
      REPEAT GEN_TAC THEN REWRITE_TAC[zqexp] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)
        (X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC)) THEN
      MP_TAC(BETA_RULE(ISPECL [`&1:real`; `f:complex->complex`;
                     `g:complex->complex`;
                     `\n:num. Cx((a:num->real) n)`; `\n:num. Cx((b:num->real)
                         n)`]
                     QCOEFF_MUL)) THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(BETA_RULE(ISPECL [`&1:real`; `f:complex->complex`;
                               `\n:num. Cx((a:num->real) n)`] QCOEFF_UNIQUE))
                                   THEN
      MP_TAC(BETA_RULE(ISPECL [`&1:real`; `g:complex->complex`;
                               `\n:num. Cx((b:num->real) n)`] QCOEFF_UNIQUE))
                                   THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      REWRITE_TAC[VSUM_SING_NUMSEG; SUB_REFL]) in
    let QE_ZPOW0 = prove
     (`!f n. zqexp f
      ==> qcoefficient (&1) (\z. f z pow n) 0 = qcoefficient (&1) f 0 pow n`,
      GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
      INDUCT_TAC THENL
       [REWRITE_TAC[complex_pow] THEN SIMP_TAC[QCOEFF_CONST; REAL_LT_01] THEN
        CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[];
        REWRITE_TAC[complex_pow] THEN
        MP_TAC(BETA_RULE(ISPECL [`f:complex->complex`;
          `\z:complex. (f:complex->complex) z pow n`] QE_ZMUL0)) THEN
        ASM_SIMP_TAC[ZQEXP_POW]]) in
    let QE_E = prove
     (`!a b. modular_form (4 * a + 6 * b) (group_carrier modular_group)
               (\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b) /\
             zqexp (\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b) /\
             qcoefficient (&1)
                 (\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b) 0 =
                 Cx(&1)`,
      REPEAT GEN_TAC THEN REPEAT CONJ_TAC THENL
       [ONCE_REWRITE_TAC[ARITH_RULE `4 * a + 6 * b = a * 4 + b * 6`] THEN
        MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN CONJ_TAC THEN
        MATCH_MP_TAC MODULAR_FORM_POW THEN REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC EISNORM_MODULAR_FORM THEN
        CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC ZQEXP_MUL THEN CONJ_TAC THEN MATCH_MP_TAC ZQEXP_POW THEN
        REWRITE_TAC[ETA_AX; ZQEXP_EISNORM_4; ZQEXP_EISNORM_6];
        MP_TAC(BETA_RULE(ISPECL [`\z:complex. eisenstein_e 4 z pow a`;
                                 `\z:complex. eisenstein_e 6 z pow b`]
                                 QE_ZMUL0))
                                     THEN
        SIMP_TAC[ZQEXP_POW; ZQEXP_EISNORM_4; ZQEXP_EISNORM_6; QE_ZPOW0;
                 QCOEFF_E4_SIGMA; QCOEFF_E6_SIGMA; COMPLEX_POW_ONE;
                 COMPLEX_MUL_LID; ETA_AX]]) in
    let QE_KEY = prove
     (`!(fz:complex) (Ez:complex) (EBz:complex) (D:complex) (DB:complex)
        (j:complex)
        (k:num) (w:num) (m:num).
          ~(j = Cx(&0)) /\ ~(D = Cx(&0)) /\ k + w = 12 * m /\
          EBz = j pow w * Ez /\ DB = j pow 12 * D
          ==> (fz * EBz / DB pow m) * D pow m = inv(j pow k) * fz * Ez`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW] THEN
      UNDISCH_TAC `(k:num) + w = 12 * m` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[COMPLEX_POW_ADD] THEN
      SUBGOAL_THEN `~((j:complex) pow k = Cx(&0)) /\
                    ~((j:complex) pow w = Cx(&0)) /\
                    ~((D:complex) pow m = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
      MAP_EVERY SPEC_TAC [(`(j:complex) pow k`,`x:complex`);
                          (`(j:complex) pow w`,`y:complex`);
                          (`(D:complex) pow m`,`t:complex`)] THEN
      CONV_TAC COMPLEX_FIELD) in
    let QE_FE = prove
     (`!w (B:mat2) (g:complex->complex) z.
            B IN group_carrier modular_group /\ z IN upper_halfplane /\
                modular_slash (&w) B g z = g z
            ==> g(fractional_linear B z) = automorphy_factor B z pow w * g z /\
                ~(automorphy_factor B z pow w = Cx(&0))`,
      REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_SLASH_NUM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(automorphy_factor B z pow w = Cx(&0))` ASSUME_TAC THENL
       [REWRITE_TAC[COMPLEX_POW_EQ_0; DE_MORGAN_THM] THEN DISJ1_TAC THEN
        MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
        RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                                    IN_UPPER_HALFPLANE])
        THEN
        ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) then SUBST1_TAC(SYM th) else NO_TAC) THEN
      UNDISCH_TAC `~(automorphy_factor B z pow w = Cx(&0))` THEN
      SPEC_TAC(`automorphy_factor B z pow w`,`x:complex`) THEN
      CONV_TAC COMPLEX_FIELD) in
    let QE_SEXP = prove
     (`!k N (f:complex->complex) B.
            ~(N = 0) /\ modular_form k (principal_congruence_subgroup N) f /\
                B IN group_carrier modular_group
            ==> !z. z IN upper_halfplane
                    ==> ((\n. qcoefficient (&N) (modular_slash (&k) B f) n *
                              nome (&N) z pow n) sums modular_slash (&k) B f z)
                                  (from 0)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULAR_FORM_ALT]) THEN
      REWRITE_TAC[modular_form_mult; COMPLEX_MUL_LID] THEN STRIP_TAC THEN
      MATCH_MP_TAC QCOEFF THEN
      ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ] THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(B:mat2) IN group_carrier modular_group` THEN
        SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC SLASH_PERIODIC_GAMMAN THEN
        ASM_MESON_TAC[]]) in
    let QE_EN = prove
     (`!N w (E:complex->complex).
            ~(N = 0) /\ modular_form w (group_carrier modular_group) E /\
                zqexp E
            ==> (!z. z IN upper_halfplane
                     ==>
                     ((\n. qcoefficient (&N) E n * nome (&N) z pow n) sums E z)
                         (from 0)) /\
                (!n. ?r. rational r /\ qcoefficient (&N) E n = Cx r) /\
                qcoefficient (&N) E 0 = qcoefficient (&1) E 0`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULAR_FORM_LEVEL_ONE]) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `!h z. z IN upper_halfplane
          ==> (E:complex->complex)(z + Cx(&h)) = E z`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o SPECL
                    [`(ring_mat2 (&1) (&h) (&0) (&1):mat2)`; `z:complex`]) THEN
        REWRITE_TAC[MODULAR_GROUP_TRANSLATION; SLASH_TPOW; int_of_num_th] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC QCOEFF THEN ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ];
        ALL_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`&1:real`; `E:complex->complex`; `N:num`]
        QCOEFF_NAT_MUL_WIDTH) THEN
      ASM_SIMP_TAC[REAL_MUL_RID; REAL_LT_01] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN COND_CASES_TAC THENL
         [FIRST_ASSUM(MP_TAC o SPEC `n DIV N` o CONJUNCT2 o
            GEN_REWRITE_RULE I [ZQEXP_IFF_QCOEFF]) THEN
          MESON_TAC[RATIONAL_INTEGER];
          EXISTS_TAC `&0:real` THEN REWRITE_TAC[RATIONAL_NUM]];
        ASM_SIMP_TAC[DIVIDES_0; DIV_0]]) in
    let QE_RATVSUM = prove
     (`!(x:num->complex) (y:num->complex) n.
         (!i. ?r. rational r /\ x i = Cx r) /\ (!i. ?r. rational r /\ y i = Cx
             r)
         ==> ?r. rational r /\ vsum(0..n) (\i. x i * y(n - i)) = Cx r`,
      REPEAT GEN_TAC THEN REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `rx:num->real`)
                                 (X_CHOOSE_TAC `ry:num->real`)) THEN
      EXISTS_TAC `sum(0..n) (\i. (rx:num->real) i * (ry:num->real)(n - i))` THEN
      ASM_REWRITE_TAC[GSYM CX_MUL; VSUM_CX] THEN
      MATCH_MP_TAC RATIONAL_SUM THEN ASM_SIMP_TAC[RATIONAL_MUL]) in
    let FRA_SOLVE = prove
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
       [ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ADD_CLAUSES; SUB_0;
           COMPLEX_MUL_RID];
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
    let QS_CANCEL = prove
     (`!(p:num->complex) (u:num->complex) (m0:num).
         (!i. i < m0 ==> u i = Cx(&0)) /\ ~(u m0 = Cx(&0)) /\
         (!k. vsum(0..k) (\i. p i * u(k - i)) = Cx(&0))
         ==> !n. p n = Cx(&0)`,
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c"))) THEN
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
      SUBGOAL_THEN `vsum(0..n) (\i. (p:num->complex) i * u((n + m0) - i)) =
                    p n * u m0` SUBST1_TAC THENL
       [ASM_CASES_TAC `n = 0` THENL
         [ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ADD_CLAUSES; SUB_0]; ALL_TAC]
             THEN
        MP_TAC(ISPECL [`\i. (p:num->complex) i * u((n + m0) - i)`; `0`; `n:num`]
               VSUM_CLAUSES_RIGHT) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC[ARITH_RULE `((n:num) + m0) - n = m0`] THEN
        REWRITE_TAC[VECTOR_ARITH `a + b:complex = b <=> a = vec 0`] THEN
        MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `(p:num->complex) i = Cx(&0)` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
          REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
        REWRITE_TAC[COMPLEX_ENTIRE] THEN ASM_MESON_TAC[]]) in
    let QS_DIV = prove
     (`!(K:complex->bool) (sg:complex->complex) (x:num->complex)
         (x':num->complex)
        (a:num->complex) (a':num->complex) (b:num->complex) (b':num->complex).
         K subfield_of complex_ring /\ K subring_of complex_ring /\
         ring_homomorphism(subring_generated complex_ring K,complex_ring) sg /\
         (!z. z IN K ==> sg z IN K) /\
         (!n. a n IN K /\ b n IN K /\ a' n = sg(a n) /\ b' n = sg(b n)) /\
         (?k. ~(b k = Cx(&0))) /\
         (!n. vsum(0..n) (\i. x i * b(n - i)) = a n) /\
         (!n. vsum(0..n) (\i. x' i * b'(n - i)) = a' n)
         ==> (!n. x n IN K) /\ (!n. x' n = sg(x n))`,
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
         STRIP_ASSUME_TAC)))))) THEN
      GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
      DISCH_THEN(X_CHOOSE_THEN `k0:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
          THEN
      REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_OF_COMPLEX_CLOSED) THEN
      MP_TAC(SPECL [`K:complex->bool`; `sg:complex->complex`]
        COMPLEX_SUBRING_HOMOMORPHISM_BASIC) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `inv((b:num->complex) k0) IN K` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`; `(b:num->complex) k0`]
          IN_SUBFIELD_INV) THEN ASM_REWRITE_TAC[COMPLEX_RING_INV];
        ALL_TAC] THEN
      SUBGOAL_THEN `!n. (x:num->complex) n IN K` ASSUME_TAC THENL
       [MATCH_MP_TAC FRA_SOLVE THEN
        MAP_EVERY EXISTS_TAC [`\i. (b:num->complex) i * inv(b k0)`; `k0:num`]
            THEN
        REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
         [REPEAT GEN_TAC THEN STRIP_TAC THEN
          ASM_SIMP_TAC[COMPLEX_RING `x - y:complex = x + --y`];
          ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
          ASM_SIMP_TAC[COMPLEX_MUL_RINV];
          ASM_SIMP_TAC[];
          GEN_TAC THEN REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
          SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
      MATCH_MP_TAC(BETA_RULE(ISPEC `\i. (x':num->complex) i -
        (sg:complex->complex)((x:num->complex) i)`
        QS_CANCEL)) THEN
      MAP_EVERY EXISTS_TAC [`b':num->complex`; `k0:num`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MP_TAC(SPECL [`K:complex->bool`; `sg:complex->complex`]
          COMPLEX_SUBFIELD_HOMOMORPHISM_ZERO) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
        X_GEN_TAC `k:num` THEN
        SIMP_TAC[COMPLEX_SUB_RDISTRIB; VSUM_SUB; FINITE_NUMSEG] THEN
        SUBGOAL_THEN `vsum(0..k) (\i. (sg:complex->complex)((x:num->complex)
            i) *
                        (b':num->complex)(k - i)) = sg((a:num->complex) k)`
        SUBST1_TAC THENL
         [MP_TAC(ISPECL [`K:complex->bool`; `sg:complex->complex`;
            `\i. (x:num->complex) i * b(k - i)`; `k:num`]
            COMPLEX_SUBRING_HOMOMORPHISM_VSUM) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
          DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
          DISCH_THEN SUBST1_TAC THEN
          MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[];
          ASM_REWRITE_TAC[COMPLEX_SUB_REFL]]]) in
    let QP_SG_RAT = prove
     (`!(K:complex->bool) (sg:complex->complex) r.
         K subring_of complex_ring /\
         ring_homomorphism(subring_generated complex_ring K,complex_ring) sg /\
         rational r /\ Cx r IN K
         ==> sg(Cx r) = Cx r`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      ASM_SIMP_TAC([CARRIER_SUBRING_GENERATED_SUBRING; COMPLEX_RING_CLAUSES] @
                   tl(CONJUNCTS SUBRING_GENERATED)) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `!n. Cx(&n) IN K /\ (sg:complex->complex)(Cx(&n)) = Cx(&n)`
      ASSUME_TAC THENL
       [GEN_TAC THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`subring_generated complex_ring K`; `n:num`]
           RING_OF_NUM) THEN
          ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
            RING_OF_NUM_SUBRING_GENERATED;
                       COMPLEX_RING_OF_NUM];
          FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP
            RING_HOMOMORPHISM_RING_OF_NUM) THEN
          REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED; COMPLEX_RING_OF_NUM]];
        ALL_TAC] THEN
      SUBGOAL_THEN `!x. integer x ==> Cx x IN K /\
        (sg:complex->complex)(Cx x) = Cx x`
      ASSUME_TAC THENL
       [GEN_TAC THEN REWRITE_TAC[INTEGER_CASES] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[CX_NEG];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rational]) THEN
      DISCH_THEN(X_CHOOSE_THEN `m:real` (X_CHOOSE_THEN `n:real`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(sg:complex->complex)(Cx r * Cx n) = sg(Cx r) * Cx n`
        MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `Cx r * Cx n = Cx m` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~((n:real) = &0)` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      SUBGOAL_THEN `(sg:complex->complex)(Cx m) = Cx m` SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SPEC_TAC(`(sg:complex->complex)(Cx r)`,`y:complex`) THEN GEN_TAC THEN
      SUBGOAL_THEN `Cx r = Cx m / Cx n` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[CX_DIV]; ALL_TAC] THEN
      SUBGOAL_THEN `~(Cx n = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ]; CONV_TAC COMPLEX_FIELD]) in
    QE_ZMUL0, QE_ZPOW0, QE_E, QE_KEY, QE_FE, QE_EN,
    QE_RATVSUM, FRA_SOLVE, QS_CANCEL, QS_DIV, QP_SG_RAT in
  let fc2_ratin = prove
   (`!(K:complex->bool) r. K subfield_of complex_ring /\ rational r
                           ==> Cx r IN K`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
    SUBGOAL_THEN `!n. Cx(&n) IN K` ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`subring_generated complex_ring K`; `n:num`]
        RING_OF_NUM) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                   RING_OF_NUM_SUBRING_GENERATED; COMPLEX_RING_OF_NUM];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x. integer x ==> Cx x IN K` ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[INTEGER_CASES] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[CX_NEG];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rational]) THEN
    DISCH_THEN(X_CHOOSE_THEN `m:real` (X_CHOOSE_THEN `n:real`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[CX_DIV; complex_div] THEN
    MP_TAC(ISPECL [`complex_ring`; `K:complex->bool`; `Cx n`]
      IN_SUBFIELD_INV) THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_INV]) in
  let fc2_ldiv = prove
   (`!(L:A ring) (iota:A->complex) (sg:A->A) (x:num->complex)
      (x':num->complex) (a:num->A) (b:num->complex).
        qbar_setting L /\ ring_homomorphism(L,complex_ring) iota /\
        ring_automorphism L sg /\ (!n. a n IN ring_carrier L) /\
        (!n. ?r. rational r /\ b n = Cx r) /\ ~(b 0 = Cx(&0)) /\
        (!n. vsum(0..n) (\i. x i * b(n - i)) = iota(a n)) /\
        (!n. vsum(0..n) (\i. x' i * b(n - i)) = iota(sg(a n)))
        ==> (!n. x n IN IMAGE iota (ring_carrier L)) /\
            (!n. x' n = iota(sg(@y. y IN ring_carrier L /\ iota y = x n)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`L:A ring`; `iota:A->complex`; `sg:A->A`] fc2_sg) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `K = IMAGE (iota:A->complex) (ring_carrier L)` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`K:complex->bool`;
      `\z. (iota:A->complex)((sg:A->A)(@y. y IN ring_carrier L /\ iota y = z))`;
      `x:num->complex`; `x':num->complex`;
      `\n. (iota:A->complex)((a:num->A) n)`;
      `\n. (iota:A->complex)((sg:A->A)((a:num->A) n))`;
      `b:num->complex`; `b:num->complex`] fc2_qs_div) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `n:num` THEN
        UNDISCH_TAC `!n. ?r. rational r /\ (b:num->complex) n = Cx r` THEN
        DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
        SUBGOAL_THEN `Cx r IN K` ASSUME_TAC THENL
         [MATCH_MP_TAC fc2_ratin THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
         [EXPAND_TAC "K" THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
          ASM_SIMP_TAC[];
          MP_TAC(ISPECL
           [`K:complex->bool`;
            `\z. (iota:A->complex)((sg:A->A)(@y. y IN ring_carrier L /\ iota y
                = z))`;
            `r:real`] fc2_qp_sg_rat) THEN
          ASM_REWRITE_TAC[] THEN BETA_TAC THEN
          DISCH_THEN(ACCEPT_TAC o SYM)];
        EXISTS_TAC `0` THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(fun th -> REWRITE_TAC[th])]) in
  let fc2_fexp1 = prove
   (`!k M (f:complex->complex).
        modular_form k (congruence_subgroup_1 M) f
        ==> !z. z IN upper_halfplane
                ==> ((\n. qcoefficient (&1) f n * nome (&1) z pow n) sums f z)
                    (from 0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC QCOEFF THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_LT_01];
      ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      UNDISCH_TAC `modular_form k (congruence_subgroup_1 M)
          (f:complex->complex)` THEN
      REWRITE_TAC[MODULAR_FORM] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
                    [`(ring_mat2 (&1) (&1) (&0) (&1):mat2)`; `z:complex`] o
        check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[SLASH_TPOW; int_of_num_th;
                      CONGRUENCE_SUBGROUP_1_TRANSLATION];
      UNDISCH_TAC `modular_form k (congruence_subgroup_1 M)
          (f:complex->complex)` THEN
      REWRITE_TAC[MODULAR_FORM] THEN
      MESON_TAC[SLASH_ID; MAT2_ID_IN_SL2Z]]) in
  let fc2_gfacts = prove
   (`!M k (f:complex->complex) m a b (E:complex->complex) (G:complex->complex).
        ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
        k + 4 * a + 6 * b = 12 * m /\
        (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r) /\
        (\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b) = E /\
        (\z. f z * E z / modular_discriminant z pow m) = G
        ==> G holomorphic_on upper_halfplane /\
            (!C z. C IN congruence_subgroup_1 M /\ z IN upper_halfplane
             ==> G(fractional_linear C z) = G z) /\
            (!B. B IN group_carrier modular_group
                 ==> bounded_at_infinity
                       (\z. G(fractional_linear B z) *
                        modular_discriminant z pow m)) /\
            (!n. ?r. rational r /\
                     qcoefficient (&1) (\z. G z * modular_discriminant z pow m)
                         n = Cx r) /\
            (!B. B IN group_carrier modular_group
                 ==> qcoefficient (&M)
                     (\z. G(fractional_linear B z) *
                      modular_discriminant z pow m) =
                     (\n. vsum(0..n)
                      (\i. qcoefficient (&M) (modular_slash (&k) B f) i *
                                          qcoefficient (&M) E (n - i)))) /\
            (!n. ?r. rational r /\ qcoefficient (&M) E n = Cx r) /\
            qcoefficient (&M) E 0 = Cx(&1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`a:num`; `b:num`] fc2_qe_e) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `4 * a + 6 * b`; `E:complex->complex`] fc2_qe_en)
        THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`1`; `4 * a + 6 * b`; `E:complex->complex`] fc2_qe_en) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN STRIP_TAC THEN
    MP_TAC(GEN_REWRITE_RULE I [MODULAR_FORM_LEVEL_ONE]
     (ASSUME `modular_form (4 * a + 6 * b) (group_carrier modular_group)
      (E:complex->complex)`)) THEN
    STRIP_TAC THEN
    MP_TAC(GEN_REWRITE_RULE I [MODULAR_FORM_LEVEL_ONE]
      (MATCH_MP CUSP_FORM_IMP_MODULAR_FORM DELTA_CUSP_FORM)) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num`; `M:num`; `f:complex->complex`] fc2_fexp1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID]
      (ASSUME `modular_form k (congruence_subgroup_1 M) (f:complex->complex)`))
      THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!B z. B IN group_carrier modular_group /\ z IN upper_halfplane
            ==> ((f:complex->complex)(fractional_linear B z) *
                 (E:complex->complex)(fractional_linear B z) /
                 modular_discriminant(fractional_linear B z) pow m) *
                     modular_discriminant z pow m =
                modular_slash (&k) B f z * E z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_SLASH_NUM] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM COMPLEX_MUL_ASSOC] THEN
      MATCH_MP_TAC fc2_qe_key THEN EXISTS_TAC `4 * a + 6 * b` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
        RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                                    IN_UPPER_HALFPLANE])
        THEN
        ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[MODULAR_DISCRIMINANT_NONZERO];
        ASM_ARITH_TAC;
        MP_TAC(ISPECL [`4 * a + 6 * b`; `B:mat2`; `E:complex->complex`;
                       `z:complex`] fc2_qe_fe) THEN ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`12`; `B:mat2`; `modular_discriminant`; `z:complex`]
               fc2_qe_fe) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(\z. (f:complex->complex) z * (E:complex->complex) z /
           modular_discriminant z pow m) = (G:complex->complex)` THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO; ETA_AX]
      THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN ASM_REWRITE_TAC[ETA_AX];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(C:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
       [UNDISCH_TAC `(C:mat2) IN congruence_subgroup_1 M` THEN
        SIMP_TAC[CONGRUENCE_SUBGROUP_1_ALT; CONGRUENCE_SUBGROUP_0_ALT;
                 IN_ELIM_THM];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`C:mat2`; `z:complex`] o
        check (fun th -> is_forall(concl th) &&
                       free_in `m:num` (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `modular_slash (&k) C (f:complex->complex) z =
          f z` SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(modular_discriminant z pow m = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; ALL_TAC]
       THEN
      SPEC_TAC(`modular_discriminant z pow m`,`t:complex`) THEN
      SPEC_TAC(`(f:complex->complex)(fractional_linear C z) *
                (E:complex->complex)(fractional_linear C z) /
                modular_discriminant(fractional_linear C z) pow m`,`x:complex`)
                THEN
      CONV_TAC COMPLEX_FIELD;
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `bounded_at_infinity
                     (\z. modular_slash (&k) B (f:complex->complex) z *
                          (E:complex->complex) z)` MP_TAC THENL
       [MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN ASM_SIMP_TAC[ETA_AX];
        ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
      MATCH_MP_TAC BOUNDED_AT_INFINITY_EQ THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      X_GEN_TAC `n:num` THEN
      SUBGOAL_THEN
       `qcoefficient (&1)
           (\z. ((f:complex->complex) z * (E:complex->complex) z /
                          modular_discriminant z pow m) *
                              modular_discriminant z pow m) =
        qcoefficient (&1) (\z. f z * E z)` SUBST1_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `~(modular_discriminant z pow m = Cx(&0))` MP_TAC THENL
         [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; ALL_TAC]
         THEN
        SPEC_TAC(`modular_discriminant z pow m`,`t:complex`) THEN
        CONV_TAC COMPLEX_FIELD;
        ALL_TAC] THEN
      MP_TAC(BETA_RULE(ISPECL [`&1:real`; `f:complex->complex`;
        `E:complex->complex`; `qcoefficient (&1) (f:complex->complex)`;
        `qcoefficient (&1) (E:complex->complex)`] QCOEFF_MUL)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LT_01]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC fc2_qe_ratvsum THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       `qcoefficient (&M) (\z. modular_slash (&k) B (f:complex->complex) z *
                         (E:complex->complex) z)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC QCOEFF_MUL THEN
        ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; fc2_sexp]]]) in
  let fc2_eslash = prove
   (`!M k (f:complex->complex) (L:A ring) (iota:A->complex).
        ~(M = 0) /\ EVEN k /\ modular_form k (congruence_subgroup_1 M) f /\
        (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r) /\
        qbar_setting L /\ ring_homomorphism(L,complex_ring) iota
        ==>
        (!n. qcoefficient (&M)
         (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) f) n IN
                 IMAGE iota (ring_carrier L)) /\
            !(sg:A->A) c.
              ring_automorphism L sg /\
              (!x. x IN ring_carrier L /\ ring_pow L x M = ring_1 L
                   ==> sg x = ring_pow L x c)
              ==> !g n. g IN group_carrier modular_group /\
                  (&M:int) divides g$1$2 /\
                        (g$2$2 == &c) (mod &M)
                        ==> qcoefficient (&M)
                              (modular_slash (&k) g
                               (modular_slash (&k)
                                (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) f)) n =
                            iota(sg(@y. y IN ring_carrier L /\
                                        iota y =
                                        qcoefficient (&M)
                                         (modular_slash (&k)
                                             (ring_mat2 (&0) (-- &1) (&1)
                                                 (&0):mat2)
                                                 f) n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `a:num`
      (X_CHOOSE_TAC `b:num`)) o MATCH_MP fc2_weights) THEN
    ABBREV_TAC `E =
        \z:complex. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b` THEN
    ABBREV_TAC `G = \z:complex. (f:complex->complex) z *
                                (E:complex->complex) z /
                                    modular_discriminant z pow m` THEN
    MP_TAC(ISPECL [`M:num`; `k:num`; `f:complex->complex`; `m:num`; `a:num`;
                   `b:num`; `E:complex->complex`; `G:complex->complex`]
      fc2_gfacts) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`M:num`; `m:num`; `G:complex->complex`; `L:A ring`;
                   `iota:A->complex`] QCOEFF_S_MOEBIUS_QBAR_CONJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:num->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(ring_mat2 (&0) (-- &1) (&1) (&0):mat2) IN
        group_carrier modular_group` ASSUME_TAC THENL
     [REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INTEGER_MATRIX_DET_MAT2]
      THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. vsum(0..n) (\i. qcoefficient (&M)
                           (modular_slash (&k)
                            (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) f) i *
                         qcoefficient (&M) (E:complex->complex) (n - i)) =
          (iota:A->complex)(a0 n)`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(ring_mat2 (&0) (-- &1) (&1) (&0):mat2)` o
        check (fun th -> is_forall(concl th) &&
                         can (find_term (fun t -> is_const t &&
                           fst(dest_const t) = "vsum")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `n:num`) THEN
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`L:A ring`; `iota:A->complex`; `I:A->A`;
      `qcoefficient (&M)
          (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
           (f:complex->complex))`;
      `qcoefficient (&M)
          (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
           (f:complex->complex))`;
      `a0:num->A`; `qcoefficient (&M) (E:complex->complex)`] fc2_ldiv) THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM; CX_INJ; REAL_OF_NUM_EQ;
                    ARITH_EQ] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    MAP_EVERY X_GEN_TAC [`sg:A->A`; `c:num`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`g:mat2`; `n0:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`sg:A->A`; `c:num`] o
      check (fun th -> is_forall(concl th) &&
                       can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "ring_automorphism")) (concl th)))
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) g IN
         group_carrier modular_group` ASSUME_TAC THENL
     [MATCH_MP_TAC MAT2_MUL_IN_SL2Z THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. vsum(0..n) (\i. qcoefficient (&M)
                           (modular_slash (&k) g
                            (modular_slash (&k)
                             (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) f)) i *
                         qcoefficient (&M) (E:complex->complex) (n - i)) =
          (iota:A->complex)(sg((a0:num->A) n))`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:num` THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`g:mat2`; `n:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `qcoefficient (&M) (\z. (G:complex->complex)
                           (fractional_linear
                            (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
                                    (fractional_linear g z)) *
                                        modular_discriminant z pow m) =
        qcoefficient (&M)
            (\z.
             G(fractional_linear
               (ring_matrix_mul integer_ring
                (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
                g)
                                   z) * modular_discriminant z pow m)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRACTIONAL_LINEAR_MUL THEN
        SUBGOAL_THEN `fractional_linear g z IN
            upper_halfplane` ASSUME_TAC THENL
         [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
          ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `(g:mat2) IN group_carrier modular_group` THEN
          SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
          ALL_TAC] THEN
        ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o
        SPEC `ring_matrix_mul integer_ring
            (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
            (g:mat2)` o
        check (fun th -> is_forall(concl th) &&
                         can (find_term (fun t -> is_const t &&
                           fst(dest_const t) = "vsum")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `qcoefficient (&M)
           (modular_slash (&k)
            (ring_matrix_mul integer_ring
             (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) g)
                (f:complex->complex)) =
        qcoefficient (&M)
            (modular_slash (&k) g
             (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) f))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        ASM_SIMP_TAC[SLASH_MUL_SL2Z];
        REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`L:A ring`; `iota:A->complex`; `sg:A->A`;
      `qcoefficient (&M)
          (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
           (f:complex->complex))`;
      `qcoefficient (&M)
          (modular_slash (&k) g
           (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
            (f:complex->complex)))`;
      `a0:num->A`; `qcoefficient (&M) (E:complex->complex)`] fc2_ldiv) THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])) in
  let fc2_wq = prove
   (`!k M (f:complex->complex) B.
        ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
            B IN group_carrier modular_group
        ==> qcoefficient (&1)
              (\z. modular_slash (&k) B
               (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) f)
                     (Cx(&M) * z)) =
            qcoefficient (&M)
                (modular_slash (&k) B
                 (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
                  f))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(ring_mat2 (&0) (-- &1) (&1) (&0):mat2) IN
        group_carrier modular_group` ASSUME_TAC THENL
     [REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INTEGER_MATRIX_DET_MAT2]
      THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC fc2_width THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:num`; `M:num`; `f:complex->complex`;
                   `ring_matrix_mul integer_ring
                       (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) (B:mat2)`]
                       fc2_sexp)
                       THEN
    ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z] THEN
    SUBGOAL_THEN
     `qcoefficient (&M)
         (modular_slash (&k)
          (ring_matrix_mul integer_ring (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
           B)
              (f:complex->complex)) =
      qcoefficient (&M)
          (modular_slash (&k) B
           (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) f))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[SLASH_MUL_SL2Z]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    ASM_SIMP_TAC[SLASH_MUL_SL2Z]) in
  let fc2_even = prove
   (`!M k (f:complex->complex) (L:A ring) (iota:A->complex).
        ~(M = 0) /\ EVEN k /\ modular_form k (congruence_subgroup_1 M) f /\
        (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r) /\
        qbar_setting L /\ ring_homomorphism(L,complex_ring) iota
        ==> ?a:num->A.
              (!n. a n IN ring_carrier L) /\
              (!n. qcoefficient (&1)
               (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f) n
                   =
                   iota(a n)) /\
              !(sigma:A->A) c.
                ring_automorphism L sigma /\
                (!x. x IN ring_carrier L /\ ring_pow L x M = ring_1 L
                     ==> sigma x = ring_pow L x c)
                ==> !g n. g IN congruence_subgroup_0 M /\
                    (g$2$2 == &c) (mod &M)
                          ==> qcoefficient (&1)
                                (modular_slash (&k) g
                                 (modular_slash (&k)
                                  (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f)) n
                                      =
                              iota(sigma(a n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`M:num`; `k:num`; `f:complex->complex`; `L:A ring`;
                   `iota:A->complex`] fc2_eslash) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n. (@y. y IN ring_carrier L /\
               (iota:A->complex) y =
               qcoefficient (&M)
                   (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
                    f) n)
                       IN
          ring_carrier L /\
          iota(@y. y IN ring_carrier L /\
                   iota y =
                   qcoefficient (&M)
                       (modular_slash (&k)
                        (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
                        f) n) =
          qcoefficient (&M)
              (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) f)
              n`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:num` THEN CONV_TAC SELECT_CONV THEN
      UNDISCH_TAC
       `!n. qcoefficient (&M)
           (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
            (f:complex->complex)) n IN
            IMAGE (iota:A->complex) (ring_carrier L)` THEN
      DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&1)
         (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f) =
      qcoefficient (&M)
          (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
           (f:complex->complex))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
             [`k:num`; `M:num`; `f:complex->complex`;
              `(ring_matrix_1 integer_ring:mat2)`]
        fc2_wq) THEN
      ASM_REWRITE_TAC[MAT2_ID_IN_SL2Z; SLASH_ID] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN MATCH_ACCEPT_TAC fc2_wslash;
      ALL_TAC] THEN
    EXISTS_TAC
     `\n. @y. y IN ring_carrier L /\
              (iota:A->complex) y =
              qcoefficient (&M)
                  (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
                   f) n`
                  THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`sg:A->A`; `c:num`] THEN STRIP_TAC THEN
    REWRITE_TAC[FORALL_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c0:int`; `d:int`; `n:num`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `a:int`; `b:int`; `c0:int`; `d:int`] fc2_lift) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `(c0:int) = &M * e` THEN DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `qcoefficient (&1)
         (modular_slash (&k) (ring_mat2 a b (&M * e) d:mat2)
          (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f)) =
      qcoefficient (&M)
          (modular_slash (&k) (ring_mat2 a (&M * b) e d:mat2)
           (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
            (f:complex->complex)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:num`; `M:num`; `f:complex->complex`;
                     `(ring_mat2 a (&M * b) e d:mat2)`] fc2_wq) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      MATCH_ACCEPT_TAC fc2_wconj;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`sg:A->A`; `c:num`] o
      check (fun th -> is_forall(concl th) &&
                       can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "ring_automorphism")) (concl th)))
      THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`(ring_mat2 a (&M * b) e d:mat2)`; `n:num`])
    THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_MAT2_COMPONENT]) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT]) in
  let fc2_g1sub = prove
   (`!M N. M divides N
    ==> congruence_subgroup_1 N SUBSET congruence_subgroup_1 M`,
    REWRITE_TAC[num_divides; SUBSET; CONGRUENCE_SUBGROUP_1_ALT;
                CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `A:mat2` THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      can (find_term ((=) `group_carrier modular_group`)) (concl th))) THEN
    REPEAT(POP_ASSUM MP_TAC) THEN INTEGER_TAC) in
  let fc2_fmod = prove
   (`!k M (f:complex->complex) (g:complex->complex).
        modular_form k (congruence_subgroup_1 M) f /\
            modular_form 1 (congruence_subgroup_1 3) g
        ==> modular_form (k + 1) (congruence_subgroup_1 (3 * M))
            (\z. f z * g z)`,
    REWRITE_TAC[MODULAR_FORM_ALT] THEN REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`k:num`; `1`; `congruence_subgroup_1 (3 * M)`;
      `\A:mat2. Cx(&1)`; `\A:mat2. Cx(&1)`; `f:complex->complex`;
      `g:complex->complex`] MODULAR_FORM_MULT_PRODUCT)) THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THENL
     [EXISTS_TAC `congruence_subgroup_1 M`; EXISTS_TAC `congruence_subgroup_1
      3`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC fc2_g1sub THEN NUMBER_TAC) in
  let fc2_wdiag = prove
   (`!k (N:num) (t:num) (f:complex->complex) (z:complex).
       modular_slash (&k) (ring_mat2 (&0) (-- &1) (&(N * t)) (&0):mat2) f z =
       modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0):mat2) f
           (Cx(&t) * z)`,
    REWRITE_TAC[MODULAR_SLASH_NUM; AUTOMORPHY_FACTOR_MAT2;
                FRACTIONAL_LINEAR_MAT2;
                int_of_num_th] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
                COMPLEX_MUL_LID; GSYM REAL_OF_NUM_MUL; CX_MUL;
                COMPLEX_MUL_ASSOC]) in
  let fc2_wconjg = prove
   (`!k (N:num) (t:num) (f:complex->complex) (a:int) (b:int) (e:int) (d:int)
      (z:complex).
       modular_slash (&k) (ring_mat2 a b (&(N * t) * e) d:mat2)
           (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&(N * t)) (&0):mat2) f)
               z =
       modular_slash (&k) (ring_mat2 a (&t * b) (&N * e) d:mat2)
           (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0):mat2) f)
               (Cx(&t) * z)`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `real_of_int(&(N * t) * e) = &N * &t * real_of_int e /\
      real_of_int(&t * b) = &t * real_of_int b /\
      real_of_int(&N * e) = &N * real_of_int e`
    MP_TAC THENL
     [REWRITE_TAC[int_mul_th; int_of_num_th; GSYM REAL_OF_NUM_MUL] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    REWRITE_TAC[MODULAR_SLASH_NUM; AUTOMORPHY_FACTOR_MAT2;
                FRACTIONAL_LINEAR_MAT2;
                int_of_num_th] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; CX_MUL; GSYM REAL_OF_NUM_MUL]) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
                COMPLEX_MUL_LID] THEN
    SUBGOAL_THEN
     `(Cx(&N) * Cx(real_of_int e)) * Cx(&t) * z + Cx(real_of_int d) =
      (Cx(&N) * Cx(&t) * Cx(real_of_int e)) * z + Cx(real_of_int d)`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(&N) * (Cx(real_of_int a) * Cx(&t) * z + Cx(&t) * Cx(real_of_int b)) /
      ((Cx(&N) * Cx(&t) * Cx(real_of_int e)) * z + Cx(real_of_int d)) =
      (Cx(&N) * Cx(&t)) * (Cx(real_of_int a) * z + Cx(real_of_int b)) /
      ((Cx(&N) * Cx(&t) * Cx(real_of_int e)) * z + Cx(real_of_int d))`
    SUBST1_TAC THENL
     [REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING; REFL_TAC]) in
  let fc2_chi =
    let fc2_rule = INTEGER_RULE
     `!x y b c n:int. x * y - b * c = &1 /\ n divides c /\
                      (y == &1) (mod n) ==> (x == &1) (mod n)` in
    prove
   (`!(g:complex->complex) A z.
        modular_form 1 (congruence_subgroup_1 3) g /\
            A IN congruence_subgroup_0 3 /\ z IN upper_halfplane
        ==> ((A$2$2 == &1) (mod &3) ==> modular_slash (&1) A g z = g z) /\
            ((--(A$2$2) == &1) (mod &3)
             ==> modular_slash (&1) A g z = --(g z))`,
    REWRITE_TAC[FORALL_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`g:complex->complex`; `a:int`; `b:int`; `c:int`;
                         `d:int`; `z:complex`] THEN
    REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID] THEN
    STRIP_TAC THEN
    UNDISCH_TAC `ring_mat2 a b c d IN congruence_subgroup_0 3` THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT] THEN
    STRIP_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[CONGRUENCE_SUBGROUP_1_ALT; CONGRUENCE_SUBGROUP_0_ALT;
                  MODULAR_GROUP_CARRIER; IN_ELIM_THM; INTEGER_MATRIX_DET_MAT2;
                  RING_MAT2_COMPONENT] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC fc2_rule THEN
      MAP_EVERY EXISTS_TAC [`d:int`; `b:int`; `c:int`] THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
             [`1`; `(ring_mat2 a b c d:mat2)`; `g:complex->complex`;
              `z:complex`]
        SLASH_NEG) THEN
      REWRITE_TAC[COMPLEX_POW_1; mat2_neg] THEN
      SUBGOAL_THEN `modular_slash (&1) (ring_mat2 (--a) (--b) (--c) (--d)) g z
          = g z`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[CONGRUENCE_SUBGROUP_1_ALT; CONGRUENCE_SUBGROUP_0_ALT;
                    MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                    INTEGER_MATRIX_DET_MAT2;
                    RING_MAT2_COMPONENT] THEN
        REWRITE_TAC[INT_NEG_MUL2; INT_DIVIDES_RNEG] THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC fc2_rule THEN
        MAP_EVERY EXISTS_TAC [`--d:int`; `b:int`; `c:int`] THEN
        ASM_REWRITE_TAC[INT_NEG_MUL2];
        CONV_TAC COMPLEX_RING]]) in
  let fc2_f3m = prove
   (`!k M (f:complex->complex).
        modular_form k (congruence_subgroup_1 M) f
            ==> modular_form k (congruence_subgroup_1 (3 * M)) f`,
    REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MODULAR_FORM_MULT_SUBSET) THEN
    MATCH_MP_TAC fc2_g1sub THEN SIMP_TAC[DIVIDES_LMUL; DIVIDES_REFL]) in
  let fc2_dlift = prove
   (`!N c. coprime(c,N)
    ==> ?a b. (ring_mat2 a b (&N) (&c):mat2) IN congruence_subgroup_0 N`,
    REWRITE_TAC[num_coprime] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (INTEGER_RULE
     `!c n:int. coprime(c,n) ==> ?x y. x * c - y * n = &1`)) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `y:int`] THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT;
                int_divides] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `&1:int` THEN INT_ARITH_TAC) in
  let fc2_phig1 = prove
   (`!k M (f:complex->complex).
        ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f
        ==> !C w. C IN congruence_subgroup_1 M /\ w IN upper_halfplane
                  ==> modular_slash (&k) C
                      (modular_slash (&k)
                       (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f)
                          w =
                      modular_slash (&k)
                          (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f
                          w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!A z. A IN congruence_subgroup_1 M /\ z IN upper_halfplane
         ==> modular_slash (&k) A (f:complex->complex) z = f
         z`
    ASSUME_TAC THENL
     [UNDISCH_TAC `modular_form k (congruence_subgroup_1 M)
      (f:complex->complex)` THEN
      REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[MESON[cases "mat2"]
     `(!C:mat2. P C) <=> (!a b c d. P(ring_mat2 a b c d))`] THEN
    MAP_EVERY X_GEN_TAC
     [`a:int`; `b:int`; `c:int`; `d:int`; `w:complex`] THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_1_ALT; CONGRUENCE_SUBGROUP_0_ALT;
                MODULAR_GROUP_CARRIER; IN_ELIM_THM; RING_MAT2_COMPONENT;
                INTEGER_MATRIX_DET_MAT2; int_divides] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN `&0 <
        ring_matrix_det integer_ring (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)`
        ASSUME_TAC THENL
     [REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_ARITH `&0 * &0 -
                  --(&1) * x:int = x`] THEN
      REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `modular_slash (&k)
         (ring_matrix_mul integer_ring (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
          (ring_mat2 a b (&M * x) d:mat2)) (f:complex->complex) w` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SLASH_MUL THEN
      ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_LT_01];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
         (ring_mat2 a b (&M * x) d:mat2) =
      ring_matrix_mul integer_ring (ring_mat2 d (--x) (--(&M * b)) a:mat2)
          (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; injectivity "mat2"] THEN
      REPEAT CONJ_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SLASH_MUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN
      UNDISCH_TAC `(a:int) * d - b * (&M * x) = &1` THEN INT_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `modular_slash (&k) (ring_mat2 d (--x) (--(&M * b)) a:mat2)
         (f:complex->complex)
        (fractional_linear (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) w) =
      f (fractional_linear (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) w)`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE] THEN
      REWRITE_TAC[CONGRUENCE_SUBGROUP_1_ALT; CONGRUENCE_SUBGROUP_0_ALT;
                  MODULAR_GROUP_CARRIER; IN_ELIM_THM; RING_MAT2_COMPONENT;
                  INTEGER_MATRIX_DET_MAT2; int_divides] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(a:int) * d - b * (&M * x) = &1` THEN INT_ARITH_TAC;
        EXISTS_TAC `--b:int` THEN INT_ARITH_TAC];
      REWRITE_TAC[MODULAR_SLASH_NUM] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      DISCH_THEN SUBST1_TAC THEN REFL_TAC]) in
  let fc2_fwid = prove
   (`!k M (f:complex->complex) (h:complex->complex) (z:complex).
        ~(M = 0) /\ z IN upper_halfplane /\
        (!w. w IN upper_halfplane
             ==> modular_slash (&1) (ring_mat2 (&0) (-- &1) (&3) (&0):mat2) h w
                 =
                 --ii / Cx(sqrt(&3)) * h w)
        ==> modular_slash (&(k + 1))
            (ring_mat2 (&0) (-- &1) (&(3 * M)) (&0):mat2)
            (\w. f w * h w) z =
            --ii / Cx(sqrt(&3)) *
            (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f
             (Cx(&3) * z) *
             h(Cx(&M) * z))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[SLASH_PRODUCT] THEN
    CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
    MP_TAC(ISPECL [`k:num`; `M:num`; `3`; `f:complex->complex`;
                   `z:complex`] fc2_wdiag) THEN
    MP_TAC(ISPECL [`1`; `3`; `M:num`; `h:complex->complex`;
                   `z:complex`] fc2_wdiag) THEN
    REWRITE_TAC[ARITH_RULE `(M:num) * 3 = 3 * M`] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&M) * z`) THEN REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
      REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_CX] THEN
      ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ];
      DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING]) in
  let fc2_fwidg = prove
   (`!k M (f:complex->complex) (h:complex->complex) a b e d (z:complex).
        ~(M = 0) /\ z IN upper_halfplane /\
        (!w. w IN upper_halfplane
             ==> modular_slash (&1) (ring_mat2 (&0) (-- &1) (&3) (&0):mat2) h w
                 =
                 --ii / Cx(sqrt(&3)) * h w) /\
        (ring_mat2 a b (&(3 * M) * e) d:mat2) IN group_carrier modular_group
        ==> modular_slash (&(k + 1)) (ring_mat2 a b (&(3 * M) * e) d:mat2)
            (modular_slash (&(k + 1))
             (ring_mat2 (&0) (-- &1) (&(3 * M)) (&0):mat2)
             (\w. f w * h w)) z =
            --ii / Cx(sqrt(&3)) *
            (modular_slash (&k) (ring_mat2 a (&3 * b) (&M * e) d:mat2)
             (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f)
                 (Cx(&3) * z) *
             modular_slash (&1) (ring_mat2 a (&M * b) (&3 * e) d:mat2) h
                 (Cx(&M) * z))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[SLASH_PRODUCT] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL [`k:num`; `M:num`; `3`; `f:complex->complex`;
                   `a:int`; `b:int`; `e:int`; `d:int`; `z:complex`]
           fc2_wconjg) THEN
    MP_TAC(ISPECL [`1`; `3`; `M:num`; `h:complex->complex`;
                   `a:int`; `b:int`; `e:int`; `d:int`; `z:complex`]
           fc2_wconjg) THEN
    REWRITE_TAC[ARITH_RULE `(M:num) * 3 = 3 * M`] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    SUBGOAL_THEN
     `modular_slash (&1) (ring_mat2 a (&M * b) (&3 * e) d:mat2)
         (modular_slash (&1) (ring_mat2 (&0) (-- &1) (&3) (&0):mat2) h)
             (Cx(&M) * z)
             =
      --ii / Cx(sqrt(&3)) *
      modular_slash (&1) (ring_mat2 a (&M * b) (&3 * e) d:mat2) h (Cx(&M) * z)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC
       `fractional_linear (ring_mat2 a (&M * b) (&3 * e) d:mat2) (Cx(&M) * z)`)
       THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN CONJ_TAC THENL
         [UNDISCH_TAC `(ring_mat2 a b (&(3 * M) * e) d:mat2) IN
          group_carrier modular_group` THEN
          REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                      INTEGER_MATRIX_DET_MAT2; GSYM
                      INT_OF_NUM_MUL] THEN
          INT_ARITH_TAC;
          UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
          REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_CX] THEN
          ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ]];
        REWRITE_TAC[MODULAR_SLASH_NUM] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
        DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING];
      CONV_TAC COMPLEX_RING]) in
  let fc2_rootpow = prove
   (`!N (L:A ring) (iota:A->complex) w.
        ~(N = 0) /\ qbar_setting L /\ ring_homomorphism(L,complex_ring) iota /\
        w IN ring_carrier L /\ iota w = cexp(Cx(&2) * Cx pi * ii / Cx(&N))
        ==> !x. x IN ring_carrier L /\ ring_pow L x N = ring_1 L
                ==> ?j. j < N /\ x = ring_pow L w j`,
    REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`L:A ring`; `complex_ring`; `iota:A->complex`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p /\ (q ==> r) ==> p \/ q ==> r`) THEN CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `ring_1 L:A`) THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1
          th]) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; CX_INJ] THEN REAL_ARITH_TAC;
      REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `((iota:A->complex) x) pow N = Cx(&1)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM COMPLEX_RING_POW;
        GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
        MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{z | z pow N = Cx(&1)} =
      {cexp(Cx(&2) * Cx pi * ii * Cx(&j / &N)) | j | j < N}`
    ASSUME_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
      ASM_SIMP_TAC[FINITE_COMPLEX_ROOTS_UNITY; CARD_COMPLEX_ROOTS_UNITY; LE_1;
                   FINITE_CARD_COMPLEX_ROOTS_UNITY_EXPLICIT] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[COMPLEX_ROOT_UNITY];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(iota:A->complex) x IN
      {cexp(Cx(&2) * Cx pi * ii * Cx(&j / &N)) | j | j < N}`
    MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_POW; GSYM CEXP_N] THEN AP_TERM_TAC THEN
    REWRITE_TAC[CX_DIV; complex_div] THEN CONV_TAC COMPLEX_RING) in
  let fc2_zeta = prove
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
  let fc2_kap = prove
   (`!(L:A ring) (iota:A->complex).
        qbar_setting L /\ ring_homomorphism(L,complex_ring) iota
        ==> ?t. t IN ring_carrier L /\ iota t = ii * Cx(sqrt(&3)) /\
                !(sigma:A->A) c'.
                  ring_automorphism L sigma /\
                  (!x. x IN ring_carrier L /\ ring_pow L x 3 = ring_1 L
                       ==> sigma x = ring_pow L x c')
                  ==> (c' MOD 3 = 1 ==> iota(sigma t) = ii * Cx(sqrt(&3))) /\
                      (c' MOD 3 = 2
                       ==> iota(sigma t) = --(ii * Cx(sqrt(&3))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`3`; `L:A ring`; `iota:A->complex`] fc2_zeta) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `((iota:A->complex) w + iota w) + Cx(&1) = ii * Cx(sqrt(&3)) /\
      ~((iota:A->complex) w = Cx(&1))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `Cx(&2) * Cx pi * ii / Cx(&3) = ii * Cx(pi / &2 + pi / &6)`
      SUBST1_TAC THENL
       [REWRITE_TAC[REAL_ARITH `pi / &2 + pi / &6 = &2 * pi / &3`;
                    CX_MUL; CX_DIV; complex_div] THEN
        CONV_TAC COMPLEX_RING;
        REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; COS_ADD; SIN_ADD;
                    COS_PI2; SIN_PI2; COS_PI6; SIN_PI6] THEN
        REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_NEG; IM_NEG; RE_MUL_II;
                    IM_MUL_II; RE_CX; IM_CX] THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    UNDISCH_THEN `(iota:A->complex) w = cexp(Cx(&2) * Cx pi * ii / Cx(&3))`
     (K ALL_TAC) THEN
    SUBGOAL_THEN `((iota:A->complex) w) pow 3 = Cx(&1)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM COMPLEX_RING_POW;
        GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
        MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN `((iota:A->complex) w) pow 2 = --(iota w) - Cx(&1)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `~((iota:A->complex) w = Cx(&1))` THEN
      UNDISCH_TAC `((iota:A->complex) w) pow 3 = Cx(&1)` THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. (iota:A->complex)(ring_pow L w n) = iota w pow (n MOD 3)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th])
          THEN
      REWRITE_TAC[COMPLEX_RING_POW] THEN
      SUBGOAL_THEN `n = 3 * n DIV 3 + n MOD 3`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [ARITH_TAC;
        ASM_REWRITE_TAC[COMPLEX_POW_ADD; GSYM COMPLEX_POW_POW;
                        COMPLEX_POW_ONE; COMPLEX_MUL_LID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier L
          ==> (iota:A->complex)(ring_add L (ring_add L y y) (ring_1 L)) =
              (iota y + iota y) + Cx(&1)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
        MATCH_MP RING_HOMOMORPHISM_1 th; RING_ADD; RING_1]) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    EXISTS_TAC `ring_add L (ring_add L w w) (ring_1 L):A` THEN
    ASM_SIMP_TAC[RING_ADD; RING_1] THEN
    MAP_EVERY X_GEN_TAC [`sg:A->A`; `c':num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(L,L) (sg:A->A)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
      MATCH_MP RING_HOMOMORPHISM_1 th; RING_ADD; RING_1]) THEN
    ASM_SIMP_TAC[RING_POW] THEN CONJ_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_POW_1] THEN
    UNDISCH_TAC `((iota:A->complex) w + iota w) + Cx(&1) = ii * Cx(sqrt(&3))`
        THEN
    CONV_TAC COMPLEX_RING) in
  let fc2_expext = prove
   (`!M (L:A ring) (iota:A->complex) (sigma:A->A) c.
        ~(M = 0) /\ qbar_setting L /\ ring_homomorphism(L,complex_ring) iota /\
        ring_automorphism L sigma /\
        (!x. x IN ring_carrier L /\ ring_pow L x M = ring_1 L
             ==> sigma x = ring_pow L x c)
        ==> ?c'. coprime(c',3 * M) /\ (c' == c) (mod M) /\
                 !x. x IN ring_carrier L /\ ring_pow L x (3 * M) = ring_1 L
                     ==> sigma x = ring_pow L x c'`,
    MAP_EVERY X_GEN_TAC
     [`M:num`; `L:A ring`; `iota:A->complex`; `sg:A->A`; `c:num`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`3 * M`; `L:A ring`; `iota:A->complex`] fc2_zeta) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!a b. ring_pow L (w:A) a = ring_pow L w b ==> (a == b) (mod (3 * M))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `iota:A->complex`) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW
       (ASSUME `ring_homomorphism(L,complex_ring) (iota:A->complex)`)) THEN
      DISCH_THEN(fun th -> SIMP_TAC[th; ASSUME `(w:A) IN ring_carrier L`]) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_POW; GSYM CEXP_N] THEN
      SUBGOAL_THEN
       `!j. Cx(&j) * (Cx(&2) * Cx pi * ii / Cx(&(3 * M))) =
            Cx(&2) * Cx pi * ii * Cx(&j / &(3 * M))`
      (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN REWRITE_TAC[CX_DIV; complex_div] THEN CONV_TAC
           COMPLEX_RING;
        MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
        MATCH_MP_TAC COMPLEX_ROOT_UNITY_EQ THEN
        ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(L,L) (sg:A->A)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`3 * M`; `L:A ring`; `iota:A->complex`; `w:A`]
      fc2_rootpow) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN DISCH_THEN(LABEL_TAC "R") THEN
    UNDISCH_TAC `ring_automorphism L (sg:A->A)` THEN
    REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!h:A->A. ring_homomorphism(L,L) h
               ==> h w IN ring_carrier L /\
                   ring_pow L (h w) (3 * M) = ring_1 L`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THENL
       [UNDISCH_TAC `ring_homomorphism(L,L) (h:A->A)` THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW
          (ASSUME `ring_homomorphism(L,L) (h:A->A)`)) THEN
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_1
          (ASSUME `ring_homomorphism(L,L) (h:A->A)`)) THEN
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    USE_THEN "R" (MP_TAC o SPEC `(sg:A->A) w`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` (ASSUME_TAC o CONJUNCT2)) THEN
    EXISTS_TAC `d:num` THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier L /\ ring_pow L x (3 * M) = ring_1 L
          ==> (sg:A->A) x = ring_pow L x d`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      USE_THEN "R" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` (SUBST1_TAC o CONJUNCT2)) THEN
      SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
        (ASSUME `ring_homomorphism(L,L) (sg:A->A)`);
        ASSUME `(w:A) IN ring_carrier L`;
        ASSUME `(sg:A->A) w = ring_pow L w d`; RING_POW_POW] THEN
      REWRITE_TAC[MULT_SYM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "R" (MP_TAC o SPEC `(g:A->A) w`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:num` (ASSUME_TAC o CONJUNCT2)) THEN
      SUBGOAL_THEN `ring_pow L (w:A) (d * e) = ring_pow L w 1` MP_TAC THENL
       [TRANS_TAC EQ_TRANS `(sg:A->A)((g:A->A) w)` THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
            (ASSUME `ring_homomorphism(L,L) (sg:A->A)`);
            ASSUME `(w:A) IN ring_carrier L`;
            ASSUME `(sg:A->A) w = ring_pow L w d`; RING_POW_POW];
          ASM_SMT_TAC[RING_POW_1]];
        DISCH_THEN(MP_TAC o MATCH_MP (ASSUME
         `!a b. ring_pow L (w:A) a = ring_pow L w b
                ==> (a == b) (mod (3 * M))`)) THEN
        CONV_TAC NUMBER_RULE];
      SUBGOAL_THEN `ring_pow L (w:A) (d * 3) = ring_pow L w (3 * c)` MP_TAC
          THENL
       [TRANS_TAC EQ_TRANS `(sg:A->A)(ring_pow L w 3)` THEN CONJ_TAC THENL
         [SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
            (ASSUME `ring_homomorphism(L,L) (sg:A->A)`);
            ASSUME `(w:A) IN ring_carrier L`;
            ASSUME `(sg:A->A) w = ring_pow L w d`; RING_POW_POW];
          MP_TAC(SPEC `ring_pow L (w:A) 3` (ASSUME
           `!x. x IN ring_carrier L /\ ring_pow L x M = ring_1 L
                ==> (sg:A->A) x = ring_pow L x c`)) THEN
          SIMP_TAC[RING_POW; RING_POW_POW; ASSUME `(w:A) IN ring_carrier L`;
                   ASSUME `ring_pow L (w:A) (3 * M) = ring_1 L`]];
        DISCH_THEN(MP_TAC o MATCH_MP (ASSUME
         `!a b. ring_pow L (w:A) a = ring_pow L w b
                ==> (a == b) (mod (3 * M))`)) THEN
        DISCH_THEN(ACCEPT_TAC o MATCH_MP (MP (SPEC `3:num` (NUMBER_RULE
         `!k:num. ~(k = 0)
                  ==> !a b m:num. (a * k == k * b) (mod (k * m))
                                  ==> (a == b) (mod m)`))
         (ARITH_RULE `~(3 = 0)`)))]]) in
  let fc2_hm = prove
   (`!M (h:complex->complex).
        ~(M = 0) /\ modular_form 1 (congruence_subgroup_1 3) h
        ==> !z. z IN upper_halfplane
                ==> ((\n. qcoefficient (&M) h n * nome (&1) z pow n) sums
                     h(Cx(&M) * z)) (from 0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!w. w IN upper_halfplane
          ==> ((\n. qcoefficient (&M) h n * nome (&M) w pow n) sums h w)
              (from 0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC QCOEFF THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
        ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        UNDISCH_TAC `modular_form 1 (congruence_subgroup_1 3)
            (h:complex->complex)` THEN
        REWRITE_TAC[MODULAR_FORM] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL
                      [`(ring_mat2 (&1) (&M) (&0) (&1):mat2)`; `z:complex`] o
          check (is_forall o concl)) THEN
        ASM_REWRITE_TAC[SLASH_TPOW; int_of_num_th;
                        CONGRUENCE_SUBGROUP_1_TRANSLATION];
        UNDISCH_TAC `modular_form 1 (congruence_subgroup_1 3)
            (h:complex->complex)` THEN
        REWRITE_TAC[MODULAR_FORM] THEN
        MESON_TAC[SLASH_ID; MAT2_ID_IN_SL2Z]];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `nome (&1) z = nome (&M) (Cx(&M) * z)` SUBST1_TAC THENL
     [REWRITE_TAC[nome] THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `~(Cx(&M) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
    REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_CX] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC) in
  let fc2_s1 = prove
   (`!M k (f:complex->complex) (h:complex->complex).
        ~(M = 0) /\ ODD k /\ modular_form k (congruence_subgroup_1 M) f /\
        (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r) /\
        modular_form 1 (congruence_subgroup_1 3) h /\
        (!n. ?r. rational r /\ qcoefficient (&1) h n = Cx r)
        ==> ~(3 * M = 0) /\ EVEN(k + 1) /\
            modular_form (k + 1) (congruence_subgroup_1 (3 * M))
                (\z. f z * h z) /\
            (!n. ?r. rational r /\
             qcoefficient (&1) (\z. f z * h z) n = Cx r)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      ASM_REWRITE_TAC[EVEN_ADD; ARITH; GSYM NOT_ODD];
      MATCH_MP_TAC fc2_fmod THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`&1:real`; `f:complex->complex`; `h:complex->complex`;
                     `qcoefficient (&1) (f:complex->complex)`;
                     `qcoefficient (&1) (h:complex->complex)`] QCOEFF_MUL) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THEN ASM_SMT_TAC[fc2_fexp1];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN GEN_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC fc2_qe_ratvsum THEN ASM_REWRITE_TAC[]]) in
  let fc2_s3 = prove
   (`!k M (f:complex->complex) B.
        ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
            B IN group_carrier modular_group
        ==> !z. z IN upper_halfplane
                ==> ((\n. qcoefficient (&(3 * M)) (modular_slash (&k) B f) n *
                          nome (&1) z pow n) sums
                     modular_slash (&k) B f (Cx(&(3 * M)) * z)) (from 0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!w. w IN upper_halfplane
          ==> ((\n. qcoefficient (&(3 * M)) (modular_slash (&k) B f) n *
                    nome (&(3 * M)) w pow n) sums modular_slash (&k) B f w)
                        (from 0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC fc2_sexp THEN ASM_SIMP_TAC[fc2_f3m] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `nome (&1) z = nome (&(3 * M)) (Cx(&(3 * M)) * z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[nome] THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `~(Cx(&(3 * M)) = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
        CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
    REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_CX] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC) in
  let fc2_s4 = prove
   (`!(G:complex->complex) (X:complex->complex) (Y:complex->complex)
      (x:num->complex) (b:num->complex) (c:complex).
        (!z. z IN upper_halfplane ==> G z = c * (X z * Y z)) /\
        (!z. z IN upper_halfplane
         ==> ((\n. x n * nome (&1) z pow n) sums X z) (from 0)) /\
        (!z. z IN upper_halfplane
         ==> ((\n. b n * nome (&1) z pow n) sums Y z) (from 0))
        ==> !n. qcoefficient (&1) G n = c * vsum(0..n) (\i. x i * b(n - i))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `qcoefficient (&1) G =
        (\n. c * vsum(0..n) (\i. x i * b(n - i)))`
     (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`&1:real`; `X:complex->complex`; `Y:complex->complex`;
                   `x:num->complex`; `b:num->complex`] QEXPANSION_MUL) THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `c:complex` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC]) in
  let fc2_s7 = prove
   (`!k M (f:complex->complex) B.
        ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
            B IN group_carrier modular_group
        ==> !n. qcoefficient (&(3 * M)) (modular_slash (&k) B f) (3 * n) =
                qcoefficient (&M) (modular_slash (&k) B f) n`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`&M:real`; `modular_slash (&k) B (f:complex->complex)`; `3`]
      QCOEFF_NAT_MUL_WIDTH) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULAR_FORM_ALT]) THEN
      REWRITE_TAC[modular_form_mult; COMPLEX_MUL_LID] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; ARITH_EQ] THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(B:mat2) IN group_carrier modular_group` THEN
        SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC SLASH_PERIODIC_GAMMAN THEN
        ASM_MESON_TAC[GAMMAN_SUBSET_GAMMA1; SUBSET]];
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN X_GEN_TAC `n:num` THEN
      SUBGOAL_THEN `3 divides 3 * n /\ (3 * n) DIV 3 = n` STRIP_ASSUME_TAC
      THENL
       [CONJ_TAC THENL
        [MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL];
         MATCH_MP_TAC DIV_MULT THEN ARITH_TAC];
        ASM_REWRITE_TAC[]]]) in
  let fc2_s5x = prove
   (`!k M (f:complex->complex) g.
        ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
            g IN congruence_subgroup_0 M
        ==> ?x:num->complex.
              (!z. z IN upper_halfplane
                   ==> ((\n. x n * nome (&1) z pow n) sums
                        modular_slash (&k) g
                            (modular_slash (&k)
                             (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f)
                          (Cx(&3) * z)) (from 0)) /\
              (!n. x(3 * n) =
                   qcoefficient (&1)
                     (modular_slash (&k) g
                      (modular_slash (&k)
                       (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
                       f)) n)`,
    REWRITE_TAC[FORALL_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `M:num`; `f:complex->complex`;
                         `a:int`; `b:int`; `c:int`; `d:int`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP fc2_lift) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC) THEN
    UNDISCH_THEN `c:int = &M * e` SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(ring_mat2 (&0) (-- &1) (&1) (&0):mat2) IN
        group_carrier modular_group` ASSUME_TAC THENL
     [REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INTEGER_MATRIX_DET_MAT2]
      THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC
     `qcoefficient (&(3 * M))
        (modular_slash (&k)
         (ring_matrix_mul integer_ring (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
          (ring_mat2 a (&M * b) e d:mat2)) (f:complex->complex))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:num`; `M:num`; `f:complex->complex`;
        `ring_matrix_mul integer_ring (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
            (ring_mat2 a (&M * b) e d:mat2)`]
        fc2_s3) THEN
      ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z] THEN
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[fc2_wconj] THEN
      SUBGOAL_THEN `Cx(&M) * Cx(&3) * z = Cx(&(3 * M)) * z` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      MATCH_MP_TAC SLASH_MUL_SL2Z THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
      REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_CX] THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL [`k:num`; `M:num`; `f:complex->complex`;
        `ring_matrix_mul integer_ring (ring_mat2 (&0) (-- &1) (&1) (&0):mat2)
            (ring_mat2 a (&M * b) e d:mat2)`]
        fc2_s7) THEN
      ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN
       `modular_slash (&k) (ring_mat2 a b (&M * e) d:mat2)
           (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
            (f:complex->complex)) =
        (\z. modular_slash (&k) (ring_mat2 a (&M * b) e d:mat2)
         (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&1) (&0):mat2) f)
             (Cx(&M) * z))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; fc2_wconj]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:num`; `M:num`; `f:complex->complex`;
                     `(ring_mat2 a (&M * b) e d:mat2)`] fc2_wq) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[SLASH_MUL_SL2Z]]) in
  let fc2_m3 = prove
   (`!c'. (c' MOD 3 = 1 ==> (&c':int == &1) (mod &3)) /\
          (c' MOD 3 = 2 ==> (--(&c'):int == &1) (mod &3))`,
    GEN_TAC THEN
    MP_TAC(SPECL [`c':num`; `3`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
    MAP_EVERY ABBREV_TAC [`q = c' DIV 3`; `r = c' MOD 3`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    CONJ_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[int_congruent; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THENL
     [EXISTS_TAC `&q:int` THEN INT_ARITH_TAC;
      EXISTS_TAC `--(&q + &1):int` THEN INT_ARITH_TAC]) in
  let fc2_s5c = prove
   (`!k M (f:complex->complex) (h:complex->complex) a1 b1 c' g z.
        ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
        modular_form 1 (congruence_subgroup_1 3) h /\
        (!w. w IN upper_halfplane
             ==> modular_slash (&1) (ring_mat2 (&0) (-- &1) (&3) (&0):mat2) h w
                 =
                 --ii / Cx(sqrt(&3)) * h w) /\
        (ring_mat2 a1 b1 (&(3 * M)) (&c'):mat2) IN
            congruence_subgroup_0 (3 * M) /\
        g IN congruence_subgroup_0 M /\ (g$2$2 == &c') (mod &M) /\
            z IN upper_halfplane
        ==> (c' MOD 3 = 1
             ==> modular_slash (&(k + 1))
                 (ring_mat2 a1 b1 (&(3 * M)) (&c'):mat2)
                 (modular_slash (&(k + 1))
                  (ring_mat2 (&0) (-- &1) (&(3 * M)) (&0):mat2)
                      (\w. f w * h w)) z =
                 --ii / Cx(sqrt(&3)) *
                 (modular_slash (&k) g
                  (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
                   f)
                    (Cx(&3) * z) * h(Cx(&M) * z))) /\
            (c' MOD 3 = 2
             ==> modular_slash (&(k + 1))
                 (ring_mat2 a1 b1 (&(3 * M)) (&c'):mat2)
                 (modular_slash (&(k + 1))
                  (ring_mat2 (&0) (-- &1) (&(3 * M)) (&0):mat2)
                      (\w. f w * h w)) z =
                 --(--ii / Cx(sqrt(&3))) *
                 (modular_slash (&k) g
                  (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
                   f)
                    (Cx(&3) * z) * h(Cx(&M) * z)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `a1 * &c' - b1 * &(3 * M):int = &1` ASSUME_TAC THENL
     [UNDISCH_TAC `(ring_mat2 a1 b1 (&(3 * M)) (&c'):mat2) IN
      congruence_subgroup_0 (3 * M)` THEN
      REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; MODULAR_GROUP_CARRIER;
                  IN_ELIM_THM; INTEGER_MATRIX_DET_MAT2] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!w t. w IN upper_halfplane /\ 0 < t
        ==> Cx(&t) * w IN upper_halfplane`
    ASSUME_TAC THENL
     [REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_CX] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:num`; `M:num`; `f:complex->complex`; `h:complex->complex`;
                   `a1:int`; `b1:int`; `&1:int`; `&c':int`; `z:complex`]
      fc2_fwidg) THEN
    REWRITE_TAC[INT_MUL_RID] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                      INTEGER_MATRIX_DET_MAT2]; DISCH_THEN
      SUBST1_TAC] THEN
    SUBGOAL_THEN
     `modular_slash (&k) (ring_mat2 a1 (&3 * b1) (&M) (&c'):mat2)
         (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f)
             (Cx(&3) * z)
             =
      modular_slash (&k) g
          (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f)
              (Cx(&3) * z)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SLASH_GAMMA0_CONG THEN EXISTS_TAC `M:num` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC fc2_phig1 THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; MODULAR_GROUP_CARRIER;
                    IN_ELIM_THM; INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT]
        THEN
        REWRITE_TAC[INT_DIVIDES_REFL] THEN
        UNDISCH_TAC `a1 * &c' - b1 * &(3 * M):int = &1` THEN
        REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING;
        ASM_REWRITE_TAC[];
        REWRITE_TAC[RING_MAT2_COMPONENT] THEN ASM_MESON_TAC[INT_CONG_SYM];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ring_mat2 a1 (&M * b1) (&3) (&c'):mat2) IN
        congruence_subgroup_0 3` ASSUME_TAC THENL
     [REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; MODULAR_GROUP_CARRIER;
                  IN_ELIM_THM; INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT]
      THEN
      REWRITE_TAC[INT_DIVIDES_REFL] THEN
      UNDISCH_TAC `a1 * &c' - b1 * &(3 * M):int = &1` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`h:complex->complex`; `(ring_mat2 a1 (&M * b1) (&3) (&c'):mat2)`;
                   `Cx(&M) * z`] fc2_chi) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REWRITE_TAC[RING_MAT2_COMPONENT] THEN STRIP_TAC] THEN
    MP_TAC(SPEC `c':num` fc2_m3) THEN STRIP_TAC THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `modular_slash (&1) (ring_mat2 a1 (&M * b1) (&3) (&c'):mat2)
      h
      (Cx(&M) * z) =
                    h(Cx(&M) * z)` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; CONV_TAC COMPLEX_RING];
      SUBGOAL_THEN `modular_slash (&1) (ring_mat2 a1 (&M * b1) (&3) (&c'):mat2)
          h
          (Cx(&M) * z) =
                    --h(Cx(&M) * z)` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; CONV_TAC COMPLEX_RING]]) in
  let fc2_bh = prove
   (`!M (h:complex->complex).
        ~(M = 0) /\ modular_form 1 (congruence_subgroup_1 3) h /\
        (!n. ?r. rational r /\ qcoefficient (&1) h n = Cx r) /\
        qcoefficient (&1) h 0 = Cx(&1)
        ==> (!n. ?r. rational r /\ qcoefficient (&M) h n = Cx r) /\
            ~(qcoefficient (&M) h 0 = Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`&1:real`; `h:complex->complex`; `M:num`]
      QCOEFF_NAT_MUL_WIDTH) THEN
    REWRITE_TAC[REAL_MUL_RID] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_01] THEN REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        UNDISCH_TAC `modular_form 1 (congruence_subgroup_1 3)
            (h:complex->complex)` THEN
        REWRITE_TAC[MODULAR_FORM] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL
                      [`(ring_mat2 (&1) (&1) (&0) (&1):mat2)`; `z:complex`] o
          check (is_forall o concl)) THEN
        ASM_REWRITE_TAC[SLASH_TPOW; int_of_num_th;
                        CONGRUENCE_SUBGROUP_1_TRANSLATION];
        UNDISCH_TAC `modular_form 1 (congruence_subgroup_1 3)
            (h:complex->complex)` THEN
        REWRITE_TAC[MODULAR_FORM] THEN
        MESON_TAC[SLASH_ID; MAT2_ID_IN_SL2Z]];
      DISCH_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[RATIONAL_NUM];
      ASM_SIMP_TAC[DIVIDES_0; DIV_0; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]]) in
  let fc2_kconv = prove
   (`!(G:complex->complex) (X:complex->complex) (Y:complex->complex)
      (x:num->complex) (b:num->complex) (kap:complex) (s:complex)
      (v:num->complex).
        (!z. z IN upper_halfplane ==> G z = kap * (X z * Y z)) /\
        (!z. z IN upper_halfplane
         ==> ((\n. x n * nome (&1) z pow n) sums X z) (from 0)) /\
        (!z. z IN upper_halfplane
         ==> ((\n. b n * nome (&1) z pow n) sums Y z) (from 0)) /\
        (!n. qcoefficient (&1) G n = v n) /\ s * kap = Cx(&1)
        ==> !n. vsum(0..n) (\i. x i * b(n - i)) = s * v n`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
    MP_TAC(ISPECL [`G:complex->complex`; `X:complex->complex`;
                   `Y:complex->complex`; `x:num->complex`; `b:num->complex`;
                   `kap:complex`] fc2_s4) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    UNDISCH_TAC `s * kap = Cx(&1)` THEN CONV_TAC COMPLEX_RING) in
  let fc2_kk = prove
   (`ii * Cx(sqrt(&3)) * (--ii / Cx(sqrt(&3))) = Cx(&1) /\
     --(ii * Cx(sqrt(&3))) * --(--ii / Cx(sqrt(&3))) = Cx(&1)`,
    SUBGOAL_THEN `~(Cx(sqrt(&3)) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; SQRT_EQ_0] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD) in
  let fc2_odd = prove
   (`!M k (f:complex->complex) (L:A ring) (iota:A->complex).
        ~(M = 0) /\ ODD k /\ modular_form k (congruence_subgroup_1 M) f /\
        (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r) /\
        qbar_setting L /\ ring_homomorphism(L,complex_ring) iota
        ==> ?a:num->A.
              (!n. a n IN ring_carrier L) /\
              (!n. qcoefficient (&1)
               (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f) n
                   =
                   iota(a n)) /\
              !(sigma:A->A) c.
                ring_automorphism L sigma /\
                (!x. x IN ring_carrier L /\ ring_pow L x M = ring_1 L
                     ==> sigma x = ring_pow L x c)
                ==> !g n. g IN congruence_subgroup_0 M /\
                    (g$2$2 == &c) (mod &M)
                          ==> qcoefficient (&1)
                                (modular_slash (&k) g
                                 (modular_slash (&k)
                                  (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f)) n
                                      =
                              iota(sigma(a n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC
      EXISTS_WEIGHT_ONE_GAMMA1_THREE_SLASH_FRICKE_EQ_SMUL THEN
    MP_TAC(ISPECL [`M:num`; `k:num`; `f:complex->complex`;
                   `h:complex->complex`] fc2_s1) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`3 * M`; `k + 1`;
      `\z:complex. (f:complex->complex) z * (h:complex->complex) z`;
      `L:A ring`; `iota:A->complex`] fc2_even) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `A:num->A` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Aconj")))) THEN
    MP_TAC(ISPECL [`L:A ring`; `iota:A->complex`] fc2_kap) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kap")))) THEN
    MP_TAC(ISPECL [`M:num`; `h:complex->complex`] fc2_bh) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix_1 integer_ring IN
        congruence_subgroup_0 M` ASSUME_TAC THENL
     [REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM; MAT2_ID_IN_SL2Z] THEN
      REWRITE_TAC[INTEGER_MATRIX_1_MAT2; RING_MAT2_COMPONENT; INT_DIVIDES_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`k:num`; `M:num`; `f:complex->complex`;
            `(ring_matrix_1 integer_ring:mat2)`]
      fc2_s5x) THEN
    ASM_REWRITE_TAC[SLASH_ID] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!n. vsum(0..n) (\i. x i * qcoefficient (&M) (h:complex->complex) (n - i))
         =
          (iota:A->complex)(ring_mul L t ((A:num->A) n))`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL
       [`modular_slash (&(k + 1)) (ring_mat2 (&0) (-- &1) (&(3 * M)) (&0):mat2)
        (\z:complex. (f:complex->complex) z * (h:complex->complex) z)`;
        `\z. modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
            (f:complex->complex)
               (Cx(&3) * z)`;
        `\z. (h:complex->complex)(Cx(&M) * z)`;
        `x:num->complex`; `qcoefficient (&M) (h:complex->complex)`;
        `--ii / Cx(sqrt(&3))`; `ii * Cx(sqrt(&3))`;
        `\n. (iota:A->complex)((A:num->A) n)`] fc2_kconv) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
          MATCH_MP_TAC fc2_fwid THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[];
          REWRITE_TAC[] THEN MATCH_MP_TAC fc2_hm THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[];
          REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; fc2_kk]];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(L,complex_ring) (iota:A->complex)`);
        COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. (x:num->complex) n IN IMAGE (iota:A->complex) (ring_carrier L)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`L:A ring`; `iota:A->complex`; `I:A->A`;
        `x:num->complex`; `x:num->complex`;
        `\n. ring_mul L t ((A:num->A) n)`; `qcoefficient (&M)
            (h:complex->complex)`]
        fc2_ldiv) THEN
      ASM_SIMP_TAC[RING_AUTOMORPHISM_I; I_THM; RING_MUL] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. (@y. y IN ring_carrier L /\
               (iota:A->complex) y =
               qcoefficient (&1)
                   (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
                    (f:complex->complex)) m) IN ring_carrier L /\
          iota(@y. y IN ring_carrier L /\
                   iota y =
                   qcoefficient (&1)
                       (modular_slash (&k)
                        (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
                        f) m) =
          qcoefficient (&1)
              (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f)
              m`
    ASSUME_TAC THENL
     [GEN_TAC THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[IN_IMAGE];
      ALL_TAC] THEN
    EXISTS_TAC `\n. @y:A. y IN ring_carrier L /\
       (iota:A->complex) y =
       qcoefficient (&1)
           (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
            (f:complex->complex)) n` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`sg:A->A`; `c:num`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`g:mat2`; `n:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(L,L) (sg:A->A)` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `!y. y IN ring_carrier L ==> (sg:A->A) y IN ring_carrier L`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(L,L) (sg:A->A)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `L:A ring`; `iota:A->complex`; `sg:A->A`;
                   `c:num`] fc2_expext) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c':num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`3 * M`; `c':num`] fc2_dlift) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:int` (X_CHOOSE_TAC `b1:int`)) THEN
    MP_TAC(ISPECL [`k:num`; `M:num`; `f:complex->complex`; `g:mat2`]
      fc2_s5x) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x':num->complex` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "Aconj" (MP_TAC o SPECL [`sg:A->A`; `c':num`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(ring_mat2 a1 b1 (&(3 * M)) (&c'):mat2)`) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; INT_CONG_REFL] THEN DISCH_TAC THEN
    SUBGOAL_THEN `((g:mat2)$2$2 == &c') (mod &M)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`c':num`; `c:num`; `M:num`] num_congruent) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[INT_CONG_SYM; INT_CONG_TRANS];
      ALL_TAC] THEN
    SUBGOAL_THEN `c' MOD 3 = 1 \/ c' MOD 3 = 2` ASSUME_TAC THENL
     [SUBGOAL_THEN `~(c' MOD 3 = 0)` MP_TAC THENL
       [SIMP_TAC[GSYM DIVIDES_MOD; ARITH_EQ] THEN DISCH_TAC THEN
        MP_TAC(SPECL [`c':num`; `3`; `M:num`] (NUMBER_RULE
          `!c p M. coprime(c,p * M) /\ p divides c ==> p = 1`)) THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC;
        MP_TAC(SPECL [`c':num`; `3`] MOD_LT_EQ) THEN REWRITE_TAC[ARITH_EQ] THEN
        ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier L /\ ring_pow L y 3 = ring_1 L
          ==> (sg:A->A) y = ring_pow L y c'`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
      ALL_TAC] THEN
    REMOVE_THEN "kap" (MP_TAC o SPECL [`sg:A->A`; `c':num`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?kap. (!z. z IN upper_halfplane
                 ==> modular_slash (&(k + 1))
                     (ring_mat2 a1 b1 (&(3 * M)) (&c'):mat2)
                         (modular_slash (&(k + 1))
                          (ring_mat2 (&0) (-- &1) (&(3 * M)) (&0):mat2)
                              (\w. f w * h w)) z =
                     kap *
                         (modular_slash (&k) g
                          (modular_slash (&k)
                           (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f)
                              (Cx(&3) * z) * h(Cx(&M) * z))) /\
            (iota:A->complex)((sg:A->A) t) * kap = Cx(&1)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:num`; `M:num`; `f:complex->complex`;
                     `h:complex->complex`; `a1:int`; `b1:int`; `c':num`;
                     `g:mat2`] fc2_s5c) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
       [EXISTS_TAC `--ii / Cx(sqrt(&3))` THEN
        ASM_SIMP_TAC[GSYM COMPLEX_MUL_ASSOC; fc2_kk];
        EXISTS_TAC `--(--ii / Cx(sqrt(&3)))` THEN ASM_SIMP_TAC[fc2_kk]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. vsum(0..j)
         (\i. x' i * qcoefficient (&M) (h:complex->complex) (j - i)) =
          (iota:A->complex)((sg:A->A)(ring_mul L t ((A:num->A) j)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`modular_slash (&(k + 1)) (ring_mat2 a1 b1 (&(3 * M)) (&c'):mat2)
        (modular_slash (&(k + 1)) (ring_mat2 (&0) (-- &1) (&(3 * M)) (&0):mat2)
         (\z:complex. (f:complex->complex) z * (h:complex->complex) z))`;
        `\z. modular_slash (&k) g
            (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
             (f:complex->complex)) (Cx(&3) * z)`;
        `\z. (h:complex->complex)(Cx(&M) * z)`;
        `x':num->complex`; `qcoefficient (&M) (h:complex->complex)`;
        `kap:complex`; `(iota:A->complex)((sg:A->A) t)`;
        `\n. (iota:A->complex)((sg:A->A)((A:num->A) n))`] fc2_kconv) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[];
          REWRITE_TAC[] THEN MATCH_MP_TAC fc2_hm THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN GEN_TAC THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(L,L) (sg:A->A)`);
        MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(L,complex_ring) (iota:A->complex)`);
        COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L:A ring`; `iota:A->complex`; `sg:A->A`;
      `x:num->complex`; `x':num->complex`;
      `\n. ring_mul L t ((A:num->A) n)`; `qcoefficient (&M)
          (h:complex->complex)`]
      fc2_ldiv) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      DISCH_THEN(MP_TAC o SPEC `3 * n` o CONJUNCT2) THEN ASM_REWRITE_TAC[]]) in
  prove
   (`!M k (f:complex->complex) (L:A ring) (iota:A->complex).
         ~(M = 0) /\ modular_form k (congruence_subgroup_1 M) f /\
         (!n. ?r. rational r /\ qcoefficient (&1) f n = Cx r) /\
         qbar_setting L /\ ring_homomorphism(L,complex_ring) iota
         ==> ?a:num->A.
               (!n. a n IN ring_carrier L) /\
               (!n. qcoefficient (&1)
                (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f)
                    n =
                    iota(a n)) /\
               !(sigma:A->A) c.
                 ring_automorphism L sigma /\
                 (!x. x IN ring_carrier L /\ ring_pow L x M = ring_1 L
                      ==> sigma x = ring_pow L x c)
                 ==> !g n. g IN congruence_subgroup_0 M /\
                     (g$2$2 == &c) (mod &M)
                           ==> qcoefficient (&1)
                                 (modular_slash (&k) g
                                  (modular_slash (&k)
                                   (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f))
                                       n =
                               iota(sigma(a n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    DISJ_CASES_TAC(SPEC `k:num` EVEN_OR_ODD) THENL
     [MATCH_MP_TAC fc2_even THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC fc2_odd THEN ASM_REWRITE_TAC[]]);;
