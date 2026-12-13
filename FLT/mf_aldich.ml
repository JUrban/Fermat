(* ========================================================================= *)
(* Atkin-Lehner at a prime p exactly dividing the level, for a cusp form f   *)
(* with nebentypus chi on Gamma1(M) whose character chi comes from a         *)
(* character chi0 mod M DIV p: if f /= 0 is an eigenform of U_p (a(p n) =    *)
(* a_p a(n)) and of the T_l for l not dividing M, then either p^2 a_p^2 =    *)
(* chi0(p) p^k, or there is a nonzero form g with nebentypus chi0 on         *)
(* Gamma1(M DIV p) with the same T_l eigenvalues. Proof: with W the          *)
(* Atkin-Lehner matrix (p x, -y; -p L, p^2), L = M DIV p, p^2 x - L y = 1, F *)
(* = p^(k-1) f|W + chi0(p) f|U_p has level L and character chi0 (trace from  *)
(* Gamma0(L p) to Gamma0(L) twisted by the Atkin-Lehner character); F is a   *)
(* T_l eigenform with the eigenvalues of f; if F = 0 then f|W is a multiple  *)
(* of f and f|W|W = p^-k chi0(p)^3 f gives the relation. Then the norm form  *)
(* for a primitive form g at l exactly dividing M: the second alternative is *)
(* an eigenpacket at the level M DIV l, which primitivity excludes, and      *)
(* |chi0(l)| = 1. The helpers are local lets of the first theorem.           *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "FLT/mf_g0ptrace.ml";;
needs "FLT/mf_primitiveform.ml";;

(* ------------------------------------------------------------------------- *)
(* That chi is chi0 changed to level M is the hypothesis chi n = chi0 n for  *)
(* n coprime to M; f /= 0 is ~(!z. z IN upper_halfplane ==> f z = Cx(&0));   *)
(* the U_p and T_l eigen hypotheses are the q-coefficient relations, with    *)
(* qcoefficient (&1). The conclusion a_p^2 = chi0(p) p^(k-2) is stated       *)
(* multiplied out by p^2: p^2 a_p^2 = chi0(p) p^k, an equal statement since  *)
(* p /= 0. The weight k is a num: weight-0 cusp forms on Gamma1(M) vanish,   *)
(* so k = 0 is vacuous (the local copy LI_WEIGHT0 of the weight-0 lemma of   *)
(* FLT/gamma1uoplevel.ml).                                                   *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_QCOEFF_SQ_EQ_MUL_ZPOW_OR_EXISTS_HAS_NEBENTYPUS_QCOEFF_HECKE_EIGEN_OF_DVD_OF_NOT_SQ_DVD =
 prove
 (`!M k p (chi:num->complex) (chi0:num->complex) (f:complex->complex).
        ~(M = 0) /\ prime p /\ p divides M /\ ~(p EXP 2 divides M) /\
        dirichlet_character (M DIV p) chi0 /\ dirichlet_character M chi /\
        (!n. coprime(n,M) ==> chi n = chi0 n) /\
        gamma1_has_nebentypus M k chi f /\
            ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        (!n. qcoefficient (&1) f (p * n) =
         qcoefficient (&1) f p * qcoefficient (&1) f n) /\
        (!l n. prime l /\ ~(l divides M)
               ==> qcoefficient (&1) f (l * n) + chi0 l * Cx(&l) pow (k - 1) *
                   (if l divides
                    n then qcoefficient (&1) f (n DIV l) else Cx(&0)) =
                   qcoefficient (&1) f l * qcoefficient (&1) f n)
        ==> Cx(&p) pow 2 * qcoefficient (&1) f p pow 2 =
            chi0 p * Cx(&p) pow k \/
            ?g. ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
                gamma1_has_nebentypus (M DIV p) k chi0 g /\
                (!l n. prime l /\ ~(l divides M)
                       ==> qcoefficient (&1) g (l * n) +
                           chi0 l * Cx(&l) pow (k - 1) *
                           (if l divides n then qcoefficient (&1) g (n DIV l)
                            else Cx(&0)) =
                           qcoefficient (&1) f l * qcoefficient (&1) g n)`,
  let LI_WEIGHT0 = prove
   (`!N (f:complex->complex).
          ~(N = 0) /\ cusp_form 0 (congruence_subgroup_1 N) f
              ==> !z. z IN upper_halfplane ==> f z =
              Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `?c. !z. z IN upper_halfplane ==> (f:complex->complex) z = c`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC MODULAR_FORM_EQ_CONST_OF_WEIGHT_ZERO THEN
      MAP_EVERY EXISTS_TAC
       [`congruence_subgroup_1 N`;
        `IMAGE (sl2z_coset_rep (congruence_subgroup_1 N))
            (group_cosets modular_group (congruence_subgroup_1 N))`] THEN
      ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                   CUSP_FORM_IMP_MODULAR_FORM; FINITE_IMAGE;
                   FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      REPEAT CONJ_TAC THENL
       [MESON_TAC[SL2Z_COSET_REP];
        X_GEN_TAC `h:mat2` THEN DISCH_TAC THEN
        EXISTS_TAC `sl2z_coset_rep (congruence_subgroup_1 N)
                      (right_coset modular_group (congruence_subgroup_1 N) h)`
                      THEN
        SUBGOAL_THEN
         `right_coset modular_group (congruence_subgroup_1 N) h IN
             group_cosets modular_group (congruence_subgroup_1 N)`
        ASSUME_TAC THENL [REWRITE_TAC[IN_GROUP_COSETS] THEN ASM_MESON_TAC[];
                          ALL_TAC] THEN
        CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SL2Z_COSET_REP) THEN
        MP_TAC(ISPECL [`modular_group`; `congruence_subgroup_1 N`; `h:mat2`;
          `sl2z_coset_rep (congruence_subgroup_1 N)
              (right_coset modular_group (congruence_subgroup_1 N) h)`]
          RIGHT_COSET_EQ) THEN
        ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SL2Z_GROUP;
                     group_div] THEN
        ASM_MESON_TAC[];
        X_GEN_TAC `x:mat2->bool` THEN DISCH_TAC THEN
        X_GEN_TAC `y:mat2->bool` THEN DISCH_TAC THEN DISCH_TAC THEN
        MAP_EVERY
        (fun t -> MP_TAC(ISPECL [`congruence_subgroup_1 N`; t] SL2Z_COSET_REP))
          [`x:mat2->bool`; `y:mat2->bool`] THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
        MP_TAC(ISPECL [`modular_group`; `congruence_subgroup_1 N`;
          `sl2z_coset_rep (congruence_subgroup_1 N) x`; `sl2z_coset_rep
              (congruence_subgroup_1 N) y`]
          RIGHT_COSET_EQ) THEN
        ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SL2Z_GROUP;
                     group_div] THEN
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `(ring_matrix_1 integer_ring:mat2)` o CONJUNCT2 o
                CONJUNCT2 o
      REWRITE_RULE[CUSP_FORM_ALT; cusp_form_mult]) THEN
    REWRITE_TAC[MAT2_ID_IN_SL2Z; SLASH_ID; LIM_NULL_AT_IM_POSINFINITY] THEN
    DISCH_TAC THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
    MATCH_MP_TAC
     (REAL_ARITH `&0 <= x:real /\ ~(&0 < x) ==> x = &0`) THEN
    REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `norm(c:complex) / &2`) THEN
    ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_TAC `c0:real`) THEN
    SUBGOAL_THEN `ii * Cx(abs c0 + &1) IN upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX] THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ii * Cx(abs c0 + &1)`) THEN
    ASM_SIMP_TAC[IM_MUL_II; RE_CX] THEN ASM_REAL_ARITH_TAC) in
  let AD_TRACE = prove
   (`!L q x y k (chi:num->complex) (chi0:num->complex) (h:complex->complex).
          ~(L = 0) /\ prime q /\ coprime(q,L) /\ &q pow 2 * x - &L * y = &1 /\
          dirichlet_character (L * q) chi /\ dirichlet_character L chi0 /\
          (!a. coprime(a,L * q) ==> chi0 a = chi a) /\
          cusp_form_char k (L * q) chi h
          ==> cusp_form_char k L chi0
                (\z. vsum {j | j <= q}
                       (\j.
                        cnj(chi0
                            (num_of_int (((cosrepN L q x y j)$2$2) rem &L))) *
                            modular_slash (&k) (cosrepN L q x y j) h z))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 0) /\ ~(L * q = 0)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0; MULT_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(L:num) divides L * q` ASSUME_TAC THENL
     [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. cosrepN L q x y j IN congruence_subgroup_0 L /\
         cosrepN L q x y j IN group_carrier modular_group /\
          &0 < ring_matrix_det integer_ring (cosrepN L q x y j)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[COSREPN_IN_GAMMA0; COSREPN_IN_SL2Z; SL2Z_DET_POS];
      ALL_TAC] THEN
    MP_TAC(ASSUME `cusp_form_char k (L * q) chi h`) THEN
    REWRITE_TAC[CUSP_FORM_CHAR_MULT; cusp_form_mult] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN REWRITE_TAC[FINITE_NUMSEG_LE] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST]
          THEN
      REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_REWRITE_TAC[];
      ALL_TAC;
      X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[SLASH_VSUM_FUN; FINITE_NUMSEG_LE] THEN
      MATCH_MP_TAC VANISHING_AT_INFINITY_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG_LE] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[SLASH_CMUL] THEN
      MATCH_MP_TAC VANISHING_AT_INFINITY_CMUL THEN REWRITE_TAC[ETA_AX] THEN
      MP_TAC(SPECL [`k:num`; `cosrepN L q x y j`; `h:complex->complex`]
        SLASH_AT_INFINITY_ALL) THEN
      ASM_SIMP_TAC[]] THEN
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group /\
        &0 < ring_matrix_det integer_ring A` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET; SL2Z_DET_POS]; ALL_TAC] THEN
    ASM_SIMP_TAC[SLASH_VSUM_FUN; FINITE_NUMSEG_LE] THEN
    REWRITE_TAC[SLASH_CMUL; ETA_AX] THEN
    ASM_SIMP_TAC[GSYM SLASH_MUL] THEN
    SUBGOAL_THEN
     `!j. j <= q
          ==> ?g j'. g IN congruence_subgroup_0 (L * q) /\ j' <= q /\
                     ring_matrix_mul integer_ring (cosrepN L q x y j) A =
                     ring_matrix_mul integer_ring g (cosrepN L q x y j')`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC COSREPN_EXISTS THEN
      ASM_SIMP_TAC[GAMMA0_MUL];
      ALL_TAC] THEN
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:num->mat2` (X_CHOOSE_TAC `sg:num->num`)) THEN
    SUBGOAL_THEN
     `!i j. i <= q /\ j <= q /\ (sg:num->num) i = sg j ==> i = j`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `i:num` th) THEN
                              MP_TAC(SPEC `j:num` th)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)) THEN
      SUBGOAL_THEN `(g:num->mat2) i IN group_carrier modular_group /\
          (g:num->mat2) j IN group_carrier modular_group`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
      MATCH_MP_TAC(SPECL [`L:num`; `q:num`; `x:int`; `y:int`;
                          `mat2_adj((g:num->mat2) i)`;
                          `mat2_adj((g:num->mat2) j)`] COSREPN_UNIQUE) THEN
      ASM_SIMP_TAC[GAMMA0_ADJ] THEN
      MP_TAC(ISPECL [`(g:num->mat2) i`; `cosrepN L q x y i`;
                     `cosrepN L q x y (sg(j:num))`; `A:mat2`]
        MAT2_COSET_SHIFT) THEN
      MP_TAC(ISPECL [`(g:num->mat2) j`; `cosrepN L q x y j`;
                     `cosrepN L q x y (sg(j:num))`; `A:mat2`]
        MAT2_COSET_SHIFT) THEN
      ASM_SIMP_TAC[IN_SL2Z_DET];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (sg:num->num) {j | j <= q} = {j | j <= q}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN REWRITE_TAC[FINITE_NUMSEG_LE] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        MATCH_MP_TAC CARD_IMAGE_INJ THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG_LE; IN_ELIM_THM]];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum {j:num | j <= q}
        (\j. chi0 (num_of_int (((A:mat2)$2$2) rem &L)) *
             (cnj(chi0 (num_of_int (((cosrepN L q x y (sg j))$2$2) rem &L))) *
              modular_slash (&k) (cosrepN L q x y (sg j)) h z))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
        check (fun th -> can (find_term ((=) `g:num->mat2`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(g:num->mat2) j IN congruence_subgroup_0 L /\
           &0 < ring_matrix_det integer_ring ((g:num->mat2) j)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(MATCH_MP GAMMA0_MONO (ASSUME `(L:num) divides L * q`)) THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC SL2Z_DET_POS THEN
          MATCH_MP_TAC(REWRITE_RULE[SUBSET] GAMMA0_SUBSET_SL2Z) THEN
          EXISTS_TAC `L * q:num` THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[SLASH_MUL] THEN
      SUBGOAL_THEN
       `modular_slash (&k) (cosrepN L q x y (sg(j:num)))
           (modular_slash (&k) ((g:num->mat2) j) h) z =
        modular_slash (&k) (cosrepN L q x y (sg j))
            (\w. chi (num_of_int ((((g:num->mat2) j)$2$2) rem &(L * q))) * h w)
                z`
      SUBST1_TAC THENL
       [MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[SLASH_CMUL] THEN BETA_TAC THEN
      MP_TAC(SPECL [`L * q:num`; `L:num`; `chi:num->complex`;
                    `chi0:num->complex`; `(g:num->mat2) j`] ZCHAR_GAMMA0_LIFT)
                        THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(SPECL [`L:num`; `chi0:num->complex`; `cosrepN L q x y j`;
                    `A:mat2`] ZCHAR_GAMMA0_MUL) THEN
      MP_TAC(SPECL [`L:num`; `chi0:num->complex`; `(g:num->mat2) j`;
                    `cosrepN L q x y (sg(j:num))`] ZCHAR_GAMMA0_MUL) THEN
      MP_TAC(SPECL [`L:num`; `chi0:num->complex`; `cosrepN L q x y j`]
        ZCHAR_GAMMA0_CNJ) THEN
      MP_TAC(SPECL [`L:num`; `chi0:num->complex`;
                    `cosrepN L q x y (sg(j:num))`] ZCHAR_GAMMA0_CNJ) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LE] THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`sg:num->num`;
                     `\j.
                         cnj(chi0
                             (num_of_int (((cosrepN L q x y j)$2$2) rem &L))) *
                          modular_slash (&k) (cosrepN L q x y j) h z`;
                     `{j:num | j <= q}`] VSUM_IMAGE) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LE; IN_ELIM_THM] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]) in
  let AD_ALCHAR = prove
   (`!q L (chi:num->complex) (chi0:num->complex) n.
          ~(q = 0) /\ ~(L = 0) /\ coprime(q,L) /\
          dirichlet_character (q * L) chi /\ dirichlet_character L chi0 /\
          (!a. coprime(a,q * L) ==> chi0 a = chi a) /\ coprime(n,q * L)
          ==> alchar q L chi n = chi0 n`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `coprime(n:num,q) /\ coprime(n:num,L)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[COPRIME_RMUL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[alchar; charpart] THEN
    SUBGOAL_THEN `gcd(q:num,L) = 1 /\ gcd(L:num,q) = 1` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[COPRIME_GCD; COPRIME_SYM]; ALL_TAC] THEN
    SUBGOAL_THEN `?m:num. (m == n) (mod q) /\ (m == 1) (mod L)`
     (MP_TAC o SELECT_RULE) THENL
     [MATCH_MP_TAC CONG_CRT_NUM THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `?m:num. (m == n) (mod L) /\ (m == 1) (mod q)`
     (MP_TAC o SELECT_RULE) THENL
     [MATCH_MP_TAC CONG_CRT_NUM THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    ABBREV_TAC `m2 = @m:num. (m == n) (mod L) /\ (m == 1) (mod q)` THEN
    ABBREV_TAC `m1 = @m:num. (m == n) (mod q) /\ (m == 1) (mod L)` THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `coprime(m1:num,q * L) /\ coprime(m2:num,q * L)`
        STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[COPRIME_RMUL] THEN
      MAP_EVERY UNDISCH_TAC
       [`(m1:num == n) (mod q)`; `(m1:num == 1) (mod L)`; `(m2:num == n) (mod
           L)`;
        `(m2:num == 1) (mod q)`; `coprime(n:num,q)`; `coprime(n:num,L)`] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `(chi:num->complex) m1 = Cx(&1) /\ chi m2 = (chi0:num->complex)
        n`
     (fun th -> REWRITE_TAC[th; CNJ_CX; COMPLEX_MUL_LID]) THEN
    CONJ_TAC THENL
     [MP_TAC(MATCH_MP (ASSUME `!a:num. coprime(a,q * L) ==> (chi0:num->complex)
         a = chi a`)
        (ASSUME `coprime(m1:num,q * L)`)) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      TRANS_TAC EQ_TRANS `(chi0:num->complex) 1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `L:num` THEN
        ASM_REWRITE_TAC[];
        ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]];
      MP_TAC(MATCH_MP (ASSUME `!a:num. coprime(a,q * L) ==> (chi0:num->complex)
          a = chi a`)
        (ASSUME `coprime(m2:num,q * L)`)) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `L:num` THEN
      ASM_REWRITE_TAC[]]) in
  let AD_TRW = prove
   (`!L q x y k (chi:num->complex) (chi0:num->complex) (f:complex->complex).
          ~(L = 0) /\ prime q /\ coprime(q,L) /\ &q pow 2 * x - &L * y = &1 /\
          dirichlet_character (L * q) chi /\ dirichlet_character L chi0 /\
          (!a. coprime(a,L * q) ==> chi0 a = chi a) /\
          cusp_form_char k (L * q) chi f
          ==> cusp_form_char k L chi0
                (\z. Cx(&q) pow (k - 1) *
                     modular_slash (&k)
                         (ring_mat2 (&q * x) (--y) (--(&q * &L))
                          (&q * &q):mat2) f z
                             +
                     chi0 q * uop q k f z)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 0) /\ q * L = L * q` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[PRIME_0]; ARITH_TAC]; ALL_TAC] THEN
    SUBGOAL_THEN `(chi0:num->complex) 1 = Cx(&1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]; ALL_TAC] THEN
    ABBREV_TAC `(W0:mat2) =
        (ring_mat2 (&q * x) (--y) (--(&q * &L)) (&q * &q):mat2)` THEN
    SUBGOAL_THEN `almat (L * q) q W0` ASSUME_TAC THENL
     [EXPAND_TAC "W0" THEN REWRITE_TAC[ALMAT_MAT2; GSYM INT_OF_NUM_MUL] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `&q pow 2 * x - &L * y:int = &1` THEN CONV_TAC INT_RING;
        CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j < q
          ==> ring_matrix_mul integer_ring W0 (cosrepN L q x y j) =
              (ring_mat2 (&1) (&j) (&0) (&q):mat2)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COSREPN_LT] THEN EXPAND_TAC "W0" THEN
      REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
      UNDISCH_TAC `&q pow 2 * x - &L * y:int = &1` THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `dirichlet_character (L * q) (alchar q L chi) /\
      cusp_form_char k (L * q) (alchar q L chi) (modular_slash (&k) W0 f) /\
      (!a. coprime(a,L * q) ==> chi0 a = alchar q L chi a)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`q:num`; `L:num`; `chi:num->complex`]
        DIRICHLET_CHARACTER_ALCHAR) THEN
      MP_TAC(SPECL [`q:num`; `L:num`; `W0:mat2`; `k:num`; `chi:num->complex`;
                    `f:complex->complex`] CUSP_FORM_ALMAT_ALCHAR) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC AD_ALCHAR THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`L:num`; `q:num`; `x:int`; `y:int`; `k:num`;
                  `alchar q L chi`; `chi0:num->complex`; `modular_slash (&k) W0
                      f`]
      AD_TRACE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `Cx(&q) pow (k - 1)` o
      MATCH_MP CUSP_FORM_CHAR_CMUL) THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC CUSP_FORM_CHAR_EQ THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `{j:num | j <= q} = q INSERT {j | j < q}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
    REWRITE_TAC[COSREPN_P; SLASH_ID] THEN
    REWRITE_TAC[INTEGER_MATRIX_1_MAT2; RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[ZCHAR_NUM] THEN
    REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LID] THEN
    SUBGOAL_THEN
     `vsum {j | j < q}
         (\j. cnj(chi0 (num_of_int (((cosrepN L q x y j)$2$2) rem &L))) *
                           modular_slash (&k) (cosrepN L q x y j)
                               (modular_slash (&k) W0 f) z) =
      chi0 q *
          vsum {b | b < q}
              (\b. modular_slash (&k) (ring_mat2 (&1) (&b) (&0) (&q):mat2) f
               z)`
    SUBST1_TAC THENL
     [SIMP_TAC[FINITE_NUMSEG_LT; GSYM VSUM_COMPLEX_LMUL] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN BINOP_TAC THENL
       [ASM_SIMP_TAC[COSREPN_LT; RING_MAT2_COMPONENT] THEN
        MATCH_MP_TAC EQ_TRANS THEN
        EXISTS_TAC `(chi0:num->complex) (num_of_int ((&q) rem &L))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC ZCHAR_CNJ_INVERSE THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `&q pow 2 * x - &L * y:int = &1` THEN
          CONV_TAC INTEGER_RULE;
          ASM_SIMP_TAC[ZCHAR_NUM]];
        SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (W0:mat2) /\
            &0 < ring_matrix_det integer_ring (cosrepN L q x y j)`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [MATCH_MP_TAC ALMAT_DET_POS THEN
            MAP_EVERY EXISTS_TAC [`L * q:num`; `q:num`] THEN ASM_REWRITE_TAC[];
            MATCH_MP_TAC SL2Z_DET_POS THEN MATCH_MP_TAC COSREPN_IN_SL2Z THEN
            ASM_REWRITE_TAC[]];
          ALL_TAC] THEN
        ASM_SIMP_TAC[GSYM SLASH_MUL]];
      ASM_SIMP_TAC[UOP_UPMATS_SUM] THEN REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN
      AP_TERM_TAC THEN REWRITE_TAC[COMPLEX_MUL_AC]]) in
  let AD_UEIG = prove
   (`!p k (f:complex->complex).
          ~(p = 0) /\ 1 <= k /\ qexp1 f /\
          (!n. qcoefficient (&1) f (p * n) =
           qcoefficient (&1) f p * qcoefficient (&1) f n)
          ==> !z. z IN upper_halfplane
              ==> uop p k f z = qcoefficient (&1) f p * f z`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `k:num`; `f:complex->complex`;
                  `qcoefficient (&1) (f:complex->complex)`]
                  UOP_QEXPANSION_SERIES)
                      THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[qexp1]; DISCH_THEN(MP_TAC o SPEC `z:complex`)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC SERIES_UNIQUE THEN
    EXISTS_TAC
     `\j. (qcoefficient (&1) (f:complex->complex) p * qcoefficient (&1) f j) *
          nome (&1) z pow j` THEN
    EXISTS_TAC `from 0` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_MESON_TAC[qexp1]) in
  let AD_SQ = prove
   (`!L q x y k (chi:num->complex) (chi0:num->complex) (f:complex->complex) z.
          ~(L = 0) /\ prime q /\ coprime(q,L) /\ &q pow 2 * x - &L * y = &1 /\
          dirichlet_character (L * q) chi /\ dirichlet_character L chi0 /\
          (!a. coprime(a,L * q) ==> chi0 a = chi a) /\
          cusp_form_char k (L * q) chi f /\ z IN upper_halfplane
          ==> modular_slash (&k)
              (ring_mat2 (&q * x) (--y) (--(&q * &L)) (&q * &q):mat2)
                  (modular_slash (&k)
                   (ring_mat2 (&q * x) (--y) (--(&q * &L)) (&q * &q):mat2) f) z
                       =
              inv(Cx(&q) pow k) * chi0 q pow 3 * f z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 0) /\ q * L = L * q` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[PRIME_0]; ARITH_TAC]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(ring_mat2 (&q * x) (--y) (--(&q * &L)) (&q * &q):mat2) =
      (ring_mat2 (&q * x) (--y) ((&L * &q) * --(&1)) (&q * &q):mat2)`
    SUBST1_TAC THENL [REWRITE_TAC[MAT2_EQ] THEN INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&q * x * &q - &L * --y * --(&1):int = &1` ASSUME_TAC THENL
     [UNDISCH_TAC `&q pow 2 * x - &L * y:int = &1` THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    MP_TAC(SPECL [`q:num`; `L:num`; `k:num`; `chi:num->complex`;
                  `f:complex->complex`; `x:int`; `--y:int`; `--(&1):int`;
                  `&q:int`; `z:complex`] SLASH_ALMAT_SQUARE_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`q:num`; `L:num`; `x:int`; `--y:int`; `--(&1):int`;
                  `&q:int`] ALMAT_SQUARE_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`L * q:num`; `L:num`; `chi:num->complex`;
                  `chi0:num->complex`;
                  `(ring_mat2 (&q * x * x + &L * --y * --(&1)) (--y * (x + &q))
                        ((&L * &q) * --(&1) * (x + &q))
                        (&L * --y * --(&1) + &q * &q * &q):mat2)`]
      ZCHAR_GAMMA0_LIFT) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; MULT_EQ_0] THEN
    ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(chi0:num->complex) (num_of_int ((&q * &q * &q) rem &L))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ZCHAR_CONG_INT THEN CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL; ZCHAR_NUM] THEN
      CONV_TAC COMPLEX_RING]) in
  let AD_HWQ = prove
   (`!N k (chi:num->complex) (h:complex->complex) l c.
          ~(N = 0) /\ 1 <= k /\ dirichlet_character N chi /\ prime l /\
          ~(l divides N) /\ cusp_form_char k N chi h
          ==> ((!z. z IN upper_halfplane ==> heckew chi l k h z = c * h z) <=>
               (!n. qcoefficient (&1) h (l * n) +
                    chi l * Cx(&l) pow (k - 1) *
                    (if l divides
                     n then qcoefficient (&1) h (n DIV l) else Cx(&0)) =
                    c * qcoefficient (&1) h n))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0) /\ coprime(l,N)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0; PRIME_COPRIME_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `(chi:num->complex) 1 = Cx(&1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]; ALL_TAC] THEN
    SUBGOAL_THEN `!G:complex->complex. cusp_form_char k N chi G ==> qexp1 G`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_GAMMA1 THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN
      MATCH_MP_TAC MODULAR_FORM_CHAR_GAMMA1 THEN
      EXISTS_TAC `chi:num->complex` THEN
      ASM_SIMP_TAC[CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR];
      ALL_TAC] THEN
    SUBGOAL_THEN `cusp_form_char k N chi (heckew chi l k h)` ASSUME_TAC THENL
     [MATCH_MP_TAC HECKEW_CUSP_FORM_CHAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (heckew chi l k h) =
      \n. qcoefficient (&1) h (l * n) +
          chi l * Cx(&l) pow (k - 1) *
          (if l divides n then qcoefficient (&1) h (n DIV l) else Cx(&0))`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`N:num`; `chi:num->complex`; `l:num`; `k:num`;
                    `h:complex->complex`] HECKEW_QCOEFF_CHAR) THEN
      ASM_SIMP_TAC[CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[HECKEWCOEFF_PRIME] THEN
      GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `qexp1 (h:complex->complex) /\ qexp1 (heckew chi l k h)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`c:complex`; `h:complex->complex`] QEXP1_CMUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `qcoefficient (&1) (heckew chi l k h) = (\n. c * qcoefficient (&1) h n)`
      MP_TAC THENL
       [MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01] THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        UNDISCH_TAC `qexp1 (\z. c * (h:complex->complex) z)` THEN
        REWRITE_TAC[qexp1] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[FUN_EQ_THM]];
      MATCH_MP_TAC QEXP1_UHP_EQ THEN REWRITE_TAC[ETA_AX] THEN
      ASM_REWRITE_TAC[FUN_EQ_THM]]) in
  let AD_CHARPART1 = prove
   (`!q L (chi:num->complex) (chi0:num->complex) n.
          ~(q = 0) /\ ~(L = 0) /\ coprime(q,L) /\
          dirichlet_character (q * L) chi /\ dirichlet_character L chi0 /\
          (!a. coprime(a,q * L) ==> chi0 a = chi a) /\ coprime(n,q * L)
          ==> charpart q L chi n = Cx(&1)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `coprime(n:num,q) /\ coprime(n:num,L)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[COPRIME_RMUL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[charpart] THEN
    SUBGOAL_THEN `gcd(q:num,L) = 1` ASSUME_TAC THENL
     [ASM_MESON_TAC[COPRIME_GCD]; ALL_TAC] THEN
    SUBGOAL_THEN `?m:num. (m == n) (mod q) /\ (m == 1) (mod L)`
     (MP_TAC o SELECT_RULE) THENL
     [MATCH_MP_TAC CONG_CRT_NUM THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    ABBREV_TAC `m1 = @m:num. (m == n) (mod q) /\ (m == 1) (mod L)` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `coprime(m1:num,q * L)` ASSUME_TAC THENL
     [REWRITE_TAC[COPRIME_RMUL] THEN
      MAP_EVERY UNDISCH_TAC
       [`(m1:num == n) (mod q)`; `(m1:num == 1) (mod L)`;
        `coprime(n:num,q)`] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    MP_TAC(MATCH_MP
      (ASSUME `!a:num. coprime(a,q * L) ==> (chi0:num->complex) a = chi a`)
      (ASSUME `coprime(m1:num,q * L)`)) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS `(chi0:num->complex) 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `L:num` THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]]) in
  let AD_TLW = prove
   (`!L q x y k (chi:num->complex) (chi0:num->complex) (f:complex->complex)
      l c z.
          ~(L = 0) /\ prime q /\ coprime(q,L) /\ &q pow 2 * x - &L * y = &1 /\
          dirichlet_character (L * q) chi /\ dirichlet_character L chi0 /\
          (!a. coprime(a,L * q) ==> chi0 a = chi a) /\
          cusp_form_char k (L * q) chi f /\ prime l /\ ~(l divides L * q) /\
          (!w. w IN upper_halfplane ==> heckew chi l k f w = c * f w) /\
              z IN upper_halfplane
          ==> heckew chi0 l k
                (modular_slash (&k)
                 (ring_mat2 (&q * x) (--y) (--(&q * &L)) (&q * &q):mat2) f) z =
              c *
              modular_slash (&k)
                  (ring_mat2 (&q * x) (--y) (--(&q * &L)) (&q * &q):mat2) f z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 0) /\ q * L = L * q /\ ~(l = 0) /\ coprime(l,L * q)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[PRIME_0]; ARITH_TAC; ASM_MESON_TAC[PRIME_0];
        ASM_MESON_TAC[PRIME_COPRIME_EQ]];
      ALL_TAC] THEN
    ABBREV_TAC `(W0:mat2) =
        (ring_mat2 (&q * x) (--y) (--(&q * &L)) (&q * &q):mat2)` THEN
    SUBGOAL_THEN `almat (L * q) q W0` ASSUME_TAC THENL
     [EXPAND_TAC "W0" THEN REWRITE_TAC[ALMAT_MAT2; GSYM INT_OF_NUM_MUL] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `&q pow 2 * x - &L * y:int = &1` THEN CONV_TAC INT_RING;
        CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `heckew (alchar q L chi) l k (modular_slash (&k) W0 f)
        z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HECKEW_WT_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC AD_ALCHAR THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`(a:num) divides l`; `coprime(l:num,L * q)`] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    MP_TAC(SPECL [`q:num`; `L:num`; `W0:mat2`; `chi:num->complex`; `l:num`;
                  `k:num`; `f:complex->complex`; `z:complex`]
      HECKEW_ALMAT_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`q:num`; `L:num`; `chi:num->complex`; `chi0:num->complex`;
                  `l:num`] AD_CHARPART1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LID] THEN
    TRANS_TAC EQ_TRANS `modular_slash (&k) W0 (\w. c * f w) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ALMAT_DET_POS THEN
      MAP_EVERY EXISTS_TAC [`L * q:num`; `q:num`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SLASH_CMUL]]) in
  let AD_TLF = prove
   (`!L q x y k (chi:num->complex) (chi0:num->complex) (f:complex->complex)
      l c d z.
          ~(L = 0) /\ prime q /\ coprime(q,L) /\ &q pow 2 * x - &L * y = &1 /\
          dirichlet_character (L * q) chi /\ dirichlet_character L chi0 /\
          (!a. coprime(a,L * q) ==> chi0 a = chi a) /\
          cusp_form_char k (L * q) chi f /\ prime l /\ ~(l divides L * q) /\
          (!w. w IN upper_halfplane ==> heckew chi l k f w = c * f w) /\
          (!w. w IN upper_halfplane ==> uop q k f w = d * f w) /\
              z IN upper_halfplane
          ==> heckew chi0 l k
                (\w. Cx(&q) pow (k - 1) *
                     modular_slash (&k)
                         (ring_mat2 (&q * x) (--y) (--(&q * &L))
                          (&q * &q):mat2) f w
                             +
                     chi0 q * uop q k f w) z =
              c * (Cx(&q) pow (k - 1) *
                   modular_slash (&k)
                       (ring_mat2 (&q * x) (--y) (--(&q * &L)) (&q * &q):mat2)
                           f z +
                   chi0 q * uop q k f z)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0) /\ coprime(l,L * q)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0; PRIME_COPRIME_EQ]; ALL_TAC] THEN
    ASM_SIMP_TAC[HECKEW_LINEAR] THEN REWRITE_TAC[ETA_AX] THEN
    MP_TAC(SPECL [`L:num`; `q:num`; `x:int`; `y:int`; `k:num`;
                  `chi:num->complex`; `chi0:num->complex`; `f:complex->complex`;
                  `l:num`; `c:complex`; `z:complex`] AD_TLW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `heckew chi0 l k (uop q k f) z = d * c * f z` SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `heckew chi0 l k (\w. d * f w) z` THEN CONJ_TAC THENL
       [MATCH_MP_TAC HECKEW_UHP_EQ THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[HECKEW_CMUL] THEN AP_TERM_TAC THEN
        TRANS_TAC EQ_TRANS `heckew chi l k f z` THEN CONJ_TAC THENL
         [MATCH_MP_TAC HECKEW_WT_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN
          MAP_EVERY UNDISCH_TAC [`(a:num) divides l`; `coprime(l:num,L * q)`]
              THEN
          CONV_TAC NUMBER_RULE;
          ASM_SIMP_TAC[]]];
      ASM_SIMP_TAC[] THEN REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN
      REWRITE_TAC[COMPLEX_MUL_AC]]) in
  let AD_ALG = prove
   (`!(c:complex) (P:complex) (e:complex) (a:complex) (w:complex)
      (s1:complex) (s2:complex).
          ~(c = Cx(&0)) /\ ~(P = Cx(&0)) /\ ~(e = Cx(&0)) /\ ~(w = Cx(&0)) /\
          P * s1 = --(e * a) * w /\ P * s2 = --(e * a) * s1 /\
          s2 = inv(P * c) * e pow 3 * w
          ==> c pow 2 * a pow 2 = e * (P * c)`,
    REPEAT GEN_TAC THEN CONV_TAC COMPLEX_FIELD) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC]
      THEN
  SUBGOAL_THEN `M = M DIV p * p` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
  ABBREV_TAC `L = M DIV p` THEN
  UNDISCH_TAC `(M:num) = L * p` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~(L = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(L * p = 0)` THEN REWRITE_TAC[MULT_EQ_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p:num,L)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    UNDISCH_TAC `~(p EXP 2 divides L * p)` THEN
    REWRITE_TAC[EXP_2; CONTRAPOS_THM] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form_char k (L * p) chi (f:complex->complex)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR]; ALL_TAC] THEN
  ASM_CASES_TAC `k = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SMT_TAC[LI_WEIGHT0; CUSP_FORM_CHAR_GAMMA1];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= k` ASSUME_TAC THENL
   [UNDISCH_TAC `~(k = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?x y:int. &p pow 2 * x - &L * y = &1` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!q L:int. coprime(q,L) ==> ?x y. q pow 2 * x - L * y = &1`) THEN
    MATCH_MP_TAC INT_PRIME_COPRIME_NDIV THEN
    ASM_MESON_TAC[num_divides; PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. coprime(a,L * p) ==> (chi0:num->complex) a = chi a`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 (f:complex->complex)` ASSUME_TAC THENL
   [ASM_MESON_TAC[QEXP1_GAMMA1; CUSP_FORM_IMP_MODULAR_FORM;
                  CUSP_FORM_CHAR_GAMMA1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `k:num`; `f:complex->complex`] AD_UEIG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`L:num`; `p:num`; `x:int`; `y:int`; `k:num`;
                `chi:num->complex`; `chi0:num->complex`; `f:complex->complex`]
    AD_TRW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> modular_slash (&k)
            (ring_mat2 (&p * x) (--y) (--(&p * &L)) (&p * &p):mat2)
                (modular_slash (&k)
                 (ring_mat2 (&p * x) (--y) (--(&p * &L)) (&p * &p):mat2) f) z =
            inv(Cx(&p) pow k) * chi0 p pow 3 * f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC AD_SQ THEN
    EXISTS_TAC `chi:num->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l divides L * p)
        ==> !n. qcoefficient (&1)
                 (\z. Cx(&p) pow (k - 1) *
                      modular_slash (&k)
                          (ring_mat2 (&p * x) (--y) (--(&p * &L))
                           (&p * &p):mat2) f
                              z
                          +
                      chi0 p * uop p k f z) (l * n) +
                chi0 l * Cx(&l) pow (k - 1) *
                (if l divides n
                 then qcoefficient (&1)
                   (\z. Cx(&p) pow (k - 1) *
                        modular_slash (&k)
                            (ring_mat2 (&p * x) (--y) (--(&p * &L))
                             (&p * &p):mat2)
                                f
                            z +
                        chi0 p * uop p k f z) (n DIV l)
                 else Cx(&0)) =
                qcoefficient (&1) f l *
                qcoefficient (&1)
                 (\z. Cx(&p) pow (k - 1) *
                      modular_slash (&k)
                          (ring_mat2 (&p * x) (--y) (--(&p * &L))
                           (&p * &p):mat2) f
                              z
                          +
                      chi0 p * uop p k f z) n`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l divides L) /\ (chi:num->complex) l = chi0 l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[DIVIDES_RMUL; DIVIDES_LMUL; PRIME_COPRIME_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN upper_halfplane
         ==> heckew chi l k f w = qcoefficient (&1) f l * f w`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`L * p:num`; `k:num`; `chi:num->complex`;
                    `f:complex->complex`; `l:num`; `qcoefficient (&1) f l`]
                    AD_HWQ)
                        THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`L:num`; `k:num`; `chi0:num->complex`;
      `(\z. Cx(&p) pow (k - 1) *
            modular_slash (&k)
                (ring_mat2 (&p * x) (--y) (--(&p * &L)) (&p * &p):mat2) f z +
            chi0 p * uop p k f z):complex->complex`;
      `l:num`; `qcoefficient (&1) f l`] AD_HWQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`L:num`; `p:num`; `x:int`; `y:int`; `k:num`;
                  `chi:num->complex`; `chi0:num->complex`;
                  `f:complex->complex`; `l:num`; `qcoefficient (&1) f l`;
                  `qcoefficient (&1) f p`; `z:complex`] AD_TLF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `W0 =
      (ring_mat2 (&p * x) (--y) (--(&p * &L)) (&p * &p):mat2)` THEN
  SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (W0:mat2)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALMAT_DET_POS THEN
    MAP_EVERY EXISTS_TAC [`L * p:num`; `p:num`] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "W0" THEN REWRITE_TAC[ALMAT_MAT2; GSYM INT_OF_NUM_MUL] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `&p pow 2 * x - &L * y:int = &1` THEN CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!z. z IN upper_halfplane
        ==> Cx(&p) pow (k - 1) * modular_slash (&k) W0 f z +
            chi0 p * uop p k f z =
            Cx(&0)`
  THENL
   [ALL_TAC;
    DISJ2_TAC THEN
    EXISTS_TAC
     `\z. Cx(&p) pow (k - 1) * modular_slash (&k) W0 f z +
         chi0 p * uop p k f z` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_SMT_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR];
      ASM_SMT_TAC[]]] THEN
  DISJ1_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> Cx(&p) pow (k - 1) * modular_slash (&k) W0 f z =
            --(chi0 p * qcoefficient (&1) f p) * f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(COMPLEX_RING
     `!P s e u a w:complex.
        P * s + e * u = Cx(&0) /\ u = a * w ==> P * s = --(e * a) * w`) THEN
    EXISTS_TAC `uop p k f (z:complex)` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> Cx(&p) pow (k - 1) *
            modular_slash (&k) W0 (modular_slash (&k) W0 f) z =
            --(chi0 p * qcoefficient (&1) f p) * modular_slash (&k) W0 f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num`; `W0:mat2`;
       `\w. Cx(&p) pow (k - 1) * modular_slash (&k) W0 f w`;
       `\w. --(chi0 p * qcoefficient (&1) f p) * (f:complex->complex) w`;
       `z:complex`] SLASH_UHP_EQ) THEN
    ASM_REWRITE_TAC[SLASH_CMUL; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `?z0. z0 IN upper_halfplane /\
      ~((f:complex->complex) z0 = Cx(&0))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&p) pow k = Cx(&p) pow (k - 1) * Cx(&p)` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `k = (k - 1) + 1` MP_TAC THENL
     [UNDISCH_TAC `1 <= k` THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1];
    ALL_TAC] THEN
  MATCH_MP_TAC AD_ALG THEN
  MAP_EVERY EXISTS_TAC
   [`(f:complex->complex) z0`; `modular_slash (&k) W0 f (z0:complex)`;
    `modular_slash (&k) W0 (modular_slash (&k) W0 f) (z0:complex)`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ];
    ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
    ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[]; ASM_SMT_TAC[]; ASM_SMT_TAC[]]);;
