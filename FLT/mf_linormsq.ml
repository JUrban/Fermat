(* ========================================================================= *)
(* Petersson-norm identity for the l-th q-coefficient multiplier of a cusp   *)
(* form g with nebentypus chi on Gamma1(M), l prime dividing M, chi not      *)
(* coming from level M DIV l: if qcoefficient g (l n) = a qcoefficient g n   *)
(* for all n and g is not 0 on the upper half plane, then |a|^2 = l^(k-1).   *)
(* Proof: on the group L0 of the A in Gamma1(M) with (M DIV l) | b and (M l) *)
(* | c, the sum V' of the g|T_u (T_u = (l,u;0,l), u < l) has <V',V'> = l     *)
(* l^-k l^-k <g,g> by the character sum over the conjugates (the character   *)
(* does not come from level M DIV l), and V' = c g|delta (delta = (l,0;0,1), *)
(* c = l l^-k a) by the q-expansion, so <V',V'> = c cnj(c) l^-k <g,g>; <g,g> *)
(* is not 0 by positivity. The helpers are local lets of the theorem.        *)
(* ========================================================================= *)

needs "FLT/mf_newform_transport.ml";;
needs "FLT/mf_petgamma0.ml";;
needs "FLT/mf_nebentypus.ml";;
needs "FLT/mf_petgamma0.ml";;
needs "FLT/mf_nebentypus.ml";;
needs "FLT/mf_g0ptrace.ml";;

(* ------------------------------------------------------------------------- *)
(* The hypothesis that chi does not factor through level M DIV l is spelled  *)
(* out: there is no Dirichlet character chi0 mod M DIV l with chi n = chi0 n *)
(* for every n coprime to M. The weight k is a num with &l pow (k - 1):      *)
(* weight-0 cusp forms on Gamma1(M) vanish, so k = 0 is vacuous (as in       *)
(* FLT/mf_eigenboundchar.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_NORM_SQ_EQ_POW_OF_QCOEFF_MUL_EQ_OF_NOT_FACTORS_THROUGH = prove
 (`!M k (chi:num->complex) l (g:complex->complex) (a:complex).
        ~(M = 0) /\ prime l /\ l divides M /\ dirichlet_character M chi /\
        ~(?chi0. dirichlet_character (M DIV l) chi0 /\
                 !n. coprime(n,M) ==> chi n = chi0 n) /\
        gamma1_has_nebentypus M k chi g /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
        (!n. qcoefficient (&1) g (l * n) = a * qcoefficient (&1) g n)
        ==> norm(a) pow 2 = &l pow (k - 1)`,
  let NB_HECKEW_EQ = prove
   (`!M k (chi:num->complex) (g:complex->complex) p (a:complex).
          dirichlet_character M chi /\ 1 <= k /\
          cusp_form k (congruence_subgroup_1 M) g /\ prime p /\
          (!n. qcoefficient (&1) g (p * n) +
               chi p * Cx(&p) pow (k - 1) *
               (if p divides n then qcoefficient (&1) g (n DIV p) else Cx(&0))
                   =
               a * qcoefficient (&1) g n)
          ==> !z. z IN upper_halfplane ==> heckew chi p k g z = a * g z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `qexp1 (g:complex->complex)` ASSUME_TAC THENL
     [MATCH_MP_TAC QEXP1_GAMMA1 THEN MAP_EVERY EXISTS_TAC [`k:num`; `M:num`]
         THEN
      MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(chi:num->complex) 1 = Cx(&1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]; ALL_TAC] THEN
    MP_TAC(ISPECL [`chi:num->complex`; `p:num`; `k:num`; `g:complex->complex`]
      QEXP1_HECKEW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n. qcoefficient (&1) (heckew chi p k (g:complex->complex)) n =
          a * qcoefficient (&1) g n`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[HECKEWCOEFF_PRIME] THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC SERIES_UNIQUE THEN
    EXISTS_TAC `\n. qcoefficient (&1) (heckew chi p k (g:complex->complex)) n *
                    nome (&1) z pow n` THEN
    EXISTS_TAC `from 0` THEN CONJ_TAC THENL
     [UNDISCH_TAC `qexp1 (heckew chi p k (g:complex->complex))` THEN
      REWRITE_TAC[qexp1] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[ASSUME
       `!n. qcoefficient (&1) (heckew chi p k (g:complex->complex)) n =
            a * qcoefficient (&1) g n`] THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
      MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
      UNDISCH_TAC `qexp1 (g:complex->complex)` THEN
      REWRITE_TAC[qexp1] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]])
          in
  let LI_LIFT = prove
   (`!L l n. ~(L = 0) /\ prime l /\ coprime(n,L)
             ==> ?m. (m == n) (mod L) /\ coprime(m,L * l)`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `(l:num) divides L` THENL
     [EXISTS_TAC `n:num` THEN REWRITE_TAC[CONG_REFL; COPRIME_RMUL] THEN
      ASM_MESON_TAC[NUMBER_RULE
       `!n L l:num. coprime(n,L) /\ l divides L ==> coprime(n,l)`];
      ALL_TAC] THEN
    SUBGOAL_THEN `coprime((L:num),l)` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    MP_TAC(SPECL [`L:num`; `l:num`; `n:num`; `1`] CHINESE_REMAINDER) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `q1:num`; `q2:num`] THEN STRIP_TAC THEN
    EXISTS_TAC `x:num` THEN REWRITE_TAC[COPRIME_RMUL] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[NUMBER_RULE
       `!x n q L:num. x = n + q * L ==> (x == n) (mod L)`];
      ASM_MESON_TAC[NUMBER_RULE
       `!x n q L:num. x = n + q * L /\ coprime(n,L) ==> coprime(x,L)`];
      ASM_MESON_TAC[NUMBER_RULE
       `!x q l:num. x = 1 + q * l ==> coprime(x,l)`]]) in
  let LI_WD = prove
   (`!M L (chi:num->complex) m m'.
          L divides M /\ dirichlet_character M chi /\
          (!d. coprime(d,M) /\ (d == 1) (mod L) ==> chi d = Cx(&1)) /\
          coprime(m,M) /\ coprime(m',M) /\ (m == m') (mod L)
          ==> chi m = chi m'`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`m':num`; `1`; `M:num`] CONG_SOLVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `u:num`) THEN
    SUBGOAL_THEN `coprime((u:num),M)` ASSUME_TAC THENL
     [ASM_MESON_TAC[NUMBER_RULE
       `!a x n:num. (a * x == 1) (mod n) ==> coprime(x,n)`]; ALL_TAC] THEN
    SUBGOAL_THEN `(chi:num->complex)(m * u) = Cx(&1) /\ chi(m' * u) = Cx(&1)`
     MP_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[COPRIME_LMUL] THEN
        ASM_MESON_TAC[NUMBER_RULE
         `!m m' u L M:num. (m == m') (mod L) /\ (m' * u == 1) (mod M) /\
                          L divides M ==> (m * u == 1) (mod L)`];
        ASM_MESON_TAC[DIRICHLET_CHARACTER_CONG; DIRICHLET_CHARACTER_EQ_1]];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL th]) THEN
    SUBGOAL_THEN `~((chi:num->complex) u = Cx(&0))` MP_TAC THENL
     [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0]; ALL_TAC] THEN
    CONV_TAC COMPLEX_FIELD) in
  let LI_UNIT = prove
   (`!M l (chi:num->complex).
          ~(M = 0) /\ prime l /\ l divides M /\ dirichlet_character M chi /\
          ~(?chi0. dirichlet_character (M DIV l) chi0 /\
                   !n. coprime(n,M) ==> chi n = chi0 n)
          ==> ?d. coprime(d,M) /\ (d == 1) (mod (M DIV l)) /\
                  ~(chi d = Cx(&1))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC `L = M DIV l` THEN
    SUBGOAL_THEN `(M:num) = L * l` ASSUME_TAC THENL
     [EXPAND_TAC "L" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
    SUBGOAL_THEN `~(L = 0) /\ L divides M` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
      ONCE_ASM_REWRITE_TAC[] THEN REWRITE_TAC[NUMBER_RULE
       `!L l:num. L divides L * l`]; ALL_TAC] THEN
    ABBREV_TAC `s = \n:num. @m:num. (m == n) (mod L) /\ coprime(m,M)` THEN
    SUBGOAL_THEN `!n:num. coprime(n,L) ==> ((s:num->num) n == n) (mod L) /\
        coprime(s n,M)`
     ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN DISCH_TAC
         THEN
      CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[LI_LIFT]; ALL_TAC] THEN
    UNDISCH_TAC `~(?chi0. dirichlet_character L chi0 /\
                          !n. coprime(n,M) ==> (chi:num->complex) n = chi0 n)`
                              THEN
    MATCH_MP_TAC(TAUT `(~d ==> e) ==> (~e ==> d)`) THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN
    DISCH_TAC THEN
    EXISTS_TAC `\n:num. if coprime(n,L) then (chi:num->complex)((s:num->num) n)
        else Cx(&0)` THEN
    REWRITE_TAC[dirichlet_character] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN
      REWRITE_TAC[NUMBER_RULE `!n L:num. coprime(n + L,L) <=> coprime(n,L)`]
          THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC LI_WD THEN MAP_EVERY EXISTS_TAC [`M:num`; `L:num`] THEN
      ASM_MESON_TAC[CONG_TRANS; CONG_SYM; NUMBER_RULE
       `!n L:num. (n + L == n) (mod L)`; NUMBER_RULE
       `!n L:num. coprime(n + L,L) <=> coprime(n,L)`];
      X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0];
      MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN REWRITE_TAC[COPRIME_LMUL] THEN
      ASM_CASES_TAC `coprime((m:num),L)` THEN ASM_CASES_TAC `coprime((n:num),L)`
          THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
      TRANS_TAC EQ_TRANS `(chi:num->complex)((s:num->num) m * s n)` THEN
          CONJ_TAC THENL
       [MATCH_MP_TAC LI_WD THEN MAP_EVERY EXISTS_TAC [`M:num`; `L:num`] THEN
        ASM_SMT_TAC[CONG_TRANS; CONG_SYM; CONG_MULT; COPRIME_LMUL];
        ASM_SMT_TAC[DIRICHLET_CHARACTER_MUL]];
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `coprime((n:num),L)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[NUMBER_RULE
         `!n M L:num. coprime(n,M) /\ L divides M ==> coprime(n,L)`];
        ALL_TAC] THEN
      MATCH_MP_TAC LI_WD THEN MAP_EVERY EXISTS_TAC [`M:num`; `L:num`] THEN
      ASM_SMT_TAC[CONG_SYM; NUMBER_RULE
         `!n M L:num. coprime(n,M) /\ L divides M ==> coprime(n,L)`]]) in
  let LI_UOP_EQ = prove
   (`!M k (chi:num->complex) (g:complex->complex) l (a:complex).
          ~(M = 0) /\ dirichlet_character M chi /\ 1 <= k /\
          cusp_form k (congruence_subgroup_1 M) g /\ prime l /\ l divides M /\
          (!n. qcoefficient (&1) g (l * n) = a * qcoefficient (&1) g n)
          ==> !z. z IN upper_halfplane ==> uop l k g z = a * g z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(chi:num->complex) l = Cx(&0)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`M:num`; `chi:num->complex`; `l:num`]
        DIRICHLET_CHARACTER_EQ_0) THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `(chi:num->complex) 1 = Cx(&1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]; ALL_TAC] THEN
    SUBGOAL_THEN `~(l = 0) /\ ~(l = 1)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `k:num`; `chi:num->complex`; `g:complex->complex`;
                   `l:num`; `a:complex`] NB_HECKEW_EQ) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `heckew chi l k (g:complex->complex) z = a * g z`
     (SUBST1_TAC o SYM) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[heckew; uop] THEN ASM_SIMP_TAC[HNF_PRIME] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `FINITE(upmats l)` ASSUME_TAC THENL
     [REWRITE_TAC[upmats] THEN MATCH_MP_TAC FINITE_IMAGE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_CLAUSES] THEN
    SUBGOAL_THEN `~((ring_mat2 (&l) (&0) (&0) (&1):mat2) IN upmats l)`
    ASSUME_TAC
    THENL
     [REWRITE_TAC[upmats; IN_IMAGE; IN_ELIM_THM; MAT2_EQ] THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM; COMPLEX_MUL_LZERO;
                    COMPLEX_ADD_LID] THEN
    MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[upmats; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM; COMPLEX_MUL_LID])
    in
  let LI_SUMSHIFT = prove
   (`!M k (chi:num->complex) (g:complex->complex) l (a:complex).
          ~(M = 0) /\ dirichlet_character M chi /\ 1 <= k /\
          cusp_form k (congruence_subgroup_1 M) g /\ prime l /\ l divides M /\
          (!n. qcoefficient (&1) g (l * n) = a * qcoefficient (&1) g n)
          ==> !z. z IN upper_halfplane
                  ==> vsum {u | u < l} (\u. g(z + Cx(&u) / Cx(&l))) =
                      Cx(&l) * a * g(Cx(&l) * z)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `z:complex` THEN
    DISCH_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP LI_UOP_EQ) THEN
    DISCH_THEN(MP_TAC o SPEC `Cx(&l) * z`) THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
      REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_CX] THEN
      ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; LE_1];
      ALL_TAC] THEN
    REWRITE_TAC[uop; upmats] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o
      rand o lhand o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; MAT2_EQ; INT_OF_NUM_EQ] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF; MODULAR_SLASH_NUM; AUTOMORPHY_FACTOR_MAT2;
                FRACTIONAL_LINEAR_MAT2;
                int_of_num_th;
                COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_MUL_LID] THEN
    SUBGOAL_THEN `~(Cx(&l) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!u. (Cx(&l) * z + Cx(&u)) / Cx(&l) = z + Cx(&u) / Cx(&l)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN UNDISCH_TAC `~(Cx(&l) = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    ABBREV_TAC `(S:complex) = vsum {u:num | u < l}
      (\u. (g:complex->complex)(z + Cx(&u) / Cx(&l)))` THEN
    SUBGOAL_THEN `Cx(&l) pow k = Cx(&l) * Cx(&l) pow (k - 1)` SUBST1_TAC THENL
     [MP_TAC(ARITH_RULE `1 <= k ==> k = SUC(k - 1)`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
      REWRITE_TAC[complex_pow];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Cx(&l) pow (k - 1) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
    UNDISCH_TAC `~(Cx(&l) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD) in
  let LI_LAM0_SUBGROUP = prove
   (`!M l. {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                &(M * l) divides A$2$1} subgroup_of modular_group`,
    REPEAT GEN_TAC THEN REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[GAMMA1_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; FORALL_MAT2; INTEGER_MATRIX_1_MAT2; mat2_adj;
                INTEGER_MATRIX_MUL_MAT2;
                IN_GAMMA1; RING_MAT2_COMPONENT] THEN
    let fin = REPEAT CONJ_TAC THEN
              (FIRST_ASSUM ACCEPT_TAC ORELSE
               (REPEAT(POP_ASSUM MP_TAC) THEN INTEGER_TAC)) in
    CONJ_TAC THENL
     [fin; CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN fin]) in
  let LI_LAM0_ARITH = prove
   (`!M l. ~(M = 0) /\ ~(l = 0) /\ l divides M
           ==> {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2
/\
                    &(M * l) divides A$2$1} subgroup_of modular_group /\
                        FINITE
                            (group_cosets modular_group
                             {A | A IN congruence_subgroup_1 M /\
                              &(M DIV l) divides A$1$2
                                /\
                                                     &(M * l) divides A$2$1})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `l:num`] LI_LAM0_SUBGROUP) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `L = M DIV l` THEN
    SUBGOAL_THEN `(M:num) = L * l` SUBST_ALL_TAC THENL
     [EXPAND_TAC "L" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
    ABBREV_TAC `(N:num) = (L * l) * l` THEN
    SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
     [EXPAND_TAC "N" THEN UNDISCH_TAC `~(L * l = 0)` THEN
      UNDISCH_TAC `~(l = 0)` THEN REWRITE_TAC[MULT_EQ_0] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[group_cosets; SIMPLE_IMAGE] THEN
    MATCH_MP_TAC(INST_TYPE [`:int#int#int#int`,`:C`] FINITE_IMAGE_FACTOR) THEN
    EXISTS_TAC `\(A:mat2). A$1$1 rem &N,A$1$2 rem &N,A$2$1 rem &N,
                    A$2$2 rem &N` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{x:int | &0 <= x /\ x < &N} CROSS
        {x:int | &0 <= x /\ x < &N} CROSS {x:int | &0 <= x /\ x < &N} CROSS
        {x:int | &0 <= x /\ x < &N}` THEN
      SIMP_TAC[FINITE_CROSS; FINITE_INT_SEG] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS; IN_ELIM_THM] THEN
      X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`(A:mat2)$1$1`; `&N:int`] INT_DIVISION) THEN
      MP_TAC(SPECL [`(A:mat2)$1$2`; `&N:int`] INT_DIVISION) THEN
      MP_TAC(SPECL [`(A:mat2)$2$1`; `&N:int`] INT_DIVISION) THEN
      MP_TAC(SPECL [`(A:mat2)$2$2`; `&N:int`] INT_DIVISION) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_MAT2; RING_MAT2_COMPONENT; PAIR_EQ] THEN
    REWRITE_TAC[INT_REM_EQ] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`;
                         `a':int`; `b':int`; `c':int`; `d':int`] THEN
    STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ o snd) THEN
    ASM_REWRITE_TAC[SL2Z_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[group_div; SL2Z_GROUP] THEN
    REWRITE_TAC[group_div; SL2Z_GROUP; IN_ELIM_THM; mat2_adj;
                INTEGER_MATRIX_MUL_MAT2;
                IN_GAMMA1; RING_MAT2_COMPONENT] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP_MAT2]) THEN
    SUBGOAL_THEN `(&N:int) = &L * &l * &l` MP_TAC THENL
     [EXPAND_TAC "N" THEN REWRITE_TAC[INT_OF_NUM_MUL; INT_MUL_ASSOC];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    MAP_EVERY UNDISCH_TAC
     [`(a:int == a') (mod &N)`; `(b:int == b') (mod &N)`;
      `(c:int == c') (mod &N)`; `(d:int == d') (mod &N)`;
      `a * d - b * c:int = &1`; `a' * d' - b' * c':int = &1`] THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN
    REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [UNDISCH_TAC `a * d - b * c:int = &1` THEN
           UNDISCH_TAC `a' * d' - b' * c':int = &1` THEN CONV_TAC INT_RING;
           REPEAT(POP_ASSUM MP_TAC) THEN INTEGER_TAC]) in
  let LI_TCONJ = prove
   (`!M l u A.
          ~(l = 0) /\ l divides M /\
          A IN {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                    &(M * l) divides A$2$1}
          ==> ?A'. A' IN
              {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                              &(M * l) divides A$2$1} /\
                   ring_matrix_mul integer_ring A
                       (ring_mat2 (&l) u (&0) (&l):mat2)
                       =
                   ring_matrix_mul integer_ring
                       (ring_mat2 (&l) u (&0) (&l):mat2)
                       A'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `L = M DIV l` THEN
    SUBGOAL_THEN `(M:num) = L * l` SUBST_ALL_TAC THENL
     [EXPAND_TAC "L" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`A:mat2`,`A:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; IN_ELIM_THM; IN_GAMMA1; RING_MAT2_COMPONENT;
                GSYM INT_OF_NUM_MUL] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(&L * &l) divides (a - d:int)` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`(a:int == &1) (mod (&L * &l))`;
                             `(d:int == &1) (mod (&L * &l))`] THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN INTEGER_TAC;
      REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `y:int`)] THEN
    UNDISCH_TAC `(&L * &l) * &l divides (c:int)` THEN
    REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN
    EXISTS_TAC `(ring_mat2 (a - u * &L * &l * x)
        (b + u * &L * y - u * u * &L * x)
                     c (d + u * &L * &l * x):mat2)` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_GAMMA1; RING_MAT2_COMPONENT;
                INTEGER_MATRIX_MUL_MAT2; MAT2_EQ;
                GSYM INT_OF_NUM_MUL] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `x:int` THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY UNDISCH_TAC [`a * d - b * c:int = &1`;
        `a - d:int = (&L * &l) * y`; `c:int = ((&L * &l) * &l) * x`] THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN CONV_TAC INT_RING;
      MAP_EVERY UNDISCH_TAC [`(a:int == &1) (mod (&L * &l))`;
                             `(d:int == &1) (mod (&L * &l))`] THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN INTEGER_TAC;
      REWRITE_TAC[GSYM int_divides] THEN UNDISCH_TAC `&L divides (b:int)` THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN INTEGER_TAC]) in
  let LI_PET_IMG = prove
   (`!k f g A.
          &0 < ring_matrix_det integer_ring A /\
          (\z. pet k (modular_slash (&k) A f) (modular_slash (&k) A g) z /
           Cx(Im z pow 2))
          absolutely_integrable_on modular_fundamental_domain
          ==> (\z. pet k f g z / Cx(Im z pow 2)) absolutely_integrable_on
              IMAGE (fractional_linear A) modular_fundamental_domain /\
              petersson_product (&k) (modular_slash (&k) A f)
                  (modular_slash (&k) A g) =
              inv(Cx(real_of_int(ring_matrix_det integer_ring A)) pow k) *
              integral (IMAGE (fractional_linear A) modular_fundamental_domain)
                       (\z. pet k f g z / Cx(Im z pow 2))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
    `~(Cx(real_of_int(ring_matrix_det integer_ring (A:mat2))) pow k = Cx(&0))`
    ASSUME_TAC
        THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ] THEN
      MP_TAC(ASSUME `&0 < ring_matrix_det integer_ring (A:mat2)`) THEN
      REWRITE_TAC[int_lt; int_of_num_th]
          THEN
      MESON_TAC[REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`A:mat2`; `pet k (modular_slash (&k) A f)
            (modular_slash (&k) A g)`;
                   `\z.
                       inv(Cx(real_of_int(ring_matrix_det integer_ring
                           (A:mat2))) pow k) * pet k f g z`;
                   `modular_fundamental_domain`] PET_TRANSFER) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                   LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
                   PET_SLASH_DET];
      REWRITE_TAC[] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `(\z. pet k f g z / Cx(Im z pow 2)) =
      (\z. Cx(real_of_int(ring_matrix_det integer_ring (A:mat2))) pow k *
           ((inv(Cx(real_of_int(ring_matrix_det integer_ring A)) pow k) *
             pet k f g z) /
            Cx(Im z pow 2)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      UNDISCH_TAC
      `~(Cx(real_of_int(ring_matrix_det integer_ring (A:mat2))) pow k =
         Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_COMPLEX_LMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]
        THEN
    REWRITE_TAC[PETERSSON_PRODUCT_PET] THEN
    UNDISCH_TAC
    `~(Cx(real_of_int(ring_matrix_det integer_ring (A:mat2))) pow k = Cx(&0))`
    THEN
    CONV_TAC COMPLEX_FIELD) in
  let LI_FUNDFAM_COSETS = prove
   (`!G (J:A->bool) r.
          G SUBSET group_carrier modular_group /\ FINITE J /\
              (!j. j IN J ==> r j IN group_carrier modular_group) /\
          (!h. h IN group_carrier modular_group
           ==> ?g j. g IN G /\ j IN J /\
               h = ring_matrix_mul integer_ring g (r j)) /\
          (!g1 g2 j1 j2. g1 IN G /\ g2 IN G /\ j1 IN J /\ j2 IN J /\
                         ring_matrix_mul integer_ring g1 (r j1) =
                             ring_matrix_mul integer_ring g2 (r j2)
                                 ==> j1 = j2)
          ==> fundfam 2 G J
              (\j. IMAGE (fractional_linear (r j))
               modular_fundamental_domain)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[fundfam] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(r:A->mat2) j IN
          group_carrier modular_group` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MOEBIUS_SL2Z_IMAGE_UHP;
                   MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_MOEBIUS_IMAGE THEN
      ASM_SIMP_TAC[SL2Z_DET_POS;
                   MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                   LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g j g' j'. g IN (G:mat2->bool) /\ j IN J /\ g' IN G /\ j' IN J
                  ==>
                  (ring_matrix_mul integer_ring g ((r:A->mat2) j) =
                   ring_matrix_mul integer_ring g' (r j') <=>
                       j = j' /\ g = g')`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EQ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(j:A) = j'` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `ring_matrix_mul integer_ring (g:mat2) ((r:A->mat2) j') =
          ring_matrix_mul integer_ring g' (r j')` THEN
      SUBGOAL_THEN `~(ring_matrix_det integer_ring ((r:A->mat2) j') = &0)`
      ASSUME_TAC THENL
       [SUBGOAL_THEN `(r:A->mat2) j' IN
        group_carrier modular_group` MP_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN INT_ARITH_TAC;
        ASM_SIMP_TAC[MAT2_MUL_RCANCEL_EQ]];
      ALL_TAC] THEN
    EXISTS_TAC `UNIONS
        (IMAGE (\g. IMAGE (fractional_linear g) fdom_edge)
         (group_carrier modular_group))` THEN
    REWRITE_TAC[NEGLIGIBLE_FDOM_EDGE_ORBIT] THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
    MP_TAC(SPEC `z:complex` FDOM_ORBIT_SET) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h0:mat2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `mat2_neg h0 IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MAT2_NEG_IN_SL2Z]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `h0:mat2` o check
     (fun th -> is_forall(concl th) &&
                is_exists(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g0:mat2` (X_CHOOSE_THEN `j0:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
    DISCH_THEN(fun th ->
      SUBGOAL_THEN `!g j. g IN (G:mat2->bool) /\ j IN J
                          ==>
                          (ring_matrix_mul integer_ring g ((r:A->mat2) j) = h0
                           <=>
                               j = j0 /\ g = g0)` ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC[th] THEN ASM_SIMP_TAC[];
        ALL_TAC]) THEN
    FIRST_ASSUM(MP_TAC o SPEC `mat2_neg h0` o check
     (fun th -> is_forall(concl th) &&
                is_exists(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g1:mat2` (X_CHOOSE_THEN `j1:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
    DISCH_THEN(fun th ->
      SUBGOAL_THEN `!g j. g IN G /\ j IN J
                          ==>
                          (ring_matrix_mul integer_ring g ((r:A->mat2) j) =
                           mat2_neg h0 <=>
                               j = j1 /\ g = g1)` ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC[th] THEN ASM_SIMP_TAC[];
        ALL_TAC]) THEN
    SUBGOAL_THEN `~(h0 = mat2_neg h0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SL2Z_NEG_DISTINCT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j IN J
          ==> {g | g IN G /\
                   z IN IMAGE (fractional_linear g)
                          (IMAGE (fractional_linear ((r:A->mat2) j))
                           modular_fundamental_domain)} =
              (if j = j0 then {g0} else {}) UNION
                  (if j = j1 then {g1} else {})`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!g. g IN G
            ==> (z IN IMAGE (fractional_linear g) (IMAGE
              (fractional_linear ((r:A->mat2) j)) modular_fundamental_domain)
                  <=>
                 ring_matrix_mul integer_ring g (r j) = h0 \/
                     ring_matrix_mul integer_ring g (r j) = mat2_neg h0)`
      ASSUME_TAC THENL
       [X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(g:mat2) IN group_carrier modular_group /\
            (r:A->mat2) j IN group_carrier modular_group`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [UNDISCH_TAC `(g:mat2) IN G` THEN
            UNDISCH_TAC `(G:mat2->bool) SUBSET
                group_carrier modular_group` THEN SET_TAC[];
            ASM_SIMP_TAC[]];
          ALL_TAC] THEN
        ASM_SIMP_TAC[IMAGE_MOEBIUS_MUL; SL2Z_DET_POS;
                     MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
        UNDISCH_TAC
         `{g | g IN group_carrier modular_group /\
           z IN IMAGE (fractional_linear g) modular_fundamental_domain} =
           {h0, mat2_neg h0}` THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
        DISCH_THEN(MP_TAC o SPEC `ring_matrix_mul integer_ring (g:mat2)
                   ((r:A->mat2) j)`) THEN
        ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z];
        ALL_TAC] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN X_GEN_TAC `g:mat2` THEN
      ASM_CASES_TAC `(g:mat2) IN G` THEN ASM_SIMP_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[FINITE_UNION] THEN
      CONJ_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[FINITE_INSERT;
          FINITE_EMPTY];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `nsum (J:A->bool) (\j. (if j = j0 then 1 else 0) + (if j = j1 then 1 else
         0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN
      ASM_CASES_TAC `(j:A) = j0` THEN ASM_CASES_TAC `(j:A) = j1` THEN
      ASM_REWRITE_TAC[UNION_EMPTY] THEN
      REWRITE_TAC[CARD_SING; CARD_CLAUSES; ARITH] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[UNION_EMPTY; CARD_SING; ARITH] THEN
      SUBGOAL_THEN `~(g0:mat2 = g1)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~(h0 = mat2_neg h0)` THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[SET_RULE `{a:A} UNION {b} = {a,b}`] THEN
      ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY; ARITH];
      ASM_SIMP_TAC[NSUM_ADD; NSUM_DELTA; ARITH]]) in
  let LI_ARITH_FUNDFAM = prove
   (`!G. G subgroup_of modular_group /\ FINITE (group_cosets modular_group G)
         ==> fundfam 2 G (group_cosets modular_group G)
               (\C. IMAGE (fractional_linear (sl2z_coset_rep G C))
                modular_fundamental_domain)`,
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[]) THEN
    SUBGOAL_THEN `(G:mat2->bool) SUBSET
        group_carrier modular_group` ASSUME_TAC THENL
     [UNDISCH_TAC `G subgroup_of modular_group` THEN
      SIMP_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP];
      ALL_TAC] THEN
    MATCH_MP_TAC LI_FUNDFAM_COSETS THEN
    ASM_SIMP_TAC[SL2Z_COSET_REP] THEN CONJ_TAC THENL
     [X_GEN_TAC `h:mat2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:mat2->bool`; `h:mat2`] SL2Z_COSET_REP_COSET) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `g:mat2` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`g:mat2`; `right_coset modular_group G h`] THEN
      ASM_REWRITE_TAC[IN_GROUP_COSETS] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g1:mat2`; `g2:mat2`; `C1:mat2->bool`;
                         `C2:mat2->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `C1:mat2->bool`] SL2Z_COSET_REP) THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `C2:mat2->bool`] SL2Z_COSET_REP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_SIMP_TAC[SL2Z_COSET_EQ] THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring (sl2z_coset_rep G C1)
         (mat2_adj (sl2z_coset_rep G C2)) =
      ring_matrix_mul integer_ring (mat2_adj g1) g2`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MAT2_COSET_SHIFT THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[IN_SL2Z_DET; SUBSET];
      ALL_TAC] THEN
    UNDISCH_TAC `G subgroup_of modular_group` THEN
    REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP] THEN ASM_MESON_TAC[]) in
  let LI_ARITH_INFINITE = prove
   (`!G. G subgroup_of modular_group /\ FINITE (group_cosets modular_group G)
    ==> INFINITE G`,
    REWRITE_TAC[INFINITE] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!x. right_coset modular_group G x =
        IMAGE (\a. ring_matrix_mul integer_ring a x) G`
    ASSUME_TAC THENL
     [REWRITE_TAC[right_coset; group_setmul; SL2Z_GROUP] THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `1` GAMMA0_INFINITE) THEN REWRITE_TAC[INFINITE] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `UNIONS (group_cosets modular_group G)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_FINITE_UNIONS; IN_GROUP_COSETS] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_UNIONS; IN_GROUP_COSETS] THEN
      X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
      EXISTS_TAC `right_coset modular_group G x` THEN CONJ_TAC THENL
       [EXISTS_TAC `x:mat2` THEN REWRITE_TAC[] THEN
        ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET];
        ASM_REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `(ring_matrix_1 integer_ring:mat2)` THEN
        REWRITE_TAC[INTEGER_MATRIX_MUL_LID] THEN
        UNDISCH_TAC `G subgroup_of modular_group` THEN
        SIMP_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP]]]) in
  let LI_PET_INV = prove
   (`!G k f g A z.
          G SUBSET group_carrier modular_group /\ cusp_form k G f /\
              cusp_form k G g /\
          A IN G /\ z IN upper_halfplane
          ==> pet k f g (fractional_linear A z) = pet k f g z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (A:mat2) = &1` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_SL2Z_DET; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:num`; `A:mat2`; `f:complex->complex`;
                   `g:complex->complex`; `z:complex`] PET_SLASH_DET) THEN
    ASM_REWRITE_TAC[INT_LT_01; int_of_num_th; COMPLEX_POW_ONE; COMPLEX_INV_1;
                    COMPLEX_MUL_LID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[pet] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CUSP_FORM_ALT; cusp_form_mult;
                                COMPLEX_MUL_LID])
        THEN
    ASM_SIMP_TAC[]) in
  let LI_PETON_BETA = prove
   (`!G H beta k f g.
          (G subgroup_of modular_group /\
           FINITE (group_cosets modular_group G)) /\
               (H subgroup_of modular_group /\
                FINITE (group_cosets modular_group H)) /\
                    &0 < ring_matrix_det integer_ring beta /\
          cusp_form k H f /\ cusp_form k H g
          ==> (!C. C IN group_cosets modular_group G
                   ==> (\z. pet k f g z / Cx(Im z pow 2))
                       absolutely_integrable_on
                       IMAGE
                           (fractional_linear
                            (ring_matrix_mul integer_ring beta
                             (sl2z_coset_rep G C)))
                           modular_fundamental_domain) /\
              vsum (group_cosets modular_group G)
               (\C. petersson_product (&k)
                (modular_slash (&k)
                 (ring_matrix_mul integer_ring beta (sl2z_coset_rep G C)) f)
                     (modular_slash (&k)
                      (ring_matrix_mul integer_ring beta (sl2z_coset_rep G C))
                          g)) =
              inv(Cx(real_of_int(ring_matrix_det integer_ring beta)) pow k) *
              vsum (group_cosets modular_group G)
               (\C. integral
                     (IMAGE
                      (fractional_linear
                       (ring_matrix_mul integer_ring beta
                        (sl2z_coset_rep G C))) modular_fundamental_domain)
                     (\z. pet k f g z / Cx(Im z pow 2)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!C. C IN group_cosets modular_group G
          ==> &0 <
              ring_matrix_det integer_ring
                  (ring_matrix_mul integer_ring beta (sl2z_coset_rep G C)) /\
              ring_matrix_det integer_ring
                  (ring_matrix_mul integer_ring beta (sl2z_coset_rep G C)) =
                      ring_matrix_det integer_ring beta`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[INTEGER_MATRIX_DET_MUL] THEN
      SUBGOAL_THEN `ring_matrix_det integer_ring (sl2z_coset_rep G C) =
          &1` SUBST1_TAC THENL
       [ASM_MESON_TAC[SL2Z_COSET_REP; IN_SL2Z_DET];
        ASM_REWRITE_TAC[INT_MUL_RID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!C. C IN group_cosets modular_group G
          ==>
          (\z. pet k
           (modular_slash (&k)
            (ring_matrix_mul integer_ring beta (sl2z_coset_rep G C)) f)
                         (modular_slash (&k)
                          (ring_matrix_mul integer_ring beta
                           (sl2z_coset_rep G C)) g) z /
                   Cx(Im z pow 2)) absolutely_integrable_on
                       modular_fundamental_domain`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC PET_CUSP_INTEGRABLE_FDOM_ARITHMETIC THEN
      EXISTS_TAC `H:mat2->bool` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `C:mat2->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:num`; `f:complex->complex`; `g:complex->complex`;
                     `ring_matrix_mul integer_ring (beta:mat2)
                         (sl2z_coset_rep G C)`] LI_PET_IMG) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_cosets modular_group G)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `C:mat2->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:num`; `f:complex->complex`; `g:complex->complex`;
                   `ring_matrix_mul integer_ring (beta:mat2)
                       (sl2z_coset_rep G C)`] LI_PET_IMG) THEN
    ASM_SIMP_TAC[]) in
  let LI_PETERSSON_CONG = prove
   (`!k u v u' v'.
          (!z. z IN upper_halfplane ==> u z = u' z /\ v z = v' z)
          ==> petersson_product (&k) u v = petersson_product (&k) u' v'`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[PETERSSON_PRODUCT_PET] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE; SUBSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[pet]) in
  let LI_PETON_CONJ = prove
   (`!G H beta k f g.
          (G subgroup_of modular_group /\
           FINITE (group_cosets modular_group G)) /\
               (H subgroup_of modular_group /\
                FINITE (group_cosets modular_group H)) /\
                    &0 < ring_matrix_det integer_ring beta /\
          (!h. h IN H
           ==> ?g. g IN G /\
               ring_matrix_mul integer_ring h beta =
                   ring_matrix_mul integer_ring beta g) /\
          (!g. g IN G
           ==> ?h. h IN H /\
               ring_matrix_mul integer_ring h beta =
                   ring_matrix_mul integer_ring beta g) /\
          cusp_form k H f /\ cusp_form k H g
          ==> petersson_on G k (modular_slash (&k) beta f)
              (modular_slash (&k) beta g) =
              inv(Cx(real_of_int(ring_matrix_det integer_ring beta)) pow k) *
                  petersson_on H k f g`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(G:mat2->bool) SUBSET group_carrier modular_group /\
        (H:mat2->bool) SUBSET group_carrier modular_group /\
                  (!A. A IN H ==> mat2_adj A IN H)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `G subgroup_of modular_group /\
      FINITE (group_cosets modular_group G)` THEN
      UNDISCH_TAC `H subgroup_of modular_group /\
          FINITE (group_cosets modular_group H)` THEN
      SIMP_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `petersson_on G k (modular_slash (&k) beta f) (modular_slash (&k) beta g)
         =
      vsum (group_cosets modular_group G)
       (\C. petersson_product (&k)
        (modular_slash (&k)
         (ring_matrix_mul integer_ring beta (sl2z_coset_rep G C)) f)
             (modular_slash (&k)
              (ring_matrix_mul integer_ring beta (sl2z_coset_rep G C)) g))`
    SUBST1_TAC THENL
     [REWRITE_TAC[petersson_on] THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `C:mat2->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC LI_PETERSSON_CONG THEN
      SUBGOAL_THEN `sl2z_coset_rep G C IN
          group_carrier modular_group` ASSUME_TAC THENL
       [ASM_MESON_TAC[SL2Z_COSET_REP]; ALL_TAC] THEN
      ASM_SIMP_TAC[SLASH_MUL; SL2Z_DET_POS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `H:mat2->bool`; `beta:mat2`; `k:num`;
                   `f:complex->complex`; `g:complex->complex`] LI_PETON_BETA)
                       THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)
        THEN
    MP_TAC(ISPECL
           [`H:mat2->bool`; `H:mat2->bool`;
            `(ring_matrix_1 integer_ring:mat2)`; `k:num`;
                   `f:complex->complex`; `g:complex->complex`] LI_PETON_BETA)
                       THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_LID; MAT2_DET_ID; INT_LT_01;
                    int_of_num_th;
                    COMPLEX_POW_ONE; COMPLEX_INV_1; COMPLEX_MUL_LID;
                    GSYM petersson_on] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN
     `!C. C IN group_cosets modular_group G
          ==> IMAGE (fractional_linear beta)
              (IMAGE (fractional_linear (sl2z_coset_rep G C))
               modular_fundamental_domain) =
              IMAGE
                  (fractional_linear
                   (ring_matrix_mul integer_ring beta (sl2z_coset_rep G C)))
                       modular_fundamental_domain`
    ASSUME_TAC THENL
     [X_GEN_TAC `C:mat2->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `sl2z_coset_rep G C IN
          group_carrier modular_group` ASSUME_TAC THENL
       [ASM_MESON_TAC[SL2Z_COSET_REP]; ALL_TAC] THEN
      ASM_SIMP_TAC[IMAGE_MOEBIUS_MUL; SL2Z_DET_POS;
                   MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum (group_cosets modular_group G)
       (\C. integral
             (IMAGE (fractional_linear beta)
              (IMAGE (fractional_linear (sl2z_coset_rep G C))
               modular_fundamental_domain))
             (\z. pet k f g z / Cx(Im z pow 2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `fundfam 2 H (group_cosets modular_group G)
       (\C. IMAGE (fractional_linear beta)
        (IMAGE (fractional_linear (sl2z_coset_rep G C))
         modular_fundamental_domain))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
             [`2`; `G:mat2->bool`; `H:mat2->bool`; `group_cosets modular_group
              G`;
                     `\C. IMAGE (fractional_linear (sl2z_coset_rep G C))
                         modular_fundamental_domain`;
                         `beta:mat2`]
        FUNDFAM_CONJ) THEN
      ASM_SIMP_TAC[LI_ARITH_FUNDFAM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`H:mat2->bool`; `2`; `group_cosets modular_group G`;
      `\C. IMAGE (fractional_linear beta)
          (IMAGE (fractional_linear (sl2z_coset_rep G C))
           modular_fundamental_domain)`;
      `group_cosets modular_group H`; `\C. IMAGE
          (fractional_linear (sl2z_coset_rep H C)) modular_fundamental_domain`;
      `pet k f g`] FAMILY_TILING) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LI_ARITH_INFINITE; LI_ARITH_FUNDFAM; ARITH_EQ] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LI_PET_INV THEN
    EXISTS_TAC `H:mat2->bool` THEN ASM_REWRITE_TAC[]) in
  let LI_DELTA_CONJ = prove
   (`!M l.
          ~(l = 0) /\ l divides M
          ==> (!h. h IN principal_congruence_subgroup M
                   ==> ?g. g IN
                       {A | A IN congruence_subgroup_1 M /\
                        &(M DIV l) divides A$1$2 /\
                                     &(M * l) divides A$2$1} /\
                           ring_matrix_mul integer_ring h
                               (ring_mat2 (&l) (&0) (&0) (&1):mat2) =
                           ring_matrix_mul integer_ring
                               (ring_mat2 (&l) (&0) (&0) (&1):mat2) g) /\
              (!g. g IN
               {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                             &(M * l) divides A$2$1}
                   ==> ?h. h IN principal_congruence_subgroup M /\
                           ring_matrix_mul integer_ring h
                               (ring_mat2 (&l) (&0) (&0) (&1):mat2) =
                           ring_matrix_mul integer_ring
                               (ring_mat2 (&l) (&0) (&0) (&1):mat2) g)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `L = M DIV l` THEN
    SUBGOAL_THEN `(M:num) = L * l` SUBST_ALL_TAC THENL
     [EXPAND_TAC "L" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
    REWRITE_TAC[FORALL_MAT2; IN_ELIM_THM; IN_GAMMA1; IN_GAMMAN;
                RING_MAT2_COMPONENT;
                GSYM INT_OF_NUM_MUL] THEN
    CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    STRIP_TAC THENL
     [MP_TAC(ASSUME `(b:int == &0) (mod (&L * &l))`) THEN
      REWRITE_TAC[int_congruent; INT_SUB_RZERO] THEN
      DISCH_THEN(X_CHOOSE_TAC `t:int`) THEN
      MP_TAC(ASSUME `(c:int == &0) (mod (&L * &l))`) THEN
      REWRITE_TAC[int_congruent; INT_SUB_RZERO] THEN
      DISCH_THEN(X_CHOOSE_TAC `s:int`) THEN
      EXISTS_TAC `(ring_mat2 a (&L * t) (c * &l) d:mat2)` THEN
      REWRITE_TAC[IN_ELIM_THM; IN_GAMMA1; RING_MAT2_COMPONENT;
                  INTEGER_MATRIX_MUL_MAT2; MAT2_EQ;
                  GSYM INT_OF_NUM_MUL] THEN
      REPEAT CONJ_TAC THEN
      FIRST
       [FIRST_ASSUM ACCEPT_TAC;
        MAP_EVERY UNDISCH_TAC [`a * d - b * c:int = &1`;
          `b:int = (&L * &l) * t`; `c:int = (&L * &l) * s`] THEN
        REPEAT(POP_ASSUM(K ALL_TAC)) THEN CONV_TAC INT_RING;
        MAP_EVERY UNDISCH_TAC [`b:int = (&L * &l) * t`;
          `c:int = (&L * &l) * s`] THEN
        REPEAT(POP_ASSUM(K ALL_TAC)) THEN INTEGER_TAC];
      UNDISCH_TAC `(&L * &l) * &l divides (c:int)` THEN
      REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN
      EXISTS_TAC `(ring_mat2 a (&l * b) (&L * &l * x) d:mat2)` THEN
      REWRITE_TAC[IN_GAMMAN; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ; GSYM
                  INT_OF_NUM_MUL] THEN
      REPEAT CONJ_TAC THEN
      FIRST
       [FIRST_ASSUM ACCEPT_TAC;
        MAP_EVERY UNDISCH_TAC [`a * d - b * c:int = &1`;
          `c:int = ((&L * &l) * &l) * x`] THEN
        REPEAT(POP_ASSUM(K ALL_TAC)) THEN CONV_TAC INT_RING;
        MAP_EVERY UNDISCH_TAC [`&L divides (b:int)`;
          `c:int = ((&L * &l) * &l) * x`] THEN
        REPEAT(POP_ASSUM(K ALL_TAC)) THEN INTEGER_TAC]]) in
  let LI_TCONJ2 = prove
   (`!M l u A.
          ~(l = 0) /\ l divides M /\
          A IN {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                    &(M * l) divides A$2$1}
          ==> ?A'. A' IN
              {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                              &(M * l) divides A$2$1} /\
                   ring_matrix_mul integer_ring A'
                       (ring_mat2 (&l) u (&0) (&l):mat2)
                       =
                   ring_matrix_mul integer_ring
                       (ring_mat2 (&l) u (&0) (&l):mat2)
                       A`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `L = M DIV l` THEN
    SUBGOAL_THEN `(M:num) = L * l` SUBST_ALL_TAC THENL
     [EXPAND_TAC "L" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`A:mat2`,`A:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; IN_ELIM_THM; IN_GAMMA1; RING_MAT2_COMPONENT;
                GSYM INT_OF_NUM_MUL] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(&L * &l) divides (a - d:int)` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`(a:int == &1) (mod (&L * &l))`;
                             `(d:int == &1) (mod (&L * &l))`] THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN INTEGER_TAC;
      REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `y:int`)] THEN
    UNDISCH_TAC `(&L * &l) * &l divides (c:int)` THEN
    REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN
    EXISTS_TAC `(ring_mat2 (a + u * &L * &l * x)
        (b - u * &L * y - u * u * &L * x)
                     c (d - u * &L * &l * x):mat2)` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_GAMMA1; RING_MAT2_COMPONENT;
                INTEGER_MATRIX_MUL_MAT2; MAT2_EQ;
                GSYM INT_OF_NUM_MUL] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `x:int` THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY UNDISCH_TAC [`a * d - b * c:int = &1`;
        `a - d:int = (&L * &l) * y`; `c:int = ((&L * &l) * &l) * x`] THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN CONV_TAC INT_RING;
      MAP_EVERY UNDISCH_TAC [`(a:int == &1) (mod (&L * &l))`;
                             `(d:int == &1) (mod (&L * &l))`] THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN INTEGER_TAC;
      REWRITE_TAC[GSYM int_divides] THEN UNDISCH_TAC `&L divides (b:int)` THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN INTEGER_TAC]) in
  let LI_CUSP_SUB = prove
   (`!k G H f. H SUBSET G /\ cusp_form k G f ==> cusp_form k H f`,
    REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; SUBSET] THEN MESON_TAC[]) in
  let LI_GAMMAN_ARITH = prove
   (`!M. ~(M = 0)
    ==> (principal_congruence_subgroup M) subgroup_of modular_group /\
        FINITE (group_cosets modular_group (principal_congruence_subgroup M))`,
    GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP] THEN
    REWRITE_TAC[group_cosets; SIMPLE_IMAGE] THEN
    MATCH_MP_TAC(INST_TYPE [`:int#int#int#int`,`:C`] FINITE_IMAGE_FACTOR) THEN
    EXISTS_TAC `\(A:mat2). A$1$1 rem &M,A$1$2 rem &M,A$2$1 rem &M,
                    A$2$2 rem &M` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{x:int | &0 <= x /\ x < &M} CROSS
        {x:int | &0 <= x /\ x < &M} CROSS {x:int | &0 <= x /\ x < &M} CROSS
        {x:int | &0 <= x /\ x < &M}` THEN
      SIMP_TAC[FINITE_CROSS; FINITE_INT_SEG] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS; IN_ELIM_THM] THEN
      X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`(A:mat2)$1$1`; `&M:int`] INT_DIVISION) THEN
      MP_TAC(SPECL [`(A:mat2)$1$2`; `&M:int`] INT_DIVISION) THEN
      MP_TAC(SPECL [`(A:mat2)$2$1`; `&M:int`] INT_DIVISION) THEN
      MP_TAC(SPECL [`(A:mat2)$2$2`; `&M:int`] INT_DIVISION) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_MAT2; RING_MAT2_COMPONENT; PAIR_EQ] THEN
    REWRITE_TAC[INT_REM_EQ] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`;
                         `a':int`; `b':int`; `c':int`; `d':int`] THEN
    STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ o snd) THEN
    ASM_REWRITE_TAC[SL2Z_GROUP; SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[group_div; SL2Z_GROUP] THEN
    REWRITE_TAC[group_div; SL2Z_GROUP; mat2_adj; INTEGER_MATRIX_MUL_MAT2;
                IN_GAMMAN] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP_MAT2]) THEN
    MAP_EVERY UNDISCH_TAC
     [`(a:int == a') (mod &M)`; `(b:int == b') (mod &M)`;
      `(c:int == c') (mod &M)`; `(d:int == d') (mod &M)`;
      `a * d - b * c:int = &1`; `a' * d' - b' * c':int = &1`] THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN
    REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [UNDISCH_TAC `a * d - b * c:int = &1` THEN
           UNDISCH_TAC `a' * d' - b' * c':int = &1` THEN CONV_TAC INT_RING;
           REPEAT(POP_ASSUM MP_TAC) THEN INTEGER_TAC]) in
  let LI_TILE_CONJ = prove
   (`!G H beta (h:complex->complex).
          (G subgroup_of modular_group /\
           FINITE (group_cosets modular_group G)) /\
               (H subgroup_of modular_group /\
                FINITE (group_cosets modular_group H)) /\
                    &0 < ring_matrix_det integer_ring beta /\
          (!x. x IN H
           ==> ?y. y IN G /\
               ring_matrix_mul integer_ring x beta =
                   ring_matrix_mul integer_ring beta y) /\
          (!y. y IN G
           ==> ?x. x IN H /\
               ring_matrix_mul integer_ring x beta =
                   ring_matrix_mul integer_ring beta y) /\
          (!A z. A IN H /\ z IN upper_halfplane
           ==> h(fractional_linear A z) = h z) /\
          (!A. &0 < ring_matrix_det integer_ring A
               ==> (\z. h z / Cx(Im z pow 2)) absolutely_integrable_on
                   IMAGE (fractional_linear A) modular_fundamental_domain)
          ==> vsum (group_cosets modular_group G)
               (\C. integral
                     (IMAGE
                      (fractional_linear
                       (ring_matrix_mul integer_ring beta
                        (sl2z_coset_rep G C))) modular_fundamental_domain)
                     (\z. h z / Cx(Im z pow 2))) =
              vsum (group_cosets modular_group H)
               (\C. integral
                (IMAGE (fractional_linear (sl2z_coset_rep H C))
                 modular_fundamental_domain)
                             (\z. h z / Cx(Im z pow 2)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(G:mat2->bool) SUBSET group_carrier modular_group /\
        (H:mat2->bool) SUBSET group_carrier modular_group /\
                  (!A. A IN H ==> mat2_adj A IN H)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `G subgroup_of modular_group /\
      FINITE (group_cosets modular_group G)` THEN
      UNDISCH_TAC `H subgroup_of modular_group /\
          FINITE (group_cosets modular_group H)` THEN
      SIMP_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!C. C IN group_cosets modular_group G
           ==> &0 <
               ring_matrix_det integer_ring
                   (ring_matrix_mul integer_ring beta (sl2z_coset_rep G C)) /\
               IMAGE (fractional_linear beta)
                   (IMAGE (fractional_linear (sl2z_coset_rep G C))
                    modular_fundamental_domain)
                   =
               IMAGE
                   (fractional_linear
                    (ring_matrix_mul integer_ring beta (sl2z_coset_rep G C)))
                        modular_fundamental_domain) /\
      (!C. C IN group_cosets modular_group H
       ==> &0 < ring_matrix_det integer_ring (sl2z_coset_rep H C))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `C:mat2->bool` THEN DISCH_TAC THENL
       [SUBGOAL_THEN `sl2z_coset_rep G C IN
        group_carrier modular_group` ASSUME_TAC THENL
         [ASM_MESON_TAC[SL2Z_COSET_REP]; ALL_TAC] THEN
        ASM_SIMP_TAC[IMAGE_MOEBIUS_MUL; SL2Z_DET_POS;
                     MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
        REWRITE_TAC[INTEGER_MATRIX_DET_MUL] THEN
        ASM_SIMP_TAC[INT_LT_MUL; SL2Z_DET_POS];
        ASM_MESON_TAC[SL2Z_COSET_REP; SL2Z_DET_POS]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum (group_cosets modular_group G)
       (\C. integral
             (IMAGE (fractional_linear beta)
              (IMAGE (fractional_linear (sl2z_coset_rep G C))
               modular_fundamental_domain))
             (\z. h z / Cx(Im z pow 2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `fundfam 2 H (group_cosets modular_group G)
       (\C. IMAGE (fractional_linear beta)
        (IMAGE (fractional_linear (sl2z_coset_rep G C))
         modular_fundamental_domain))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
             [`2`; `G:mat2->bool`; `H:mat2->bool`; `group_cosets modular_group
              G`;
                     `\C. IMAGE (fractional_linear (sl2z_coset_rep G C))
                         modular_fundamental_domain`;
                         `beta:mat2`]
        FUNDFAM_CONJ) THEN
      ASM_SIMP_TAC[LI_ARITH_FUNDFAM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`H:mat2->bool`; `2`; `group_cosets modular_group G`;
      `\C. IMAGE (fractional_linear beta)
          (IMAGE (fractional_linear (sl2z_coset_rep G C))
           modular_fundamental_domain)`;
      `group_cosets modular_group H`; `\C. IMAGE
          (fractional_linear (sl2z_coset_rep H C)) modular_fundamental_domain`;
      `h:complex->complex`] FAMILY_TILING) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LI_ARITH_INFINITE; LI_ARITH_FUNDFAM; ARITH_EQ]) in
  let LI_VOL = prove
   (`(!A. &0 < ring_matrix_det integer_ring A
          ==> (\z. Cx(&1) / Cx(Im z pow 2)) absolutely_integrable_on
              IMAGE (fractional_linear A) modular_fundamental_domain /\
              integral (IMAGE (fractional_linear A) modular_fundamental_domain)
                  (\z. Cx(&1) / Cx(Im z pow 2)) =
              integral modular_fundamental_domain
                  (\z. Cx(&1) / Cx(Im z pow 2))) /\
     ~(integral modular_fundamental_domain (\z. Cx(&1) / Cx(Im z pow 2)) =
       Cx(&0))`,
    SUBGOAL_THEN `!z. pet 0 (\z. Cx(&1)) (\z. Cx(&1)) z = Cx(&1)` ASSUME_TAC
        THENL
     [REWRITE_TAC[pet; CNJ_CX; real_pow; COMPLEX_MUL_LID]; ALL_TAC] THEN
    SUBGOAL_THEN `(\z. Cx(&1) / Cx(Im z pow 2)) absolutely_integrable_on
        modular_fundamental_domain`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`0`; `\z:complex. Cx(&1)`; `\z:complex. Cx(&1)`;
                     `&1:real`; `&1:real`] PET_INTEGRABLE_FDOM) THEN
      ASM_REWRITE_TAC[CONTINUOUS_ON_CONST; COMPLEX_NORM_CX; REAL_ABS_NUM;
                      REAL_POW_ONE; real_pow; REAL_MUL_LID; REAL_LE_REFL];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`A:mat2`; `\z:complex. Cx(&1)`; `\z:complex. Cx(&1)`;
                     `modular_fundamental_domain`] PET_TRANSFER) THEN
      ASM_REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                      LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`0`; `\z:complex. Cx(&1)`] PETERSSON_SELF_EQ_0_GEN) THEN
    ASM_REWRITE_TAC[PETERSSON_PRODUCT_PET; HOLOMORPHIC_ON_CONST] THEN
    DISCH_THEN(MP_TAC o SPEC `ii`) THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01; CX_INJ] THEN
    REAL_ARITH_TAC) in
  let LI_INDEX_CONJ = prove
   (`!G H beta.
          (G subgroup_of modular_group /\
           FINITE (group_cosets modular_group G)) /\
               (H subgroup_of modular_group /\
                FINITE (group_cosets modular_group H)) /\
                    &0 < ring_matrix_det integer_ring beta /\
          (!x. x IN H
           ==> ?y. y IN G /\
               ring_matrix_mul integer_ring x beta =
                   ring_matrix_mul integer_ring beta y) /\
          (!y. y IN G
           ==> ?x. x IN H /\
               ring_matrix_mul integer_ring x beta =
                   ring_matrix_mul integer_ring beta y)
          ==> CARD(group_cosets modular_group G) =
              CARD(group_cosets modular_group H)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(!C. C IN group_cosets modular_group G
           ==> &0 <
               ring_matrix_det integer_ring
                   (ring_matrix_mul integer_ring beta (sl2z_coset_rep G C))) /\
      (!C. C IN group_cosets modular_group H
       ==> &0 < ring_matrix_det integer_ring (sl2z_coset_rep H C)) /\
      FINITE(group_cosets modular_group G) /\
          FINITE(group_cosets modular_group H)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[INTEGER_MATRIX_DET_MUL] THEN
        ASM_MESON_TAC[SL2Z_COSET_REP; SL2Z_DET_POS; INT_LT_MUL];
        ASM_MESON_TAC[SL2Z_COSET_REP; SL2Z_DET_POS];
        ASM_MESON_TAC[];
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `vsum (group_cosets modular_group G)
       (\C. integral
        (IMAGE
         (fractional_linear
          (ring_matrix_mul integer_ring beta (sl2z_coset_rep G C)))
              modular_fundamental_domain)
                     (\z. Cx(&1) / Cx(Im z pow 2))) =
      vsum (group_cosets modular_group G)
          (\C. integral modular_fundamental_domain
           (\z. Cx(&1) / Cx(Im z pow 2))) /\
      vsum (group_cosets modular_group H)
       (\C. integral
        (IMAGE (fractional_linear (sl2z_coset_rep H C))
         modular_fundamental_domain)
                     (\z. Cx(&1) / Cx(Im z pow 2))) =
      vsum (group_cosets modular_group H)
          (\C. integral modular_fundamental_domain
           (\z. Cx(&1) / Cx(Im z pow 2)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `C:mat2->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[LI_VOL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `H:mat2->bool`; `beta:mat2`;
                   `\z:complex. Cx(&1)`] LI_TILE_CONJ) THEN
    ASM_SIMP_TAC[LI_VOL; VSUM_CONST] THEN
    REWRITE_TAC[VECTOR_MUL_RCANCEL; COMPLEX_VEC_0; LI_VOL; REAL_OF_NUM_EQ]) in
  let LI_SUB_FUNDFAM = prove
   (`!G H.
    (G subgroup_of modular_group /\ FINITE (group_cosets modular_group G)) /\
        (H subgroup_of modular_group /\ FINITE (group_cosets modular_group H))
            /\ H SUBSET G
           ==> fundfam 2 H
                ({x | x IN group_cosets modular_group H /\
                  sl2z_coset_rep H x IN G} CROSS
                 group_cosets modular_group G)
                (\p. IMAGE
                 (fractional_linear
                  (ring_matrix_mul integer_ring (sl2z_coset_rep H (FST p))
                                              (sl2z_coset_rep G (SND p))))
                                                  modular_fundamental_domain)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(G:mat2->bool) SUBSET group_carrier modular_group /\
         (H:mat2->bool) SUBSET group_carrier modular_group /\
      (!a b. a IN G /\ b IN G ==> ring_matrix_mul integer_ring a b IN G) /\
      (!a. a IN G ==> mat2_adj a IN G) /\
      (!a b. a IN H /\ b IN H ==> ring_matrix_mul integer_ring a b IN H) /\
      (!a. a IN H ==> mat2_adj a IN H)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `G subgroup_of modular_group` THEN
      UNDISCH_TAC `H subgroup_of modular_group` THEN
      SIMP_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!a b. a IN group_carrier modular_group /\
       b IN group_carrier modular_group
           ==> ring_matrix_mul integer_ring a b IN group_carrier modular_group)
               /\
      (!a b. a IN group_carrier modular_group /\
       b IN group_carrier modular_group
             ==> ring_matrix_mul integer_ring (mat2_adj a)
                 (ring_matrix_mul integer_ring a b) = b)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [MP_TAC(ISPECL [`modular_group`; `a:mat2`; `b:mat2`] GROUP_MUL) THEN
        ASM_REWRITE_TAC[SL2Z_GROUP];
        REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
        MP_TAC(ISPECL [`modular_group`; `a:mat2`] GROUP_MUL_LINV) THEN
        MP_TAC(ISPECL [`modular_group`; `b:mat2`] GROUP_MUL_LID) THEN
        ASM_SIMP_TAC[SL2Z_GROUP] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`H:mat2->bool`;
      `{x | x IN group_cosets modular_group H /\ sl2z_coset_rep H x IN G} CROSS
          group_cosets modular_group G`;
      `\p:(mat2->bool)#(mat2->bool).
          ring_matrix_mul integer_ring (sl2z_coset_rep H (FST p))
              (sl2z_coset_rep G (SND p))`]
     LI_FUNDFAM_COSETS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_RESTRICT] THEN
    REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                PAIR_EQ] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:mat2->bool`; `D:mat2->bool`] THEN STRIP_TAC THEN
      ASM_MESON_TAC[SL2Z_COSET_REP];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `h:mat2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:mat2->bool`; `h:mat2`] SL2Z_COSET_REP_COSET) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `D = right_coset modular_group G h` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `g1:mat2` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(g1:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`H:mat2->bool`; `g1:mat2`] SL2Z_COSET_REP_COSET) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `x = right_coset modular_group H g1` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `g:mat2` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`g:mat2`; `x:mat2->bool`; `D:mat2->bool`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[IN_GROUP_COSETS];
        SUBGOAL_THEN `sl2z_coset_rep H x =
            ring_matrix_mul integer_ring (mat2_adj g) g1`
        SUBST1_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
          ASM SET_TAC[]];
        ASM_MESON_TAC[IN_GROUP_COSETS];
        REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g1:mat2`; `g2:mat2`; `x1:mat2->bool`; `D1:mat2->bool`;
                         `x2:mat2->bool`; `D2:mat2->bool`] THEN
    MAP_EVERY ABBREV_TAC
     [`R1 = sl2z_coset_rep H x1`; `R2 = sl2z_coset_rep H x2`;
      `S1 = sl2z_coset_rep G D1`; `S2 = sl2z_coset_rep G D2`] THEN
    STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[INTEGER_MATRIX_MUL_ASSOC]) THEN
    SUBGOAL_THEN
     `!a. a IN group_carrier modular_group
         ==> ring_matrix_det integer_ring a = &1 /\
             ~(ring_matrix_det integer_ring a = &0)`
    ASSUME_TAC THENL
     [GEN_TAC THEN SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN
      INT_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`H:mat2->bool`; `x1:mat2->bool`] SL2Z_COSET_REP) THEN
    MP_TAC(ISPECL [`H:mat2->bool`; `x2:mat2->bool`] SL2Z_COSET_REP) THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `D1:mat2->bool`] SL2Z_COSET_REP) THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `D2:mat2->bool`] SL2Z_COSET_REP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring g1 (R1:mat2) IN G /\
         ring_matrix_mul integer_ring g2 (R2:mat2) IN G /\
      ring_matrix_mul integer_ring g1 R1 IN group_carrier modular_group /\
          ring_matrix_mul integer_ring g2 R2 IN group_carrier modular_group`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(D1:mat2->bool) = D2` ASSUME_TAC THENL
     [ONCE_ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SL2Z_COSET_EQ] THEN
      SUBGOAL_THEN `ring_matrix_mul integer_ring S1 (mat2_adj S2) =
                    ring_matrix_mul integer_ring
                        (mat2_adj (ring_matrix_mul integer_ring g1 (R1:mat2)))
                            (ring_matrix_mul integer_ring g2 (R2:mat2))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC MAT2_COSET_SHIFT THEN ASM_SMT_TAC[]; ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `S1:mat2 = S2` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_mul integer_ring (g1:mat2) R1 =
        ring_matrix_mul integer_ring g2 (R2:mat2)` ASSUME_TAC THENL
     [MP_TAC(ISPECL
             [`S2:mat2`; `ring_matrix_mul integer_ring (g1:mat2) (R1:mat2)`;
              `ring_matrix_mul integer_ring (g2:mat2) (R2:mat2)`]
        MAT2_MUL_RCANCEL_EQ) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SL2Z_COSET_EQ] THEN
    SUBGOAL_THEN `ring_matrix_mul integer_ring R1 (mat2_adj R2) =
        ring_matrix_mul integer_ring (mat2_adj g1) g2`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MAT2_COSET_SHIFT THEN ASM_SMT_TAC[SUBSET];
      ASM_SMT_TAC[]]) in
  let LI_TILE_SUB = prove
   (`!G H (h:complex->complex).
          (G subgroup_of modular_group /\
           FINITE (group_cosets modular_group G)) /\
               (H subgroup_of modular_group /\
                FINITE (group_cosets modular_group H)) /\ H SUBSET G /\
          (!A z. A IN G /\ z IN upper_halfplane
           ==> h(fractional_linear A z) = h z) /\
          (!A. &0 < ring_matrix_det integer_ring A
               ==> (\z. h z / Cx(Im z pow 2)) absolutely_integrable_on
                   IMAGE (fractional_linear A) modular_fundamental_domain)
          ==> vsum (group_cosets modular_group H)
               (\C. integral
                (IMAGE (fractional_linear (sl2z_coset_rep H C))
                 modular_fundamental_domain)
                             (\z. h z / Cx(Im z pow 2))) =
              Cx(&(CARD
                   {x | x IN group_cosets modular_group H /\
                    sl2z_coset_rep H x IN G})) *
              vsum (group_cosets modular_group G)
               (\D. integral
                (IMAGE (fractional_linear (sl2z_coset_rep G D))
                 modular_fundamental_domain)
                             (\z. h z / Cx(Im z pow 2)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `H:mat2->bool`] LI_SUB_FUNDFAM) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `X =
        {x | x IN group_cosets modular_group H /\ sl2z_coset_rep H x IN G}`
        THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `!x. x IN X
        <=> x IN group_cosets modular_group H /\ sl2z_coset_rep H x IN G`
    ASSUME_TAC THENL [EXPAND_TAC "X" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC]
        THEN
    SUBGOAL_THEN `(G:mat2->bool) SUBSET group_carrier modular_group /\
        (H:mat2->bool) SUBSET group_carrier modular_group /\
                  (!A. A IN H ==> mat2_adj A IN H) /\
                      FINITE (group_cosets modular_group G) /\
                  FINITE (group_cosets modular_group H)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `G subgroup_of modular_group /\
      FINITE (group_cosets modular_group G)` THEN
      UNDISCH_TAC `H subgroup_of modular_group /\
          FINITE (group_cosets modular_group H)` THEN
      SIMP_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE (X:(mat2->bool)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "X" THEN ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!A z. A IN H /\ z IN upper_halfplane
       ==> (h:complex->complex)(fractional_linear A z) = h z) /\
      (!C. C IN group_cosets modular_group H
       ==> &0 < ring_matrix_det integer_ring (sl2z_coset_rep H C)) /\
      (!C. C IN group_cosets modular_group G
       ==> &0 < ring_matrix_det integer_ring (sl2z_coset_rep G C)) /\
      (!x D. x IN X /\ D IN group_cosets modular_group G
             ==> &0 <
                 ring_matrix_det integer_ring
                     (ring_matrix_mul integer_ring (sl2z_coset_rep H x)
                                         (sl2z_coset_rep G D)))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[SUBSET];
        ASM_SMT_TAC[SL2Z_COSET_REP; SL2Z_DET_POS];
        ASM_SMT_TAC[SL2Z_COSET_REP; SL2Z_DET_POS];
        REPEAT STRIP_TAC THEN REWRITE_TAC[INTEGER_MATRIX_DET_MUL] THEN
        MATCH_MP_TAC INT_LT_MUL THEN
        ASM_SMT_TAC[SL2Z_COSET_REP; SL2Z_DET_POS]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum ((X:(mat2->bool)->bool) CROSS group_cosets modular_group G)
        (\p. integral
         (IMAGE
          (fractional_linear
           (ring_matrix_mul integer_ring (sl2z_coset_rep H (FST p))
                                                (sl2z_coset_rep G (SND p))))
                             modular_fundamental_domain)
                      (\z. h z / Cx(Im z pow 2)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`H:mat2->bool`; `2`; `(X:(mat2->bool)->bool) CROSS
          group_cosets modular_group G`;
        `\p. IMAGE
            (fractional_linear
             (ring_matrix_mul integer_ring (sl2z_coset_rep H (FST p))
                                      (sl2z_coset_rep G (SND p))))
                                          modular_fundamental_domain`;
        `group_cosets modular_group H`; `\C. IMAGE
            (fractional_linear (sl2z_coset_rep H C))
                modular_fundamental_domain`;
        `h:complex->complex`] FAMILY_TILING) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
      ASM_SIMP_TAC[LI_ARITH_INFINITE; LI_ARITH_FUNDFAM; ARITH_EQ];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum ((X:(mat2->bool)->bool) CROSS group_cosets modular_group G)
        (\p. integral
         (IMAGE (fractional_linear (sl2z_coset_rep G (SND p)))
          modular_fundamental_domain)
                      (\z. h z / Cx(Im z pow 2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`x:mat2->bool`; `D:mat2->bool`] THEN STRIP_TAC THEN
      REWRITE_TAC[FST; SND] THEN
      SUBGOAL_THEN `sl2z_coset_rep H x IN group_carrier modular_group /\
          sl2z_coset_rep H x IN G /\
                    sl2z_coset_rep G D IN
                        group_carrier modular_group` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[SL2Z_COSET_REP]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM IMAGE_MOEBIUS_MUL; SL2Z_DET_POS;
                   MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
      MP_TAC(ISPECL [`sl2z_coset_rep H x`; `h:complex->complex`;
                     `h:complex->complex`;
                     `IMAGE (fractional_linear (sl2z_coset_rep G D))
                         modular_fundamental_domain`] PET_TRANSFER)
                         THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_SIMP_TAC[SL2Z_DET_POS] THEN REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC LEBESGUE_MEASURABLE_MOEBIUS_IMAGE THEN
          ASM_SIMP_TAC[SL2Z_DET_POS;
                       MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                       LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN] THEN
                       NO_TAC) THEN
      ASM_SMT_TAC[MOEBIUS_SL2Z_IMAGE_UHP;
                  MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum (X:(mat2->bool)->bool)
        (\x. vsum (group_cosets modular_group G)
               (\D. integral
                (IMAGE (fractional_linear (sl2z_coset_rep G D))
                 modular_fundamental_domain)
                             (\z. h z / Cx(Im z pow 2))))` THEN
    CONJ_TAC THENL
     [SIMP_TAC[VSUM_VSUM_PRODUCT; ASSUME `FINITE (X:(mat2->bool)->bool)`;
               ASSUME `FINITE (group_cosets modular_group G)`] THEN
      REWRITE_TAC[GSYM CROSS] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
      ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL]]) in
  let LI_INDEX_SUB = prove
   (`!G H.
    (G subgroup_of modular_group /\ FINITE (group_cosets modular_group G)) /\
        (H subgroup_of modular_group /\ FINITE (group_cosets modular_group H))
            /\ H SUBSET G
           ==> CARD(group_cosets modular_group H) =
               CARD
                   {x | x IN group_cosets modular_group H /\
                    sl2z_coset_rep H x IN G} *
               CARD(group_cosets modular_group G)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(!C. C IN group_cosets modular_group G
       ==> &0 < ring_matrix_det integer_ring (sl2z_coset_rep G C)) /\
      (!C. C IN group_cosets modular_group H
       ==> &0 < ring_matrix_det integer_ring (sl2z_coset_rep H C)) /\
      FINITE(group_cosets modular_group G) /\
          FINITE(group_cosets modular_group H)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[SL2Z_COSET_REP; SL2Z_DET_POS];
        ASM_MESON_TAC[SL2Z_COSET_REP; SL2Z_DET_POS];
        ASM_MESON_TAC[];
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `vsum (group_cosets modular_group G)
       (\C. integral
        (IMAGE (fractional_linear (sl2z_coset_rep G C))
         modular_fundamental_domain)
                     (\z. Cx(&1) / Cx(Im z pow 2))) =
      vsum (group_cosets modular_group G)
          (\C. integral modular_fundamental_domain
           (\z. Cx(&1) / Cx(Im z pow 2))) /\
      vsum (group_cosets modular_group H)
       (\C. integral
        (IMAGE (fractional_linear (sl2z_coset_rep H C))
         modular_fundamental_domain)
                     (\z. Cx(&1) / Cx(Im z pow 2))) =
      vsum (group_cosets modular_group H)
          (\C. integral modular_fundamental_domain
           (\z. Cx(&1) / Cx(Im z pow 2)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `C:mat2->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[LI_VOL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `H:mat2->bool`; `\z:complex. Cx(&1)`]
      LI_TILE_SUB) THEN
    ASM_SIMP_TAC[LI_VOL; VSUM_CONST] THEN
    REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL; REAL_OF_NUM_MUL]
        THEN
    REWRITE_TAC[COMPLEX_EQ_MUL_RCANCEL; LI_VOL; CX_INJ; REAL_OF_NUM_EQ]) in
  let LI_PETON_SUB = prove
   (`!G H k f g.
          (G subgroup_of modular_group /\
           FINITE (group_cosets modular_group G)) /\
               (H subgroup_of modular_group /\
                FINITE (group_cosets modular_group H)) /\ H SUBSET G /\
          cusp_form k G f /\ cusp_form k G g
          ==> petersson_on H k f g =
              Cx(&(CARD
                   {x | x IN group_cosets modular_group H /\
                    sl2z_coset_rep H x IN G})) *
              petersson_on G k f g`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `cusp_form k H (f:complex->complex) /\
                  cusp_form k H (g:complex->complex)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LI_CUSP_SUB]; ALL_TAC] THEN
    MP_TAC(ISPECL
           [`H:mat2->bool`; `H:mat2->bool`;
            `(ring_matrix_1 integer_ring:mat2)`; `k:num`;
                   `f:complex->complex`; `g:complex->complex`] LI_PETON_BETA)
                       THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_LID; MAT2_DET_ID; INT_LT_01;
                    int_of_num_th;
                    COMPLEX_POW_ONE; COMPLEX_INV_1; COMPLEX_MUL_LID;
                    GSYM petersson_on] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MP_TAC(ISPECL
           [`G:mat2->bool`; `G:mat2->bool`;
            `(ring_matrix_1 integer_ring:mat2)`; `k:num`;
                   `f:complex->complex`; `g:complex->complex`] LI_PETON_BETA)
                       THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_LID; MAT2_DET_ID; INT_LT_01;
                    int_of_num_th;
                    COMPLEX_POW_ONE; COMPLEX_INV_1; COMPLEX_MUL_LID;
                    GSYM petersson_on] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MATCH_MP_TAC LI_TILE_SUB THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(G:mat2->bool) SUBSET
        group_carrier modular_group` ASSUME_TAC THENL
     [UNDISCH_TAC `G subgroup_of modular_group /\
      FINITE (group_cosets modular_group G)` THEN
      SIMP_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[LI_PET_INV]; ALL_TAC] THEN
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:num`; `f:complex->complex`; `g:complex->complex`;
                   `A:mat2`] LI_PET_IMG) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PET_CUSP_INTEGRABLE_FDOM_ARITHMETIC
         THEN
      EXISTS_TAC `G:mat2->bool` THEN ASM_SIMP_TAC[];
      SIMP_TAC[]]) in
  let LI_PETON_GN_LAM0 = prove
   (`!M l k g.
          ~(M = 0) /\ ~(l = 0) /\ l divides M /\
              cusp_form k (congruence_subgroup_1 M) g
          ==> petersson_on (principal_congruence_subgroup M) k g g =
              petersson_on
                  {A | A IN congruence_subgroup_1 M /\
                   &(M DIV l) divides A$1$2 /\
                                &(M * l) divides A$2$1} k g g`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `L0 =
        {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                          &(M * l) divides A$2$1}` THEN
    SUBGOAL_THEN
     `(L0 subgroup_of modular_group /\ FINITE (group_cosets modular_group L0))
         /\
         ((principal_congruence_subgroup M) subgroup_of modular_group /\
          FINITE
              (group_cosets modular_group (principal_congruence_subgroup M)))
                  /\
      ((congruence_subgroup_1 M) subgroup_of modular_group /\
       FINITE (group_cosets modular_group (congruence_subgroup_1 M))) /\
           L0 SUBSET congruence_subgroup_1 M /\
      principal_congruence_subgroup M SUBSET congruence_subgroup_1 M`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [EXPAND_TAC "L0" THEN ASM_SIMP_TAC[LI_LAM0_ARITH];
        EXPAND_TAC "L0" THEN ASM_SIMP_TAC[LI_LAM0_ARITH];
        ASM_SIMP_TAC[LI_GAMMAN_ARITH];
        ASM_SIMP_TAC[LI_GAMMAN_ARITH];
        ASM_SIMP_TAC[GAMMA1_SL2Z_ARITHMETIC];
        ASM_SIMP_TAC[GAMMA1_SL2Z_ARITHMETIC];
        EXPAND_TAC "L0" THEN SET_TAC[];
        REWRITE_TAC[GAMMAN_SUBSET_GAMMA1]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`congruence_subgroup_1 M`; `principal_congruence_subgroup M`;
            `k:num`; `g:complex->complex`;
                   `g:complex->complex`] LI_PETON_SUB) THEN
    MP_TAC(ISPECL
           [`congruence_subgroup_1 M`; `L0:mat2->bool`; `k:num`;
            `g:complex->complex`;
                   `g:complex->complex`] LI_PETON_SUB) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
    `~(CARD(group_cosets modular_group (congruence_subgroup_1 M)) = 0)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
      `FINITE(group_cosets modular_group (congruence_subgroup_1 M))` ASSUME_TAC
      THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `right_coset modular_group (congruence_subgroup_1 M)
          (ring_matrix_1 integer_ring)` THEN
      REWRITE_TAC[IN_GROUP_COSETS] THEN
      EXISTS_TAC `(ring_matrix_1 integer_ring:mat2)` THEN
      REWRITE_TAC[] THEN MP_TAC(ISPEC `modular_group` GROUP_ID) THEN
      REWRITE_TAC[SL2Z_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <
        ring_matrix_det integer_ring (ring_mat2 (&l) (&0) (&0) (&1):mat2)`
        ASSUME_TAC THENL
     [REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_LZERO;
                  INT_SUB_RZERO;
                  INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `l:num`] LI_DELTA_CONJ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
           [`congruence_subgroup_1 M`; `principal_congruence_subgroup M`]
           LI_INDEX_SUB) THEN
    MP_TAC(ISPECL [`congruence_subgroup_1 M`; `L0:mat2->bool`] LI_INDEX_SUB)
    THEN
    MP_TAC(ISPECL
           [`L0:mat2->bool`; `principal_congruence_subgroup M`;
            `(ring_mat2 (&l) (&0) (&0) (&1):mat2)`]
      LI_INDEX_CONJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[EQ_MULT_RCANCEL] THEN MESON_TAC[]) in
  let LI_CUSP_TSLASH = prove
   (`!M l k u (g:complex->complex).
          ~(l = 0) /\ l divides M /\
          cusp_form k
              {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                           &(M * l) divides A$2$1} g
          ==> cusp_form k
              {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                               &(M * l) divides A$2$1}
                        (modular_slash (&k) (ring_mat2 (&l) u (&0) (&l):mat2)
                         g)`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `L0 =
        {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                          &(M * l) divides A$2$1}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 <
        ring_matrix_det integer_ring (ring_mat2 (&l) u (&0) (&l):mat2)`
        ASSUME_TAC
        THENL
     [REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RZERO; INT_SUB_RZERO] THEN
      MATCH_MP_TAC INT_LT_MUL THEN REWRITE_TAC[INT_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(L0:mat2->bool) SUBSET
        group_carrier modular_group` ASSUME_TAC THENL
     [MP_TAC(SPECL [`M:num`; `l:num`] LI_LAM0_SUBGROUP) THEN
      ASM_SIMP_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP];
      ALL_TAC] THEN
    MP_TAC(ASSUME `cusp_form k L0 (g:complex->complex)`) THEN
    REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[HOLOMORPHIC_ON_SLASH];
      MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`M:num`; `l:num`; `u:int`; `A:mat2`] LI_TCONJ2) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `A':mat2` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (A:mat2) /\
          &0 < ring_matrix_det integer_ring (A':mat2)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET; SL2Z_DET_POS]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM SLASH_MUL] THEN
      SUBGOAL_THEN `ring_matrix_mul integer_ring
          (ring_mat2 (&l) u (&0) (&l):mat2) A
          =
                    ring_matrix_mul integer_ring A'
                        (ring_mat2 (&l) u (&0) (&l):mat2)` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[SLASH_MUL] THEN ONCE_REWRITE_TAC[MODULAR_SLASH_NUM] THEN
      ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; COMPLEX_MUL_LID];
      MATCH_MP_TAC SLASH_VANISHING_AT_CUSPS THEN
      EXISTS_TAC `L0:mat2->bool` THEN ASM_REWRITE_TAC[]]) in
  let LI_PETON_CONG = prove
   (`!G k (f:complex->complex) g f' g'.
          (!z. z IN upper_halfplane ==> f z = f' z /\ g z = g' z)
          ==> petersson_on G k f g = petersson_on G k f' g'`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[petersson_on] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `C:mat2->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC LI_PETERSSON_CONG THEN
    SUBGOAL_THEN `sl2z_coset_rep G C IN
        group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[SL2Z_COSET_REP]; ALL_TAC] THEN
    REWRITE_TAC[MODULAR_SLASH_NUM] THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS]) in
  let LI_PAIR_TT = prove
   (`!M l k u v (g:complex->complex).
          ~(M = 0) /\ ~(l = 0) /\ l divides M /\
          cusp_form k
              {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                           &(M * l) divides A$2$1} g
          ==> petersson_on
              {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                                &(M * l) divides A$2$1} k
                (modular_slash (&k) (ring_mat2 (&l) (u + v) (&0) (&l):mat2) g)
                (modular_slash (&k) (ring_mat2 (&l) v (&0) (&l):mat2) g) =
              inv(Cx(&l) pow k) *
              petersson_on
                  {A | A IN congruence_subgroup_1 M /\
                   &(M DIV l) divides A$1$2 /\
                                &(M * l) divides A$2$1} k
                (modular_slash (&k) (ring_mat2 (&l) u (&0) (&l):mat2) g) g`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `L0 =
        {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                          &(M * l) divides A$2$1}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(Cx(&l) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `L0 subgroup_of modular_group /\
        FINITE (group_cosets modular_group L0)` ASSUME_TAC THENL
     [EXPAND_TAC "L0" THEN ASM_SIMP_TAC[LI_LAM0_ARITH]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. cusp_form k L0
         (modular_slash (&k) (ring_mat2 (&l) w (&0) (&l):mat2) g) /\
          cusp_form k L0
              (modular_slash (&k) (ring_mat2 (&l) v (&0) (&l):mat2)
               (modular_slash (&k) (ring_mat2 (&l) w (&0) (&l):mat2) g)) /\
          &0 < ring_matrix_det integer_ring (ring_mat2 (&l) w (&0) (&l):mat2)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(SPECL [`M:num`; `l:num`; `k:num`; `w:int`; `g:complex->complex`]
        LI_CUSP_TSLASH) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`M:num`; `l:num`; `k:num`; `v:int`;
                      `modular_slash (&k) (ring_mat2 (&l) w (&0) (&l):mat2) g`]
                      LI_CUSP_TSLASH) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RZERO; INT_SUB_RZERO] THEN
        MATCH_MP_TAC INT_LT_MUL THEN REWRITE_TAC[INT_OF_NUM_LT] THEN
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> modular_slash (&k) (ring_mat2 (&l) (u + v) (&0) (&l):mat2) g z =
              Cx(&l) pow k *
              modular_slash (&k) (ring_mat2 (&l) v (&0) (&l):mat2)
                  (modular_slash (&k) (ring_mat2 (&l) u (&0) (&l):mat2) g) z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      REWRITE_TAC[SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
                  int_of_num_th] THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
      SUBGOAL_THEN
       `(Cx(&l) * ((Cx(&l) * z + Cx(real_of_int v)) / Cx(&l)) +
         Cx(real_of_int u)) / Cx(&l) =
        (Cx(&l) * z + Cx(real_of_int(u + v))) / Cx(&l)`
      SUBST1_TAC THENL
       [REWRITE_TAC[int_add_th; CX_ADD] THEN
        UNDISCH_TAC `~(Cx(&l) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
        ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_RINV; COMPLEX_POW_EQ_0;
                   COMPLEX_MUL_LID];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `petersson_on L0 k
        (\z. Cx(&l) pow k *
             modular_slash (&k) (ring_mat2 (&l) v (&0) (&l):mat2)
                 (modular_slash (&k) (ring_mat2 (&l) u (&0) (&l):mat2) g) z)
        (modular_slash (&k) (ring_mat2 (&l) v (&0) (&l):mat2) g)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC LI_PETON_CONG THEN ASM_SIMP_TAC[]; ALL_TAC]
        THEN
    MP_TAC(ISPECL
     [`L0:mat2->bool`; `k:num`; `modular_slash (&k)
      (ring_mat2 (&l) v (&0) (&l):mat2) g`;
      `modular_slash (&k) (ring_mat2 (&l) v (&0) (&l):mat2)
          (modular_slash (&k) (ring_mat2 (&l) u (&0) (&l):mat2) g)`;
      `modular_slash (&k) (ring_mat2 (&l) v (&0) (&l):mat2) g`; `Cx(&l) pow k`]
     PETERSSON_ON_ADD_SMUL_CNJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(ISPECL
           [`L0:mat2->bool`; `L0:mat2->bool`;
            `(ring_mat2 (&l) v (&0) (&l):mat2)`;
                   `k:num`; `modular_slash (&k)
                       (ring_mat2 (&l) u (&0) (&l):mat2)
                       g`;
                   `g:complex->complex`] LI_PETON_CONJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `A:mat2` THEN
      DISCH_TAC THENL
       [MP_TAC(SPECL [`M:num`; `l:num`; `v:int`; `A:mat2`] LI_TCONJ);
        MP_TAC(SPECL [`M:num`; `l:num`; `v:int`; `A:mat2`] LI_TCONJ2)] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RZERO; INT_SUB_RZERO;
                int_mul_th;
                int_of_num_th; CX_MUL; COMPLEX_POW_MUL; COMPLEX_INV_MUL] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_RINV; COMPLEX_POW_EQ_0;
                 COMPLEX_MUL_LID]) in
  let LI_PET_DELTA = prove
   (`!M l k (g:complex->complex).
          ~(M = 0) /\ ~(l = 0) /\ l divides M /\
              cusp_form k (congruence_subgroup_1 M) g
          ==> petersson_on
              {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                                &(M * l) divides A$2$1} k
                (modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&1):mat2) g)
                (modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&1):mat2) g) =
              inv(Cx(&l) pow k) *
                  petersson_on (principal_congruence_subgroup M) k g g`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`{A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
            &(M * l) divides A$2$1}`; `principal_congruence_subgroup M`;
      `(ring_mat2 (&l) (&0) (&0) (&1):mat2)`; `k:num`; `g:complex->complex`;
      `g:complex->complex`] LI_PETON_CONJ) THEN
    ASM_SIMP_TAC[LI_LAM0_ARITH; LI_GAMMAN_ARITH; LI_DELTA_CONJ] THEN
    SUBGOAL_THEN `&0 <
        ring_matrix_det integer_ring (ring_mat2 (&l) (&0) (&0) (&1):mat2) /\
                  cusp_form k (principal_congruence_subgroup M)
                      (g:complex->complex)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_LZERO;
                    INT_SUB_RZERO;
                    INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
        ASM_MESON_TAC[LI_CUSP_SUB; GAMMAN_SUBSET_GAMMA1]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_LZERO;
                INT_SUB_RZERO;
                int_of_num_th]) in
  let LI_VPRIME = prove
   (`!M k (chi:num->complex) (g:complex->complex) l (a:complex).
          ~(M = 0) /\ dirichlet_character M chi /\ 1 <= k /\
          cusp_form k (congruence_subgroup_1 M) g /\ prime l /\ l divides M /\
          (!n. qcoefficient (&1) g (l * n) = a * qcoefficient (&1) g n)
          ==> !z. z IN upper_halfplane
                  ==> vsum {u | u < l}
                        (\u. modular_slash (&k)
                         (ring_mat2 (&l) (&u) (&0) (&l):mat2)
                         g z) =
                      (Cx(&l) * inv(Cx(&l) pow k) * a) *
                      modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&1):mat2) g
                          z`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP LI_SUMSHIFT) THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(Cx(&l) = Cx(&0))` ASSUME_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0];
      ALL_TAC] THEN
    REWRITE_TAC[SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
                int_of_num_th] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
                COMPLEX_DIV_1] THEN
    SUBGOAL_THEN `!u. (Cx(&l) * z + Cx(&u)) / Cx(&l) = z + Cx(&u) / Cx(&l)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN UNDISCH_TAC `~(Cx(&l) = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_INV_1; COMPLEX_MUL_LID] THEN
    CONV_TAC COMPLEX_RING) in
  let LI_PHI0 = prove
   (`!M l k (g:complex->complex).
          ~(M = 0) /\ ~(l = 0) /\ l divides M /\
          cusp_form k
              {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                           &(M * l) divides A$2$1} g
          ==> petersson_on
              {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                                &(M * l) divides A$2$1} k
                (modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&l):mat2) g) g =
              inv(Cx(&l) pow k) *
              petersson_on
                  {A | A IN congruence_subgroup_1 M /\
                   &(M DIV l) divides A$1$2 /\
                                &(M * l) divides A$2$1} k g g`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `L0 =
        {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                          &(M * l) divides A$2$1}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(Cx(&l) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `L0 subgroup_of modular_group /\
        FINITE (group_cosets modular_group L0)` ASSUME_TAC THENL
     [EXPAND_TAC "L0" THEN ASM_SIMP_TAC[LI_LAM0_ARITH]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `petersson_on L0 k (\z. inv(Cx(&l) pow k) * g z) g` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LI_PETON_CONG THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
                  int_of_num_th] THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID] THEN
      SUBGOAL_THEN `(Cx(&l) * z) / Cx(&l) = z` SUBST1_TAC THENL
       [UNDISCH_TAC `~(Cx(&l) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
        REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L0:mat2->bool`; `k:num`; `g:complex->complex`;
                   `g:complex->complex`; `g:complex->complex`;
                   `inv(Cx(&l) pow k)`] PETERSSON_ON_ADD_SMUL_CNJ) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]) in
  let LI_PETON_VSUM_LEFT = prove
   (`!G k (f:A->complex->complex) s h.
          (G subgroup_of modular_group /\
           FINITE (group_cosets modular_group G)) /\ FINITE s /\
          (!i. i IN s ==> cusp_form k G (f i)) /\ cusp_form k G h
          ==> petersson_on G k (\z. vsum s (\i. f i z)) h =
              vsum s (\i. petersson_on G k (f i) h)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `!i. i IN s ==> cusp_form k G ((f:A->complex->complex) i)` THEN
    UNDISCH_TAC `FINITE (s:A->bool)` THEN
    SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0] THEN
      TRANS_TAC EQ_TRANS `petersson_on G k (\z. Cx(&0) * h z) h` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC LI_PETON_CONG THEN REWRITE_TAC[COMPLEX_MUL_LZERO];
        MP_TAC(ISPECL [`G:mat2->bool`; `k:num`; `h:complex->complex`;
                       `h:complex->complex`; `h:complex->complex`; `Cx(&0)`]
          PETERSSON_ON_ADD_SMUL_CNJ) THEN
        ASM_SIMP_TAC[COMPLEX_MUL_LZERO]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `t:A->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[VSUM_CLAUSES] THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `k:num`; `h:complex->complex`;
                   `(f:A->complex->complex) x`;
                   `\z. vsum t (\i. (f:A->complex->complex) i z)`; `Cx(&0)`]
      PETERSSON_ON_ADD_SMUL_CNJ) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:num`; `G:mat2->bool`; `f:A->complex->complex`;
                     `\j:A. Cx(&1)`; `t:A->bool`] CUSP_FORM_VSUM) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID; ETA_AX];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[]) in
  let LI_PETON_VSUM_RIGHT = prove
   (`!G k (f:A->complex->complex) s h.
          (G subgroup_of modular_group /\
           FINITE (group_cosets modular_group G)) /\ FINITE s /\
          (!i. i IN s ==> cusp_form k G (f i)) /\ cusp_form k G h
          ==> petersson_on G k h (\z. vsum s (\i. f i z)) =
              vsum s (\i. petersson_on G k h (f i))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `cusp_form k G (\z. vsum s (\i. (f:A->complex->complex) i z))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:num`; `G:mat2->bool`; `f:A->complex->complex`;
                     `\j:A. Cx(&1)`; `s:A->bool`] CUSP_FORM_VSUM) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID; ETA_AX];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `k:num`;
                   `\z. vsum s (\i. (f:A->complex->complex) i z)`;
                   `h:complex->complex`; `h:complex->complex`; `Cx(&0)`]
      PETERSSON_ON_ADD_SMUL_CNJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[LI_PETON_VSUM_LEFT; CNJ_VSUM] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:mat2->bool`; `k:num`; `(f:A->complex->complex) i`;
                   `h:complex->complex`; `h:complex->complex`; `Cx(&0)`]
      PETERSSON_ON_ADD_SMUL_CNJ) THEN
    ASM_SIMP_TAC[]) in
  let LI_FINAL = prove
   (`!l k (a:complex) P.
          ~(l = 0) /\ 1 <= k /\ ~(P = Cx(&0)) /\
          (Cx(&l) * inv(Cx(&l) pow k) * a) *
          cnj(Cx(&l) * inv(Cx(&l) pow k) * a) * (inv(Cx(&l) pow k) * P) =
          Cx(&l) * inv(Cx(&l) pow k) * (inv(Cx(&l) pow k) * P)
          ==> norm(a) pow 2 = &l pow (k - 1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `c = Cx(&l) * inv(Cx(&l) pow k) * a` THEN
    SUBGOAL_THEN `~(Cx(&l) = Cx(&0)) /\ ~(Cx(&l) pow k = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `c * cnj c = Cx(&l) * inv(Cx(&l) pow k)` MP_TAC THENL
     [UNDISCH_TAC
       `c * cnj c * (inv(Cx(&l) pow k) * P) =
        Cx(&l) * inv(Cx(&l) pow k) * (inv(Cx(&l) pow k) * P)` THEN
      UNDISCH_TAC `~(P = Cx(&0))` THEN
      UNDISCH_TAC `~(Cx(&l) pow k = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_INV; GSYM CX_MUL;
                CX_INJ] THEN
    EXPAND_TAC "c" THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_POW;
                COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    SUBGOAL_THEN `(&l:real) pow k = &l * &l pow (k - 1)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~((&l:real) = &0) /\ ~((&l:real) pow (k - 1) = &0)` MP_TAC
        THENL
     [ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD) in
  let LI_GAM0_SLASH = prove
   (`!M k (chi:num->complex) (g:complex->complex) A d z.
          gamma1_has_nebentypus M k chi g /\ A IN congruence_subgroup_0 M /\
          (A$2$2 == &d) (mod &M) /\ coprime(d,M) /\ z IN upper_halfplane
          ==> modular_slash (&k) A g z = chi d * g z`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [gamma1_has_nebentypus])
        THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`d:num`; `z:complex`]) THEN
    ASM_REWRITE_TAC[diamond] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`M:num`; `&d:int`] GAMMA0D) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM num_coprime]; STRIP_TAC] THEN
    MATCH_MP_TAC SLASH_GAMMA0_CONG THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `cusp_form k (congruence_subgroup_1 M) (g:complex->complex)`
      THEN
      REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; COMPLEX_MUL_LID] THEN
      MESON_TAC[];
      ASM_MESON_TAC[INT_CONG_SYM; INT_CONG_TRANS]]) in
  let LI_LOW_CONJ = prove
   (`!M l c0 A.
          ~(l = 0) /\ l divides M /\
          A IN {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                    &(M * l) divides A$2$1}
          ==>
          (?A'. A' IN
           {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                               &(M * l) divides A$2$1} /\
                    ring_matrix_mul integer_ring A
                        (ring_mat2 (&1) (&0) (&M * c0) (&1):mat2) =
                    ring_matrix_mul integer_ring
                        (ring_mat2 (&1) (&0) (&M * c0) (&1):mat2) A') /\
              (?A'. A' IN
               {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                               &(M * l) divides A$2$1} /\
                    ring_matrix_mul integer_ring A'
                        (ring_mat2 (&1) (&0) (&M * c0) (&1):mat2) =
                    ring_matrix_mul integer_ring
                        (ring_mat2 (&1) (&0) (&M * c0) (&1):mat2) A)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `L = M DIV l` THEN
    SUBGOAL_THEN `(M:num) = L * l` SUBST_ALL_TAC THENL
     [EXPAND_TAC "L" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`A:mat2`,`A:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; IN_ELIM_THM; IN_GAMMA1; RING_MAT2_COMPONENT;
                GSYM INT_OF_NUM_MUL] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(&L * &l) divides (a - d:int)` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`(a:int == &1) (mod (&L * &l))`;
                             `(d:int == &1) (mod (&L * &l))`] THEN
                                 REPEAT(POP_ASSUM(K ALL_TAC)) THEN INTEGER_TAC;
      REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `y:int`)] THEN
    UNDISCH_TAC `(&L * &l) * &l divides (c:int)` THEN
    REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `x:int`) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `(ring_mat2 (a + b * (&L * &l) * c0) b
                    (c + (&L * &l) * c0 * (d - a) -
                     b * ((&L * &l) * c0) * ((&L * &l) * c0))
                    (d - (&L * &l) * c0 * b):mat2)`;
      EXISTS_TAC `(ring_mat2 (a - b * (&L * &l) * c0) b
                    (c + (&L * &l) * c0 * (a - d) -
                     b * ((&L * &l) * c0) * ((&L * &l) * c0))
                    (d + (&L * &l) * c0 * b):mat2)`] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_GAMMA1; RING_MAT2_COMPONENT;
                INTEGER_MATRIX_MUL_MAT2; MAT2_EQ;
                GSYM INT_OF_NUM_MUL] THEN
    REPEAT CONJ_TAC THEN
    FIRST [MAP_EVERY UNDISCH_TAC [`a * d - b * c:int = &1`;
             `a - d:int = (&L * &l) * y`; `c:int = ((&L * &l) * &l) * x`] THEN
           CONV_TAC INT_RING;
           MAP_EVERY UNDISCH_TAC [`a * d - b * c:int = &1`; `&L divides
               (b:int)`;
             `(d:int == &1) (mod (&L * &l))`; `(a:int == &1) (mod (&L * &l))`;
             `&L * &l divides (c:int)`; `a - d:int = (&L * &l) * y`;
             `c:int = ((&L * &l) * &l) * x`] THEN
           REPEAT(POP_ASSUM(K ALL_TAC)) THEN INTEGER_TAC]) in
  let LI_TLOW_FACT = prove
   (`!M l w u c0.
          ~(l = 0) /\ l divides M /\
          &l divides (w - (&1 + w * &(M DIV l) * c0) * u)
          ==> ?gam. gam IN congruence_subgroup_0 M /\
                    gam$2$2 = &1 - &(M DIV l) * c0 * u /\
                    ring_matrix_mul integer_ring
                        (ring_mat2 (&l) w (&0) (&l):mat2)
                             (ring_mat2 (&1) (&0) (&M * c0) (&1):mat2) =
                    ring_matrix_mul integer_ring gam
                        (ring_mat2 (&l) u (&0) (&l):mat2)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `L = M DIV l` THEN
    SUBGOAL_THEN `(M:num) = L * l` SUBST_ALL_TAC THENL
     [EXPAND_TAC "L" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
    UNDISCH_TAC `&l divides (w - (&1 + w * &L * c0) * u:int)` THEN
    REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `b0:int`) THEN
    EXISTS_TAC `(ring_mat2 (&1 + w * &L * c0) b0 ((&L * &l) * c0)
                     (&1 - &L * c0 * u):mat2)` THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT;
                INTEGER_MATRIX_MUL_MAT2; MAT2_EQ; GSYM INT_OF_NUM_MUL] THEN
    REPEAT CONJ_TAC THEN
    FIRST [UNDISCH_TAC `(w:int) - (&1 + w * &L * c0) * u = &l * b0` THEN
           CONV_TAC INT_RING;
           REPEAT(POP_ASSUM(K ALL_TAC)) THEN INTEGER_TAC]) in
  let LI_C0_EXISTS = prove
   (`!M l w d.
          ~(M = 0) /\ prime l /\ l divides M /\ coprime(d,M) /\
          (d == 1) (mod (M DIV l)) /\ ~(l divides w)
          ==> ?c0. &l divides (&w - (&1 + &w * &(M DIV l) * c0) *
                               &((w * d) MOD l)) /\
                   (&1 - &(M DIV l) * c0 * &((w * d) MOD l) == &d) (mod &M)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `L = M DIV l` THEN
    SUBGOAL_THEN `(M:num) = L * l` SUBST_ALL_TAC THENL
     [EXPAND_TAC "L" THEN ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
    SUBGOAL_THEN `~((l:num) divides d)` ASSUME_TAC THENL
     [ASM_MESON_TAC[COPRIME_DIVISORS; COPRIME_REFL; PRIME_1]; ALL_TAC] THEN
    ABBREV_TAC `u = (w * d) MOD l` THEN
    SUBGOAL_THEN `coprime(&u:int,&l)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM num_coprime] THEN EXPAND_TAC "u" THEN
      REWRITE_TAC[COPRIME_LMOD] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_DIVPROD_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&w * &d == &u:int) (mod &l)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`w * d:num`; `w * d:num`; `l:num`] CONG_RMOD) THEN
      ASM_REWRITE_TAC[CONG_REFL; INT_CONG_REFL; num_congruent; GSYM
          INT_OF_NUM_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `?m:int. &d = &1 + &L * m` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(d == 1) (mod L)` THEN
      REWRITE_TAC[num_congruent; int_congruent] THEN
      MESON_TAC[INT_ARITH `x - &1:int = y ==> x = &1 + y`];
      ALL_TAC] THEN
    MP_TAC(SPECL [`&u:int`; `--m:int`; `&l:int`] INT_CONG_SOLVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `c0:int`)] THEN
    EXISTS_TAC `c0:int` THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    MAP_EVERY UNDISCH_TAC
     [`&d:int = &1 + &L * m`; `(&u * c0 == --m:int) (mod &l)`;
      `(&w * &d == &u:int) (mod &l)`] THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THEN
    REPEAT(POP_ASSUM MP_TAC) THEN INTEGER_TAC) in
  let LI_PHI_MUL = prove
   (`!M k (chi:num->complex) l (g:complex->complex) d w.
          ~(M = 0) /\ prime l /\ l divides M /\
          gamma1_has_nebentypus M k chi g /\ coprime(d,M) /\
          (d == 1) (mod (M DIV l)) /\ ~(l divides w)
          ==> petersson_on
              {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                                &(M * l) divides A$2$1} k
                (modular_slash (&k) (ring_mat2 (&l) (&w) (&0) (&l):mat2) g) g =
              chi d *
              petersson_on
                  {A | A IN congruence_subgroup_1 M /\
                   &(M DIV l) divides A$1$2 /\
                                &(M * l) divides A$2$1} k
                (modular_slash (&k)
                 (ring_mat2 (&l) (&((w * d) MOD l)) (&0) (&l):mat2) g) g`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `L0 =
        {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                          &(M * l) divides A$2$1}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `l:num`; `w:num`; `d:num`] LI_C0_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `u = (w * d) MOD l` THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:int` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`M:num`; `l:num`; `&w:int`; `&u:int`; `c0:int`]
      LI_TLOW_FACT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `gam:mat2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `cusp_form k (congruence_subgroup_1 M) (g:complex->complex)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[gamma1_has_nebentypus]; ALL_TAC] THEN
    SUBGOAL_THEN `L0 subgroup_of modular_group /\
        FINITE (group_cosets modular_group L0)` ASSUME_TAC THENL
     [EXPAND_TAC "L0" THEN ASM_SIMP_TAC[LI_LAM0_ARITH]; ALL_TAC] THEN
    SUBGOAL_THEN `cusp_form k L0 (g:complex->complex)` ASSUME_TAC THENL
     [MATCH_MP_TAC LI_CUSP_SUB THEN EXISTS_TAC `congruence_subgroup_1 M` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "L0" THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!v. cusp_form k L0
        (modular_slash (&k) (ring_mat2 (&l) v (&0) (&l):mat2) g)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(SPECL [`M:num`; `l:num`; `k:num`; `v:int`; `g:complex->complex`]
        LI_CUSP_TSLASH) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!v. &0 <
        ring_matrix_det integer_ring (ring_mat2 (&l) v (&0) (&l):mat2)`
        ASSUME_TAC
        THENL
     [GEN_TAC THEN
      REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RZERO; INT_SUB_RZERO] THEN
      MATCH_MP_TAC INT_LT_MUL THEN REWRITE_TAC[INT_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <
        ring_matrix_det integer_ring (ring_mat2 (&1) (&0) (&M * c0) (&1):mat2)
            /\
                  &0 < ring_matrix_det integer_ring (gam:mat2)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `gam IN congruence_subgroup_0 M` THEN
      REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; MODULAR_GROUP_CARRIER;
                  IN_ELIM_THM; INTEGER_MATRIX_DET_MAT2] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
         ==> modular_slash (&k) (ring_mat2 (&1) (&0) (&M * c0) (&1):mat2) g z =
             g z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      UNDISCH_TAC `cusp_form k (congruence_subgroup_1 M) (g:complex->complex)`
      THEN
      REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult] THEN BETA_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LID] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[IN_GAMMA1] THEN REPEAT(POP_ASSUM(K ALL_TAC)) THEN
      REPEAT CONJ_TAC THEN INTEGER_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> modular_slash (&k) (ring_mat2 (&1) (&0) (&M * c0) (&1):mat2)
              (modular_slash (&k) (ring_mat2 (&l) (&w) (&0) (&l):mat2) g) z =
              (chi:num->complex) d *
                  modular_slash (&k) (ring_mat2 (&l) (&u) (&0) (&l):mat2) g z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:num`; `(ring_mat2 (&l) (&w) (&0) (&l):mat2)`;
                     `(ring_mat2 (&1) (&0) (&M * c0) (&1):mat2)`;
                     `g:complex->complex`;
                     `z:complex`] SLASH_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[ASSUME `ring_matrix_mul integer_ring
                  (ring_mat2 (&l) (&w) (&0) (&l):mat2)
                            (ring_mat2 (&1) (&0) (&M * c0) (&1):mat2) =
                          ring_matrix_mul integer_ring gam
                              (ring_mat2 (&l) (&u) (&0) (&l):mat2)`] THEN
      MP_TAC(ISPECL
             [`k:num`; `gam:mat2`; `(ring_mat2 (&l) (&u) (&0) (&l):mat2)`;
                     `g:complex->complex`; `z:complex`] SLASH_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SLASH_APPLY] THEN
      MP_TAC(ISPECL [`M:num`; `k:num`; `chi:num->complex`; `g:complex->complex`;
                     `gam:mat2`; `d:num`;
                     `fractional_linear (ring_mat2 (&l) (&u) (&0) (&l):mat2)
                         z`]
                     LI_GAM0_SLASH) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE] THEN
        ASM_MESON_TAC[INT_CONG_SYM]; ALL_TAC]
           THEN
      REWRITE_TAC[SLASH_APPLY] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L0:mat2->bool`; `L0:mat2->bool`;
                   `(ring_mat2 (&1) (&0) (&M * c0) (&1):mat2)`; `k:num`;
                   `modular_slash (&k) (ring_mat2 (&l) (&w) (&0) (&l):mat2) g`;
                   `g:complex->complex`] LI_PETON_CONJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `A:mat2` THEN
      DISCH_TAC THEN
      MP_TAC(SPECL [`M:num`; `l:num`; `c0:int`; `A:mat2`] LI_LOW_CONJ) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_LZERO; INT_MUL_LID;
                INT_SUB_RZERO;
                int_of_num_th; COMPLEX_POW_ONE; COMPLEX_INV_1;
                COMPLEX_MUL_LID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `petersson_on L0 k
         (\z. (chi:num->complex) d *
          modular_slash (&k) (ring_mat2 (&l) (&u) (&0)
                    (&l):mat2) g z) g` THEN
    CONJ_TAC THENL [MATCH_MP_TAC LI_PETON_CONG THEN ASM_SIMP_TAC[]; ALL_TAC]
        THEN
    MP_TAC(ISPECL
     [`L0:mat2->bool`; `k:num`; `g:complex->complex`;
      `modular_slash (&k) (ring_mat2 (&l) (&u) (&0) (&l):mat2) g`;
      `g:complex->complex`;
      `(chi:num->complex) d`] PETERSSON_ON_ADD_SMUL_CNJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REFL_TAC) in
  let LI_PHI_SUM0 = prove
   (`!M k (chi:num->complex) l (g:complex->complex).
          ~(M = 0) /\ prime l /\ l divides M /\ dirichlet_character M chi /\
          ~(?chi0. dirichlet_character (M DIV l) chi0 /\
                   !n. coprime(n,M) ==> chi n = chi0 n) /\
          gamma1_has_nebentypus M k chi g
          ==> vsum {w | w < l}
                (\w. petersson_on {A | A IN congruence_subgroup_1 M /\
                                       &(M DIV l) divides A$1$2 /\
                                       &(M * l) divides A$2$1} k
                       (modular_slash (&k) (ring_mat2 (&l) (&w) (&0) (&l):mat2)
                        g)
                           g) =
              petersson_on
                  {A | A IN congruence_subgroup_1 M /\
                   &(M DIV l) divides A$1$2 /\
                                &(M * l) divides A$2$1} k
                (modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&l):mat2) g) g`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `L0 =
        {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                          &(M * l) divides A$2$1}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `l:num`; `chi:num->complex`] LI_UNIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)
        THEN
    SUBGOAL_THEN `coprime(d:num,l)` ASSUME_TAC THENL
     [ASM_MESON_TAC[COPRIME_DIVISORS; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {w | 0 < w /\ w < l}` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{w:num | w < l}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `{w | w < l} = 0 INSERT {w | 0 < w /\ w < l}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ASM_ARITH_TAC;
         ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_CLAUSES; IN_ELIM_THM; LT_REFL] THEN
    MATCH_MP_TAC(COMPLEX_RING `b = Cx(&0) ==> a + b = a`) THEN
    ABBREV_TAC `S = vsum {w | 0 < w /\ w < l}
      (\w. petersson_on L0 k
       (modular_slash (&k) (ring_mat2 (&l) (&w) (&0) (&l):mat2) g)
                       (g:complex->complex))` THEN
    SUBGOAL_THEN `S = (chi:num->complex) d * S` MP_TAC THENL
     [EXPAND_TAC "S" THEN
      SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; ASSUME `FINITE {w:num | 0 < w /\ w < l}`]
          THEN
      TRANS_TAC EQ_TRANS
       `vsum {w | 0 < w /\ w < l}
          ((\w. (chi:num->complex) d *
                petersson_on L0 k
                    (modular_slash (&k) (ring_mat2 (&l) (&w) (&0) (&l):mat2) g)
                             (g:complex->complex)) o (\w. (w * d) MOD l))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
        X_GEN_TAC `w:num` THEN STRIP_TAC THEN
        SUBGOAL_THEN `~((l:num) divides w)` ASSUME_TAC THENL
         [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        MP_TAC(SPECL [`M:num`; `k:num`; `chi:num->complex`; `l:num`;
                      `g:complex->complex`; `d:num`; `w:num`] LI_PHI_MUL) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC VSUM_INJECTION THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
       [ASM_SIMP_TAC[MOD_LT_EQ; ARITH_RULE `0 < (n:num) <=> ~(n = 0)`] THEN
        REWRITE_TAC[GSYM DIVIDES_MOD] THEN ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN
        ASM_SMT_TAC[DIVIDES_LE; NOT_LT; LT_REFL; PRIME_COPRIME_EQ;
                      COPRIME_SYM];
        ALL_TAC] THEN
      SUBGOAL_THEN `(x:num == y) (mod l)` MP_TAC THENL
       [UNDISCH_TAC `(x * d) MOD l = (y * d) MOD l` THEN
        UNDISCH_TAC `coprime(d:num,l)` THEN
        REWRITE_TAC[GSYM CONG; num_congruent; num_coprime;
                    GSYM INT_OF_NUM_MUL] THEN
        REPEAT(POP_ASSUM(K ALL_TAC)) THEN INTEGER_TAC;
        REWRITE_TAC[CONG] THEN ASM_SIMP_TAC[MOD_LT]];
      UNDISCH_TAC `~((chi:num->complex) d = Cx(&1))` THEN
      CONV_TAC COMPLEX_FIELD]) in
  let LI_TPERIODN = prove
   (`!M l k u t (g:complex->complex).
          ~(l = 0) /\ cusp_form k (congruence_subgroup_1 M) g
          ==> !z. z IN upper_halfplane
                  ==> modular_slash (&k)
                      (ring_mat2 (&l) (u + &l * t) (&0) (&l):mat2) g z =
                      modular_slash (&k) (ring_mat2 (&l) u (&0) (&l):mat2) g
                          z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!w. w IN upper_halfplane
        ==> (g:complex->complex)(w + Cx(real_of_int t)) =
        g w`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MP_TAC(ASSUME `cusp_form k (congruence_subgroup_1 M)
             (g:complex->complex)`) THEN
      REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult] THEN
      DISCH_THEN(MP_TAC o SPECL
                 [`(ring_mat2 (&1) t (&0) (&1):mat2)`; `w:complex`] o
                 CONJUNCT1 o CONJUNCT2) THEN
      MP_TAC(SPECL [`M:num`; `t:int`] CONGRUENCE_SUBGROUP_1_TRANSLATION) THEN
      REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2;
                      FRACTIONAL_LINEAR_MAT2; int_of_num_th] THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_MUL_LID;
                  COMPLEX_DIV_1; COMPLEX_POW_ONE; COMPLEX_INV_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <
        ring_matrix_det integer_ring (ring_mat2 (&l) u (&0) (&l):mat2)`
        ASSUME_TAC
        THENL
     [REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RZERO; INT_SUB_RZERO] THEN
      MATCH_MP_TAC INT_LT_MUL THEN REWRITE_TAC[INT_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Cx(&l) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    MP_TAC(SPECL [`(ring_mat2 (&l) u (&0) (&l):mat2)`; `z:complex`]
           FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
                int_of_num_th] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(Cx(&l) * z + Cx(real_of_int(u + &l * t))) / Cx(&l) =
      (Cx(&l) * z + Cx(real_of_int u)) / Cx(&l) + Cx(real_of_int t)`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; CX_ADD; CX_MUL] THEN
      UNDISCH_TAC `~(Cx(&l) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ASM_SIMP_TAC[]]) in
  let LI_PHI_SHIFT = prove
   (`!M k (chi:num->complex) l (g:complex->complex) v.
          ~(M = 0) /\ prime l /\ l divides M /\ dirichlet_character M chi /\
          ~(?chi0. dirichlet_character (M DIV l) chi0 /\
                   !n. coprime(n,M) ==> chi n = chi0 n) /\
          gamma1_has_nebentypus M k chi g /\ v < l
          ==> vsum {u | u < l}
                (\u. petersson_on {A | A IN congruence_subgroup_1 M /\
                                       &(M DIV l) divides A$1$2 /\
                                       &(M * l) divides A$2$1} k
                       (modular_slash (&k)
                        (ring_mat2 (&l) (&u - &v) (&0) (&l):mat2)
                        g) g) =
              petersson_on
                  {A | A IN congruence_subgroup_1 M /\
                   &(M DIV l) divides A$1$2 /\
                                &(M * l) divides A$2$1} k
                (modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&l):mat2) g) g`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `L0 =
        {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                          &(M * l) divides A$2$1}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN `cusp_form k (congruence_subgroup_1 M) (g:complex->complex)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[gamma1_has_nebentypus]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x t. petersson_on L0 k
         (modular_slash (&k) (ring_mat2 (&l) (x + &l * t) (&0) (&l):mat2) g)
                         (g:complex->complex) =
            petersson_on L0 k
                (modular_slash (&k) (ring_mat2 (&l) x (&0) (&l):mat2) g) g`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC LI_PETON_CONG THEN
      MP_TAC(SPECL [`M:num`; `l:num`; `k:num`; `x:int`; `t:int`;
                    `g:complex->complex`] LI_TPERIODN) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum {u:num | u < l}
        ((\w. petersson_on L0 k
          (modular_slash (&k) (ring_mat2 (&l) (&w) (&0) (&l):mat2) g)
                           (g:complex->complex)) o (\u. (u + l - v) MOD l))`
                               THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `u:num` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`u + l - v:num`; `l:num`] DIVISION) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `q = (u + l - v) DIV l` THEN
      ABBREV_TAC `r = (u + l - v) MOD l` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`&u - &v:int`; `&1 - &q:int`]) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `(&u - &v) + &l * (&1 - &q):int = &r`
       (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `(u:num) + l = q * l + r + v` MP_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD;
                  GSYM INT_OF_NUM_MUL] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_INJECTION o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[MOD_LT_EQ] THEN
      MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(x:num == y) (mod l)` MP_TAC THENL
       [UNDISCH_TAC `(x + l - v) MOD l = (y + l - v) MOD l` THEN
        REWRITE_TAC[GSYM CONG] THEN
        ASM_SIMP_TAC[ARITH_RULE `v < l ==> (x:num) + l - v = x + (l - v)`] THEN
        REWRITE_TAC[CONG_ADD_RCANCEL_EQ];
        REWRITE_TAC[CONG] THEN ASM_SIMP_TAC[MOD_LT]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`M:num`; `k:num`; `chi:num->complex`; `l:num`;
                  `g:complex->complex`] LI_PHI_SUM0) THEN
    ASM_REWRITE_TAC[]) in
  let LI_DSUM = prove
   (`!M k (chi:num->complex) l (g:complex->complex).
          ~(M = 0) /\ prime l /\ l divides M /\ dirichlet_character M chi /\
          ~(?chi0. dirichlet_character (M DIV l) chi0 /\
                   !n. coprime(n,M) ==> chi n = chi0 n) /\
          gamma1_has_nebentypus M k chi g
          ==> petersson_on
              {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                                &(M * l) divides A$2$1} k
                (\z. vsum {u | u < l}
                       (\u. modular_slash (&k)
                        (ring_mat2 (&l) (&u) (&0) (&l):mat2)
                        g z))
                (\z. vsum {u | u < l}
                       (\u. modular_slash (&k)
                        (ring_mat2 (&l) (&u) (&0) (&l):mat2)
                        g z)) =
              Cx(&l) * inv(Cx(&l) pow k) *
              (inv(Cx(&l) pow k) *
               petersson_on
                   {A | A IN congruence_subgroup_1 M /\
                    &(M DIV l) divides A$1$2 /\
                                 &(M * l) divides A$2$1} k g g)`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `L0 =
        {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                          &(M * l) divides A$2$1}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN `cusp_form k (congruence_subgroup_1 M) (g:complex->complex)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[gamma1_has_nebentypus]; ALL_TAC] THEN
    SUBGOAL_THEN `L0 subgroup_of modular_group /\
        FINITE (group_cosets modular_group L0)` ASSUME_TAC THENL
     [EXPAND_TAC "L0" THEN ASM_SIMP_TAC[LI_LAM0_ARITH]; ALL_TAC] THEN
    SUBGOAL_THEN `cusp_form k L0 (g:complex->complex)` ASSUME_TAC THENL
     [MATCH_MP_TAC LI_CUSP_SUB THEN EXISTS_TAC `congruence_subgroup_1 M` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "L0" THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!v. cusp_form k L0
        (modular_slash (&k) (ring_mat2 (&l) v (&0) (&l):mat2) g)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(SPECL [`M:num`; `l:num`; `k:num`; `v:int`; `g:complex->complex`]
        LI_CUSP_TSLASH) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cusp_form k L0 (\z. vsum {u:num | u < l}
        (\u. modular_slash (&k) (ring_mat2 (&l) (&u) (&0) (&l):mat2)
         (g:complex->complex) z))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:num`; `L0:mat2->bool`;
        `\u:num. modular_slash (&k) (ring_mat2 (&l) (&u) (&0) (&l):mat2)
            (g:complex->complex)`;
        `{u:num | u < l}`] CUSP_FORM_VSUM1) THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L0:mat2->bool`; `k:num`;
      `\u:num. modular_slash (&k) (ring_mat2 (&l) (&u) (&0) (&l):mat2)
          (g:complex->complex)`;
      `{u:num | u < l}`;
      `\z. vsum {u:num | u < l}
        (\u. modular_slash (&k) (ring_mat2 (&l) (&u) (&0) (&l):mat2)
         (g:complex->complex) z)`]
      LI_PETON_VSUM_LEFT) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum {u:num | u < l}
        (\i. vsum {u:num | u < l}
          (\j. inv(Cx(&l) pow k) *
               petersson_on L0 k
                   (modular_slash (&k)
                    (ring_mat2 (&l) (&i - &j) (&0) (&l):mat2) g)
                            (g:complex->complex)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`L0:mat2->bool`; `k:num`;
        `\u:num. modular_slash (&k) (ring_mat2 (&l) (&u) (&0) (&l):mat2)
            (g:complex->complex)`;
        `{u:num | u < l}`;
        `modular_slash (&k) (ring_mat2 (&l) (&i) (&0) (&l):mat2)
            (g:complex->complex)`]
        LI_PETON_VSUM_RIGHT) THEN
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`M:num`; `l:num`; `k:num`; `&i - &j:int`; `&j:int`;
                    `g:complex->complex`] LI_PAIR_TT) THEN
      ASM_REWRITE_TAC[INT_SUB_ADD];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    TRANS_TAC EQ_TRANS
     `inv(Cx(&l) pow k) *
      vsum {u:num | u < l}
        (\j. petersson_on L0 k
         (modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&l):mat2) g)
                          (g:complex->complex))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`M:num`; `k:num`; `chi:num->complex`; `l:num`;
                    `g:complex->complex`; `j:num`] LI_PHI_SHIFT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[VSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; COMPLEX_CMUL] THEN
    MP_TAC(SPECL [`M:num`; `l:num`; `k:num`; `g:complex->complex`] LI_PHI0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING) in
  let LI_CUSP_DELTA = prove
   (`!M l k (g:complex->complex).
          ~(l = 0) /\ l divides M /\
          cusp_form k (principal_congruence_subgroup M) g
          ==> cusp_form k
              {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                               &(M * l) divides A$2$1}
                        (modular_slash (&k)
                         (ring_mat2 (&l) (&0) (&0) (&1):mat2)
                         g)`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `L0 =
        {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                          &(M * l) divides A$2$1}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 <
        ring_matrix_det integer_ring (ring_mat2 (&l) (&0) (&0) (&1):mat2)`
        ASSUME_TAC THENL
     [REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RZERO; INT_SUB_RZERO;
                  INT_MUL_RID;
                  INT_MUL_LZERO] THEN
      REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `principal_congruence_subgroup M SUBSET
        group_carrier modular_group` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; PRINCIPAL_CONGRUENCE_SUBGROUP_ALT; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(L0:mat2->bool) SUBSET
        group_carrier modular_group` ASSUME_TAC THENL
     [MP_TAC(SPECL [`M:num`; `l:num`] LI_LAM0_SUBGROUP) THEN
      ASM_SIMP_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP];
      ALL_TAC] THEN
    MP_TAC(ASSUME `cusp_form k (principal_congruence_subgroup M)
           (g:complex->complex)`) THEN
    REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[HOLOMORPHIC_ON_SLASH];
      MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`M:num`; `l:num`] LI_DELTA_CONJ) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `A:mat2` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `A':mat2` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (A:mat2) /\
          &0 < ring_matrix_det integer_ring (A':mat2)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET; SL2Z_DET_POS]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM SLASH_MUL] THEN
      SUBGOAL_THEN `ring_matrix_mul integer_ring
          (ring_mat2 (&l) (&0) (&0) (&1):mat2) A =
                    ring_matrix_mul integer_ring A'
                        (ring_mat2 (&l) (&0) (&0) (&1):mat2)` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[SLASH_MUL] THEN ONCE_REWRITE_TAC[MODULAR_SLASH_NUM] THEN
      ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; COMPLEX_MUL_LID];
      MATCH_MP_TAC SLASH_VANISHING_AT_CUSPS THEN
      EXISTS_TAC `principal_congruence_subgroup M` THEN ASM_REWRITE_TAC[]]) in
  let LI_OTHER = prove
   (`!M k (chi:num->complex) l (g:complex->complex) (a:complex).
          ~(M = 0) /\ dirichlet_character M chi /\ 1 <= k /\
          cusp_form k (congruence_subgroup_1 M) g /\ prime l /\ l divides M /\
          (!n. qcoefficient (&1) g (l * n) = a * qcoefficient (&1) g n)
          ==> petersson_on
              {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                                &(M * l) divides A$2$1} k
                (\z. vsum {u | u < l}
                       (\u. modular_slash (&k)
                        (ring_mat2 (&l) (&u) (&0) (&l):mat2)
                        g z))
                (\z. vsum {u | u < l}
                       (\u. modular_slash (&k)
                        (ring_mat2 (&l) (&u) (&0) (&l):mat2)
                        g z)) =
              (Cx(&l) * inv(Cx(&l) pow k) * a) *
              cnj(Cx(&l) * inv(Cx(&l) pow k) * a) *
              (inv(Cx(&l) pow k) *
               petersson_on
                   {A | A IN congruence_subgroup_1 M /\
                    &(M DIV l) divides A$1$2 /\
                                &(M * l) divides A$2$1} k g g)`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `L0 =
        {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                          &(M * l) divides A$2$1}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    ABBREV_TAC `c = Cx(&l) * inv(Cx(&l) pow k) * (a:complex)` THEN
    SUBGOAL_THEN `L0 subgroup_of modular_group /\
        FINITE (group_cosets modular_group L0)` ASSUME_TAC THENL
     [EXPAND_TAC "L0" THEN ASM_SIMP_TAC[LI_LAM0_ARITH]; ALL_TAC] THEN
    SUBGOAL_THEN
     `cusp_form k L0
         (modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&1):mat2)
          (g:complex->complex))`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`M:num`; `l:num`; `k:num`; `g:complex->complex`]
        LI_CUSP_DELTA) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC LI_CUSP_SUB THEN EXISTS_TAC `congruence_subgroup_1 M` THEN
      ASM_REWRITE_TAC[GAMMAN_SUBSET_GAMMA1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cusp_form k L0
        (\z. c *
         modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&1):mat2)
             (g:complex->complex) z)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CUSP_FORM_CMUL THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `petersson_on L0 k
        (\z. c *
         modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&1):mat2)
             (g:complex->complex) z)
        (\z. c *
         modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&1):mat2)
             (g:complex->complex) z)`
            THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LI_PETON_CONG THEN
      MP_TAC(SPECL [`M:num`; `k:num`; `chi:num->complex`; `g:complex->complex`;
                    `l:num`; `a:complex`] LI_VPRIME) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L0:mat2->bool`; `k:num`;
      `\z. c *
          modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&1):mat2)
              (g:complex->complex) z`;
      `modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&1):mat2)
          (g:complex->complex)`;
      `modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&1):mat2)
          (g:complex->complex)`; `c:complex`]
     PETERSSON_ON_ADD_SMUL_CNJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)] THEN
                         REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2 th))]) THEN
    MP_TAC(ISPECL [`L0:mat2->bool`; `k:num`;
      `modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&1):mat2)
          (g:complex->complex)`;
      `modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&1):mat2)
          (g:complex->complex)`;
      `modular_slash (&k) (ring_mat2 (&l) (&0) (&0) (&1):mat2)
          (g:complex->complex)`; `c:complex`]
     PETERSSON_ON_ADD_SMUL_CNJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th); CNJ_MUL;
                                     CONJUNCT2(CONJUNCT2 th)]) THEN
    MP_TAC(SPECL [`M:num`; `l:num`; `k:num`; `g:complex->complex`]
      LI_PET_DELTA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`M:num`; `l:num`; `k:num`; `g:complex->complex`]
      LI_PETON_GN_LAM0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC COMPLEX_RING) in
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
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form k (congruence_subgroup_1 M) (g:complex->complex)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[gamma1_has_nebentypus]; ALL_TAC] THEN
  ASM_CASES_TAC `k = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_MESON_TAC[LI_WEIGHT0]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MATCH_MP_TAC LI_FINAL THEN
  EXISTS_TAC
   `petersson_on
       {A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
                      &(M * l) divides A$2$1} k g g` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`{A | A IN congruence_subgroup_1 M /\ &(M DIV l) divides A$1$2 /\
            &(M * l) divides A$2$1}`; `k:num`; `g:complex->complex`]
     PETERSSON_ON_SELF_POS_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LI_LAM0_ARITH] THEN MATCH_MP_TAC LI_CUSP_SUB THEN
      EXISTS_TAC `congruence_subgroup_1 M` THEN ASM_REWRITE_TAC[] THEN
      SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `k:num`; `chi:num->complex`; `l:num`;
                `g:complex->complex`] LI_DSUM) THEN
  MP_TAC(SPECL [`M:num`; `k:num`; `chi:num->complex`; `l:num`;
                `g:complex->complex`; `a:complex`] LI_OTHER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]);;
