(* ========================================================================= *)
(* Nebentypus of Hecke eigenforms on Gamma1(N) read off from the             *)
(* q-expansion: a cusp form on Gamma1(N) whose q-coefficients vanish off the *)
(* multiples of a prime p not dividing N is 0; the q-coefficient Hecke       *)
(* relation at a prime p with a constant c gives diamond N k (&p) f = c * f  *)
(* (GAMMA1_DIAMOND_PRIME_EQ_OF_QCOEFF_RELATION, through the gammaH form of   *)
(* U_p + p^(k-1) slash by R times diag(p,1) and                              *)
(* CUSP_FORM_GAMMA1_HECKE_DIAG_INVARIANT_ZERO), and prime diamond            *)
(* eigenvalues given by a Dirichlet character give its nebentypus            *)
(* (GAMMA1_HAS_NEBENTYPUS_OF_PRIME_DIAMOND, by DIRICHLET).                   *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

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
needs "100/dirichlet.ml";;
needs "Library/floor.ml";;
needs "Library/prime.ml";;
needs "FLT/gamma1heckediag.ml";;
needs "FLT/mf_arith.ml";;
needs "FLT/mf_character.ml";;
needs "FLT/mf_eisconst.ml";;
needs "FLT/mf_eulerconv.ml";;
needs "FLT/mf_forms.ml";;
needs "FLT/mf_g0ptrace.ml";;
needs "FLT/mf_gammah.ml";;
needs "FLT/mf_gammahhecke.ml";;
needs "FLT/mf_group.ml";;
needs "FLT/mf_hecke.ml";;
needs "FLT/mf_heckechar.ml";;
needs "FLT/mf_leancore.ml";;
needs "FLT/mf_level.ml";;
needs "FLT/mf_nebentypus.ml";;
needs "FLT/mf_newform_transport.ml";;
needs "FLT/mf_structure.ml";;
needs "FLT/mf_newform_late.ml";;

(* ------------------------------------------------------------------------- *)
(* The q-coefficient Hecke relation at a prime p not dividing M with any     *)
(* constant c in place of chi(p) gives diamond M k (&p) g = c * g on the     *)
(* upper half plane. Local lets: heckew at a prime is uop plus wt p times    *)
(* p^(k-1) times the slash by diag(p,1); the relation as a function identity *)
(* (QEXP1_UHP_EQ); the diamond eigenvalue (UOP_ADD_SLASH_INVARIANT_GAMMAH    *)
(* for gammaH M {1} = congruence_subgroup_1 M).                              *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_DIAMOND_PRIME_EQ_OF_QCOEFF_RELATION =
  let QH_HECKEW_PRIME_SPLIT = prove
   (`!wt p k (f:complex->complex) z.
       prime p /\ wt 1 = Cx(&1)
       ==> heckew wt p k f z =
           uop p k f z +
           wt p * Cx(&p) pow (k - 1) *
               modular_slash (&k) (ring_mat2 (&p) (&0) (&0) (&1):mat2) f z`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[heckew; uop; HNF_PRIME] THEN
    SUBGOAL_THEN `FINITE(upmats p) /\
        ~((ring_mat2 (&p) (&0) (&0) (&1):mat2) IN upmats p)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[upmats] THEN MATCH_MP_TAC FINITE_IMAGE THEN
        REWRITE_TAC[FINITE_NUMSEG_LT];
        REWRITE_TAC[IN_UPMATS; injectivity "mat2"; INT_OF_NUM_EQ] THEN
        ASM_MESON_TAC[PRIME_1]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_CLAUSES; RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM] THEN
    SUBGOAL_THEN
     `vsum (upmats p) (\M. wt(num_of_int(M$1$1)) * modular_slash (&k) M f z) =
      vsum (upmats p) (\M. modular_slash (&k) M (f:complex->complex) z)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_UPMATS] THEN
      REPEAT STRIP_TAC THEN BETA_TAC THEN
      ASM_REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM; COMPLEX_MUL_LID];
      CONV_TAC COMPLEX_RING]) in
  let QH_EIGEN_FUN_W = prove
   (`!M k (g:complex->complex) wt p lam.
       1 <= k /\ cusp_form k (congruence_subgroup_1 M) g /\
           (wt:num->complex) 1 = Cx(&1) /\
       prime p /\
       (!n. qcoefficient (&1) g (n * p) +
            wt p * Cx(&p) pow (k - 1) *
            (if p divides n then qcoefficient (&1) g (n DIV p) else Cx(&0)) =
            lam * qcoefficient (&1) g n)
       ==> !z. z IN upper_halfplane ==> heckew wt p k g z = lam * g z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `qexp1 (g:complex->complex)` ASSUME_TAC THENL
     [ASM_MESON_TAC[QEXP1_GAMMA1; CUSP_FORM_IMP_MODULAR_FORM]; ALL_TAC] THEN
    SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_1]; ALL_TAC] THEN
    MP_TAC(ISPECL [`heckew wt p k (g:complex->complex)`;
                   `\z. lam * (g:complex->complex) z`] QEXP1_UHP_EQ) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[QEXP1_HECKEW; QEXP1_CMUL] THEN
    REWRITE_TAC[FUN_EQ_THM; heckewcoeff] THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    SUBGOAL_THEN `!a. a divides p <=> a = 1 \/ a = p` ASSUME_TAC THENL
     [GEN_TAC THEN EQ_TAC THENL
       [ASM_MESON_TAC[prime];
        STRIP_TAC THEN ASM_REWRITE_TAC[DIVIDES_1; DIVIDES_REFL]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(p:num) divides n` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `{a | (a = 1 \/ a = p) /\ a divides n} = {1,p}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
        ASM_MESON_TAC[DIVIDES_1];
        ALL_TAC];
      SUBGOAL_THEN `{a | (a = 1 \/ a = p) /\ a divides n} = {1}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
        ASM_MESON_TAC[DIVIDES_1];
        ALL_TAC]] THEN
    ASM_SIMP_TAC[VSUM_CLAUSES; VSUM_SING; FINITE_INSERT; FINITE_EMPTY;
                 IN_SING; DIV_1; DIV_REFL; MULT_CLAUSES; COMPLEX_POW_ONE;
                 COMPLEX_MUL_LID; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN
    REWRITE_TAC[MULT_SYM] THEN SIMP_TAC[]) in
  let QH_DIAMOND_PRIME_EIGEN_W = prove
   (`!M k (g:complex->complex) (wt:num->complex) p lam.
       ~(M = 0) /\ cusp_form k (congruence_subgroup_1 M) g /\
       (wt:num->complex) 1 = Cx(&1) /\ prime p /\ ~(p divides M) /\
       (!z. z IN upper_halfplane
        ==> heckew (wt:num->complex) p k g z = lam * g z)
       ==> !z. z IN upper_halfplane
           ==> diamond M k (&p) g z = (wt:num->complex) p * g z`,
    let alg = COMPLEX_FIELD
     `!P u S1 S2 c lam G:complex.
        ~(P = Cx(&0)) /\ u + c * P * S2 = lam * G
        ==> S1 - c * S2 = inv P * ((u + P * S1) - lam * G)` in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `coprime((p:num),M)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `~(Cx(&p) pow (k - 1) = Cx(&0))` ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ; REAL_OF_NUM_EQ] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `!B w. B IN congruence_subgroup_1 M /\ w IN upper_halfplane
                        ==> modular_slash (&k) B g w = (g:complex->complex) w`
    ASSUME_TAC THENL
     [UNDISCH_TAC `cusp_form k (congruence_subgroup_1 M) (g:complex->complex)`
      THEN
      REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; BETA_THM; COMPLEX_MUL_LID]
      THEN
      MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[diamond] THEN ABBREV_TAC `R = gamma0d M (&p)` THEN
    MP_TAC(SPECL [`M:num`; `&p:int`] GAMMA0D) THEN ANTS_TAC THENL
     [ASM_MESON_TAC[num_coprime]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
    SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (R:mat2) /\
        &0 < ring_matrix_det integer_ring (ring_mat2 (&p) (&0) (&0) (&1):mat2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET; SL2Z_DET_POS];
        REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_LZERO;
                    INT_SUB_RZERO; INT_OF_NUM_LT] THEN
        ASM_MESON_TAC[PRIME_IMP_NZ; LT_NZ]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!A z. A IN congruence_subgroup_1 M /\ z IN upper_halfplane
            ==> modular_slash (&k) A (\w. uop p k g w + Cx(&p) pow (k - 1) *
                               modular_slash (&k)
                                   (ring_matrix_mul integer_ring R
                                    (ring_mat2 (&p) (&0) (&0) (&1):mat2)) g w)
                                        z =
                uop p k g z + Cx(&p) pow (k - 1) *
                    modular_slash (&k)
                        (ring_matrix_mul integer_ring R
                         (ring_mat2 (&p) (&0) (&0) (&1):mat2))
                             (g:complex->complex)
                             z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[GAMMAH_TRIVIAL]
        (ISPECL [`M:num`; `{1}`] UOP_ADD_SLASH_INVARIANT_GAMMAH)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cusp_form k (congruence_subgroup_1 M)
         (\w. modular_slash (&k) R g w - (wt:num->complex) p * g w)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CUSP_FORM_SUB THEN ASM_SIMP_TAC[CUSP_FORM_CMUL] THEN
      MP_TAC(ISPECL [`M:num`; `{1}`; `k:num`; `g:complex->complex`; `p:num`]
        GAMMAH_DIAMOND_CUSP_FORM) THEN
      ASM_REWRITE_TAC[GAMMAH_TRIVIAL; ZMOD_UNIT_SUBGROUP_TRIVIAL; diamond;
                      ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN upper_halfplane
          ==> modular_slash (&k) (ring_mat2 (&p) (&0) (&0) (&1):mat2)
              (\w. modular_slash (&k) R g w - (wt:num->complex) p * g w) w =
              inv(Cx(&p) pow (k - 1)) *
              ((uop p k g w + Cx(&p) pow (k - 1) *
                modular_slash (&k)
                    (ring_matrix_mul integer_ring R
                     (ring_mat2 (&p) (&0) (&0) (&1):mat2)) g w) - lam * g w)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `modular_slash (&k) (ring_mat2 (&p) (&0) (&0) (&1):mat2)
           (\w. modular_slash (&k) R g w - (wt:num->complex) p * g w) w =
        modular_slash (&k) (ring_mat2 (&p) (&0) (&0) (&1):mat2)
            (modular_slash (&k) R g) w -
        (wt:num->complex) p *
            modular_slash (&k) (ring_mat2 (&p) (&0) (&0) (&1):mat2) g w`
      SUBST1_TAC THENL
       [REWRITE_TAC[SLASH_APPLY] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      ASM_SIMP_TAC[SLASH_MUL] THEN MATCH_MP_TAC alg THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[QH_HECKEW_PRIME_SPLIT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!A z. A IN congruence_subgroup_1 M /\ z IN upper_halfplane
            ==> modular_slash (&k) A
                (modular_slash (&k) (ring_mat2 (&p) (&0) (&0) (&1):mat2)
                 (\w. modular_slash (&k) R g w - (wt:num->complex) p * g w)) z
                     =
                modular_slash (&k) (ring_mat2 (&p) (&0) (&0) (&1):mat2)
                    (\w. modular_slash (&k) R g w - (wt:num->complex) p * g w)
                        z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `&0 <
          ring_matrix_det integer_ring (A:mat2)` ASSUME_TAC THENL
       [ASM_SMT_TAC[GAMMA1_SUBSET_SL2Z; SUBSET; SL2Z_DET_POS]; ALL_TAC] THEN
      SUBGOAL_THEN
       `modular_slash (&k) A
           (modular_slash (&k) (ring_mat2 (&p) (&0) (&0) (&1):mat2)
            (\w. modular_slash (&k) R g w - (wt:num->complex) p * g w)) z =
        modular_slash (&k) A (\w. inv(Cx(&p) pow (k - 1)) *
                ((uop p k g w + Cx(&p) pow (k - 1) *
                  modular_slash (&k)
                      (ring_matrix_mul integer_ring R
                       (ring_mat2 (&p) (&0) (&0) (&1):mat2)) g w) - lam * g w))
                           z`
      SUBST1_TAC THENL
       [MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `modular_slash (&k) A (\w. inv(Cx(&p) pow (k - 1)) *
                  ((uop p k g w + Cx(&p) pow (k - 1) *
                  modular_slash (&k)
                      (ring_matrix_mul integer_ring R
                       (ring_mat2 (&p) (&0) (&0) (&1):mat2)) g w) - lam * g w))
                           z =
        inv(Cx(&p) pow (k - 1)) *
        (modular_slash (&k) A (\w. uop p k g w + Cx(&p) pow (k - 1) *
                               modular_slash (&k)
                                   (ring_matrix_mul integer_ring R
                                    (ring_mat2 (&p) (&0) (&0) (&1):mat2)) g w)
                                        z -
         lam * modular_slash (&k) A (g:complex->complex) z)`
      SUBST1_TAC THENL
       [REWRITE_TAC[SLASH_APPLY] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `p:num`; `k:num`;
                  `\w. modular_slash (&k) R g w - (wt:num->complex) p * g w`]
      CUSP_FORM_GAMMA1_HECKE_DIAG_INVARIANT_ZERO) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(BETA_RULE(SPEC `z:complex` th))) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_0]) in
  prove
 (`!M k (g:complex->complex) c p lam.
     ~(M = 0) /\ 1 <= k /\ cusp_form k (congruence_subgroup_1 M) g /\
     prime p /\ ~(p divides M) /\
     (!n. qcoefficient (&1) g (n * p) +
          c * Cx(&p) pow (k - 1) *
          (if p divides n then qcoefficient (&1) g (n DIV p) else Cx(&0)) =
          lam * qcoefficient (&1) g n)
     ==> !z. z IN upper_halfplane ==> diamond M k (&p) g z = c * g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `k:num`; `g:complex->complex`;
                `\n. if n = 1 then Cx(&1) else c`; `p:num`; `lam:complex`]
    QH_DIAMOND_PRIME_EIGEN_W) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC QH_EIGEN_FUN_W THEN EXISTS_TAC `M:num` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If diamond N k (&p) f = eps p * f for every prime p not dividing N, with  *)
(* eps a Dirichlet character mod N, then f has nebentypus eps: every residue *)
(* prime to N contains such a prime (DIRICHLET).                             *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_HAS_NEBENTYPUS_OF_PRIME_DIAMOND = prove
 (`!N k (f:complex->complex) eps.
     ~(N = 0) /\ cusp_form k (congruence_subgroup_1 N) f /\
         dirichlet_character N eps /\
     (!p z. prime p /\ ~(p divides N) /\ z IN upper_halfplane
            ==> diamond N k (&p) f z = eps p * f z)
     ==> gamma1_has_nebentypus N k eps f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[gamma1_has_nebentypus] THEN
  MAP_EVERY X_GEN_TAC [`d:num`; `z:complex`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `d:num`] DIRICHLET) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INFINITE_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `coprime((q:num),N)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_RULE
     `!q d N. coprime(d,N:num) /\ (q == d) (mod N) ==> coprime(q,N)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((q:num) divides N)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `(eps:num->complex) d = eps q` SUBST1_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_CONG; CONG_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `diamond N k (&d) f z = diamond N k (&q) f z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DIAMOND_CONG THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN
    ASM_MESON_TAC[num_coprime; num_congruent; CONG_SYM];
    ALL_TAC] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 1 <= k is assumed, since the num exponent k - 1 truncates at k = 0. The   *)
(* character chi is a dirichlet_character M chi on num and chi(d) is chi     *)
(* (num_of_int (A$2$2 rem &M)).                                              *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_SLASH_EQ_DIRICHLET_SMUL_OF_QCOEFF_HECKE_EIGEN = prove
 (`!M k (g:complex->complex) chi.
     ~(M = 0) /\ 1 <= k /\ cusp_form k (congruence_subgroup_1 M) g /\
     dirichlet_character M chi /\
     (!p. prime p /\ ~(p divides M)
          ==> ?lam. !n. qcoefficient (&1) g (n * p) +
                        chi p * Cx(&p) pow (k - 1) *
                        (if p divides n then qcoefficient (&1) g (n DIV p)
                         else Cx(&0)) =
                        lam * qcoefficient (&1) g n)
     ==> !A z. A IN congruence_subgroup_0 M /\ z IN upper_halfplane
               ==> modular_slash (&k) A g z =
                   chi (num_of_int ((A$2$2) rem &M)) * g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `gamma1_has_nebentypus M k chi (g:complex->complex)` MP_TAC
  THENL
   [MATCH_MP_TAC GAMMA1_HAS_NEBENTYPUS_OF_PRIME_DIAMOND THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `lam:complex`) THEN
    MP_TAC(SPECL [`M:num`; `k:num`; `g:complex->complex`;
                  `(chi:num->complex) p`; `p:num`; `lam:complex`]
      GAMMA1_DIAMOND_PRIME_EQ_OF_QCOEFF_RELATION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR] THEN
  REWRITE_TAC[CUSP_FORM_CHAR_MULT; cusp_form_mult; BETA_THM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 1 <= k is assumed. f <> 0 is ~(!z. z IN upper_halfplane ==> f z =         *)
(* Cx(&0)); eps is a character component of f with a nonzero projection.     *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_EXISTS_HAS_NEBENTYPUS_OF_QCOEFF_HECKE_EIGEN = prove
 (`!N k (f:complex->complex) chi.
     ~(N = 0) /\ 1 <= k /\ cusp_form k (congruence_subgroup_1 N) f /\
     ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
     (!p. prime p /\ ~(p divides N)
          ==> ?lam. !n. qcoefficient (&1) f (p * n) +
                        chi p *
                            (if p divides n then qcoefficient (&1) f (n DIV p)
                                 else Cx(&0)) =
                        lam * qcoefficient (&1) f n)
     ==> ?eps. dirichlet_character N eps /\ gamma1_has_nebentypus N k eps f /\
               !p. prime p /\ ~(p divides N)
                   ==> eps p * Cx(&p) pow (k - 1) = chi p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p z. prime p /\ ~(p divides N) /\ z IN upper_halfplane
          ==> diamond N k (&p) f z =
              ((chi:num->complex) p * inv(Cx(&p) pow (k - 1))) * f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o
      check (is_imp o snd o dest_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `lam:complex`) THEN
    SUBGOAL_THEN `~(Cx(&p) pow (k - 1) = Cx(&0))` ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ; REAL_OF_NUM_EQ] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`;
                  `(chi:num->complex) p * inv(Cx(&p) pow (k - 1))`;
                  `p:num`; `lam:complex`]
      GAMMA1_DIAMOND_PRIME_EQ_OF_QCOEFF_RELATION) THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[COMPLEX_FIELD
     `~(P = Cx(&0)) ==> (c * inv P) * P * x = c * x`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p ==> ~(Cx(&p) pow (k - 1) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ; REAL_OF_NUM_EQ] THEN
    MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?psi. dirichlet_character N psi /\
          ~(!z. z IN upper_halfplane
            ==> charproj N k psi (f:complex->complex) z = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
    `~(!z. z IN upper_halfplane ==> (f:complex->complex) z = Cx(&0))` THEN
    MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`] THEN
    DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`]
      MODULAR_FORM_GAMMA1_CHAR_DECOMPOSITION) THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN
    DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p divides N)
        ==> (psi:num->complex) p =
            (chi:num->complex) p * inv(Cx(&p) pow (k - 1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `coprime((p:num),N)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
    UNDISCH_TAC
     `~(!z. z IN upper_halfplane
        ==> charproj N k psi (f:complex->complex) z = Cx(&0))` THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`N:num`; `k:num`; `psi:num->complex`; `f:complex->complex`;
                  `p:num`; `w:complex`] CHARPROJ_DIAMOND) THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN
    SUBGOAL_THEN
     `charproj N k psi (diamond N k (&p) f) w =
      charproj N k psi
        (\v. ((chi:num->complex) p * inv(Cx(&p) pow (k - 1))) * f v) w`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CHARPROJ_UHP_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {d | d < (N:num) /\ coprime(d,N)}` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d:num | d < N}` THEN
      SIMP_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[charproj; diamond; SLASH_APPLY] THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
    REWRITE_TAC[COMPLEX_RING
     `cnj c * (j * (a * x)) = a * (cnj c * j * x)`] THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
    UNDISCH_TAC `~(charproj N k psi (f:complex->complex) w = Cx(&0))` THEN
    REWRITE_TAC[charproj; diamond; SLASH_APPLY] THEN
    SMT_TAC[COMPLEX_FIELD
     `!a c d V:complex.
        ~(a * V = Cx(&0)) /\ a * c * V = d * a * V ==> d = c`];
    ALL_TAC] THEN
  EXISTS_TAC `psi:num->complex` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GAMMA1_HAS_NEBENTYPUS_OF_PRIME_DIAMOND THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(COMPLEX_FIELD `~(P = Cx(&0)) ==> (c * inv P) * P = c`) THEN
    ASM_SIMP_TAC[]]);;
