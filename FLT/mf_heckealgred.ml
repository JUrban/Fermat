(* ========================================================================= *)
(* The Deligne-Serre lifting lemma for the rings of Hecke families, and the  *)
(* reducedness of the Hecke algebra gamma0_hecke_algebra N S when every      *)
(* prime factor of N lies in S.                                              *)
(*   GAMMA0_HECKE_SUBRING_DELIGNE_SERRE: for a Hecke family Q and a prime    *)
(*   ideal P of gamma0_hecke_subring N Q there is a nonzero common           *)
(*   eigenform f whose eigenvalue character vanishes only on elements of P.  *)
(*   GAMMA0_HECKE_SUBRING_LIFT: every homomorphism to an integral domain     *)
(*   factors through the eigenvalues of such an f.                           *)
(*   GAMMA0_HECKE_ALGEBRA_DELIGNE_SERRE, _LIFT: the instances for            *)
(*   gamma0_hecke_algebra N S.                                               *)
(*   GAMMA0_HECKE_ALGEBRA_REDUCED: if every prime factor of N lies in S,     *)
(*   then x^k = 0 in gamma0_hecke_algebra N S forces x = 0.                  *)
(*                                                                           *)
(* Proofs. The induction of mf_heckemodp.ml (DELIGNE_SERRE_STEP) goes        *)
(* through for any family: a family is an opfam on S_2(Gamma0(N)), so an     *)
(* invariant subspace has a common eigenform, and the monic relations and    *)
(* the kernel lemma are those of heckeops N. For reducedness the family has  *)
(* no U_q, so the basis of common eigenforms of the T_n with (n,N) = 1 from  *)
(* the Petersson product (HECKE_EIGENBASIS_GAMMA0) diagonalizes it: a        *)
(* nilpotent member has eigenvalues 0 on the basis and so vanishes on every  *)
(* cusp form.                                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 10 theorems of this file are kept.   *)

needs "FLT/mf_heckemodp.ml";;
needs "FLT/mf_heckealgebra.ml";;
let mf_heckealgred_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Deligne-Serre lifting lemma for the ring of any Hecke family: for     *)
(* every prime ideal P there is a nonzero common eigenform whose eigenvalue  *)
(* character vanishes only on elements of P, by the induction of             *)
(* mf_heckemodp.ml over subspaces invariant under the family.                *)
(* ------------------------------------------------------------------------- *)

let OPFAM_GAMMA0_HECKE_FAMILY = prove
 (`!N Q. gamma0_hecke_family N Q
         ==> opfam {f | cusp_form 2 (congruence_subgroup_0 N) f} {s | Q s}
                   (\s:(complex->complex)->complex->complex. s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `N:num` OPFAM_HECKEOPS) THEN
  REWRITE_TAC[opfam; IN_ELIM_THM] THEN
  ASM_SMT_TAC[GAMMA0_HECKE_FAMILY_IN_HECKEOPS]);;

let GAMMA0_HECKE_FAMILY_COMMON_EIGENFORM = prove
 (`!N Q V. ~(N = 0) /\ gamma0_hecke_family N Q /\ fspace V /\
           V SUBSET {f | cusp_form 2 (congruence_subgroup_0 N) f} /\
           (!s g. Q s /\ g IN V ==> s g IN V) /\
           (?f. f IN V /\ ~(!z. z IN upper_halfplane ==> f z = Cx(&0)))
           ==> ?g lam. g IN V /\
               ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
                       !s z. Q s /\ z IN upper_halfplane
                           ==> s g z = lam s * g z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
         [`(CARD (group_cosets modular_group (congruence_subgroup_0 N)) * 2)
          DIV 12 + 1`;
                 `{f | cusp_form 2 (congruence_subgroup_0 N) f}`; `petersson0 N
                     2`;
                 `{s:(complex->complex)->complex->complex | Q s}`;
                 `\s:(complex->complex)->complex->complex. s`;
                 `V:(complex->complex)->bool`] OP_COMMON_EIGENVECTOR) THEN
  ASM_SIMP_TAC[FSPACE_CUSP_GAMMA0; IPROD_PETERSSON0; FDIMLE_CUSP_GAMMA0;
               OPFAM_GAMMA0_HECKE_FAMILY; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let GAMMA0_HECKE_FAMILY_COMPOSE = prove
 (`!N Q s1 s2. gamma0_hecke_family N Q /\ Q s1 /\ Q s2
               ==> Q (\f. s1 (s2 f))`,
  MESON_TAC[gamma0_hecke_family]);;

let GAMMA0_HECKE_FAMILY_DELIGNE_SERRE_STEP = prove
 (`!N Q P. ~(N = 0) /\ gamma0_hecke_family N Q /\
           prime_ideal (gamma0_hecke_subring N Q) P
         ==> !m W. fspace W /\
             W SUBSET {f | cusp_form 2 (congruence_subgroup_0 N) f} /\
                   (!s g. Q s /\ g IN W ==> s g IN W) /\
                   (!G. iorth (petersson0 N 2) W G ==> CARD G <= m)
                   ==>
                   (?f lam. f IN W /\
                    ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
                                (!s z. Q s /\ z IN upper_halfplane
                                       ==> s f z = lam s * f z) /\
                                (!s. Q s /\ lam s = Cx(&0)
                                     ==> heckerest N s IN P)) \/
                       (?u. Q u /\ ~(heckerest N u IN P) /\
                            !g z. g IN W /\ z IN upper_halfplane
                                ==> u g z = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(heckerest N (\f:complex->complex. f) IN P)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`gamma0_hecke_subring N Q`;
                   `P:((complex->complex)->complex->complex)->bool`]
           RING_1_NOT_IN_PRIME_IDEAL) THEN
    ASM_SIMP_TAC[GAMMA0_HECKE_SUBRING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s:(complex->complex)->complex->complex. Q s ==> heckeops N s) /\
    Q (\f:complex->complex. f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[gamma0_hecke_family]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `W:(complex->complex)->bool` THEN STRIP_TAC THEN DISJ2_TAC THEN
    EXISTS_TAC `\f:complex->complex. f` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`g:complex->complex`; `z:complex`] THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `!z. z IN upper_halfplane
        ==> (g:complex->complex) z = Cx(&0)` THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `{g:complex->complex}`) THEN
    ASM_SIMP_TAC[IORTH_SING; CARD_SING; ARITH];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "ih") THEN
  X_GEN_TAC `W:(complex->complex)->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!g. g IN W
      ==> cusp_form 2 (congruence_subgroup_0 N) g` ASSUME_TAC THENL
   [UNDISCH_TAC `W SUBSET
    {f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!g. g IN W ==> !z. z IN upper_halfplane
       ==> (g:complex->complex) z = Cx(&0)` THENL
   [DISJ2_TAC THEN EXISTS_TAC `\f:complex->complex. f` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`;
                `W:(complex->complex)->bool`]
         GAMMA0_HECKE_FAMILY_COMMON_EIGENFORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `lam:((complex->complex)->complex->complex)->complex`
     STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC
   `!s. Q s /\
        (lam:((complex->complex)->complex->complex)->complex) s = Cx(&0)
        ==> heckerest N s IN P` THENL
   [DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`f:complex->complex`;
      `lam:((complex->complex)->complex->complex)->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(complex->complex)->complex->complex`
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `heckeops N (t:(complex->complex)->complex->complex)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `t:(complex->complex)->complex->complex`]
         HECKEOPS_MONIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_TAC `c:num->int`)) THEN
  MP_TAC(SPECL [`N:num`; `t:(complex->complex)->complex->complex`;
                `n:num`; `c:num->int`] HECKEOPS_ITER_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (LABEL_TAC "kernel")) THEN
  SUBGOAL_THEN
   `(Q:((complex->complex)->complex->complex)->bool)
      (ITER k (t:(complex->complex)->complex->complex))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GAMMA0_HECKE_FAMILY_ITER THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `W' = {g:complex->complex |
          ?h. h IN W /\
              !z. z IN upper_halfplane
                  ==> g z =
                      ITER k (t:(complex->complex)->complex->complex)
                           h z}` THEN
  SUBGOAL_THEN `fspace (W':(complex->complex)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W'" THEN REWRITE_TAC[fspace; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `\z:complex. Cx(&0)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC FSPACE_0 THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
          HECKEOPS_ZERO) THEN
        EXISTS_TAC `N:num` THEN ASM_SIMP_TAC[HECKEOPS_ITER; ETA_AX]];
      MAP_EVERY X_GEN_TAC [`g1:complex->complex`; `g2:complex->complex`;
                           `a:complex`; `b:complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `h1:complex->complex` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `h2:complex->complex` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `\z. a * (h1:complex->complex) z + b * h2 z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FSPACE_LINEAR THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        MP_TAC(SPECL [`N:num`;
                      `ITER k (t:(complex->complex)->complex->complex)`]
               HECKEOPS_LINEAR) THEN
        ASM_SIMP_TAC[HECKEOPS_ITER]];
      MAP_EVERY X_GEN_TAC [`g1:complex->complex`; `g2:complex->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
      EXISTS_TAC `h:complex->complex` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(W':(complex->complex)->bool) SUBSET W` ASSUME_TAC THENL
   [EXPAND_TAC "W'" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `g:complex->complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FSPACE_UHP THEN
    EXISTS_TAC `ITER k (t:(complex->complex)->complex->complex) h` THEN
    ASM_SIMP_TAC[HECKEOPS_ITER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s g. Q s /\ g IN W' ==> s g IN (W':(complex->complex)->bool)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:(complex->complex)->complex->complex`;
                         `g:complex->complex`] THEN
    EXPAND_TAC "W'" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `heckeops N (s:(complex->complex)->complex->complex)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `(s:(complex->complex)->complex->complex) h` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `(s:(complex->complex)->complex->complex)
        (ITER k (t:(complex->complex)->complex->complex) h) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        HECKEOPS_UHP_EQ) THEN
      EXISTS_TAC `N:num` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        HECKEOPS_COMMUTE) THEN
      EXISTS_TAC `N:num` THEN ASM_SIMP_TAC[HECKEOPS_ITER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(?e. e IN W' /\ !z. z IN upper_halfplane
      ==> (f:complex->complex) z = e z)`
  ASSUME_TAC THENL
   [EXPAND_TAC "W'" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:complex->complex` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> ITER k (t:(complex->complex)->complex->complex) h z = Cx(&0)`
    ASSUME_TAC THENL
     [USE_THEN "kernel" MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `(t:(complex->complex)->complex->complex) f w` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
          HECKEOPS_UHP_EQ) THEN
        EXISTS_TAC `N:num` THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[COMPLEX_MUL_LZERO]];
      ALL_TAC] THEN
    UNDISCH_TAC
    `~(!z. z IN upper_halfplane ==> (f:complex->complex) z = Cx(&0))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!G. iorth (petersson0 N 2) W' G ==> CARD G <= m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IORTH_PROPER_SUBSPACE THEN
    MAP_EVERY EXISTS_TAC
     [`{f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`;
      `W:(complex->complex)->bool`; `f:complex->complex`] THEN
    ASM_SIMP_TAC[FSPACE_CUSP_GAMMA0; IPROD_PETERSSON0];
    ALL_TAC] THEN
  USE_THEN "ih" (MP_TAC o SPEC `W':(complex->complex)->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET_TRANS]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `f2:complex->complex`
     (X_CHOOSE_THEN `lam2:((complex->complex)->complex->complex)->complex`
       STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `u:(complex->complex)->complex->complex`
     STRIP_ASSUME_TAC)) THENL
   [DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`f2:complex->complex`;
      `lam2:((complex->complex)->complex->complex)->complex`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  DISJ2_TAC THEN
  EXISTS_TAC
   `\g. (u:(complex->complex)->complex->complex)
          (ITER k (t:(complex->complex)->complex->complex) g)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GAMMA0_HECKE_FAMILY_COMPOSE THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC GAMMA0_HECKE_FAMILY_ITER THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `heckerest N
        (\g. (u:(complex->complex)->complex->complex)
               (ITER k (t:(complex->complex)->complex->complex) g)) =
      ring_mul (gamma0_hecke_subring N Q) (heckerest N u)
               (ring_pow (gamma0_hecke_subring N Q) (heckerest N t) k)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GAMMA0_HECKE_SUBRING_POW; GAMMA0_HECKE_SUBRING_CLAUSES] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC HECKEREST_COMPOSE THEN
      ASM_SIMP_TAC[HECKEOPS_ITER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_IN_PRIME_IDEAL; RING_POW_IN_PRIME_IDEAL; RING_POW;
                 HECKEREST_IN_GAMMA0_HECKE_SUBRING];
    MAP_EVERY X_GEN_TAC [`g:complex->complex`; `z:complex`] THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "W'" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `g:complex->complex` THEN ASM_REWRITE_TAC[]]);;

let GAMMA0_HECKE_SUBRING_DELIGNE_SERRE = prove
 (`!N Q P. ~(N = 0) /\ gamma0_hecke_family N Q /\
           prime_ideal (gamma0_hecke_subring N Q) P
           ==> ?f. cusp_form 2 (congruence_subgroup_0 N) f /\
                   ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
                   (!x. x IN ring_carrier(gamma0_hecke_subring N Q)
                        ==> ?c. !z. z IN upper_halfplane ==> x f z = c * f z)
                            /\
                   (!x. x IN ring_carrier(gamma0_hecke_subring N Q) /\
                        hecke_eigenvalue x f = Cx(&0)
                        ==> x IN P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`;
                `P:((complex->complex)->complex->complex)->bool`]
         GAMMA0_HECKE_FAMILY_DELIGNE_SERRE_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(CARD (group_cosets modular_group (congruence_subgroup_0 N)) * 2) DIV 12 +
    1`;
    `{f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`]) THEN
  REWRITE_TAC[FSPACE_CUSP_GAMMA0; SUBSET_REFL; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        HECKEOPS_CUSP) THEN
      ASM_MESON_TAC[GAMMA0_HECKE_FAMILY_IN_HECKEOPS];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC IORTH_CARD_LE THEN
      MAP_EVERY EXISTS_TAC
       [`{f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`;
        `petersson0 N 2`;
        `{f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`] THEN
      ASM_SIMP_TAC[FSPACE_CUSP_GAMMA0; IPROD_PETERSSON0; FDIMLE_CUSP_GAMMA0;
                   SUBSET_REFL]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `f:complex->complex`
     (X_CHOOSE_THEN `lam:((complex->complex)->complex->complex)->complex`
       STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `u:(complex->complex)->complex->complex`
     STRIP_ASSUME_TAC)) THENL
   [EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_GAMMA0_HECKE_SUBRING; LEFT_IMP_EXISTS_THM;
                 IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    CONJ_TAC THEN
    MAP_EVERY X_GEN_TAC [`x:(complex->complex)->complex->complex`;
                         `s:(complex->complex)->complex->complex`] THEN
    DISCH_TAC THEN DISCH_THEN SUBST1_TAC THENL
     [EXISTS_TAC `(lam:((complex->complex)->complex->complex)->complex) s` THEN
      ASM_SIMP_TAC[HECKEREST_UHP];
      MP_TAC(SPECL [`heckerest N s`; `f:complex->complex`;
                    `(lam:((complex->complex)->complex->complex)->complex) s`]
             HECKE_EIGENVALUE) THEN
      ASM_SIMP_TAC[HECKEREST_UHP] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[]];
    UNDISCH_TAC `~(heckerest N u IN P)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    SUBGOAL_THEN `heckerest N u = ring_0 (gamma0_hecke_subring N Q)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GAMMA0_HECKE_SUBRING_CLAUSES] THEN
      SUBST1_TAC(SYM(SPEC `N:num` HECKEREST_ZERO)) THEN
      REWRITE_TAC[HECKEREST_EQ] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      ASM_SMT_TAC[prime_ideal; proper_ideal]]]);;

let GAMMA0_HECKE_SUBRING_LIFT = prove
 (`!N Q K (rho:((complex->complex)->complex->complex)->B).
        ~(N = 0) /\ gamma0_hecke_family N Q /\ integral_domain K /\
        ring_homomorphism (gamma0_hecke_subring N Q,K) rho
        ==> ?f hom. cusp_form 2 (congruence_subgroup_0 N) f /\
                    ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
                    (!x. x IN ring_carrier(gamma0_hecke_subring N Q)
                         ==> ?c. !z. z IN upper_halfplane ==> x f z = c * f z)
                             /\
                    ring_homomorphism
                     (subring_generated complex_ring
                       (IMAGE (\x. hecke_eigenvalue x f)
                              (ring_carrier(gamma0_hecke_subring N Q))),K)
                     hom /\
                    !x. x IN ring_carrier(gamma0_hecke_subring N Q)
                        ==> hom(hecke_eigenvalue x f) = rho x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`;
                 `ring_kernel(gamma0_hecke_subring N Q,K)
                    (rho:((complex->complex)->complex->complex)->B)`]
         GAMMA0_HECKE_SUBRING_DELIGNE_SERRE) THEN
  ASM_SIMP_TAC[PRIME_IDEAL_KERNEL_INTO_DOMAIN] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:complex->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_homomorphism (gamma0_hecke_subring N Q,complex_ring)
                      (\x. hecke_eigenvalue x f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GAMMA0_HECKE_SUBRING_CHARACTER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_EPIMORPHISM_FACTOR THEN
  ASM_REWRITE_TAC[ring_epimorphism] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `gamma0_hecke_subring N Q` THEN
    ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM; SUBRING_GENERATED;
                COMPLEX_RING_CLAUSES] THEN
    X_GEN_TAC `x:(complex->complex)->complex->complex` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:(complex->complex)->complex->complex` o
      check (fun th ->
        can (find_term ((=) `hecke_eigenvalue`)) (concl th))) THEN
    ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* When every prime factor of N lies in S, the family of                     *)
(* gamma0_hecke_algebra N S has no U_q, so the Petersson eigenbasis of the   *)
(* T_n with (n,N) = 1 diagonalizes it, and the Hecke algebra is reduced;     *)
(* the Deligne-Serre lemma for gamma0_hecke_algebra N S.                     *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_ALGEBRA_OPS_EIGEN = prove
 (`!N S f. (!q. prime q /\ q divides N ==> q IN S) /\
           cusp_form 2 (congruence_subgroup_0 N) f /\
           (!n. ~(n = 0) /\ coprime(n,N)
                ==> ?c. !z. z IN upper_halfplane ==> hecke n 2 f z = c * f z)
           ==> !s. gamma0_hecke_algebra_ops N S s
                   ==> ?c. !z. z IN upper_halfplane ==> s f z = c * f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. gamma0_hecke_algebra_ops N S s
        ==> gamma0_hecke_algebra_ops N S s /\
            ?c. !z. z IN upper_halfplane ==> s f z = c * f z`
  (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC gamma0_hecke_algebra_ops_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[gamma0_hecke_algebra_ops_RULES];
    EXISTS_TAC `Cx(&1)` THEN REWRITE_TAC[COMPLEX_MUL_LID];
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[gamma0_hecke_algebra_ops_RULES] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[PRIME_0]; ASM_SIMP_TAC[PRIME_COPRIME_EQ]];
    ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`s1:(complex->complex)->complex->complex`;
                         `s2:(complex->complex)->complex->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `c1:complex`))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `c2:complex`))) THEN
    ASM_SIMP_TAC[gamma0_hecke_algebra_ops_RULES] THEN
    EXISTS_TAC `c1 - c2:complex` THEN
    ASM_SIMP_TAC[COMPLEX_SUB_RDISTRIB];
    MAP_EVERY X_GEN_TAC [`s1:(complex->complex)->complex->complex`;
                         `s2:(complex->complex)->complex->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `c1:complex`))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `c2:complex`))) THEN
    ASM_SIMP_TAC[gamma0_hecke_algebra_ops_RULES] THEN
    SUBGOAL_THEN `heckeops N (s1:(complex->complex)->complex->complex)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_HECKE_ALGEBRA_OPS_HECKEOPS]; ALL_TAC] THEN
    EXISTS_TAC `c2 * c1:complex` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `(s1:(complex->complex)->complex->complex) (\w. c2 * f w) z` THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`N:num`; `s1:(complex->complex)->complex->complex`]
             HECKEOPS_UHP_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      MP_TAC(SPECL [`N:num`; `s1:(complex->complex)->complex->complex`]
             HECKEOPS_CMUL) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_ASSOC]]]);;

let GAMMA0_HECKE_ALGEBRA_REDUCED = prove
 (`!N S x k. ~(N = 0) /\ (!q. prime q /\ q divides N ==> q IN S) /\
             x IN ring_carrier(gamma0_hecke_algebra N S) /\
             ring_pow (gamma0_hecke_algebra N S) x k =
             ring_0 (gamma0_hecke_algebra N S)
             ==> x = ring_0 (gamma0_hecke_algebra N S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `x IN ring_carrier(gamma0_hecke_algebra N S)` THEN
  REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(complex->complex)->complex->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `heckeops N (s:(complex->complex)->complex->complex)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_HECKE_ALGEBRA_OPS_HECKEOPS]; ALL_TAC] THEN
  UNDISCH_TAC
   `ring_pow (gamma0_hecke_algebra N S) (heckerest N s) k =
    ring_0 (gamma0_hecke_algebra N S)` THEN
  REWRITE_TAC[gamma0_hecke_algebra] THEN
  ASM_SIMP_TAC[GAMMA0_HECKE_SUBRING_POW; GAMMA0_HECKE_ALGEBRA_OPS_FAMILY;
               GAMMA0_HECKE_SUBRING_CLAUSES] THEN
  SUBST1_TAC(SYM(SPEC `N:num` HECKEREST_ZERO)) THEN
  REWRITE_TAC[HECKEREST_EQ] THEN DISCH_THEN(LABEL_TAC "nil") THEN
  MP_TAC(SPECL [`N:num`; `2`] HECKE_EIGENBASIS_GAMMA0) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:(complex->complex)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "eig")
      (CONJUNCTS_THEN2 (K ALL_TAC)
        (CONJUNCTS_THEN2 (LABEL_TAC "span") (K ALL_TAC)))))) THEN
  SUBGOAL_THEN
   `!g z. g IN B /\ z IN upper_halfplane
          ==> (s:(complex->complex)->complex->complex) g z = Cx(&0)`
  (LABEL_TAC "zero") THENL
   [MAP_EVERY X_GEN_TAC [`g:complex->complex`; `w:complex`] THEN STRIP_TAC THEN
    USE_THEN "eig"
      (MP_TAC o C MATCH_MP (ASSUME `(g:complex->complex) IN B`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
      ASSUME_TAC)) THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`N:num`; `S:num->bool`; `g:complex->complex`]
           GAMMA0_HECKE_ALGEBRA_OPS_EIGEN) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s:(complex->complex)->complex->complex`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:complex` (LABEL_TAC "c")) THEN
    SUBGOAL_THEN `c = Cx(&0)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`N:num`; `s:(complex->complex)->complex->complex`;
                    `g:complex->complex`; `c:complex`]
             HECKEOPS_ITER_EIGEN) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN USE_THEN "c" ACCEPT_TAC;
                      ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`k:num`; `z0:complex`]) THEN
      USE_THEN "nil" (MP_TAC o C MATCH_MP
       (CONJ (ASSUME `cusp_form 2 (congruence_subgroup_0 N) g`)
             (ASSUME `(z0:complex) IN upper_halfplane`))) THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
      ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0] THEN MESON_TAC[];
      USE_THEN "c"
      (MP_TAC o C MATCH_MP (ASSUME `(w:complex) IN upper_halfplane`)) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN STRIP_TAC THEN
  USE_THEN "span"
    (MP_TAC o C MATCH_MP (ASSUME `cusp_form 2 (congruence_subgroup_0 N) f`))
    THEN
  DISCH_THEN(X_CHOOSE_TAC `d:(complex->complex)->complex`) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `(s:(complex->complex)->complex->complex)
      (\w. vsum B (\g. (d:(complex->complex)->complex) g * g w)) z` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`N:num`; `s:(complex->complex)->complex->complex`]
           HECKEOPS_UHP_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`;
    `{s:(complex->complex)->complex->complex | heckeops N s}`;
    `\s:(complex->complex)->complex->complex. s`;
    `s:(complex->complex)->complex->complex`;
    `\g:complex->complex. g`; `d:(complex->complex)->complex`;
    `B:(complex->complex)->bool`; `z:complex`] OPFAM_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FSPACE_CUSP_GAMMA0; OPFAM_HECKEOPS; IN_ELIM_THM] THEN
    USE_THEN "eig" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "zero" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0]);;
the_interface := mf_heckealgred_saved_interface;;
