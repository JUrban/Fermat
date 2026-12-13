(* ========================================================================= *)
(* Bases of Hecke eigenforms with nebentypus on Gamma1(N): the Hecke         *)
(* eigenvalue at a prime p not dividing N of a nonzero eigenform with        *)
(* nebentypus eps satisfies cnj lam = inv(eps p) * lam                       *)
(* (CUSP_FORM_CONJ_HECKE_EIGENVALUE_EQ_OF_HAS_NEBENTYPUS, by                 *)
(* EIGENVALUE_CHAR), and the cusp forms of weight k >= 1 on Gamma1(N) have a *)
(* finite basis of forms with a nebentypus that satisfy the q-coefficient    *)
(* Hecke relation at every prime p not dividing N                            *)
(* (CUSP_FORM_EXISTS_BASIS_HAS_NEBENTYPUS_QCOEFF_HECKE_EIGEN: the eigenbases *)
(* HECKE_EIGENBASIS_CHAR of the character spaces, joined by the character    *)
(* decomposition).                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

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
needs "FLT/mf_newform_level.ml";;
needs "FLT/mf_eisdim.ml";;

(* ------------------------------------------------------------------------- *)
(* Here k:num with 1 <= k. Local let: the Hecke eigenfunction given by the   *)
(* q-coefficient relation (a copy of the mf_nebeneigen.ml helper).           *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_CONJ_HECKE_EIGENVALUE_EQ_OF_HAS_NEBENTYPUS =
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
  prove
 (`!M k (g:complex->complex) (eps:num->complex) p lam.
     ~(M = 0) /\ 1 <= k /\ cusp_form k (congruence_subgroup_1 M) g /\
     dirichlet_character M eps /\ gamma1_has_nebentypus M k eps g /\
     ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\ prime p /\
         ~(p divides M) /\
     (!n. qcoefficient (&1) g (p * n) +
          eps p * Cx(&p) pow (k - 1) *
          (if p divides n then qcoefficient (&1) g (n DIV p) else Cx(&0)) =
          lam * qcoefficient (&1) g n)
     ==> cnj lam = inv(eps p) * lam`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(eps:num->complex) 1 = Cx(&1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p,M:num)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `~((eps:num->complex) p = Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
       ==> heckew eps p k (g:complex->complex) z = lam * g z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QH_EIGEN_FUN_W THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `lam = (eps:num->complex) p * cnj lam` MP_TAC THENL
   [MATCH_MP_TAC EIGENVALUE_CHAR THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `k:num`; `g:complex->complex`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_SMT_TAC[PRIME_IMP_NZ; GAMMA1_HAS_NEBENTYPUS_IFF_CHAR];
    UNDISCH_TAC `~((eps:num->complex) p = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]);;
