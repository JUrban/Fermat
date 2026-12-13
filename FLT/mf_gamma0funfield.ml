(* ========================================================================= *)
(* The function field of X_0(n). A holomorphic function f on the upper       *)
(* half plane, invariant under Gamma0(n), with q^m f(g z) bounded at         *)
(* infinity for every g in SL2(Z), is a rational function of j(n z) and      *)
(* j(z):                                                                     *)
(*                                                                           *)
(*   f z * Q(j(n z), j(z)) = P(j(n z), j(z))   on the upper half-plane,      *)
(*                                                                           *)
(* for polynomials P and Q, Q(j(n z), j(z)) not identically zero             *)
(* (GAMMA0_FUNCTION_FIELD); conversely j(n z) is invariant under             *)
(* Gamma0(n).                                                                *)
(*                                                                           *)
(*   hnf_coset_rep, HNF_COSET_REP, GAMMA0_INVARIANT_HNFREP and               *)
(*   HNF_COSET_REP_ACT.                                                      *)
(*                                                                           *)
(*   GAMMA0_CONJ_PERMUTE, VSUM_CPRODUCT_DELETE_PERMUTE, gamma0_lagrange,     *)
(*   GAMMA0_LAGRANGE_INVARIANT, HOLOMORPHIC_ON_MOEBIUS_COMPOSE and           *)
(*   GAMMA0_LAGRANGE_EXPANSION.                                              *)
(*                                                                           *)
(*   GAMMA0_LAGRANGE_POLY_J, GAMMA0_LAGRANGE_AT_JN, GAMMA0_DN_NONZERO,       *)
(*   GAMMA0_FUNCTION_FIELD and JINV_MUL_GAMMA0_INVARIANT.                    *)
(*                                                                           *)
(* Proofs. The conjugates f(rep_M z) over the cosets (M in hnf_prim n) and   *)
(* the j(M z) are permuted by z -> A z, so the Lagrange polynomial           *)
(* sum_M f(rep_M z) prod_(M' /= M) (x - j(M' z)) has invariant coefficients  *)
(* with a pole of bounded order at the cusp, which are polynomials in j. At  *)
(* x = j(n z) it is f(z) D_n(z),                                             *)
(* D_n(z) = prod_(M /= diag(n,1)) (j(n z) - j(M z)), and D_n itself is the   *)
(* case f = 1; D_n is nonzero on the ball of JINV_HNF_PRIM_GENERIC.          *)
(* ========================================================================= *)

needs "FLT/mf_modpolymin.ml";;
let mf_gamma0funfield_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Coset representatives: for M in hnf_prim n, hnf_coset_rep n M is a g in   *)
(* SL2(Z) with hnfrep n (diag(n,1) g) = M (the identity for M = diag(n,1)).  *)
(* For f invariant under Gamma0(n), f(g z) = f(g' z) when g, g' have the     *)
(* same hnfrep (the same right coset of Gamma0(n)), and                      *)
(* hnfrep n (diag(n,1) rep_M A) = hact n A M.                                *)
(* ------------------------------------------------------------------------- *)

let hnf_coset_rep = new_definition
 `hnf_coset_rep n M =
    if M = ring_mat2 (&n) (&0) (&0) (&1) then ring_matrix_1 integer_ring
    else @g. g IN group_carrier modular_group /\
             hnfrep n
                 (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1))
                  g) = M`;;

let HNF_COSET_REP = prove
 (`!n M. ~(n = 0) /\ M IN hnf_prim n
         ==> hnf_coset_rep n M IN group_carrier modular_group /\
             hnfrep n
                 (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1))
                                (hnf_coset_rep n M)) = M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[hnf_coset_rep] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_RID] THEN
    SUBGOAL_THEN `ring_matrix_1 integer_ring IN
        group_carrier modular_group` ASSUME_TAC THENL
     [REWRITE_TAC[INTEGER_MATRIX_1_MAT2; IN_MODULAR_GROUP_MAT2] THEN
      INT_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HNFREP_UNIQUE THEN
    EXISTS_TAC `(ring_matrix_1 integer_ring:mat2)` THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_LID] THEN
    MP_TAC(SPEC `n:num` HNF_PRIM_DIAG) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[HNF_PRIM_SUBSET; SUBSET];
    CONV_TAC SELECT_CONV THEN MATCH_MP_TAC DIAG_HNFREP_SURJ THEN
    ASM_REWRITE_TAC[]]);;

let GAMMA0_INVARIANT_HNFREP = prove
 (`!n (f:complex->complex) g g' z.
        ~(n = 0) /\
        (!A z. A IN congruence_subgroup_0 n /\ z IN upper_halfplane
         ==> f(fractional_linear A z) = f z) /\
        g IN group_carrier modular_group /\
            g' IN group_carrier modular_group /\ z IN upper_halfplane /\
        hnfrep n
            (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1)) g) =
        hnfrep n
            (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1)) g')
        ==> f(fractional_linear g z) = f(fractional_linear g' z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `g:mat2`; `g':mat2`] DIAG_HNFREP_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
         [`modular_group`; `congruence_subgroup_0 n`; `g:mat2`; `g':mat2`]
    RIGHT_COSET_EQ) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; SL2Z_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[group_div; SL2Z_GROUP] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (g':mat2) = &1 /\
      ring_matrix_det integer_ring (g:mat2) = &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(g:mat2) IN group_carrier modular_group` THEN
    UNDISCH_TAC `(g':mat2) IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fractional_linear g z =
       fractional_linear (ring_matrix_mul integer_ring g (mat2_adj g'))
           (fractional_linear g' z)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
           [`ring_matrix_mul integer_ring (g:mat2) (mat2_adj g')`; `g':mat2`;
            `z:complex`]
      FRACTIONAL_LINEAR_MUL_POS) THEN
    ASM_SIMP_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_LEFT;
                 INTEGER_MATRIX_MUL_RID;
                 INTEGER_MATRIX_DET_MUL; MAT2_DET_ADJ] THEN
    ANTS_TAC THENL [INT_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

let HNF_COSET_REP_ACT = prove
 (`!n A M. ~(n = 0) /\ A IN group_carrier modular_group /\ M IN hnf_prim n
           ==> hnfrep n
               (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1))
                           (ring_matrix_mul integer_ring (hnf_coset_rep n M)
                            A)) =
               hact n A M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `M:mat2`] HNF_COSET_REP) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `g = hnf_coset_rep n M` THEN STRIP_TAC THEN
  MP_TAC(SPECL
         [`n:num`; `ring_matrix_mul integer_ring
          (ring_mat2 (&n) (&0) (&0) (&1):mat2) (g:mat2)`] HNFREP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INTEGER_MATRIX_DET_MAT2] THEN
    UNDISCH_TAC `(g:mat2) IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `(M:mat2) IN hecke_matrices n` ASSUME_TAC THENL
   [ASM_MESON_TAC[HNF_PRIM_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `A:mat2`; `M:mat2`] HACT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h':mat2` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC HNFREP_UNIQUE THEN
  EXISTS_TAC `ring_matrix_mul integer_ring (h:mat2) (h':mat2)` THEN
  ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z] THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The conjugates f(rep_M z) and the values j(M z) are permuted by z -> A z  *)
(* (A in SL2(Z)) through hact n A, so the Lagrange polynomial                *)
(* gamma0_lagrange n f x z = sum_M f(rep_M z) prod_(M' /= M) (x - j(M' z))   *)
(* is invariant in z.                                                        *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_CONJ_PERMUTE = prove
 (`!n (f:complex->complex) A M z.
        ~(n = 0) /\
        (!A z. A IN congruence_subgroup_0 n /\ z IN upper_halfplane
         ==> f(fractional_linear A z) = f z) /\
        A IN group_carrier modular_group /\ M IN hnf_prim n /\
            z IN upper_halfplane
        ==> f(fractional_linear (hnf_coset_rep n M) (fractional_linear A z)) =
            f(fractional_linear (hnf_coset_rep n (hact n A M)) z) /\
            klein_j(fractional_linear M (fractional_linear A z)) =
                klein_j(fractional_linear (hact n A M) z)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`n:num`; `M:mat2`] HNF_COSET_REP) THEN
    MP_TAC(SPECL [`n:num`; `hact n A M`] HNF_COSET_REP) THEN
    ASM_SIMP_TAC[HACT_PRIM] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring(hnf_coset_rep n M) = &1 /\
        ring_matrix_det integer_ring (A:mat2) = &1`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `hnf_coset_rep n M IN group_carrier modular_group` THEN
      UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `fractional_linear (hnf_coset_rep n M) (fractional_linear A z) =
      fractional_linear (ring_matrix_mul integer_ring (hnf_coset_rep n M) A) z`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC GAMMA0_INVARIANT_HNFREP THEN EXISTS_TAC `n:num` THEN
    ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; HNF_COSET_REP_ACT];
    MATCH_MP_TAC JINV_MOEBIUS_HACT THEN
    ASM_MESON_TAC[HNF_PRIM_SUBSET; SUBSET]]);;

let VSUM_CPRODUCT_DELETE_PERMUTE = prove
 (`!(s:A->bool) f (G:A->complex) (H:A->complex).
        FINITE s /\ IMAGE f s = s /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> vsum s (\x. G(f x) * cproduct (s DELETE x) (\y. H(f y))) =
            vsum s (\x. G x * cproduct (s DELETE x) H)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`f:A->A`; `\x. (G:A->complex) x * cproduct (s DELETE x) H`;
                 `s:A->bool`] VSUM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `s DELETE (f:A->A) x = IMAGE f (s DELETE x)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:A->A`; `s:A->bool`; `x:A`] IMAGE_DELETE_INJ_ALT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->A`; `H:A->complex`; `s DELETE (x:A)`]
    CPRODUCT_IMAGE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_DELETE]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]);;

let gamma0_lagrange = new_definition
 `gamma0_lagrange n (f:complex->complex) x z =
    vsum (hnf_prim n)
     (\M. f(fractional_linear (hnf_coset_rep n M) z) *
          cproduct (hnf_prim n DELETE M)
              (\M'. x - klein_j(fractional_linear M' z)))`;;

let GAMMA0_LAGRANGE_INVARIANT = prove
 (`!n (f:complex->complex) x A z.
        ~(n = 0) /\
        (!A z. A IN congruence_subgroup_0 n /\ z IN upper_halfplane
         ==> f(fractional_linear A z) = f z) /\
        A IN group_carrier modular_group /\ z IN upper_halfplane
        ==> gamma0_lagrange n f x (fractional_linear A z) =
            gamma0_lagrange n f x z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gamma0_lagrange] THEN
  TRANS_TAC EQ_TRANS
   `vsum (hnf_prim n)
     (\M. f(fractional_linear (hnf_coset_rep n (hact n A M)) z) *
          cproduct (hnf_prim n DELETE M)
            (\M'. x - klein_j(fractional_linear (hact n A M') z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`n:num`; `f:complex->complex`; `A:mat2`; `M:mat2`;
                  `z:complex`] GAMMA0_CONJ_PERMUTE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    X_GEN_TAC `M':mat2` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n:num`; `f:complex->complex`; `A:mat2`; `M':mat2`;
                  `z:complex`] GAMMA0_CONJ_PERMUTE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REFL_TAC;
    MP_TAC(ISPECL [`hnf_prim n`; `hact n A`;
                   `\N.
                       (f:complex->complex)(fractional_linear
                           (hnf_coset_rep n N) z)`;
                   `\N. x - klein_j(fractional_linear N z)`]
      VSUM_CPRODUCT_DELETE_PERMUTE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_HNF_PRIM; HACT_PERMUTES_PRIM] THEN
      ASM_MESON_TAC[HACT_INJ; HNF_PRIM_SUBSET; SUBSET];
      REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Expanding the products (CPRODUCT_SUB_EXPANSION), the coefficients of the  *)
(* Lagrange polynomial in x are holomorphic with a pole of bounded order at  *)
(* the cusp.                                                                 *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_ON_MOEBIUS_COMPOSE = prove
 (`!(f:complex->complex) g.
        f holomorphic_on upper_halfplane /\ &0 < ring_matrix_det integer_ring g
        ==> (\z. f(fractional_linear g z)) holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. (f:complex->complex)(fractional_linear g z)) = f o (\z.
    fractional_linear g z)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_MOEBIUS] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]);;

let GAMMA0_LAGRANGE_EXPANSION = prove
 (`!n (f:complex->complex) m.
        ~(n = 0) /\ f holomorphic_on upper_halfplane /\
        (!g. g IN group_carrier modular_group
             ==> bounded_at_infinity
                  (\z. nome (&1) z pow m * f(fractional_linear g z)))
        ==> ?l. (!k. l k holomorphic_on upper_halfplane /\
                     bounded_at_infinity
                      (\z. nome (&1) z pow (m + n * (dedekind_psi n - 1)) *
                           l k z)) /\
                (!x z. gamma0_lagrange n f x z =
                       vsum (0..dedekind_psi n - 1) (\k. l k z * x pow k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!M. M IN hnf_prim n
        ==> ?a. (!k. a k holomorphic_on upper_halfplane /\
                     bounded_at_infinity
                      (\z. nome (&1) z pow (n * (dedekind_psi n - 1)) *
                           a k z)) /\
                (!x z. cproduct (hnf_prim n DELETE M)
                         (\M'. x - klein_j(fractional_linear M' z)) =
                       vsum (0..dedekind_psi n - 1) (\k. a k z * x pow k))`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `CARD(hnf_prim n DELETE M) = dedekind_psi n - 1`
     (SUBST1_TAC o SYM) THENL
     [ASM_SIMP_TAC[CARD_DELETE; FINITE_HNF_PRIM; CARD_HNF_PRIM_DEDEKIND_PSI];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`n:num`; `\M':mat2 z. klein_j(fractional_linear M' z)`;
                   `hnf_prim n DELETE M`] CPRODUCT_SUB_EXPANSION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_DELETE; FINITE_HNF_PRIM; IN_DELETE] THEN
      X_GEN_TAC `M':mat2` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(M':mat2) IN hecke_matrices n` ASSUME_TAC THENL
       [ASM_MESON_TAC[HNF_PRIM_SUBSET; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <
          ring_matrix_det integer_ring(M':mat2)` ASSUME_TAC THENL
       [MATCH_MP_TAC HNF_DET_POS THEN EXISTS_TAC `n:num` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_JINV_MOEBIUS; BOUNDED_AT_INFINITY_JINV_HNF];
      MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `a:mat2->num->complex->complex`) THEN
  SUBGOAL_THEN
   `!M. M IN hnf_prim n
        ==> (\z. (f:complex->complex)(fractional_linear (hnf_coset_rep n M) z))
            holomorphic_on upper_halfplane /\
            bounded_at_infinity
             (\z. nome (&1) z pow m *
              f(fractional_linear (hnf_coset_rep n M) z))`
  ASSUME_TAC THENL
   [X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `M:mat2`] HNF_COSET_REP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_MOEBIUS_COMPOSE; SL2Z_DET_POS];
    ALL_TAC] THEN
  EXISTS_TAC
   `\k z. vsum (hnf_prim n)
            (\M. (f:complex->complex)(fractional_linear (hnf_coset_rep n M) z)
             *
                 (a:mat2->num->complex->complex) M k z)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\M z. (f:complex->complex)(fractional_linear (hnf_coset_rep n M) z) *
               (a:mat2->num->complex->complex) M k z`;
        `upper_halfplane`; `hnf_prim n`] HOLOMORPHIC_ON_VSUM) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_HNF_PRIM] THEN X_GEN_TAC `M:mat2` THEN
      DISCH_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      ASM_SIMP_TAC[ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\z. nome (&1) z pow (m + n * (dedekind_psi n - 1)) *
           vsum (hnf_prim n)
            (\M. (f:complex->complex)(fractional_linear (hnf_coset_rep n M) z)
             *
                 (a:mat2->num->complex->complex) M k z)) =
      (\z. vsum (hnf_prim n)
            (\M.
             (nome (&1) z pow m * f(fractional_linear (hnf_coset_rep n M) z)) *
                 (nome (&1) z pow (n * (dedekind_psi n - 1)) * a M k z)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_HNF_PRIM] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[COMPLEX_POW_ADD] THEN
      REWRITE_TAC[COMPLEX_MUL_AC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\M z. (nome (&1) z pow m *
              (f:complex->complex)(fractional_linear (hnf_coset_rep n M) z)) *
             (nome (&1) z pow (n * (dedekind_psi n - 1)) *
              (a:mat2->num->complex->complex) M k z)`;
      `hnf_prim n`] BOUNDED_AT_INFINITY_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_HNF_PRIM] THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[gamma0_lagrange] THEN
  TRANS_TAC EQ_TRANS
   `vsum (hnf_prim n)
     (\M. (f:complex->complex)(fractional_linear (hnf_coset_rep n M) z) *
          vsum (0..dedekind_psi n - 1)
           (\k. (a:mat2->num->complex->complex) M k z * x pow k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG;
               FINITE_HNF_PRIM] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhs o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN ASM_SIMP_TAC[FINITE_HNF_PRIM] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients are invariant level-one modular functions, hence         *)
(* polynomials in j (LEVEL_ONE_MODULAR_FUNCTION_POLY_J); at x = j(n z) only  *)
(* the term M = diag(n,1) survives, f(z) D_n(z).                             *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_LAGRANGE_POLY_J = prove
 (`!n (f:complex->complex) m.
        ~(n = 0) /\ f holomorphic_on upper_halfplane /\
        (!A z. A IN congruence_subgroup_0 n /\ z IN upper_halfplane
         ==> f(fractional_linear A z) = f z) /\
        (!g. g IN group_carrier modular_group
             ==> bounded_at_infinity
                  (\z. nome (&1) z pow m * f(fractional_linear g z)))
        ==> ?c. !x z. z IN upper_halfplane
                      ==> gamma0_lagrange n f x z =
                          vsum (0..dedekind_psi n - 1)
                           (\k. vsum (0..m + n * (dedekind_psi n - 1))
                                  (\i. c k i * klein_j z pow i) * x pow k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `f:complex->complex`; `m:num`]
    GAMMA0_LAGRANGE_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num->complex->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "exp"))) THEN
  SUBGOAL_THEN
   `!k A z. k <= dedekind_psi n - 1 /\ A IN group_carrier modular_group /\
       z IN upper_halfplane
            ==> l k (fractional_linear A z) = (l:num->complex->complex) k z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`dedekind_psi n - 1`;
      `\k. (l:num->complex->complex) k (fractional_linear A z) - l k z`]
     COMPLEX_POLYFUN_EQ_0) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:complex` THEN
      REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
      SIMP_TAC[VSUM_SUB; FINITE_NUMSEG] THEN
      USE_THEN "exp" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[COMPLEX_SUB_0] THEN
      MATCH_MP_TAC GAMMA0_LAGRANGE_INVARIANT THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
      ASM_REWRITE_TAC[IN_NUMSEG; LE_0; COMPLEX_SUB_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k <= dedekind_psi n - 1
        ==> ?c. !z. z IN upper_halfplane
                    ==> (l:num->complex->complex) k z =
                        vsum (0..m + n * (dedekind_psi n - 1))
                         (\i. c i * klein_j z pow i)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM LEVEL_ONE_MODULAR_FUNCTION_POLY_J] THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->num->complex` THEN
  DISCH_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[]);;

let GAMMA0_LAGRANGE_AT_JN = prove
 (`!n (f:complex->complex) z.
        ~(n = 0) /\ z IN upper_halfplane
        ==> gamma0_lagrange n f (klein_j(Cx(&n) * z)) z =
            f z * cproduct (hnf_prim n DELETE ring_mat2 (&n) (&0) (&0) (&1))
                    (\M. klein_j(Cx(&n) * z) -
                     klein_j(fractional_linear M z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gamma0_lagrange] THEN
  MP_TAC(SPEC `n:num` HNF_PRIM_DIAG) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `fractional_linear (ring_mat2 (&n) (&0) (&0) (&1):mat2) z =
      Cx(&n) * z`
  ASSUME_TAC THENL
   [REWRITE_TAC[MOEBIUS_HNF] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum (hnf_prim n)
     (\M. if M = (ring_mat2 (&n) (&0) (&0) (&1):mat2)
          then f z *
              cproduct (hnf_prim n DELETE (ring_mat2 (&n) (&0) (&0) (&1):mat2))
                       (\M. klein_j(Cx(&n) * z) -
                        klein_j(fractional_linear M z))
          else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[hnf_coset_rep; FRACTIONAL_LINEAR_ID];
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
      ASM_SIMP_TAC[CPRODUCT_EQ_0; FINITE_DELETE; FINITE_HNF_PRIM] THEN
      EXISTS_TAC `(ring_mat2 (&n) (&0) (&0) (&1):mat2)` THEN
      ASM_REWRITE_TAC[IN_DELETE; COMPLEX_SUB_REFL] THEN ASM_MESON_TAC[]];
    ASM_REWRITE_TAC[VSUM_DELTA]]);;

(* ------------------------------------------------------------------------- *)
(* The function field of X_0(n): f D_n is a polynomial in j(n z), j(z), and  *)
(* so is D_n (the case f = 1), which is not identically zero; conversely     *)
(* j(n z) is invariant under Gamma0(n).                                      *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_DN_NONZERO = prove
 (`!n. ~(n = 0)
       ==> ?z. z IN upper_halfplane /\
               ~(cproduct (hnf_prim n DELETE ring_mat2 (&n) (&0) (&0) (&1))
                   (\M. klein_j(Cx(&n) * z) - klein_j(fractional_linear M z)) =
                       Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` JINV_HNF_PRIM_GENERIC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:complex` (X_CHOOSE_THEN `r:real`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `z0:complex` THEN
  SUBGOAL_THEN `(z0:complex) IN upper_halfplane` ASSUME_TAC THENL
   [UNDISCH_TAC `ball(z0:complex,r) SUBSET upper_halfplane` THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  SUBGOAL_THEN `fractional_linear (ring_mat2 (&n) (&0) (&0) (&1):mat2) z0 =
      Cx(&n) * z0`
  ASSUME_TAC THENL
   [REWRITE_TAC[MOEBIUS_HNF] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_EQ_0; FINITE_DELETE; FINITE_HNF_PRIM; NOT_EXISTS_THM;
               IN_DELETE; COMPLEX_SUB_0] THEN
  X_GEN_TAC `M:mat2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`z0:complex`; `(ring_mat2 (&n) (&0) (&0) (&1):mat2)`; `M:mat2`] o
   check (is_forall o concl)) THEN
  ASM_SIMP_TAC[CENTRE_IN_BALL; HNF_PRIM_DIAG] THEN ASM_MESON_TAC[]);;

let GAMMA0_FUNCTION_FIELD = prove
 (`!n (f:complex->complex) m.
        ~(n = 0) /\ f holomorphic_on upper_halfplane /\
        (!A z. A IN congruence_subgroup_0 n /\ z IN upper_halfplane
         ==> f(fractional_linear A z) = f z) /\
        (!g. g IN group_carrier modular_group
             ==> bounded_at_infinity
                  (\z. nome (&1) z pow m * f(fractional_linear g z)))
        ==> ?c d. (!z. z IN upper_halfplane
                       ==> f z *
                           vsum (0..dedekind_psi n - 1)
                            (\k. vsum (0..n * (dedekind_psi n - 1))
                                   (\i. d k i * klein_j z pow i) *
                                 klein_j(Cx(&n) * z) pow k) =
                           vsum (0..dedekind_psi n - 1)
                            (\k. vsum (0..m + n * (dedekind_psi n - 1))
                                   (\i. c k i * klein_j z pow i) *
                                 klein_j(Cx(&n) * z) pow k)) /\
                  (?z. z IN upper_halfplane /\
                       ~(vsum (0..dedekind_psi n - 1)
                          (\k. vsum (0..n * (dedekind_psi n - 1))
                                 (\i. d k i * klein_j z pow i) *
                               klein_j(Cx(&n) * z) pow k) = Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `f:complex->complex`; `m:num`]
    GAMMA0_LAGRANGE_POLY_J) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->complex` (LABEL_TAC "c")) THEN
  MP_TAC(SPECL [`n:num`; `\z:complex. Cx(&1)`; `0`]
    GAMMA0_LAGRANGE_POLY_J) THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; ADD_CLAUSES; complex_pow;
                  COMPLEX_MUL_LID; BOUNDED_AT_INFINITY_CONST] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->num->complex` (LABEL_TAC "d")) THEN
  MAP_EVERY EXISTS_TAC [`c:num->num->complex`; `d:num->num->complex`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "d" (MP_TAC o SPECL [`klein_j(Cx(&n) * z)`; `z:complex`]) THEN
    REMOVE_THEN "c" (MP_TAC o SPECL [`klein_j(Cx(&n) * z)`; `z:complex`]) THEN
    ASM_SIMP_TAC[GAMMA0_LAGRANGE_AT_JN; COMPLEX_MUL_LID] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN REFL_TAC;
    MP_TAC(SPEC `n:num` GAMMA0_DN_NONZERO) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "d" (MP_TAC o SPECL [`klein_j(Cx(&n) * z)`; `z:complex`]) THEN
    ASM_SIMP_TAC[GAMMA0_LAGRANGE_AT_JN; COMPLEX_MUL_LID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]]);;

let JINV_MUL_GAMMA0_INVARIANT = prove
 (`!n A z. ~(n = 0) /\ A IN congruence_subgroup_0 n /\ z IN upper_halfplane
           ==> klein_j(Cx(&n) * fractional_linear A z) = klein_j(Cx(&n) * z)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o check (fun th -> is_comb(concl th) &&
      fst(strip_comb(concl th)) = `(divides):int->int->bool`)) THEN
  MP_TAC(SPECL [`(ring_mat2 a (&n * b) e d:mat2)`; `Cx(&n) * z`]
         KLEIN_J_FRACTIONAL_LINEAR) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_MODULAR_GROUP_MAT2; IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(a:int) * d - b * (&n * e) = &1` THEN CONV_TAC INT_RING;
      MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ; GSYM IN_UPPER_HALFPLANE]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC] THEN
  MP_TAC(SPECL [`(ring_mat2 a b (&n * e) d:mat2)`; `z:complex`]
         JFAC_NONZERO_UHP) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; AUTOMORPHY_FACTOR_MAT2] THEN
  ANTS_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_mul_th; int_of_num_th; CX_MUL] THEN
  CONV_TAC COMPLEX_FIELD);;
the_interface := mf_gamma0funfield_saved_interface;;
