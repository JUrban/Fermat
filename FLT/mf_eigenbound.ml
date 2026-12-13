(* ========================================================================= *)
(* The strict trivial bound for the Hecke eigenvalues of weight-2 cusp forms *)
(* on Gamma0(N), and its corollary: a_p^2 <> (1 + p)^2 for a normalized      *)
(* eigenform of weight 2 on Gamma0(N), p prime, p not dividing N.            *)
(*                                                                           *)
(* The corollary follows from an analytic bound. A normalized eigenform is   *)
(* gamma0_normalized_eigenform N 2 f (mf_heckealgeigen.ml) and a_p is        *)
(* qcoefficient (&1) f p; N <> 0 is not a hypothesis: ~(p divides N) implies *)
(* it (DIVIDES_0).                                                           *)
(*                                                                           *)
(*   HECKE_PRIME_EIGENVALUE_NORM_LT_GAMMA0: if T_p f = c f for a nonzero     *)
(*   cusp form f of weight 2 on Gamma0(N), N <> 0, p prime (p | N is         *)
(*   allowed), then norm c < p + 1. The function phi(z) = Im z * norm(f z)   *)
(*   attains its maximum on the upper half plane: each value phi(z) is       *)
(*   phi(r w) for w in the fundamental domain and r in a finite set of       *)
(*   coset representatives, the images of the part Im w <= b of the          *)
(*   domain form a compact set, and above b phi is small by the decay at     *)
(*   the cusps. By HNF_PRIME, Im z * norm(T_p f z) is at most                *)
(*   phi(p z) + sum_{b<p} phi((z + b) / p), so norm c >= p + 1 forces        *)
(*   phi(p z0) = phi(z0) at a maximum z0; then phi(p^n z0) = phi(z0) for     *)
(*   all n, against the decay of phi at infinity.                            *)
(*   GAMMA0_NORMALIZED_EIGENFORM_QCOEFF_PRIME_NORM_LT: norm(a_p) < p + 1.    *)
(*   CUSP_FORM_QCOEFF_SQ_NE_ONE_ADD_SQ_OF_IS_NORMALIZED_EIGENFORM: the       *)
(*   corollary.                                                              *)
(* No new constant.                                                          *)
(* ========================================================================= *)

needs "FLT/mf_heckealgeigen.ml";;

(* ------------------------------------------------------------------------- *)
(* The strict trivial bound for the T_p eigenvalues of a nonzero cusp        *)
(* form of weight 2 on Gamma0(N), any prime p.                               *)
(* ------------------------------------------------------------------------- *)

let HECKE_PRIME_EIGENVALUE_NORM_LT_GAMMA0 = prove
 (`!(N:num) (p:num) (f:complex->complex) (c:complex).
        ~(N = 0) /\ prime p /\ cusp_form 2 (congruence_subgroup_0 N) f /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        (!z. z IN upper_halfplane ==> hecke p 2 f z = c * f z)
        ==> norm c < &p + &1`,
  let sqrt_eq = prove
   (`!(a:real) (c:real) (d:real) (b:real).
               &0 < a ==> &0 < c ==> &0 <= d ==> &0 <= b ==>
               b pow 2 * a pow 2 = d pow 2 * c pow 2 ==> c * d = a * b`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= (x:real) /\ &0 <= (y:real) /\ abs x = abs y ==> x = y`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_EQ_SQUARE_ABS;
                 REAL_POW_MUL] THEN
    ASM_REAL_ARITH_TAC) in
  let phi_moebius = prove
   (`!A (f:complex->complex) w.
          A IN group_carrier modular_group /\ w IN upper_halfplane
          ==> Im(fractional_linear A w) * norm(f(fractional_linear A w)) =
              Im w * norm(modular_slash (&2) A f w)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < Im(fractional_linear A w)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
      MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[SL2Z_DET_POS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`2`; `A:mat2`; `f:complex->complex`; `w:complex`]
      NORM_SLASH_SL2Z_PET) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `modular_slash (&2) A f w` NORM_POS_LE) THEN
    MP_TAC(ISPEC `(f:complex->complex)(fractional_linear A w)` NORM_POS_LE)
    THEN
    UNDISCH_TAC `&0 < Im(fractional_linear A w)` THEN
    UNDISCH_TAC `w IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    MATCH_ACCEPT_TAC sqrt_eq) in
  let fdom_rep0 = prove
   (`!N k (f:complex->complex) z.
          cusp_form k (congruence_subgroup_0 N) f /\ z IN upper_halfplane
          ==> ?r w. r IN group_carrier modular_group /\
              r IN
                  IMAGE (g0rep N)
                      (group_cosets modular_group (congruence_subgroup_0 N)) /\
                    w IN modular_fundamental_domain /\
                    norm(f z) pow 2 * Im z pow k =
                    norm(modular_slash (&k) r f w) pow 2 * Im w pow k`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `z:complex` MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `A:mat2` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`N:num`; `mat2_adj A`] G0REP_COSET) THEN
    ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z] THEN
    ABBREV_TAC `r =
        g0rep N (right_coset modular_group (congruence_subgroup_0 N)
      (mat2_adj A))` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `g:mat2` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `fractional_linear A z IN upper_halfplane` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`r:mat2`; `fractional_linear A z`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "r" THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_SIMP_TAC[RIGHT_COSET_IN_GAMMA0_COSETS; MAT2_ADJ_IN_SL2Z];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:num`; `mat2_adj A`; `f:complex->complex`;
                   `fractional_linear A z`] NORM_SLASH_SL2Z_PET) THEN
    ASM_SIMP_TAC[MAT2_ADJ_IN_SL2Z; MOEBIUS_ADJ_INVERSE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SLASH_MUL; SL2Z_DET_POS] THEN
    MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[SL2Z_DET_POS] THEN
    X_GEN_TAC `v:complex` THEN DISCH_TAC THEN
    UNDISCH_TAC `cusp_form k (congruence_subgroup_0 N) f` THEN
    REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult] THEN
    DISCH_THEN(MP_TAC o SPECL [`g:mat2`; `v:complex`] o CONJUNCT1 o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID]) in
  let fdom_rep = prove
   (`!N (f:complex->complex).
          ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) f
          ==> ?R M. FINITE R /\ R SUBSET group_carrier modular_group /\
                    !z. z IN upper_halfplane
                        ==> ?r w. r IN R /\ w IN modular_fundamental_domain /\
                                  Im z * norm(f z) =
                                  Im(fractional_linear r w) *
                                      norm(f(fractional_linear r w)) /\
                                  (Im z * norm(f z)) pow 2 * Im w pow 2 <= M`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `2`; `f:complex->complex`]
      CUSP_FORM_GAMMA0_SLASH_FDOM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o GEN `A:mat2` o SPECL [`A:mat2`; `4`]) THEN
    DISCH_THEN(X_CHOOSE_TAC `MA:mat2->real` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    ABBREV_TAC `R =
        group_carrier modular_group INTER
            IMAGE (g0rep N)
                (group_cosets modular_group (congruence_subgroup_0 N))` THEN
    SUBGOAL_THEN `FINITE(R:mat2->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "R" THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE (g0rep N)
          (group_cosets modular_group (congruence_subgroup_0 N))` THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0;
                   INTER_SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`MA:mat2->real`; `R:mat2->bool`]
      UPPER_BOUND_FINITE_SET_REAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
    MAP_EVERY EXISTS_TAC [`R:mat2->bool`; `M:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "R" THEN REWRITE_TAC[INTER_SUBSET]; ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `2`; `f:complex->complex`; `z:complex`]
      fdom_rep0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:mat2` (X_CHOOSE_THEN `w:complex`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`r:mat2`; `w:complex`] THEN
    SUBGOAL_THEN `(r:mat2) IN R` ASSUME_TAC THENL
     [EXPAND_TAC "R" THEN ASM_REWRITE_TAC[IN_INTER]; ALL_TAC] THEN
    SUBGOAL_THEN `w IN upper_halfplane` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `Im z * norm((f:complex->complex) z) =
         Im w * norm(modular_slash (&2) r f w)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SYM o check (is_eq o concl)) THEN
      MP_TAC(ISPEC `modular_slash (&2) r f w` NORM_POS_LE) THEN
      MP_TAC(ISPEC `(f:complex->complex) z` NORM_POS_LE) THEN
      UNDISCH_TAC `z IN upper_halfplane` THEN
      UNDISCH_TAC `w IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE] THEN MATCH_ACCEPT_TAC sqrt_eq;
      ALL_TAC] THEN
    ASM_SIMP_TAC[phi_moebius] THEN
    SUBGOAL_THEN
     `(Im w * norm(modular_slash (&2) r f w)) pow 2 * Im w pow 2 =
      norm(modular_slash (&2) r f w) pow 2 * Im w pow 4`
    SUBST1_TAC THENL [CONV_TAC REAL_RING; ALL_TAC] THEN
    ASM_MESON_TAC[REAL_LE_TRANS]) in
  let phi_cont = prove
   (`!(f:complex->complex) s.
          f continuous_on s
          ==> (lift o (\z. Im z * norm(f z))) continuous_on s`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[o_DEF; LIFT_CMUL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_LIFT_NORM_COMPOSE; o_DEF; IM_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT THEN
    REWRITE_TAC[DIMINDEX_2] THEN ARITH_TAC) in
  let fdom_compact = prove
   (`!b. compact {w | w IN modular_fundamental_domain /\ Im w <= b}`,
    GEN_TAC THEN
    SUBGOAL_THEN
     `{w | w IN modular_fundamental_domain /\ Im w <= b} =
      {z | abs(Re z) <= &1 / &2 /\ &1 / &2 <= Im z /\ Im z <= b} INTER
      (UNIV DIFF ball(vec 0,&1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; IN_DIFF; IN_UNIV;
                  IN_BALL_0] THEN
      X_GEN_TAC `w:complex` THEN EQ_TAC THEN STRIP_TAC THENL
       [MP_TAC(SPEC `w:complex` MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF) THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `w IN modular_fundamental_domain` THEN
        REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN
        ASM_REAL_ARITH_TAC;
        REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC COMPACT_INTER_CLOSED THEN
      REWRITE_TAC[COMPACT_FDOM_BOX; GSYM OPEN_CLOSED; OPEN_BALL]]) in
  let arith_lemma = prove
   (`!(g1:real) (M:real) (b:real) (t:real) (y:real).
          &0 < g1 /\ &1 <= b /\ M < g1 pow 2 * b /\ b < t /\
                  y pow 2 * t pow 2 <= M ==> y < g1`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (t:real) pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= ((t:real) - &1) * t` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(g1:real) pow 2 * b <= g1 pow 2 * t pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(y:real) pow 2 < g1 pow 2` MP_TAC THENL
     [FIRST_ASSUM(fun th ->
        ONCE_REWRITE_TAC[GSYM(MATCH_MP REAL_LT_RMUL_EQ th)]) THEN
      ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_LT_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC) in
  let max_gen = prove
   (`!(g:complex->real) R M z1.
          FINITE R /\ R SUBSET group_carrier modular_group /\
              (lift o g) continuous_on upper_halfplane /\
          (!z. z IN upper_halfplane
               ==> ?r w. r IN R /\ w IN modular_fundamental_domain /\
                   g z = g(fractional_linear r w) /\
                         g z pow 2 * Im w pow 2 <= M) /\
          z1 IN upper_halfplane /\ &0 < g z1
          ==> ?z0. z0 IN upper_halfplane /\ !z. z IN upper_halfplane
              ==> g z <= g z0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `z1:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r1:mat2` (X_CHOOSE_THEN `w1:complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC))))) THEN
    SUBGOAL_THEN `!r. r IN (R:mat2->bool)
        ==> &0 < ring_matrix_det integer_ring r` ASSUME_TAC THENL
     [UNDISCH_TAC `(R:mat2->bool) SUBSET group_carrier modular_group` THEN
      REWRITE_TAC[SUBSET] THEN MESON_TAC[SL2Z_DET_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (g:complex->real) z1 pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP REAL_ARCH) THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num` o SPEC `M:real`) THEN
    ABBREV_TAC `(b:real) = &n + &1` THEN
    SUBGOAL_THEN `&1 <= b /\ M < (g:complex->real) z1 pow 2 * b`
     STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "b" THEN
      MATCH_MP_TAC(REAL_ARITH
       `!(a:real) (M:real) (n:real). &0 < a /\ &0 <= n /\ M < n * a
          ==> &1 <= n + &1 /\ M < a * (n + &1)`) THEN
      ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
    ABBREV_TAC
     `C =
         UNIONS
             {IMAGE (fractional_linear r)
              {w | w IN modular_fundamental_domain /\ Im w <= b} |
                  r IN R}` THEN
    SUBGOAL_THEN `!r w. r IN R /\ w IN modular_fundamental_domain /\ Im w <= b
        ==> fractional_linear r w IN C`
     ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "C" THEN
      REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC] THEN
      EXISTS_TAC `r:mat2` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(C:complex->bool) SUBSET upper_halfplane` ASSUME_TAC THENL
     [EXPAND_TAC "C" THEN REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `r:mat2` THEN DISCH_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MP_TAC MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE THEN
        REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `compact(C:complex->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "C" THEN MATCH_MP_TAC COMPACT_UNIONS THEN
      REWRITE_TAC[SIMPLE_IMAGE; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[FINITE_IMAGE] THEN
      X_GEN_TAC `r:mat2` THEN DISCH_TAC THEN
      MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
      REWRITE_TAC[fdom_compact] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
        MP_TAC(SPEC `r:mat2` HOLOMORPHIC_ON_MOEBIUS) THEN
        ASM_SIMP_TAC[ETA_AX];
        MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `modular_fundamental_domain` THEN
        REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
        SET_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`g:complex->real`; `C:complex->bool`]
      CONTINUOUS_ATTAINS_SUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
        EXISTS_TAC `fractional_linear r1 w1` THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL [`(g:complex->real) z1`; `M:real`; `b:real`;
                       `Im w1`; `(g:complex->real) z1`] arith_lemma) THEN
        ASM_REWRITE_TAC[REAL_LT_REFL];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `upper_halfplane` THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `z0:complex` THEN CONJ_TAC THENL
     [MP_TAC(ASSUME `(C:complex->bool) SUBSET upper_halfplane`) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!z:complex. z IN upper_halfplane
          ==> ?r w. r IN R /\ w IN modular_fundamental_domain /\
                    (g:complex->real) z = g(fractional_linear r w) /\
                    g z pow 2 * Im w pow 2 <= M` THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:mat2` (X_CHOOSE_THEN `w:complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC))))) THEN
    DISJ_CASES_TAC(REAL_ARITH `Im w <= b \/ b < Im w`) THENL
     [SUBGOAL_THEN `(g:complex->real)(fractional_linear r w) <=
      g z0` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`(g:complex->real) z1`; `M:real`; `b:real`; `Im w`;
                     `(g:complex->real) z`] arith_lemma) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(g:complex->real)(fractional_linear r1 w1) <=
          g z0` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL [`(g:complex->real) z1`; `M:real`; `b:real`;
                       `Im w1`; `(g:complex->real) z1`] arith_lemma) THEN
        ASM_REWRITE_TAC[REAL_LT_REFL];
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]]) in
  let phi_max = prove
   (`!N (f:complex->complex).
          ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) f /\
          ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
          ==> ?z0. z0 IN upper_halfplane /\ &0 < Im z0 * norm(f z0) /\
                   !z. z IN upper_halfplane
                       ==> Im z * norm(f z) <= Im z0 * norm(f z0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `z1:complex` STRIP_ASSUME_TAC o
      REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
    SUBGOAL_THEN `&0 < Im z1 * norm((f:complex->complex) z1)` ASSUME_TAC
    THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE; COMPLEX_NORM_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:complex->complex) continuous_on
        upper_halfplane` ASSUME_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      UNDISCH_TAC `cusp_form 2 (congruence_subgroup_0 N) (f:complex->complex)`
      THEN
      SIMP_TAC[CUSP_FORM_ALT; cusp_form_mult]; ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `f:complex->complex`] fdom_rep) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:mat2->bool`
     (X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`\z. Im z * norm((f:complex->complex) z)`;
                   `R:mat2->bool`; `M:real`; `z1:complex`] max_gen) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[phi_cont] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC o BETA_RULE) THEN
    EXISTS_TAC `z0:complex` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `Im z1 * norm((f:complex->complex) z1)` THEN
    ASM_SIMP_TAC[]) in
  let hnf_phi = prove
   (`!n (M:mat2) (f:complex->complex) z.
          ~(n = 0) /\ M IN hecke_matrices n
          ==> &n * Im z * norm(modular_slash (&2) M f z) =
              Im(fractional_linear M z) * norm(f(fractional_linear M z))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_HECKE_MATRICES] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` (X_CHOOSE_THEN `d:num`
       (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM)
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    REWRITE_TAC[SLASH_HNF_APPLY; FRACTIONAL_LINEAR_MAT2; int_of_num_th;
                COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_POW;
                COMPLEX_NORM_CX; REAL_ABS_NUM; IM_HNF_MOEBIUS;
                GSYM REAL_OF_NUM_MUL] THEN
    SUBGOAL_THEN `~(&d:real = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD) in
  let hecke_phi = prove
   (`!n (f:complex->complex) z.
          ~(n = 0) /\ z IN upper_halfplane
          ==> Im z * norm(hecke n 2 f z) <=
              sum (hecke_matrices n)
                  (\M. Im(fractional_linear M z) *
                   norm(f(fractional_linear M z)))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[hecke] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[COMPLEX_POW_1; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                REAL_ABS_NUM] THEN
    SUBGOAL_THEN
     `sum (hecke_matrices n)
         (\M. Im(fractional_linear M z) * norm((f:complex->complex)
                        (fractional_linear M z))) =
      sum (hecke_matrices n)
          (\M. (Im z * &n) * norm(modular_slash (&2) M f z))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(SPECL [`n:num`; `M:mat2`; `f:complex->complex`; `z:complex`]
        hnf_phi) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[SUM_LMUL; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      UNDISCH_TAC `z IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REAL_ARITH_TAC;
      MP_TAC(ISPECL
             [`\M. modular_slash (&2) M (f:complex->complex) z`;
              `hecke_matrices n`]
        VSUM_NORM) THEN
      ASM_SIMP_TAC[FINITE_HECKE_MATRICES]]) in
  let phi_decay = prove
   (`!N (f:complex->complex).
          ~(N = 0) /\ cusp_form 2 (congruence_subgroup_0 N) f
          ==> ?M. !z. z IN upper_halfplane /\ &1 <= Im z
                      ==> (Im z * norm(f z)) pow 2 * Im z pow 2 <= M`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
           [`N:num`; `2`; `f:complex->complex`;
            `(ring_matrix_1 integer_ring:mat2)`; `4`]
      CUSP_FORM_GAMMA0_SLASH_FDOM_POW) THEN
    ASM_REWRITE_TAC[MAT2_ID_IN_SL2Z; SLASH_ID] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:real` THEN DISCH_TAC THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n u. integer n /\ u IN upper_halfplane
            ==> (f:complex->complex)(u + Cx n) = f u`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:complex->complex`; `&1:real`]
        PERIODIC_INTEGER_MULTIPLE) THEN
      REWRITE_TAC[REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL [`2`; `N:num`; `\A:mat2. Cx(&1)`;
                           `f:complex->complex`; `u:complex`]
        MODULAR_FORM_MULT_PERIODIC_1) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CUSP_FORM_MULT_IMP_MODULAR_FORM_MULT THEN
      ASM_REWRITE_TAC[GSYM CUSP_FORM_ALT];
      ALL_TAC] THEN
    ABBREV_TAC `w = z + Cx(--floor(Re z + &1 / &2))` THEN
    SUBGOAL_THEN `(f:complex->complex) w = f z` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[INTEGER_NEG; FLOOR]; ALL_TAC] THEN
    SUBGOAL_THEN `Im w = Im z /\ abs(Re w) <= &1 / &2` STRIP_ASSUME_TAC
    THENL
     [EXPAND_TAC "w" THEN
      REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; REAL_ADD_RID] THEN
      MP_TAC(SPEC `Re z + &1 / &2` FLOOR) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `w IN modular_fundamental_domain` ASSUME_TAC THENL
     [REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `w:complex` COMPLEX_NORM_GE_RE_IM) THEN
      UNDISCH_TAC `Im w = Im z` THEN UNDISCH_TAC `&1 <= Im z` THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(Im z * norm((f:complex->complex) z)) pow 2 * Im z pow 2 =
      norm(f z) pow 2 * Im z pow 4`
    SUBST1_TAC THENL [CONV_TAC REAL_RING; REWRITE_TAC[]]) in
  let eq_step = prove
   (`!p (f:complex->complex) c z.
          prime p /\ z IN upper_halfplane /\ &0 < Im z * norm(f z) /\
          (!u. u IN upper_halfplane ==> Im u * norm(f u) <= Im z * norm(f z))
              /\
          hecke p 2 f z = c * f z /\ &p + &1 <= norm c
          ==> Cx(&p) * z IN upper_halfplane /\
              Im(Cx(&p) * z) * norm(f(Cx(&p) * z)) = Im z * norm(f z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN `!M. M IN hecke_matrices p
        ==> fractional_linear M z IN upper_halfplane` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HNF_DET_POS THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):mat2) z =
        Cx(&p) * z`
     ASSUME_TAC THENL
     [REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_of_num_th; COMPLEX_MUL_LZERO;
                  COMPLEX_ADD_LID; COMPLEX_ADD_RID; COMPLEX_DIV_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `Cx(&p) * z IN upper_halfplane` ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM) THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[HNF_PRIME; IN_INSERT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `Im(Cx(&p) * z) * norm((f:complex->complex)(Cx(&p) * z)) <=
      Im z * norm(f z)` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(&p + &1) * (Im z * norm((f:complex->complex) z)) <=
      norm(c:complex) * (Im z * norm(f z))` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `sum (upmats p) (\M. Im(fractional_linear M z) * norm((f:complex->complex)
                           (fractional_linear M z))) <=
                               &p * (Im z * norm(f z))`
    ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `&(CARD(upmats p)) * (Im z * norm((f:complex->complex) z))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_BOUND THEN ASM_SIMP_TAC[FINITE_UPMATS] THEN
        X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
        FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
        MP_TAC(SPEC `p:num` UPMATS_SUBSET_HNF) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        REWRITE_TAC[REAL_OF_NUM_LE; upmats] THEN
        TRANS_TAC LE_TRANS `CARD {b:num | b < p}` THEN
        SIMP_TAC[CARD_IMAGE_LE; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LE_REFL]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `norm(c:complex) * (Im z * norm((f:complex->complex) z)) <=
      sum (hecke_matrices p)
          (\M. Im(fractional_linear M z) * norm(f(fractional_linear M z)))`
    MP_TAC THENL
     [MP_TAC(SPECL [`p:num`; `f:complex->complex`; `z:complex`]
        hecke_phi) THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_MUL] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[HNF_PRIME; SUM_CLAUSES; FINITE_UPMATS] THEN
    COND_CASES_TAC THEN ASM_REAL_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `f:complex->complex`] phi_max) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`N:num`; `f:complex->complex`] phi_decay) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` (LABEL_TAC "decay")) THEN
  REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. Cx(&p pow n) * z0 IN upper_halfplane /\
        Im(Cx(&p pow n) * z0) *
        norm((f:complex->complex)(Cx(&p pow n) * z0)) =
        Im z0 * norm(f z0)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[real_pow; COMPLEX_MUL_LID];
      POP_ASSUM STRIP_ASSUME_TAC THEN
      REWRITE_TAC[real_pow; CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
      MP_TAC(ISPECL [`p:num`; `f:complex->complex`; `c:complex`;
                     `Cx(&p pow n) * z0`] eq_step) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (Im z0 * norm((f:complex->complex) z0)) pow 2`
   ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP REAL_ARCH) THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num` o SPEC `M:real`) THEN
  SUBGOAL_THEN
   `&1 <= (&k:real) + &1 /\
    M < (Im z0 * norm((f:complex->complex) z0)) pow 2 * (&k + &1)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `!(a:real) (M:real) (n:real). &0 < a /\ &0 <= n /\ M < n * a
        ==> &1 <= n + &1 /\ M < a * (n + &1)`) THEN
    ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 < (&p:real)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`&p:real`; `(&k + &1) / Im z0`] REAL_ARCH_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `&k + &1 < &p pow n * Im z0` ASSUME_TAC THENL
   [UNDISCH_TAC `(&k + &1) / Im z0 < &p pow n` THEN
    MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
    MATCH_MP_TAC REAL_LT_LDIV_EQ THEN ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num` o
    check (is_forall o concl)) THEN
  USE_THEN "decay" (MP_TAC o SPEC `Cx(&p pow n) * z0`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IM_MUL_CX] THEN MP_TAC(SPEC `k:num` REAL_POS) THEN
    UNDISCH_TAC `&k + &1 < &p pow n * Im z0` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IM_MUL_CX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Im z0 * norm((f:complex->complex) z0)`; `M:real`;
                 `(&k:real) + &1`; `&p pow n * Im z0`;
                 `Im z0 * norm((f:complex->complex) z0)`] arith_lemma) THEN
  ASM_REWRITE_TAC[REAL_LT_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Normalized eigenforms: norm(a_p) < p + 1 for p prime, p not | N.          *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_NORMALIZED_EIGENFORM_QCOEFF_PRIME_NORM_LT = prove
 (`!(N:num) (p:num) (f:complex->complex).
        prime p /\ ~(p divides N) /\ gamma0_normalized_eigenform N 2 f
        ==> norm(qcoefficient (&1) f p) < &p + &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((p:num) divides N)` THEN
    ASM_REWRITE_TAC[DIVIDES_0]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GAMMA0_NORMALIZED_EIGENFORM_NONZERO) THEN
  MP_TAC(ISPECL [`N:num`; `2`; `f:complex->complex`]
    GAMMA0_NORMALIZED_EIGENFORM_IFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `p:num`; `f:complex->complex`;
                 `qcoefficient (&1) (f:complex->complex) p`]
    HECKE_PRIME_EIGENVALUE_NORM_LT_GAMMA0) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ASM_MESON_TAC[PRIME_COPRIME_EQ];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* a_p^2 <> (1 + p)^2, as the corollary.                                     *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_QCOEFF_SQ_NE_ONE_ADD_SQ_OF_IS_NORMALIZED_EIGENFORM = prove
 (`!(N:num) (p:num) (f:complex->complex).
        prime p /\ ~(p divides N) /\ gamma0_normalized_eigenform N 2 f
        ==> ~(qcoefficient (&1) f p pow 2 = (Cx(&1) + Cx(&p)) pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP GAMMA0_NORMALIZED_EIGENFORM_QCOEFF_PRIME_NORM_LT) THEN
  REWRITE_TAC[GSYM CX_ADD] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX] THEN
  MATCH_MP_TAC REAL_LT_IMP_NE THEN MATCH_MP_TAC REAL_POW_LT2 THEN
  REWRITE_TAC[NORM_POS_LE; ARITH_EQ] THEN
  MP_TAC(SPEC `p:num` REAL_POS) THEN
  UNDISCH_TAC `norm(qcoefficient (&1) (f:complex->complex) p) < &p + &1` THEN
  REAL_ARITH_TAC);;
