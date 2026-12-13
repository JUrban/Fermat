(* ========================================================================= *)
(* The Fricke-function orbit package (FRICKE_FUNCTION_ORBIT_PACKAGE). Write  *)
(* FR r s t for the Fricke function at the                                   *)
(* N-torsion point (r/N,s/N),                                                *)
(*   --(eisenstein_e 4 t * eisenstein_e 6 t / modular_discriminant t) /      *)
(*   Cx(&2592) * wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) / (Cx(&2) * Cx pi *   *)
(*   ii) pow 2                                                               *)
(* (r, s < N, (r,s) <> (0,0)), zeta = cexp(Cx(&2) * Cx pi * ii / Cx(&N))     *)
(* and K = ring_carrier(subfield_generated complex_ring {zeta}). Then        *)
(*   (1) klein_j is holomorphic on the upper half plane and klein_j *        *)
(*       Delta^m is bounded at infinity for some m;                          *)
(*   (2) each FR r s is holomorphic on the upper half plane and FR r s *     *)
(*       Delta^m is bounded at infinity for some m;                          *)
(*   (3) for N <> 0 there are P k i in K and M such that every FR r s t      *)
(*       (t in the upper half plane) is a root of the monic polynomial of    *)
(*       degree N^2 - 1 whose k-th coefficient (k < N^2 - 1) is the sum of   *)
(*       P k i * klein_j(t)^i over i in 0..M.                                *)
(* Top-level helpers (generic): FRICKE_ORBIT_CPRODUCT_EXPANSION (the         *)
(* coefficients of a finite product of the x - w s z, times D^CARD S, lie    *)
(* in a class closed under 0, 1, D, * and - holding every D * w s) and       *)
(* FRICKE_ORBIT_QCLASS (the N-periodic holomorphic functions bounded at      *)
(* infinity with q_N-coefficients in K contain the constants of K, are       *)
(* closed under * and - and contain every level one modular form with        *)
(* integer q-coefficients). The other helpers are local lets of the          *)
(* package theorem: SL2(Z) permutes the FR r s, so the                       *)
(* coefficients of the product over all (r,s) are SL2(Z) invariant, hence    *)
(* (LEVELONE_HAUPTMODUL_PACKAGE) polynomials in klein_j over K.              *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

needs "FLT/mf_wptorspkg.ml";;
needs "FLT/modcurve_hauptmodul.ml";;
needs "FLT/mf_frickeint.ml";;
needs "FLT/mf_levelnstruct.ml";;
needs "FLT/mf_structure.ml";;

let FRICKE_ORBIT_CPRODUCT_EXPANSION = prove
 (`!(P:(complex->complex)->bool) (D:complex->complex) (w:A->complex->complex) S.
        FINITE S /\
        P (\z. Cx(&0)) /\ P (\z. Cx(&1)) /\ P D /\
        (!f g. P f /\ P g ==> P (\z. f z * g z)) /\
        (!f g. P f /\ P g ==> P (\z. f z - g z)) /\
        (!s. s IN S ==> P (\z. D z * w s z))
        ==> ?a. a (CARD S) = (\z. Cx(&1)) /\
                (!k. CARD S < k ==> a k = (\z. Cx(&0))) /\
                (!k. P (\z. D z pow CARD S * a k z)) /\
                (!x z. cproduct S (\s. x - w s z) =
                       vsum (0..CARD S) (\k. a k z * x pow k))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f /\ g ==> h <=>
                         b /\ c /\ d /\ e /\ f ==> a ==> g ==> h`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    EXISTS_TAC `\k:num z:complex. if k = 0 then Cx(&1) else Cx(&0)` THEN
    REWRITE_TAC[CARD_CLAUSES; CPRODUCT_CLAUSES; complex_pow; COMPLEX_MUL_LID;
                NUMSEG_SING; VSUM_SING; COMPLEX_MUL_RID] THEN
    SIMP_TAC[ARITH_RULE `0 < k ==> ~(k = 0)`] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:A`; `S:A->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP ih (CONJUNCT2 th)) THEN
    STRIP_ASSUME_TAC(CONJUNCT1 th))) THEN
  ASM_SIMP_TAC[CARD_CLAUSES] THEN
  ABBREV_TAC `n = CARD(S:A->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(a:num->complex->complex) (SUC n) = (\z. Cx(&0))`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC
   `\k z. (if k = 0 then Cx(&0) else (a:num->complex->complex) (k - 1) z) -
          w (t:A) z * a k z` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[NOT_SUC; SUC_SUB1] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(k = 0) /\ n < k - 1 /\ n < k` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
    X_GEN_TAC `k:num` THEN
    SUBGOAL_THEN
     `(P:(complex->complex)->bool)
      (\z. D z pow n *
           (if k = 0 then Cx(&0) else (a:num->complex->complex) (k - 1) z))`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\z. D z pow SUC n *
           ((if k = 0 then Cx(&0) else (a:num->complex->complex) (k - 1) z) -
            w (t:A) z * a k z)) =
      (\z. (\z. D z * (D z pow n *
                (if k = 0 then Cx(&0) else a (k - 1) z))) z -
           (\z. (D z * w t z) * (D z pow n * a k z)) z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; complex_pow] THEN
      X_GEN_TAC `z:complex` THEN
      SPEC_TAC(`if k = 0 then Cx(&0) else (a:num->complex->complex) (k - 1) z`,
               `u:complex`) THEN
      SPEC_TAC(`(D:complex->complex) z pow n`,`r:complex`) THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REPEAT(FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC;
                  CHANGED_TAC(REWRITE_TAC[ETA_AX]);
                  FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN CONJ_TAC)]);
    MAP_EVERY X_GEN_TAC [`x:complex`; `z:complex`] THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
    MP_TAC(ISPECL [`n:num`; `\k. (a:num->complex->complex) k z`;
                   `(w:A->complex->complex) t z`; `x:complex`]
           VSUM_MUL_LINEAR_FACTOR) THEN
    ASM_REWRITE_TAC[]]);;
