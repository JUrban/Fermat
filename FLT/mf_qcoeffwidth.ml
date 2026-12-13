(* ======================================================================= *)
(* q-expansions on the upper half-plane: two periodic holomorphic          *)
(* functions bounded at infinity with the same q-coefficients agree on     *)
(* the upper half-plane; the q-coefficients at width M h from those at     *)
(* width h; the q-expansion of E6 by divisor sums; E4 and E6 as forms on   *)
(* Gamma1(M) with integral q-expansions.                                   *)
(* ======================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

needs "FLT/mf_etaunit.ml";;
needs "FLT/mf_structure.ml";;

(* ----------------------------------------------------------------------- *)
(* The width h expansion of QCOEFF is unique (QCOEFF_UNIQUE); at width M h *)
(* it is the sparse series in nome (&M * h) z, whose M-th power is         *)
(* nome h z.                                                               *)
(* ----------------------------------------------------------------------- *)

let QCOEFF_NAT_MUL_WIDTH =
  let sparse_vsum =
    prove
     (`!a w M n. ~(M = 0)
                  ==> vsum(0..n) (\k. (if M divides k then a(k DIV M) else
                      Cx(&0)) * w pow k) =
                      vsum(0..n DIV M) (\j. a j * (w pow M) pow j)`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `vsum {k | k IN 0..n
          /\ M divides k} (\k. a(k DIV M) * (w:complex) pow k)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[VSUM_RESTRICT_SET] THEN MATCH_MP_TAC VSUM_EQ THEN
        X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
        ALL_TAC] THEN
      SUBGOAL_THEN `{k | k IN 0..n
          /\ M divides k} = IMAGE (\j. M * j) (0..n DIV M)` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; divides;
           LE_0] THEN
        ASM_SIMP_TAC[LE_RDIV_EQ] THEN X_GEN_TAC `k:num` THEN EQ_TAC THENL
         [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
             `j:num` SUBST_ALL_TAC)) THEN
          EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
          DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 SUBST1_TAC
              ASSUME_TAC)) THEN
          CONJ_TAC THENL [ASM_REWRITE_TAC[]; EXISTS_TAC `j:num` THEN
              REWRITE_TAC[]]];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_NUMSEG; EQ_MULT_LCANCEL]; DISCH_THEN
          SUBST1_TAC] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[o_THM; DIV_MULT; COMPLEX_POW_POW]) in
  let sparse_sums =
    prove
     (`!a w M l. ~(M = 0) /\ ((\n. a n * (w pow M) pow n) sums l) (from 0)
                  ==> ((\n. (if M divides n then a(n DIV M) else Cx(&0)) * w
                      pow n) sums l) (from 0)`,
      REPEAT GEN_TAC THEN REWRITE_TAC[sums; FROM_0; INTER_UNIV] THEN
          STRIP_TAC THEN
      ASM_SIMP_TAC[sparse_vsum] THEN
      REWRITE_TAC[LIM_SEQUENTIALLY] THEN BETA_TAC THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o REWRITE_RULE[LIM_SEQUENTIALLY])
          THEN
      ASM_REWRITE_TAC[] THEN BETA_TAC THEN
      DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `M * N:num` THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[LE_RDIV_EQ]) in
  let qnome_pow =
    prove
     (`!h M z. ~(h = &0) /\ ~(M = 0) ==> nome (&M * h) z pow M = nome h z`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[nome; GSYM CEXP_N; CX_MUL] THEN
          AP_TERM_TAC THEN
      SUBGOAL_THEN `~(Cx(&M) = Cx(&0)) /\ ~(Cx h = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]) in
  prove
   (`!h f M. &0 < h /\ f holomorphic_on upper_halfplane /\
             (!z. z IN upper_halfplane ==> f(z + Cx h) = f z) /\
             bounded_at_infinity f /\ ~(M = 0)
             ==> !n. qcoefficient (&M * h) f n =
                     if M divides
                         n then qcoefficient h f (n DIV M) else Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!m z. z IN upper_halfplane
        ==> (f:complex->complex)(z + Cx(&m * h)) = f z` ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[REAL_MUL_LZERO; COMPLEX_ADD_RID;
         GSYM REAL_OF_NUM_SUC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID; CX_ADD;
          COMPLEX_ADD_ASSOC] THEN
      SUBGOAL_THEN `z + Cx(&m * h) IN upper_halfplane` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID] THEN
           ASM_MESON_TAC[IN_UPPER_HALFPLANE];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&M * h) f =
         (\n. if M divides n then qcoefficient h f (n DIV M) else
         Cx(&0))`
     (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC QCOEFF_UNIQUE THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC sparse_sums THEN
    ASM_SIMP_TAC[qnome_pow; REAL_LT_IMP_NZ] THEN
    MP_TAC(ISPECL [`h:real`; `f:complex->complex`] QCOEFF) THEN
        ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]);;
