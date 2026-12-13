(* ========================================================================= *)
(* Valuation subrings over a DVR: each one is the localization of the        *)
(* integral closure at a prime, with the residue degree computed in the      *)
(* residue field. Let O be a DVR with maximal ideal m, L a field with O      *)
(* inside it, R the integral closure of O in L, a Dedekind domain with       *)
(* fraction field L, and W a valuation subring of L that contains O and      *)
(* keeps m nonunits. Let red be a ring map from W onto K inside a field Om   *)
(* whose kernel is the nonunits of W, and K0 the image of O. Then the        *)
(* nonunits of W in R form a nonzero prime P of R over m, W is the           *)
(* localization of R at P, K0 lies in K and the residue degree of P over m   *)
(* is the degree of K over K0.                                               *)
(* ========================================================================= *)

needs "ANT/valuation_ring.ml";;
needs "ANT/prime_split.ml";;
needs "FLT/integralfinite.ml";;
needs "FLT/dedekindnorm.ml";;

(* O is inside L by a ring monomorphism h from O into L, the                 *)
(* fraction field L of R is stated as ring_carrier (subfield_generated L R)  *)
(* = ring_carrier L, and the valuation subring at P is written inline as the *)
(* localization {a / b | a, b in R, b not in P} inside L, as in              *)
(* valuationtr.ml. The residue fields are given as subfields K0 and K of one *)
(* field Om (K0 the image of O, K the image of W under red), and the inertia *)
(* degree is compared with the degree of K over K0. Proof: P is the          *)
(* contraction of the maximal ideal of W (prime, over m, nonzero), W is the  *)
(* localization by the uniqueness lemma of valuationtr.ml, R / P maps onto K *)
(* since every b in R outside P is invertible modulo P, and the tower law    *)
(* with RESIDUE_DEGREE_QUOTIENT_RING gives the degree (local copies of the   *)
(* valuationtr.ml lemmas).                                                   *)
let DVR_VALUATION_SUBRING_EQ_AT_PRIME_AND_INERTIA_DEG_EQ_FINRANK =
    let l_ff = prove
     (`!(E:B ring) (R:B->bool).
         field E /\ R subring_of E /\
         ring_carrier (subfield_generated E R) = ring_carrier E
         ==> ring_carrier (subring_generated E R) = R /\
             field_of_fractions (subring_generated E R,E) I`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      SUBGOAL_THEN `subfield_generated E (R:B->bool) = E` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[SUBFIELD_GENERATED_EQ]; ALL_TAC] THEN
      MP_TAC(ISPECL [`E:B ring`; `R:B->bool`]
          FIELD_OF_FRACTIONS_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[]) in
    let l_w = prove
     (`!(E:B ring) (R:B->bool) (P:B->bool) (W:B->bool).
         field E /\ R subring_of E /\
         ring_carrier (subfield_generated E R) = ring_carrier E /\
         dedekind_domain (subring_generated E R) /\
         prime_ideal (subring_generated E R) P /\ ~(P = {ring_0 E}) /\
         W = {x:B | x IN ring_carrier E /\
                    ?a b. a IN R /\ b IN R /\ ~(b IN P) /\ x = ring_div E a b}
         ==> W = {x:B | x IN ring_carrier E /\
                        (x = ring_0 E \/
                         &0 <= dedekind_valuation (subring_generated E R,E) I P
                             x)} /\
             DVR (subring_generated E W)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`E:B ring`; `R:B->bool`] l_ff) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(P = {ring_0 (subring_generated E (R:B->bool))})`
          ASSUME_TAC THENL
       [ASM_REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_0 E IN (P:B->bool)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`subring_generated E (R:B->bool)`; `P:B->bool`]
           IN_RING_IDEAL_0) THEN
        ANTS_TAC THENL
         [UNDISCH_TAC `prime_ideal (subring_generated E (R:B->bool)) P` THEN
          SIMP_TAC[prime_ideal; proper_ideal];
          REWRITE_TAC[SUBRING_GENERATED]];
        ALL_TAC] THEN
      SUBGOAL_THEN `!b:B. b IN R ==> b IN ring_carrier E` ASSUME_TAC THENL
       [UNDISCH_TAC `(R:B->bool) subring_of (E:B ring)` THEN
        SIMP_TAC[subring_of; SUBSET]; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
        ASM_CASES_TAC `(x:B) IN ring_carrier E` THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`subring_generated E (R:B->bool)`; `E:B ring`; `I:B->B`;
                       `P:B->bool`; `x:B`] DEDEKIND_VALUATION_POS) THEN
        ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
        EQ_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
        MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN STRIP_TAC THEN
        MAP_EVERY EXISTS_TAC [`a:B`; `b:B`] THEN ASM_REWRITE_TAC[] THEN
        (SUBGOAL_THEN `~(b:B = ring_0 E) /\ b IN ring_carrier E /\ a IN
            ring_carrier E`
         STRIP_ASSUME_TAC THENL
          [ASM_SIMP_TAC[] THEN DISCH_TAC THEN
           UNDISCH_TAC `~((b:B) IN P)` THEN ASM_REWRITE_TAC[];
           ALL_TAC]) THENL
         [SUBGOAL_THEN `ring_unit E (b:B)` ASSUME_TAC THENL
           [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
          REWRITE_TAC[ring_div] THEN
          MP_TAC(ISPECL [`E:B ring`; `b:B`; `ring_mul E a (ring_inv E (b:B))`]
            RING_MUL_SYM) THEN
          ASM_SIMP_TAC[RING_MUL; RING_INV] THEN DISCH_THEN SUBST1_TAC THEN
          ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV;
              RING_MUL_RID];
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_EQ_MUL THEN
          ASM_REWRITE_TAC[]];
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC DEDEKIND_VALUATION_RING_DVR
            THEN
        ASM_REWRITE_TAC[]]) in
    let l_mdiv = prove
     (`!(E:B ring) a b.
         field E /\ a IN ring_carrier E /\ b IN ring_carrier E /\ ~(b = ring_0
             E)
         ==> ring_mul E b (ring_div E a b) = a`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_unit E (b:B)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
      REWRITE_TAC[ring_div] THEN
      MP_TAC(ISPECL [`E:B ring`; `b:B`; `ring_mul E a (ring_inv E (b:B))`]
        RING_MUL_SYM) THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RID])
         in
    let l_unit = prove
     (`!(E:B ring) (R:B->bool) (P:B->bool) (W:B->bool).
         field E /\ R subring_of E /\ W subring_of E /\
         prime_ideal (subring_generated E R) P /\
         W = {x:B | x IN ring_carrier E /\
                    ?a b. a IN R /\ b IN R /\ ~(b IN P) /\ x = ring_div E a b}
         ==> R SUBSET W /\
             !r. r IN R ==> (ring_unit (subring_generated E W) r <=> ~(r IN
                 P))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_carrier (subring_generated E (R:B->bool)) = R /\
                    ring_carrier (subring_generated E (W:B->bool)) = W`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
          ALL_TAC] THEN
      SUBGOAL_THEN `!x:B. x IN R ==> x IN ring_carrier E` ASSUME_TAC THENL
       [UNDISCH_TAC `(R:B->bool) subring_of (E:B ring)` THEN
        SIMP_TAC[subring_of; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_1 E IN (R:B->bool)` ASSUME_TAC THENL
       [UNDISCH_TAC `(R:B->bool) subring_of (E:B ring)` THEN
           SIMP_TAC[subring_of]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(P:B->bool) SUBSET R /\ ring_0 E IN P /\ ~(ring_1 E IN P) /\
        (!x y:B. x IN R /\ y IN P ==> ring_mul E x y IN P) /\
        (!x y:B. x IN R /\ y IN R /\ ring_mul E x y IN P ==> x IN P \/ y IN P)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `prime_ideal (subring_generated E (R:B->bool)) P` THEN
        ASM_REWRITE_TAC[prime_ideal; proper_ideal; ring_ideal;
            SUBRING_GENERATED] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN UNDISCH_TAC `(P:B->bool) PSUBSET R` THEN
        ASM_REWRITE_TAC[PSUBSET] THEN
        MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
            REWRITE_TAC[SUBSET] THEN
        X_GEN_TAC `z:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `z:B = ring_mul E z (ring_1 E)` SUBST1_TAC THENL
         [ASM_SIMP_TAC[RING_MUL_RID]; ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `(R:B->bool) SUBSET W` ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `r:B` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
        MAP_EVERY EXISTS_TAC [`r:B`; `ring_1 E:B`] THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_EQ_MUL THEN
        ASM_SIMP_TAC[RING_1; RING_MUL_LID] THEN
        ASM_SIMP_TAC[FIELD_NONTRIVIAL];
        ALL_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `r:B` THEN DISCH_TAC THEN
      REWRITE_TAC[ring_unit; CONJUNCT2 SUBRING_GENERATED;
                  ASSUME `ring_carrier (subring_generated E (W:B->bool)) = W`]
                      THEN
      SUBGOAL_THEN `(r:B) IN W` (fun th -> REWRITE_TAC[th]) THENL
       [UNDISCH_TAC `(R:B->bool) SUBSET W` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
        UNDISCH_TAC `(y:B) IN W` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC))) THEN
        DISCH_TAC THEN
        SUBGOAL_THEN `~(b:B = ring_0 E)` ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `~((b:B) IN P)` THEN ASM_REWRITE_TAC[];
             ALL_TAC] THEN
        SUBGOAL_THEN `ring_mul E (r:B) a = b` ASSUME_TAC THENL
         [SUBGOAL_THEN `a = ring_mul E (b:B) y` SUBST1_TAC THENL
           [ASM_SIMP_TAC[l_mdiv]; ALL_TAC] THEN
          SUBGOAL_THEN `ring_mul E (r:B) (ring_mul E b y) = ring_mul E b
              (ring_mul E r y)`
          SUBST1_TAC THENL
           [ASM_SIMP_TAC[RING_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
            MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
            ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_RID THEN
                ASM_SIMP_TAC[]];
          ALL_TAC] THEN
        UNDISCH_TAC `~((b:B) IN P)` THEN REWRITE_TAC[] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        SUBGOAL_THEN `ring_mul E (r:B) a = ring_mul E a r` SUBST1_TAC THENL
         [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
        DISCH_TAC THEN EXISTS_TAC `ring_div E (ring_1 E) (r:B)` THEN
        SUBGOAL_THEN `~(r:B = ring_0 E)` ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `~((r:B) IN P)` THEN ASM_REWRITE_TAC[];
             ALL_TAC] THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
          CONJ_TAC THENL [ASM_SIMP_TAC[ring_div; RING_MUL; RING_INV; RING_1];
              ALL_TAC] THEN
          MAP_EVERY EXISTS_TAC [`ring_1 E:B`; `r:B`] THEN ASM_REWRITE_TAC[];
          SUBGOAL_THEN `ring_unit E (r:B)` ASSUME_TAC THENL
           [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
          ASM_SIMP_TAC[ring_div; RING_MUL_LID; RING_INV; RING_MUL_RINV]]]) in
    let l_ar = prove
     (`!(E:B ring) (y:B) (a:B) (b:B).
         field E /\ y IN ring_carrier E /\ ~(y = ring_0 E) /\
         a IN ring_carrier E /\ b IN ring_carrier E /\ ~(b = ring_0 E) /\
         ring_inv E y = ring_div E a b
         ==> ~(a = ring_0 E) /\ ring_inv E a = ring_mul E y (ring_inv E b)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_unit E (y:B) /\ ring_unit E (b:B)` STRIP_ASSUME_TAC
          THENL
       [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
      SUBGOAL_THEN `~(a:B = ring_0 E)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `ring_inv E (y:B) = ring_div E a b` THEN
        ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV; FIELD_INV_EQ_0];
            ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(y:B) = ring_mul E (ring_inv E a) b` SUBST1_TAC THENL
       [MP_TAC(AP_TERM `ring_inv E:B->B` (ASSUME `ring_inv E (y:B) = ring_div E
           a b`)) THEN
        ASM_SIMP_TAC[RING_INV_INV; ring_div; RING_INV_MUL; RING_INV]; ALL_TAC]
            THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_RID; RING_INV])
         in
    let l_eq = prove
     (`!(E:B ring) (R:B->bool) (P:B->bool) (W:B->bool) (W1:B->bool).
         field E /\ R subring_of E /\ prime_ideal (subring_generated E R) P /\
         valuation_subring E W /\
         W = {x:B | x IN ring_carrier E /\
                    ?a b. a IN R /\ b IN R /\ ~(b IN P) /\ x = ring_div E a b}
                        /\
         valuation_subring E W1 /\ R SUBSET W1 /\
         {x:B | x IN R /\ ~ring_unit (subring_generated E W1) x} = P
         ==> W1 = W`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(W:B->bool) subring_of E /\ (W1:B->bool) subring_of E`
          STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
      MP_TAC(ISPECL [`E:B ring`; `R:B->bool`; `P:B->bool`; `W:B->bool`] l_unit)
          THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> let l = lhs(concl th)
          in
        is_var l && fst(dest_var l) = "W")) THEN
      SUBGOAL_THEN `!x:B. x IN R ==> x IN ring_carrier E` ASSUME_TAC THENL
       [UNDISCH_TAC `(R:B->bool) subring_of (E:B ring)` THEN
           SIMP_TAC[subring_of; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `!x:B. x IN R ==> x IN W1` ASSUME_TAC THENL
       [UNDISCH_TAC `(R:B->bool) SUBSET W1` THEN REWRITE_TAC[SUBSET]; ALL_TAC]
           THEN
      SUBGOAL_THEN `!x:B. x IN R ==> (x IN P <=> x = ring_0 E \/ ~(ring_inv E x
          IN W1))`
      ASSUME_TAC THENL
       [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        UNDISCH_TAC `{x:B | x IN R /\ ~ring_unit (subring_generated E W1) x} =
            P` THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o SPEC
            `x:B`) THEN
        ASM_SIMP_TAC[RING_UNIT_SUBRING_OF_FIELD] THEN DISCH_THEN(SUBST1_TAC o
            SYM) THEN
        CONV_TAC TAUT; ALL_TAC] THEN
      SUBGOAL_THEN `!x y:B. x IN W1 /\ y IN W1 ==> ring_mul E x y IN W1`
          ASSUME_TAC THENL
       [UNDISCH_TAC `(W1:B->bool) subring_of (E:B ring)` THEN
           SIMP_TAC[subring_of]; ALL_TAC] THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        ASM_CASES_TAC `(y:B) IN W` THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(y:B) IN ring_carrier E` ASSUME_TAC THENL
         [UNDISCH_TAC `(W1:B->bool) subring_of (E:B ring)` THEN
          SIMP_TAC[subring_of; SUBSET] THEN DISCH_THEN(MATCH_MP_TAC o
              CONJUNCT1) THEN
          FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `~(y:B = ring_0 E)` ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `~((y:B) IN W)` THEN REWRITE_TAC[] THEN
          UNDISCH_TAC `y:B = ring_0 E` THEN DISCH_THEN SUBST1_TAC THEN
          UNDISCH_TAC `(W:B->bool) subring_of (E:B ring)` THEN
          SIMP_TAC[subring_of]; ALL_TAC] THEN
        SUBGOAL_THEN `ring_inv E (y:B) IN W` MP_TAC THENL
         [UNDISCH_TAC `valuation_subring E (W:B->bool)` THEN
             REWRITE_TAC[valuation_subring] THEN
          DISCH_THEN(MP_TAC o SPEC `y:B` o CONJUNCT2 o CONJUNCT2) THEN
          UNDISCH_TAC `~((y:B) IN W)` THEN UNDISCH_TAC `~(y:B = ring_0 E)` THEN
          UNDISCH_TAC `(y:B) IN ring_carrier E` THEN CONV_TAC TAUT;
          ALL_TAC] THEN
        EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) o
            CONJUNCT2) THEN
        SUBGOAL_THEN `~(b:B = ring_0 E) /\ ring_inv E b IN W1` STRIP_ASSUME_TAC
            THENL
         [UNDISCH_TAC `~((b:B) IN P)` THEN ASM_SIMP_TAC[] THEN CONV_TAC TAUT;
             ALL_TAC] THEN
        MP_TAC(ISPECL [`E:B ring`; `y:B`; `a:B`; `b:B`] l_ar) THEN
            ASM_SIMP_TAC[] THEN
        STRIP_TAC THEN
        ASM_CASES_TAC `(a:B) IN P` THENL
         [UNDISCH_TAC `(a:B) IN P` THEN ASM_SIMP_TAC[];
          UNDISCH_TAC `~((y:B) IN W)` THEN EXPAND_TAC "W" THEN
              REWRITE_TAC[IN_ELIM_THM] THEN
          ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`b:B`; `a:B`] THEN
              ASM_REWRITE_TAC[ring_div] THEN
          SUBGOAL_THEN `ring_mul E (b:B) (ring_mul E y (ring_inv E b)) =
                        ring_mul E y (ring_mul E b (ring_inv E b))` SUBST1_TAC
                            THENL
           [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV] THEN AP_THM_TAC THEN
               AP_TERM_TAC THEN
            MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
            ASM_SIMP_TAC[RING_MUL_RINV; FIELD_UNIT; RING_MUL_RID]]];
        REWRITE_TAC[SUBSET] THEN EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM]
            THEN
        X_GEN_TAC `x:B` THEN
        DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) o
            CONJUNCT2) THEN
        ASM_REWRITE_TAC[ring_div] THEN FIRST_ASSUM MATCH_MP_TAC THEN
            ASM_SIMP_TAC[] THEN
        UNDISCH_TAC `~((b:B) IN P)` THEN ASM_SIMP_TAC[] THEN CONV_TAC TAUT]) in
    let l_pre = prove
     (`!(O:A ring) (E:B ring) (h:A->B) (R:B->bool) (W1:B->bool) (m:A->bool).
         ring_homomorphism (O,E) h /\ valuation_subring E W1 /\
         (!x. x IN ring_carrier O ==> h x IN W1) /\
         (!x. x IN m ==> ~ring_unit (subring_generated E W1) (h x)) /\
         m = {x:A | x IN ring_carrier O /\ ~ring_unit O x} /\
         (!x. x IN ring_carrier O ==> h x IN R)
         ==> {x:A | x IN ring_carrier O /\
                    h x IN {y:B | y IN R /\ ~ring_unit (subring_generated E W1)
                        y}} = m`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
      SUBGOAL_THEN `(W1:B->bool) subring_of E` ASSUME_TAC THENL
       [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_carrier (subring_generated E (W1:B->bool)) = W1`
          ASSUME_TAC THENL
       [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN ring_carrier O` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(h:A->B) x IN R` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EQ_TAC THENL
       [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
        REWRITE_TAC[ring_unit; CONJUNCT2 SUBRING_GENERATED] THEN
            ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[]; EXISTS_TAC `(h:A->B) y`] THEN
        SUBGOAL_THEN `ring_mul E ((h:A->B) x) (h y) = h (ring_mul O x y) /\
                      h (ring_1 O) = ring_1 E` STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC `ring_homomorphism (O,E) (h:A->B)` THEN
          SIMP_TAC[ring_homomorphism] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]]) in
    let l_inc = prove
     (`!(E:B ring) (R:B->bool) (W:B->bool).
         R subring_of E /\ W subring_of E /\ R SUBSET W
         ==> ring_homomorphism (subring_generated E R,subring_generated E W)
             I`,
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING;
          CONJUNCT2 SUBRING_GENERATED;
                   I_THM; IMAGE_I]) in
    let l_q = prove
     (`!(E:B ring) (R:B->bool) (W1:B->bool).
         R subring_of E /\ valuation_subring E W1 /\ R SUBSET W1
         ==> prime_ideal (subring_generated E R)
                         {x:B | x IN R /\ ~ring_unit (subring_generated E W1)
                             x}`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `field (E:B ring) /\ (W1:B->bool) subring_of E`
          STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
      MP_TAC(ISPECL [`E:B ring`; `W1:B->bool`;
                     `{x:B | x IN W1 /\ (x = ring_0 E \/ ~(ring_inv E x IN
                         W1))}`]
             VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP
          MAXIMAL_IMP_PRIME_IDEAL) THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`subring_generated E (R:B->bool)`; `subring_generated E
          (W1:B->bool)`;
                     `I:B->B`; `{x:B | x IN W1 /\ (x = ring_0 E \/ ~(ring_inv E
                         x IN W1))}`]
             PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ASM_SIMP_TAC[l_inc; CARRIER_SUBRING_GENERATED_SUBRING; I_THM] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[EXTENSION;
          IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN ASM_CASES_TAC `(x:B) IN R` THEN ASM_REWRITE_TAC[]
          THEN
      SUBGOAL_THEN `(x:B) IN W1` ASSUME_TAC THENL
       [UNDISCH_TAC `(R:B->bool) SUBSET W1` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_UNIT_SUBRING_OF_FIELD] THEN CONV_TAC TAUT) in
    let l_rw = prove
     (`!(O:A ring) (E:B ring) (h:A->B) (W1:B->bool) (x:B).
         ring_homomorphism (O,E) h /\ valuation_subring E W1 /\
         (!x. x IN ring_carrier O ==> h x IN W1) /\ integral_element (O,E) h x
         ==> x IN W1`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(W1:B->bool) subring_of E` ASSUME_TAC THENL
       [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
      MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN EXISTS_TAC `E:B
          ring` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_OVER_SUBRING THEN
      MAP_EVERY EXISTS_TAC [`O:A ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[]) in
    let l_mnz = prove
     (`!r:A ring m. DVR r /\ maximal_ideal r m ==> ~(m = {ring_0 r})`,
      MESON_TAC[DVR; MAXIMAL_IDEAL_0]) in
    let l_rdeg = prove
     (`!(O:A ring) (S:B ring) (h:A->B) (P:B->bool) (Om:C ring) (red:B->C)
        (K0:C->bool) (K:C->bool).
         ring_homomorphism (O,S) h /\ maximal_ideal S P /\
         maximal_ideal O {x:A | x IN ring_carrier O /\ h x IN P} /\
         field Om /\ ring_homomorphism (S,Om) red /\
         (!x. x IN P ==> red x = ring_0 Om) /\
         K subfield_of Om /\ K0 subfield_of Om /\
         IMAGE red (ring_carrier S) = K /\
         IMAGE (\x. red (h x)) (ring_carrier O) = K0
         ==> residue_degree (O,S) h P =
             extension_degree (subfield_generated Om K0,subfield_generated Om
                 K) I`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ABBREV_TAC `Q = {x:A | x IN ring_carrier O /\ (h:A->B) x IN (P:B->bool)}`
          THEN
      SUBGOAL_THEN `ring_ideal S (P:B->bool) /\ ring_ideal O (Q:A->bool)`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[maximal_ideal; proper_ideal]; ALL_TAC] THEN
      MP_TAC(ISPECL [`O:A ring`; `S:B ring`; `h:A->B`; `P:B->bool`]
        RESIDUE_DEGREE_QUOTIENT_RING) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `field(subfield_generated Om (K:C->bool))` ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
      SUBGOAL_THEN `subring_generated Om (K:C->bool) = subfield_generated Om K`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`Om:C ring`; `K:C->bool`]
          SUBRING_GENERATED_BY_SUBFIELD_GENERATED) THEN
        ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
        ALL_TAC] THEN
      POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
      SUBGOAL_THEN `(K:C->bool) subring_of Om /\ (K0:C->bool) subring_of Om`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_homomorphism (S:B ring,subring_generated Om (K:C->bool))
           (red:B->C)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
        ASM_REWRITE_TAC[SUBSET_REFL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`S:B ring`; `subring_generated Om (K:C->bool)`;
                     `P:B->bool`; `red:B->C`] RING_QUOTIENT_LIFT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
      ABBREV_TAC `fq = ring_quotient_lift S (P:B->bool) (red:B->C)` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `field(quotient_ring S (P:B->bool)) /\
                    field(quotient_ring O (Q:A->bool))` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
      SUBGOAL_THEN
       `field_extension (quotient_ring O Q,quotient_ring S P)
                        (g:(A->bool)->(B->bool)) /\
        field_extension (quotient_ring S P,subring_generated Om K)
                        (fq:(B->bool)->C)`
      STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[field_extension] THEN
        MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
        ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`g:(A->bool)->(B->bool)`; `fq:(B->bool)->C`;
                     `quotient_ring O (Q:A->bool)`; `quotient_ring S
                         (P:B->bool)`;
                     `subring_generated Om (K:C->bool)`]
        EXTENSION_DEGREE_TOWER_LAW) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`fq:(B->bool)->C`; `quotient_ring S (P:B->bool)`;
                     `subring_generated Om (K:C->bool)`] EXTENSION_DEGREE_EQ_1)
                         THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `IMAGE (fq:(B->bool)->C) (ring_carrier(quotient_ring S P)) =
        ring_carrier(subring_generated Om K)`
      (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; CARRIER_SUBRING_GENERATED_SUBRING]
           THEN
        REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
        FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
        MATCH_MP_TAC(SET_RULE
         `(!x:B. x IN s ==> (f:B->C) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
        ASM_SIMP_TAC[o_THM];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MULT_CLAUSES] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                   IMAGE_I] THEN
      REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      MATCH_MP_TAC(SET_RULE
       `(!x:A. x IN s ==> (f:A->C) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      SUBGOAL_THEN `(h:A->B) y IN ring_carrier S` ASSUME_TAC THENL
       [UNDISCH_TAC `ring_homomorphism (O:A ring,S:B ring) h` THEN
        SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[]) in
    let l_img = prove
     (`!(L:B ring) (R:B->bool) (P:B->bool) (W:B->bool) (Om:C ring) (red:B->C).
         field L /\ R subring_of L /\ maximal_ideal (subring_generated L R) P
             /\
         R SUBSET W /\ W subring_of L /\
         (!x. x IN W
              ==> ?a b. a IN R /\ b IN R /\ ~(b IN P) /\ x = ring_div L a b) /\
         ring_homomorphism (subring_generated L W,Om) red /\
         (!x. x IN P ==> red x = ring_0 Om)
         ==> IMAGE red R = IMAGE red W`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_carrier(subring_generated L (R:B->bool)) = R /\
                    ring_carrier(subring_generated L (W:B->bool)) = W /\
                    (R:B->bool) SUBSET ring_carrier L /\
                    (W:B->bool) SUBSET ring_carrier L /\ ring_1 L IN W /\
                    (!x y. x IN W /\ y IN W ==> ring_mul L x y IN W)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[subring_of]) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[IMAGE_SUBSET]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `w:B` THEN DISCH_TAC
          THEN
      SUBGOAL_THEN
       `?a b:B. a IN R /\ b IN R /\ ~(b IN P) /\ w = ring_div L a b`
      (X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (ASSUME_TAC o SYM)))))) THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`subring_generated L (R:B->bool)`; `P:B->bool`; `b:B`]
        MAXIMAL_IDEAL_INVERSE_MOD) THEN
      ASM_REWRITE_TAC[SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `(a:B) IN ring_carrier L /\ (b:B) IN ring_carrier L /\
        (d:B) IN ring_carrier L /\ (a:B) IN W /\ (b:B) IN W /\ (d:B) IN W`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(b:B = ring_0 L)` ASSUME_TAC THENL
       [SUBGOAL_THEN `ring_0 L IN (P:B->bool)` MP_TAC THENL
         [MP_TAC(ISPECL [`subring_generated L (R:B->bool)`; `P:B->bool`]
            IN_RING_IDEAL_0) THEN
          REWRITE_TAC[SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_SMT_TAC[maximal_ideal; proper_ideal];
          REPEAT STRIP_TAC THEN UNDISCH_TAC `~((b:B) IN P)` THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul L (w:B) b = a` ASSUME_TAC THENL
       [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rhs(concl th) = `w:B`)) THEN
        REWRITE_TAC[ring_div] THEN
        ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; FIELD_UNIT;
                     RING_MUL_RID];
        ALL_TAC] THEN
      SUBGOAL_THEN `(w:B) IN ring_carrier L` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_mul L (a:B) d` THEN
      CONJ_TAC THENL
       [ALL_TAC;
        MP_TAC(ISPECL [`subring_generated L (R:B->bool)`; `a:B`; `d:B`]
          RING_MUL) THEN
        ASM_REWRITE_TAC[SUBRING_GENERATED]] THEN
      MP_TAC(ISPECL [`subring_generated L (W:B->bool)`; `Om:C ring`;
          `red:B->C`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`subring_generated L (W:B->bool)`; `Om:C ring`;
          `red:B->C`]
        RING_HOMOMORPHISM_SUB) THEN
      MP_TAC(ISPECL [`subring_generated L (W:B->bool)`; `Om:C ring`;
          `red:B->C`]
        RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED] THEN
      REPEAT DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_sub Om (ring_mul Om ((red:B->C) d) (red b)) (ring_1 Om) = ring_0
           Om /\
        red (a:B) = ring_mul Om (red w) (red b) /\
        red (ring_mul L a d) = ring_mul Om (red a) (red d)`
      (CONJUNCTS_THEN2 MP_TAC (fun th -> REWRITE_TAC[th])) THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC EQ_TRANS THEN
          EXISTS_TAC `(red:B->C) (ring_sub L (ring_mul L d b) (ring_1 L))` THEN
          CONJ_TAC THENL
           [SUBGOAL_THEN `ring_mul L (d:B) b IN W /\ ring_1 L IN (W:B->bool)`
            STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
            ASM_SIMP_TAC[];
            FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
          FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
            [SYM th]) THEN ASM_SIMP_TAC[];
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(red:B->C) w IN ring_carrier Om /\ red b IN ring_carrier Om /\
        red d IN ring_carrier Om`
      MP_TAC THENL
       [UNDISCH_TAC `ring_homomorphism (subring_generated L (W:B->bool),Om)
                       (red:B->C)` THEN
        ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
        ALL_TAC] THEN
      SPEC_TAC(`(red:B->C) d`,`t:C`) THEN SPEC_TAC(`(red:B->C) b`,`v:C`) THEN
      SPEC_TAC(`(red:B->C) w`,`s:C`) THEN
      REPEAT GEN_TAC THEN W(fun (_,w) -> MATCH_ACCEPT_TAC(RING_RULE w))) in
    prove
     (`!(O:A ring) (L:B ring) (h:A->B) (R:B->bool) (m:A->bool) (W:B->bool)
       (Om:C ring) (red:B->C) (K0:C->bool) (K:C->bool).
         DVR O /\ field L /\ ring_monomorphism (O,L) h /\
         R = {x:B | integral_element (O,L) h x} /\
         dedekind_domain (subring_generated L R) /\
         ring_carrier (subfield_generated L R) = ring_carrier L /\
         m = {x:A | x IN ring_carrier O /\ ~ring_unit O x} /\
         valuation_subring L W /\
         (!x. x IN ring_carrier O ==> h x IN W) /\
         (!x. x IN m ==> ~ring_unit (subring_generated L W) (h x)) /\
         field Om /\ ring_homomorphism (subring_generated L W,Om) red /\
         {x:B | x IN W /\ red x = ring_0 Om} =
         {x:B | x IN W /\ ~ring_unit (subring_generated L W) x} /\
         K0 subfield_of Om /\ K subfield_of Om /\
         K0 = IMAGE (\x. red (h x)) (ring_carrier O) /\
         K = IMAGE red W
         ==> ?P:B->bool.
               prime_ideal (subring_generated L R) P /\ ~(P = {ring_0 L}) /\
               (!b. b IN R
                    ==> (b IN P <=>
                         b IN W /\ ~ring_unit (subring_generated L W) b)) /\
               {x:A | x IN ring_carrier O /\ h x IN P} = m /\
               W = {x:B | x IN ring_carrier L /\
                          ?a b. a IN R /\ b IN R /\ ~(b IN P) /\
                                x = ring_div L a b} /\
               K0 SUBSET K /\
               residue_degree (O,subring_generated L R) h P =
               extension_degree
                 (subfield_generated Om K0,subfield_generated Om K) I`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `R:B->bool`)) THEN
      FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `m:A->bool`)) THEN
      SUBGOAL_THEN `ring_homomorphism (O:A ring,L:B ring) h /\
                    (W:B->bool) subring_of L`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
        ASM_SMT_TAC[valuation_subring];
        ALL_TAC] THEN
      SUBGOAL_THEN `(R:B->bool) subring_of L` ASSUME_TAC THENL
       [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rhs(concl th) = `R:B->bool`)) THEN
        MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `!x:A. x IN ring_carrier O ==> (h:A->B) x IN R` ASSUME_TAC
      THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rhs(concl th) = `R:B->bool`)) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(R:B->bool) SUBSET W` ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN
        FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rhs(concl th) = `R:B->bool`)) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN MATCH_MP_TAC l_rw THEN
        MAP_EVERY EXISTS_TAC [`O:A ring`; `L:B ring`; `h:A->B`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`L:B ring`; `R:B->bool`] l_ff) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `maximal_ideal O (m:A->bool) /\ ~(m = {ring_0 O})`
      STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `maximal_ideal O (m:A->bool)` ASSUME_TAC THENL
         [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            is_eq(concl th) && rhs(concl th) = `m:A->bool`)) THEN
          MP_TAC(ISPEC `O:A ring` DVR_IFF_LOCAL_DEDEKIND) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS];
          ASM_SMT_TAC[l_mnz]];
        ALL_TAC] THEN
      ABBREV_TAC
       `P = {x:B | x IN R /\ ~ring_unit (subring_generated L W) x}` THEN
      SUBGOAL_THEN `prime_ideal (subring_generated L R) (P:B->bool)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`L:B ring`; `R:B->bool`; `W:B->bool`] l_q) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `{x:A | x IN ring_carrier O /\ (h:A->B) x IN P} = m`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`O:A ring`; `L:B ring`; `h:A->B`; `R:B->bool`;
                       `W:B->bool`; `m:A->bool`] l_pre) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(P = {ring_0 (L:B ring)})` ASSUME_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `~(m = {ring_0 (O:A ring)})` THEN REWRITE_TAC[] THEN
        FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
        ASM_REWRITE_TAC[IN_SING] THEN
        GEN_REWRITE_TAC I [EXTENSION] THEN
        REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `x:A` THEN
        EQ_TAC THENL
         [STRIP_TAC THEN
          MP_TAC(ISPECL [`O:A ring`; `L:B ring`; `h:A->B`; `x:A`]
            RING_MONOMORPHISM_EQ_0) THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_0] THEN
          MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ABBREV_TAC
       `Wl = {x:B | x IN ring_carrier L /\
                   ?a b. a IN R /\ b IN R /\ ~(b IN P) /\ x = ring_div L a b}`
                       THEN
      SUBGOAL_THEN `valuation_subring L (Wl:B->bool)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`L:B ring`; `R:B->bool`; `P:B->bool`; `Wl:B->bool`] l_w)
           THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        MP_TAC(ISPECL [`subring_generated L (R:B->bool)`; `L:B ring`; `I:B->B`;
                       `P:B->bool`; `Wl:B->bool`]
          DEDEKIND_LOCAL_VALUATION_RING) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
        SMT_TAC[valuation_subring];
        ALL_TAC] THEN
      SUBGOAL_THEN `Wl:B->bool = W` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`L:B ring`; `R:B->bool`; `P:B->bool`; `Wl:B->bool`;
                       `W:B->bool`] l_eq) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o SYM)];
        ALL_TAC] THEN
      SUBGOAL_THEN `!x:B. x IN P ==> (red:B->C) x = ring_0 Om` ASSUME_TAC THENL
       [X_GEN_TAC `x:B` THEN EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN `(x:B) IN W` ASSUME_TAC THENL
         [UNDISCH_TAC `(R:B->bool) SUBSET W` THEN REWRITE_TAC[SUBSET] THEN
          DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        UNDISCH_TAC `{x:B | x IN W /\ (red:B->C) x = ring_0 Om} =
                     {x | x IN W /\ ~ring_unit (subring_generated L W) x}` THEN
        GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
        DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN `maximal_ideal (subring_generated L R) (P:B->bool)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN
        ASM_REWRITE_TAC[SUBRING_GENERATED];
        ALL_TAC] THEN
      EXISTS_TAC `P:B->bool` THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        X_GEN_TAC `b:B` THEN DISCH_TAC THEN EXPAND_TAC "P" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(R:B->bool) SUBSET W` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN(MP_TAC o SPEC `b:B`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
        X_GEN_TAC `y:A` THEN DISCH_TAC THEN EXISTS_TAC `(h:A->B) y` THEN
        ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`O:A ring`; `subring_generated L (R:B->bool)`;
          `h:A->B`; `P:B->bool`; `Om:C ring`; `red:B->C`; `K0:C->bool`;
          `K:C->bool`] l_rdeg) THEN
        ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
          ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
          FIRST_ASSUM ACCEPT_TAC;
          ASM_REWRITE_TAC[];
          FIRST_ASSUM ACCEPT_TAC;
          MP_TAC(ISPECL [`red:B->C`; `subring_generated L (W:B->bool)`;
                         `Om:C ring`; `R:B->bool`]
            RING_HOMOMORPHISM_FROM_SUBRING_GENERATED) THEN
          ASM_SIMP_TAC[SUBRING_GENERATED_SUBRING_GENERATED] THEN
          ASM_SIMP_TAC[SET_RULE `(R:B->bool) SUBSET W ==> W INTER R = R`];
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
          MATCH_MP_TAC l_img THEN
          MAP_EVERY EXISTS_TAC [`L:B ring`; `P:B->bool`; `Om:C ring`] THEN
          ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `Wl:B->bool = W` THEN
          DISCH_THEN(SUBST1_TAC o SYM) THEN EXPAND_TAC "Wl" THEN
          SIMP_TAC[IN_ELIM_THM];
          ASM_REWRITE_TAC[]]]);;
