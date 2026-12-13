(* ========================================================================= *)
(* Discrete valuation rings: the primes over the maximal ideal when chosen   *)
(* lower bounds of the residue degrees add up to the degree.                 *)
(* Let O be a DVR with maximal ideal m and fraction field E, L a finite      *)
(* separable extension of E and R the integral closure of O in L, a Dedekind *)
(* domain, finite over O, with fraction field L. Let P be an injective       *)
(* family of nonzero primes of R over m indexed by a finite set k, and d a   *)
(* family of numbers with d i at most the residue degree of P i and [L:E] at *)
(* most the sum of d over k. Then the P i are all the primes of R over m,    *)
(* each has ramification index 1 and residue degree d i, the d i add up to   *)
(* [L:E], the localizations W i of R at the P i are valuation subrings of L  *)
(* and the only valuation subrings of L over O that keep m nonunits, and     *)
(* every nonunit of W i is a multiple in W i of h p for any irreducible p of *)
(* O.                                                                        *)
(* ========================================================================= *)

needs "ANT/valuation_ring.ml";;
needs "ANT/prime_split.ml";;
needs "FLT/integralfinite.ml";;
needs "FLT/dedekindnorm.ml";;

(* The index is a FINITE set k, and the valuation subring at P i             *)
(* is written inline as the localization W i = {a / b | a, b in R, b not in  *)
(* P i} inside L, as in valuationtr.ml. Proof: the fundamental identity (sum *)
(* of e f over                                                               *)
(* the primes over m is [L:E]) with e >= 1, d i <= f i and [L:E] <= sum d    *)
(* forces the P i to be all the primes over m with e = 1 and f = d; the      *)
(* valuation-subring and uniformizer clauses then follow the arguments of    *)
(* valuationtr.ml (local copies of its lemmas).                              *)
let DVR_PRIMES_OVER_EQ_RANGE_OF_FINRANK_LE_SUM_INERTIA_DEG =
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
    let l_wu = prove
     (`!(E:B ring) (R:B->bool) (P:B->bool) (W:B->bool) (x:B).
         field E /\ R subring_of E /\ W subring_of E /\
         ring_carrier (subfield_generated E R) = ring_carrier E /\
         dedekind_domain (subring_generated E R) /\
         prime_ideal (subring_generated E R) P /\ ~(P = {ring_0 E}) /\
         W = {x:B | x IN ring_carrier E /\
                    (x = ring_0 E \/ &0 <= dedekind_valuation
                        (subring_generated E R,E) I P x)} /\
         x IN ring_carrier E /\ ~(x = ring_0 E) /\
         dedekind_valuation (subring_generated E R,E) I P x = &0
         ==> ring_unit (subring_generated E W) x`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> let l = lhs(concl th)
          in
        is_var l && fst(dest_var l) = "W")) THEN
      MP_TAC(ISPECL [`E:B ring`; `R:B->bool`] l_ff) THEN ASM_REWRITE_TAC[] THEN
          STRIP_TAC THEN
      SUBGOAL_THEN `ring_inv E (x:B) IN ring_carrier E /\ ~(ring_inv E x =
          ring_0 E) /\
                    ring_mul E x (ring_inv E x) = ring_1 E` STRIP_ASSUME_TAC
                        THENL
       [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_RINV]; ALL_TAC] THEN
      MP_TAC(ISPECL [`subring_generated E (R:B->bool)`; `E:B ring`; `I:B->B`;
          `P:B->bool`; `x:B`]
        DEDEKIND_VALUATION_INV) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; INT_NEG_0] THEN DISCH_TAC
          THEN
      SUBGOAL_THEN `(x:B) IN W /\ ring_inv E x IN W` STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN
           ASM_REWRITE_TAC[INT_LE_REFL]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_carrier (subring_generated E (W:B->bool)) = W`
          ASSUME_TAC THENL
       [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
      ASM_REWRITE_TAC[ring_unit; CONJUNCT2 SUBRING_GENERATED] THEN
      EXISTS_TAC `ring_inv E (x:B)` THEN ASM_REWRITE_TAC[]) in
    let l_irr = prove
     (`!(E:B ring) (R:B->bool) (P:B->bool) (W:B->bool) (q:B).
         field E /\ R subring_of E /\ W subring_of E /\
         ring_carrier (subfield_generated E R) = ring_carrier E /\
         dedekind_domain (subring_generated E R) /\
         prime_ideal (subring_generated E R) P /\ ~(P = {ring_0 E}) /\
         W = {x:B | x IN ring_carrier E /\
                    (x = ring_0 E \/ &0 <= dedekind_valuation
                        (subring_generated E R,E) I P x)} /\
         q IN ring_carrier E /\ ~(q = ring_0 E) /\
         dedekind_valuation (subring_generated E R,E) I P q = &1
         ==> q IN W /\ ring_irreducible (subring_generated E W) q`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> let l = lhs(concl th)
          in
        is_var l && fst(dest_var l) = "W")) THEN
      MP_TAC(ISPECL [`E:B ring`; `R:B->bool`] l_ff) THEN ASM_REWRITE_TAC[] THEN
          STRIP_TAC THEN
      SUBGOAL_THEN `(!y:B. y IN W ==> y IN ring_carrier E) /\
                    (!y:B. y IN W /\ ~(y = ring_0 E)
                           ==> &0 <= dedekind_valuation (subring_generated E
                               R,E) I P y) /\
                    (!y:B. y IN ring_carrier E /\
                           &0 <= dedekind_valuation (subring_generated E R,E) I
                               P y ==> y IN W)`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC]
           THEN
      SUBGOAL_THEN `!y:B. y IN ring_carrier E /\ ~(y = ring_0 E) /\
                          dedekind_valuation (subring_generated E R,E) I P y =
                              &0
                          ==> ring_unit (subring_generated E W) y` ASSUME_TAC
                              THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC l_wu THEN
        MAP_EVERY EXISTS_TAC [`R:B->bool`; `P:B->bool`] THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
      SUBGOAL_THEN `!x y:B. x IN ring_carrier E /\ ~(x = ring_0 E) /\
                            y IN ring_carrier E /\ ~(y = ring_0 E)
           ==> dedekind_valuation (subring_generated E R,E) I P (ring_mul E x
               y) =
               dedekind_valuation (subring_generated E R,E) I P x +
               dedekind_valuation (subring_generated E R,E) I P y` ASSUME_TAC
                   THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC DEDEKIND_VALUATION_MUL THEN
        ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]; ALL_TAC] THEN
      SUBGOAL_THEN `~(ring_1 E:B = ring_0 E)` ASSUME_TAC THENL
       [UNDISCH_TAC `field (E:B ring)` THEN SIMP_TAC[field]; ALL_TAC] THEN
      SUBGOAL_THEN `dedekind_valuation (subring_generated E R,E) I P (ring_1
          E:B) = &0` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPECL [`ring_1 E:B`; `ring_1 E:B`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
        REWRITE_TAC[MATCH_MP RING_MUL_LID (ISPEC `E:B ring` RING_1)] THEN
            INT_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(q:B) IN W` ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
           ALL_TAC] THEN
      SUBGOAL_THEN `ring_carrier (subring_generated E (W:B->bool)) = W`
          ASSUME_TAC THENL
       [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN FIRST_ASSUM
           ACCEPT_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[ring_irreducible; CONJUNCT2 SUBRING_GENERATED] THEN
          CONJ_TAC THENL
       [REWRITE_TAC[ring_unit; CONJUNCT2 SUBRING_GENERATED] THEN
           ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
        ASM_CASES_TAC `y:B = ring_0 E` THENL
         [UNDISCH_TAC `ring_mul E q (y:B) = ring_1 E` THEN
             ASM_SIMP_TAC[RING_MUL_RZERO] THEN
          ASM_MESON_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `&0 <= dedekind_valuation (subring_generated E R,E) I P
            (y:B)` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o SPECL [`q:B`; `y:B`]) THEN ANTS_TAC THENL
            [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
        MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `~(a:B = ring_0 E) /\ ~(b:B = ring_0 E)` STRIP_ASSUME_TAC
            THENL
         [REPEAT STRIP_TAC THEN UNDISCH_TAC `~(q:B = ring_0 E)` THEN
          FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            is_eq(concl th) && rhs(concl th) = `q:B`)) THEN
          ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO]; ALL_TAC] THEN
        SUBGOAL_THEN `&0 <= dedekind_valuation (subring_generated E R,E) I P
            (a:B) /\
                      &0 <= dedekind_valuation (subring_generated E R,E) I P
                          (b:B)`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o SPECL [`a:B`; `b:B`]) THEN ANTS_TAC THENL
            [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN `dedekind_valuation (subring_generated E R,E) I P (a:B) =
            &0 \/
                      dedekind_valuation (subring_generated E R,E) I P (b:B) =
                          &0`
        MP_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL [DISJ1_TAC; DISJ2_TAC]
            THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]) in
    let l_dvd = prove
     (`!r (t:A) x.
            DVR r /\ ring_irreducible r t /\ x IN ring_carrier r /\ ~(ring_unit
                r x)
            ==> ring_divides r t x`,
      (* ANT/dedekind_struct.ml *)
      ACCEPT_TAC DVR_NONUNIT_DIVISIBLE_IRREDUCIBLE) in
    let l_vp = prove
     (`!(O:A ring) (E:B ring) (h:A->B) (R:B->bool) (m:A->bool) (p:A) (n:num)
         (P:B->bool).
         DVR O /\ field E /\ ring_homomorphism (O,E) h /\ R subring_of E /\
         (!x. x IN ring_carrier O ==> h x IN R) /\
         m = {x:A | x IN ring_carrier O /\ ~ring_unit O x} /\
         {x:A | x IN ring_carrier O /\ h x IN P} = m /\
         ring_irreducible O p /\ ~(h p = ring_0 E) /\
         dedekind_domain (subring_generated E R) /\
         prime_ideal (subring_generated E R) P /\ ~(P = {ring_0 E}) /\
         ramification_index (O,subring_generated E R) h P = n
         ==> dedekind_valuation (subring_generated E R,E) I P (h p) = &n`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible] o
        check (fun th -> concl th = `ring_irreducible O (p:A)`)) THEN
      SUBGOAL_THEN `ring_carrier (subring_generated E (R:B->bool)) = R`
          ASSUME_TAC THENL
       [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_monomorphism (subring_generated E (R:B->bool),E)
          (I:B->B)` ASSUME_TAC THENL
       [REWRITE_TAC[I_DEF; RING_MONOMORPHISM_INCLUSION]; ALL_TAC] THEN
      SUBGOAL_THEN `ideal_generated (subring_generated E R) (IMAGE (h:A->B) m)
          =
                    ideal_generated (subring_generated E R) {h p}` ASSUME_TAC
                        THENL
       [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
         [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
             REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
          SUBGOAL_THEN `(h:A->B) p IN ring_carrier (subring_generated E
              (R:B->bool))` MP_TAC THENL
           [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP
               IDEAL_GENERATED_SING th])] THEN
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
          X_GEN_TAC `x:A` THEN DISCH_TAC THEN
          SUBGOAL_THEN `(x:A) IN ring_carrier O /\ ~ring_unit O x`
              STRIP_ASSUME_TAC THENL
           [UNDISCH_TAC `(x:A) IN m` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
               ALL_TAC] THEN
          MP_TAC(ISPECL [`O:A ring`; `p:A`; `x:A`] l_dvd) THEN
              ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[ring_divides] THEN
          DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC o CONJUNCT2 o
              CONJUNCT2) THEN
          ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
              ASM_SIMP_TAC[RING_MUL] THEN
          EXISTS_TAC `(h:A->B) u` THEN ASM_SIMP_TAC[] THEN
          FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
              th)) THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC IDEAL_GENERATED_MONO THEN
          REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN
          DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC
              `p:A` THEN
          ASM_REWRITE_TAC[IN_ELIM_THM]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`subring_generated E (R:B->bool)`; `E:B ring`; `I:B->B`;
          `P:B->bool`;
                     `(h:A->B) p`] DEDEKIND_VALUATION_IMAGE) THEN
      ASM_SIMP_TAC[I_THM; CONJUNCT2 SUBRING_GENERATED] THEN DISCH_THEN
          SUBST1_TAC THEN
      UNDISCH_TAC `ramification_index (O,subring_generated E R) (h:A->B) P = n`
          THEN
      REWRITE_TAC[ramification_index; ASSUME `{x:A | x IN ring_carrier O /\
          (h:A->B) x IN P} = m`;
                  ASSUME `ideal_generated (subring_generated E (R:B->bool))
                      (IMAGE (h:A->B) m) =
                          ideal_generated (subring_generated E R) {h p}`] THEN
      SIMP_TAC[]) in
    let l_eqpt = prove
     (`!(k:X->bool) (a:X->num) (b:X->num).
         FINITE k /\ (!i. i IN k ==> a i <= b i) /\ nsum k b <= nsum k a
         ==> !i. i IN k ==> a i = b i`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`a:X->num`; `b:X->num`; `k:X->bool`] NSUM_LT) THEN
      ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
       [EXISTS_TAC `i:X` THEN ASM_REWRITE_TAC[]; ASM_ARITH_TAC]) in
    let l_count = prove
     (`!(S:Y->bool) (k:X->bool) (P:X->Y) (e:Y->num) (f:Y->num) (d:X->num) n.
         FINITE S /\ FINITE k /\ IMAGE P k SUBSET S /\
         (!i i'. i IN k /\ i' IN k /\ P i = P i' ==> i = i') /\
         (!Q. Q IN S ==> ~(e Q = 0) /\ ~(f Q = 0)) /\
         nsum S (\Q. e Q * f Q) = n /\
         (!i. i IN k ==> d i <= f (P i)) /\ n <= nsum k d
         ==> S = IMAGE P k /\ (!i. i IN k ==> e (P i) = 1 /\ f (P i) = d i) /\
             nsum k d = n`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `!i:X. i IN k ==> (P:X->Y) i IN S` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
      SUBGOAL_THEN `nsum (IMAGE (P:X->Y) k) (\Q. e Q * f Q) =
                    nsum k (\i:X. (e:Y->num) ((P:X->Y) i) * (f:Y->num) (P i))`
                        ASSUME_TAC
      THENL
       [MP_TAC(ISPECL [`P:X->Y`; `\Q:Y. (e:Y->num) Q * (f:Y->num) Q`;
           `k:X->bool`]
          NSUM_IMAGE) THEN
        ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
            ASM_MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `nsum k (d:X->num) <= nsum k (\i:X. (f:Y->num) ((P:X->Y)
          i))`
      ASSUME_TAC THENL [MATCH_MP_TAC NSUM_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `!i:X. i IN k ==> (f:Y->num) ((P:X->Y) i) <= (e:Y->num) (P
          i) * f (P i)`
      ASSUME_TAC THENL
       [X_GEN_TAC `i:X` THEN DISCH_TAC THEN
        SUBGOAL_THEN `~((e:Y->num) (P (i:X)) = 0)` MP_TAC THENL
         [ASM_MESON_TAC[]; ALL_TAC] THEN
        SPEC_TAC(`(e:Y->num) (P (i:X))`,`a:num`) THEN
        SPEC_TAC(`(f:Y->num) (P (i:X))`,`b:num`) THEN
        REPEAT GEN_TAC THEN DISCH_TAC THEN
        GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `b:num = 1 * b`] THEN
        REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `nsum k (\i:X. (f:Y->num) ((P:X->Y) i)) <=
                    nsum k (\i:X. (e:Y->num) ((P:X->Y) i) * f (P i))`
                        ASSUME_TAC THENL
       [MATCH_MP_TAC NSUM_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `nsum (IMAGE (P:X->Y) k) (\Q. e Q * f Q) <=
                    nsum S (\Q. (e:Y->num) Q * (f:Y->num) Q)` ASSUME_TAC THENL
       [MATCH_MP_TAC NSUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `nsum k (d:X->num) = n /\
        nsum k (\i:X. (f:Y->num) ((P:X->Y) i)) = n /\
        nsum k (\i:X. (e:Y->num) ((P:X->Y) i) * (f:Y->num) (P i)) = n /\
        nsum (IMAGE (P:X->Y) k) (\Q. (e:Y->num) Q * (f:Y->num) Q) = n`
      STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE
         `!a b c x y n:num. n <= a /\ a <= b /\ b <= c /\ x = c /\ x <= y /\ y
             = n
            ==> a = n /\ b = n /\ c = n /\ x = n`) THEN
        EXISTS_TAC `nsum S (\Q. (e:Y->num) Q * (f:Y->num) Q)` THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`\Q:Y. (e:Y->num) Q * (f:Y->num) Q`; `S:Y->bool`;
                       `IMAGE (P:X->Y) k`] NSUM_DIFF) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN `nsum (S DIFF IMAGE (P:X->Y) k) (\Q. e Q * f Q) = 0`
        MP_TAC THENL [ASM_REWRITE_TAC[SUB_REFL]; ALL_TAC] THEN
        ASM_SIMP_TAC[NSUM_EQ_0_IFF; FINITE_DIFF; IN_DIFF; MULT_EQ_0] THEN
        REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `i:X` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~((f:Y->num) ((P:X->Y) i) = 0)` MP_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:X->bool`; `\i:X. (f:Y->num) ((P:X->Y) i)`;
                     `\i:X. (e:Y->num) ((P:X->Y) i) * (f:Y->num) (P i)`]
                         l_eqpt) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[LE_REFL];
        DISCH_THEN(MP_TAC o BETA_RULE o SPEC `i:X`) THEN ASM_REWRITE_TAC[]]
            THEN
      MP_TAC(ISPECL [`k:X->bool`; `d:X->num`; `\i:X. (f:Y->num) ((P:X->Y) i)`]
        l_eqpt) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[LE_REFL];
        DISCH_THEN(MP_TAC o BETA_RULE o SPEC `i:X`) THEN ASM_REWRITE_TAC[]]
            THEN
      SPEC_TAC(`(e:Y->num) ((P:X->Y) i)`,`a:num`) THEN
      SPEC_TAC(`(f:Y->num) ((P:X->Y) i)`,`b:num`) THEN
      SPEC_TAC(`(d:X->num) i`,`c:num`) THEN
      REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
      ONCE_REWRITE_TAC[ARITH_RULE `(b:num) = a * b <=> 1 * b = a * b`] THEN
      REWRITE_TAC[EQ_MULT_RCANCEL] THEN ARITH_TAC) in
    let l_fpos = prove
     (`!(O:A ring) (E:C ring) (L:B ring) (g:A->C) (j:C->B) (h:A->B) (s:B ring)
        (m:A->bool) (Q:B->bool).
         dedekind_domain O /\ dedekind_domain s /\ ring_monomorphism (O,s) h /\
         field_of_fractions (O,E) g /\ field_of_fractions (s,L) I /\
         finite_extension (E,L) j /\
         (!y. y IN ring_carrier O ==> j (g y) = h y) /\
         prime_ideal O m /\ ~(m = {ring_0 O}) /\
         prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
         {y | y IN ring_carrier O /\ h y IN Q} = m
         ==> ~(residue_degree (O,s) h Q = 0)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ABBREV_TAC `vp = {x:C | x IN ring_carrier E /\
                              (x = ring_0 E \/
                               &0 <= dedekind_valuation (O,E) (g:A->C) m x)}`
                                   THEN
      ABBREV_TAC `Wq = {x:B | x IN ring_carrier L /\
                              (x = ring_0 L \/
                               &0 <= dedekind_valuation (s,L) I Q x)}` THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
        check (fun th -> concl th = `field_extension (E:C ring,L:B ring) j`))
            THEN
      SUBGOAL_THEN `!y:A. y IN ring_carrier O ==> (j:C->B) (g y) = I ((h:A->B)
          y)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[I_THM]; ALL_TAC] THEN
      MP_TAC(ISPECL [`O:A ring`; `s:B ring`; `E:C ring`; `L:B ring`; `h:A->B`;
                     `g:A->C`; `I:B->B`; `j:C->B`; `m:A->bool`; `Q:B->bool`;
                     `vp:C->bool`; `Wq:B->bool`]
        DEDEKIND_FUNDAMENTAL_IDENTITY_LIES_OVER) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`O:A ring`; `s:B ring`; `E:C ring`; `L:B ring`; `h:A->B`;
                     `g:A->C`; `I:B->B`; `j:C->B`; `m:A->bool`; `Q:B->bool`;
                     `vp:C->bool`; `Wq:B->bool`]
        DEDEKIND_FUNDAMENTAL_IDENTITY_INDICES) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM o
          CONJUNCT2)]
      THEN
      MP_TAC(ISPECL [`O:A ring`; `E:C ring`; `g:A->C`; `m:A->bool`;
          `vp:C->bool`]
        DEDEKIND_LOCAL_VALUATION_RING) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ABBREV_TAC `MW = {x:B | x IN Wq /\ (x = ring_0 L \/ ~(ring_inv L x IN
          Wq))}`
      THEN
      SUBGOAL_THEN `(vp:C->bool) subring_of E /\ (Wq:B->bool) subring_of L`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
      SUBGOAL_THEN `(vp:C->bool) SUBSET ring_carrier E` ASSUME_TAC THENL
       [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
        check (fun th -> concl th = `ring_monomorphism(E,L) (j:C->B)`)) THEN
      SUBGOAL_THEN
       `ring_homomorphism (subring_generated E vp,subring_generated L Wq)
           (j:C->B)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
                     CARRIER_SUBRING_GENERATED_SUBRING] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:C` THEN
        DISCH_TAC THEN SUBGOAL_THEN `(y:C) IN ring_carrier E` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBSET]; ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `maximal_ideal (subring_generated L Wq) (MW:B->bool)`
      ASSUME_TAC THENL
       [EXPAND_TAC "MW" THEN ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `{x | x IN vp /\ (j:C->B) x IN MW} =
        {x | x IN vp /\ (x = ring_0 E \/ ~(ring_inv E x IN vp))}`
      ASSUME_TAC THENL
       [EXPAND_TAC "MW" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
        X_GEN_TAC `x:C` THEN ASM_CASES_TAC `(x:C) IN vp` THEN ASM_REWRITE_TAC[]
        THEN
        SUBGOAL_THEN `(x:C) IN ring_carrier E` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
        MP_TAC(ISPECL [`E:C ring`; `L:B ring`; `j:C->B`]
          FIELD_HOMOMORPHISM_INV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:C`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPECL [`E:C ring`; `L:B ring`; `j:C->B`; `x:C`]
          RING_MONOMORPHISM_EQ_0) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[RING_INV];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`subring_generated E (vp:C->bool)`;
                     `subring_generated L (Wq:B->bool)`; `j:C->B`;
                         `MW:B->bool`]
        RESIDUE_DEGREE_QUOTIENT_RING) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CARRIER_SUBRING_GENERATED_SUBRING]
          THEN
      DISCH_THEN(X_CHOOSE_THEN `gq:(C->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`j:C->B`; `E:C ring`; `L:B ring`; `vp:C->bool`;
                     `{x:C | x IN vp /\ (x = ring_0 E \/ ~(ring_inv E x IN
                         vp))}`;
                     `{Wq:B->bool}`; `\i:B->bool. i`; `\i:B->bool.
                         (MW:B->bool)`;
                     `\i:B->bool. (gq:(C->bool)->(B->bool))`]
        VALUATION_SUBRINGS_RESIDUE_DEGREE_SUM_LE) THEN
      ASM_SIMP_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2;
                   VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC(TAUT `(p <=> ~q) ==> q ==> ~p`) THEN
      MATCH_MP_TAC EXTENSION_DEGREE_EQ_0 THEN
      ASM_SIMP_TAC[field_extension; FIELD_QUOTIENT_RING;
          MAXIMAL_IMP_RING_IDEAL;
                   VALUATION_SUBRING_MAXIMAL_IDEAL]) in
    let l_ieq = prove
     (`!(O:A ring) (L:B ring) (h:A->B) (h':A->B) (x:B).
         (!a. a IN ring_carrier O ==> h' a = h a) /\ integral_element (O,L) h x
         ==> integral_element (O,L) h' x`,
      REPEAT GEN_TAC THEN REWRITE_TAC[integral_element] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `p:(1->num)->A` THEN ASM_REWRITE_TAC[]
          THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:1)` THEN ASM_SIMP_TAC[])
          in
    let l_mnz = prove
     (`!r:A ring m. DVR r /\ maximal_ideal r m ==> ~(m = {ring_0 r})`,
      MESON_TAC[DVR; MAXIMAL_IDEAL_0]) in
    prove
     (`!(O:A ring) (E:C ring) (L:B ring) (g:A->C) (j:C->B) (h:A->B) (R:B->bool)
       (m:A->bool) (k:X->bool) (P:X->B->bool) (W:X->B->bool) (d:X->num).
         DVR O /\ field E /\ field L /\ field_of_fractions (O,E) g /\
         ring_homomorphism (E,L) j /\ ring_homomorphism (O,L) h /\
         (!x. x IN ring_carrier O ==> j (g x) = h x) /\
         finite_extension (E,L) j /\ separable_extension (E,L) j /\
         R = {x:B | integral_element (O,L) h x} /\
         dedekind_domain (subring_generated L R) /\
         finitely_generated_module O (algebra_module (O,subring_generated L R)
             h)
             /\
         ring_carrier (subfield_generated L R) = ring_carrier L /\
         m = {x:A | x IN ring_carrier O /\ ~ring_unit O x} /\
         FINITE k /\
         (!i. i IN k
              ==> prime_ideal (subring_generated L R) (P i) /\
                  ~(P i = {ring_0 L}) /\
                  {x:A | x IN ring_carrier O /\ h x IN P i} = m) /\
         (!i i'. i IN k /\ i' IN k /\ P i = P i' ==> i = i') /\
         (!i. i IN k ==> d i <= residue_degree (O,subring_generated L R) h (P
             i)) /\
         extension_degree (E,L) j <= nsum k d /\
         (!i. i IN k
              ==> W i = {x:B | x IN ring_carrier L /\
                               ?a b. a IN R /\ b IN R /\ ~(b IN P i) /\
                                     x = ring_div L a b})
         ==> {Q:B->bool | prime_ideal (subring_generated L R) Q /\
                          {x:A | x IN ring_carrier O /\ h x IN Q} = m} =
             IMAGE P k /\
             (!i. i IN k
                  ==> ramification_index (O,subring_generated L R) h (P i) = 1)
                      /\
             (!i. i IN k
                  ==> residue_degree (O,subring_generated L R) h (P i) = d i)
                      /\
             nsum k d = extension_degree (E,L) j /\
             (!i. i IN k ==> valuation_subring L (W i)) /\
             (!V:B->bool.
                valuation_subring L V /\ (!x. x IN ring_carrier O ==> h x IN V)
                    /\
                (!x. x IN m ==> ~ring_unit (subring_generated L V) (h x))
                ==> ?i. i IN k /\ V = W i) /\
             (!i (p:A) (x:B).
                i IN k /\ ring_irreducible O p /\ x IN W i /\
                ~ring_unit (subring_generated L (W i)) x
                ==> ?y. y IN W i /\ x = ring_mul L (h p) y)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `R:B->bool`)) THEN
      FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `m:A->bool`)) THEN
      SUBGOAL_THEN `(R:B->bool) subring_of L` ASSUME_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rhs(concl th) = `R:B->bool`)) THEN
        MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `!x:A. x IN ring_carrier O ==> (h:A->B) x IN R` ASSUME_TAC
          THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rhs(concl th) = `R:B->bool`)) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`L:B ring`; `R:B->bool`] l_ff) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
        check (fun th -> concl th = `field_extension (E:C ring,L:B ring) j`))
            THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
          FIELD_OF_FRACTIONS_IMP_MONOMORPHISM o
        check (fun th -> concl th = `field_of_fractions (O:A ring,E:C ring)
            g`)) THEN
      SUBGOAL_THEN `ring_monomorphism (O,subring_generated L R) (h:A->B)`
      ASSUME_TAC THENL
       [REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
          ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
          MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
          SUBGOAL_THEN `(g:A->C) x = g y` MP_TAC THENL
           [UNDISCH_TAC `ring_monomorphism (E:C ring,L:B ring) j` THEN
            REWRITE_TAC[ring_monomorphism] THEN
            DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
            ASM_SIMP_TAC[] THEN
            UNDISCH_TAC `ring_homomorphism (O:A ring,E:C ring) g` THEN
            SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
            ASM_SIMP_TAC[];
            UNDISCH_TAC `ring_monomorphism (O:A ring,E:C ring) g` THEN
            REWRITE_TAC[ring_monomorphism] THEN ASM_SMT_TAC[]]];
        ALL_TAC] THEN
      SUBGOAL_THEN `prime_ideal O (m:A->bool) /\ ~(m = {ring_0 O})`
      STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `maximal_ideal O (m:A->bool)` ASSUME_TAC THENL
         [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            is_eq(concl th) && rhs(concl th) = `m:A->bool`)) THEN
          MP_TAC(ISPEC `O:A ring` DVR_IFF_LOCAL_DEDEKIND) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS];
          ASM_SMT_TAC[MAXIMAL_IMP_PRIME_IDEAL; l_mnz]];
        ALL_TAC] THEN
      SUBGOAL_THEN `!y:B. y IN R ==> integral_element (O,L) ((j:C->B) o
          (g:A->C)) y`
      ASSUME_TAC THENL
       [X_GEN_TAC `y:B` THEN DISCH_TAC THEN MATCH_MP_TAC l_ieq THEN
        EXISTS_TAC `h:A->B` THEN ASM_SIMP_TAC[o_THM] THEN
        UNDISCH_TAC `(y:B) IN R` THEN
        FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          aconv (concl th) `{x:B | integral_element (O,L) (h:A->B) x} = R`))
              THEN
        REWRITE_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`O:A ring`; `subring_generated L (R:B->bool)`; `E:C ring`;
                     `L:B ring`; `h:A->B`; `g:A->C`; `I:B->B`; `j:C->B`;
                     `m:A->bool`] DEDEKIND_EXTENSION_FUNDAMENTAL_IDENTITY) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; I_THM] THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
        FIRST_X_ASSUM(MATCH_ACCEPT_TAC o check (fun th ->
          free_in `(j:C->B) o (g:A->C)` (concl th)));
        DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[SUBRING_GENERATED])] THEN
      MP_TAC(ISPECL
       [`{Q | prime_ideal (subring_generated L R) Q /\
              ~(Q = {ring_0 L}) /\
              {y | y IN ring_carrier O /\ (h:A->B) y IN Q} = m}`;
        `k:X->bool`; `P:X->B->bool`;
        `ramification_index (O,subring_generated L R) (h:A->B)`;
        `residue_degree (O,subring_generated L R) (h:A->B)`; `d:X->num`;
        `extension_degree (E:C ring,L:B ring) j`] l_count) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC DEDEKIND_RAMIFICATION_INDEX_NONZERO THEN
          ASM_REWRITE_TAC[SUBRING_GENERATED];
          MATCH_MP_TAC l_fpos THEN
          MAP_EVERY EXISTS_TAC [`E:C ring`; `L:B ring`; `g:A->C`; `j:C->B`;
                                `m:A->bool`] THEN
          ASM_SIMP_TAC[DVR_IMP_DEDEKIND; SUBRING_GENERATED]];
        STRIP_TAC] THEN
      SUBGOAL_THEN
       `!Q:B->bool. prime_ideal (subring_generated L R) Q /\
                   {y | y IN ring_carrier O /\ (h:A->B) y IN Q} = m
                   ==> ~(Q = {ring_0 L})`
      ASSUME_TAC THENL
       [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
        SUBGOAL_THEN
         `{y | y IN ring_carrier O /\ (h:A->B) y IN {ring_0 L}} = {ring_0 O}`
        MP_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `y:A`
             THEN
          ASM_CASES_TAC `(y:A) IN ring_carrier O` THEN ASM_REWRITE_TAC[] THENL
           [MP_TAC(ISPECL [`O:A ring`; `subring_generated L (R:B->bool)`;
                           `h:A->B`; `y:A`] RING_MONOMORPHISM_EQ_0) THEN
            ASM_REWRITE_TAC[SUBRING_GENERATED];
            ASM_SMT_TAC[RING_0]];
          ASM_SMT_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `{Q | prime_ideal (subring_generated L R) Q /\
             {y | y IN ring_carrier O /\ (h:A->B) y IN Q} = m} =
        IMAGE (P:X->B->bool) k`
      ASSUME_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rhs(concl th) = `IMAGE (P:X->B->bool) k`)) THEN
        GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `Q:B->bool` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THEN
        DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) && is_neg(snd(strip_forall(concl th))) ||
          (try is_neg(rand(snd(strip_forall(concl th)))) with Failure _ ->
              false)))
        THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!i:X. i IN k ==> valuation_subring L ((W:X->B->bool) i) /\
                        (W i) subring_of L`
      ASSUME_TAC THENL
       [X_GEN_TAC `i:X` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`L:B ring`; `R:B->bool`; `(P:X->B->bool) i`;
                       `(W:X->B->bool) i`] l_w) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
        MP_TAC(ISPECL [`subring_generated L (R:B->bool)`; `L:B ring`; `I:B->B`;
                       `(P:X->B->bool) i`; `(W:X->B->bool) i`]
          DEDEKIND_LOCAL_VALUATION_RING) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
        SMT_TAC[valuation_subring];
        ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `V:B->bool` THEN STRIP_TAC THEN
        SUBGOAL_THEN `(R:B->bool) SUBSET V` ASSUME_TAC THENL
         [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN
          FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            aconv (concl th) `{x:B | integral_element (O,L) (h:A->B) x} = R`))
                THEN
          REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN MATCH_MP_TAC l_rw THEN
          MAP_EVERY EXISTS_TAC [`O:A ring`; `L:B ring`; `h:A->B`] THEN
              ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`L:B ring`; `R:B->bool`; `V:B->bool`] l_q) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`O:A ring`; `L:B ring`; `h:A->B`; `R:B->bool`;
            `V:B->bool`;
                       `m:A->bool`] l_pre) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o
             REWRITE_RULE[IN_ELIM_THM])] THEN
        SUBGOAL_THEN
         `{x:B | x IN R /\ ~ring_unit (subring_generated L V) x} IN
          IMAGE (P:X->B->bool) k`
        MP_TAC THENL
         [UNDISCH_TAC
           `{Q | prime_ideal (subring_generated L R) Q /\
                 {y | y IN ring_carrier O /\ (h:A->B) y IN Q} = m} =
            IMAGE (P:X->B->bool) k` THEN
          DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `i:X` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `i:X` THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`L:B ring`; `R:B->bool`; `(P:X->B->bool) i`;
                       `(W:X->B->bool) i`; `V:B->bool`] l_eq) THEN
        ANTS_TAC THENL [REPEAT CONJ_TAC THEN ASM_SIMP_TAC[]; SIMP_TAC[]];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`i:X`; `p:A`; `x:B`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`L:B ring`; `R:B->bool`; `(P:X->B->bool) i`;
                     `(W:X->B->bool) i`] l_w) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN `(h:A->B) p IN ring_carrier L /\ ~(h p = ring_0 L)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `ring_homomorphism (O:A ring,L:B ring) h` THEN
          SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          ASM_SIMP_TAC[RING_IRREDUCIBLE_IN_CARRIER];
          MP_TAC(ISPECL [`O:A ring`; `subring_generated L (R:B->bool)`;
              `h:A->B`;
                         `p:A`] RING_MONOMORPHISM_EQ_0) THEN
          ASM_SIMP_TAC[SUBRING_GENERATED; RING_IRREDUCIBLE_IN_CARRIER] THEN
          ASM_SMT_TAC[ring_irreducible]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`O:A ring`; `L:B ring`; `h:A->B`; `R:B->bool`;
          `m:A->bool`;
                     `p:A`; `1`; `(P:X->B->bool) i`] l_vp) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
      MP_TAC(ISPECL [`L:B ring`; `R:B->bool`; `(P:X->B->bool) i`;
                     `(W:X->B->bool) i`; `(h:A->B) p`] l_irr) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_SIMP_TAC[];
        STRIP_TAC] THEN
      SUBGOAL_THEN `(W:X->B->bool) i subring_of L` ASSUME_TAC THENL
       [UNDISCH_TAC `(i:X) IN k` THEN
        UNDISCH_TAC `!i:X. i IN k ==> valuation_subring L ((W:X->B->bool) i) /\
                                     W i subring_of L` THEN
        MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`subring_generated L ((W:X->B->bool) i)`; `(h:A->B) p`;
                     `x:B`] l_dvd) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        FIRST_ASSUM(fun th ->
          REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]) THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[ring_divides] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]) THEN
      REWRITE_TAC[SUBRING_GENERATED]);;
