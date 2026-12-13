(* ========================================================================= *)
(* Fourier inversion for the standard local additive character psi_p of      *)
(* Q_p and a self-dual Haar measure: if m is a Haar measure on Q_p with      *)
(* m(Z_p) = 1, then tate_fourier (tate_fourier f) y = f(-y) for every        *)
(* Schwartz-Bruhat function f.                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "FLT/tatelocal_fourier.ml";;
needs "FLT/tatelocal_level.ml";;
needs "FLT/haarquotient.ml";;

(* SELF_DUAL_HAAR_INTEGERS_MUL_LEVEL_BALL and
   TATE_FOURIER_FOURIER_STANDARD_LOCAL_CHARACTER_SELF_DUAL: the self-dual
   Haar measure normalisation for a general number field and Fourier
   inversion for it; and HAAR_MEASURE_ADIC_VALUATION_BALL_ZPOW: for any Haar
   measure m on K_p, m {nv x <= N zpow n} = N zpow n * m {nv x <= &1}. *)
let SELF_DUAL_HAAR_INTEGERS_MUL_LEVEL_BALL,
    TATE_FOURIER_FOURIER_STANDARD_LOCAL_CHARACTER_SELF_DUAL,
    HAAR_MEASURE_ADIC_VALUATION_BALL_ZPOW =
  (* shared local helpers (SD2P_CNT block from principalseries_span.ml;
      SD2_* as for T1) *)
  let SD2P_A = `adic_completion_ring (r:A ring) p` in
  let SD2P_JP = `ring_fractionate (adic_completion_ring (r:A ring) p)
                  {a | ring_regular (adic_completion_ring r p) a}` in
  let SD2P_MP = `ideal_generated (adic_completion_ring (r:A ring) p)
                  (IMAGE (adic_completion_ring_map r p) p)` in
  let SD2P_ZLT = prove
   (`!x n. &1 < x ==> (x zpow --n < &1 <=> &0 < n)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `x zpow &0 = &1`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THENL
     [REWRITE_TAC[REAL_ZPOW_NUM; real_pow]; ALL_TAC] THEN
    ASM_CASES_TAC `&0 < (n:int)` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC REAL_ZPOW_MONO_LT THEN ASM_REWRITE_TAC[] THEN
      ASM_INT_ARITH_TAC;
      REWRITE_TAC[REAL_NOT_LT] THEN MATCH_MP_TAC REAL_ZPOW_MONO THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_INT_ARITH_TAC]]) in
  let SD2P_LT1 = prove
   (`!(r:A ring) p k nv.
       dedekind_domain r /\ prime_ideal r p /\ ~(p = {ring_0 r}) /\
       &1 < (&(ideal_norm r p):real) /\
       k = fraction_ring(adic_completion_ring r p) /\
       (!x. nv x =
            if x = ring_0 k then &0
            else &(ideal_norm r p) zpow
                 --(dedekind_valuation (adic_completion_ring r p,k)
                     (ring_fractionate (adic_completion_ring r p)
                       {a | ring_regular (adic_completion_ring r p) a})
                     (ideal_generated (adic_completion_ring r p)
                       (IMAGE (adic_completion_ring_map r p) p))
                     x))
       ==> !z. z IN ring_carrier(adic_completion_ring r p)
               ==> (nv(ring_fractionate (adic_completion_ring r p)
                        {a | ring_regular (adic_completion_ring r p) a} z) < &1
                    <=> z IN ideal_generated (adic_completion_ring r p)
                           (IMAGE (adic_completion_ring_map r p) p))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] DEDEKIND_EXISTS_UNIFORMIZER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_var(lhs(concl th)))) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ ~(a = ring_0 r)` STRIP_ASSUME_TAC
      THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(ring_0 r IN ideal_pow (r:A ring) p 2)` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `a:A`]
      DEDEKIND_ADIC_COMPLETION_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `adic_completion_ring_map (r:A ring) p a IN
        ring_carrier(adic_completion_ring r p) /\
      ~(adic_completion_ring_map (r:A ring) p a =
        ring_0(adic_completion_ring r p))`
     STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (can (term_match []
        `ring_monomorphism(r:A ring,s:B ring) h`) o concl)) THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `prime_ideal (adic_completion_ring (r:A ring) p)
        (ideal_generated (adic_completion_ring r p)
          (IMAGE (adic_completion_ring_map r p) p)) /\
      ~(ideal_generated (adic_completion_ring (r:A ring) p)
          (IMAGE (adic_completion_ring_map r p) p) =
        {ring_0(adic_completion_ring r p)}) /\
      dedekind_domain(adic_completion_ring (r:A ring) p)`
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; DVR_IMP_DEDEKIND] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      DISCH_THEN(MP_TAC o SPEC `adic_completion_ring_map (r:A ring) p a` o
        REWRITE_RULE[EXTENSION]) THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_INC_GEN; IN_SING; SUBSET; IN_SING];
      ALL_TAC] THEN
    X_GEN_TAC `z:num->A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `z = ring_0(adic_completion_ring (r:A ring) p)` THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN
      MP_TAC(ISPEC `adic_completion_ring (r:A ring) p`
        RING_MONOMORPHISM_FRACTIONATE) THEN
      DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_fractionate (adic_completion_ring (r:A ring) p)
        {a | ring_regular (adic_completion_ring r p) a} z =
        ring_0(fraction_ring(adic_completion_ring r p)))`
     ASSUME_TAC THENL
     [MP_TAC(ISPEC `adic_completion_ring (r:A ring) p`
        RING_MONOMORPHISM_FRACTIONATE) THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [SD2P_A; `fraction_ring(adic_completion_ring (r:A ring) p)`;
                   SD2P_JP; SD2P_MP; `z:num->A->bool`]
      DEDEKIND_VALUATION_PRIME_IDEAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE]; ALL_TAC]
      THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[SD2P_ZLT]) in
  let SD2P_O = prove
   (`!(r:A ring) p k nv.
       dedekind_domain r /\ prime_ideal r p /\ ~(p = {ring_0 r}) /\
       &1 < (&(ideal_norm r p):real) /\
       k = fraction_ring(adic_completion_ring r p) /\
       (!x. nv x =
            if x = ring_0 k then &0
            else &(ideal_norm r p) zpow
                 --(dedekind_valuation (adic_completion_ring r p,k)
                     (ring_fractionate (adic_completion_ring r p)
                       {a | ring_regular (adic_completion_ring r p) a})
                     (ideal_generated (adic_completion_ring r p)
                       (IMAGE (adic_completion_ring_map r p) p))
                     x))
       ==> {x | x IN ring_carrier k /\ nv x <= &1} =
           IMAGE (ring_fractionate (adic_completion_ring r p)
                   {a | ring_regular (adic_completion_ring r p) a})
                 (ring_carrier(adic_completion_ring r p))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `field(k:((num->A->bool)#(num->A->bool)->bool)ring)`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[FRACTION_FIELD; DVR_IMP_DEDEKIND;
                   DEDEKIND_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `p:A->bool`; `k:((num->A->bool)#(num->A->bool)->bool)ring`;
      `ring_fractionate (adic_completion_ring r p)
         {a | ring_regular (adic_completion_ring (r:A ring) p) a}`;
      `ideal_generated (adic_completion_ring r p)
         (IMAGE (adic_completion_ring_map (r:A ring) p) p)`;
      `(&(ideal_norm (r:A ring) p):real)`;
      `nv:((num->A->bool)#(num->A->bool)->bool)->real`]
     DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      let t = snd(strip_forall(concl th)) in
      is_eq t &&
      (let l = lhs t in is_var l || is_comb l && is_var(rator l))))) THEN
    SUBGOAL_THEN `absolute_value (k:((num->A->bool)#(num->A->bool)->bool)ring)
      nv`
     ASSUME_TAC THENL
     [MATCH_MP_TAC NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE THEN FIRST_ASSUM
       ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      name_of(fst(strip_comb(rhs(concl th)))) = "mcball")) THEN
    ASM_SIMP_TAC[EXTENSION; IN_ELIM_THM; mcball; ABSOLUTE_VALUE_METRIC_FIELD; RING_0;
                 RING_SUB_LZERO; ABSOLUTE_VALUE_NEG] THEN
    X_GEN_TAC `x:(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_CASES_TAC
     `(x:(num->A->bool)#(num->A->bool)->bool) IN ring_carrier k` THEN
    ASM_SIMP_TAC[RING_SUB_LZERO; ABSOLUTE_VALUE_NEG]) in
  let SD2P_CLSABS = prove
   (`!(A:B ring) (k:C ring) (jp:B->C) (nv:C->real) mp w.
       ring_homomorphism(A,k) jp /\ mp SUBSET ring_carrier A /\
       {x | x IN ring_carrier k /\ nv x <= &1} = IMAGE jp (ring_carrier A) /\
       (!z. z IN ring_carrier A ==> (nv(jp z) < &1 <=> z IN mp)) /\
       w IN ring_carrier A
       ==> {y | y IN ring_carrier k /\ nv y <= &1 /\
                nv(ring_sub k y (jp w)) < &1} =
           IMAGE jp (ring_coset A mp w)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
    REWRITE_TAC[ring_coset] THEN REWRITE_TAC[SIMPLE_IMAGE] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `y:C` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `y:C` o
        REWRITE_RULE[EXTENSION; IN_ELIM_THM; IN_IMAGE] o check (is_eq o concl))
          THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:B` (CONJUNCTS_THEN2 SUBST_ALL_TAC
        ASSUME_TAC)) THEN
      EXISTS_TAC `v:B` THEN REWRITE_TAC[] THEN EXISTS_TAC `ring_sub A v w:B`
        THEN
      MP_TAC(RING_RULE `ring_add A w (ring_sub A v w) = (v:B)`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_sub A (v:B) w IN ring_carrier A` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      SUBGOAL_THEN `(jp:B->C)(ring_sub A v w) = ring_sub k (jp v) (jp w)`
      ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM; IMP_CONJ] THEN
      X_GEN_TAC `v:B` THEN DISCH_THEN SUBST1_TAC THEN
      X_GEN_TAC `z:B` THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `(z:B) IN ring_carrier A` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_add A w (z:B) IN ring_carrier A` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub k ((jp:B->C)(ring_add A w z)) (jp w) = jp z`
      SUBST1_TAC THENL
       [MP_TAC(RING_RULE `ring_sub A (ring_add A w z) w = (z:B)`) THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_SUB];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `(jp:B->C)(ring_add A w z)` o
        REWRITE_RULE[EXTENSION; IN_ELIM_THM; IN_IMAGE] o check (is_eq o concl))
          THEN
      ASM_SMT_TAC[]]) in
  let SD2P_CLS = prove
   (`!(r:A ring) p k nv.
       dedekind_domain r /\ prime_ideal r p /\ ~(p = {ring_0 r}) /\
       &1 < (&(ideal_norm r p):real) /\
       k = fraction_ring(adic_completion_ring r p) /\
       (!x. nv x =
            if x = ring_0 k then &0
            else &(ideal_norm r p) zpow
                 --(dedekind_valuation (adic_completion_ring r p,k)
                     (ring_fractionate (adic_completion_ring r p)
                       {a | ring_regular (adic_completion_ring r p) a})
                     (ideal_generated (adic_completion_ring r p)
                       (IMAGE (adic_completion_ring_map r p) p))
                     x))
       ==> !w. w IN ring_carrier(adic_completion_ring r p)
               ==> {y | y IN ring_carrier k /\ nv y <= &1 /\
                        nv(ring_sub k y
                            (ring_fractionate (adic_completion_ring r p)
                              {a | ring_regular (adic_completion_ring r p) a}
                                w))
                        < &1} =
                   IMAGE (ring_fractionate (adic_completion_ring r p)
                           {a | ring_regular (adic_completion_ring r p) a})
                         (ring_coset (adic_completion_ring r p)
                           (ideal_generated (adic_completion_ring r p)
                             (IMAGE (adic_completion_ring_map r p) p)) w)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:num->A->bool` THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`r:A ring`; `p:A->bool`;
           `k:((num->A->bool)#(num->A->bool)->bool) ring`;
             `nv:((num->A->bool)#(num->A->bool)->bool)->real`] SD2P_O) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`r:A ring`; `p:A->bool`;
           `k:((num->A->bool)#(num->A->bool)->bool) ring`;
             `nv:((num->A->bool)#(num->A->bool)->bool)->real`] SD2P_LT1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_var(lhs(concl th)))) THEN
    MATCH_MP_TAC SD2P_CLSABS THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_FRACTIONATE;
             RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_GENERATED]) in
  let SD2P_CNTABS = prove
   (`!(A:B ring) (k:C ring) (jp:B->C) (nv:C->real) mp.
       ring_monomorphism(A,k) jp /\ ring_ideal A mp /\
       FINITE(ring_carrier(quotient_ring A mp)) /\
       {x | x IN ring_carrier k /\ nv x <= &1} = IMAGE jp (ring_carrier A) /\
       (!w. w IN ring_carrier A
            ==> {y | y IN ring_carrier k /\ nv y <= &1 /\
                     nv(ring_sub k y (jp w)) < &1} =
                IMAGE jp (ring_coset A mp w))
       ==> CARD {{y | y IN ring_carrier k /\ nv y <= &1 /\
                      nv(ring_sub k y x) < &1} |
                 x | x IN ring_carrier k /\ nv x <= &1} =
           CARD(ring_carrier(quotient_ring A mp))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{{y | y IN ring_carrier k /\ nv y <= &1 /\ nv(ring_sub k y x) < &1} |
       x | x IN ring_carrier k /\ (nv:C->real) x <= &1} =
      IMAGE (IMAGE (jp:B->C)) (ring_carrier(quotient_ring A mp))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP QUOTIENT_RING_CARRIER th]) THEN
      GEN_REWRITE_TAC LAND_CONV [SIMPLE_IMAGE_GEN] THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SIMPLE_IMAGE] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM IMAGE_o] THEN
      MATCH_MP_TAC(SET_RULE
       `!(f:B->D) g s. (!x. x IN s ==> f x = g x)
                       ==> IMAGE f s = IMAGE g s`) THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!c. c IN ring_carrier(quotient_ring A mp)
                      ==> c SUBSET ring_carrier(A:B ring)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP QUOTIENT_RING_CARRIER th]) THEN
      REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `a:B` THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
      REWRITE_TAC[ring_coset; SUBSET; FORALL_IN_GSPEC] THEN MESON_TAC[RING_ADD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`jp:B->C`; `ring_carrier A:B->bool`] INJECTIVE_ON_IMAGE) THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o REWRITE_RULE[ring_monomorphism]);
      DISCH_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]]) in
  let SD2P_CNT = prove
   (`!(r:A ring) p k nv.
       dedekind_domain r /\ prime_ideal r p /\ ~(p = {ring_0 r}) /\
       &1 < (&(ideal_norm r p):real) /\
       FINITE(ring_carrier(quotient_ring r p)) /\
       k = fraction_ring(adic_completion_ring r p) /\
       (!x. nv x =
            if x = ring_0 k then &0
            else &(ideal_norm r p) zpow
                 --(dedekind_valuation (adic_completion_ring r p,k)
                     (ring_fractionate (adic_completion_ring r p)
                       {a | ring_regular (adic_completion_ring r p) a})
                     (ideal_generated (adic_completion_ring r p)
                       (IMAGE (adic_completion_ring_map r p) p))
                     x))
       ==> CARD {{y | y IN ring_carrier k /\ nv y <= &1 /\
                      nv(ring_sub k y x) < &1} |
                 x | x IN ring_carrier k /\ nv x <= &1} = ideal_norm r p`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`r:A ring`; `p:A->bool`;
           `k:((num->A->bool)#(num->A->bool)->bool) ring`;
           `nv:((num->A->bool)#(num->A->bool)->bool)->real`] SD2P_O) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`r:A ring`; `p:A->bool`;
           `k:((num->A->bool)#(num->A->bool)->bool) ring`;
           `nv:((num->A->bool)#(num->A->bool)->bool)->real`] SD2P_CLS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`r:A ring`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_var(lhs(concl th)))) THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `CARD(ring_carrier(quotient_ring (adic_completion_ring (r:A
      ring) p)
                  (ideal_generated (adic_completion_ring r p)
                    (IMAGE (adic_completion_ring_map r p) p))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SD2P_CNTABS THEN
      EXISTS_TAC `ring_fractionate (adic_completion_ring (r:A ring) p)
                    {a | ring_regular (adic_completion_ring r p) a}` THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE; RING_IDEAL_IDEAL_GENERATED]
        THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP ISOMORPHIC_RING_FINITENESS th]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[ideal_norm] THEN MATCH_MP_TAC ISOMORPHIC_RING_CARD THEN
      ASM_REWRITE_TAC[]]) in
  let SD2_ZLT = prove
   (`!x a b. &1 < x
             ==> (x zpow a < x zpow b <=> a < b) /\
                 (x zpow a <= x zpow b <=> a <= b)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `!a b. a < b ==> x zpow a < x zpow b` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_ZPOW_MONO_LT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a b. a <= b ==> x zpow a <= x zpow b` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_ZPOW_MONO THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ASM_MESON_TAC[REAL_NOT_LT; INT_NOT_LT; REAL_NOT_LE; INT_NOT_LE]) in
  let SD2_S2 = prove
   (`!(k:A ring) (V:A->int) (nv:A->real) (nv2:A->real) c d (p0:A).
       &1 < c /\ &1 < d /\
       (!x. nv x = if x = ring_0 k then &0 else c zpow --V x) /\
       (!x. nv2 x = if x = ring_0 k then &0 else d zpow --V x) /\
       nv p0 = inv c
       ==> ~(p0 = ring_0 k) /\ V p0 = &1 /\ nv2 p0 = inv d /\
           &0 < nv2 p0 /\ nv2 p0 < &1 /\
           (!x. ~(x = ring_0 k) ==> nv2 x = nv2 p0 zpow (V x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!a b:int. (c:real) zpow a = c zpow b <=> a = b` ASSUME_TAC
      THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM; GSYM
       INT_LE_ANTISYM] THEN
      ASM_SIMP_TAC[SD2_ZLT]; ALL_TAC] THEN
    SUBGOAL_THEN `~(p0:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `(nv:A->real) p0 = inv c` THEN
       ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_ARITH `(&0:real) = x <=> x = &0`; REAL_INV_EQ_0] THEN
        ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(V:A->int) p0 = &1` ASSUME_TAC THENL
     [UNDISCH_TAC `(nv:A->real) p0 = inv c` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `inv c = c zpow --(&1)` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_1]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ZPOW_NEG; REAL_ZPOW_1; REAL_ZPOW_INV; REAL_LT_INV;
      REAL_INV_LT_1;
                 REAL_ARITH `&1 < (d:real) ==> &0 < d`]) in
  let SD2_S3 = prove
   (`!(k:A ring) (nv:A->real) (p0:A) top.
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       top = mtopology(absolute_value_metric k nv) /\
       compact_in top {x | x IN ring_carrier k /\ nv x <= &1}
       ==> !r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `r:real` THEN
    SUBGOAL_THEN `absolute_value k (nv:A->real)` ASSUME_TAC THENL
     [ASM_MESON_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_1 k:A = ring_0 k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field]; ALL_TAC] THEN
    SUBGOAL_THEN `~(p0:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `&0 < (nv:A->real) p0` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_LT_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `topological_ring k (top:A topology)` ASSUME_TAC THENL
     [ASM_MESON_TAC[TOPOLOGICAL_RING_ABSOLUTE_VALUE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`inv((nv:A->real) p0)`; `r:real`] REAL_ARCH_POW) THEN
    ANTS_TAC THENL [MATCH_MP_TAC REAL_INV_1_LT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    SUBGOAL_THEN `?u:A. u IN ring_carrier k /\ (nv:A->real) u = inv(nv(p0:A))
      pow n /\
                       ring_mul k u (ring_pow k p0 n) = ring_1 k`
    (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_pow k (ring_inv k p0) n:A` THEN
      ASM_SIMP_TAC[RING_POW; RING_INV; ABSOLUTE_VALUE_POW; ABSOLUTE_VALUE_INV;
                   GSYM RING_MUL_POW; FIELD_MUL_LINV; RING_POW_ONE];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `IMAGE (ring_mul k (u:A)) {x | x IN ring_carrier k /\
      (nv:A->real) x <= &1}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `top:A topology`; `top:A topology`;
                     `\x:A. (u:A)`; `\x:A. x`] CONTINUOUS_MAP_RING_MUL) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
      ANTS_TAC THENL [ASM_SMT_TAC[topological_ring]; REWRITE_TAC[ETA_AX]];
      REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
      STRIP_TAC THEN EXISTS_TAC `ring_mul k (ring_pow k p0 n) (x:A)` THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_MUL_LID; RING_MUL;
                   ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(nv:A->real) p0 pow n * inv(nv p0) pow n` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE;
         REAL_LT_IMP_LE] THEN
        ASM_REAL_ARITH_TAC;
        REWRITE_TAC[GSYM REAL_POW_MUL] THEN
        ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_POW_ONE;
          REAL_LE_REFL]];
      SUBGOAL_THEN `{x | x IN ring_carrier k /\ nv x <= r} =
                    mcball (absolute_value_metric k nv) (ring_0 k:A,r)`
      SUBST1_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[CLOSED_IN_MCBALL]] THEN
      ASM_SIMP_TAC[mcball; ABSOLUTE_VALUE_METRIC_FIELD; RING_0; EXTENSION;
        IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
      ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN
      ASM_SIMP_TAC[RING_SUB_LZERO; ABSOLUTE_VALUE_NEG]]) in
  let SD2_Z0 = prove
   (`!r:A ring. ring_0(fraction_ring r) IN
    IMAGE (ring_fractionate r {a | ring_regular r a}) (ring_carrier r)`,
    GEN_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_0(r:A ring)` THEN
    REWRITE_TAC[RING_0] THEN
    MP_TAC(ISPECL [`r:A ring`; `{a | ring_regular (r:A ring) a}`]
      RING_HOMOMORPHISM_FRACTIONATE) THEN
    REWRITE_TAC[RING_MULTSYS_REGULAR; GSYM fraction_ring] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th])) in
  let SD2_LP = prove
   (`!(k:A ring) p y.
    prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)}) /\
    y IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers k)
      p))
    ==> (ring_0(infinite_adele_ring k),
         RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0(ring_of_integers k)})}
          (\P. if P = p then y
               else ring_0(fraction_ring(adic_completion_ring (ring_of_integers
                 k) P))))
        IN ring_carrier(adele_ring k)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0] THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM] THEN
    (CONJ_TAC THENL
       [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
        X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:A->bool}` THEN
        REWRITE_TAC[FINITE_SING; SUBSET; IN_SING] THEN X_GEN_TAC `P:A->bool`
          THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_CASES_TAC `P:A->bool = p` THEN
          ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[SD2_Z0]])) in
  let SD2_ADD = prove
   (`!(K:A ring) p x z.
       number_field K /\ prime_ideal (ring_of_integers K) p /\
       ~(p = {ring_0(ring_of_integers K)}) /\
       x IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
         K) p)) /\
       z IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
         K) p))
       ==> standard_local_character K p
             (ring_add (fraction_ring(adic_completion_ring (ring_of_integers
               K) p)) x z) =
           standard_local_character K p x * standard_local_character K p z`,
    REPEAT STRIP_TAC THEN MP_TAC(ISPEC `K:A ring`
      ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
      ASM_REWRITE_TAC[adelic_additive_character] THEN DISCH_THEN(MP_TAC o
      CONJUNCT1 o CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o SPECL [`(ring_0(infinite_adele_ring (K:A ring)),
        RESTRICTION {P | prime_ideal (ring_of_integers K) P /\
                         ~(P = {ring_0(ring_of_integers K)})}
         (\P. if P = p then x
              else ring_0(fraction_ring(adic_completion_ring (ring_of_integers
                K) P))))`; `(ring_0(infinite_adele_ring (K:A ring)),
        RESTRICTION {P | prime_ideal (ring_of_integers K) P /\
                         ~(P = {ring_0(ring_of_integers K)})}
         (\P. if P = p then z
              else ring_0(fraction_ring(adic_completion_ring (ring_of_integers
                K) P))))`]) THEN ASM_SIMP_TAC[SD2_LP] THEN
    REWRITE_TAC[standard_local_character] THEN DISCH_THEN(SUBST1_TAC o SYM)
      THEN AP_TERM_TAC THEN
    REWRITE_TAC[adele_ring; PROD_RING; FINITE_ADELE_RING] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
    CONJ_TAC THENL [SIMP_TAC[RING_ADD_LZERO; RING_0];
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `P:A->bool` THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_0]]) in
  let SD2_QP1 = prove
   (`!(K:A ring) r p k nv.
       number_field K /\ r = ring_of_integers K /\
       prime_ideal r p /\ ~(p = {ring_0 r}) /\
       k = fraction_ring(adic_completion_ring r p) /\
       (!x. nv x =
            if x = ring_0 k then &0
            else &(ideal_norm r p) zpow
                 --(dedekind_valuation (adic_completion_ring r p,k)
                     (ring_fractionate (adic_completion_ring r p)
                       {a | ring_regular (adic_completion_ring r p) a})
                     (ideal_generated (adic_completion_ring r p)
                       (IMAGE (adic_completion_ring_map r p) p))
                     x))
       ==> field k /\
           (!x. x IN ring_carrier k
                ==> &0 <= nv x /\ (nv x = &0 <=> x = ring_0 k)) /\
           (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                  ==> nv(ring_mul k x y) = nv x * nv y) /\
           (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                  ==> nv(ring_add k x y) <= max (nv x) (nv y)) /\
           compact_in
            (mtopology(metric(ring_carrier k,\(x,y). nv(ring_sub k x y))))
            {x | x IN ring_carrier k /\ nv x <= &1} /\
           &1 < (&(ideal_norm r p):real) /\
           FINITE(ring_carrier(quotient_ring r p))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain (r:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(ring_carrier(quotient_ring (r:A ring) p))`
     ASSUME_TAC THENL
     [UNDISCH_TAC `~(p = {ring_0(r:A ring)})` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
      ASM_SMT_TAC[PRIME_IMP_RING_IDEAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 < (&(ideal_norm (r:A ring) p):real)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN MATCH_MP_TAC IDEAL_NORM_GT_1 THEN
      UNDISCH_TAC `prime_ideal (r:A ring) p` THEN
      SIMP_TAC[prime_ideal; proper_ideal; PSUBSET] THEN
      DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th = `r:A ring = ring_of_integers K`)) THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `field(k:((num->A->bool)#(num->A->bool)->bool)ring)`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[FRACTION_FIELD; DVR_IMP_DEDEKIND;
                   DEDEKIND_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `p:A->bool`; `k:((num->A->bool)#(num->A->bool)->bool)ring`;
      `ring_fractionate (adic_completion_ring r p)
         {a | ring_regular (adic_completion_ring (r:A ring) p) a}`;
      `ideal_generated (adic_completion_ring r p)
         (IMAGE (adic_completion_ring_map (r:A ring) p) p)`;
      `(&(ideal_norm (r:A ring) p):real)`;
      `nv:((num->A->bool)#(num->A->bool)->bool)->real`]
     DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
     [ASSUME `FINITE(ring_carrier(quotient_ring (r:A ring) p))`]) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      let t = snd(strip_forall(concl th)) in
      is_eq t &&
      (let l = lhs t in is_var l || is_comb l && is_var(rator l))))) THEN
    SUBGOAL_THEN `absolute_value (k:((num->A->bool)#(num->A->bool)->bool)ring)
      nv`
     ASSUME_TAC THENL
     [MATCH_MP_TAC NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE THEN FIRST_ASSUM
       ACCEPT_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `nonarchimedean_absolute_value
      (k:((num->A->bool)#(num->A->bool)->bool)ring) nv` THEN
    REWRITE_TAC[nonarchimedean_absolute_value; absolute_value] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM absolute_value_metric] THEN
    SUBGOAL_THEN `{x | x IN ring_carrier k /\ nv x <= &1} =
                  mcball (absolute_value_metric k nv)
                    (ring_0 (k:((num->A->bool)#(num->A->bool)->bool)ring),&1)`
     SUBST1_TAC THENL
     [ASM_SIMP_TAC[EXTENSION; IN_ELIM_THM; mcball; ABSOLUTE_VALUE_METRIC_FIELD;
       RING_0;
                   RING_SUB_LZERO; ABSOLUTE_VALUE_NEG] THEN
      X_GEN_TAC `x:(num->A->bool)#(num->A->bool)->bool` THEN
      ASM_CASES_TAC
       `(x:(num->A->bool)#(num->A->bool)->bool) IN ring_carrier k` THEN
      ASM_SIMP_TAC[RING_SUB_LZERO; ABSOLUTE_VALUE_NEG];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      name_of(fst(strip_comb(rhs(concl th)))) = "mcball")) THEN
    FIRST_ASSUM ACCEPT_TAC) in
  let SD2_BALL = prove
   (`!(k:A ring) (f:A->real).
       field k /\ absolute_value k f
       ==> {x | x IN ring_carrier k /\ f x <= &1} =
           mcball (absolute_value_metric k f) (ring_0 k,&1)`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[mcball; ABSOLUTE_VALUE_METRIC_FIELD; RING_0; EXTENSION;
      IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN
    ASM_SIMP_TAC[RING_SUB_LZERO; ABSOLUTE_VALUE_NEG]) in
  let SD2_OPEN = prove
   (`!(k:A ring) (nv:A->real) (nv2:A->real) c d s.
       field k /\ absolute_value k nv /\ absolute_value k nv2 /\
       &1 < c /\ &0 < d /\
       (!z j. z IN ring_carrier k /\ nv2 z < d zpow j ==> nv z < c zpow j) /\
       open_in (mtopology(absolute_value_metric k nv)) s
       ==> open_in (mtopology(absolute_value_metric k nv2)) s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`] ABSOLUTE_VALUE_METRIC_FIELD) THEN
    MP_TAC(ISPECL [`k:A ring`; `nv2:A->real`] ABSOLUTE_VALUE_METRIC_FIELD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `open_in (mtopology(absolute_value_metric k (nv:A->real))) s`
        THEN
    ASM_REWRITE_TAC[OPEN_IN_MTOPOLOGY; SUBSET; IN_MBALL] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`inv c:real`; `r:real`] REAL_ARCH_POW_INV) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_INV_LT_1]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    EXISTS_TAC `d zpow (--(&n))` THEN
    ASM_SIMP_TAC[REAL_ZPOW_LT] THEN
    X_GEN_TAC `y:A` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `c zpow (--(&n))` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB];
      REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; GSYM REAL_POW_INV] THEN
      ASM_REAL_ARITH_TAC]) in
  let SD2_TOP = prove
   (`!(k:A ring) (V:A->int) (nv:A->real) (nv2:A->real) c d.
       field k /\ absolute_value k nv /\ absolute_value k nv2 /\
       &1 < c /\ &1 < d /\
       (!x. nv x = if x = ring_0 k then &0 else c zpow --V x) /\
       (!x. nv2 x = if x = ring_0 k then &0 else d zpow --V x)
       ==> mtopology(absolute_value_metric k nv) =
           mtopology(absolute_value_metric k nv2)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!z j. (nv2:A->real) z < d zpow j <=> (nv:A->real) z < c zpow
        j`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[REAL_ZPOW_LT; REAL_ARITH `&1 < x ==> &0 < (x:real)`;
          SD2_ZLT];
      ALL_TAC] THEN
    REWRITE_TAC[TOPOLOGY_EQ] THEN GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC SD2_OPEN THENL
     [MAP_EVERY EXISTS_TAC [`nv:A->real`; `c:real`; `d:real`];
      MAP_EVERY EXISTS_TAC [`nv2:A->real`; `d:real`; `c:real`]] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY ASM_REAL_ARITH_TAC THEN ASM_MESON_TAC[]) in
  let SD2_AC = REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
                TRY REFL_TAC THEN TRY REAL_ARITH_TAC in
  let SD2_ENV = prove
   (`!(K:A ring) r p (k:((num->A->bool)#(num->A->bool)->bool) ring) (nv:(
       (num->A->bool)#(num->A->bool)->bool)->real) p0.
     number_field K /\ r = ring_of_integers K /\ prime_ideal r p /\
     ~(p = {ring_0 r}) /\ k = fraction_ring(adic_completion_ring r p) /\
     (!x. nv x = if x = ring_0 k then &0 else (&(ideal_norm (r:A ring) p):real)
         zpow --(dedekind_valuation (adic_completion_ring (r:A ring)
             (p:A->bool),k:((num->A->bool)#(num->A->bool)->bool) ring)
                 (ring_fractionate (adic_completion_ring (r:A ring)
                     (p:A->bool)) {a | ring_regular (adic_completion_ring r p)
                         a}) (ideal_generated (adic_completion_ring (r:A ring)
                             (p:A->bool)) (IMAGE (adic_completion_ring_map r p)
                                 p)) x)) /\
     p0 IN ring_carrier k /\ nv p0 = inv((&(ideal_norm (r:A ring) p):real))
     ==> field k /\ nonarchimedean_absolute_value k nv /\ &0 < nv p0 /\
         nv p0 < &1 /\
         (!x. x IN ring_carrier k /\ ~(x = ring_0 k) ==> ?j. nv x = nv p0 zpow
             j) /\
         adic_completion_field_topology r p = mtopology(absolute_value_metric k
             nv) /\
         (!s. compact_in (mtopology(absolute_value_metric k nv))
                         {x | x IN ring_carrier k /\ nv x <= s}) /\
         (!x z. x IN ring_carrier k /\ z IN ring_carrier k
                ==> standard_local_character (K:A ring) p (ring_add k x z) =
                    standard_local_character (K:A ring) p x *
                        standard_local_character (K:A ring) p z) /\
         (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow
             additive_character_level (k,nv,p0) (standard_local_character (K:A
                 ring) p)
              ==> standard_local_character (K:A ring) p x = Cx(&1)) /\
         (?x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow
             (additive_character_level (k,nv,p0) (standard_local_character (K:A
                 ring) p) + &1) /\
              ~(standard_local_character (K:A ring) p x = Cx(&1))) /\
         inv(nv p0) = (&(ideal_norm (r:A ring) p):real) /\
         CARD {{y | y IN ring_carrier k /\ nv y <= &1 /\ nv(ring_sub k y x) <
             &1} |
               x | x IN ring_carrier k /\ nv x <= &1} = ideal_norm r p`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain (r:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(SPECL [`K:A ring`; `r:A ring`; `p:A->bool`; `k:((num->A->bool)#
        (num->A->bool)->bool) ring`;
                  `nv:((num->A->bool)#(num->A->bool)->bool)->real`] SD2_QP1)
                      THEN
    ANTS_TAC THENL [SD2_AC; STRIP_TAC] THEN
  MP_TAC(SPECL [`r:A ring`; `p:A->bool`; `k:((num->A->bool)#
      (num->A->bool)->bool) ring`; `ring_fractionate (adic_completion_ring (r:A
          ring) (p:A->bool)) {a | ring_regular (adic_completion_ring r p) a}`;
              `ideal_generated (adic_completion_ring (r:A ring) (p:A->bool))
                  (IMAGE (adic_completion_ring_map r p) p)`; `(&(ideal_norm
                      (r:A ring) p):real)`;
                  `nv:((num->A->bool)#(num->A->bool)->bool)->real`]
                      DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ANTS_TAC THENL [SD2_AC; STRIP_TAC] THEN
  SUBGOAL_THEN `?nv2:((num->A->bool)#(num->A->bool)->bool)->real. !x. nv2 x =
                   if x = ring_0 k then &0 else &2 zpow --(dedekind_valuation
                       (adic_completion_ring (r:A ring) (p:A->bool),k:(
                           (num->A->bool)#(num->A->bool)->bool) ring)
                               (ring_fractionate (adic_completion_ring (r:A
                                   ring) (p:A->bool)) {a | ring_regular
                                       (adic_completion_ring r p) a})
                                        (ideal_generated (adic_completion_ring
                                        (r:A ring) (p:A->bool)) (IMAGE
                                        (adic_completion_ring_map r p) p)) x)`
    (X_CHOOSE_TAC `nv2:((num->A->bool)#(num->A->bool)->bool)->real`) THENL
     [EXISTS_TAC `\x:((num->A->bool)#(num->A->bool)->bool). if x = ring_0 k
         then &0 else &2 zpow --(dedekind_valuation (adic_completion_ring (r:A
             ring) (p:A->bool),k:((num->A->bool)#(num->A->bool)->bool) ring)
                 (ring_fractionate (adic_completion_ring (r:A ring)
                     (p:A->bool)) {a | ring_regular (adic_completion_ring r p)
                         a}) (ideal_generated (adic_completion_ring (r:A ring)
                             (p:A->bool)) (IMAGE (adic_completion_ring_map r p)
                                 p)) x)` THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`r:A ring`; `p:A->bool`; `k:((num->A->bool)#
        (num->A->bool)->bool) ring`; `ring_fractionate (adic_completion_ring
            (r:A ring) (p:A->bool)) {a | ring_regular (adic_completion_ring r
                p) a}`; `ideal_generated (adic_completion_ring (r:A ring)
                    (p:A->bool)) (IMAGE (adic_completion_ring_map r p) p)`;
                        `&2:real`;
                  `nv2:((num->A->bool)#(num->A->bool)->bool)->real`]
                      DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ANTS_TAC THENL [SD2_AC; STRIP_TAC] THEN
  SUBGOAL_THEN `adic_completion_field_topology r p =
                  mtopology(absolute_value_metric k (nv2:((num->A->bool)#
                      (num->A->bool)->bool)->real))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[adic_completion_field_topology] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN ONCE_REWRITE_TAC[FUN_EQ_THM] THEN
      BETA_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN `mtopology(absolute_value_metric k (nv:((num->A->bool)#
      (num->A->bool)->bool)->real)) =
                  mtopology(absolute_value_metric k (nv2:((num->A->bool)#
                      (num->A->bool)->bool)->real))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SD2_TOP THEN
      MAP_EVERY EXISTS_TAC [`dedekind_valuation (adic_completion_ring (r:A
          ring) (p:A->bool),k:((num->A->bool)#(num->A->bool)->bool) ring)
              (ring_fractionate (adic_completion_ring (r:A ring) (p:A->bool))
                  {a | ring_regular (adic_completion_ring r p) a})
                      (ideal_generated (adic_completion_ring (r:A ring)
                          (p:A->bool)) (IMAGE (adic_completion_ring_map r p)
                              p))`; `(&(ideal_norm (r:A ring) p):real)`;
                                  `&2:real`] THEN
      SD2_AC THEN ASM_SMT_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
      ALL_TAC] THEN
  MP_TAC(ISPECL [`k:((num->A->bool)#(num->A->bool)->bool) ring`;
      `dedekind_valuation (adic_completion_ring (r:A ring) (p:A->bool),k:(
          (num->A->bool)#(num->A->bool)->bool) ring) (ring_fractionate
              (adic_completion_ring (r:A ring) (p:A->bool)) {a | ring_regular
                  (adic_completion_ring r p) a}) (ideal_generated
                      (adic_completion_ring (r:A ring) (p:A->bool)) (IMAGE
                          (adic_completion_ring_map r p) p))`; `nv:(
                              (num->A->bool)#(num->A->bool)->bool)->real`; `nv:
                                  ((num->A->bool)#(num->A->bool)->bool)->real`;
                                      `(&(ideal_norm (r:A ring) p):real)`;
                  `(&(ideal_norm (r:A ring) p):real)`; `p0:((num->A->bool)#
                      (num->A->bool)->bool)`] SD2_S2) THEN
    ANTS_TAC THENL [SD2_AC; STRIP_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                      ==> ?j. (nv:((num->A->bool)#(num->A->bool)->bool)->real)
                          x = nv p0 zpow j` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXISTS_TAC `dedekind_valuation
         (adic_completion_ring (r:A ring) (p:A->bool),k:((num->A->bool)#
             (num->A->bool)->bool) ring) (ring_fractionate
                 (adic_completion_ring (r:A ring) (p:A->bool)) {a |
                     ring_regular (adic_completion_ring r p) a})
                         (ideal_generated (adic_completion_ring (r:A ring)
                             (p:A->bool)) (IMAGE (adic_completion_ring_map r p)
                                 p)) x` THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN `compact_in (mtopology(absolute_value_metric k (nv:(
      (num->A->bool)#(num->A->bool)->bool)->real)))
                   {x | x IN ring_carrier k /\ nv x <= &1}` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:((num->A->bool)#(num->A->bool)->bool) ring`; `nv:(
         (num->A->bool)#(num->A->bool)->bool)->real`] SD2_BALL) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]; DISCH_THEN
           SUBST1_TAC] THEN
      UNDISCH_TAC `IMAGE (ring_fractionate (adic_completion_ring (r:A ring)
          (p:A->bool)) {a | ring_regular (adic_completion_ring r p) a})
              (ring_carrier (adic_completion_ring r p)) =
                   mcball (absolute_value_metric k (nv:((num->A->bool)#
                       (num->A->bool)->bool)->real)) (ring_0 k,&1)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN `!s. compact_in (mtopology(absolute_value_metric k (nv:(
      (num->A->bool)#(num->A->bool)->bool)->real)))
                       {x | x IN ring_carrier k /\ nv x <= s}` ASSUME_TAC THENL
     [MATCH_MP_TAC SD2_S3 THEN EXISTS_TAC `p0:((num->A->bool)#
         (num->A->bool)->bool)` THEN SD2_AC;
      ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
       is_var(lhs(concl th)) && mem (fst(dest_var(lhs(concl th)))) ["k";
           "r"]))) THEN
  SUBGOAL_THEN `CARD {{y | y IN ring_carrier (fraction_ring
      (adic_completion_ring (ring_of_integers (K:A ring)) p)) /\ (nv:(
          (num->A->bool)#(num->A->bool)->bool)->real) y <= &1 /\
                       nv(ring_sub (fraction_ring (adic_completion_ring
                           (ring_of_integers (K:A ring)) p)) y x) < &1} |
                  x | x IN ring_carrier (fraction_ring (adic_completion_ring
                      (ring_of_integers (K:A ring)) p)) /\ nv x <= &1} =
                  ideal_norm (ring_of_integers (K:A ring)) p` ASSUME_TAC THENL
     [MATCH_MP_TAC SD2P_CNT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> let c = concl th in
       is_forall c && (let b = snd(dest_forall c) in is_eq b && is_cond(rhs
           b))))) THEN
  SUBGOAL_THEN `!x z. x IN ring_carrier (fraction_ring (adic_completion_ring
      (ring_of_integers (K:A ring)) p)) /\ z IN ring_carrier (fraction_ring
          (adic_completion_ring (ring_of_integers (K:A ring)) p))
                  ==> standard_local_character (K:A ring) p (ring_add
                      (fraction_ring (adic_completion_ring (ring_of_integers
                          (K:A ring)) p)) x z) = standard_local_character (K:A
                              ring) p x * standard_local_character (K:A ring) p
                                  z` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SD2_ADD THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier (fraction_ring (adic_completion_ring
      (ring_of_integers (K:A ring)) p)) /\ (nv:((num->A->bool)#
          (num->A->bool)->bool)->real) x <= &1
                      ==> standard_local_character (K:A ring) p x = Cx(&1)`
                          ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC STANDARD_LOCAL_CHARACTER_EQ_ONE_OF_INTEGRAL THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:((num->A->bool)#(num->A->bool)->bool)) IN {x | x IN
          ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers
              (K:A ring)) p)) /\ (nv:((num->A->bool)#
                  (num->A->bool)->bool)->real) x <= &1}`
      MP_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      ASM_SIMP_TAC[SD2_BALL; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  MP_TAC(ISPECL [`(fraction_ring (adic_completion_ring (ring_of_integers (K:A
      ring)) p))`; `nv:((num->A->bool)#(num->A->bool)->bool)->real`; `p0:(
          (num->A->bool)#(num->A->bool)->bool)`; `standard_local_character (K:A
              ring) p`]
       ADDITIVE_CHARACTER_LEVEL_TRIVIAL_AND_NONTRIVIAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXISTS_TAC `&0:int` THEN ASM_REWRITE_TAC[REAL_ZPOW_0];
        ASM_SIMP_TAC[STANDARD_LOCAL_CHARACTER_NE_ONE]];
      DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[REAL_INV_INV]) in
  let SD2_IND = prove
     (`!(k:A ring) (top:A topology) (m:A measure_space) (s:A->bool).
         haar_measure (ring_additive_group k) top m /\ compact_in top s
         ==> s IN measure_finite m /\
             measure_integrable m (\x. if x IN s then Cx(&1) else Cx(&0)) /\
             measure_integral m (\x. if x IN s then Cx(&1) else Cx(&0)) =
             Cx(measure_value m s)`,
      REWRITE_TAC[haar_measure; radon_measure] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(s:A->bool) IN measure_finite m` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`; `Cx(&1)`]
        MEASURE_INTEGRAL_INDICATOR_CONST) THEN
      ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_CMUL; COMPLEX_MUL_RID]) in
  let SD2_KEY = prove
   (`!(k:A ring) (nv:A->real) p0 top m (psi:A->complex) n.
     field k /\ nonarchimedean_absolute_value k nv /\ p0 IN ring_carrier k /\
     &0 < nv p0 /\ nv p0 < &1 /\
     (!x. x IN ring_carrier k /\ ~(x = ring_0 k) ==> ?j. nv x = nv p0 zpow j) /\
     top = mtopology(absolute_value_metric k nv) /\
     haar_measure (ring_additive_group k) top m /\
     (!r. compact_in top {x | x IN ring_carrier k /\ nv x <= r}) /\
     (!x z. x IN ring_carrier k /\ z IN ring_carrier k
            ==> psi(ring_add k x z) = psi x * psi z) /\
     (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n ==> psi x = Cx(&1))
         /\
     (?x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow (n + &1) /\
          ~(psi x = Cx(&1)))
     ==> measure_value m {x | x IN ring_carrier k /\ nv x <= &1} *
         measure_value m {x | x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n}
             =
         &(CARD {{z | z IN ring_carrier k /\ nv z <= &1 /\
                      nv(ring_sub k z x) < &1} |
                 x | x IN ring_carrier k /\ nv x <= &1}) zpow n *
         measure_value m {x | x IN ring_carrier k /\ nv x <= &1} pow 2`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
        ASSUME_TAC th) THEN
    SUBGOAL_THEN `measure_carrier (m:A measure_space) = ring_carrier k`
    ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group k) top (m:A
         measure_space)` THEN
      REWRITE_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP]
          THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(nv:A->real)(ring_0 k) = &0` ASSUME_TAC THENL
     [UNDISCH_TAC `nonarchimedean_absolute_value k (nv:A->real)` THEN
      REWRITE_TAC[nonarchimedean_absolute_value; absolute_value] THEN
      MESON_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(psi:A->complex)(ring_0 k) = Cx(&1)` ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 <= inv((nv:A->real) p0) zpow n` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_ZPOW_LE THEN ASM_SIMP_TAC[REAL_LE_INV_EQ;
           REAL_LT_IMP_LE];
        ALL_TAC] THEN
      MATCH_MP_TAC(ASSUME `!x. x IN ring_carrier k /\
        (nv:A->real) x <= inv(nv p0) zpow n ==> (psi:A->complex) x = Cx(&1)`)
            THEN
      ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
      `m:A measure_space`; `psi:A->complex`; `n:int`; `ring_0 k:A`; `&0:int`;
      `ring_0 k:A`] TATE_FOURIER_FOURIER_INDICATOR_BALL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONV_RULE(RAND_CONV(SIMP_CONV[RING_ADD_LZERO; RING_0;
      INT_NEG_0; REAL_ZPOW_0; ASSUME `(nv:A->real)(ring_0 k) = &0`; REAL_POS;
      COMPLEX_MUL_RID]))) THEN
    SUBGOAL_THEN
     `tate_fourier k psi m
       (tate_fourier k psi m
         (\x. if x IN ring_carrier k /\
                 (nv:A->real)(ring_sub k x (ring_0 k)) <= inv(nv p0) zpow --(&0)
              then Cx(&1) else Cx(&0))) (ring_0 k) =
      Cx(measure_value m {x | x IN ring_carrier k /\ nv x <= &1}) *
      Cx(measure_value m {x | x IN ring_carrier k /\ nv x <= inv(nv p0) zpow
          n})`
    SUBST1_TAC THENL
     [ALL_TAC; REWRITE_TAC[GSYM CX_MUL; CX_INJ]] THEN
  GEN_REWRITE_TAC LAND_CONV [tate_fourier] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `measure_integral m (\x:A.
      Cx(measure_value m {x | x IN ring_carrier k /\ (nv:A->real) x <= &1}) *
      (if x IN {x | x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n}
       then Cx(&1) else Cx(&0)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
       `!m (f:A->complex) g. (!x. x IN measure_carrier m ==> f x = g x)
                             ==> measure_integral m f = measure_integral m g`)
                                 THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `top:A topology`;
        `m:A measure_space`; `psi:A->complex`; `n:int`; `ring_0 k:A`; `&0:int`;
        `w:A`] TATE_FOURIER_INDICATOR_BALL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_0; INT_NEG_0;
        REAL_ZPOW_0; INT_ADD_RID; IN_ELIM_THM; COMPLEX_MUL_LID;
            COMPLEX_MUL_RID];
      MP_TAC(ISPECL [`k:A ring`; `top:A topology`; `m:A measure_space`;
        `{x | x IN ring_carrier k /\ (nv:A->real) x <= inv(nv p0) zpow n}`]
        SD2_IND) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`m:A measure_space`;
        `\x:A. if x IN {x | x IN ring_carrier k /\ (nv:A->real) x <= inv(nv p0)
            zpow n}
               then Cx(&1) else Cx(&0)`;
        `Cx(measure_value m {x | x IN ring_carrier k /\ (nv:A->real) x <= &1})`]
        MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
      ASM_SIMP_TAC[]]) in
  let SD2_ARITH = prove
   (`!N n. &1 < N ==> N zpow n * (N rpow (--real_of_int n / &2)) pow 2 = &1`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (N:real)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]
        THEN
    SUBGOAL_THEN `(N rpow (--real_of_int n / &2)) pow 2 = N rpow (--real_of_int
        n)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` SUBST1_TAC) (SPEC `n:int` INT_IMAGE)
        THEN
    REWRITE_TAC[REAL_ZPOW_NUM; REAL_ZPOW_NEG; int_of_num_th; int_neg_th;
                REAL_NEG_NEG] THEN
    ASM_SIMP_TAC[RPOW_NEG; RPOW_POW; REAL_MUL_RINV; REAL_MUL_LINV; REAL_POW_NZ;
                 REAL_LT_IMP_NZ]) in
  (* thb_1 helpers *)
  let HBP_A = `adic_completion_ring (r:A ring) p` in
  let HBP_JP = `ring_fractionate (adic_completion_ring (r:A ring) p)
                  {a | ring_regular (adic_completion_ring r p) a}` in
  let HBP_MP = `ideal_generated (adic_completion_ring (r:A ring) p)
                  (IMAGE (adic_completion_ring_map r p) p)` in
  let HBP_T = `adic_completion_ring_map (r:A ring) p a` in
  let HB_UNIF = prove
   (`!(r:A ring) p k nv.
       dedekind_domain r /\ prime_ideal r p /\ ~(p = {ring_0 r}) /\
       k = fraction_ring(adic_completion_ring r p) /\
       (!x. nv x =
            if x = ring_0 k then &0
            else &(ideal_norm r p) zpow
                 --(dedekind_valuation (adic_completion_ring r p,k)
                     (ring_fractionate (adic_completion_ring r p)
                       {a | ring_regular (adic_completion_ring r p) a})
                     (ideal_generated (adic_completion_ring r p)
                       (IMAGE (adic_completion_ring_map r p) p))
                     x))
       ==> ?p0. p0 IN ring_carrier k /\ nv p0 = inv(&(ideal_norm r p))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] DEDEKIND_EXISTS_UNIFORMIZER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r /\ ~(a = ring_0 r)` STRIP_ASSUME_TAC
      THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(ring_0 r IN ideal_pow (r:A ring) p 2)` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `a:A`]
      DEDEKIND_ADIC_COMPLETION_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `adic_completion_ring_map (r:A ring) p a IN
        ring_carrier(adic_completion_ring r p) /\
      ~(adic_completion_ring_map (r:A ring) p a =
        ring_0(adic_completion_ring r p))`
     STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (can (term_match []
        `ring_monomorphism(r:A ring,s:B ring) h`) o concl)) THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `prime_ideal (adic_completion_ring (r:A ring) p)
        (ideal_generated (adic_completion_ring r p)
          (IMAGE (adic_completion_ring_map r p) p)) /\
      ~(ideal_generated (adic_completion_ring (r:A ring) p)
          (IMAGE (adic_completion_ring_map r p) p) =
        {ring_0(adic_completion_ring r p)}) /\
      dedekind_domain(adic_completion_ring (r:A ring) p)`
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; DVR_IMP_DEDEKIND] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      DISCH_THEN(MP_TAC o SPEC `adic_completion_ring_map (r:A ring) p a` o
        REWRITE_RULE[EXTENSION]) THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_INC_GEN; IN_SING; SUBSET; IN_SING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_fractionate (adic_completion_ring (r:A ring) p)
        {a | ring_regular (adic_completion_ring r p) a}
        (adic_completion_ring_map r p a) IN
        ring_carrier(fraction_ring(adic_completion_ring r p)) /\
      ~(ring_fractionate (adic_completion_ring (r:A ring) p)
        {a | ring_regular (adic_completion_ring r p) a}
        (adic_completion_ring_map r p a) =
        ring_0(fraction_ring(adic_completion_ring r p)))`
     STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `adic_completion_ring (r:A ring) p`
        RING_MONOMORPHISM_FRACTIONATE) THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [HBP_A; `fraction_ring(adic_completion_ring (r:A ring) p)`;
                   HBP_JP; HBP_MP; HBP_T] DEDEKIND_VALUATION_IMAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE]; ALL_TAC]
      THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) &&
       can (term_match [] `ideal_generated (s:B ring) {x}`) (lhs(concl th))
       then REWRITE_TAC[th] else NO_TAC) THEN
    ASM_SIMP_TAC[IDEAL_VALUATION_PRIME] THEN DISCH_TAC THEN
    EXISTS_TAC (mk_comb(HBP_JP, HBP_T)) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_1]) in
  let HB_SG = prove
   (`!k (nv:B->real) r. field k /\ nonarchimedean_absolute_value k nv /\ &0 < r
       ==> {x | x IN ring_carrier k /\ nv x < r} subgroup_of
           ring_additive_group k /\
           {x | x IN ring_carrier k /\ nv x <= r} subgroup_of
               ring_additive_group k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
    SUBGOAL_THEN `(nv:B->real)(ring_0 k) = &0` ASSUME_TAC THENL
     [ASM_SMT_TAC[absolute_value; RING_0]; ALL_TAC] THEN
    REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; ABSOLUTE_VALUE_NEG;
        REAL_LT_IMP_LE] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC) in
  let HB_COS = prove
   (`!k (nv:B->real) x.
       field k /\ nonarchimedean_absolute_value k nv /\
       x IN ring_carrier k /\ nv x <= &1
       ==> left_coset (ring_additive_group k) x {y | y IN ring_carrier k /\ nv
           y < &1} =
           {y | y IN ring_carrier k /\ nv y <= &1 /\ nv(ring_sub k y x) < &1}`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; RING_ADDITIVE_GROUP; EXTENSION; IN_IMAGE;
        IN_ELIM_THM] THEN
    X_GEN_TAC `y:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[]
         THEN
      SUBGOAL_THEN `ring_sub k (ring_add k x z) x = (z:B)` SUBST1_TAC THENL
       [ASM_MESON_TAC[RING_RULE `ring_sub (k:B ring) (ring_add k x z) x = z`];
           ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `z:B`] o CONJUNCT2 o
        GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      STRIP_TAC THEN EXISTS_TAC `ring_sub k y x:B` THEN
      ASM_SIMP_TAC[RING_SUB] THEN
      ASM_MESON_TAC[RING_RULE `(y:B) = ring_add k x (ring_sub k y x)`]]) in
  let HB_CLS_TAC = GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM]
      THEN
    GEN_TAC THEN EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)
        THEN
    EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[HB_COS] in
  let HB_STEP = prove
   (`!(k:B ring) nv (m:B measure_space).
     field k /\ nonarchimedean_absolute_value k nv /\
     haar_measure (ring_additive_group k) (mtopology(absolute_value_metric k
         nv)) m /\
     compact_in (mtopology(absolute_value_metric k nv)) {x | x IN ring_carrier
         k /\ nv x <= &1} /\
     FINITE {{y | y IN ring_carrier k /\ nv y <= &1 /\ nv(ring_sub k y x) < &1}
         |
             x | x IN ring_carrier k /\ nv x <= &1}
     ==> {x | x IN ring_carrier k /\ nv x < &1} IN measure_finite m /\
         measure_value m {x | x IN ring_carrier k /\ nv x <= &1} =
         &(CARD {{y | y IN ring_carrier k /\ nv y <= &1 /\ nv(ring_sub k y x) <
             &1} |
                 x | x IN ring_carrier k /\ nv x <= &1}) *
         measure_value m {x | x IN ring_carrier k /\ nv x < &1}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
    SUBGOAL_THEN
     `{left_coset (ring_additive_group k) x {y | y IN ring_carrier k /\
         (nv:B->real) y < &1} |
       x | x IN {x | x IN ring_carrier k /\ nv x <= &1}} =
      {{y | y IN ring_carrier k /\ nv y <= &1 /\ nv(ring_sub k y x) < &1} |
       x | x IN ring_carrier k /\ nv x <= &1}` ASSUME_TAC THENL
     [HB_CLS_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `open_in (mtopology(absolute_value_metric k (nv:B->real)))
                    {x | x IN ring_carrier k /\ nv x < &1}` ASSUME_TAC THENL
     [SUBGOAL_THEN `{x | x IN ring_carrier k /\ (nv:B->real) x < &1} =
                  mball (absolute_value_metric k nv) (ring_0 k,&1)` SUBST1_TAC
                      THENL
     [ALL_TAC; REWRITE_TAC[OPEN_IN_MBALL]] THEN
      ASM_SIMP_TAC[mball; ABSOLUTE_VALUE_METRIC_FIELD; RING_0; EXTENSION;
          IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
      ASM_CASES_TAC `(x:B) IN ring_carrier k` THEN
      ASM_SIMP_TAC[RING_SUB_LZERO; ABSOLUTE_VALUE_NEG]; ALL_TAC] THEN
    SUBGOAL_THEN `left_coset (ring_additive_group k) (ring_0 k)
                    {x | x IN ring_carrier k /\ (nv:B->real) x < &1} =
                  {x | x IN ring_carrier k /\ nv x < &1}` ASSUME_TAC THENL
     [REWRITE_TAC[LEFT_COSET_AS_IMAGE; RING_ADDITIVE_GROUP] THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      MESON_TAC[RING_ADD_LZERO]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_additive_group k:B group`; `m:B measure_space`;
      `{x | x IN ring_carrier k /\ (nv:B->real) x < &1}`;
      `{x | x IN ring_carrier k /\ (nv:B->real) x <= &1}`]
      MEASURE_SUBGROUP_EQ_REL_INDEX_MUL_OF_LEFT_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `nv:B->real`; `&1:real`] HB_SG) THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[haar_measure];
        SIMP_TAC[SUBSET; IN_ELIM_THM; REAL_LT_IMP_LE];
        MP_TAC(ISPECL [`ring_additive_group k:B group`;
          `mtopology(absolute_value_metric k (nv:B->real))`; `m:B
              measure_space`;
          `{x | x IN ring_carrier k /\ (nv:B->real) x < &1}`; `ring_0 k:B`]
          HAAR_MEASURE_LEFT_COSET) THEN
        ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; RING_0] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `{x | x IN ring_carrier k /\ (nv:B->real) x <= &1} IN
        measure_finite m`
     (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [haar_measure]) THEN
      REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN ASM_SIMP_TAC[]) in
  let HB_FIN = prove
   (`!G (top:A topology) h k.
          topological_group G top /\ h subgroup_of G /\ k subgroup_of G /\
          h SUBSET k /\ open_in top h /\ compact_in top k
          ==> FINITE {left_coset G x h |x| x IN k}`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    SUBGOAL_THEN `(k:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `{left_coset G x h |x| (x:A) IN k}` o CONJUNCT2 o
      GEN_REWRITE_RULE I [compact_in]) THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`G:A group`; `top:A topology`; `x:A`; `h:A->bool`]
                      OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `x:A` THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
         [ASM SET_TAC[]; ASM_SIMP_TAC[IN_LEFT_COSET_SELF]]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `v:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    UNDISCH_TAC `(k:A->bool) SUBSET UNIONS (v:(A->bool)->bool)` THEN
    REWRITE_TAC[SUBSET; IN_UNIONS] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?y:A. y IN k /\ c = left_coset G y h`
    (X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
     [UNDISCH_TAC `(v:(A->bool)->bool) SUBSET
                   {left_coset G x h |x| (x:A) IN k}` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `left_coset G (x:A) h = left_coset G y h`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G /\ (y:A) IN group_carrier G`
     STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `x:A`; `y:A`] LEFT_COSETS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DISJOINT; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    EXISTS_TAC `x:A` THEN ASM_SIMP_TAC[IN_LEFT_COSET_SELF]) in
  let HB_STEP2 = prove
   (`!(k:B ring) nv (m:B measure_space).
     field k /\ nonarchimedean_absolute_value k nv /\
     haar_measure (ring_additive_group k) (mtopology(absolute_value_metric k
         nv)) m /\
     compact_in (mtopology(absolute_value_metric k nv)) {x | x IN ring_carrier
         k /\ nv x <= &1}
     ==> FINITE {{y | y IN ring_carrier k /\ nv y <= &1 /\ nv(ring_sub k y x) <
         &1} |
                 x | x IN ring_carrier k /\ nv x <= &1} /\
         {x | x IN ring_carrier k /\ nv x < &1} IN measure_finite m /\
         measure_value m {x | x IN ring_carrier k /\ nv x <= &1} =
         &(CARD {{y | y IN ring_carrier k /\ nv y <= &1 /\ nv(ring_sub k y x) <
             &1} |
                 x | x IN ring_carrier k /\ nv x <= &1}) *
         measure_value m {x | x IN ring_carrier k /\ nv x < &1}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE {{y | y IN ring_carrier k /\ (nv:B->real) y <= &1 /\
                               nv(ring_sub k y x) < &1} |
                          x | x IN ring_carrier k /\ nv x <= &1}` ASSUME_TAC
                              THENL
     [FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
      SUBGOAL_THEN
       `{left_coset (ring_additive_group k) x {y | y IN ring_carrier k /\
           (nv:B->real) y < &1} |
         x | x IN {x | x IN ring_carrier k /\ nv x <= &1}} =
        {{y | y IN ring_carrier k /\ nv y <= &1 /\ nv(ring_sub k y x) < &1} |
         x | x IN ring_carrier k /\ nv x <= &1}` (SUBST1_TAC o SYM) THENL
       [HB_CLS_TAC; ALL_TAC] THEN
      MATCH_MP_TAC HB_FIN THEN
      EXISTS_TAC `mtopology(absolute_value_metric k (nv:B->real))` THEN
      MP_TAC(ISPECL [`k:B ring`; `nv:B->real`; `&1:real`] HB_SG) THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[haar_measure];
        SIMP_TAC[SUBSET; IN_ELIM_THM; REAL_LT_IMP_LE];
        SUBGOAL_THEN `{x | x IN ring_carrier k /\ (nv:B->real) x < &1} =
                      mball (absolute_value_metric k nv) (ring_0 k,&1)`
                          SUBST1_TAC THENL
         [ALL_TAC; REWRITE_TAC[OPEN_IN_MBALL]] THEN
        ASM_SIMP_TAC[mball; ABSOLUTE_VALUE_METRIC_FIELD; RING_0; EXTENSION;
            IN_ELIM_THM] THEN
        X_GEN_TAC `x:B` THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
        ASM_CASES_TAC `(x:B) IN ring_carrier k` THEN
        ASM_SIMP_TAC[RING_SUB_LZERO; ABSOLUTE_VALUE_NEG]];
      MP_TAC(ISPECL [`k:B ring`; `nv:B->real`; `m:B measure_space`] HB_STEP)
          THEN
      ASM_SIMP_TAC[]]) in
  let HB_AUT = prove
     (`!r:A ring a. ring_unit r a
         ==> group_automorphism (ring_additive_group r) (ring_mul r a)`,
      (* Library/ring_groups.ml *)
      ACCEPT_TAC RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM) in
  let HB_HOMEO = prove
     (`!(r:A ring) top a.
            topological_ring r top /\ ring_unit r a
            ==> homeomorphic_map (top,top) (ring_mul r a)`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
      EXISTS_TAC `ring_mul r (ring_inv r a):A->A` THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!b:A. b IN ring_carrier r ==> continuous_map (top,top) (ring_mul r b)`
      ASSUME_TAC THENL
       [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x. b,x)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `prod_topology (top:A topology) top` THEN ASM_REWRITE_TAC[]
            THEN
        REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
        ALL_TAC] THEN
      REWRITE_TAC[homeomorphic_maps] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RINV;
                   RING_MUL_LID]) in
  let HB_IMG = prove
   (`!(k:B ring) nv a s.
       field k /\ absolute_value k nv /\ a IN ring_carrier k /\ ~(a = ring_0 k)
       ==> IMAGE (ring_mul k a) {x | x IN ring_carrier k /\ nv x <= s} =
           {x | x IN ring_carrier k /\ nv x <= nv a * s}`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
    SUBGOAL_THEN `&0 < (nv:B->real) a` ASSUME_TAC THENL
     [ASM_MESON_TAC[REAL_LT_LE]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[RING_MUL; REAL_LE_LMUL_EQ];
      STRIP_TAC] THEN
    SUBGOAL_THEN `ring_unit k (a:B)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELD_UNIT]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k (a:B) IN ring_carrier k /\
                  ring_mul k a (ring_mul k (ring_inv k a) y) = y`
                      STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_LID];
         ALL_TAC] THEN
    SUBGOAL_THEN `(nv:B->real) a * nv(ring_mul k (ring_inv k a) y) = nv y`
        ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th])
         THEN
      ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul k (ring_inv k a) y:B` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(nv:B->real)(ring_mul k (ring_inv k a) y)`; `s:real`;
                   `(nv:B->real) a`] REAL_LE_LMUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[])
        in
  let HB_COMB = prove
   (`!(f:int->real) N c.
       &1 < N /\ &0 < f(&0) /\ (!i. f(i - &1) = c * f i) /\ f(&0) = N * f(-- &1)
       ==> !n. f n = N zpow n * f(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((N:real) = &0) /\ ~((f:int->real)(&0:int) = &0)`
        STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(c:real) = inv N` SUBST_ALL_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `&0:int`) THEN
      REWRITE_TAC[INT_ARITH `&0 - &1:int = -- &1`] THEN
      UNDISCH_TAC `(f:int->real)(&0:int) = N * f(-- &1)` THEN UNDISCH_TAC `~(
          (f:int->real)(&0:int) = &0)` THEN
      UNDISCH_TAC `~((N:real) = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `(f:int->real)
        (&0:int) = N * f(-- &1)`)) THEN
    SUBGOAL_THEN `!i:int. (f:int->real)(i + &1) = N * f i` ASSUME_TAC THENL
     [X_GEN_TAC `i:int` THEN FIRST_ASSUM(MP_TAC o SPEC `i + &1:int`) THEN
      REWRITE_TAC[INT_ARITH `(i + &1) - &1:int = i`] THEN
      UNDISCH_TAC `~((N:real) = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    X_GEN_TAC `n:int` THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC) (SPEC `n:int` INT_IMAGE)
        THEN
    REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM] THEN SPEC_TAC(`m:num`,`m:num`)
        THEN
    INDUCT_TAC THEN REWRITE_TAC[real_pow; REAL_MUL_LID; REAL_INV_1; INT_NEG_0]
        THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ARITH `--(x + &1):int = --x - &1`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_INV_MUL; REAL_MUL_ASSOC]) in
  let HB_QZ = prove
   (`!q j. &0 < q /\ q < &1 ==> (q zpow j < &1 <=> q zpow j <= q)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&1 < inv q` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INV_1_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!i:int. q zpow i = inv q zpow (--i)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ZPOW_INV; REAL_ZPOW_NEG; REAL_INV_INV]; ALL_TAC] THEN
    DISJ_CASES_TAC(INT_ARITH `j <= &0 \/ &1 <= j:int`) THENL
     [SUBGOAL_THEN `inv q zpow &0 <= inv q zpow (--j)` MP_TAC THENL
       [MATCH_MP_TAC REAL_ZPOW_MONO THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        UNDISCH_TAC `j <= &0:int` THEN INT_ARITH_TAC;
        ASM_REWRITE_TAC[REAL_ZPOW_0] THEN ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN `q zpow j <= q` MP_TAC THENL
       [ONCE_REWRITE_TAC[ASSUME `!i:int. q zpow i = inv q zpow (--i)`] THEN
        SUBGOAL_THEN `q = inv q zpow (-- &1)` (fun th -> GEN_REWRITE_TAC
            RAND_CONV [th]) THENL
         [REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_1; REAL_INV_INV]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_ZPOW_MONO THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        UNDISCH_TAC `&1 <= j:int` THEN INT_ARITH_TAC;
        ASM_REAL_ARITH_TAC]]) in
  let HB_LT1 = prove
   (`!(k:B ring) nv q.
       absolute_value k nv /\ &0 < q /\ q < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k) ==> ?j. nv x = q zpow j)
       ==> {x | x IN ring_carrier k /\ nv x < &1} =
           {x | x IN ring_carrier k /\ nv x <= q}`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC
        `x:B` THEN
    ASM_CASES_TAC `(x:B) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `x = ring_0 (k:B ring)` THENL
     [SUBGOAL_THEN `(nv:B->real) x = &0` SUBST1_TAC THENL
       [ASM_SMT_TAC[absolute_value]; ASM_REAL_ARITH_TAC];
      FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:int` SUBST1_TAC) THEN ASM_SIMP_TAC[HB_QZ]]) in
  let HB_CORE = prove
   (`!(k:B ring) (nv:B->real) (m:B measure_space) (p0:B) (N:real).
       field k /\ nonarchimedean_absolute_value k nv /\
       p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
       (!x. x IN ring_carrier k /\ ~(x = ring_0 k) ==> ?j. nv x = nv p0 zpow j)
           /\
       (!s. compact_in (mtopology(absolute_value_metric k nv))
                       {x | x IN ring_carrier k /\ nv x <= s}) /\
       inv(nv p0) = N /\
       &(CARD {{y | y IN ring_carrier k /\ nv y <= &1 /\ nv(ring_sub k y x) <
           &1} |
               x | x IN ring_carrier k /\ nv x <= &1}) = N /\
       haar_measure (ring_additive_group k) (mtopology(absolute_value_metric k
           nv)) m /\
       second_countable (mtopology(absolute_value_metric k nv)) /\
       topological_ring k (mtopology(absolute_value_metric k nv))
       ==> !n. measure_value m {x | x IN ring_carrier k /\ nv x <= N zpow n} =
               N zpow n * measure_value m {x | x IN ring_carrier k /\ nv x <=
                   &1}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `absolute_value (k:B ring) (nv:B->real)` ASSUME_TAC THENL
     [ASM_SMT_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]; ALL_TAC] THEN
    SUBGOAL_THEN `~((p0:B) = ring_0 (k:B ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `&0 < (nv:B->real) p0` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_LT_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 < (N:real)` ASSUME_TAC THENL
     [UNDISCH_TAC `inv((nv:B->real) p0) = N` THEN DISCH_THEN(SUBST1_TAC o SYM)
         THEN
      MATCH_MP_TAC REAL_INV_1_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!s. {x | x IN ring_carrier (k:B ring) /\ (nv:B->real) x <= s}
        IN
                      measure_finite (m:B measure_space)` ASSUME_TAC THENL
     [GEN_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [haar_measure]) THEN
      REWRITE_TAC[radon_measure] THEN STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `open_in (mtopology(absolute_value_metric (k:B ring)
        (nv:B->real)))
                    {x | x IN ring_carrier k /\ nv x <= &1}` ASSUME_TAC THENL
     [SUBGOAL_THEN `{x | x IN ring_carrier (k:B ring) /\ (nv:B->real) x <= &1} =
                    mcball (absolute_value_metric k nv) (ring_0 k,&1)`
                        SUBST1_TAC THENL
       [ASM_SIMP_TAC[mcball; ABSOLUTE_VALUE_METRIC_FIELD; RING_0; EXTENSION;
           IN_ELIM_THM] THEN
        X_GEN_TAC `x:B` THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
        ASM_CASES_TAC `(x:B) IN ring_carrier k` THEN
        ASM_SIMP_TAC[RING_SUB_LZERO; ABSOLUTE_VALUE_NEG];
        ASM_SIMP_TAC[OPEN_IN_NONARCHIMEDEAN_MCBALL_FIELD; REAL_LT_01]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\i:int. measure_value (m:B measure_space)
                 {x | x IN ring_carrier (k:B ring) /\ (nv:B->real) x <= N zpow
                     i}`;
      `N:real`;
      `haar_modulus (ring_additive_group (k:B ring))
         (mtopology(absolute_value_metric k (nv:B->real))) (ring_mul k (p0:B))`]
     HB_COMB) THEN
    BETA_TAC THEN REWRITE_TAC[REAL_ZPOW_0] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ ~(x = &0) ==> &0 < x`) THEN
        REWRITE_TAC[MEASURE_VALUE_POS] THEN
        MP_TAC(ISPECL [`ring_additive_group (k:B ring)`;
                       `mtopology(absolute_value_metric (k:B ring)
                           (nv:B->real))`;
                       `m:B measure_space`;
                       `{x | x IN ring_carrier (k:B ring) /\ (nv:B->real) x <=
                           &1}`]
          HAAR_MEASURE_OPEN_POS) THEN
        ASM_REWRITE_TAC[measure_null] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `ring_0 (k:B ring)`
            THEN
        ASM_SIMP_TAC[IN_ELIM_THM; RING_0; ABSOLUTE_VALUE_0; REAL_POS];
        X_GEN_TAC `i:int` THEN
        SUBGOAL_THEN `(nv:B->real) p0 * N zpow i = N zpow (i - &1)` ASSUME_TAC
            THENL
         [SUBGOAL_THEN `~(N = &0) /\ (nv:B->real) p0 = inv N` STRIP_ASSUME_TAC
             THENL
           [UNDISCH_TAC `inv((nv:B->real) p0) = N` THEN DISCH_THEN(SUBST1_TAC o
               SYM) THEN
            REWRITE_TAC[REAL_INV_INV; REAL_INV_EQ_0] THEN ASM_REAL_ARITH_TAC;
            ASM_SIMP_TAC[REAL_ZPOW_SUB; REAL_ZPOW_1; real_div; REAL_MUL_SYM]];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`ring_additive_group (k:B ring)`;
                       `mtopology(absolute_value_metric (k:B ring)
                           (nv:B->real))`;
                       `m:B measure_space`; `ring_mul (k:B ring) (p0:B)`]
                           HAAR_MODULUS) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [MATCH_MP_TAC HB_AUT; MATCH_MP_TAC HB_HOMEO] THEN
          ASM_SIMP_TAC[FIELD_UNIT];
          ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC
          `{x | x IN ring_carrier (k:B ring) /\ (nv:B->real) x <= N zpow i}` o
              CONJUNCT2) THEN
        ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS; HB_IMG];
        MP_TAC(ISPECL [`k:B ring`; `nv:B->real`; `m:B measure_space`] HB_STEP2)
            THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
        AP_TERM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_1] THEN
        SUBGOAL_THEN `inv N = (nv:B->real) p0` SUBST1_TAC THENL
         [UNDISCH_TAC `inv((nv:B->real) p0) = N` THEN DISCH_THEN(SUBST1_TAC o
             SYM) THEN
          REWRITE_TAC[REAL_INV_INV];
          MATCH_MP_TAC HB_LT1 THEN ASM_REWRITE_TAC[]]];
      DISCH_THEN ACCEPT_TAC]) in
  let HB_AC = REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY
      REFL_TAC in
  prove
 (`!(K:A ring) p k nv p0 m.
     number_field K /\
     prime_ideal
     (ring_of_integers K) p /\ ~(p = {ring_0 (ring_of_integers K)})
       /\
            k = fraction_ring(adic_completion_ring (ring_of_integers K) p) /\
                   (!x. nv x =
          if x = ring_0 k then &0
          else
                       &(ideal_norm (ring_of_integers K) p) zpow
                           --(dedekind_valuation (adic_completion_ring
                               (ring_of_integers K)
                 p,k)
                                        (ring_fractionate (adic_completion_ring
                                        (ring_of_integers K)
                                        p)
                     {a |
                                        ring_regular (adic_completion_ring
                                        (ring_of_integers
                                        K) p) a})
                                        (ideal_generated (adic_completion_ring
                                        (ring_of_integers K)
                                        p)
                     (IMAGE
                                        (adic_completion_ring_map
                                        (ring_of_integers K) p)
                                        p))
                   x)) /\
     p0
                                        IN ring_carrier k /\ nv p0 = inv(&
                                        (ideal_norm (ring_of_integers K) p))
                                        /\
     haar_measure
                                        (ring_additive_group k)
                                        (adic_completion_field_topology
                                        (ring_of_integers K) p) m /\
                                        measure_value m {x | x IN ring_carrier
                                        k /\ nv x <= &1} =
     &(ideal_norm
                                        (ring_of_integers K) p) rpow
                                        (--real_of_int(additive_character_level
                                        (k,nv,p0)
                                        (standard_local_character K p)) / &2)
                                        ==> measure_value m {x | x IN
                                        ring_carrier k /\ nv x <= &1} *
                                        measure_value m
           {x | x IN
                                        ring_carrier k /\
                nv x
                                        <= &(ideal_norm (ring_of_integers K) p)
                                        zpow
                                        additive_character_level (k,nv,p0)
                                        (standard_local_character K p)} =
                                               &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_of_integers (K:A ring)`; `p:A->bool`;
    `k:((num->A->bool)#(num->A->bool)->bool) ring`; `nv:((num->A->bool)#
        (num->A->bool)->bool)->real`; `p0:((num->A->bool)#
            (num->A->bool)->bool)`] SD2_ENV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN ASSUME_TAC th)] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> let c = concl th in
    (is_eq c && is_var(lhs c)) ||
    (is_forall c && let b = snd(dest_forall c) in is_eq b && is_cond(rhs b)))))
        THEN
  SUBGOAL_THEN `&1 < (&(ideal_norm (ring_of_integers (K:A ring)) p):real)`
      ASSUME_TAC
  THENL
   [UNDISCH_TAC `inv((nv:((num->A->bool)#(num->A->bool)->bool)->real) p0) =
                 (&(ideal_norm (ring_of_integers (K:A ring)) p):real)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_INV_1_LT THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:((num->A->bool)#(num->A->bool)->bool) ring`; `nv:(
      (num->A->bool)#(num->A->bool)->bool)->real`; `p0:((num->A->bool)#
          (num->A->bool)->bool)`;
    `adic_completion_field_topology (ring_of_integers (K:A ring)) p`;
    `m:((num->A->bool)#(num->A->bool)->bool) measure_space`;
        `standard_local_character (K:A ring) p`;
    `additive_character_level (k:((num->A->bool)#(num->A->bool)->bool) ring,nv:
        ((num->A->bool)#(num->A->bool)->bool)->real,p0:((num->A->bool)#
            (num->A->bool)->bool))
       (standard_local_character (K:A ring) p)`] SD2_KEY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SD2_ARITH THEN ASM_REWRITE_TAC[]),
  prove
 (`!(K:A ring) p k nv p0 m f y.
     number_field K /\
     prime_ideal
     (ring_of_integers K) p /\ ~(p = {ring_0 (ring_of_integers K)})
       /\
            k = fraction_ring(adic_completion_ring (ring_of_integers K) p) /\
                   (!x. nv x =
          if x = ring_0 k then &0
          else
                       &(ideal_norm (ring_of_integers K) p) zpow
                           --(dedekind_valuation (adic_completion_ring
                               (ring_of_integers K)
                 p,k)
                                        (ring_fractionate (adic_completion_ring
                                        (ring_of_integers K)
                                        p)
                     {a |
                                        ring_regular (adic_completion_ring
                                        (ring_of_integers
                                        K) p) a})
                                        (ideal_generated (adic_completion_ring
                                        (ring_of_integers K)
                                        p)
                     (IMAGE
                                        (adic_completion_ring_map
                                        (ring_of_integers K) p)
                                        p))
                   x)) /\
     p0
                                        IN ring_carrier k /\ nv p0 = inv(&
                                        (ideal_norm (ring_of_integers K) p))
                                        /\
     haar_measure
                                        (ring_additive_group k)
                                        (adic_completion_field_topology
                                        (ring_of_integers K) p) m /\
                                        measure_value m {x | x IN ring_carrier
                                        k /\ nv x <= &1} =
     &(ideal_norm
                                        (ring_of_integers K) p) rpow
                                        (--real_of_int(additive_character_level
                                        (k,nv,p0)
                                        (standard_local_character K p)) / &2)
                                        /\
     schwartz_bruhat
                                        (adic_completion_field_topology
                                        (ring_of_integers K) p) f
       /\
                                        y IN ring_carrier k
     ==>
                                        tate_fourier k
                                        (standard_local_character K p) m
                                        (tate_fourier k
                                        (standard_local_character K p) m f) y
                                            =
         f(ring_neg k y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_of_integers (K:A ring)`; `p:A->bool`;
    `k:((num->A->bool)#(num->A->bool)->bool) ring`; `nv:((num->A->bool)#
        (num->A->bool)->bool)->real`; `p0:((num->A->bool)#
            (num->A->bool)->bool)`] SD2_ENV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN ASSUME_TAC th)] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> let c = concl th in
    (is_eq c && is_var(lhs c)) ||
    (is_forall c && let b = snd(dest_forall c) in is_eq b && is_cond(rhs b)))))
        THEN
  SUBGOAL_THEN `&1 < (&(ideal_norm (ring_of_integers (K:A ring)) p):real)`
      ASSUME_TAC
  THENL
   [UNDISCH_TAC `inv((nv:((num->A->bool)#(num->A->bool)->bool)->real) p0) =
                 (&(ideal_norm (ring_of_integers (K:A ring)) p):real)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_INV_1_LT THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:((num->A->bool)#(num->A->bool)->bool) ring`; `nv:(
      (num->A->bool)#(num->A->bool)->bool)->real`; `p0:((num->A->bool)#
          (num->A->bool)->bool)`;
    `adic_completion_field_topology (ring_of_integers (K:A ring)) p`;
    `m:((num->A->bool)#(num->A->bool)->bool) measure_space`;
        `standard_local_character (K:A ring) p`;
    `additive_character_level (k:((num->A->bool)#(num->A->bool)->bool) ring,nv:
        ((num->A->bool)#(num->A->bool)->bool)->real,p0:((num->A->bool)#
            (num->A->bool)->bool))
       (standard_local_character (K:A ring) p)`; `f:((num->A->bool)#
           (num->A->bool)->bool)->complex`; `y:((num->A->bool)#
               (num->A->bool)->bool)`]
    TATE_FOURIER_FOURIER_SCHWARTZ_BRUHAT_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SD2_ARITH; COMPLEX_MUL_LID]),
  prove
 (`!(K:A ring) p k nv m n.
     number_field K /\
     prime_ideal (ring_of_integers K) p /\ ~(p = {ring_0 (ring_of_integers K)})
       /\
     k = fraction_ring(adic_completion_ring (ring_of_integers K) p) /\
     (!x. nv x =
          if x = ring_0 k then &0
          else &(ideal_norm (ring_of_integers K) p) zpow
               --(dedekind_valuation (adic_completion_ring (ring_of_integers K)
                 p,k)
                   (ring_fractionate (adic_completion_ring (ring_of_integers K)
                     p)
                     {a | ring_regular (adic_completion_ring (ring_of_integers
                       K) p) a})
                   (ideal_generated (adic_completion_ring (ring_of_integers K)
                     p)
                     (IMAGE (adic_completion_ring_map (ring_of_integers K) p)
                       p))
                   x)) /\
     haar_measure (ring_additive_group k)
       (adic_completion_field_topology (ring_of_integers K) p) m
     ==> measure_value m
           {x | x IN ring_carrier k /\
                nv x <= &(ideal_norm (ring_of_integers K) p) zpow n} =
         &(ideal_norm (ring_of_integers K) p) zpow n *
         measure_value m {x | x IN ring_carrier k /\ nv x <= &1}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain (ring_of_integers (K:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(SPECL [`ring_of_integers (K:A ring)`; `p:A->bool`;
                `k:((num->A->bool)#(num->A->bool)->bool) ring`;
                `nv:((num->A->bool)#(num->A->bool)->bool)->real`] HB_UNIF) THEN
  ANTS_TAC THENL [HB_AC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`K:A ring`; `ring_of_integers (K:A ring)`; `p:A->bool`;
                `k:((num->A->bool)#(num->A->bool)->bool) ring`;
                `nv:((num->A->bool)#(num->A->bool)->bool)->real`;
                `p0:(num->A->bool)#(num->A->bool)->bool`] SD2_ENV) THEN
  ANTS_TAC THENL [HB_AC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `second_countable (adic_completion_field_topology (ring_of_integers (K:A
       ring)) p) /\
    topological_ring (k:((num->A->bool)#(num->A->bool)->bool) ring)
      (adic_completion_field_topology (ring_of_integers K) p)` MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SECOND_COUNTABLE_ADIC_COMPLETION_FIELD_TOPOLOGY THEN
      HB_AC THEN MATCH_MP_TAC COUNTABLE_RING_OF_INTEGERS THEN FIRST_ASSUM
          ACCEPT_TAC;
      MP_TAC(SPECL [`ring_of_integers (K:A ring)`; `p:A->bool`]
        ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
      ANTS_TAC THENL [HB_AC; ALL_TAC] THEN
      UNDISCH_TAC `(k:((num->A->bool)#(num->A->bool)->bool) ring) =
                   fraction_ring(adic_completion_ring (ring_of_integers (K:A
                       ring)) p)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  UNDISCH_TAC
   `haar_measure (ring_additive_group (k:((num->A->bool)#(num->A->bool)->bool)
       ring))
      (adic_completion_field_topology (ring_of_integers (K:A ring)) p)
      (m:((num->A->bool)#(num->A->bool)->bool) measure_space)` THEN
  SUBGOAL_THEN
   `adic_completion_field_topology (ring_of_integers (K:A ring)) p =
    mtopology(absolute_value_metric (k:((num->A->bool)#(num->A->bool)->bool)
        ring)
      (nv:((num->A->bool)#(num->A->bool)->bool)->real))`
   (fun th -> REWRITE_TAC[th]) THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:((num->A->bool)#(num->A->bool)->bool) ring`;
                 `nv:((num->A->bool)#(num->A->bool)->bool)->real`;
                 `m:((num->A->bool)#(num->A->bool)->bool) measure_space`;
                 `p0:(num->A->bool)#(num->A->bool)->bool`;
                 `(&(ideal_norm (ring_of_integers (K:A ring)) p):real)`]
                     HB_CORE) THEN
  ANTS_TAC THENL
   [HB_AC THEN REWRITE_TAC[REAL_OF_NUM_EQ] THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ACCEPT_TAC o SPEC `n:int`)]);;
