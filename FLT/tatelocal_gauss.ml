(* ========================================================================= *)
(* Local Gauss integrals on the completion K_p of a number field K at a      *)
(* prime p (k = fraction_ring of the adic completion, nv = N(p)^-v, m a Haar *)
(* measure on the additive group): the balls and the inverse standard        *)
(* character over Q_p, with the K_p environment as a top-level helper.       *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "FLT/tatelocal_fourier.ml";;
needs "FLT/tatelocal_conductor.ml";;
needs "FLT/tatelocal_selfdual.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/tatelocal_zetaone.ml";;
needs "FLT/measureconv.ml";;

(* H1: a helper for L1 below: the K_p environment of a prime p of a number   *)
(* field K (field, nonarchimedean nv, 0 < nv p0 < 1, value group, the        *)
(* topology as the metric topology of nv, compact balls, the standard        *)
(* character facts, inv(nv p0) = N(p)). H1 is the local SD2_ENV of           *)
(* tatelocal_selfdual.ml without the CARD conjunct.                          *)

let ADIC_COMPLETION_FIELD_STANDARD_ENV =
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
      EXISTS_TAC `(nv:A->real) p0 pow n * inv(nv p0) pow n` THEN CONJ_TAC
          THENL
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
    prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)})
        /\
    y IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers k)
      p))
    ==> (ring_0(infinite_adele_ring k),
         RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0(ring_of_integers k)})}
          (\P. if P = p then y
               else ring_0(fraction_ring(adic_completion_ring
                   (ring_of_integers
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
        REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN STRIP_TAC
            THEN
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
  prove
   (`!(K:A ring) r p (k:((num->A->bool)#(num->A->bool)->bool) ring) (nv:(
       (num->A->bool)#(num->A->bool)->bool)->real) p0.
     number_field K /\ r = ring_of_integers K /\ prime_ideal r p /\
     ~(p = {ring_0 r}) /\ k = fraction_ring(adic_completion_ring r p) /\
     (!x. nv x = if x = ring_0 k then &0 else (&(ideal_norm (r:A ring)
         p):real)
         zpow --(dedekind_valuation (adic_completion_ring (r:A ring)
             (p:A->bool),k:((num->A->bool)#(num->A->bool)->bool) ring)
                 (ring_fractionate (adic_completion_ring (r:A ring)
                     (p:A->bool)) {a | ring_regular (adic_completion_ring r p)
                         a}) (ideal_generated (adic_completion_ring (r:A ring)
                             (p:A->bool)) (IMAGE (adic_completion_ring_map r
                                 p)
                                 p)) x)) /\
     p0 IN ring_carrier k /\ nv p0 = inv((&(ideal_norm (r:A ring) p):real))
     ==> field k /\ nonarchimedean_absolute_value k nv /\ &0 < nv p0 /\
         nv p0 < &1 /\
         (!x. x IN ring_carrier k /\ ~(x = ring_0 k) ==> ?j. nv x = nv p0 zpow
             j) /\
         adic_completion_field_topology r p = mtopology(absolute_value_metric
             k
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
             (additive_character_level (k,nv,p0) (standard_local_character
                 (K:A
                 ring) p) + &1) /\
              ~(standard_local_character (K:A ring) p x = Cx(&1))) /\
         inv(nv p0) = (&(ideal_norm (r:A ring) p):real)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain (r:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(SPECL [`K:A ring`; `r:A ring`; `p:A->bool`; `k:((num->A->bool)#
        (num->A->bool)->bool) ring`;
                  `nv:((num->A->bool)#(num->A->bool)->bool)->real`] SD2_QP1)
                      THEN
    ANTS_TAC THENL [SD2_AC; STRIP_TAC] THEN
  MP_TAC(SPECL [`r:A ring`; `p:A->bool`; `k:((num->A->bool)#
      (num->A->bool)->bool) ring`; `ring_fractionate (adic_completion_ring
          (r:A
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
                             (p:A->bool)) (IMAGE (adic_completion_ring_map r
                                 p)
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
                              (num->A->bool)#(num->A->bool)->bool)->real`;
                                  `nv:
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
                             (p:A->bool)) (IMAGE (adic_completion_ring_map r
                                 p)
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
                       {x | x IN ring_carrier k /\ nv x <= s}` ASSUME_TAC
                           THENL
     [MATCH_MP_TAC SD2_S3 THEN EXISTS_TAC `p0:((num->A->bool)#
         (num->A->bool)->bool)` THEN SD2_AC;
      ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
       is_var(lhs(concl th)) && mem (fst(dest_var(lhs(concl th)))) ["k";
           "r"]))) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> let c = concl th in
       is_forall c && (let b = snd(dest_forall c) in is_eq b && is_cond(rhs
           b))))) THEN
  SUBGOAL_THEN `!x z. x IN ring_carrier (fraction_ring (adic_completion_ring
      (ring_of_integers (K:A ring)) p)) /\ z IN ring_carrier (fraction_ring
          (adic_completion_ring (ring_of_integers (K:A ring)) p))
                  ==> standard_local_character (K:A ring) p (ring_add
                      (fraction_ring (adic_completion_ring (ring_of_integers
                          (K:A ring)) p)) x z) = standard_local_character (K:A
                              ring) p x * standard_local_character (K:A ring)
                                  p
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
          (num->A->bool)#(num->A->bool)->bool)`; `standard_local_character
              (K:A
              ring) p`]
       ADDITIVE_CHARACTER_LEVEL_TRIVIAL_AND_NONTRIVIAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXISTS_TAC `&0:int` THEN ASM_REWRITE_TAC[REAL_ZPOW_0];
        ASM_SIMP_TAC[STANDARD_LOCAL_CHARACTER_NE_ONE]];
      DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[REAL_INV_INV]);;
