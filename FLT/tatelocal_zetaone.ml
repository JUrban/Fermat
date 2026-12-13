(* ========================================================================= *)
(* The modulus of a nonzero x in the completion K_p of a number field K at a *)
(* finite prime p (the factor by which multiplication by x scales any Haar   *)
(* measure of the additive group) is the normalized absolute value of x; the *)
(* local zeta integral of an integrable f at the trivial character and s = 1 *)
(* is the integral of f (for every Haar measure of the additive group of     *)
(* K_p).                                                                     *)
(* ========================================================================= *)

needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Library/ring_groups.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "Algebra/completion.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "Multivariate/complex_ring.ml";;
needs "ANT/infinite_places.ml";;
needs "Library/rational_field.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_decomposition.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/valuation_residue.ml";;
needs "FLT/tatelocal_fourier.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/tatelocal_selfdual.ml";;

(* The modulus of the completion K_p is the normalized absolute value.       *)

let TATE_MODULUS_ADIC_COMPLETION_EQ_NORM =
  let ADT289 = ISPECL [`ring_of_integers (K:A ring)`; `p:A->bool`]
    adic_completion_field_topology in
  let KK289 = rand(rator(rand(rhs(concl ADT289)))) and F2289 =
      rand(rand(rhs(concl ADT289))) in
  let JP289 = `ring_fractionate (adic_completion_ring (ring_of_integers (K:A
      ring)) p)
                 {a | ring_regular (adic_completion_ring (ring_of_integers K) p)
                     a}`
  and MP289 = `ideal_generated (adic_completion_ring (ring_of_integers (K:A
      ring)) p)
                 (IMAGE (adic_completion_ring_map (ring_of_integers K) p) p)` in
  let NV290 = `nv:((num->A->bool)#(num->A->bool)->bool)->real` in
  (* Copy of the local lemma HB_AUT of FLT/tatelocal_selfdual.ml. *)
  let HB_AUT289 = prove
     (`!r:A ring a. ring_unit r a
         ==> group_automorphism (ring_additive_group r) (ring_mul r a)`,
      (* Library/ring_groups.ml *)
      ACCEPT_TAC RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM) in
  (* Copy of the local lemma HB_HOMEO of FLT/tatelocal_selfdual.ml. *)
  let HB_HOMEO289 = prove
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
  (* Copy of the local lemma SD2_BALL of FLT/tatelocal_selfdual.ml. *)
  let SD2_BALL290 = prove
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
  (* Copy of the local lemma HB_IMG of FLT/tatelocal_selfdual.ml. *)
  let HB_IMG290 = prove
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
  let M289SUB = (fun (asl,w) -> let t = rand w in
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) && rhs(concl
        th) = t)) (asl,w)) in
  let M289FIN = FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN M289SUB THEN ASM_SIMP_TAC[] in
  prove
   (`!(K:A ring) p (k:((num->A->bool)#(num->A->bool)->bool) ring) nv m x.
       number_field K /\ prime_ideal (ring_of_integers K) p /\
       ~(p = {ring_0 (ring_of_integers K)}) /\
       k = fraction_ring(adic_completion_ring (ring_of_integers K) p) /\
       (!x. nv x =
            if x = ring_0 k then &0
            else &(ideal_norm (ring_of_integers K) p) zpow
                 --(dedekind_valuation (adic_completion_ring (ring_of_integers
                     K) p,k)
                     (ring_fractionate (adic_completion_ring (ring_of_integers
                         K) p)
                       {a | ring_regular (adic_completion_ring (ring_of_integers
                           K) p) a})
                     (ideal_generated (adic_completion_ring (ring_of_integers K)
                         p)
                       (IMAGE (adic_completion_ring_map (ring_of_integers K) p)
                           p))
                     x)) /\
       haar_measure (ring_additive_group k)
         (adic_completion_field_topology (ring_of_integers K) p) m /\
       x IN ring_carrier k
       ==> tate_modulus k (adic_completion_field_topology (ring_of_integers K)
           p) x =
           nv x`,
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tate_modulus] THEN
    COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `dedekind_domain (ring_of_integers (K:A ring))` ASSUME_TAC
        THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC]) THEN
    (SUBGOAL_THEN `FINITE(ring_carrier(quotient_ring (ring_of_integers (K:A
        ring)) p))`
     ASSUME_TAC THENL
     [UNDISCH_TAC `~(p = {ring_0(ring_of_integers (K:A ring))})` THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
      ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS];
      ALL_TAC]) THEN
    (SUBGOAL_THEN `&1 < (&(ideal_norm (ring_of_integers (K:A ring)) p):real)`
        ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN MATCH_MP_TAC IDEAL_NORM_GT_1 THEN
      UNDISCH_TAC `prime_ideal (ring_of_integers (K:A ring)) p` THEN
      SIMP_TAC[prime_ideal; proper_ideal; PSUBSET] THEN
      DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]) THEN
    (FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_var(lhs(concl th)) &&
      fst(dest_var(lhs(concl th))) = "k"))) THEN
    (MP_TAC(ISPECL [`ring_of_integers (K:A ring)`; `p:A->bool`; KK289; JP289;
        MP289;
       `&2:real`; F2289] DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    REWRITE_TAC[GSYM ADT289] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV; STRIP_TAC]) THEN
    (MP_TAC(ISPECL [`ring_of_integers (K:A ring)`; `p:A->bool`; KK289; JP289;
        MP289;
       `&(ideal_norm (ring_of_integers (K:A ring)) p):real`;
       `nv:((num->A->bool)#(num->A->bool)->bool)->real`]
       DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
    (SUBGOAL_THEN `field(fraction_ring(adic_completion_ring (ring_of_integers
        (K:A ring)) p))`
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers (K:A ring)`; `p:A->bool`]
         DEDEKIND_ADIC_COMPLETION) THEN
      ASM_SIMP_TAC[FRACTION_FIELD; DVR_IMP_DEDEKIND;
          DEDEKIND_IMP_INTEGRAL_DOMAIN];
      ALL_TAC]) THEN
    (SUBGOAL_THEN `topological_ring (fraction_ring(adic_completion_ring
        (ring_of_integers (K:A ring)) p))
                   (adic_completion_field_topology (ring_of_integers K) p)`
                       ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers (K:A ring)`; `p:A->bool`]
         ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
        (list_mk_comb(`absolute_value:((num->A->bool)#(num->A->bool)->bool)
            ring->(((num->A->bool)#(num->A->bool)->bool)->real)->bool`, [KK289;
                NV290])) ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
         NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE); ALL_TAC]) THEN
    (MATCH_MP_TAC HAAR_MODULUS_UNIQUE THEN
    EXISTS_TAC `m:((num->A->bool)#(num->A->bool)->bool) measure_space` THEN
    EXISTS_TAC `IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers
        (K:A ring)) p)
                 {a | ring_regular (adic_completion_ring (ring_of_integers K) p)
                     a})
                (ring_carrier(adic_completion_ring (ring_of_integers K) p))`
                    THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC) THENL
    [(MATCH_MP_TAC SECOND_COUNTABLE_ADIC_COMPLETION_FIELD_TOPOLOGY THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COUNTABLE_RING_OF_INTEGERS THEN
    ASM_REWRITE_TAC[]);
     (REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HB_AUT289 THEN
         ASM_SIMP_TAC[FIELD_UNIT]);
     (REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HB_HOMEO289 THEN
         ASM_SIMP_TAC[FIELD_UNIT]);
     (FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    (fun (asl,w) -> let t = rand w in
       FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
           rhs(concl th) = t)) (asl,w)) THEN
    ASM_SIMP_TAC[]);
     ((fun (asl,w) -> let u = rand(lhs(dest_neg w)) in
     MP_TAC(ISPECL [`ring_additive_group(fraction_ring(adic_completion_ring
         (ring_of_integers (K:A ring)) p))`;
       `adic_completion_field_topology (ring_of_integers (K:A ring)) p`;
       `m:((num->A->bool)#(num->A->bool)->bool) measure_space`; u]
           HAAR_MEASURE_OPEN_POS) (asl,w)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [M289SUB THEN ASM_REWRITE_TAC[];
        (fun (asl,w) -> let t = lhs(dest_neg w) in
          FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
              rhs(concl th) = t)) (asl,w)) THEN
        REWRITE_TAC[IMAGE_EQ_EMPTY] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
        EXISTS_TAC `ring_0(adic_completion_ring (ring_of_integers (K:A ring))
            p)` THEN
        REWRITE_TAC[RING_0]];
      REWRITE_TAC[measure_null] THEN MATCH_MP_TAC(TAUT `a ==> ~(a /\ b) ==> ~b`)
          THEN M289FIN]);
     ((FIRST_ASSUM(fun th -> if is_eq(concl th) && is_comb(rhs(concl th)) &&
       name_of(fst(strip_comb(rhs(concl th)))) = "mcball" &&
       can (find_term ((=) `&2:real`)) (rhs(concl th)) then REWRITE_TAC[SYM th]
           else NO_TAC) THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) && is_comb(rhs(concl th)) &&
       name_of(fst(strip_comb(rhs(concl th)))) = "mcball" &&
       can (find_term ((=) NV290)) (rhs(concl th)) then REWRITE_TAC[th] else
           NO_TAC)) THEN
      (MP_TAC(ISPECL [KK289; NV290] SD2_BALL290) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC
        o SYM)] THEN
    REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL [KK289; NV290; `x:(num->A->bool)#(num->A->bool)->bool`;
        `&1:real`] HB_IMG290) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[REAL_MUL_RID]) THEN
      ((fun (asl,w) ->
      let th3 = snd(find (fun (_,th) -> is_forall(concl th) &&
         (let b = snd(dest_forall(concl th)) in is_eq b && rator(lhs b) =
             NV290)) asl) in
      let th = REWRITE_RULE [ASSUME `~(x = ring_0
          (fraction_ring(adic_completion_ring (ring_of_integers (K:A ring))
              p)))`]
         (SPEC `x:(num->A->bool)#(num->A->bool)->bool` th3) in
      SUBST1_TAC th (asl,w))) THEN
      (MATCH_MP_TAC HAAR_MEASURE_ADIC_VALUATION_BALL_ZPOW THEN
          ASM_REWRITE_TAC[]))]);;
