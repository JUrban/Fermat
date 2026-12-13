(* ========================================================================= *)
(* Norm ranges under the norm map of completions. For number fields k and l, *)
(* h : k -> l, a nonzero prime p of k and a prime P of l over p, with        *)
(* ramification index e and residue degree f, and N the norm from l_P to     *)
(* k_p:                                                                      *)
(*                                                                           *)
(* ADIC_COMPLETION_NORM_RANGE_UNRAMIFIED: if e = 1, a unit x of k_p is the   *)
(* norm of a unit of l_P iff the valuation of x is a multiple of f.          *)
(* ========================================================================= *)

needs "FLT/tatelocal_conductor.ml";;
needs "FLT/higher_unit_norms.ml";;
needs "FLT/higher_unit_norms.ml";;

let ADIC_COMPLETION_NORM_RANGE_UNRAMIFIED =
  (* Local lemma: units of valuation 0 lie in U^(0). *)
  let nc_hu0 = prove
   (`!r:A ring P y.
       dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
       ring_unit (fraction_ring(adic_completion_ring r P)) y /\
       dedekind_valuation
         (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
         (ring_fractionate (adic_completion_ring r P)
           {a | ring_regular (adic_completion_ring r P) a})
         (ideal_generated (adic_completion_ring r P)
           (IMAGE (adic_completion_ring_map r P) P)) y = &0
       ==> y IN higher_units_at r P 0`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[hu_val] THEN
    ASM_CASES_TAC
     `y = ring_1(fraction_ring(adic_completion_ring (r:A ring) P))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (r:A ring) P`;
      `fraction_ring(adic_completion_ring (r:A ring) P)`;
      `ring_fractionate (adic_completion_ring (r:A ring) P)
         {a | ring_regular (adic_completion_ring r P) a}`;
      `ideal_generated (adic_completion_ring (r:A ring) P)
         (IMAGE (adic_completion_ring_map r P) P)`;
      `y:(num->A->bool)#(num->A->bool)->bool`;
      `ring_neg (fraction_ring(adic_completion_ring (r:A ring) P))
         (ring_1 (fraction_ring(adic_completion_ring r P)))`]
     DEDEKIND_VALUATION_ADD) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_NEG; RING_1; GSYM ring_sub;
      RING_SUB_EQ_0; DEDEKIND_VALUATION_NEG; DEDEKIND_VALUATION_1] THEN
    REWRITE_TAC[INT_ARITH `min (&0:int) (&0) = &0`]) in
  prove
   (`!k:A ring l:B ring h p P x.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
     ramification_index (ring_of_integers k,ring_of_integers l) h P = 1 /\
     ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) p)) x
     ==> ((?y. ring_unit (fraction_ring(adic_completion_ring
                                         (ring_of_integers l) P)) y /\
               algebra_norm
                (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                 fraction_ring(adic_completion_ring (ring_of_integers l) P))
                (adic_completion_field_hom
                  (ring_of_integers k,ring_of_integers l) h p P) y = x) <=>
          (?n. dedekind_valuation
                (adic_completion_ring (ring_of_integers k) p,
                 fraction_ring(adic_completion_ring (ring_of_integers k) p))
                (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
                  {a | ring_regular
                        (adic_completion_ring (ring_of_integers k) p) a})
                (ideal_generated (adic_completion_ring (ring_of_integers k) p)
                  (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p))
                x =
               &(residue_degree (ring_of_integers k,ring_of_integers l) h P) *
               n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers (k:A ring)) /\
      ~(p = {ring_0(ring_of_integers k)}) /\
      dedekind_domain(ring_of_integers (l:B ring)) /\
      ~(P = {ring_0(ring_of_integers l)})` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
    ABBREV_TAC `Kp = fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) p)` THEN
    ABBREV_TAC `LP = fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) P)` THEN
    ABBREV_TAC `hw = adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) h p P` THEN
    ABBREV_TAC `vp = dedekind_valuation
      (adic_completion_ring (ring_of_integers (k:A ring)) p,Kp)
      (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
        {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a})
      (ideal_generated (adic_completion_ring (ring_of_integers k) p)
        (IMAGE (adic_completion_ring_map (ring_of_integers k) p) p))` THEN
    ABBREV_TAC `vw = dedekind_valuation
      (adic_completion_ring (ring_of_integers (l:B ring)) P,LP)
      (ring_fractionate (adic_completion_ring (ring_of_integers l) P)
        {a | ring_regular (adic_completion_ring (ring_of_integers l) P) a})
      (ideal_generated (adic_completion_ring (ring_of_integers l) P)
        (IMAGE (adic_completion_ring_map (ring_of_integers l) P) P))` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`;
      `Kp:((num->A->bool)#(num->A->bool)->bool)ring`;
      `LP:((num->B->bool)#(num->B->bool)->bool)ring`;
      `hw:((num->A->bool)#(num->A->bool)->bool)->
          ((num->B->bool)#(num->B->bool)->bool)`;
      `vp:((num->A->bool)#(num->A->bool)->bool)->int`;
      `vw:((num->B->bool)#(num->B->bool)->bool)->int`]
      NUMBER_FIELD_COMPLETION_UNIT_VALUATION_NORM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `I:B->B`; `P:B->bool`; `P:B->bool`;
      `LP:((num->B->bool)#(num->B->bool)->bool)ring`;
      `LP:((num->B->bool)#(num->B->bool)->bool)ring`;
      `adic_completion_field_hom
        (ring_of_integers (l:B ring),ring_of_integers l) I P P`;
      `vw:((num->B->bool)#(num->B->bool)->bool)->int`;
      `vw:((num->B->bool)#(num->B->bool)->bool)->int`]
      NUMBER_FIELD_COMPLETION_UNIT_VALUATION_NORM) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; IMAGE_I; SUBSET_REFL] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:(num->B->bool)#(num->B->bool)->bool`
        STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(vw:((num->B->bool)#(num->B->bool)->bool)->int) y` THEN
      ASM_SMT_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `n:int`)] THEN
    ABBREV_TAC `t = group_zpow
      (unit_group(LP:((num->B->bool)#(num->B->bool)->bool)ring)) w n` THEN
    SUBGOAL_THEN `ring_unit (LP:((num->B->bool)#(num->B->bool)->bool)ring) t /\
      (vw:((num->B->bool)#(num->B->bool)->bool)->int) t = n`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`unit_group(LP:((num->B->bool)#(num->B->bool)->bool)ring)`;
          `w:(num->B->bool)#(num->B->bool)->bool`; `n:int`] GROUP_ZPOW) THEN
        ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
        MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_ZPOW (ASSUME
         `group_homomorphism
           (unit_group(LP:((num->B->bool)#(num->B->bool)->bool)ring),
            integer_group)
           (vw:((num->B->bool)#(num->B->bool)->bool)->int)`)) THEN
        DISCH_THEN(MP_TAC o SPECL
         [`w:(num->B->bool)#(num->B->bool)->bool`; `n:int`]) THEN
        ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; GROUP_ZPOW_INTEGER_GROUP;
          INT_MUL_RID]];
      ALL_TAC] THEN
    ABBREV_TAC `u = ring_mul (Kp:((num->A->bool)#(num->A->bool)->bool)ring) x
      (ring_inv Kp (algebra_norm
        (Kp,LP:((num->B->bool)#(num->B->bool)->bool)ring) hw t))` THEN
    SUBGOAL_THEN `(u:(num->A->bool)#(num->A->bool)->bool) IN
      higher_units_at (ring_of_integers (k:A ring)) p 0` (LABEL_TAC "um") THENL
     [MATCH_MP_TAC nc_hu0 THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "u" THEN
      MP_TAC(ASSUME `group_homomorphism
        (unit_group(Kp:((num->A->bool)#(num->A->bool)->bool)ring),
         integer_group)
        (vp:((num->A->bool)#(num->A->bool)->bool)->int)`) THEN
      REWRITE_TAC[group_homomorphism; UNIT_GROUP; INTEGER_GROUP; IN_ELIM_THM;
        SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`;
      `Kp:((num->A->bool)#(num->A->bool)->bool)ring`;
      `LP:((num->B->bool)#(num->B->bool)->bool)ring`;
      `hw:((num->A->bool)#(num->A->bool)->bool)->
          ((num->B->bool)#(num->B->bool)->bool)`; `0`]
      HIGHER_UNITS_AT_NORM_UNRAMIFIED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      REMOVE_THEN "um" (MP_TAC o REWRITE_RULE[GSYM th])) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y0:(num->B->bool)#(num->B->bool)->bool`
      (CONJUNCTS_THEN2 (LABEL_TAC "ue") (LABEL_TAC "y0m"))) THEN
    SUBGOAL_THEN `ring_unit (LP:((num->B->bool)#(num->B->bool)->bool)ring) y0`
    ASSUME_TAC THENL
     [REMOVE_THEN "y0m" MP_TAC THEN ASM_SIMP_TAC[hu_val]; ALL_TAC] THEN
    EXISTS_TAC
     `ring_mul (LP:((num->B->bool)#(num->B->bool)->bool)ring) y0 t` THEN
    ASM_SIMP_TAC[RING_UNIT_MUL] THEN
    MP_TAC(ISPECL [`hw:((num->A->bool)#(num->A->bool)->bool)->
          ((num->B->bool)#(num->B->bool)->bool)`;
      `Kp:((num->A->bool)#(num->A->bool)->bool)ring`;
      `LP:((num->B->bool)#(num->B->bool)->bool)ring`;
      `y0:(num->B->bool)#(num->B->bool)->bool`;
      `t:(num->B->bool)#(num->B->bool)->bool`] ALGEBRA_NORM_MUL) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN SUBST1_TAC THEN REMOVE_THEN "ue" (SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check ((=) "u" o fst o dest_var o rhs o concl)) THEN
    SUBGOAL_THEN `ring_unit (Kp:((num->A->bool)#(num->A->bool)->bool)ring)
        (algebra_norm (Kp,LP:((num->B->bool)#(num->B->bool)->bool)ring) hw t)`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_UNIT_IN_CARRIER;
      RING_MUL_LINV; RING_MUL_RID]);;
