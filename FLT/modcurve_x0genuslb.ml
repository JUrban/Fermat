(* ========================================================================= *)
(* Genus lower bound for the modular curves X_0(N) over C from the j-map.    *)
(*                                                                           *)
(* For n <> 0 let l = x0_function_field_full complex_ring n, j = modular_jq  *)
(* complex_ring, d = [l : C(j)], and let s0, s1, si be the places with ord   *)
(* j > 0, ord (j - 1728) > 0, ord j < 0.                                     *)
(* The Hurwitz inequality CURVE_SUM_ORD_SUB_ONE_LE at x = j over the places  *)
(* of s0, s1 and si, with the fibre sums CURVE_ZEROS_SUM_ALGCLOSED and       *)
(* CURVE_POLES_SUM_ALGCLOSED (each fibre sum is d), gives                    *)
(* d + 2 <= 2 g + CARD s0 + CARD s1 + CARD si (local lemma fibre_bound);     *)
(* with d >= psi(n) (X0_FULL_DEGREE_GE) and the place counts                 *)
(* 3 CARD s0 <= psi + 2 nu3, 2 CARD s1 <= psi + nu2, CARD si <= cusps as     *)
(* hypotheses this is gamma0_genus_formula n <= g.                           *)
(* ========================================================================= *)

needs "Multivariate/cauchy.ml";;
needs "FLT/curvehurwitz.ml";;
needs "FLT/modcurve_curve.ml";;
needs "FLT/mf_gamma0genus.ml";;

let X0_FULL_GENUS_GE_FORMULA_OF_PLACES =
  let fibre_bound = prove
   (`!k l (h:A->B) x c s0 s1 si.
          algebraically_closed_field k /\ field_extension (k,l) h /\
          x IN ring_carrier l /\ transcendental_over (k,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          separable_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          c IN ring_carrier k /\ ~(c = ring_0 k) /\
          (!w. w IN s0 <=> curve_place (k,l) h w /\ &0 < curve_ord l w x) /\
          (!w. w IN s1 <=>
               curve_place (k,l) h w /\
               &0 < curve_ord l w (ring_sub l x (h c))) /\
          (!w. w IN si <=> curve_place (k,l) h w /\ curve_ord l w x < &0)
          ==> FINITE s0 /\ FINITE s1 /\ FINITE si /\
              extension_degree
               (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
               I + 2 <=
              2 * curve_genus (k,l) h + CARD s0 + CARD s1 + CARD si`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD;
                GSYM INT_OF_NUM_MUL] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism (k,l) (h:A->B)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    SUBGOAL_THEN `DISJOINT (s0:(B->bool)->bool) s1` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
      X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                     `c:A`] CURVE_ORD_POS_CONST) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `ring_0 k:A`]
      CURVE_ZEROS_SUM_ALGCLOSED) THEN
    ASM_SIMP_TAC[RING_0; RING_HOMOMORPHISM_0; RING_SUB_RZERO] THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `t0:(B->bool)->bool = s0` SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `c:A`]
      CURVE_ZEROS_SUM_ALGCLOSED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t1:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `t1:(B->bool)->bool = s1` SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      CURVE_POLES_SUM_ALGCLOSED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ti:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ti:(B->bool)->bool = si` SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
                   `(s0:(B->bool)->bool) UNION s1`;
                   `\w:B->bool. if w IN s0 then ring_0 k else c:A`;
                   `si:(B->bool)->bool`] CURVE_SUM_ORD_SUB_ONE_LE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_UNION; IN_UNION] THEN REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN X_GEN_TAC `w:B->bool` THEN
      BETA_TAC THEN TRY COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_0; RING_SUB_RZERO] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    BETA_TAC THEN
    SIMP_TAC[ISUM_UNION; ASSUME `FINITE(s0:(B->bool)->bool)`;
             ASSUME `FINITE(s1:(B->bool)->bool)`;
             ASSUME `DISJOINT (s0:(B->bool)->bool) s1`] THEN
    SUBGOAL_THEN
     `isum s0 (\w. curve_ord l w
                    (ring_sub l x (h(if w IN s0 then ring_0 k else c))) - &1) =
      isum s0 (\w. curve_ord l w x - &1) /\
      isum s1 (\w. curve_ord l w
                    (ring_sub l x (h(if w IN s0 then ring_0 k else c))) - &1) =
      isum s1 (\w. curve_ord l w (ring_sub l x ((h:A->B) c)) - &1)`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `w:B->bool` THEN
      DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_SUB_RZERO] THEN
      ASM_SMT_TAC[IN_DISJOINT];
      ALL_TAC] THEN
    SIMP_TAC[ISUM_SUB; ISUM_CONST; INT_MUL_RID;
             ASSUME `FINITE(s0:(B->bool)->bool)`;
             ASSUME `FINITE(s1:(B->bool)->bool)`;
             ASSUME `FINITE(si:(B->bool)->bool)`] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC) in
  prove
   (`!N l s0 s1 si.
          ~(N = 0) /\ l = x0_function_field_full complex_ring N /\
          s0 = {w | curve_place (complex_ring,l) (laurent_const complex_ring)
                                w /\
                    &0 < curve_ord l w (modular_jq complex_ring)} /\
          s1 = {w | curve_place (complex_ring,l) (laurent_const complex_ring)
                                w /\
                    &0 < curve_ord l w
                           (ring_sub l (modular_jq complex_ring)
                              (laurent_const complex_ring (Cx(&1728))))} /\
          si = {w | curve_place (complex_ring,l) (laurent_const complex_ring)
                                w /\
                    curve_ord l w (modular_jq complex_ring) < &0} /\
          FINITE s0 /\
              3 * CARD s0 <=
                  CARD (group_cosets modular_group (congruence_subgroup_0 N)) +
                      2 * gamma0_nu3 N /\
          FINITE s1 /\
              2 * CARD s1 <=
                  CARD (group_cosets modular_group (congruence_subgroup_0 N)) +
                      gamma0_nu2 N /\
          FINITE si /\ CARD si <= gamma0_cusp_count N
          ==> gamma0_genus_formula N <=
              &(curve_genus (complex_ring,l) (laurent_const complex_ring))`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> if fst(dest_var(lhs(concl th))) = "l"
                            then SUBST_ALL_TAC th else failwith "l") THEN
    MP_TAC(ISPECL [`complex_ring`; `x0_function_field_full complex_ring N`;
                   `laurent_const complex_ring`; `modular_jq complex_ring`;
                   `Cx(&1728)`] fibre_bound) THEN
    DISCH_THEN(MP_TAC o SPEC_ALL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING; FIELD_COMPLEX_RING;
                   X0_FULL_FIELD_EXTENSION; X0_FULL_MODULAR_JQ;
                   X0_FULL_JQ_TRANSCENDENTAL; X0_FULL_FINITE_OVER_JQ;
                   X0_FULL_SEPARABLE_OVER_JQ; COMPLEX_RING_CLAUSES; IN_UNIV;
                   CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ; IN_ELIM_THM];
      ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC `N:num` X0_FULL_DEGREE_GE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
     (fun th -> try fst(dest_const(rator(rator(concl th)))) = "<="
                with Failure _ -> false))) THEN
    REWRITE_TAC[gamma0_genus_formula; GSYM REAL_OF_NUM_LE;
                GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
    REAL_ARITH_TAC);;
