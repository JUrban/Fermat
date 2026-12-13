(* ========================================================================= *)
(* Torsion and the integral span of the cohomology carriers: a crossed       *)
(* homomorphism class x of the congruence group Gamma_H(M) with values       *)
(* in a ring r that vanishes on every element of finite order lies in        *)
(* the r-span of the casts to r of the integral classes.                     *)
(* ========================================================================= *)

needs "FLT/cohlevel.ml";;
needs "FLT/cohcarrier.ml";;
needs "FLT/cohparabolicdim.ml";;

(* ========================================================================= *)
(* COHCARRIER_MEM_SPAN_INT_OF_FORALL_IS_OF_FIN_ORDER_APPLY_EQ_ZERO:          *)
(*                                                                           *)
(* H1 with coefficients in r is cohcarrier_h1 M H (ring_module r) over the   *)
(* group cohcarrier_gamma_h M H, an element g of finite order is one with    *)
(* group_pow g k equal to the identity for some k > 0, and the span of the   *)
(* integral classes is the module_span of the RESTRICTIONs of ring_of_int r  *)
(* composed with the integral classes y. The helpers are local lets:         *)
(* adjoining -1 to the group, the Shapiro crossed homomorphism on the left   *)
(* cosets and its torsion relations for S and ST (copies, some adapted from  *)
(* integer_mod_ring n to a general ring, of local lets of                    *)
(* PERIOD_PARABOLIC_HOMS_INT_CAST_EQ_OF_TORSION_ZERO in cohparabolictors.ml  *)
(* and of PERIOD_PARABOLIC_HOM_EXTEND_NEG_ONE in cohparabolicext.ml), the    *)
(* decomposition of the solutions of the S and ST relations into finite      *)
(* combinations of integral solutions over the orbits, the integral crossed  *)
(* homomorphisms built from them by the presentation of SL2(Z) by S and ST,  *)
(* their restrictions as integral classes, and the assembly in the span.     *)
(* ========================================================================= *)
let COHCARRIER_MEM_SPAN_INT_OF_FORALL_IS_OF_FIN_ORDER_APPLY_EQ_ZERO =
  let pow2 = prove
     (`!G x:A. group_pow G x 2 = group_mul G x (group_mul G x (group_id G))`,
      REWRITE_TAC[num_CONV `2`; num_CONV `1`; group_pow]) in
  let pow3 = prove
     (`!G x:A. group_pow G x 3 =
               group_mul G x (group_mul G x (group_mul G x (group_id G)))`,
      REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; group_pow]) in
  let opth = REWRITE_RULE[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP]
     (REWRITE_RULE[PAIR] (ISPECL [`M:num`; `H:int->bool`;
       `FST(ring_module (r:R ring))`; `SND(ring_module (r:R ring))`]
       COHCARRIER_H1_OPS)) in
  let pt_shap = prove
   (`!(Gm:A group) G (K:R ring) psi.
       G subgroup_of Gm /\
       group_homomorphism (subgroup_generated Gm G,FST(ring_module K)) psi
       ==> (!g x. g IN group_carrier Gm /\
                  x IN {left_coset Gm y G | y | y IN group_carrier Gm}
                  ==> psi (group_transfer_element Gm g x) IN ring_carrier K) /\
           (!g h x. g IN group_carrier Gm /\ h IN group_carrier Gm /\
                    x IN {left_coset Gm y G | y | y IN group_carrier Gm}
                    ==> psi (group_transfer_element Gm (group_mul Gm g h) x) =
                        ring_add K (psi (group_transfer_element Gm h x))
                         (psi (group_transfer_element Gm g (left_coset Gm h
                           x)))) /\
           (!h. h IN G ==> psi (group_transfer_element Gm h G) = psi h)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    UNDISCH_TAC `group_homomorphism (subgroup_generated Gm G,FST(ring_module K))
                   (psi:A->R)` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`Gm:A group`; `G:A->bool`; `g:A`; `x:A->bool`]
        GROUP_TRANSFER_ELEMENT) THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`Gm:A group`; `G:A->bool`; `h:A`; `x:A->bool`]
        GROUP_TRANSFER_ELEMENT) THEN ASM_SIMP_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`Gm:A group`; `G:A->bool`; `g:A`;
        `left_coset Gm (h:A) x`] GROUP_TRANSFER_ELEMENT) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`Gm:A group`; `G:A->bool`; `g:A`; `h:A`; `x:A->bool`]
        GROUP_TRANSFER_ELEMENT_MUL) THEN ASM_SIMP_TAC[] THEN
      DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[];
      X_GEN_TAC `h:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(G:A->bool) IN {left_coset Gm y G | y | y IN group_carrier
        Gm}`
      ASSUME_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `group_id Gm:A` THEN
        ASM_SIMP_TAC[GROUP_ID; LEFT_COSET_ID];
        ALL_TAC] THEN
      SUBGOAL_THEN `(h:A) IN group_carrier Gm` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `left_coset Gm (h:A) G = G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[LEFT_COSET_EQ_SUBGROUP]; ALL_TAC] THEN
      MP_TAC(ISPECL [`Gm:A group`; `G:A->bool`; `h:A`; `G:A->bool`]
        GROUP_TRANSFER_ELEMENT) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `rr = @y:A. y IN G` THEN
      SUBGOAL_THEN `(rr:A) IN G` ASSUME_TAC THENL
       [EXPAND_TAC "rr" THEN CONV_TAC SELECT_CONV THEN
        MP_TAC(ISPECL [`Gm:A group`; `G:A->bool`] SUBGROUP_OF_IMP_NONEMPTY) THEN
        ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY];
        ALL_TAC] THEN
      ABBREV_TAC `tt = group_transfer_element Gm (h:A) G` THEN STRIP_TAC THEN
      SUBGOAL_THEN `psi(group_mul Gm rr tt) = psi(group_mul Gm (h:A) rr):R`
      MP_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]] THEN
      SUBGOAL_THEN `ring_add K (psi(h:A)) (psi(rr:A)) =
                    ring_add K (psi rr) (psi h):R` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[RING_ADD_LCANCEL]]]) in
  let pt_cpow = prove
   (`!(Gm:A group) a g k.
       a IN group_carrier Gm /\ g IN group_carrier Gm
       ==> group_pow Gm (group_mul Gm (group_inv Gm a) (group_mul Gm g a)) k =
           group_mul Gm (group_inv Gm a) (group_mul Gm (group_pow Gm g k) a)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN
    INDUCT_TAC THEN
    ASM_REWRITE_TAC[group_pow] THENL
     [ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_LINV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:A. y IN group_carrier Gm
            ==> group_mul Gm a (group_mul Gm (group_inv Gm a) y) = y`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID; GROUP_INV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_POW] THEN
    MP_TAC(ISPECL [`Gm:A group`; `group_inv Gm a:A`; `group_mul Gm g a:A`;
      `group_mul Gm (group_inv Gm a) (group_mul Gm (group_pow Gm g k) a):A`]
      GROUP_MUL_ASSOC) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`Gm:A group`; `g:A`; `a:A`;
      `group_mul Gm (group_inv Gm a) (group_mul Gm (group_pow Gm g k) a):A`]
      GROUP_MUL_ASSOC) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]) in
  let pt_fixc = prove
   (`!(Gm:A group) G g x.
       G subgroup_of Gm /\ g IN group_carrier Gm /\
       x IN {left_coset Gm y G | y | y IN group_carrier Gm} /\
       left_coset Gm g x = x
       ==> group_transfer_element Gm g x IN G /\
           (@y. y IN x) IN group_carrier Gm /\
           group_transfer_element Gm g x =
           group_mul Gm (group_inv Gm (@y. y IN x))
                        (group_mul Gm g (@y. y IN x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Gm:A group`; `G:A->bool`; `g:A`; `x:A->bool`]
      GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `rr = @y:A. y IN x` THEN
    ABBREV_TAC `tt = group_transfer_element Gm (g:A) x` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(tt:A) IN group_carrier Gm` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`Gm:A group`; `rr:A`; `tt:A`;
      `group_mul Gm (group_inv Gm rr) (group_mul Gm g rr):A`]
      GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID]) in
  let pt_pe_neg = prove
   (`ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2
       IN group_carrier(special_linear_group integer_ring) /\
     group_mul (special_linear_group integer_ring)
       (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))
       (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) =
     group_id (special_linear_group integer_ring) /\
     ring_matrix_trace integer_ring
       (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) pow 2 = &4 /\
     (!g:int^2^2. g IN group_carrier(special_linear_group integer_ring)
        ==> group_mul (special_linear_group integer_ring)
              (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) g =
            group_mul (special_linear_group integer_ring) g
              (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) /\
            ring_matrix_trace integer_ring
              (group_mul (special_linear_group integer_ring)
                (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) g) pow 2 =
            ring_matrix_trace integer_ring g pow 2)`,
    REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
      IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
             RING_MATRIX_TRACE_INTEGER_MAT2; RING_MAT2_EQ] THEN
    CONV_TAC INT_RING) in
  let pt_tneg = prove
   (`!g:int^2^2 k.
       g IN group_carrier (special_linear_group integer_ring) /\ 0 < k /\
         group_pow (special_linear_group integer_ring) g k = group_id
           (special_linear_group integer_ring)
       ==> ?k'. 0 < k' /\
                group_pow (special_linear_group integer_ring)
                 (group_mul (special_linear_group integer_ring) (ring_mat2
                   (--(&1)) (&0) (&0) (--(&1))) g) k' =
                group_id (special_linear_group integer_ring)`,
    REPEAT STRIP_TAC THEN EXISTS_TAC `2 * k` THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC pt_pe_neg THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_pow (special_linear_group integer_ring) (g:int^2^2) (2
      * k) = group_id (special_linear_group integer_ring)`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (special_linear_group integer_ring) (ring_mat2 (--(&1)) (&0)
       (&0) (--(&1)):int^2^2) (2 * k) =
      group_id (special_linear_group integer_ring)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_2; GROUP_POW_ID]; ALL_TAC] THEN
    MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
      `ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2`; `g:int^2^2`; `2 * k`]
      GROUP_MUL_POW) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID]) in
  let pt_cinv = prove
   (`!(Gm:A group) G (K:R ring) c.
       G subgroup_of Gm /\
       (!g x. g IN group_carrier Gm /\
              x IN {left_coset Gm y G | y | y IN group_carrier Gm}
              ==> c g x IN ring_carrier K) /\
       (!g h x. g IN group_carrier Gm /\ h IN group_carrier Gm /\
                x IN {left_coset Gm y G | y | y IN group_carrier Gm}
                ==> c (group_mul Gm g h) x =
                    ring_add K (c h x) (c g (left_coset Gm h x)))
       ==> (!x. x IN {left_coset Gm y G | y | y IN group_carrier Gm}
                ==> c (group_id Gm) x = ring_0 K) /\
           (!g x. g IN group_carrier Gm /\
                  x IN {left_coset Gm y G | y | y IN group_carrier Gm}
                  ==> c (group_inv Gm g) x =
                      ring_neg K (c g (left_coset Gm (group_inv Gm g) x)))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "car") (LABEL_TAC "coc"))) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    SUBGOAL_THEN
     `!x. x IN {left_coset (Gm:A group) y (G:A->bool) | y | y IN group_carrier
       Gm}
          ==> left_coset Gm (group_id Gm) x = x /\
              (!g. g IN group_carrier Gm
                   ==> left_coset Gm g x IN
                       {left_coset Gm y G | y | y IN group_carrier Gm} /\
                       left_coset Gm g (left_coset Gm (group_inv Gm g) x) = x)`
    (LABEL_TAC "xf") THENL
     [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET; GROUP_MUL; GROUP_INV; GROUP_ID;
                   GROUP_MUL_LID; GROUP_MUL_ASSOC; GROUP_MUL_RINV] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN {left_coset (Gm:A group) y (G:A->bool) | y | y IN group_carrier
       Gm}
          ==> (c:A->(A->bool)->R) (group_id Gm) x = ring_0 K`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A->bool` THEN DISCH_TAC THEN
      USE_THEN "xf" (MP_TAC o SPEC `x:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)]
        THEN
      USE_THEN "car" (MP_TAC o SPECL [`group_id (Gm:A group)`; `x:A->bool`])
        THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; DISCH_TAC] THEN
      USE_THEN "coc" (MP_TAC o SPECL [`group_id (Gm:A group)`;
                                      `group_id (Gm:A group)`; `x:A->bool`])
                                        THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
      REWRITE_TAC[MP (ISPECL [`Gm:A group`; `group_id (Gm:A group)`]
        GROUP_MUL_LID) (ISPEC `Gm:A group` GROUP_ID)] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`K:R ring`; `(c:A->(A->bool)->R) (group_id Gm) x`]
       (RING_RULE `!r a:R. a = ring_add r a a ==> a = ring_0 r`)) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "xf" (MP_TAC o SPEC `x:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `g:A` th) THEN
      MP_TAC(SPEC `group_inv Gm (g:A)` th)) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN REPEAT STRIP_TAC THEN
    USE_THEN "coc" (MP_TAC o SPECL [`g:A`; `group_inv Gm (g:A)`; `x:A->bool`])
      THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`K:R ring`; `(c:A->(A->bool)->R) (group_inv Gm g) x`;
                   `(c:A->(A->bool)->R) g (left_coset Gm (group_inv Gm g) x)`]
     (RING_RULE `!r a b:R. ring_0 r = ring_add r a b ==> a = ring_neg r b`))
       THEN
    ASM_SIMP_TAC[GROUP_INV]) in
  let pt_rel = prove
   (`!(Gm:A group) G (K:R ring) psi z s u.
       G subgroup_of Gm /\
       group_homomorphism (subgroup_generated Gm G,FST(ring_module K)) psi /\
       (!g. g IN G /\ (?k. 0 < k /\ group_pow Gm g k = group_id Gm)
            ==> psi g = ring_0 K) /\
       z IN G /\ (!g. g IN group_carrier Gm ==> group_mul Gm z g = group_mul Gm
         g z) /\
       group_mul Gm z z = group_id Gm /\
       s IN group_carrier Gm /\ group_mul Gm s s = z /\
       u IN group_carrier Gm /\ group_mul Gm u (group_mul Gm u u) = z
       ==> (!x. x IN {left_coset Gm y G | y | y IN group_carrier Gm}
                ==> ring_add K (psi(group_transfer_element Gm s x))
                     (psi(group_transfer_element Gm s (left_coset Gm s x))) =
                    ring_0 K) /\
           (!x. x IN {left_coset Gm y G | y | y IN group_carrier Gm}
                ==> ring_add K
                     (ring_add K (psi(group_transfer_element Gm u x))
                       (psi(group_transfer_element Gm u (left_coset Gm u x))))
                     (psi(group_transfer_element Gm u
                       (left_coset Gm u (left_coset Gm u x)))) = ring_0 K) /\
           (!x. x IN {left_coset Gm y G | y | y IN group_carrier Gm} /\
                left_coset Gm s x = x
                ==> psi(group_transfer_element Gm s x) = ring_0 K) /\
           (!x. x IN {left_coset Gm y G | y | y IN group_carrier Gm} /\
                left_coset Gm u x = x
                ==> psi(group_transfer_element Gm u x) = ring_0 K)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Gm:A group`; `G:A->bool`; `K:R ring`; `psi:A->R`]
      pt_shap) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car")
      (CONJUNCTS_THEN2 (LABEL_TAC "coc") (LABEL_TAC "base"))) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    SUBGOAL_THEN `(z:A) IN group_carrier Gm` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN {left_coset Gm y G | y | y IN group_carrier Gm}
           ==> left_coset Gm z x = x) /\
      (!a. a IN group_carrier Gm
           ==> group_mul Gm (group_inv Gm a) (group_mul Gm z a) = (z:A))`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_forall(concl th) && free_in `z:A` (concl th) &&
        not(free_in `G:A->bool` (concl th)))) THEN
      DISCH_THEN(fun cen ->
        REWRITE_TAC[FORALL_IN_GSPEC] THEN CONJ_TAC THEN X_GEN_TAC `y:A` THEN
        DISCH_TAC THEN
        MP_TAC(MATCH_MP cen (ASSUME `(y:A) IN group_carrier Gm`))) THEN
      DISCH_TAC THENL
       [SUBGOAL_THEN `left_coset Gm (z:A) G = G` ASSUME_TAC THENL
         [ASM_SIMP_TAC[LEFT_COSET_EQ_SUBGROUP]; ALL_TAC] THEN
        ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET] THEN
        ASM_SIMP_TAC[GSYM LEFT_COSET_LEFT_COSET];
        ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
          GROUP_MUL_LID]];
      ALL_TAC] THEN
    ABBREV_TAC `X = {left_coset Gm y G | y | y IN group_carrier (Gm:A group)}`
      THEN
    SUBGOAL_THEN
     `!g h x. g IN group_carrier (Gm:A group) /\ h IN group_carrier Gm /\
              x IN (X:(A->bool)->bool)
              ==> left_coset Gm (group_mul Gm g h) x =
                  left_coset Gm g (left_coset Gm h x)`
    ASSUME_TAC THENL
     [EXPAND_TAC "X" THEN REPEAT STRIP_TAC THEN
      UNDISCH_TAC
       `x IN {left_coset Gm y G | y | y IN group_carrier (Gm:A group)}` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET; GROUP_MUL; GROUP_MUL_ASSOC];
      ALL_TAC] THEN
    SUBGOAL_THEN `psi(z:A) = ring_0 (K:R ring)` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `2` THEN
      CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[num_CONV `2`; num_CONV `1`; group_pow] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN (X:(A->bool)->bool)
                      ==> psi(group_transfer_element Gm (z:A) x) = ring_0 (K:R
                        ring)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`Gm:A group`; `G:A->bool`; `z:A`; `x:A->bool`]
        pt_fixc) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:A->bool` THEN DISCH_TAC THEN
      USE_THEN "coc" (MP_TAC o SPECL [`s:A`; `s:A`; `x:A->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ASSUME `group_mul Gm s s = (z:A)`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
      X_GEN_TAC `x:A->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `group_mul Gm u u IN group_carrier (Gm:A group)` ASSUME_TAC
      THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN `left_coset Gm (group_mul Gm u u) x =
                    left_coset Gm u (left_coset Gm (u:A) x)` ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "coc" (MP_TAC o SPECL [`u:A`; `u:A`; `x:A->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      USE_THEN "coc" (MP_TAC o SPECL [`u:A`; `group_mul Gm u u:A`;
        `x:A->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ASSUME `group_mul Gm u (group_mul Gm u u) = (z:A)`;
        ASSUME `left_coset Gm (group_mul Gm u u) x =
                left_coset Gm u (left_coset Gm (u:A) x)`;
        ASSUME `(psi:A->R) (group_transfer_element Gm (group_mul Gm u u) x) =
                ring_add (K:R ring) (psi (group_transfer_element Gm u x))
                 (psi (group_transfer_element Gm u (left_coset Gm u x)))`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`Gm:A group`; `G:A->bool`; `s:A`; `x:A->bool`]
        pt_fixc) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `group_pow Gm (s:A) 4 = group_id Gm` ASSUME_TAC THENL
       [SUBGOAL_THEN `4 = 2 + 2` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_POW_ADD] THEN
        REWRITE_TAC[num_CONV `2`; num_CONV `1`; group_pow] THEN
          ASM_SIMP_TAC[GROUP_MUL_RID];
        ALL_TAC] THEN
      EXISTS_TAC `4` THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[pt_cpow; GROUP_MUL_LID; GROUP_MUL_LINV];
      REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`Gm:A group`; `G:A->bool`; `u:A`; `x:A->bool`]
        pt_fixc) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `group_pow Gm (u:A) 6 = group_id Gm` ASSUME_TAC THENL
       [SUBGOAL_THEN `6 = 3 + 3` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_POW_ADD] THEN
        REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; group_pow] THEN
          ASM_SIMP_TAC[GROUP_MUL_RID];
        ALL_TAC] THEN
      EXISTS_TAC `6` THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[pt_cpow; GROUP_MUL_LID; GROUP_MUL_LINV]]) in
  let pt_agree = prove
   (`!G X (K:R ring) (d:int^2^2->(int^2^2->bool)->int)
      (c:int^2^2->(int^2^2->bool)->R).
       G subgroup_of special_linear_group integer_ring /\
       X = {left_coset (special_linear_group integer_ring) y G | y |
            y IN group_carrier (special_linear_group integer_ring)} /\
       (!g h x. g IN group_carrier (special_linear_group integer_ring) /\
                h IN group_carrier (special_linear_group integer_ring) /\ x IN X
                ==> d (group_mul (special_linear_group integer_ring) g h) x =
                    ring_add integer_ring (d h x)
                     (d g (left_coset (special_linear_group integer_ring) h
                       x))) /\
       (!g x. g IN group_carrier (special_linear_group integer_ring) /\ x IN X
              ==> c g x IN ring_carrier K) /\
       (!g h x. g IN group_carrier (special_linear_group integer_ring) /\
                h IN group_carrier (special_linear_group integer_ring) /\ x IN X
                ==> c (group_mul (special_linear_group integer_ring) g h) x =
                    ring_add K (c h x)
                     (c g (left_coset (special_linear_group integer_ring) h
                       x))) /\
       (!x. x IN X
            ==> ring_of_int K (d sl2_s x) = c sl2_s x /\
                ring_of_int K
                 (d (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
                    x) =
                c (group_mul (special_linear_group integer_ring) sl2_s sl2_t) x)
       ==> !g x. g IN group_carrier (special_linear_group integer_ring) /\
                 x IN X
                 ==> ring_of_int K (d g x) = c g x`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "xd")
     (CONJUNCTS_THEN2 (LABEL_TAC "dc") (CONJUNCTS_THEN2 (LABEL_TAC "car")
      (CONJUNCTS_THEN2 (LABEL_TAC "cc") (LABEL_TAC "gen")))))) THEN
    REMOVE_THEN "xd" SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
      `G:int^2^2->bool`;
                   `integer_ring`; `d:int^2^2->(int^2^2->bool)->int`]
      pt_cinv) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[INTEGER_RING; IN_UNIV]; ALL_TAC] THEN
    REWRITE_TAC[INTEGER_RING] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
      `G:int^2^2->bool`;
                   `K:R ring`; `c:int^2^2->(int^2^2->bool)->R`] pt_cinv) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN {left_coset (special_linear_group integer_ring) y
                  (G:int^2^2->bool) | y |
                y IN group_carrier (special_linear_group integer_ring)}
          ==> !g. g IN group_carrier (special_linear_group integer_ring)
                  ==> left_coset (special_linear_group integer_ring) g x IN
                      {left_coset (special_linear_group integer_ring) y G | y |
                       y IN group_carrier (special_linear_group integer_ring)}`
    (LABEL_TAC "xin") THENL
     [REWRITE_TAC[FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[GROUP_MUL];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC SL2_INTEGER_INDUCT_S_ST THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INTEGER_RING; RING_OF_INT_ADD];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INTEGER_RING; RING_OF_INT_NEG;
        GROUP_INV]]) in
  let mlt_orbdec = prove
   (`!(K:R ring) (X:A->bool) (orb:A->A->bool) a w.
       FINITE X /\ w IN X /\
       (!x. x IN X ==> a x IN ring_carrier K) /\
       (!x. x IN X ==> orb x SUBSET X /\ x IN orb x /\ (!y. y IN orb x ==> orb
           y = orb x)) /\
       (!x. x IN X ==> ring_sum K (orb x) a = ring_0 K)
       ==> ring_sum K {z | z IN X /\ ~(z = (@y. y IN orb z))}
            (\z. if w = z then a z
                 else if w = (@y. y IN orb z) then ring_neg K (a z) else
                     ring_0 K) =
           a w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `rep = \z:A. @y:A. y IN orb z` THEN
    SUBGOAL_THEN `!z:A. (@y:A. y IN orb z) = rep z` (fun th ->
        REWRITE_TAC[th]) THENL
     [EXPAND_TAC "rep" THEN REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!z:A. z IN X ==> (rep:A->A) z IN (orb:A->A->bool) z`
        ASSUME_TAC THENL
     [EXPAND_TAC "rep" THEN REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!z:A. z IN X /\ z IN (orb:A->A->bool) w ==> (rep:A->A) z =
        rep w` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "rep" THEN REWRITE_TAC[] THEN
      AP_TERM_TAC THEN ABS_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!z:A. z IN X /\ w = (rep:A->A) z ==> z IN (orb:A->A->bool) w
        /\ rep w = w`
    ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(orb:A->A->bool) w = orb z` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE ((orb:A->A->bool) w)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    ASM_CASES_TAC `(rep:A->A) w = w` THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum (K:R ring) {z:A | z IN X /\ ~(z = (rep:A->A) z)}
          (\z. if z IN (orb:A->A->bool) w DELETE w then ring_neg K ((a:A->R) z)
              else ring_0 K)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:A` THEN
        REWRITE_TAC[IN_ELIM_THM; IN_DELETE] THEN STRIP_TAC THEN
        ASM_CASES_TAC `w:A = z` THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
      SUBGOAL_THEN `{z:A | z IN {z | z IN X /\ ~(z = (rep:A->A) z)} /\
                      z IN (orb:A->A->bool) w DELETE w} = orb w DELETE w`
                          SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DELETE] THEN ASM SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(a:A->R) w IN ring_carrier (K:R ring)` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `!z:A. z IN (orb:A->A->bool) w ==> (a:A->R) z IN
          ring_carrier (K:R ring)`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_NEG; RING_SUM_DELETE; FINITE_DELETE; IN_DELETE] THEN
      ASM_SIMP_TAC[RING_SUB_LZERO; RING_NEG_NEG];
      TRANS_TAC EQ_TRANS
       `ring_sum (K:R ring) {z:A | z IN X /\ ~(z = (rep:A->A) z)}
          (\z. if z = w then (a:A->R) w else ring_0 K)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:A` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
        ASM_CASES_TAC `z:A = w` THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN ASM_SMT_TAC[]]) in
  let pt_IMF126_XF = prove
     (`!G X.
         G subgroup_of special_linear_group integer_ring /\
         (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) IN G /\
         X = {left_coset (special_linear_group integer_ring) g G | g |
              g IN group_carrier (special_linear_group integer_ring)}
         ==> !x. x IN X
                 ==> x SUBSET group_carrier (special_linear_group integer_ring)
                   /\
                     (!g. g IN group_carrier (special_linear_group integer_ring)
                          ==> left_coset (special_linear_group integer_ring) g x
                              IN X) /\
                     (!g h. g IN group_carrier (special_linear_group
                       integer_ring)
                         /\
                            h IN group_carrier (special_linear_group
                              integer_ring)
                            ==> left_coset (special_linear_group integer_ring) g
                                 (left_coset (special_linear_group integer_ring)
                                   h x) =
                                left_coset (special_linear_group integer_ring)
                                 (group_mul (special_linear_group integer_ring)
                                   g h) x) /\
                     left_coset (special_linear_group integer_ring)
                      (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x = x /\
                     left_coset (special_linear_group integer_ring)
                      (group_id (special_linear_group integer_ring)) x = x`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN
      X_GEN_TAC `b:int^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(G:int^2^2->bool) SUBSET
        group_carrier (special_linear_group integer_ring) /\
        (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) IN
        group_carrier (special_linear_group integer_ring)`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[LEFT_COSET; LEFT_COSET_LEFT_COSET; GROUP_MUL; GROUP_ID;
                   GROUP_MUL_LID] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[GROUP_MUL]; ALL_TAC] THEN
      ASM_SIMP_TAC[SL2_INTEGER_NEG_ID_CENTRAL] THEN CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL; GROUP_MUL_ASSOC; GROUP_INV;
                   GROUP_MUL_LINV; GROUP_MUL_LID]) in
  let pt_IMF126_AFFCL = prove
     (`!(Gm:A group) G (K:R ring) X ff.
         G subgroup_of Gm /\
         X = {left_coset Gm g G | g | g IN group_carrier Gm} /\
         group_homomorphism (Gm,symmetric_group (X CROSS ring_carrier K)) ff
         ==> (!g h. g IN group_carrier Gm /\ h IN group_carrier Gm /\
                    (?c. (!x. x IN X ==> c x IN ring_carrier K) /\
                         !x t. x IN X /\ t IN ring_carrier K
                               ==> ff g (x,t) =
                                   (left_coset Gm g x,ring_add K t (c x))) /\
                    (?c. (!x. x IN X ==> c x IN ring_carrier K) /\
                         !x t. x IN X /\ t IN ring_carrier K
                               ==> ff h (x,t) =
                                   (left_coset Gm h x,ring_add K t (c x)))
                    ==> ?c. (!x. x IN X ==> c x IN ring_carrier K) /\
                            !x t. x IN X /\ t IN ring_carrier K
                                  ==> ff (group_mul Gm g h) (x,t) =
                                      (left_coset Gm (group_mul Gm g h) x,
                                       ring_add K t (c x))) /\
             (!g. g IN group_carrier Gm /\
                  (?c. (!x. x IN X ==> c x IN ring_carrier K) /\
                       !x t. x IN X /\ t IN ring_carrier K
                             ==> ff g (x,t) =
                                 (left_coset Gm g x,ring_add K t (c x)))
                  ==> ?c. (!x. x IN X ==> c x IN ring_carrier K) /\
                          !x t. x IN X /\ t IN ring_carrier K
                                ==> ff (group_inv Gm g) (x,t) =
                                    (left_coset Gm (group_inv Gm g) x,
                                     ring_add K t (c x)))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        REWRITE_RULE[group_homomorphism; SYMMETRIC_GROUP]) THEN
      SUBGOAL_THEN
       `!x. x IN (X:(A->bool)->bool)
            ==> x SUBSET group_carrier (Gm:A group) /\
                (!g. g IN group_carrier Gm ==> left_coset Gm g x IN X) /\
                (!g h. g IN group_carrier Gm /\ h IN group_carrier Gm
                       ==> left_coset Gm g (left_coset Gm h x) =
                           left_coset Gm (group_mul Gm g h) x)`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `b:A` THEN DISCH_TAC
         THEN
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
        ASM_SIMP_TAC[LEFT_COSET; LEFT_COSET_LEFT_COSET; GROUP_MUL] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[GROUP_MUL];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [REPEAT GEN_TAC THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c1:(A->bool)->R` STRIP_ASSUME_TAC)
                          (X_CHOOSE_THEN `c2:(A->bool)->R` STRIP_ASSUME_TAC))))
                              THEN
        EXISTS_TAC `\x. ring_add (K:R ring) ((c2:(A->bool)->R) x)
                        ((c1:(A->bool)->R) (left_coset (Gm:A group) (h:A) x))`
                            THEN
        REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SMT_TAC[RING_ADD]; ALL_TAC]
          THEN
        MAP_EVERY X_GEN_TAC [`x:A->bool`; `t:R`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `left_coset (Gm:A group) h x IN X /\
                      ring_add (K:R ring) t ((c2:(A->bool)->R) x) IN
                        ring_carrier
                          K`
        STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_ADD]; ALL_TAC] THEN
        ASM_SIMP_TAC[o_THM; PAIR_EQ] THEN
        ASM_SMT_TAC[RING_ADD_ASSOC];
        ALL_TAC] THEN
      X_GEN_TAC `g:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `c:(A->bool)->R` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `\x. ring_neg (K:R ring)
        ((c:(A->bool)->R) (left_coset (Gm:A group) (group_inv Gm (g:A)) x))`
          THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_NEG; GROUP_INV]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`x:A->bool`; `t:R`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `!p. (ff:A->(A->bool)#R->(A->bool)#R) (group_inv Gm g) (ff g
        p)
          = p` ASSUME_TAC THENL
       [GEN_TAC THEN
        SUBGOAL_THEN `(ff:A->(A->bool)#R->(A->bool)#R) (group_inv Gm g) (ff g
          p) =
                      ff (group_mul Gm (group_inv Gm g) g) p`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[GROUP_INV; o_THM];
          ASM_SIMP_TAC[GROUP_MUL_LINV; I_THM]];
        ALL_TAC] THEN
      ABBREV_TAC `y = left_coset (Gm:A group) (group_inv Gm (g:A)) x` THEN
      SUBGOAL_THEN `(y:A->bool) IN X /\ left_coset Gm (g:A) y = x /\
                      (c:(A->bool)->R) y IN ring_carrier (K:R ring)`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "y" THEN
        ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV; LEFT_COSET_ID];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(ff:A->(A->bool)#R->(A->bool)#R) g
         (y,ring_add K t (ring_neg K ((c:(A->bool)->R) y))) = (x,t)` MP_TAC
           THENL
       [ASM_SIMP_TAC[RING_ADD; RING_NEG; GSYM RING_ADD_ASSOC; RING_ADD_LNEG;
                     RING_ADD_RZERO];
        DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
          [GSYM th]) THEN
        ASM_REWRITE_TAC[]]) in
  let pt_IMF126_COC = prove
     (`!(Gm:A group) G (K:R ring) X ff.
         G subgroup_of Gm /\
         X = {left_coset Gm g G | g | g IN group_carrier Gm} /\
         group_homomorphism (Gm,symmetric_group (X CROSS ring_carrier K)) ff /\
         (!g. g IN group_carrier Gm
              ==> ?c. (!x. x IN X ==> c x IN ring_carrier K) /\
                      !x t. x IN X /\ t IN ring_carrier K
                            ==> ff g (x,t) =
                                (left_coset Gm g x,ring_add K t (c x)))
         ==> ?c. (!g x. g IN group_carrier Gm /\ x IN X
                        ==> c g x IN ring_carrier K) /\
                 (!g x t. g IN group_carrier Gm /\ x IN X /\ t IN ring_carrier K
                          ==> ff g (x,t) =
                              (left_coset Gm g x,ring_add K t (c g x))) /\
                 (!g h x. g IN group_carrier Gm /\ h IN group_carrier Gm /\
                          x IN X
                          ==> c (group_mul Gm g h) x =
                              ring_add K (c h x) (c g (left_coset Gm h x)))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV
        [RIGHT_IMP_EXISTS_THM])
          THEN
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:A->(A->bool)->R` (LABEL_TAC "af")) THEN
      EXISTS_TAC `c:A->(A->bool)->R` THEN
      CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`g:A`; `h:A`; `x:A->bool`] THEN STRIP_TAC THEN
      UNDISCH_TAC
       `group_homomorphism (Gm,symmetric_group ((X:(A->bool)->bool) CROSS
          ring_carrier (K:R ring))) (ff:A->(A->bool)#R->(A->bool)#R)` THEN
      REWRITE_TAC[group_homomorphism; SYMMETRIC_GROUP] THEN STRIP_TAC THEN
      SUBGOAL_THEN `left_coset Gm h x IN (X:(A->bool)->bool)` ASSUME_TAC THENL
       [UNDISCH_TAC `(x:A->bool) IN X` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `group_mul Gm (h:A) b` THEN
        ASM_SIMP_TAC[GROUP_MUL; LEFT_COSET_LEFT_COSET; SUBGROUP_OF_IMP_SUBSET];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(c:A->(A->bool)->R) h x IN ring_carrier K /\
        c g (left_coset Gm h x) IN ring_carrier K /\
        c (group_mul Gm g h) x IN ring_carrier K`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(ff:A->(A->bool)#R->(A->bool)#R) (group_mul Gm g h) (x,ring_0 K) =
        ff g (ff h (x,ring_0 K))`
      MP_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; RING_0; RING_ADD_LZERO; PAIR_EQ] THEN
      SIMP_TAC[]) in
  let pt_con = prove
     (`!G (K:R ring) X a b.
         G subgroup_of (special_linear_group integer_ring) /\
         (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) IN G /\
         X = {left_coset (special_linear_group integer_ring) g G | g |
              g IN group_carrier (special_linear_group integer_ring)} /\
         (!x. x IN X ==> a x IN ring_carrier K /\ b x IN ring_carrier K) /\
         (!x. x IN X
              ==> ring_add K (a x)
                   (a (left_coset (special_linear_group integer_ring) sl2_s x))
                     =
                  ring_0 K) /\
         (!x. x IN X
              ==> ring_add K (b x)
                   (ring_add K (b (left_coset (special_linear_group
                     integer_ring)
                      (group_mul (special_linear_group integer_ring) sl2_s
                        sl2_t)
                      x))
                    (b (left_coset (special_linear_group integer_ring)
                      (group_mul (special_linear_group integer_ring) sl2_s
                        sl2_t)
                      (left_coset (special_linear_group integer_ring)
                       (group_mul (special_linear_group integer_ring) sl2_s
                         sl2_t)
                       x)))) =
                  ring_0 K)
         ==> ?c. (!g x. g IN group_carrier (special_linear_group integer_ring)
           /\
                        x IN X
                        ==> c g x IN ring_carrier K) /\
                 (!g h x. g IN group_carrier (special_linear_group integer_ring)
                          /\ h IN group_carrier (special_linear_group
                            integer_ring)
                          /\ x IN X
                          ==> c (group_mul (special_linear_group integer_ring) g
                                 h) x =
                              ring_add K (c h x) (c g (left_coset
                                (special_linear_group integer_ring) h x))) /\
                 (!x. x IN X
                      ==> c sl2_s x = a x /\
                          c (group_mul (special_linear_group integer_ring) sl2_s
                             sl2_t) x = b x)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(ASSUME_TAC o SYM o check
          (is_eq o concl)) THEN
      MP_TAC(SPECL [`G:int^2^2->bool`; `X:(int^2^2->bool)->bool`] pt_IMF126_XF)
        THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "xf")] THEN
      STRIP_ASSUME_TAC SL2_S_T THEN
      SUBGOAL_THEN `(group_mul (special_linear_group integer_ring) sl2_s sl2_t)
        IN
          group_carrier (special_linear_group integer_ring)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      MP_TAC SL2_S_ST_RELATIONS THEN
      ASM_SIMP_TAC[pow2; pow3; GROUP_MUL_RID; GROUP_MUL] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul (special_linear_group integer_ring) (group_mul
           (special_linear_group integer_ring) (group_mul (special_linear_group
               integer_ring) sl2_s sl2_t) (group_mul (special_linear_group
                   integer_ring) sl2_s sl2_t)) (group_mul (special_linear_group
                       integer_ring) sl2_s sl2_t) = (ring_mat2 (--(&1)) (&0)
                         (&0)
                           (--(&1)):int^2^2)`
      ASSUME_TAC THENL
       [UNDISCH_TAC `group_mul (special_linear_group integer_ring) (group_mul
           (special_linear_group integer_ring) sl2_s sl2_t) (group_mul
               (special_linear_group integer_ring) (group_mul
                   (special_linear_group integer_ring) sl2_s sl2_t) (group_mul
                       (special_linear_group integer_ring) sl2_s sl2_t)) =
                           (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2)` THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!x. x IN (X:(int^2^2->bool)->bool)
            ==> left_coset (special_linear_group integer_ring) sl2_s (left_coset
                (special_linear_group integer_ring) sl2_s x) = x /\
                left_coset (special_linear_group integer_ring) (group_mul
                    (special_linear_group integer_ring) sl2_s sl2_t) (left_coset
                        (special_linear_group integer_ring) (group_mul
                            (special_linear_group integer_ring) sl2_s sl2_t)
                                (left_coset (special_linear_group integer_ring)
                                (group_mul (special_linear_group integer_ring)
                                sl2_s sl2_t) x)) = x`
      (LABEL_TAC "rel") THENL
       [X_GEN_TAC `x:int^2^2->bool` THEN DISCH_TAC THEN
        USE_THEN "xf" (MP_TAC o SPEC `x:int^2^2->bool`) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
        ALL_TAC] THEN
      ABBREV_TAC
       `s = \p:(int^2^2->bool)#R.
              if p IN (X:(int^2^2->bool)->bool) CROSS ring_carrier (K:R ring)
              then (left_coset (special_linear_group integer_ring) sl2_s (FST
                  p),ring_add K (SND p) ((a:(int^2^2->bool)->R) (FST p)))
              else p` THEN
      ABBREV_TAC
       `r = \p:(int^2^2->bool)#R.
              if p IN (X:(int^2^2->bool)->bool) CROSS ring_carrier (K:R ring)
              then (left_coset (special_linear_group integer_ring) (group_mul
                  (special_linear_group integer_ring) sl2_s sl2_t) (FST p),
                    ring_add K (SND p) ((b:(int^2^2->bool)->R) (FST p)))
              else p` THEN
      SUBGOAL_THEN
       `(!x t. x IN X /\ t IN ring_carrier K
               ==> (s:(int^2^2->bool)#R->(int^2^2->bool)#R) (x,t) =
                   (left_coset (special_linear_group integer_ring) sl2_s x,
                    ring_add K t (a x)) /\
                   (r:(int^2^2->bool)#R->(int^2^2->bool)#R) (x,t) =
                   (left_coset (special_linear_group integer_ring) (group_mul
                       (special_linear_group integer_ring) sl2_s sl2_t)
                         x,ring_add
                           K t (b x))) /\
        (!p. ~(p IN X CROSS ring_carrier K) ==> s p = p /\ r p = p)`
      STRIP_ASSUME_TAC THENL
       [MAP_EVERY EXPAND_TAC ["s"; "r"] THEN SIMP_TAC[IN_CROSS]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!p. (s:(int^2^2->bool)#R->(int^2^2->bool)#R) (s p) = p /\
            (r:(int^2^2->bool)#R->(int^2^2->bool)#R) (r (r p)) = p /\
            (p IN X CROSS ring_carrier K
             ==> s p IN X CROSS ring_carrier K /\ r p IN X CROSS ring_carrier
               K)`
      (LABEL_TAC "sr") THENL
       [REWRITE_TAC[FORALL_PAIR_THM] THEN
        MAP_EVERY X_GEN_TAC [`x:int^2^2->bool`; `t:R`] THEN
        ASM_CASES_TAC `(x:int^2^2->bool) IN X /\ (t:R) IN ring_carrier K` THENL
         [ALL_TAC; ASM_SIMP_TAC[IN_CROSS]] THEN
        FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN SUBGOAL_THEN `left_coset
            (special_linear_group integer_ring) sl2_s (x:int^2^2->bool) IN
                (X:(int^2^2->bool)->bool) /\ left_coset (special_linear_group
                    integer_ring) (group_mul (special_linear_group integer_ring)
                        sl2_s sl2_t) x IN X /\ left_coset (special_linear_group
                            integer_ring) (group_mul (special_linear_group
                                integer_ring) sl2_s sl2_t) (left_coset
                                (special_linear_group integer_ring) (group_mul
                                (special_linear_group integer_ring) sl2_s sl2_t)
                                x) IN X` STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[GROUP_MUL]; REMOVE_THEN "xf" (K ALL_TAC)] THEN
        SUBGOAL_THEN `ring_add (K:R ring) (t:R)
            ((a:(int^2^2->bool)->R) x) IN ring_carrier K /\
            ring_add (K:R ring) (t:R) ((b:(int^2^2->bool)->R) x) IN
            ring_carrier K` STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
        SUBGOAL_THEN `ring_add (K:R ring) (ring_add K (t:R)
            ((b:(int^2^2->bool)->R) x)) (b (left_coset (special_linear_group
                integer_ring) (group_mul (special_linear_group integer_ring)
                  sl2_s
                    sl2_t) (x:int^2^2->bool))) IN ring_carrier K` ASSUME_TAC
                      THENL
                        [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
        ASM_SIMP_TAC[IN_CROSS; RING_ADD; PAIR_EQ] THEN
        ASM_SIMP_TAC[GSYM RING_ADD_ASSOC; RING_ADD; RING_ADD_RZERO];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `s IN group_carrier (symmetric_group (X CROSS ring_carrier K)) /\
        r IN group_carrier (symmetric_group (X CROSS ring_carrier K)) /\
        group_pow (symmetric_group (X CROSS ring_carrier K))
         (s:(int^2^2->bool)#R->(int^2^2->bool)#R) 2 =
        group_id (symmetric_group (X CROSS ring_carrier K)) /\
        group_pow (symmetric_group (X CROSS ring_carrier K))
         (r:(int^2^2->bool)#R->(int^2^2->bool)#R) 3 =
        group_id (symmetric_group ((X:(int^2^2->bool)->bool) CROSS
                                   ring_carrier (K:R ring)))`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[pow2; pow3; SYMMETRIC_GROUP; IN_ELIM_THM; FUN_EQ_THM; o_THM;
                    I_THM] THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC PERMUTES_INVOLUTION THEN ASM_SIMP_TAC[];
          MATCH_MP_TAC PERMUTES_BIJECTIONS THEN
          EXISTS_TAC `\p. (r:(int^2^2->bool)#R->(int^2^2->bool)#R) (r p)` THEN
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`symmetric_group ((X:(int^2^2->bool)->bool) CROSS ring_carrier (K:R
           ring))`;
        `s:(int^2^2->bool)#R->(int^2^2->bool)#R`;
        `r:(int^2^2->bool)#R->(int^2^2->bool)#R`]
       SL2_INTEGER_HOMOMORPHISM_EXISTS_S_ST) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN
       `ff:int^2^2->(int^2^2->bool)#R->(int^2^2->bool)#R` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
          `G:int^2^2->bool`; `K:R ring`;
                     `X:(int^2^2->bool)->bool`;
                     `ff:int^2^2->(int^2^2->bool)#R->(int^2^2->bool)#R`]
       pt_IMF126_AFFCL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
          `G:int^2^2->bool`; `K:R ring`;
                     `X:(int^2^2->bool)->bool`;
                     `ff:int^2^2->(int^2^2->bool)#R->(int^2^2->bool)#R`]
       pt_IMF126_COC) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
                               ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC SL2_INTEGER_INDUCT_S_ST THEN BETA_TAC THEN REPEAT CONJ_TAC
            THENL
         [EXISTS_TAC `a:(int^2^2->bool)->R` THEN ASM_SIMP_TAC[];
          EXISTS_TAC `b:(int^2^2->bool)->R` THEN ASM_SIMP_TAC[];
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:int^2^2->(int^2^2->bool)->R`
       (CONJUNCTS_THEN2 (LABEL_TAC "cm")
         (CONJUNCTS_THEN2 (LABEL_TAC "ca") (LABEL_TAC "cc")))) THEN
      SUBGOAL_THEN
       `!y. y IN X
            ==> (c:int^2^2->(int^2^2->bool)->R) sl2_s y = a y /\
                c (group_mul (special_linear_group integer_ring) sl2_s sl2_t) y
                  =
                    (b:(int^2^2->bool)->R) y`
      (LABEL_TAC "c1") THENL
       [X_GEN_TAC `y:int^2^2->bool` THEN DISCH_TAC THEN REMOVE_THEN "cc" (K
           ALL_TAC) THEN
        USE_THEN "ca" (fun th ->
          MP_TAC(SPECL [`sl2_s`; `y:int^2^2->bool`; `ring_0 (K:R ring)`] th)
            THEN
          MP_TAC(SPECL [`group_mul (special_linear_group integer_ring) sl2_s
              sl2_t`; `y:int^2^2->bool`; `ring_0 (K:R ring)`] th)) THEN
        REMOVE_THEN "ca" (K ALL_TAC) THEN ASM_SIMP_TAC[RING_0; RING_ADD_LZERO;
            PAIR_EQ];
        ALL_TAC] THEN
      EXISTS_TAC `c:int^2^2->(int^2^2->bool)->R` THEN ASM_REWRITE_TAC[]) in
  let pt_pe_ids = prove
   (`!x y:int^2^2.
       x IN group_carrier(special_linear_group integer_ring) /\
       y IN group_carrier(special_linear_group integer_ring)
       ==> group_mul (special_linear_group integer_ring)
             (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))
             (group_mul (special_linear_group integer_ring) x y) =
           group_mul (special_linear_group integer_ring) x
             (group_mul (special_linear_group integer_ring)
               (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) y) /\
           group_mul (special_linear_group integer_ring)
             (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))
             (group_mul (special_linear_group integer_ring) x y) =
           group_mul (special_linear_group integer_ring)
             (group_mul (special_linear_group integer_ring)
               (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x) y /\
           group_mul (special_linear_group integer_ring) x y =
           group_mul (special_linear_group integer_ring)
             (group_mul (special_linear_group integer_ring)
               (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x)
             (group_mul (special_linear_group integer_ring)
               (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) y) /\
           group_mul (special_linear_group integer_ring)
             (group_mul (special_linear_group integer_ring)
               (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x)
             (group_mul (special_linear_group integer_ring)
               (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))
               (group_inv (special_linear_group integer_ring) x)) =
           group_id (special_linear_group integer_ring) /\
           x = group_mul (special_linear_group integer_ring)
                 (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))
                 (group_mul (special_linear_group integer_ring)
                   (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x)`,
    REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
      IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
             RING_MAT2_EQ] THEN
    CONV_TAC INT_RING) in
  let pt_pe_sub = prove
   (`!G:int^2^2->bool.
       G subgroup_of special_linear_group integer_ring
       ==> {x | x IN G \/
                x IN group_carrier(special_linear_group integer_ring) /\
                group_mul (special_linear_group integer_ring)
                  (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x IN G}
           subgroup_of special_linear_group integer_ring`,
    GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:int^2^2` THEN STRIP_TAC THENL
       [DISJ1_TAC THEN ASM_SIMP_TAC[];
        DISJ2_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
        SUBGOAL_THEN
         `group_mul (special_linear_group integer_ring)
            (ring_mat2 (--(&1)) (&0) (&0) (--(&1)))
            (group_inv (special_linear_group integer_ring) x) =
          group_inv (special_linear_group integer_ring)
            (group_mul (special_linear_group integer_ring)
              (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) (x:int^2^2))`
         SUBST1_TAC THENL
         [CONV_TAC SYM_CONV THEN
          ASM_SIMP_TAC[GROUP_LINV_EQ; GROUP_MUL; GROUP_INV;
                       CONJUNCT1 pt_pe_neg] THEN
          MP_TAC(ISPECL [`x:int^2^2`; `x:int^2^2`] pt_pe_ids) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(fun th -> REWRITE_TAC[el 3 (CONJUNCTS th)]);
          ASM_SIMP_TAC[]]];
      MAP_EVERY X_GEN_TAC [`x:int^2^2`; `y:int^2^2`] THEN STRIP_TAC THENL
       [DISJ1_TAC THEN ASM_SIMP_TAC[];
        DISJ2_TAC THEN ASM_SIMP_TAC[GROUP_MUL; (GEN_ALL (DISCH_ALL (el 0
          (CONJUNCTS (UNDISCH (SPEC_ALL pt_pe_ids))))))];
        DISJ2_TAC THEN ASM_SIMP_TAC[GROUP_MUL; (GEN_ALL (DISCH_ALL (el 1
          (CONJUNCTS (UNDISCH (SPEC_ALL pt_pe_ids))))))];
        DISJ1_TAC THEN
        MP_TAC(ISPECL [`x:int^2^2`; `y:int^2^2`] pt_pe_ids) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> ONCE_REWRITE_TAC[el 2 (CONJUNCTS th)]) THEN
        ASM_SIMP_TAC[]]]) in
  let pt_pe_mem = prove
   (`!G x:int^2^2.
       G subgroup_of special_linear_group integer_ring
       ==> (x IN group_carrier(subgroup_generated
                  (special_linear_group integer_ring)
                  (G UNION {ring_mat2 (--(&1)) (&0) (&0) (--(&1))})) <=>
            x IN G \/
            x IN group_carrier(special_linear_group integer_ring) /\
            group_mul (special_linear_group integer_ring)
              (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x IN G)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(G UNION {ring_mat2 (--(&1)) (&0) (&0) (--(&1))}) SUBSET
      group_carrier(special_linear_group integer_ring)`
    ASSUME_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SING_SUBSET; pt_pe_neg] THEN
      ASM_MESON_TAC[subgroup_of];
      ALL_TAC] THEN
    EQ_TAC THENL
     [SUBGOAL_THEN
       `group_carrier(subgroup_generated (special_linear_group integer_ring)
          (G UNION {ring_mat2 (--(&1)) (&0) (&0) (--(&1))})) SUBSET
        {x:int^2^2 | x IN G \/
             x IN group_carrier(special_linear_group integer_ring) /\
             group_mul (special_linear_group integer_ring)
               (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) x IN G}`
      MP_TAC THENL
       [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
        ASM_SIMP_TAC[pt_pe_sub] THEN
        REWRITE_TAC[SUBSET; IN_UNION; IN_SING; IN_ELIM_THM] THEN
        GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        DISJ2_TAC THEN REWRITE_TAC[pt_pe_neg] THEN
        ASM_SMT_TAC[subgroup_of];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
      STRIP_TAC THENL
       [MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN ASM_REWRITE_TAC[IN_UNION];
        MP_TAC(ISPECL [`x:int^2^2`; `x:int^2^2`] pt_pe_ids) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> ONCE_REWRITE_TAC[el 4 (CONJUNCTS th)]) THEN
        MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                       `G UNION {ring_mat2 (--(&1)) (&0) (&0)
                         (--(&1)):int^2^2}`]
               SUBGROUP_SUBGROUP_GENERATED) THEN
        REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
        ASM_REWRITE_TAC[IN_UNION; IN_SING]]]) in
  let mlt_can = prove
   (`!G h x y:A.
       h subgroup_of G /\ x IN group_carrier G /\ y IN group_carrier G
       ==> (x IN h ==> (group_mul G x y IN h <=> y IN h)) /\
           (y IN h ==> (group_mul G x y IN h <=> x IN h))`,
    (* Library/grouptheory.ml *)
    ACCEPT_TAC IN_SUBGROUP_MUL_CANCEL) in
  let mlt_ext = prove
   (`!G G' (V:B group) (psi:int^2^2->B).
       G subgroup_of special_linear_group integer_ring /\
       group_carrier(subgroup_generated (special_linear_group integer_ring)
         (G UNION {ring_mat2 (--(&1)) (&0) (&0) (--(&1))})) = G' /\
       group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) G, V) psi
       ==> group_homomorphism
             (subgroup_generated (special_linear_group integer_ring) G', V)
             (RESTRICTION G'
               (\g. if g IN G then psi g
                    else psi (group_mul (special_linear_group integer_ring)
                               (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) g)))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(G':int^2^2->bool) subgroup_of special_linear_group
      integer_ring`
    ASSUME_TAC THENL [ASM_MESON_TAC[SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
    ASSUM_LIST(fun ths ->
      let cs = mapfilter (MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) ths @
               tl(CONJUNCTS SUBGROUP_GENERATED) in
      RULE_ASSUM_TAC(REWRITE_RULE cs) THEN REWRITE_TAC cs) THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION]
       THEN
      MP_TAC(ISPECL [`G:int^2^2->bool`; `x:int^2^2`] pt_pe_mem) THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`x:int^2^2`; `y:int^2^2`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; IN_SUBGROUP_MUL] THEN
      SUBGOAL_THEN
       `(x:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
        (y:int^2^2) IN group_carrier(special_linear_group integer_ring)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL [`G:int^2^2->bool`; `y:int^2^2`] pt_pe_mem) THEN
      MP_TAC(ISPECL [`G:int^2^2->bool`; `x:int^2^2`] pt_pe_mem) THEN
      MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                     `G:int^2^2->bool`; `x:int^2^2`; `y:int^2^2`] mlt_can) THEN
      ASM_CASES_TAC `(x:int^2^2) IN G` THEN ASM_CASES_TAC `(y:int^2^2) IN G`
        THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`x:int^2^2`; `y:int^2^2`] pt_pe_ids) THEN
      ASM_REWRITE_TAC[] THENL
       [DISCH_THEN(K ALL_TAC) THEN ASM_SIMP_TAC[];
        DISCH_THEN(fun th -> ONCE_REWRITE_TAC[el 0 (CONJUNCTS th)]) THEN
        ASM_SIMP_TAC[];
        DISCH_THEN(fun th -> ONCE_REWRITE_TAC[el 1 (CONJUNCTS th)]) THEN
        ASM_SIMP_TAC[];
        DISCH_THEN(fun th -> ONCE_REWRITE_TAC[el 2 (CONJUNCTS th)]) THEN
        ASM_SIMP_TAC[IN_SUBGROUP_MUL]]]) in
  let mlt_castin = prove
   (`!(r:R ring) M (H:int->bool) (y:int^2^2->int).
       H subgroup_of unit_group(integer_mod_ring M) /\
       y IN group_carrier(FST(cohcarrier_h1 M H (ring_module integer_ring)))
       ==> RESTRICTION (cohcarrier_gamma_h M H) (\g. ring_of_int r (y g)) IN
           group_carrier(FST(cohcarrier_h1 M H (ring_module r)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP COHCARRIER_GAMMA_H_SUBGROUP) THEN
    MP_TAC(ISPECL [`integer_ring`; `M:num`; `H:int->bool`;
                   `ring_module integer_ring`] CARRIER_COHCARRIER_H1) THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                   `ring_module (r:R ring)`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 th])) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o check (is_conj o concl)) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                SUBSET; FORALL_IN_IMAGE; INTEGER_RING; IN_UNIV] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; RING_OF_INT; IN_SUBGROUP_MUL; RING_OF_INT_ADD]) in
  let mlt_span = prove
   (`!(r:R ring) M (H:int->bool) (Z:A->bool) (a:A->R) (y:A->int^2^2->int).
       H subgroup_of unit_group(integer_mod_ring M) /\ FINITE Z /\
       (!z. z IN Z ==> a z IN ring_carrier r /\
                       y z IN group_carrier
                         (FST(cohcarrier_h1 M H (ring_module integer_ring))))
       ==> RESTRICTION (cohcarrier_gamma_h M H)
             (\g. ring_sum r Z (\z. ring_mul r (a z) (ring_of_int r (y z g))))
           IN module_span r (cohcarrier_h1 M H (ring_module r))
                {RESTRICTION (cohcarrier_gamma_h M H)
                   (\g. ring_of_int r ((u:int^2^2->int) g)) | u |
                 u IN group_carrier
                        (FST(cohcarrier_h1 M H (ring_module integer_ring)))}`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `S0 = {RESTRICTION (cohcarrier_gamma_h M H)
                   (\g. ring_of_int (r:R ring) ((u:int^2^2->int) g)) | u |
                 u IN group_carrier
                        (FST(cohcarrier_h1 M H (ring_module integer_ring)))}`
                            THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN
     `module_span r (cohcarrier_h1 M H (ring_module r)) S0 subgroup_of
        FST(cohcarrier_h1 M H (ring_module (r:R ring))) /\
      (!c v. c IN ring_carrier r /\
             v IN module_span r (cohcarrier_h1 M H (ring_module r)) S0
             ==> SND(cohcarrier_h1 M H (ring_module r)) c v IN
                 module_span r (cohcarrier_h1 M H (ring_module r)) S0) /\
      S0 SUBSET module_span r (cohcarrier_h1 M H (ring_module r)) S0`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`;
        `FST(cohcarrier_h1 M H (ring_module (r:R ring))),
         SND(cohcarrier_h1 M H (ring_module (r:R ring)))`;
        `S0:(int^2^2->R)->bool`] SUBMODULE_MODULE_SPAN) THEN
      MP_TAC(ISPECL [`r:R ring`;
        `FST(cohcarrier_h1 M H (ring_module (r:R ring)))`;
        `SND(cohcarrier_h1 M H (ring_module (r:R ring)))`;
        `S0:(int^2^2->R)->bool`] MODULE_SPAN_SUPERSET) THEN
      REWRITE_TAC[submodule] THEN REWRITE_TAC[PAIR] THEN
      ASM_SIMP_TAC[MODULE_COHCARRIER_H1; MODULE_RING_MODULE] THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
      CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      EXPAND_TAC "S0" THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      ASM_SIMP_TAC[mlt_castin];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`Z:A->bool`,`Z:A->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[RING_SUM_CLAUSES] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN REWRITE_TAC[opth];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`z:A`; `Z:A->bool`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL; RING_OF_INT] THEN
    SUBGOAL_THEN
     `group_mul (FST(cohcarrier_h1 M H (ring_module (r:R ring))))
        (SND(cohcarrier_h1 M H (ring_module r)) ((a:A->R) z)
          (RESTRICTION (cohcarrier_gamma_h M H)
            (\g. ring_of_int r ((y:A->int^2^2->int) z g))))
        (RESTRICTION (cohcarrier_gamma_h M H)
           (\g. ring_sum r Z (\z. ring_mul r (a z) (ring_of_int r (y z g)))))
      IN module_span r (cohcarrier_h1 M H (ring_module r)) S0`
    MP_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      EXPAND_TAC "S0" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `(y:A->int^2^2->int) z` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[opth] THEN
      MATCH_MP_TAC(MESON[] `(x:int^2^2->R) = y ==> x IN s ==> y IN s`) THEN
      REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN GEN_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[]]) in
  let mlt_tors = prove
   (`!(G:int^2^2->bool) G' (K:R ring) (psi:int^2^2->R) ph.
       G subgroup_of (special_linear_group integer_ring) /\ G' subgroup_of
         (special_linear_group integer_ring) /\
       (!y. y IN G' <=>
            y IN G \/
            y IN group_carrier (special_linear_group integer_ring) /\
            group_mul (special_linear_group integer_ring) (ring_mat2 (--(&1))
              (&0) (&0) (--(&1))) y IN G) /\
       group_homomorphism
        (subgroup_generated (special_linear_group integer_ring) G',
          FST(ring_module K)) psi /\
       psi (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) = ring_0 K /\
       (!g. g IN G ==> psi g = ph g) /\
       (!g. g IN G /\ (?k. 0 < k /\ group_pow (special_linear_group
         integer_ring) g k = group_id (special_linear_group integer_ring))
            ==> ph g = ring_0 K)
       ==> !g. g IN G' /\ (?k. 0 < k /\ group_pow (special_linear_group
         integer_ring) g k = group_id (special_linear_group integer_ring))
               ==> psi g = ring_0 K`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `g:int^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC))
      THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`g:int^2^2`; `k:num`] pt_tneg) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(ph:int^2^2->R) (group_mul (special_linear_group integer_ring)
       (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) g) =
      ring_0 K` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    STRIP_ASSUME_TAC(CONJUNCT1 pt_pe_neg) THEN
    STRIP_ASSUME_TAC(CONJUNCT1(CONJUNCT2 pt_pe_neg)) THEN
    SUBGOAL_THEN
     `g = group_mul (special_linear_group integer_ring) (ring_mat2 (--(&1))
       (&0) (&0) (--(&1)))
           (group_mul (special_linear_group integer_ring) (ring_mat2 (--(&1))
             (&0) (&0) (--(&1))) g):int^2^2`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LID]; ALL_TAC]
      THEN
    UNDISCH_TAC `group_homomorphism
        (subgroup_generated (special_linear_group integer_ring) G',
          FST(ring_module K))
        (psi:int^2^2->R)` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP]
      THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2`;
      `group_mul (special_linear_group integer_ring) (ring_mat2 (--(&1)) (&0)
        (&0) (--(&1))) g:int^2^2`] o
      CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBGROUP_ID]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0]) in
  let mlt_agree2 =
    let ringid = RING_RULE
     `!(K:R ring) a b c d.
        a IN ring_carrier K /\ b IN ring_carrier K /\ c IN ring_carrier K /\
        d IN ring_carrier K
        ==> ring_sub K (ring_add K a b) (ring_add K c d) =
            ring_add K (ring_sub K a c) (ring_sub K b d)` in
    prove
   (`!G X (K:R ring) (c1:int^2^2->(int^2^2->bool)->R) c2.
       G subgroup_of special_linear_group integer_ring /\
       (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) IN G /\
       X = {left_coset (special_linear_group integer_ring) y G | y |
            y IN group_carrier (special_linear_group integer_ring)} /\
       (!g x. g IN group_carrier (special_linear_group integer_ring) /\ x IN X
              ==> c1 g x IN ring_carrier K /\ c2 g x IN ring_carrier K) /\
       (!g h x. g IN group_carrier (special_linear_group integer_ring) /\
                h IN group_carrier (special_linear_group integer_ring) /\ x IN X
                ==> c1 (group_mul (special_linear_group integer_ring) g h) x =
                    ring_add K (c1 h x)
                     (c1 g (left_coset (special_linear_group integer_ring) h
                         x)) /\
                    c2 (group_mul (special_linear_group integer_ring) g h) x =
                    ring_add K (c2 h x)
                     (c2 g (left_coset (special_linear_group integer_ring) h
                         x))) /\
       (!x. x IN X
            ==> c1 sl2_s x = c2 sl2_s x /\
                c1 (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
                    x =
                c2 (group_mul (special_linear_group integer_ring) sl2_s sl2_t)
                    x)
       ==> !g x. g IN group_carrier (special_linear_group integer_ring) /\ x
           IN X
                 ==> c1 g x = c2 g x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `X:(int^2^2->bool)->bool`; `K:R ring`;
      `\(g:int^2^2) (x:int^2^2->bool). (&0:int)`;
      `\(g:int^2^2) (x:int^2^2->bool). ring_sub (K:R ring)
         ((c1:int^2^2->(int^2^2->bool)->R) g x) (c2 g x)`] pt_agree) THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `X:(int^2^2->bool)->bool`]
      pt_IMF126_XF) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ANTS_TAC THENL
     [REWRITE_TAC[INTEGER_RING; INT_ADD_LID;
                  GSYM(CONJUNCT1 RING_OF_INT_CLAUSES)] THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_REFL] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      TRY(MATCH_MP_TAC ringid) THEN
      ASM_MESON_TAC[RING_SUB_REFL; SL2_S_T; GROUP_MUL];
      REWRITE_TAC[GSYM(CONJUNCT1 RING_OF_INT_CLAUSES)] THEN
      DISCH_TAC THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`g:int^2^2`; `x:int^2^2->bool`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0]]) in
  let mlt_pieceS = prove
   (`!(K:R ring) (X:A->bool) f (a:A->R).
       FINITE X /\ (!w. w IN X ==> f w IN X /\ f (f w) = w) /\
       (!w. w IN X ==> a w IN ring_carrier K /\
                       ring_add K (a w) (a (f w)) = ring_0 K /\
                       (f w = w ==> a w = ring_0 K))
       ==> ?Z (e:A->A->int).
             FINITE Z /\ Z SUBSET X /\
             (!z w. z IN Z /\ w IN X ==> e z w + e z (f w) = &0) /\
             (!w. w IN X
                  ==> a w = ring_sum K Z
                              (\z. ring_mul K (a z) (ring_of_int K (e z w))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z:A. (@y. y IN {z, f z}) = z \/ (@y. y IN {z, f z}) = f z`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `(@y:A. y IN {z, f z}) IN {z, f z}` MP_TAC THENL
       [CONV_TAC SELECT_CONV THEN EXISTS_TAC `z:A` THEN REWRITE_TAC[IN_INSERT];
        REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN X
          ==> ring_sum K {z | z IN X /\ ~(z = (@y. y IN {z, (f:A->A) z}))}
               (\z. if w = z then (a:A->R) z
                    else if w = (@y. y IN {z, f z}) then ring_neg K (a z)
                    else ring_0 K) = a w`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`K:R ring`; `X:A->bool`; `\w:A. {w, (f:A->A) w}`;
                     `a:A->R`; `w:A`] mlt_orbdec) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      CONJ_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THENL
       [ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN
        X_GEN_TAC `y:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[INSERT_AC];
        ASM_CASES_TAC `(f:A->A) x = x` THENL
         [ASM_REWRITE_TAC[INSERT_INSERT] THEN
          ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                       NOT_IN_EMPTY; RING_ADD_RZERO; RING_0];
          SUBGOAL_THEN `~(x = (f:A->A) x)` ASSUME_TAC THENL
           [ASM_MESON_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN `(a:A->R) x IN ring_carrier K /\
                        a ((f:A->A) x) IN ring_carrier K /\
                        ring_add K (a x) (a (f x)) = ring_0 K`
          STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
          SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
          ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
          SIMP_TAC[RING_ADD_RZERO; ASSUME `(a:A->R) ((f:A->A) x) IN
              ring_carrier K`]
          THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`{z | z IN X /\ ~(z = (@y. y IN {z, (f:A->A) z}))}`;
      `\z w:A. if w = z then &1
               else if w = (@y. y IN {z, (f:A->A) z}) then -- &1 else (&0:int)`]
    THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `X:A->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      SET_TAC[];
      MAP_EVERY X_GEN_TAC [`z:A`; `w:A`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(@y. y IN {z, (f:A->A) z}) = f z` SUBST_ALL_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `w:A = z` THEN ASM_REWRITE_TAC[] THENL
       [ASM_MESON_TAC[INT_ARITH `&1 + -- &1:int = &0`]; ALL_TAC] THEN
      ASM_CASES_TAC `w:A = (f:A->A) z` THEN ASM_REWRITE_TAC[] THENL
       [ASM_SMT_TAC[INT_ARITH `-- &1 + &1:int = &0`]; ALL_TAC] THEN
      SUBGOAL_THEN `~((f:A->A) w = z) /\ ~(f w = f z)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
      X_GEN_TAC `w:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV
        [GSYM(MATCH_MP th (ASSUME `(w:A) IN X`))]) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:A` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(a:A->R) z IN ring_carrier K` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `w:A = z` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `w:A = (@y. y IN {z, (f:A->A) z})` THEN ASM_REWRITE_TAC[]
          THEN
      MAP_EVERY (fun i -> REWRITE_TAC[GSYM(el i (CONJUNCTS
          RING_OF_INT_CLAUSES))])
        [2; 1; 0] THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RNEG; RING_MUL_RZERO; RING_1]]) in
  let mlt_pieceU = prove
   (`!(K:R ring) (X:A->bool) f (a:A->R).
       FINITE X /\ (!w. w IN X ==> f w IN X /\ f (f (f w)) = w) /\
       (!w. w IN X ==> a w IN ring_carrier K /\
                       ring_add K (ring_add K (a w) (a (f w))) (a (f (f w))) =
                       ring_0 K /\
                       (f w = w ==> a w = ring_0 K))
       ==> ?Z (e:A->A->int).
             FINITE Z /\ Z SUBSET X /\
             (!z w. z IN Z /\ w IN X
                    ==> e z w + e z (f w) + e z (f (f w)) = &0) /\
             (!w. w IN X
                  ==> a w = ring_sum K Z
                              (\z. ring_mul K (a z) (ring_of_int K (e z w))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z:A. (@y. y IN {z, f z, f (f z)}) = z \/
            (@y. y IN {z, f z, f (f z)}) = f z \/
            (@y. y IN {z, f z, f (f z)}) = f (f z)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `(@y:A. y IN {z, f z, f (f z)}) IN {z, f z, f (f z)}`
      MP_TAC THENL
       [CONV_TAC SELECT_CONV THEN EXISTS_TAC `z:A` THEN REWRITE_TAC[IN_INSERT];
        REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN X
          ==> ring_sum K
               {z | z IN X /\ ~(z = (@y. y IN {z, (f:A->A) z, f (f z)}))}
               (\z. if w = z then (a:A->R) z
                    else if w = (@y. y IN {z, f z, f (f z)})
                    then ring_neg K (a z)
                    else ring_0 K) = a w`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`K:R ring`; `X:A->bool`;
                     `\w:A. {w, (f:A->A) w, f (f w)}`;
                     `a:A->R`; `w:A`] mlt_orbdec) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      CONJ_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THENL
       [ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN
        X_GEN_TAC `y:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[INSERT_AC];
        ASM_CASES_TAC `(f:A->A) x = x` THENL
         [ASM_REWRITE_TAC[INSERT_INSERT] THEN
          ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                       NOT_IN_EMPTY; RING_ADD_RZERO; RING_0];
          SUBGOAL_THEN `~(x = (f:A->A) x) /\ ~(f (f x) = x) /\ ~(x = f (f x)) /\
                        ~(f x = f (f x))` STRIP_ASSUME_TAC THENL
           [SUBGOAL_THEN `(f:A->A) (f (f x)) = x` MP_TAC THENL
             [ASM_MESON_TAC[]; ALL_TAC] THEN
            UNDISCH_TAC `~((f:A->A) x = x)` THEN MESON_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN `(a:A->R) x IN ring_carrier K /\
                        a ((f:A->A) x) IN ring_carrier K /\
                        a (f (f x)) IN ring_carrier K /\
                        ring_add K (ring_add K (a x) (a (f x))) (a (f (f x))) =
                        ring_0 K`
          STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
          SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
          ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
          ASM_SIMP_TAC[RING_ADD_RZERO; RING_ADD_ASSOC]]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`{z | z IN X /\ ~(z = (@y. y IN {z, (f:A->A) z, f (f z)}))}`;
      `\z w:A. if w = z then &1
               else if w = (@y. y IN {z, (f:A->A) z, f (f z)}) then -- &1
               else (&0:int)`]
    THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `X:A->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      SET_TAC[];
      MAP_EVERY X_GEN_TAC [`z:A`; `w:A`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(f:A->A) z IN X /\ f (f z) IN X /\ f w IN X /\
                    f (f w) IN X /\ f (f (f z)) = z /\ f (f (f w)) = w /\
                    f (f (f (f z))) = f z`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~((f:A->A) z = z)` ASSUME_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `~(z:A = (@y. y IN {z, (f:A->A) z, f (f z)}))` THEN
        ASM_REWRITE_TAC[INSERT_INSERT; IN_SING; SELECT_REFL];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(z:A = f z) /\ ~((f:A->A) (f z) = z) /\ ~(z = f (f z)) /\
                    ~(f (f z) = f z) /\ ~(f z = f (f z))` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `~((f:A->A) z = z)` THEN
        UNDISCH_TAC `(f:A->A) (f (f z)) = z` THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `!v:A. v IN X ==> ((f:A->A) v = z <=> v = f (f z)) /\
                                     (f v = f z <=> v = z) /\
                                     (f v = f (f z) <=> v = f z)`
      ASSUME_TAC THENL
       [X_GEN_TAC `v:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(f:A->A) (f (f v)) = v` MP_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `(f:A->A) (f (f z)) = z` THEN
        UNDISCH_TAC `(f:A->A) (f (f (f z))) = f z` THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(@y. y IN {z, (f:A->A) z, f (f z)}) = f z \/
                    (@y. y IN {z, (f:A->A) z, f (f z)}) = f (f z)` MP_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
      ASM_CASES_TAC `w:A = z` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `w:A = (f:A->A) z` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `w:A = (f:A->A) (f z)` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC INT_REDUCE_CONV;
      X_GEN_TAC `w:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV
        [GSYM(MATCH_MP th (ASSUME `(w:A) IN X`))]) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:A` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(a:A->R) z IN ring_carrier K` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `w:A = z` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `w:A = (@y. y IN {z, (f:A->A) z, f (f z)})` THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY (fun i -> REWRITE_TAC[GSYM(el i (CONJUNCTS
          RING_OF_INT_CLAUSES))])
        [2; 1; 0] THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RNEG; RING_MUL_RZERO; RING_1]]) in
  let mlt_lin = prove
   (`!(K:R ring) (X:(int^2^2->bool)->bool) (Z:A->bool) (c:A->R)
      (d:A->int^2^2->(int^2^2->bool)->int).
       FINITE Z /\ (!z. z IN Z ==> c z IN ring_carrier K) /\
       (!z g h x. z IN Z /\
                  g IN group_carrier (special_linear_group integer_ring) /\
                  h IN group_carrier (special_linear_group integer_ring) /\
                  x IN X
                  ==> d z (group_mul (special_linear_group integer_ring) g h)
                      x =
                      d z h x +
                      d z g (left_coset (special_linear_group integer_ring) h
                          x))
       ==> (!g x. ring_sum K Z (\z. ring_mul K (c z) (ring_of_int K (d z g x)))
                  IN ring_carrier K) /\
           (!g h x. g IN group_carrier (special_linear_group integer_ring) /\
                    h IN group_carrier (special_linear_group integer_ring) /\
                    x IN X
                    ==> ring_sum K Z
                         (\z. ring_mul K (c z) (ring_of_int K
                           (d z (group_mul (special_linear_group integer_ring)
                                  g h) x))) =
                        ring_add K
                         (ring_sum K Z
                           (\z. ring_mul K (c z) (ring_of_int K (d z h x))))
                         (ring_sum K Z
                           (\z. ring_mul K (c z) (ring_of_int K
                             (d z g (left_coset
                               (special_linear_group integer_ring) h x))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RING_SUM] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_SUM_ADD; RING_MUL; RING_OF_INT] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_OF_INT_ADD; RING_ADD_LDISTRIB; RING_OF_INT]) in
  let mlt_fin = prove
   (`!M (H:int->bool) G'.
       ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
       G' subgroup_of special_linear_group integer_ring /\
       cohcarrier_gamma_h M H SUBSET G'
       ==> FINITE {left_coset (special_linear_group integer_ring) y G' | y |
                   y IN group_carrier (special_linear_group integer_ring)}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `principal_congruence_subgroup M SUBSET cohcarrier_gamma_h M H`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_RING_MAT2;
                  IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
                  IN_COHCARRIER_GAMMA_H_MAT2] THEN
      MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `d rem &M = &1 rem &M` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[INT_REM_EQ]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[subgroup_of] o
        check (fun th -> concl th =
          `(H:int->bool) subgroup_of unit_group(integer_mod_ring M)`)) THEN
      REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_SUPERSET THEN
    EXISTS_TAC `principal_congruence_subgroup M` THEN
    ASM_SIMP_TAC[PRINCIPAL_CONGRUENCE_SUBGROUP; NORMAL_SUBGROUP_IMP_SUBGROUP;
                 SUBSET_REFL; INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP_PRODUCT] THEN
    ASM_MESON_TAC[SUBSET_TRANS]) in
  let mlt_core = prove
    (`!G (K:R ring) (psi:int^2^2->R).
       G subgroup_of special_linear_group integer_ring /\
       (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) IN G /\
       FINITE {left_coset (special_linear_group integer_ring) y G | y |
               y IN group_carrier (special_linear_group integer_ring)} /\
       group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) G,
          FST(ring_module K)) psi /\
       (!g. g IN G /\
            (?k. 0 < k /\
                 group_pow (special_linear_group integer_ring) g k =
                 group_id (special_linear_group integer_ring))
            ==> psi g = ring_0 K)
       ==> ?ZS ZU (a:(int^2^2->bool)->R) (b:(int^2^2->bool)->R)
             (dS:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int)
             (dU:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int).
             FINITE ZS /\ FINITE ZU /\
             (!z. z IN ZS ==> a z IN ring_carrier K) /\
             (!z. z IN ZU ==> b z IN ring_carrier K) /\
             (!z g h x.
                z IN ZS /\
                g IN group_carrier (special_linear_group integer_ring) /\
                h IN group_carrier (special_linear_group integer_ring) /\
                x IN {left_coset (special_linear_group integer_ring) y G | y |
                      y IN group_carrier (special_linear_group integer_ring)}
                ==> dS z (group_mul (special_linear_group integer_ring) g h) x =
                    dS z h x +
                    dS z g (left_coset (special_linear_group integer_ring) h
                        x)) /\
             (!z g h x.
                z IN ZU /\
                g IN group_carrier (special_linear_group integer_ring) /\
                h IN group_carrier (special_linear_group integer_ring) /\
                x IN {left_coset (special_linear_group integer_ring) y G | y |
                      y IN group_carrier (special_linear_group integer_ring)}
                ==> dU z (group_mul (special_linear_group integer_ring) g h) x =
                    dU z h x +
                    dU z g (left_coset (special_linear_group integer_ring) h
                        x)) /\
             (!h. h IN G
                  ==> psi h =
                      ring_add K
                       (ring_sum K ZS
                         (\z. ring_mul K (a z) (ring_of_int K (dS z h G))))
                       (ring_sum K ZU
                         (\z. ring_mul K (b z) (ring_of_int K (dU z h G)))))`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `X = {left_coset (special_linear_group integer_ring) y (G:int^2^2->bool)
         | y |
           y IN group_carrier (special_linear_group integer_ring)}` THEN
    STRIP_TAC THEN STRIP_ASSUME_TAC SL2_S_T THEN
    ABBREV_TAC `u = group_mul (special_linear_group integer_ring) sl2_s sl2_t`
        THEN
    SUBGOAL_THEN `(u:int^2^2) IN group_carrier (special_linear_group
        integer_ring)`
    ASSUME_TAC THENL [EXPAND_TAC "u" THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    MP_TAC SL2_S_ST_RELATIONS THEN
    ASM_SIMP_TAC[pow2; pow3; GROUP_MUL_RID; GROUP_MUL] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (special_linear_group integer_ring)
        (group_mul (special_linear_group integer_ring) u u) u =
      (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `X:(int^2^2->bool)->bool`] pt_IMF126_XF)
        THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "X" THEN REWRITE_TAC[];
      DISCH_THEN(LABEL_TAC "xf")] THEN
    SUBGOAL_THEN
     `!x. x IN (X:(int^2^2->bool)->bool)
          ==> left_coset (special_linear_group integer_ring) sl2_s
               (left_coset (special_linear_group integer_ring) sl2_s x) = x /\
              left_coset (special_linear_group integer_ring) u
               (left_coset (special_linear_group integer_ring) u
                 (left_coset (special_linear_group integer_ring) u x)) = x`
    (LABEL_TAC "rel") THENL
     [X_GEN_TAC `x:int^2^2->bool` THEN DISCH_TAC THEN
      USE_THEN "xf" (MP_TAC o SPEC `x:int^2^2->bool`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                   `G:int^2^2->bool`; `K:R ring`; `psi:int^2^2->R`;
                   `ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2`;
                   `sl2_s`; `u:int^2^2`] pt_rel) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MP_TAC pt_pe_neg THEN MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "r1") (CONJUNCTS_THEN2
      (LABEL_TAC "r2") (CONJUNCTS_THEN2 (LABEL_TAC "r3") (LABEL_TAC "r4"))))
          THEN
    MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                   `G:int^2^2->bool`; `K:R ring`; `psi:int^2^2->R`] pt_shap)
                       THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2
      (LABEL_TAC "c2") (LABEL_TAC "c3"))) THEN
    MP_TAC(ISPECL [`K:R ring`; `X:(int^2^2->bool)->bool`;
                   `left_coset (special_linear_group integer_ring) sl2_s`;
                   `\x. (psi:int^2^2->R)
                          (group_transfer_element
                            (special_linear_group integer_ring) sl2_s x)`]
                  mlt_pieceS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `w:int^2^2->bool` THEN
      DISCH_TAC THENL
       [USE_THEN "xf" (MP_TAC o SPEC `w:int^2^2->bool`) THEN
        USE_THEN "rel" (MP_TAC o SPEC `w:int^2^2->bool`) THEN ASM_SIMP_TAC[];
        USE_THEN "c1" (MP_TAC o SPECL [`sl2_s`; `w:int^2^2->bool`]) THEN
        USE_THEN "r1" (MP_TAC o SPEC `w:int^2^2->bool`) THEN
        USE_THEN "r3" (MP_TAC o SPEC `w:int^2^2->bool`) THEN ASM_SIMP_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `ZS:(int^2^2->bool)->bool`
        (X_CHOOSE_THEN `eS:(int^2^2->bool)->(int^2^2->bool)->int`
          (CONJUNCTS_THEN2 (LABEL_TAC "zs1") (CONJUNCTS_THEN2 (LABEL_TAC "zs2")
            (CONJUNCTS_THEN2 (LABEL_TAC "es") (LABEL_TAC "ds"))))))] THEN
    MP_TAC(ISPECL [`K:R ring`; `X:(int^2^2->bool)->bool`;
                   `left_coset (special_linear_group integer_ring) (u:int^2^2)`;
                   `\x. (psi:int^2^2->R)
                          (group_transfer_element
                            (special_linear_group integer_ring) u x)`]
                  mlt_pieceU) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `w:int^2^2->bool` THEN
      DISCH_TAC THENL
       [USE_THEN "xf" (MP_TAC o SPEC `w:int^2^2->bool`) THEN
        USE_THEN "rel" (MP_TAC o SPEC `w:int^2^2->bool`) THEN ASM_SIMP_TAC[];
        USE_THEN "c1" (MP_TAC o SPECL [`u:int^2^2`; `w:int^2^2->bool`]) THEN
        USE_THEN "r2" (MP_TAC o SPEC `w:int^2^2->bool`) THEN
        USE_THEN "r4" (MP_TAC o SPEC `w:int^2^2->bool`) THEN ASM_SIMP_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `ZU:(int^2^2->bool)->bool`
        (X_CHOOSE_THEN `eU:(int^2^2->bool)->(int^2^2->bool)->int`
          (CONJUNCTS_THEN2 (LABEL_TAC "zu1") (CONJUNCTS_THEN2 (LABEL_TAC "zu2")
            (CONJUNCTS_THEN2 (LABEL_TAC "eu") (LABEL_TAC "du"))))))] THEN
    SUBGOAL_THEN
     `(!z:int^2^2->bool. z IN ZS ==> z IN X) /\
      (!z:int^2^2->bool. z IN ZU ==> z IN X)`
    (CONJUNCTS_THEN2 (LABEL_TAC "zsx") (LABEL_TAC "zux")) THENL
     [USE_THEN "zs2" (MP_TAC o REWRITE_RULE[SUBSET]) THEN
      USE_THEN "zu2" (MP_TAC o REWRITE_RULE[SUBSET]) THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!z. z IN ZS
           ==> (psi:int^2^2->R) (group_transfer_element
                 (special_linear_group integer_ring) sl2_s z) IN
               ring_carrier K) /\
      (!z. z IN ZU
           ==> psi (group_transfer_element
                 (special_linear_group integer_ring) u z) IN ring_carrier K)`
    (CONJUNCTS_THEN2 (LABEL_TAC "as") (LABEL_TAC "au")) THENL
     [CONJ_TAC THEN X_GEN_TAC `z:int^2^2->bool` THEN DISCH_TAC THEN
      USE_THEN "c1" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN ZS
          ==> ?c:int^2^2->(int^2^2->bool)->int.
                (!g h x.
                   g IN group_carrier (special_linear_group integer_ring) /\
                   h IN group_carrier (special_linear_group integer_ring) /\
                   x IN X
                   ==> c (group_mul (special_linear_group integer_ring) g h) x =
                       c h x +
                       c g (left_coset (special_linear_group integer_ring) h
                           x)) /\
                (!x. x IN X
                     ==> c sl2_s x =
                         (eS:(int^2^2->bool)->(int^2^2->bool)->int) z x /\
                         c u x = &0)`
    MP_TAC THENL
     [X_GEN_TAC `z:int^2^2->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:int^2^2->bool`; `integer_ring`;
                     `X:(int^2^2->bool)->bool`;
                     `(eS:(int^2^2->bool)->(int^2^2->bool)->int) z`;
                     `\x:int^2^2->bool. &0:int`] pt_con) THEN
      ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV; INT_ADD_LID] THEN ANTS_TAC THENL
       [X_GEN_TAC `x:int^2^2->bool` THEN DISCH_TAC THEN
        USE_THEN "es" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MESON_TAC[]];
      DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
      DISCH_THEN(X_CHOOSE_THEN
        `dS:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int`
        (LABEL_TAC "dsp"))] THEN
    SUBGOAL_THEN
     `!z. z IN ZU
          ==> ?c:int^2^2->(int^2^2->bool)->int.
                (!g h x.
                   g IN group_carrier (special_linear_group integer_ring) /\
                   h IN group_carrier (special_linear_group integer_ring) /\
                   x IN X
                   ==> c (group_mul (special_linear_group integer_ring) g h) x =
                       c h x +
                       c g (left_coset (special_linear_group integer_ring) h
                           x)) /\
                (!x. x IN X
                     ==> c sl2_s x = &0 /\
                         c u x =
                         (eU:(int^2^2->bool)->(int^2^2->bool)->int) z x)`
    MP_TAC THENL
     [X_GEN_TAC `z:int^2^2->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:int^2^2->bool`; `integer_ring`;
                     `X:(int^2^2->bool)->bool`;
                     `\x:int^2^2->bool. &0:int`;
                     `(eU:(int^2^2->bool)->(int^2^2->bool)->int) z`] pt_con)
                         THEN
      ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV; INT_ADD_LID] THEN ANTS_TAC THENL
       [X_GEN_TAC `x:int^2^2->bool` THEN DISCH_TAC THEN
        USE_THEN "eu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MESON_TAC[]];
      DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
      DISCH_THEN(X_CHOOSE_THEN
        `dU:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int`
        (LABEL_TAC "dup"))] THEN
    SUBGOAL_THEN
     `(!z g h x.
         z IN ZS /\
         g IN group_carrier (special_linear_group integer_ring) /\
         h IN group_carrier (special_linear_group integer_ring) /\
         x IN X
         ==> (dS:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int) z
               (group_mul (special_linear_group integer_ring) g h) x =
             dS z h x +
             dS z g (left_coset (special_linear_group integer_ring) h x)) /\
      (!z g h x.
         z IN ZU /\
         g IN group_carrier (special_linear_group integer_ring) /\
         h IN group_carrier (special_linear_group integer_ring) /\
         x IN X
         ==> (dU:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int) z
               (group_mul (special_linear_group integer_ring) g h) x =
             dU z h x +
             dU z g (left_coset (special_linear_group integer_ring) h x))`
    (CONJUNCTS_THEN2 (LABEL_TAC "xs") (LABEL_TAC "xu")) THENL
     [CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [USE_THEN "dsp" (MP_TAC o SPEC `z:int^2^2->bool`) THEN ASM_SIMP_TAC[];
        USE_THEN "dup" (MP_TAC o SPEC `z:int^2^2->bool`) THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K:R ring`; `X:(int^2^2->bool)->bool`;
                   `ZS:(int^2^2->bool)->bool`;
                   `\z. (psi:int^2^2->R) (group_transfer_element
                          (special_linear_group integer_ring) sl2_s z)`;
                   `dS:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int`]
                  mlt_lin) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ls1") (LABEL_TAC "ls2"))] THEN
    MP_TAC(ISPECL [`K:R ring`; `X:(int^2^2->bool)->bool`;
                   `ZU:(int^2^2->bool)->bool`;
                   `\z. (psi:int^2^2->R) (group_transfer_element
                          (special_linear_group integer_ring) u z)`;
                   `dU:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int`]
                  mlt_lin) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lu1") (LABEL_TAC "lu2"))] THEN
    MAP_EVERY EXISTS_TAC
     [`ZS:(int^2^2->bool)->bool`; `ZU:(int^2^2->bool)->bool`;
      `\z. (psi:int^2^2->R) (group_transfer_element
             (special_linear_group integer_ring) sl2_s z)`;
      `\z. (psi:int^2^2->R) (group_transfer_element
             (special_linear_group integer_ring) u z)`;
      `dS:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int`;
      `dU:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int`] THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:int^2^2) IN group_carrier (special_linear_group
        integer_ring)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(h:int^2^2) IN G` THEN
      MP_TAC(ISPECL [`special_linear_group integer_ring:(int^2^2)group`;
                     `G:int^2^2->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(G:int^2^2->bool) IN X` ASSUME_TAC THENL
     [EXPAND_TAC "X" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `group_id (special_linear_group integer_ring):int^2^2` THEN
      ASM_SIMP_TAC[GROUP_ID; LEFT_COSET_ID; SUBGROUP_OF_IMP_SUBSET];
      ALL_TAC] THEN
    USE_THEN "c3" (fun th -> GEN_REWRITE_TAC LAND_CONV
      [GSYM(MATCH_MP th (ASSUME `(h:int^2^2) IN G`))]) THEN
    MP_TAC(ISPECL [`G:int^2^2->bool`; `X:(int^2^2->bool)->bool`; `K:R ring`;
      `\g x. (psi:int^2^2->R) (group_transfer_element
               (special_linear_group integer_ring) g x)`;
      `\g x. ring_add (K:R ring)
         (ring_sum K ZS (\z. ring_mul K ((psi:int^2^2->R)
             (group_transfer_element
            (special_linear_group integer_ring) sl2_s z)) (ring_of_int K
              ((dS:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int) z g x))))
         (ring_sum K ZU (\z. ring_mul K (psi (group_transfer_element
            (special_linear_group integer_ring) u z)) (ring_of_int K
              ((dU:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int) z g x))))`]
      mlt_agree2) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THENL
         [USE_THEN "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          SIMP_TAC[RING_ADD; RING_SUM]];
        MAP_EVERY X_GEN_TAC [`g1:int^2^2`; `h1:int^2^2`; `x1:int^2^2->bool`]
            THEN
        STRIP_TAC THEN CONJ_TAC THENL
         [USE_THEN "c2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          MAP_EVERY (fun lab -> USE_THEN lab (fun th -> REWRITE_TAC[MATCH_MP th
            (CONJ (ASSUME `(g1:int^2^2) IN
                     group_carrier (special_linear_group integer_ring)`)
             (CONJ (ASSUME `(h1:int^2^2) IN
                      group_carrier (special_linear_group integer_ring)`)
               (ASSUME `(x1:int^2^2->bool) IN X`)))])) ["ls2"; "lu2"] THEN
          SIMP_TAC[RING_ADD_AC; RING_ADD; RING_SUM]];
        X_GEN_TAC `x:int^2^2->bool` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [SUBGOAL_THEN
           `ring_sum K ZS (\z. ring_mul K ((psi:int^2^2->R)
              (group_transfer_element (special_linear_group integer_ring)
                sl2_s z)) (ring_of_int K
              ((dS:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int)
                z sl2_s x))) =
            ring_sum K ZS (\z. ring_mul K (psi
              (group_transfer_element (special_linear_group integer_ring)
                sl2_s z)) (ring_of_int K
              ((eS:(int^2^2->bool)->(int^2^2->bool)->int) z x))) /\
            ring_sum K ZU (\z. ring_mul K (psi
              (group_transfer_element (special_linear_group integer_ring)
                u z)) (ring_of_int K
              ((dU:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int)
                z sl2_s x))) = ring_0 K`
          (fun th -> REWRITE_TAC[th]) THENL
           [CONJ_TAC THENL
             [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:int^2^2->bool` THEN
              DISCH_TAC THEN REWRITE_TAC[] THEN
              USE_THEN "dsp" (fun th -> MP_TAC(SPEC `x:int^2^2->bool`
                (CONJUNCT2(MATCH_MP th (ASSUME `(z:int^2^2->bool) IN ZS`)))))
                    THEN
              ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
                  ASM_REWRITE_TAC[RING_OF_INT_0];
              MATCH_MP_TAC EQ_TRANS THEN
              EXISTS_TAC `ring_sum (K:R ring) (ZU:(int^2^2->bool)->bool)
                            (\z. ring_0 K)` THEN
              CONJ_TAC THENL
               [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:int^2^2->bool` THEN
                DISCH_TAC THEN REWRITE_TAC[] THEN
                USE_THEN "dup" (fun th -> MP_TAC(SPEC `x:int^2^2->bool`
                  (CONJUNCT2(MATCH_MP th (ASSUME `(z:int^2^2->bool) IN
                      ZU`))))) THEN
                ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
                    ASM_REWRITE_TAC[RING_OF_INT_0] THEN
                MATCH_MP_TAC RING_MUL_RZERO THEN
                USE_THEN "au" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
                REWRITE_TAC[RING_SUM_0]]];
            ALL_TAC] THEN
          USE_THEN "ds" (fun th -> GEN_REWRITE_TAC LAND_CONV
            [MATCH_MP th (ASSUME `(x:int^2^2->bool) IN X`)]) THEN
          SIMP_TAC[RING_ADD_RZERO; RING_SUM];
          SUBGOAL_THEN
           `ring_sum K ZS (\z. ring_mul K ((psi:int^2^2->R)
              (group_transfer_element (special_linear_group integer_ring)
                sl2_s z)) (ring_of_int K
              ((dS:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int)
                z u x))) = ring_0 K /\
            ring_sum K ZU (\z. ring_mul K (psi
              (group_transfer_element (special_linear_group integer_ring)
                u z)) (ring_of_int K
              ((dU:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int)
                z u x))) =
            ring_sum K ZU (\z. ring_mul K (psi
              (group_transfer_element (special_linear_group integer_ring)
                u z)) (ring_of_int K
              ((eU:(int^2^2->bool)->(int^2^2->bool)->int) z x)))`
          (fun th -> REWRITE_TAC[th]) THENL
           [CONJ_TAC THENL
             [MATCH_MP_TAC EQ_TRANS THEN
              EXISTS_TAC `ring_sum (K:R ring) (ZS:(int^2^2->bool)->bool)
                            (\z. ring_0 K)` THEN
              CONJ_TAC THENL
               [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:int^2^2->bool` THEN
                DISCH_TAC THEN REWRITE_TAC[] THEN
                USE_THEN "dsp" (fun th -> MP_TAC(SPEC `x:int^2^2->bool`
                  (CONJUNCT2(MATCH_MP th (ASSUME `(z:int^2^2->bool) IN
                      ZS`))))) THEN
                ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
                    ASM_REWRITE_TAC[RING_OF_INT_0] THEN
                MATCH_MP_TAC RING_MUL_RZERO THEN
                USE_THEN "as" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
                REWRITE_TAC[RING_SUM_0]];
              MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:int^2^2->bool` THEN
              DISCH_TAC THEN REWRITE_TAC[] THEN
              USE_THEN "dup" (fun th -> MP_TAC(SPEC `x:int^2^2->bool`
                (CONJUNCT2(MATCH_MP th (ASSUME `(z:int^2^2->bool) IN ZU`)))))
                    THEN
              ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
                  ASM_REWRITE_TAC[RING_OF_INT_0]];
            ALL_TAC] THEN
          USE_THEN "du" (fun th -> GEN_REWRITE_TAC LAND_CONV
            [MATCH_MP th (ASSUME `(x:int^2^2->bool) IN X`)]) THEN
          SIMP_TAC[RING_ADD_LZERO; RING_SUM]]];
      DISCH_THEN(MP_TAC o SPECL [`h:int^2^2`; `G:int^2^2->bool`]) THEN
      ASM_REWRITE_TAC[]]) in
  let mlt_yin = prove
   (`!M (H:int->bool) G' (d:int^2^2->(int^2^2->bool)->int).
       H subgroup_of unit_group(integer_mod_ring M) /\
       G' subgroup_of special_linear_group integer_ring /\
       cohcarrier_gamma_h M H SUBSET G' /\
       (!g h. g IN group_carrier (special_linear_group integer_ring) /\
              h IN group_carrier (special_linear_group integer_ring)
              ==> d (group_mul (special_linear_group integer_ring) g h) G' =
                  d h G' +
                  d g (left_coset (special_linear_group integer_ring) h G'))
       ==> RESTRICTION (cohcarrier_gamma_h M H) (\h. d h G') IN
           group_carrier(FST(cohcarrier_h1 M H (ring_module integer_ring)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP COHCARRIER_GAMMA_H_SUBGROUP) THEN
    SUBGOAL_THEN
     `!x y. x IN cohcarrier_gamma_h M H /\ y IN cohcarrier_gamma_h M H
            ==> (d:int^2^2->(int^2^2->bool)->int)
                  (group_mul (special_linear_group integer_ring) x y) G' =
                d x G' + d y G'`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `(x:int^2^2) IN group_carrier (special_linear_group integer_ring) /\
        (y:int^2^2) IN group_carrier (special_linear_group integer_ring) /\
        y IN G'`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN
       `left_coset (special_linear_group integer_ring) (y:int^2^2) G' = G'`
      ASSUME_TAC THENL [ASM_SIMP_TAC[LEFT_COSET_EQ_SUBGROUP]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `M:num`; `H:int->bool`;
                   `ring_module integer_ring`] CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                SUBSET; FORALL_IN_IMAGE; INTEGER_RING; IN_UNIV] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_SUBGROUP_MUL]) in
  prove
   (`!(r:R ring) M (H:int->bool) (x:int^2^2->R).
     ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
     x IN group_carrier(FST(cohcarrier_h1 M H (ring_module r))) /\
     (!g. g IN cohcarrier_gamma_h M H /\
          (?k. 0 < k /\
               group_pow (special_linear_group integer_ring) g k =
               group_id (special_linear_group integer_ring))
          ==> x g = ring_0 r)
     ==> x IN module_span r (cohcarrier_h1 M H (ring_module r))
                {RESTRICTION (cohcarrier_gamma_h M H)
                   (\g. ring_of_int r ((y:int^2^2->int) g)) |
                 y | y IN group_carrier
                        (FST(cohcarrier_h1 M H (ring_module integer_ring)))}`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `S0 = {RESTRICTION (cohcarrier_gamma_h M H)
              (\g. ring_of_int (r:R ring) ((y:int^2^2->int) g)) | y |
            y IN group_carrier
                   (FST(cohcarrier_h1 M H (ring_module integer_ring)))}` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xtor")))) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP COHCARRIER_GAMMA_H_SUBGROUP) THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `ring_module (r:R ring)`]
      CARRIER_COHCARRIER_H1) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 th])) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "xext") (LABEL_TAC "xhom") o
      check (is_conj o concl)) THEN
    ABBREV_TAC
     `G' = group_carrier(subgroup_generated (special_linear_group integer_ring)
             (cohcarrier_gamma_h M H UNION
              {ring_mat2 (--(&1)) (&0) (&0) (--(&1))}))` THEN
    SUBGOAL_THEN
     `(G':int^2^2->bool) subgroup_of special_linear_group integer_ring /\
      (cohcarrier_gamma_h M H SUBSET G') /\
      (ring_mat2 (--(&1)) (&0) (&0) (--(&1)):int^2^2) IN G'`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "gss") ASSUME_TAC))
    THENL
     [EXPAND_TAC "G'" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
      ASM_SIMP_TAC[pt_pe_mem; SUBSET] THEN DISJ2_TAC THEN
      REWRITE_TAC[pt_pe_neg] THEN ASM_SIMP_TAC[IN_SUBGROUP_ID];
      ALL_TAC] THEN
    USE_THEN "gss" (LABEL_TAC "gss2" o REWRITE_RULE[SUBSET]) THEN
    ABBREV_TAC
     `psi = RESTRICTION G'
              (\g. if g IN cohcarrier_gamma_h M H then (x:int^2^2->R) g
                   else x (group_mul (special_linear_group integer_ring)
                            (ring_mat2 (--(&1)) (&0) (&0) (--(&1))) g))` THEN
    MP_TAC(ISPECL [`cohcarrier_gamma_h M H`; `G':int^2^2->bool`;
                   `FST(ring_module (r:R ring))`; `x:int^2^2->R`] mlt_ext) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!g. g IN cohcarrier_gamma_h M H ==> (psi:int^2^2->R) g = x g`
    (LABEL_TAC "pg") THENL
     [EXPAND_TAC "psi" THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(g:int^2^2) IN G'` ASSUME_TAC THENL
       [USE_THEN "gss2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN `(psi:int^2^2->R) (ring_mat2 (--(&1)) (&0) (&0)
        (--(&1)):int^2^2) = ring_0 r` ASSUME_TAC THENL
     [EXPAND_TAC "psi" THEN ASM_REWRITE_TAC[RESTRICTION; pt_pe_neg] THEN
      COND_CASES_TAC THEN USE_THEN "xtor" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ID] THENL
       [EXISTS_TAC `2` THEN REWRITE_TAC[pow2; ARITH] THEN
        SIMP_TAC[GROUP_MUL_RID; pt_pe_neg];
        EXISTS_TAC `1` THEN REWRITE_TAC[GROUP_POW_ID; ARITH]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`cohcarrier_gamma_h M H`; `G':int^2^2->bool`; `r:R ring`;
                   `psi:int^2^2->R`; `x:int^2^2->R`] mlt_tors) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "G'" THEN ASM_SIMP_TAC[pt_pe_mem];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `H:int->bool`; `G':int^2^2->bool`] mlt_fin) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G':int^2^2->bool`; `r:R ring`; `psi:int^2^2->R`]
      mlt_core) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ZS:(int^2^2->bool)->bool`
     (X_CHOOSE_THEN `ZU:(int^2^2->bool)->bool`
     (X_CHOOSE_THEN `a:(int^2^2->bool)->R`
     (X_CHOOSE_THEN `b:(int^2^2->bool)->R`
     (X_CHOOSE_THEN `dS:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int`
     (X_CHOOSE_THEN `dU:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "xs") (CONJUNCTS_THEN2 (LABEL_TAC "xu")
        (LABEL_TAC "dec"))))))))))))) THEN
    SUBGOAL_THEN
     `(G':int^2^2->bool) IN
      {left_coset (special_linear_group integer_ring) y G' | y |
       y IN group_carrier (special_linear_group integer_ring)}`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `group_id (special_linear_group integer_ring):int^2^2` THEN
      ASM_SIMP_TAC[GROUP_ID; LEFT_COSET_ID; SUBGROUP_OF_IMP_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!z. z IN ZS
           ==> RESTRICTION (cohcarrier_gamma_h M H)
                 (\h. (dS:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int) z h
                     G') IN group_carrier(FST(cohcarrier_h1 M H (ring_module
                     integer_ring)))) /\
      (!z. z IN ZU
           ==> RESTRICTION (cohcarrier_gamma_h M H)
                 (\h. (dU:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int) z h
                     G') IN group_carrier(FST(cohcarrier_h1 M H (ring_module
                     integer_ring))))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `z:int^2^2->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC mlt_yin THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST [USE_THEN "xs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
             USE_THEN "xu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                   `ZS:(int^2^2->bool)->bool`; `a:(int^2^2->bool)->R`;
                   `\z. RESTRICTION (cohcarrier_gamma_h M H)
                          (\h.
                             (dS:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int)
                              z h G')`] mlt_span) THEN
    MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                   `ZU:(int^2^2->bool)->bool`; `b:(int^2^2->bool)->R`;
                   `\z. RESTRICTION (cohcarrier_gamma_h M H)
                          (\h.
                             (dU:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int)
                              z h G')`] mlt_span) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `module_span r (cohcarrier_h1 M H (ring_module r)) S0 subgroup_of
      FST(cohcarrier_h1 M H (ring_module (r:R ring)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:R ring`;
        `FST(cohcarrier_h1 M H (ring_module (r:R ring))),
         SND(cohcarrier_h1 M H (ring_module (r:R ring)))`;
        `S0:(int^2^2->R)->bool`] SUBMODULE_MODULE_SPAN) THEN
      REWRITE_TAC[submodule; PAIR] THEN
      ASM_SIMP_TAC[MODULE_COHCARRIER_H1; MODULE_RING_MODULE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `x = group_mul (FST(cohcarrier_h1 M H (ring_module (r:R ring))))
           (RESTRICTION (cohcarrier_gamma_h M H)
             (\g. ring_sum r ZS (\z. ring_mul r ((a:(int^2^2->bool)->R) z)
                (ring_of_int r (RESTRICTION (cohcarrier_gamma_h M H)
                   (\h. (dS:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int) z
                       h G') g)))))
           (RESTRICTION (cohcarrier_gamma_h M H)
             (\g. ring_sum r ZU (\z. ring_mul r ((b:(int^2^2->bool)->R) z)
                (ring_of_int r (RESTRICTION (cohcarrier_gamma_h M H)
                   (\h. (dU:(int^2^2->bool)->int^2^2->(int^2^2->bool)->int) z
                       h G') g)))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[opth; FUN_EQ_THM] THEN X_GEN_TAC `g:int^2^2` THEN
      REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
       [USE_THEN "pg" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
          (ASSUME `(g:int^2^2) IN cohcarrier_gamma_h M H`))]) THEN
        USE_THEN "dec" MATCH_MP_TAC THEN USE_THEN "gss2" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        USE_THEN "xext" (MP_TAC o REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]]);;
