(* ========================================================================= *)
(* Linear independence of Laurent series under coefficient extension.        *)
(* Let h be a ring                                                           *)
(* homomorphism between fields k and l. The coefficient map laurent_coeffmap *)
(* (k,l) h takes every set of Laurent series over k that is linearly         *)
(* independent over k (scalars acting by laurent_const k) to a set of        *)
(* Laurent series over l that is linearly independent over l. The proof is   *)
(* the one of LAURENT_COEFFEMB_LINEAR_INDEPENDENT (modcurve_laurent.ml, the  *)
(* case k = rational_field) for a general field k, in the module form,       *)
(* followed by the equivalence of module and ring independence for an        *)
(* algebra (a local copy of MODULE_INDEPENDENT_ALGEBRA_MODULE of             *)
(* curvegenus.ml).                                                           *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;
needs "FLT/modcurve_laurent.ml";;

(* ------------------------------------------------------------------------- *)
(* Coefficient extension along a field homomorphism preserves linear         *)
(* independence of Laurent series.                                           *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_RING_INDEPENDENT =
  let LCRI_MIA = prove
   (`!k l (h:A->B) s.
          field k /\ ring_homomorphism(k,l) h
          ==> (module_independent k (algebra_module (k,l) h) s <=>
               ring_independent (k,l) h s)`,
    (* Library/vectorspaces.ml *)
    ACCEPT_TAC MODULE_INDEPENDENT_ALGEBRA_MODULE) in
  let LCRI_MODULE =
  let LI_COEFF_CONST_MUL = prove
   (`!(k:A ring) c (z:((1->num)->A)#((1->num)->A)->bool) i.
       field k /\ c IN ring_carrier k /\ z IN ring_carrier(laurent_field k)
       ==> laurent_coeff k i (ring_mul (laurent_field k)
           (laurent_const k c) z) =
           ring_mul k c (laurent_coeff k i z)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `?n. !j. j < --(&n) ==>
              laurent_coeff k j (z:((1->num)->A)#((1->num)->A)->bool)
                  = ring_0 k`
    (X_CHOOSE_THEN `n:num` (LABEL_TAC "zb")) THENL
     [MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
        LAURENT_COEFF_BOUNDED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
      EXISTS_TAC `num_of_int(abs b)` THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!j. j < --(&n) ==> laurent_coeff k j (laurent_const k (c:A)) =
      ring_0 k`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:int` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `j < --(&n):int` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_const k (c:A)`;
                   `z:((1->num)->A)#((1->num)->A)->bool`; `n:num`; `i:int`]
          LAURENT_COEFF_MUL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN
      SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (k:A ring) {j:int | --(&n) <= j /\ j <= i + &n}
        (\j. if j = &0 then ring_mul k (c:A) (laurent_coeff k i
          (z:((1->num)->A)#((1->num)->A)->bool)) else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_SUB_RZERO]
          THEN
      MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER];
      REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "zb" (MP_TAC o SPEC `i:int`) THEN
      ANTS_TAC THENL
       [POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[RING_MUL; LAURENT_COEFF_IN_CARRIER]
         THEN
        INT_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]]) in
  let LI_COEFF_RING_SUM = prove
   (`!(k:A ring) (f:X->((1->num)->A)#((1->num)->A)->bool) i t.
       field k /\ FINITE t /\
       (!x. x IN t ==> f x IN ring_carrier(laurent_field k))
       ==> laurent_coeff k i (ring_sum (laurent_field k) t f) =
           ring_sum k t (\x. laurent_coeff k i (f x))`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT; LRF_COEFF_0] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM; LAURENT_COEFF_IN_CARRIER; LAURENT_COEFF_ADD]) in
  let LI_SUM_SUB_RMUL = prove
   (`!(r:R ring) (s:X->bool) (c:X->R) u v w.
       FINITE s /\ w IN ring_carrier r /\
       (!x. x IN s ==> c x IN ring_carrier r /\ u x IN ring_carrier r /\
                       v x IN ring_carrier r)
       ==> ring_sum r s
             (\x. ring_mul r (c x) (ring_sub r (u x) (ring_mul r (v x) w))) =
           ring_sub r (ring_sum r s (\x. ring_mul r (c x) (u x)))
                      (ring_mul r (ring_sum r s (\x. ring_mul r (c x)
                          (v x))) w)`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r s (\x:X. ring_sub r (ring_mul r ((c:X->R) x) (u x))
                            (ring_mul r (ring_mul r (c x) (v x)) (w:R)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:X`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_MUL_ASSOC; RING_MUL];
      MP_TAC(ISPECL [`r:R ring`; `\x:X. ring_mul r ((c:X->R) x) (u x)`;
        `\x:X. ring_mul r (ring_mul r ((c:X->R) x) (v x)) (w:R)`; `s:X->bool`]
        RING_SUM_SUB) THEN REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_RMUL
          THEN ASM_SIMP_TAC[RING_MUL]]) in
  let LI_ZSUM = GEN_ALL(REWRITE_RULE[COND_ID]
    (INST [`ring_0 (r:A ring)`,`a:A`] (SPEC_ALL RING_SUM_DELTA))) in
  let LI_INDEP_NONZERO = prove
   (`!(k0:K ring) (f:X->I->K) a s.
       field k0 /\ a IN s /\ (!x i. x IN s ==> f x i IN ring_carrier k0) /\
       (!c. (!x. x IN s ==> c x IN ring_carrier k0) /\
            (!i. ring_sum k0 s (\x. ring_mul k0 (c x) (f x i)) = ring_0 k0)
            ==> !x. x IN s ==> c x = ring_0 k0)
       ==> ?i0. ~(f a i0 = ring_0 k0)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    DISCH_THEN(MP_TAC o SPEC
      `\x:X. if x = a then ring_1 k0 else ring_0 (k0:K ring)`) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(~r ==> p) /\ (~r ==> ~q) ==> (p ==> q) ==> r`) THEN
    CONJ_TAC THENL
     [DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
      CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
        X_GEN_TAC `i:I` THEN
        TRANS_TAC EQ_TRANS
         `ring_sum k0 s
            (\x:X. if x = a then (f:X->I->K) a i else ring_0 (k0:K ring))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
          REWRITE_TAC[] THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO];
          ASM_REWRITE_TAC[RING_SUM_DELTA; RING_0; COND_ID; LI_ZSUM]]];
      DISCH_TAC THEN DISCH_THEN(MP_TAC o SPEC `a:X`) THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL]]) in
  let LI_RL0 = RING_RULE
   `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
              ==> ring_add r (ring_mul r (ring_neg r x) y) (ring_mul r x y) =
                  ring_0 r` in
  let LI_RL1 = RING_RULE
   `!r x y z w:A.
      x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
      w IN ring_carrier r /\ ring_add r (ring_mul r y w) x = ring_0 r
      ==> ring_sub r x (ring_mul r z w) =
          ring_neg r (ring_mul r (ring_add r y z) w)` in
  let LI_RL2 = RING_RULE
   `!r x:A. x IN ring_carrier r /\ ring_0 r = ring_neg r x ==> x = ring_0 r` in
  let LI_RL3 = RING_RULE `!r:A ring. ring_neg r (ring_0 r) = ring_0 r` in
  let LI_CAR = [RING_SUB; RING_MUL; RING_DIV; RING_ADD; RING_NEG; RING_SUM] in
  let LI_DIVMUL = prove
   (`!r x y:A. field r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
               ~(y = ring_0 r)
               ==> ring_sub r x (ring_mul r (ring_div r x y) y) = ring_0 r`,
    SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
             RING_MUL_RID; RING_SUB_REFL]) in
  let LI_COORD_INDEPENDENT = prove
   (`!(k0:K ring) (k:A ring) (h:K->A) (t:X->bool).
       field k0 /\ field k /\ ring_homomorphism(k0,k) h /\ FINITE t
       ==> !f:X->I->K.
            (!x i. x IN t ==> f x i IN ring_carrier k0) /\
            (!c. (!x. x IN t ==> c x IN ring_carrier k0) /\
                 (!i. ring_sum k0 t (\x. ring_mul k0 (c x) (f x i)) = ring_0 k0)
                 ==> !x. x IN t ==> c x = ring_0 k0)
            ==> !d. (!x. x IN t ==> d x IN ring_carrier k) /\
                    (!i. ring_sum k t (\x. ring_mul k (d x) (h(f x i))) =
                         ring_0 k)
                    ==> !x. x IN t ==> d x = ring_0 k`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    SUBGOAL_THEN `!y. y IN ring_carrier k0 ==> (h:K->A) y IN ring_carrier k`
    (LABEL_TAC "hc") THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
         THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SPEC_TAC(`t:X->bool`,`t:X->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    CONJ_TAC THENL [REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:X`; `t:X->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN(fun ih ->
     X_GEN_TAC `f:X->I->K` THEN
     DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fc") (fun ind ->
      X_GEN_TAC `d:X->A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dc") (LABEL_TAC "ds")) THEN
      SUBGOAL_THEN `(!i. (f:X->I->K) a i IN ring_carrier k0) /\
                    (!x i. x IN t ==> (f:X->I->K) x i IN ring_carrier k0) /\
                    (d:X->A) a IN ring_carrier k /\
                    (!x. x IN t ==> (d:X->A) x IN ring_carrier k)`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
      SUBGOAL_THEN `?i0:I. ~((f:X->I->K) a i0 = ring_0 k0)` MP_TAC
      THENL
       [MATCH_MP_TAC LI_INDEP_NONZERO THEN EXISTS_TAC `(a:X) INSERT t` THEN
        REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_INSERT]; USE_THEN "fc" ACCEPT_TAC;
          ACCEPT_TAC ind];
        ALL_TAC] THEN
      REMOVE_THEN "fc" (K ALL_TAC) THEN REMOVE_THEN "dc" (K ALL_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `i0:I` (fun nz ->
      SUBGOAL_THEN `~((h:K->A) ((f:X->I->K) a i0) = ring_0 k)` MP_TAC THENL
       [MP_TAC(ISPECL [`k0:K ring`; `k:A ring`; `h:K->A`]
          FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
        ASM_SIMP_TAC[TRIVIAL_RING_10; FIELD_NONTRIVIAL] THEN DISCH_TAC THEN
        MP_TAC nz THEN ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
        ALL_TAC] THEN
      DISCH_THEN(fun hnz ->
      MP_TAC(SPEC
       `\x:X i:I. ring_sub k0 ((f:X->I->K) x i)
           (ring_mul k0 (ring_div k0 (f x i0) (f a i0)) (f a i))` ih) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN ASM_SMT_TAC[RING_SUB; RING_MUL; RING_DIV];
          ALL_TAC] THEN
        X_GEN_TAC `c:X->K` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cs")) THEN
        MP_TAC(SPEC
         `\x:X. if x = a
                then ring_neg k0 (ring_sum k0 t (\y. ring_mul k0 ((c:X->K) y)
                       (ring_div k0 ((f:X->I->K) y i0) (f a i0))))
                else c x` ind) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL
         [CONJ_TAC THENL
           [REWRITE_TAC[FORALL_IN_INSERT] THEN
            CONJ_TAC THENL [ASM_SMT_TAC[RING_NEG; RING_SUM]; ALL_TAC] THEN
            X_GEN_TAC `x:X` THEN DISCH_TAC THEN COND_CASES_TAC THEN
            ASM_SMT_TAC[];
            ALL_TAC] THEN
          X_GEN_TAC `i:I` THEN
          ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL; RING_NEG; RING_SUM] THEN
          SUBGOAL_THEN
           `!e:K. ring_sum k0 t (\x:X. ring_mul k0
                    (if x = a then e else (c:X->K) x) ((f:X->I->K) x i)) =
                  ring_sum k0 t (\x. ring_mul k0 (c x) (f x i))`
          (fun th -> REWRITE_TAC[th]) THENL
           [GEN_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN
            DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
            ASM_SMT_TAC[];
            ALL_TAC] THEN
          MP_TAC(ISPECL [`k0:K ring`; `t:X->bool`; `c:X->K`;
            `\x:X. (f:X->I->K) x i`;
            `\y:X. ring_div k0 ((f:X->I->K) y i0) (f a i0)`;
            `(f:X->I->K) a i`] LI_SUM_SUB_RMUL) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[RING_DIV]; REWRITE_TAC[]] THEN
          DISCH_THEN(fun th ->
            USE_THEN "cs" (MP_TAC o REWRITE_RULE[th] o SPEC `i:I`)) THEN
          ASM_SIMP_TAC[RING_SUB_EQ_0; RING_SUM; RING_MUL; RING_DIV] THEN
          DISCH_THEN SUBST1_TAC THEN
          ASM_SIMP_TAC[LI_RL0; RING_SUM; RING_MUL; RING_DIV];
          DISCH_TAC THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `x:X`) THEN
          ASM_REWRITE_TAC[IN_INSERT] THEN COND_CASES_TAC THEN ASM_SMT_TAC[]];
        DISCH_THEN(fun ihg ->
          SUBGOAL_THEN
           `!i. ring_sum k t (\x:X. ring_mul k ((d:X->A) x)
                  ((h:K->A) (ring_sub k0 ((f:X->I->K) x i)
                     (ring_mul k0 (ring_div k0 (f x i0) (f a i0)) (f a i))))) =
                ring_neg k (ring_mul k (ring_add k (d a) (ring_sum k t
                    (\x:X. ring_mul k ((d:X->A) x) ((h:K->A) (ring_div k0
                        ((f:X->I->K) x i0) (f a i0)))))) (h (f a i)))`
          (LABEL_TAC "ki") THENL
           [X_GEN_TAC `i:I` THEN
            TRANS_TAC EQ_TRANS
             `ring_sum k t (\x:X. ring_mul k ((d:X->A) x)
                (ring_sub k ((h:K->A) ((f:X->I->K) x i))
                  (ring_mul k (h (ring_div k0 (f x i0) (f a i0)))
                              (h (f a i)))))` THEN
            CONJ_TAC THENL
             [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
              REWRITE_TAC[] THEN AP_TERM_TAC THEN
              SUBGOAL_THEN `ring_div k0 ((f:X->I->K) x i0)
                  (f a i0) IN ring_carrier k0 /\
                            (f:X->I->K) x i IN ring_carrier k0 /\
                            (f:X->I->K) a i IN ring_carrier k0`
              STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_DIV]; ALL_TAC] THEN
              MP_TAC(ISPECL [`(f:X->I->K) x i`;
                `ring_mul k0 (ring_div k0 ((f:X->I->K) x i0) (f a i0)) (f a i)`]
                (MATCH_MP RING_HOMOMORPHISM_SUB
                    (ASSUME `ring_homomorphism(k0:K ring,k:A ring)
                        (h:K->A)`))) THEN
              ANTS_TAC THENL [ASM_SMT_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC]
                  THEN
              AP_TERM_TAC THEN MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(k0:K ring,k:A ring) (h:K->A)`))
                      THEN
              ASM_REWRITE_TAC[];
              ALL_TAC] THEN
            MP_TAC(ISPECL [`k:A ring`; `t:X->bool`; `d:X->A`;
              `\x:X. (h:K->A) ((f:X->I->K) x i)`;
              `\x:X. (h:K->A) (ring_div k0 ((f:X->I->K) x i0) (f a i0))`;
              `(h:K->A) ((f:X->I->K) a i)`] LI_SUM_SUB_RMUL) THEN
            ANTS_TAC THENL
             [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SMT_TAC LI_CAR;
              REWRITE_TAC[]] THEN
            DISCH_THEN SUBST1_TAC THEN
            REMOVE_THEN "ds" (MP_TAC o SPEC `i:I`) THEN
            SIMP_TAC[RING_SUM_CLAUSES; ASSUME `FINITE(t:X->bool)`;
                     ASSUME `~((a:X) IN t)`] THEN DISCH_TAC THEN
            MATCH_MP_TAC LI_RL1 THEN REPEAT CONJ_TAC THEN
            TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_SMT_TAC LI_CAR;
            ALL_TAC] THEN
          SUBGOAL_THEN `ring_add k ((d:X->A) a) (ring_sum k t
              (\x:X. ring_mul k ((d:X->A) x) ((h:K->A) (ring_div k0
                  ((f:X->I->K) x i0) (f a i0))))) = ring_0 k` (LABEL_TAC "e0")
          THENL
           [USE_THEN "ki" (MP_TAC o SPEC `i0:I`) THEN
            SUBGOAL_THEN
             `ring_sum k t (\x:X. ring_mul k ((d:X->A) x)
                ((h:K->A) (ring_sub k0 ((f:X->I->K) x i0)
                   (ring_mul k0 (ring_div k0 (f x i0) (f a i0)) (f a i0))))) =
              ring_0 k`
            SUBST1_TAC THENL
             [TRANS_TAC EQ_TRANS `ring_sum k t (\x:X. ring_0 (k:A ring))` THEN
              CONJ_TAC THENL
               [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC
                   THEN
                REWRITE_TAC[] THEN
                SUBGOAL_THEN `ring_sub k0 ((f:X->I->K) x i0)
                    (ring_mul k0 (ring_div k0 (f x i0) (f a i0)) (f a i0)) =
                    ring_0 k0` SUBST1_TAC THENL
                 [MATCH_MP_TAC LI_DIVMUL THEN ASM_REWRITE_TAC[nz] THEN
                  ASM_SMT_TAC[];
                  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
                      (ASSUME `ring_homomorphism(k0:K ring,k:A ring)
                          (h:K->A)`)] THEN
                  MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SMT_TAC[]];
                REWRITE_TAC[LI_ZSUM]];
              ALL_TAC] THEN
            DISCH_TAC THEN
            SUBGOAL_THEN
             `ring_mul k (ring_add k ((d:X->A) a) (ring_sum k t
                 (\x:X. ring_mul k ((d:X->A) x) ((h:K->A) (ring_div k0
                     ((f:X->I->K) x i0) (f a i0)))))) ((h:K->A) (f a i0)) =
              ring_0 k`
            MP_TAC THENL
             [MATCH_MP_TAC LI_RL2 THEN CONJ_TAC THENL
               [ASM_SMT_TAC LI_CAR; FIRST_ASSUM ACCEPT_TAC];
              MP_TAC(ISPECL [`k:A ring`;
                `ring_add k ((d:X->A) a) (ring_sum k t (\x:X. ring_mul k
                    ((d:X->A) x) ((h:K->A) (ring_div k0 ((f:X->I->K) x i0)
                        (f a i0)))))`;
                `(h:K->A) ((f:X->I->K) a i0)`] FIELD_MUL_EQ_0) THEN
              ANTS_TAC THENL [ASM_SMT_TAC LI_CAR; DISCH_THEN SUBST1_TAC] THEN
              MP_TAC hnz THEN CONV_TAC TAUT];
            ALL_TAC] THEN
          MP_TAC(SPEC `d:X->A` ihg) THEN ANTS_TAC THENL
           [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
            X_GEN_TAC `i:I` THEN USE_THEN "ki" (fun th -> REWRITE_TAC[th]) THEN
            USE_THEN "e0" (fun th -> REWRITE_TAC[th]) THEN
            SUBGOAL_THEN `ring_mul k (ring_0 k) ((h:K->A) ((f:X->I->K) a i)) =
                          ring_0 k` SUBST1_TAC THENL
             [MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SMT_TAC[];
              REWRITE_TAC[LI_RL3]];
            DISCH_TAC] THEN
          REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "e0" MP_TAC THEN
          SUBGOAL_THEN `ring_sum k t (\x:X. ring_mul k ((d:X->A) x) ((h:K->A)
              (ring_div k0 ((f:X->I->K) x i0) (f a i0))))
                  = ring_0 k` SUBST1_TAC THENL
           [TRANS_TAC EQ_TRANS `ring_sum k t (\x:X. ring_0 (k:A ring))` THEN
            CONJ_TAC THENL
             [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
              REWRITE_TAC[] THEN
              SUBGOAL_THEN `(d:X->A) x = ring_0 k` SUBST1_TAC THENL
               [ASM_SMT_TAC[];
                MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SMT_TAC LI_CAR];
              REWRITE_TAC[LI_ZSUM]];
            ASM_SMT_TAC[RING_ADD_RZERO]])]))))))) in
    prove
   (`!(k:A ring) (l:B ring) (h:A->B) s.
          field k /\ field l /\ ring_homomorphism(k,l) h /\
          module_independent k
            (algebra_module (k,laurent_field k) (laurent_const k)) s
          ==> module_independent l
                (algebra_module (l,laurent_field l) (laurent_const l))
                (IMAGE (laurent_coeffmap (k,l) h) s)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[algebra_module; module_independent; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (fun qi ->
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[LAURENT_COEFFMAP; SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REWRITE_TAC[GSYM IMP_CONJ] THEN
    REWRITE_TAC[FORALL_FINITE_SUBSET_IMAGE] THEN
    X_GEN_TAC `t0:(((1->num)->A)#((1->num)->A)->bool)->bool`
        THEN STRIP_TAC THEN X_GEN_TAC
            `c:(((1->num)->B)#((1->num)->B)->bool)->B` THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; FINITE_IMAGE] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o
      find_term (can (PART_MATCH (lhand o rand) RING_SUM_IMAGE)) o snd) THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC
         [`x:(((1->num)->A)#((1->num)->A)->bool)`;
             `y:(((1->num)->A)#((1->num)->A)->bool)`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        LAURENT_COEFFMAP_INJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[SUBSET];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]] THEN
    DISCH_THEN(LABEL_TAC "sl") THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
        `t0:(((1->num)->A)#((1->num)->A)->bool)->bool`]
      (INST_TYPE [`:int`,`:I`] LI_COORD_INDEPENDENT)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o ISPEC `\x:(((1->num)->A)#((1->num)->A)->bool) i.
        laurent_coeff (k:A ring) i x`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[LAURENT_COEFF_IN_CARRIER; SUBSET]; ALL_TAC] THEN
      X_GEN_TAC `e:(((1->num)->A)#((1->num)->A)->bool)->A`
          THEN STRIP_TAC THEN
      MATCH_MP_TAC qi THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
      MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `k:A ring` THEN
      REWRITE_TAC[ASSUME `field(k:A ring)`; RING_SUM; RING_0] THEN
      X_GEN_TAC `i:int` THEN
      REWRITE_TAC[MATCH_MP LRF_COEFF_0 (ASSUME `field(k:A ring)`)] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) LI_COEFF_RING_SUM o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN
        ASM_SMT_TAC[RING_MUL; LAURENT_CONST; SUBSET];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
      TRANS_TAC EQ_TRANS `ring_sum (k:A ring) t0
        (\x:(((1->num)->A)#((1->num)->A)->bool). ring_mul (k:A ring)
            (e x) (laurent_coeff (k:A ring) i x))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ
           THEN X_GEN_TAC `x:(((1->num)->A)#((1->num)->A)->bool)`
               THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC LI_COEFF_CONST_MUL THEN
        ASM_SMT_TAC[ASSUME `field(k:A ring)`; SUBSET];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o ISPEC `\x:(((1->num)->A)#((1->num)->A)->bool).
        (c:(((1->num)->B)#((1->num)->B)->bool)->B) (laurent_coeffmap
            ((k:A ring),l) (h:A->B) x)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:int` THEN
    USE_THEN "sl" (MP_TAC o AP_TERM `laurent_coeff (l:B ring) i`) THEN
    REWRITE_TAC[MATCH_MP LRF_COEFF_0 (ASSUME `field(l:B ring)`)] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LI_COEFF_RING_SUM o
      lhand o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      ASM_SMT_TAC[RING_MUL; LAURENT_CONST; LAURENT_COEFFMAP; SUBSET];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
    MATCH_MP_TAC(MESON[] `(a:B) = b ==> a = z ==> b = z`) THEN
    MATCH_MP_TAC RING_SUM_EQ
        THEN X_GEN_TAC `x:(((1->num)->A)#((1->num)->A)->bool)`
            THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `laurent_coeffmap ((k:A ring),l)
        (h:A->B) x IN ring_carrier(laurent_field l) /\
      (!i. laurent_coeff l i (laurent_coeffmap ((k:A ring),l)
          (h:A->B) x) = h(laurent_coeff (k:A ring) i x))`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC LAURENT_COEFFMAP THEN ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_mul l ((c:(((1->num)->B)#((1->num)->B)->bool)->B)
        (laurent_coeffmap ((k:A ring),l) (h:A->B) x))
      (laurent_coeff l i (laurent_coeffmap ((k:A ring),l) (h:A->B) x))`
          THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LI_COEFF_CONST_MUL THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[]])))))) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) s.
          field k /\ field l /\ ring_homomorphism(k,l) h /\
          ring_independent (k,laurent_field k) (laurent_const k) s
          ==> ring_independent (l,laurent_field l) (laurent_const l)
                (IMAGE (laurent_coeffmap (k,l) h) s)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,laurent_field k) (laurent_const(k:A ring)) /\
      ring_homomorphism(l,laurent_field l) (laurent_const(l:B ring))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_CONST]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM LCRI_MIA] THEN
    MATCH_MP_TAC LCRI_MODULE THEN ASM_SIMP_TAC[LCRI_MIA]);;
