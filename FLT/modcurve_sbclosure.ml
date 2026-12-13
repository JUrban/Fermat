(* ========================================================================= *)
(* Over an                                                                   *)
(* algebraically closed field k, let j be the q-expansion of the modular     *)
(* j-function and D that of the discriminant, as Laurent series over k.      *)
(* If g(j) * D^M = 1 for a polynomial g over k, and a polynomial r over k    *)
(* has r(j) = j(q^p) while r - j(q^p) splits over the Laurent field as the   *)
(* product of the X - j(z^b q) for b < p (p prime, z a nonzero constant),    *)
(* and the norm identity prod_{b < p} D(z^b q) * D(q^(p^2)) =                *)
(* (prod_{b < p} z^b) * D(q^p)^(p+1) holds, then g(r(X)) divides a nonzero   *)
(* constant times g^(p+1) in k[X].                                           *)
(* The Laurent field over k is laurent_field k with the                      *)
(* constants laurent_const k; j is modular_jq k; D is                        *)
(* laurent_ofint k (X * modular_etaunit); the twist q -> u q is              *)
(* laurent_qtwist k u and q -> q^n is laurent_qexpand k n; evaluation of a   *)
(* polynomial at an element is poly_extend.                                  *)
(* ========================================================================= *)

needs "FLT/modcurve_eisen4.ml";;
needs "FLT/modcurve_phigen.ml";;

(* ------------------------------------------------------------------------- *)
(* g o r is poly_extend (k,poly_ring k (:1)) (poly_const k) (\v. r) g.       *)
(* Proof: evaluate at j; the hypothesis                                      *)
(* on g, pushed by q -> z^b q and multiplied over b < p, gives a             *)
(* polynomial h with h(j(q^p)) * (prod_b D(z^b q))^M = 1; with the norm      *)
(* identity, g(j(q^p))^(p+1) = c^M h(j(q^p)) g(j(q^(p^2))), c the            *)
(* constant prod_b z^b; pull back along q -> q^p and j (both injective).     *)
(* ------------------------------------------------------------------------- *)

let STARBANK_CLOSURE =
  let cl_pr_aeval_coeff = prove
   (`!(k:A ring) (r:(1->num)->A).
       field k /\ r IN ring_carrier(poly_ring k (:1))
       ==> (!i. i < --(&(poly_deg k r))
                ==> laurent_coeff k i
                     (poly_extend (k,laurent_field k) (laurent_const k)
                        (\v. modular_jq k) r) = ring_0 k) /\
           laurent_coeff k (--(&(poly_deg k r)))
             (poly_extend (k,laurent_field k) (laurent_const k)
                (\v. modular_jq k) r) = coeff (poly_deg k r) r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!e. coeff e (r:(1->num)->A) IN ring_carrier k` ASSUME_TAC
        THENL
     [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN
      UNDISCH_TAC `(r:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
      SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; ring_polynomial];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MODULAR_JQ_POLY_EXTEND_COEFF] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
      X_GEN_TAC `e:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `laurent_coeff k i (ring_pow (laurent_field k) (modular_jq k) e) =
        ring_0 (k:A ring)` SUBST1_TAC THENL
       [MATCH_MP_TAC MODULAR_JQ_POW_COEFF_LT THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(i:int) < --(&(poly_deg k (r:(1->num)->A)))` THEN
        UNDISCH_TAC `e <= poly_deg k (r:(1->num)->A)` THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
        ASM_SIMP_TAC[RING_MUL_RZERO]];
      TRANS_TAC EQ_TRANS
       `ring_sum k (0..poly_deg k r)
          (\e. if e = poly_deg k (r:(1->num)->A) then coeff (poly_deg k r) r
               else ring_0 k)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `e:num` THEN
        REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN COND_CASES_TAC THENL
         [ASM_SIMP_TAC[MODULAR_JQ_POW_COEFF_SELF; RING_MUL_RID];
          SUBGOAL_THEN
           `laurent_coeff k (--(&(poly_deg k (r:(1->num)->A))))
              (ring_pow (laurent_field k) (modular_jq k) e) = ring_0 k`
          SUBST1_TAC THENL
           [MATCH_MP_TAC MODULAR_JQ_POW_COEFF_LT THEN
            ASM_REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
            ASM_SIMP_TAC[RING_MUL_RZERO]]];
        ASM_REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; LE_REFL]]]) in
  let cl_dn_coeff_basics = prove
   (`!(k:A ring) (z:((1->num)->A)#((1->num)->A)->bool) w i.
          field k
          ==> laurent_coeff k i (ring_1 (laurent_field k)) =
                (if i = &0 then ring_1 k else ring_0 k) /\
              laurent_coeff k i (ring_0 (laurent_field k)) = ring_0 k /\
              (z IN ring_carrier(laurent_field k) /\
               w IN ring_carrier(laurent_field k)
               ==> laurent_coeff k i (ring_sub (laurent_field k) z w) =
                   ring_sub k (laurent_coeff k i z) (laurent_coeff k i w))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_1 (laurent_field (k:A ring)) = ring_pow (laurent_field k)
         (laurent_t k) 0`
    SUBST1_TAC THENL [REWRITE_TAC[ring_pow]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_T_POW] THEN
    SUBGOAL_THEN
     `!(z:((1->num)->A)#((1->num)->A)->bool) w.
        z IN ring_carrier(laurent_field k) /\ w IN ring_carrier(laurent_field k)
        ==> laurent_coeff k i (ring_sub (laurent_field k) z w) =
            ring_sub k (laurent_coeff k i z) (laurent_coeff k i w)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
      ASM_SIMP_TAC[LAURENT_COEFF_ADD; LAURENT_COEFF_NEG; RING_NEG];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `ring_0 (laurent_field (k:A ring)) =
      ring_sub (laurent_field k) (ring_1 (laurent_field k))
                                 (ring_1 (laurent_field k))`
    SUBST1_TAC THENL [SIMP_TAC[RING_SUB_REFL; RING_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_1; RING_SUB_REFL; LAURENT_COEFF_IN_CARRIER]) in
  let cl_sb_ofint_coeff = prove
   (`!(k:A ring) (h:(num->num)->int).
         field k
         ==> laurent_ofint k h IN ring_carrier(laurent_field k) /\
             !i. laurent_coeff k i (laurent_ofint k h) =
                 if &0 <= i
                 then ring_of_int k (h (\j. if j = 0 then num_of_int i else 0))
                 else ring_0 k`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\m:1->num. ring_of_int k ((h:(num->num)->int)
                    (\i. if i = 0 then m one else 0))) IN
      ring_carrier(powser_ring (k:A ring) (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT]; ALL_TAC] THEN
    REWRITE_TAC[laurent_ofint] THEN
    ASM_SIMP_TAC[LRF_EMBED; LAURENT_COEFF_EMBED; COEFF]) in
  let cl_pr_qtwist_const = prove
   (`!(k:A ring) (u:A) (c:A).
       field k /\ u IN ring_carrier k /\ ~(u = ring_0 k) /\ c IN ring_carrier k
       ==> laurent_qtwist k u (laurent_const k c) = laurent_const k c`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`; `laurent_const k (c:A)`]
      LAURENT_COEFF_QTWIST) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `i:int` THEN
    SUBGOAL_THEN `group_zpow (unit_group k) (u:A) i IN ring_carrier k`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
      MP_TAC(ISPECL [`unit_group(k:A ring)`; `u:A`; `i:int`] GROUP_ZPOW) THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT];
      ALL_TAC] THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; GROUP_ZPOW_0; UNIT_GROUP; RING_MUL_LID]) in
  let cl_aeval_inj = prove
   (`!(k:A ring) (g:(1->num)->A) h.
       field k /\ g IN ring_carrier(poly_ring k (:1)) /\
       h IN ring_carrier(poly_ring k (:1)) /\
       poly_extend (k,laurent_field k) (laurent_const k) (\v. modular_jq k) g =
       poly_extend (k,laurent_field k) (laurent_const k) (\v. modular_jq k) h
       ==> g = h`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(poly_ring k (:1),laurent_field k)
        (poly_extend (k,laurent_field k) (laurent_const k)
           (\v:1. modular_jq (k:A ring)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_SIMP_TAC[LAURENT_CONST; MODULAR_JQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_extend (k,laurent_field k) (laurent_const k) (\v. modular_jq k)
        (ring_sub (poly_ring k (:1)) g h) = ring_0 (laurent_field (k:A ring))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th])
         THEN
      MATCH_MP_TAC RING_SUB_REFL THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_sub (poly_ring k (:1)) g h:(1->num)->A`]
      cl_pr_aeval_coeff) THEN
    ASM_SIMP_TAC[RING_SUB; cl_dn_coeff_basics] THEN
    ASM_SMT_TAC[POLY_TOP_NONZERO; RING_SUB; RING_SUB_EQ_0]) in
  let cl_hom_aeval = prove
   (`!(k:A ring) f (x:((1->num)->A)#((1->num)->A)->bool) (g:(1->num)->A).
       field k /\ ring_homomorphism(laurent_field k,laurent_field k) f /\
       (!c. c IN ring_carrier k ==> f(laurent_const k c) = laurent_const k c) /\
       x IN ring_carrier(laurent_field k) /\ g IN ring_carrier(poly_ring k (:1))
       ==> f (poly_extend (k,laurent_field k) (laurent_const k) (\v. x) g) =
           poly_extend (k,laurent_field k) (laurent_const k) (\v. f x) g`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`;
                   `laurent_field(k:A ring)`; `laurent_const(k:A ring)`;
                   `(:1)`; `(\v:1. (x:((1->num)->A)#((1->num)->A)->bool))`;
                   `f:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#((1->
                       num)->A)->bool)`; `g:(1->num)->A`]
      POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:1)` THEN
    ASM_SIMP_TAC[o_THM; IN_UNIV] THEN
    UNDISCH_TAC `ring_homomorphism(laurent_field k,laurent_field k)
                   (f:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#((1->
                       num)->A)->bool))` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[]) in
  let cl_eval_press = prove
   (`!(k:A ring) (p:num) (z:A) (r:(1->num)->A) (a:A).
       field k /\ ~(p = 0) /\ z IN ring_carrier k /\ ~(z = ring_0 k) /\
       r IN ring_carrier(poly_ring k (:1)) /\ a IN ring_carrier k /\
       ring_sub (poly_ring (laurent_field k) (:1)) (laurent_const k o r)
         (poly_const (laurent_field k) (laurent_qexpand k p (modular_jq k))) =
       ring_product (poly_ring (laurent_field k) (:1)) {b | b < p}
         (\b. ring_sub (poly_ring (laurent_field k) (:1))
                (poly_var (laurent_field k) one)
                (poly_const (laurent_field k)
                  (laurent_qtwist k (ring_pow k z b) (modular_jq k))))
       ==> ring_sub (laurent_field k) (laurent_const k (poly_eval k r a))
             (laurent_qexpand k p (modular_jq k)) =
           ring_product (laurent_field k) {b | b < p}
             (\b. ring_sub (laurent_field k) (laurent_const k a)
                    (laurent_qtwist k (ring_pow k z b) (modular_jq k)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    REPEAT(DISCH_THEN(fun th ->
      if is_eq(concl th) then LABEL_TAC "hp" th else ASSUME_TAC th)) THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `laurent_const k (a:A) IN ring_carrier(laurent_field k)`
      ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
                        ALL_TAC] THEN
    SUBGOAL_THEN `laurent_qexpand k p (modular_jq k) IN
                  ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `p:num`; `modular_jq(k:A ring)`]
        LAURENT_QEXPAND) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!b. laurent_qtwist k (ring_pow k z b) (modular_jq k) IN
                      ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_pow k (z:A) b`; `modular_jq(k:A ring)`]
        LAURENT_COEFF_QTWIST) THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `laurent_const k o (r:(1->num)->A) IN
                  ring_carrier(poly_ring (laurent_field k) (:1))` ASSUME_TAC
                      THENL
     [REWRITE_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV] THEN
      MATCH_MP_TAC RING_POLYNOMIAL_COMPOSE THEN EXISTS_TAC `k:A ring` THEN
      UNDISCH_TAC `(r:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
      ASM_SIMP_TAC[POLY_RING; IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`; `(:1)`;
                   `laurent_const k (a:A)`] RING_HOMOMORPHISM_POLY_EVAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      let s = BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th)
      and q = BETA_RULE(MATCH_MP RING_HOMOMORPHISM_PRODUCT th) in
      REMOVE_THEN "hp" (MP_TAC o AP_TERM
       `\P. poly_eval (laurent_field k) P (laurent_const k (a:A))`) THEN
      BETA_TAC THEN
      ASM_SIMP_TAC[s; q; FINITE_NUMSEG_LT; IN_ELIM_THM; o_DEF; POLY_CONST;
                   POLY_VAR_UNIV; RING_SUB; POLY_EVAL_CONST; POLY_EVAL_VAR])
                       THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`; `a:A`;
                   `laurent_const(k:A ring)`; `r:(1->num)->A`]
      POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[]) in
  let cl_lin = prove
   (`!(k:A ring) (p:num) (z:A) (r:(1->num)->A) (a:A).
       field k /\ ~(p = 0) /\ z IN ring_carrier k /\ ~(z = ring_0 k) /\
       r IN ring_carrier(poly_ring k (:1)) /\ a IN ring_carrier k /\
       ring_sub (poly_ring (laurent_field k) (:1)) (laurent_const k o r)
         (poly_const (laurent_field k) (laurent_qexpand k p (modular_jq k))) =
       ring_product (poly_ring (laurent_field k) (:1)) {b | b < p}
         (\b. ring_sub (poly_ring (laurent_field k) (:1))
                (poly_var (laurent_field k) one)
                (poly_const (laurent_field k)
                  (laurent_qtwist k (ring_pow k z b) (modular_jq k))))
       ==> ring_product (laurent_field k) {b | b < p}
             (\b. ring_sub (laurent_field k)
                    (laurent_qtwist k (ring_pow k z b) (modular_jq k))
                    (laurent_const k a)) =
           poly_extend (k,laurent_field k) (laurent_const k)
             (\v. laurent_qexpand k p (modular_jq k))
             (ring_mul (poly_ring k (:1))
                (poly_const k (ring_pow k (ring_neg k (ring_1 k)) p))
                (ring_sub (poly_ring k (:1)) (poly_const k (poly_eval k r a))
                   (poly_var k one)))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP cl_eval_press) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `laurent_qexpand k p (modular_jq k) IN
                  ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `p:num`; `modular_jq(k:A ring)`]
        LAURENT_QEXPAND) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!b. laurent_qtwist k (ring_pow k z b) (modular_jq k) IN
                      ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_pow k (z:A) b`; `modular_jq(k:A ring)`]
        LAURENT_COEFF_QTWIST) THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `poly_eval k (r:(1->num)->A) a IN ring_carrier k` ASSUME_TAC
    THENL [ASM_SIMP_TAC[POLY_EVAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`; `(:1)`;
                   `laurent_const(k:A ring)`;
                   `(\v:1. laurent_qexpand k p (modular_jq (k:A ring)))`]
      RING_HOMOMORPHISM_POLY_EXTEND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `poly_extend (k,laurent_field k) (laurent_const k)
        (\v. laurent_qexpand k p (modular_jq k))
        (ring_mul (poly_ring k (:1))
           (poly_const k (ring_pow k (ring_neg k (ring_1 k)) p))
           (ring_sub (poly_ring k (:1)) (poly_const k (poly_eval k r a))
              (poly_var k one))) =
      ring_mul (laurent_field k)
        (ring_pow (laurent_field k)
           (ring_neg (laurent_field k) (ring_1 (laurent_field k))) p)
        (ring_sub (laurent_field k) (laurent_const k (poly_eval k r (a:A)))
           (laurent_qexpand k p (modular_jq k)))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        let m = MATCH_MP RING_HOMOMORPHISM_MUL th
        and s = MATCH_MP RING_HOMOMORPHISM_SUB th in
        ASM_SIMP_TAC[m; s; POLY_CONST; POLY_VAR_UNIV; RING_SUB; RING_POW;
                     RING_NEG; RING_1]) THEN
      ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR; RING_POW; RING_NEG;
                   RING_1] THEN
      UNDISCH_TAC
       `ring_homomorphism (k:A ring,laurent_field k) (laurent_const k)` THEN
      DISCH_THEN(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
                     MATCH_MP RING_HOMOMORPHISM_NEG th;
                     MATCH_MP RING_HOMOMORPHISM_1 th; RING_NEG; RING_1]);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_product (laurent_field k) {b | b < p}
        (\b. ring_mul (laurent_field k)
               (ring_neg (laurent_field k) (ring_1 (laurent_field k)))
               (ring_sub (laurent_field k) (laurent_const k (a:A))
                  (laurent_qtwist k (ring_pow k z b) (modular_jq k))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `b:num` THEN DISCH_TAC THEN BETA_TAC THEN
      MP_TAC(ISPECL [`laurent_field(k:A ring)`;
                     `laurent_qtwist k (ring_pow k z b) (modular_jq
                         (k:A ring))`;
                     `laurent_const k (a:A)`]
        (RING_RULE `!r x y:A. ring_sub r x y =
                    ring_mul r (ring_neg r (ring_1 r)) (ring_sub r y x)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_MUL; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_NEG;
                 RING_1; RING_SUB; RING_PRODUCT_CONST; CARD_NUMSEG_LT]) in
  let cl_polysub = prove
   (`!(k:A ring) (x:(1->num)->A) y.
       poly_sub k x y = ring_sub (poly_ring k (:1)) x y`,
    REWRITE_TAC[ring_sub; POLY_RING; poly_sub; poly_add; poly_neg; FUN_EQ_THM]
        THEN
    REWRITE_TAC[BETA_THM]) in
  let cl_deg_lin = prove
   (`!(k:A ring) (a:A) (q:(1->num)->A).
       field k /\ a IN ring_carrier k /\ q IN ring_carrier(poly_ring k (:1)) /\
       ~(q = ring_0(poly_ring k (:1)))
       ==> poly_deg k (ring_mul (poly_ring k (:1))
                         (ring_sub (poly_ring k (:1)) (poly_var k one)
                            (poly_const k a)) q) =
           poly_deg k q + 1`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `d = ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k (a:A))`
         THEN
    SUBGOAL_THEN `(d:(1->num)->A) IN ring_carrier(poly_ring k (:1))`
      ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB; POLY_VAR_UNIV; POLY_CONST];
      ALL_TAC] THEN
    SUBGOAL_THEN `poly_deg k (d:(1->num)->A) = 1` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[GSYM cl_polysub] THEN
      MATCH_MP_TAC POLY_DEG_X_MINUS_A THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    REWRITE_TAC[POLY_RING] THEN
    MP_TAC(ISPECL [`k:A ring`; `d:(1->num)->A`; `q:(1->num)->A`]
      POLY_DEG_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[POLY_DEG_0; ARITH_RULE `~(1 = 0)`];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]) in
  let cl_split = prove
   (`!(k:A ring) (p:num) (z:A) (r:(1->num)->A) (g:(1->num)->A).
       algebraically_closed_field k /\ ~(p = 0) /\ z IN ring_carrier k /\
       ~(z = ring_0 k) /\ r IN ring_carrier(poly_ring k (:1)) /\
       ring_sub (poly_ring (laurent_field k) (:1)) (laurent_const k o r)
         (poly_const (laurent_field k) (laurent_qexpand k p (modular_jq k))) =
       ring_product (poly_ring (laurent_field k) (:1)) {b | b < p}
         (\b. ring_sub (poly_ring (laurent_field k) (:1))
                (poly_var (laurent_field k) one)
                (poly_const (laurent_field k)
                  (laurent_qtwist k (ring_pow k z b) (modular_jq k)))) /\
       g IN ring_carrier(poly_ring k (:1))
       ==> ?h. h IN ring_carrier(poly_ring k (:1)) /\
               ring_product (laurent_field k) {b | b < p}
                 (\b. poly_extend (k,laurent_field k) (laurent_const k)
                        (\v. laurent_qtwist k (ring_pow k z b) (modular_jq k))
                        g) =
               poly_extend (k,laurent_field k) (laurent_const k)
                 (\v. laurent_qexpand k p (modular_jq k)) h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `laurent_qexpand k p (modular_jq k) IN
                  ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `p:num`; `modular_jq(k:A ring)`]
        LAURENT_QEXPAND) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!b. laurent_qtwist k (ring_pow k z b) (modular_jq k) IN
                      ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_pow k (z:A) b`; `modular_jq(k:A ring)`]
        LAURENT_COEFF_QTWIST) THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. ring_homomorphism (poly_ring k (:1),laurent_field k)
            (poly_extend (k,laurent_field k) (laurent_const k)
               (\v. laurent_qtwist k (ring_pow k z b) (modular_jq (k:A ring))))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`; `(:1)`;
                   `laurent_const(k:A ring)`;
                   `(\v:1. laurent_qexpand k p (modular_jq (k:A ring)))`]
      RING_HOMOMORPHISM_POLY_EXTEND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!n q. q IN ring_carrier(poly_ring k (:1)) /\ poly_deg k q = n
            ==> ?h. h IN ring_carrier(poly_ring k (:1)) /\
                    ring_product (laurent_field k) {b | b < p}
                      (\b. poly_extend (k,laurent_field k) (laurent_const k)
                       (\v. laurent_qtwist k (ring_pow k z b) (modular_jq k))
                       q) =
                    poly_extend (k,laurent_field k) (laurent_const (k:A ring))
                      (\v. laurent_qexpand k p (modular_jq k)) h`
    (fun th -> ASM_SMT_TAC[th]) THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN
    ASM_CASES_TAC `n = 0` THENL
     [SUBGOAL_THEN `?c. c IN ring_carrier k /\ (q:(1->num)->A) = poly_const k
         (c:A)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `q:(1->num)->A`] POLY_DEG_EQ_0) THEN
        ANTS_TAC THENL
         [UNDISCH_TAC `(q:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
          SIMP_TAC[POLY_RING; IN_ELIM_THM];
          ASM_SMT_TAC[]];
        ALL_TAC] THEN
      EXISTS_TAC `poly_const k (ring_pow k (c:A) p):(1->num)->A` THEN
      ASM_SIMP_TAC[POLY_CONST; RING_POW; POLY_EXTEND_CONST] THEN
      ASM_SIMP_TAC[RING_PRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
      UNDISCH_TAC
       `ring_homomorphism (k:A ring,laurent_field k) (laurent_const k)` THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]);
      ALL_TAC] THEN
    SUBGOAL_THEN `?a. a IN ring_carrier k /\ poly_eval k q (a:A) = ring_0 k`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `algebraically_closed_field (k:A ring)` THEN
      REWRITE_TAC[algebraically_closed_field] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `q:(1->num)->A`]
      POLY_DIVIDES_X_MINUS_ROOT) THEN
    ASM_REWRITE_TAC[ring_divides; cl_polysub] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `q1:(1->num)->A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `~((q1:(1->num)->A) = ring_0(poly_ring k (:1)))` ASSUME_TAC
    THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `poly_deg k (q:(1->num)->A) = n` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO] THEN
      ASM_REWRITE_TAC[POLY_RING; POLY_DEG_0];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `poly_deg k (q1:(1->num)->A)`) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `a:A`; `q1:(1->num)->A`] cl_deg_lin) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `poly_deg k (q:(1->num)->A) = n` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `q1:(1->num)->A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h1:(1->num)->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!b. poly_extend (k,laurent_field k) (laurent_const k)
            (\v. laurent_qtwist k (ring_pow k z b) (modular_jq k))
            (ring_mul (poly_ring k (:1))
               (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k a))
               q1) =
          ring_mul (laurent_field k)
            (ring_sub (laurent_field k)
               (laurent_qtwist k (ring_pow k z b) (modular_jq k))
               (laurent_const k (a:A)))
            (poly_extend (k,laurent_field k) (laurent_const k)
               (\v. laurent_qtwist k (ring_pow k z b) (modular_jq k)) q1)`
    ASSUME_TAC THENL
     [X_GEN_TAC `b:num` THEN
      FIRST_ASSUM(fun th ->
        let th' = SPEC `b:num` th in
        let m = MATCH_MP RING_HOMOMORPHISM_MUL th'
        and s = MATCH_MP RING_HOMOMORPHISM_SUB th' in
        ASM_SIMP_TAC[m; s; POLY_CONST; POLY_VAR_UNIV; RING_SUB]) THEN
      ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. poly_extend (k,laurent_field k) (laurent_const k)
            (\v:1. laurent_qtwist k (ring_pow k z b) (modular_jq k))
            (q1:(1->num)->A) IN
          ring_carrier(laurent_field (k:A ring))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ABBREV_TAC
     `lin = ring_mul (poly_ring (k:A ring) (:1))
              (poly_const k (ring_pow k (ring_neg k (ring_1 k)) p))
              (ring_sub (poly_ring k (:1)) (poly_const k (poly_eval k r a))
                 (poly_var k one))` THEN
    SUBGOAL_THEN `(lin:(1->num)->A) IN ring_carrier(poly_ring k (:1))`
    ASSUME_TAC THENL
     [EXPAND_TAC "lin" THEN
      ASM_SIMP_TAC[RING_MUL; RING_SUB; POLY_CONST; POLY_VAR_UNIV; RING_POW;
                   RING_NEG; RING_1; POLY_EVAL];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul (poly_ring k (:1)) lin (h1:(1->num)->A)` THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    ASM_SIMP_TAC[RING_PRODUCT_MUL; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_SUB;
                 LAURENT_CONST] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `z:A`; `r:(1->num)->A`; `a:A`]
      cl_lin) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th])) in
  let cl_comp = prove
   (`!(k:A ring) (x:((1->num)->A)#((1->num)->A)->bool) (r:(1->num)->A)
      (g:(1->num)->A).
       field k /\ x IN ring_carrier(laurent_field k) /\
       r IN ring_carrier(poly_ring k (:1)) /\
       g IN ring_carrier(poly_ring k (:1))
       ==> poly_extend (k,laurent_field k) (laurent_const k) (\v. x)
             (poly_extend (k,poly_ring k (:1)) (poly_const k) (\v. r) g) =
           poly_extend (k,laurent_field k) (laurent_const k)
             (\v. poly_extend (k,laurent_field k) (laurent_const k) (\v. x) r)
             g`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`; `(:1)`;
                   `laurent_const(k:A ring)`;
                   `(\v:1. (x:((1->num)->A)#((1->num)->A)->bool))`]
      RING_HOMOMORPHISM_POLY_EXTEND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `poly_ring (k:A ring) (:1)`;
                   `laurent_field(k:A ring)`;
                   `poly_const(k:A ring):A->(1->num)->A`; `(:1)`;
                   `(\v:1. (r:(1->num)->A))`;
                   `poly_extend (k,laurent_field k) (laurent_const k)
                      (\v:1. (x:((1->num)->A)#((1->num)->A)->bool))`;
                   `g:(1->num)->A`]
      POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV;
                   RING_HOMOMORPHISM_POLY_CONST];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:1)` THEN
    ASM_SIMP_TAC[o_THM; IN_UNIV; POLY_EXTEND_CONST] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]) in
  let cl_qe_inj = prove
   (`!(k:A ring) n (x:((1->num)->A)#((1->num)->A)->bool) y.
       field k /\ ~(n = 0) /\ x IN ring_carrier(laurent_field k) /\
       y IN ring_carrier(laurent_field k) /\
       laurent_qexpand k n x = laurent_qexpand k n y
       ==> x = y`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:int` THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (&n * i)`) THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `x:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_QEXPAND) THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `y:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_QEXPAND) THEN
    ASM_SIMP_TAC[INT_DIVIDES_RMUL; INT_DIVIDES_REFL] THEN
    SUBGOAL_THEN `(&n * i) div &n = i` SUBST1_TAC THENL
     [MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `&0:int` THEN
      ASM_SIMP_TAC[INT_OF_NUM_EQ; INT_ABS_NUM; INT_ADD_RID; INT_MUL_SYM] THEN
      ASM_ARITH_TAC;
      REWRITE_TAC[]]) in
  let cl_alg = prove
   (`!(R:B ring) (a:B) e bb f t pp c (M:num) (n:num).
       a IN ring_carrier R /\ e IN ring_carrier R /\ bb IN ring_carrier R /\
       f IN ring_carrier R /\ t IN ring_carrier R /\ pp IN ring_carrier R /\
       c IN ring_carrier R /\
       ring_mul R a (ring_pow R e M) = ring_1 R /\
       ring_mul R bb (ring_pow R f M) = ring_1 R /\
       ring_mul R pp (ring_pow R t M) = ring_1 R /\
       ring_mul R t f = ring_mul R c (ring_pow R e n)
       ==> ring_pow R a n = ring_mul R (ring_pow R c M) (ring_mul R pp bb)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul R (ring_pow R a n) (ring_pow R (ring_pow R e M) n) =
      ring_1 (R:B ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW; RING_POW_ONE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul R (ring_pow R t M) (ring_pow R f M) =
      ring_mul R (ring_pow R c M) (ring_pow R (ring_pow R e M) n):B`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_POW] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GSYM RING_POW_POW] THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_POW];
      ALL_TAC] THEN
    MAP_EVERY ABBREV_TAC
     [`an = ring_pow R (a:B) n`; `em = ring_pow R (e:B) M`;
      `fm = ring_pow R (f:B) M`; `tm = ring_pow R (t:B) M`;
      `cm = ring_pow R (c:B) M`] THEN
    SUBGOAL_THEN `(an:B) IN ring_carrier R /\ em IN ring_carrier R /\
                  fm IN ring_carrier R /\ tm IN ring_carrier R /\
                  cm IN ring_carrier R` STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["an"; "em"; "fm"; "tm"; "cm"] THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul R (an:B) (ring_mul R (ring_mul R bb fm) (ring_mul R pp tm))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL_RID; RING_1]; ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `an:B`; `fm:B`; `tm:B`; `pp:B`; `bb:B`]
     (RING_RULE
       `!r x y z w v:B. ring_mul r x (ring_mul r (ring_mul r v y)
                                        (ring_mul r w z)) =
                        ring_mul r (ring_mul r w v) (ring_mul r x
                                        (ring_mul r z y))`)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_MUL]; DISCH_THEN SUBST1_TAC]
        THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`R:B ring`; `an:B`; `cm:B`; `ring_pow R (em:B) n`;
                   `ring_mul R (pp:B) bb`]
     (RING_RULE
       `!r x y z w:B. ring_mul r w (ring_mul r x (ring_mul r y z)) =
                      ring_mul r (ring_mul r y w) (ring_mul r x z)`)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_MUL]; DISCH_THEN SUBST1_TAC]
        THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL]) in
  let cl_himg = prove
   (`!(k:A ring)
      (f:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#((1->num)->A)->
          bool))
      (g:(1->num)->A) (d:((1->num)->A)#((1->num)->A)->bool) (M:num).
       field k /\ ring_homomorphism(laurent_field k,laurent_field k) f /\
       (!c. c IN ring_carrier k ==> f(laurent_const k c) = laurent_const k c) /\
       d IN ring_carrier(laurent_field k) /\
       g IN ring_carrier(poly_ring k (:1)) /\
       ring_mul (laurent_field k)
         (poly_extend (k,laurent_field k) (laurent_const k)
             (\v. modular_jq k) g)
         (ring_pow (laurent_field k) d M) = ring_1 (laurent_field k)
       ==> ring_mul (laurent_field k)
             (poly_extend (k,laurent_field k) (laurent_const k)
                (\v. f(modular_jq k)) g)
             (ring_pow (laurent_field k) (f d) M) = ring_1 (laurent_field k)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    REPEAT(DISCH_THEN(fun th ->
      if is_eq(concl th) then LABEL_TAC "hs" th else ASSUME_TAC th)) THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`; `(:1)`;
                   `laurent_const(k:A ring)`; `(\v:1. modular_jq(k:A ring))`]
      RING_HOMOMORPHISM_POLY_EXTEND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `poly_extend (k,laurent_field k) (laurent_const k) (\v:1. modular_jq k)
        (g:(1->num)->A) IN ring_carrier(laurent_field k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL
      [`k:A ring`;
       `f:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#((1->num)->A)->
           bool)`;
       `modular_jq(k:A ring)`; `g:(1->num)->A`] cl_hom_aeval) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REMOVE_THEN "hs" (MP_TAC o AP_TERM
     `f:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#((1->num)->A)->
         bool)`) THEN
    UNDISCH_TAC `ring_homomorphism(laurent_field(k:A ring),laurent_field k)
      (f:(((1->num)->A)#((1->num)->A)->bool)->(((1->num)->A)#((1->num)->A)->
          bool))` THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; MATCH_MP RING_HOMOMORPHISM_1 th;
      RING_POW])) in
  prove
   (`!(k:A ring) (p:num) (z:A) (M:num) (g:(1->num)->A) (r:(1->num)->A).
         algebraically_closed_field k /\ prime p /\
         z IN ring_carrier k /\ ~(z = ring_0 k) /\
         g IN ring_carrier(poly_ring k (:1)) /\ r IN ring_carrier(poly_ring k
             (:1)) /\
         ring_mul (laurent_field k)
           (poly_extend (k,laurent_field k) (laurent_const k)
               (\v. modular_jq k) g)
           (ring_pow (laurent_field k)
              (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                            (poly_var integer_ring 0) modular_etaunit)) M) =
         ring_1 (laurent_field k) /\
         poly_extend (k,laurent_field k) (laurent_const k)
             (\v. modular_jq k) r =
         laurent_qexpand k p (modular_jq k) /\
         ring_sub (poly_ring (laurent_field k) (:1)) (laurent_const k o r)
           (poly_const (laurent_field k) (laurent_qexpand k p (modular_jq k))) =
         ring_product (poly_ring (laurent_field k) (:1)) {b | b < p}
           (\b. ring_sub (poly_ring (laurent_field k) (:1))
                  (poly_var (laurent_field k) one)
                  (poly_const (laurent_field k)
                    (laurent_qtwist k (ring_pow k z b) (modular_jq k)))) /\
         ring_mul (laurent_field k)
              (ring_product (laurent_field k) {b | b < p}
                (\b. laurent_qtwist k (ring_pow k z b)
                      (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                                         (poly_var integer_ring 0)
                                         modular_etaunit))))
              (laurent_qexpand k (p * p)
                (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                                   (poly_var integer_ring 0) modular_etaunit)))
                                       =
             ring_mul (laurent_field k)
              (laurent_const k (ring_product k {b | b < p}
                  (\b. ring_pow k z b)))
              (ring_pow (laurent_field k)
                (laurent_qexpand k p
                  (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                                     (poly_var integer_ring 0)
                                        modular_etaunit)))
                (p + 1))
         ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                 ring_divides (poly_ring k (:1))
                   (poly_extend (k,poly_ring k (:1)) (poly_const k) (\v. r) g)
                   (ring_mul (poly_ring k (:1)) (poly_const k c)
                      (ring_pow (poly_ring k (:1)) g (p + 1)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `~(p = 0) /\ ~(p * p = 0)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_IMP_NZ; MULT_EQ_0]; ALL_TAC] THEN
    ABBREV_TAC `dd = laurent_ofint (k:A ring)
      (ring_mul (powser_ring integer_ring {0}) (poly_var integer_ring 0)
                modular_etaunit)` THEN
    SUBGOAL_THEN `dd IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC
    THENL [EXPAND_TAC "dd" THEN ASM_SIMP_TAC[cl_sb_ofint_coeff]; ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!b. ring_pow k (z:A) b IN ring_carrier k /\
                      ~(ring_pow k z b = ring_0 k)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
    (* the hypothesis on g and the product over b *)
    SUBGOAL_THEN
     `!b. ring_mul (laurent_field k)
            (poly_extend (k,laurent_field k) (laurent_const k)
               (\v:1. laurent_qtwist k (ring_pow k z b) (modular_jq k))
               (g:(1->num)->A))
            (ring_pow (laurent_field k)
               (laurent_qtwist k (ring_pow k z b) dd) M) =
          ring_1 (laurent_field (k:A ring))` ASSUME_TAC THENL
     [X_GEN_TAC `b:num` THEN MATCH_MP_TAC cl_himg THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QTWIST; cl_pr_qtwist_const];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `z:A`; `r:(1->num)->A`;
                   `g:(1->num)->A`] cl_split) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:(1->num)->A` STRIP_ASSUME_TAC) THEN
    POP_ASSUM(LABEL_TAC "hpr") THEN
    SUBGOAL_THEN `!b. laurent_qtwist k (ring_pow k (z:A) b) dd IN
                      ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
     [X_GEN_TAC `b:num` THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `laurent_field (k:A ring)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QTWIST];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k)
        (poly_extend (k,laurent_field k) (laurent_const k)
           (\v:1. laurent_qexpand k p (modular_jq k)) (h:(1->num)->A))
        (ring_pow (laurent_field k)
           (ring_product (laurent_field k) {b:num | b < p}
              (\b. laurent_qtwist k (ring_pow k (z:A) b) dd)) M) =
      ring_1 (laurent_field (k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_PRODUCT_POW; FINITE_NUMSEG_LT] THEN
      REMOVE_THEN "hpr" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM RING_PRODUCT_MUL; FINITE_NUMSEG_LT; POLY_EXTEND;
                   RING_POW] THEN
      MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. ~(n = 0) ==> laurent_qexpand k n dd IN
                      ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `laurent_field (k:A ring)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. ~(n = 0)
          ==> ring_mul (laurent_field k)
                (poly_extend (k,laurent_field k) (laurent_const k)
                   (\v:1. laurent_qexpand k n (modular_jq k))
                   (g:(1->num)->A))
                (ring_pow (laurent_field k) (laurent_qexpand k n dd) M) =
              ring_1 (laurent_field (k:A ring))` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC cl_himg THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; LAURENT_QEXPAND_CONST];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`laurent_field (k:A ring)`;
      `poly_extend (k,laurent_field k) (laurent_const k)
         (\v:1. laurent_qexpand k p (modular_jq k)) (g:(1->num)->A)`;
      `laurent_qexpand (k:A ring) p dd`;
      `poly_extend (k,laurent_field k) (laurent_const k)
         (\v:1. laurent_qexpand k (p * p) (modular_jq k)) (g:(1->num)->A)`;
      `laurent_qexpand (k:A ring) (p * p) dd`;
      `ring_product (laurent_field k) {b:num | b < p}
         (\b. laurent_qtwist k (ring_pow k (z:A) b) dd)`;
      `poly_extend (k,laurent_field k) (laurent_const k)
         (\v:1. laurent_qexpand k p (modular_jq k)) (h:(1->num)->A)`;
      `laurent_const k (ring_product k {b:num | b < p} (\b. ring_pow k
          (z:A) b))`;
      `M:num`; `p + 1`] cl_alg) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[POLY_EXTEND; RING_PRODUCT]; DISCH_TAC] THEN
    SUBGOAL_THEN `!n x. ~(n = 0) /\ x IN ring_carrier(laurent_field (k:A ring))
                       ==> laurent_qexpand k n x IN ring_carrier(laurent_field
                           k)`
     ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `laurent_field (k:A ring)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!X. X IN ring_carrier(poly_ring k (:1))
          ==> laurent_qexpand k p
                (poly_extend (k,laurent_field k) (laurent_const k)
                   (\v:1. modular_jq k) X) =
              poly_extend (k,laurent_field k) (laurent_const k)
                (\v:1. laurent_qexpand k p (modular_jq (k:A ring))) X`
     (LABEL_TAC "hqe") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC cl_hom_aeval THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND; LAURENT_QEXPAND_CONST];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(poly_ring k (:1),laurent_field k)
        (poly_extend (k,laurent_field k) (laurent_const k)
           (\v:1. laurent_qexpand k p (modular_jq (k:A ring))))`
     (LABEL_TAC "hA") THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_extend (k,laurent_field k) (laurent_const k)
        (\v:1. laurent_qexpand k p (modular_jq (k:A ring))) r =
      laurent_qexpand k (p * p) (modular_jq k)` ASSUME_TAC THENL
     [USE_THEN "hqe" (MP_TAC o SPEC `r:(1->num)->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[LAURENT_QEXPAND_QEXPAND];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow (poly_ring k (:1)) (g:(1->num)->A) (p + 1) =
      ring_mul (poly_ring k (:1))
        (poly_const k (ring_pow k (ring_product k {b:num | b < p}
                                     (\b. ring_pow k (z:A) b)) M))
        (ring_mul (poly_ring k (:1)) (h:(1->num)->A)
           (poly_extend (k,poly_ring k (:1)) (poly_const k) (\v:1. r) g))`
     ASSUME_TAC THENL
     [MATCH_MP_TAC cl_aeval_inj THEN
      ASM_SIMP_TAC[RING_POW; RING_MUL; POLY_EXTEND; POLY_CONST; RING_PRODUCT]
          THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[RING_POW; RING_MUL; POLY_EXTEND; POLY_CONST; RING_PRODUCT]
          THEN
      MATCH_MP_TAC cl_qe_inj THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `p:num`] THEN
      ASM_SIMP_TAC[POLY_EXTEND; RING_POW; RING_MUL; POLY_CONST; RING_PRODUCT]
          THEN
      USE_THEN "hA" (fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
        MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW; RING_MUL; POLY_EXTEND;
        POLY_CONST; RING_PRODUCT; POLY_EXTEND_CONST; cl_comp;
        MATCH_MP RING_HOMOMORPHISM_POW
         (ASSUME `ring_homomorphism (k,laurent_field k)
                    (laurent_const (k:A ring))`)]);
      ALL_TAC] THEN
    EXISTS_TAC `ring_1 (k:A ring)` THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN
    MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_SIMP_TAC[POLY_CONST; RING_1] THEN
    REWRITE_TAC[ring_divides] THEN
    ASM_SIMP_TAC[POLY_EXTEND; RING_POW; RING_MUL; POLY_CONST; RING_PRODUCT] THEN
    EXISTS_TAC
     `ring_mul (poly_ring k (:1))
        (poly_const k (ring_pow k (ring_product k {b:num | b < p}
                                     (\b. ring_pow k (z:A) b)) M))
        (h:(1->num)->A)` THEN
    ASM_SIMP_TAC[POLY_EXTEND; RING_POW; RING_MUL; POLY_CONST; RING_PRODUCT] THEN
    MP_TAC(ISPECL
     [`poly_ring (k:A ring) (:1)`;
      `poly_const k (ring_pow k (ring_product k {b:num | b < p}
                                   (\b. ring_pow k (z:A) b)) M):(1->num)->A`;
      `h:(1->num)->A`;
      `poly_extend (k,poly_ring k (:1)) (poly_const k) (\v:1. r)
         (g:(1->num)->A)`]
     (RING_RULE
       `!r x y z:B. ring_mul r x (ring_mul r y z) =
                    ring_mul r z (ring_mul r x y)`)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[POLY_EXTEND; RING_POW; POLY_CONST; RING_PRODUCT];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[]);;

