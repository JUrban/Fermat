(* ========================================================================= *)
(* Over a field                                                              *)
(* k with a primitive p-th root of unity z (p prime), a polynomial R over    *)
(* k with R(j) = j(q^p) is monic of degree p, and over the Laurent field     *)
(* R - j(q^p) is the product of the factors X - j(z^b q) for b < p.          *)
(* The Laurent field over k is laurent_field k with the constants            *)
(* laurent_const k; j is modular_jq k; j(q^p) is laurent_qexpand k p         *)
(* (modular_jq k); the twist q -> u q is laurent_qtwist k u; R(j) is         *)
(* poly_extend (k,laurent_field k) (laurent_const k) (\v. modular_jq k) r; R *)
(* over the Laurent field is laurent_const k o r.                            *)
(* ========================================================================= *)

needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_phigen.ml";;

(* ------------------------------------------------------------------------- *)
(* A primitive p-th root of unity z is z IN ring_carrier k /\ ring_order k z *)
(* = p. Degree and                                                           *)
(* monicity come from the coefficients at q^-p; the p twists                 *)
(* j(z^b q) are roots of R - j(q^p) (twisting fixes j(q^p)) and are          *)
(* distinct (their coefficients at q^-1 are the inverses of z^b), so         *)
(* MONIC_POLY_EQ_ROOTS_PRODUCT gives the product.                            *)
(* ------------------------------------------------------------------------- *)

let STARBANK_PRESS =
  let sbp_aeval = prove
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
  let sbp_jqn = prove
   (`!(k:A ring) (p:num).
       field k /\ ~(p = 0)
       ==> laurent_coeff k (--(&p)) (laurent_qexpand k p (modular_jq k)) =
           ring_1 k /\
           !i:int. i < --(&p)
                   ==> laurent_coeff k i (laurent_qexpand k p (modular_jq k)) =
                       ring_0 k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND] THEN
    SUBGOAL_THEN `&0 < (&p:int)` ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[INT_ARITH `--(&p):int = &p * --(&1)`] THEN
      SUBGOAL_THEN `(&p:int) divides &p * --(&1)` (fun th -> REWRITE_TAC[th])
      THENL [REWRITE_TAC[int_divides] THEN MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MC_INT_DIV_LMUL; MODULAR_JQ_COEFF_NEG1];
      X_GEN_TAC `i:int` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `m:int` SUBST_ALL_TAC o
        REWRITE_RULE[int_divides]) THEN
      ASM_SIMP_TAC[MC_INT_DIV_LMUL] THEN
      MP_TAC(ISPECL [`k:A ring`; `1`; `m:int`] MODULAR_JQ_POW_COEFF_LT) THEN
      ASM_SIMP_TAC[RING_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `(&p:int) * m < --(&p)` THEN
      ONCE_REWRITE_TAC[INT_ARITH `--(&p):int = &p * --(&1)`] THEN
      ASM_SIMP_TAC[INT_LT_LMUL_EQ] THEN INT_ARITH_TAC]) in
  let sbp_deg = prove
   (`!(k:A ring) (p:num) (r:(1->num)->A).
       field k /\ ~(p = 0) /\ r IN ring_carrier(poly_ring k (:1)) /\
       poly_extend (k,laurent_field k) (laurent_const k) (\v. modular_jq k) r =
       laurent_qexpand k p (modular_jq k)
       ==> poly_deg k r = p /\ monic k r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `r:(1->num)->A`] sbp_aeval) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ra") (LABEL_TAC "rb")) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`] sbp_jqn) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jc") (LABEL_TAC "jd")) THEN
    SUBGOAL_THEN `poly_deg k (r:(1->num)->A) = p` ASSUME_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `~(d < p) /\ ~(p < d) ==> d:num = p`) THEN
      CONJ_TAC THEN DISCH_TAC THENL
       [REMOVE_THEN "ra" (MP_TAC o SPEC `--(&p):int`) THEN
        ASM_REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT] THEN
        ASM_MESON_TAC[FIELD_NONTRIVIAL];
        SUBGOAL_THEN `coeff (poly_deg k r) (r:(1->num)->A) = ring_0 k`
        ASSUME_TAC THENL
         [REMOVE_THEN "rb" (SUBST1_TAC o SYM) THEN
          REMOVE_THEN "jd" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[INT_LT_NEG2; INT_OF_NUM_LT];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `r:(1->num)->A`;
                       `poly_deg k (r:(1->num)->A)`] POLY_DEG_EQ_COEFF_EQ) THEN
        ANTS_TAC THENL
         [UNDISCH_TAC `(r:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
          SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_ARITH_TAC]];
      ASM_REWRITE_TAC[] THEN REMOVE_THEN "rb" (MP_TAC o SYM) THEN
      ASM_REWRITE_TAC[monic]]) in
  let sbp_qtconst = prove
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
  let sbp_evtwist = prove
   (`!(k:A ring) (p:num) (u:A) (r:(1->num)->A).
       field k /\ ~(p = 0) /\ u IN ring_carrier k /\ ~(u = ring_0 k) /\
       ring_pow k u p = ring_1 k /\ r IN ring_carrier(poly_ring k (:1)) /\
       poly_extend (k,laurent_field k) (laurent_const k) (\v. modular_jq k) r =
       laurent_qexpand k p (modular_jq k)
       ==> poly_eval (laurent_field k) (laurent_const k o r)
             (laurent_qtwist k u (modular_jq k)) =
           laurent_qexpand k p (modular_jq k)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`] RING_HOMOMORPHISM_LAURENT_QTWIST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`; `modular_jq(k:A ring)`]
      LAURENT_COEFF_QTWIST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    REWRITE_TAC[poly_eval] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`;
                   `laurent_const(k:A ring)`;
                   `(\v:1. laurent_qtwist k (u:A) (modular_jq k))`;
                   `r:(1->num)->A`] POLY_EXTEND_EVALUATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `laurent_qtwist k (u:A)
        (poly_extend (k,laurent_field k) (laurent_const k)
           (\v:1. modular_jq k) (r:(1->num)->A))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`;
                     `laurent_field(k:A ring)`; `laurent_const(k:A ring)`;
                     `(:1)`; `(\v:1. modular_jq (k:A ring))`;
                     `laurent_qtwist k (u:A)`; `r:(1->num)->A`]
        POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:1)` THEN
      ASM_SIMP_TAC[o_THM; IN_UNIV; sbp_qtconst];
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[LAURENT_QTWIST_QEXPAND; LAURENT_QTWIST_1]]) in
  let sbp_twinj = prove
   (`!(k:A ring) (p:num) (z:A) (b:num) (c:num).
       field k /\ z IN ring_carrier k /\ ring_order k z = p /\ ~(p = 0) /\
       b < p /\ c < p /\
       laurent_qtwist k (ring_pow k z b) (modular_jq k) =
       laurent_qtwist k (ring_pow k z c) (modular_jq k)
       ==> b = c`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_pow k (z:A) p = ring_1 k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_regular k (z:A)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; FIELD_IMP_INTEGRAL_DOMAIN] THEN
      DISCH_TAC THEN UNDISCH_TAC `ring_pow k (z:A) p = ring_1 k` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. ring_pow k (z:A) n IN ring_carrier k /\
          ~(ring_pow k (z:A) n = ring_0 k) /\ ring_unit k (ring_pow k z n)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `n:num`] RING_REGULAR_POW) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; FIELD_IMP_INTEGRAL_DOMAIN;
                   FIELD_UNIT];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `ring_pow k (z:A) b = ring_pow k z c` MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (--(&1))`) THEN
      ASM_SIMP_TAC[LAURENT_COEFF_QTWIST; MODULAR_JQ_COEFF_NEG1] THEN
      REWRITE_TAC[GROUP_ZPOW_POW] THEN
      ASM_SIMP_TAC[GROUP_POW_1; UNIT_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_INV] THEN
      DISCH_THEN(MP_TAC o AP_TERM `ring_inv (k:A ring)`) THEN
      ASM_SIMP_TAC[RING_INV_INV];
      ASM_SIMP_TAC[RING_POW_EQ] THEN ASM_MESON_TAC[CONG_IMP_EQ]]) in
  prove
   (`!(k:A ring) (p:num) (z:A) (r:(1->num)->A).
       field k /\ prime p /\ z IN ring_carrier k /\ ring_order k z = p /\
       r IN ring_carrier(poly_ring k (:1)) /\
       poly_extend (k,laurent_field k) (laurent_const k) (\v. modular_jq k) r =
       laurent_qexpand k p (modular_jq k)
       ==> monic k r /\ poly_deg k r = p /\
           ring_sub (poly_ring (laurent_field k) (:1)) (laurent_const k o r)
             (poly_const (laurent_field k) (laurent_qexpand k p
                 (modular_jq k))) =
           ring_product (poly_ring (laurent_field k) (:1)) {b | b < p}
             (\b. ring_sub (poly_ring (laurent_field k) (:1))
                    (poly_var (laurent_field k) one)
                    (poly_const (laurent_field k)
                      (laurent_qtwist k (ring_pow k z b) (modular_jq k))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `r:(1->num)->A`] sbp_deg) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_pow k (z:A) p = ring_1 k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_regular k (z:A)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; FIELD_IMP_INTEGRAL_DOMAIN] THEN
      DISCH_TAC THEN UNDISCH_TAC `ring_pow k (z:A) p = ring_1 k` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. ring_pow k (z:A) n IN ring_carrier k /\
          ~(ring_pow k (z:A) n = ring_0 k)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `n:num`] RING_REGULAR_POW) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `modular_jq(k:A ring)`]
      LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`;
                   `laurent_const(k:A ring)`; `r:(1->num)->A`]
      MONIC_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[TRIVIAL_RING_10] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[FIELD_NONTRIVIAL]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_field(k:A ring)`;
                   `laurent_const(k:A ring)`; `(:1)`; `r:(1->num)->A`]
      IN_RING_POLYNOMIAL_CARRIER_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_polynomial (laurent_field k) (laurent_const k o (r:(1->num)->A))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `laurent_const k o (r:(1->num)->A) IN
                   ring_carrier(poly_ring (laurent_field k) (:1))` THEN
      SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN
    MATCH_MP_TAC MONIC_POLY_EQ_ROOTS_PRODUCT THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
                 IN_ELIM_THM; POLY_DEG_SUB_CONST; POLY_RING_CLAUSES;
                 SUBSET_UNIV; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_CONST;
                 POLY_EVAL_SUB; POLY_EVAL_CONST] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[monic] THEN
      ASM_SIMP_TAC[POLY_DEG_SUB_CONST; COEFF_POLY_SUB; COEFF_POLY_CONST] THEN
      UNDISCH_TAC `monic (laurent_field k) (laurent_const k o (r:(1->num)->A))`
          THEN
      ASM_SIMP_TAC[monic; RING_SUB_RZERO; RING_1];
      X_GEN_TAC `b:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_pow k (z:A) b`; `modular_jq(k:A ring)`]
        LAURENT_COEFF_QTWIST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `p:num`; `ring_pow k (z:A) b`;
                     `r:(1->num)->A`] sbp_evtwist) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
        ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_SUB_REFL]];
      MAP_EVERY X_GEN_TAC [`b:num`; `c:num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC sbp_twinj THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `p:num`; `z:A`] THEN
      ASM_REWRITE_TAC[]]);;

