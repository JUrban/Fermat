(* ========================================================================= *)
(* The j-family and the supersingular j-set: for a prime q >= 5 and an       *)
(* algebraically closed field k of characteristic q, the Hasse invariant of  *)
(* the j-family (1, 0, 0, -36 t, -t) over k[t] (FLT/modcurve_hassejfam.ml)   *)
(* vanishes at 1 / (a - 1728) for every supersingular j-invariant a <> 1728, *)
(* and every root t with 1 + 1728 t <> 0 gives the supersingular j-invariant *)
(* 1728 + 1 / t.                                                             *)
(* ========================================================================= *)

needs "FLT/modcurve_ssjbridge.ml";;
needs "FLT/modcurve_hassejfam.ml";;

(* ------------------------------------------------------------------------- *)
(* EC_HASSE_INVARIANT_JFAMILY_EVAL_SSJSET: over an algebraically closed      *)
(* field k of prime characteristic q >= 5, for a supersingular j-invariant a *)
(* (a IN ec_ssjset q k) with a <> 1728 the Hasse invariant of the j-family   *)
(* (a polynomial in k[t]) vanishes at t = 1 / (a - 1728). Route: its value   *)
(* at t is the Hasse invariant of the fibre E_t = (1, 0, 0, -36 t, -t)       *)
(* (jfe_eval_hasse, by EC_HASSE_INVARIANT_MAP). If 1 + 1728 t = 0 (the       *)
(* cusp), the two-torsion cubic of E_t is 4 (X - 144 t)^3 (jfe_cusp_alg,     *)
(* jfe_cusp_form) and its relevant coefficient is a multiple of              *)
(* binom(3m,2m), m = (q - 1) / 2, which q divides (jfe_binom_div,            *)
(* jfe_cusp_zero). Otherwise E_t is elliptic with j-invariant 1728 + 1 / t = *)
(* a (jfe_fibre_c4disc, jfe_fibre_jinv, jfe_inv_shift), so                   *)
(* SS_JSET_HASSE_JINV_EQ and EC_SSJSET_EQ_SS_JSET_HASSE give Hasse invariant *)
(* 0.                                                                        *)
(* ------------------------------------------------------------------------- *)

let EC_HASSE_INVARIANT_JFAMILY_EVAL_SSJSET =
  let jfe_eval_hasse = prove
   (`!q (k:A ring) t.
       t IN ring_carrier k
       ==> poly_evaluate k
             (ec_hasse_invariant q
               (poly_ring k (:1),ring_1 (poly_ring k (:1)),
                ring_0 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
                ring_mul (poly_ring k (:1))
                 (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring
                   k (:1)) 36))
                 (poly_var k one),
                ring_neg (poly_ring k (:1)) (poly_var k one))) (\v. t) =
           ec_hasse_invariant q
            (k,ring_1 k,ring_0 k,ring_0 k,
             ring_mul k (ring_neg k (ring_of_num k 36)) t,ring_neg k t)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(poly_ring k (:1),k)
                    (\p. poly_evaluate (k:A ring) p (\v:1. t))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EVALUATE THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`q:num`; `poly_ring (k:A ring) (:1)`; `k:A ring`;
      `\p. poly_evaluate (k:A ring) p (\v:1. t)`;
      `ring_1 (poly_ring (k:A ring) (:1))`; `ring_0 (poly_ring (k:A
        ring) (:1))`;
      `ring_0 (poly_ring (k:A ring) (:1))`;
      `ring_mul (poly_ring k (:1))
        (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 36))
        (poly_var (k:A ring) one)`;
      `ring_neg (poly_ring k (:1)) (poly_var (k:A ring) one)`]
      EC_HASSE_INVARIANT_MAP) THEN
    ASM_SIMP_TAC[RING_1; RING_0; RING_MUL; RING_NEG; RING_OF_NUM;
                 POLY_VAR_UNIV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_NEG th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th)) THEN
    REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_NEG; RING_OF_NUM; POLY_VAR_UNIV; RING_MUL;
                 POLY_EVALUATE_VAR]) in
  let jfe_fibre_c4disc = prove
   (`!(k:A ring) t.
       t IN ring_carrier k
       ==> ec_c4(k,ring_1 k,ring_0 k,ring_0 k,
                 ring_mul k (ring_neg k (ring_of_num k 36)) t,ring_neg k t) =
           ring_add k (ring_1 k) (ring_mul k (ring_of_num k 1728) t) /\
           ec_disc(k,ring_1 k,ring_0 k,ring_0 k,
                   ring_mul k (ring_neg k (ring_of_num k 36)) t,ring_neg k t) =
           ring_mul k t
            (ring_pow k (ring_add k (ring_1 k) (ring_mul k
              (ring_of_num k 1728) t))
              2)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    RING_TAC) in
  let jfe_fibre_jinv = prove
   (`!(k:A ring) t.
       field k /\ t IN ring_carrier k /\ ~(t = ring_0 k) /\
       ~(ring_add k (ring_1 k) (ring_mul k (ring_of_num k 1728) t) = ring_0 k)
       ==> ~(ec_disc(k,ring_1 k,ring_0 k,ring_0 k,
                     ring_mul k (ring_neg k (ring_of_num k 36))
                       t,ring_neg k t) =
             ring_0 k) /\
           ec_jinv(k,ring_1 k,ring_0 k,ring_0 k,
                   ring_mul k (ring_neg k (ring_of_num k 36)) t,ring_neg k t) =
           ring_add k (ring_of_num k 1728) (ring_inv k t)`,
    REPEAT GEN_TAC THEN SIMP_TAC[ec_jinv; jfe_fibre_c4disc] THEN FIELD_TAC) in
  let jfe_binom_div = prove
   (`!q. prime q /\ 5 <= q
         ==> q divides binom(3 * ((q - 1) DIV 2),2 * ((q - 1) DIV 2))`,
    GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP PRIME_ODD) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC o
      REWRITE_RULE[ODD_EXISTS]) THEN
    SIMP_TAC[SUC_SUB1; DIV_MULT; ARITH_EQ] THEN
    MP_TAC(SPECL [`j:num`; `2 * j:num`] BINOM_FACT) THEN
    REWRITE_TAC[ARITH_RULE `j + 2 * j = 3 * j:num`] THEN
    SUBGOAL_THEN `SUC(2 * j) divides FACT(3 * j)` MP_TAC THENL
     [ASM_SIMP_TAC[DIVIDES_FACT_PRIME] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o C EQ_MP th o
      AP_TERM `(divides) (SUC(2 * j))` o SYM)) THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DIVIDES_FACT_PRIME;
                 ARITH_RULE `~(SUC(2 * j) <= j)`;
                 ARITH_RULE `~(SUC(2 * j) <= 2 * j)`]) in
  let jfe_cusp_alg = prove
   (`!(r:B ring) x c.
       x IN ring_carrier r /\ c IN ring_carrier r /\
       ring_add r (ring_1 r) (ring_mul r (ring_of_num r 1728) c) = ring_0 r
       ==> ring_add r (ring_mul r (ring_of_num r 4) (ring_pow r x 3))
            (ring_add r (ring_mul r (ring_1 r) (ring_pow r x 2))
             (ring_add r
               (ring_mul r (ring_mul r (ring_neg r (ring_of_num r 144)) c) x)
               (ring_mul r (ring_neg r (ring_of_num r 4)) c))) =
           ring_mul r (ring_of_num r 4)
            (ring_pow r
              (ring_add r (ring_mul r (ring_1 r) (ring_pow r x 1))
                (ring_mul r (ring_mul r (ring_neg r (ring_of_num r 144)) c)
                  (ring_pow r x 0))) 3)`,
    RING_TAC) in
  let jfe_cusp_form = prove
   (`!q (k:A ring) t.
       t IN ring_carrier k /\
       ring_add k (ring_1 k) (ring_mul k (ring_of_num k 1728) t) = ring_0 k
       ==> ec_hasse_invariant q
            (k,ring_1 k,ring_0 k,ring_0 k,
             ring_mul k (ring_neg k (ring_of_num k 36)) t,ring_neg k t) =
           coeff (q - 1)
            (ring_pow (poly_ring k (:1))
              (ring_mul (poly_ring k (:1)) (poly_const k (ring_of_num k 4))
                (ring_pow (poly_ring k (:1))
                  (ring_add (poly_ring k (:1))
                    (ring_mul (poly_ring k (:1)) (poly_const k (ring_1 k))
                      (ring_pow (poly_ring k (:1)) (poly_var k one) 1))
                    (ring_mul (poly_ring k (:1))
                      (poly_const k
                        (ring_mul k (ring_neg k (ring_of_num k 144)) t))
                      (ring_pow (poly_ring k (:1)) (poly_var k one) 0))) 3))
              ((q - 1) DIV 2))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ec_hasse_invariant] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ec_b2(k,ring_1 k,ring_0 k,ring_0 k,
                  ring_mul k (ring_neg k (ring_of_num k 36)) t,ring_neg k t)
                    = ring_1 k /\
      ring_mul k (ring_of_num k 2) (ec_b4(k,ring_1 k,ring_0 k,ring_0 k,
                  ring_mul k (ring_neg k (ring_of_num k 36)) t,ring_neg k t)) =
      ring_mul k (ring_neg k (ring_of_num k 144)) t /\
      ec_b6(k,ring_1 k,ring_0 k,ring_0 k,
                  ring_mul k (ring_neg k (ring_of_num k 36)) t,ring_neg k t) =
      ring_mul k (ring_neg k (ring_of_num k 4)) (t:A)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN RING_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
    DISCH_THEN(fun th ->
      MP_TAC(AP_TERM `poly_const (k:A ring):A->(1->num)->A`
        (ASSUME `ring_add k (ring_1 k) (ring_mul k (ring_of_num k 1728) t) =
                 ring_0 (k:A ring)`)) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_NEG th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th)) THEN
    MAP_EVERY (fun _ -> DISCH_TAC) (1--7) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_b2; ec_b4; ec_b6]) THEN
    ASM_SIMP_TAC[ec_b2; ec_b4; ec_b6; RING_ADD; RING_MUL; RING_NEG;
                 RING_OF_NUM; RING_1; RING_0; RING_POW] THEN
    SUBGOAL_THEN `poly_const k (t:A) IN ring_carrier(poly_ring k (:1)) /\
                  poly_var (k:A ring) one IN ring_carrier(poly_ring k (:1))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV];
      ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC jfe_cusp_alg THEN ASM_REWRITE_TAC[]) in
  let jfe_coeff_lmul = prove
   (`!(r:A ring) c p d.
       c IN ring_carrier r /\ p IN ring_carrier(poly_ring r (:1))
       ==> coeff d (ring_mul (poly_ring r (:1)) (poly_const r c) p) =
           ring_mul r c (coeff d p)`,
    REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN
    SIMP_TAC[COEFF_POLY_LMUL; RING_POLYNOMIAL_IMP_POWERSERIES]) in
  let jfe_cusp_zero = prove
   (`!q (k:A ring) t.
       prime q /\ 5 <= q /\ ring_char k = q /\ t IN ring_carrier k /\
       ring_add k (ring_1 k) (ring_mul k (ring_of_num k 1728) t) = ring_0 k
       ==> ec_hasse_invariant q
            (k,ring_1 k,ring_0 k,ring_0 k,
             ring_mul k (ring_neg k (ring_of_num k 36)) t,ring_neg k t) =
           ring_0 k`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[jfe_cusp_form] THEN
    SUBGOAL_THEN `q - 1 = 2 * ((q - 1) DIV 2)` MP_TAC THENL
     [FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP PRIME_ODD) THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC o
        REWRITE_RULE[ODD_EXISTS]) THEN
      SIMP_TAC[SUC_SUB1; DIV_MULT; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_of_num k (binom(3 * ((q - 1) DIV 2),2 * ((q - 1) DIV 2))) =
      ring_0 (k:A ring)` MP_TAC THENL
     [ASM_SIMP_TAC[RING_OF_NUM_EQ_0; jfe_binom_div]; ALL_TAC] THEN
    ABBREV_TAC `m = (q - 1) DIV 2` THEN REPEAT DISCH_TAC THEN
    ABBREV_TAC `c = ring_mul k (ring_neg k (ring_of_num k 144)) (t:A)` THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_MUL; RING_NEG; RING_OF_NUM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1 k:A`; `c:A`; `1:num`; `0:num`;
      `3 * m:num`;
                   `q - 1:num`] COEFF_POLY_BINOMIAL_MONOMIALS) THEN
    ASM_REWRITE_TAC[RING_1] THEN
    ABBREV_TAC
     `B = ring_add (poly_ring k (:1))
           (ring_mul (poly_ring k (:1)) (poly_const k (ring_1 k))
             (ring_pow (poly_ring k (:1)) (poly_var k one) 1))
           (ring_mul (poly_ring k (:1)) (poly_const k (c:A))
             (ring_pow (poly_ring k (:1)) (poly_var k one) 0))` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `B IN ring_carrier(poly_ring (k:A ring) (:1))` ASSUME_TAC THENL
     [EXPAND_TAC "B" THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_POW; POLY_CONST; POLY_VAR_UNIV;
                   RING_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; POLY_CONST; RING_OF_NUM;
                 RING_POW_POW] THEN
    SUBGOAL_THEN
     `ring_pow (poly_ring k (:1)) (poly_const k (ring_of_num k 4)) m =
      poly_const k (ring_pow k (ring_of_num (k:A ring) 4) m)` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
       (MATCH_MP RING_HOMOMORPHISM_POW
         (ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST))) THEN
      REWRITE_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[jfe_coeff_lmul; RING_POW; RING_OF_NUM] THEN
    MATCH_MP_TAC(MESON[RING_MUL_RZERO]
     `(x:A) IN ring_carrier r /\ y = ring_0 r ==> ring_mul r x y =
       ring_0 r`) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_OF_NUM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `i:num` THEN BETA_TAC THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `i = 2 * m:num` SUBST_ALL_TAC THENL [ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_1]) in
  let jfe_inv_shift = prove
   (`!(k:A ring) a.
       field k /\ a IN ring_carrier k /\ ~(a = ring_of_num k 1728)
       ==> ring_inv k (ring_sub k a (ring_of_num k 1728)) IN ring_carrier k /\
           ~(ring_inv k (ring_sub k a (ring_of_num k 1728)) = ring_0 k) /\
           ring_add k (ring_of_num k 1728)
            (ring_inv k (ring_inv k (ring_sub k a (ring_of_num k 1728)))) = a`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit k (ring_sub k a (ring_of_num k 1728):A)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_OF_NUM; RING_SUB_EQ_0];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_INV_INV) THEN
    ASM_SIMP_TAC[RING_INV; RING_SUB; RING_OF_NUM; FIELD_INV_EQ_0;
                 RING_SUB_EQ_0] THEN
    UNDISCH_TAC `(a:A) IN ring_carrier k` THEN RING_TAC) in
  prove
   (`!q (k:A ring) a.
       prime q /\ 5 <= q /\ algebraically_closed_field k /\ ring_char k = q /\
       a IN ec_ssjset q k /\ ~(a = ring_of_num k 1728)
       ==> poly_eval k
            (ec_hasse_invariant q
              (poly_ring k (:1),ring_1 (poly_ring k (:1)),
               ring_0 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
               ring_mul (poly_ring k (:1))
                (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring
                  k (:1)) 36))
                (poly_var k one),
               ring_neg (poly_ring k (:1)) (poly_var k one)))
            (ring_inv k (ring_sub k a (ring_of_num k 1728))) = ring_0 k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `(a:A) IN ec_ssjset q k` THEN
      SIMP_TAC[ec_ssjset; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`] jfe_inv_shift) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_inv k (ring_sub k a (ring_of_num k 1728)):A`,`t:A`) THEN
    GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[poly_eval; jfe_eval_hasse] THEN
    ASM_CASES_TAC
     `ring_add k (ring_1 k) (ring_mul k (ring_of_num k 1728) t) =
      ring_0 (k:A ring)` THENL
     [MATCH_MP_TAC jfe_cusp_zero THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `t:A`] jfe_fibre_jinv) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`; `ring_1 k:A`; `ring_0 k:A`;
                   `ring_0 k:A`; `ring_mul k (ring_neg k (ring_of_num
                     k 36)) t:A`;
                   `ring_neg k t:A`; `a:A`] SS_JSET_HASSE_JINV_EQ) THEN
    ASM_SIMP_TAC[RING_1; RING_0; RING_MUL; RING_NEG; RING_OF_NUM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`] EC_SSJSET_EQ_SS_JSET_HASSE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* EC_SSJSET_OF_HASSE_INVARIANT_JFAMILY_EVAL: conversely, if the Hasse       *)
(* invariant of the j-family vanishes at t and 1 + 1728 t <> 0, then t <> 0  *)
(* (the value at 0 is 1 by EC_HASSE_INVARIANT_JFAMILY) and 1728 + 1 / t is   *)
(* a supersingular j-invariant: the fibre E_t is elliptic with that          *)
(* j-invariant and Hasse invariant 0 (jfe_eval_hasse, jfe_fibre_jinv,        *)
(* SS_JSET_HASSE_JINV_EQ, EC_SSJSET_EQ_SS_JSET_HASSE).                       *)
(* ------------------------------------------------------------------------- *)

let EC_SSJSET_OF_HASSE_INVARIANT_JFAMILY_EVAL =
  let jfe_eval_hasse = prove
   (`!q (k:A ring) t.
       t IN ring_carrier k
       ==> poly_evaluate k
             (ec_hasse_invariant q
               (poly_ring k (:1),ring_1 (poly_ring k (:1)),
                ring_0 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
                ring_mul (poly_ring k (:1))
                 (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring
                   k (:1)) 36))
                 (poly_var k one),
                ring_neg (poly_ring k (:1)) (poly_var k one))) (\v. t) =
           ec_hasse_invariant q
            (k,ring_1 k,ring_0 k,ring_0 k,
             ring_mul k (ring_neg k (ring_of_num k 36)) t,ring_neg k t)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(poly_ring k (:1),k)
                    (\p. poly_evaluate (k:A ring) p (\v:1. t))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EVALUATE THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`q:num`; `poly_ring (k:A ring) (:1)`; `k:A ring`;
      `\p. poly_evaluate (k:A ring) p (\v:1. t)`;
      `ring_1 (poly_ring (k:A ring) (:1))`; `ring_0 (poly_ring (k:A
        ring) (:1))`;
      `ring_0 (poly_ring (k:A ring) (:1))`;
      `ring_mul (poly_ring k (:1))
        (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 36))
        (poly_var (k:A ring) one)`;
      `ring_neg (poly_ring k (:1)) (poly_var (k:A ring) one)`]
      EC_HASSE_INVARIANT_MAP) THEN
    ASM_SIMP_TAC[RING_1; RING_0; RING_MUL; RING_NEG; RING_OF_NUM;
                 POLY_VAR_UNIV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_NEG th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th)) THEN
    REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_NEG; RING_OF_NUM; POLY_VAR_UNIV; RING_MUL;
                 POLY_EVALUATE_VAR]) in
  let jfe_fibre_c4disc = prove
   (`!(k:A ring) t.
       t IN ring_carrier k
       ==> ec_c4(k,ring_1 k,ring_0 k,ring_0 k,
                 ring_mul k (ring_neg k (ring_of_num k 36)) t,ring_neg k t) =
           ring_add k (ring_1 k) (ring_mul k (ring_of_num k 1728) t) /\
           ec_disc(k,ring_1 k,ring_0 k,ring_0 k,
                   ring_mul k (ring_neg k (ring_of_num k 36)) t,ring_neg k t) =
           ring_mul k t
            (ring_pow k (ring_add k (ring_1 k) (ring_mul k
              (ring_of_num k 1728) t))
              2)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    RING_TAC) in
  let jfe_fibre_jinv = prove
   (`!(k:A ring) t.
       field k /\ t IN ring_carrier k /\ ~(t = ring_0 k) /\
       ~(ring_add k (ring_1 k) (ring_mul k (ring_of_num k 1728) t) = ring_0 k)
       ==> ~(ec_disc(k,ring_1 k,ring_0 k,ring_0 k,
                     ring_mul k (ring_neg k (ring_of_num k 36))
                       t,ring_neg k t) =
             ring_0 k) /\
           ec_jinv(k,ring_1 k,ring_0 k,ring_0 k,
                   ring_mul k (ring_neg k (ring_of_num k 36)) t,ring_neg k t) =
           ring_add k (ring_of_num k 1728) (ring_inv k t)`,
    REPEAT GEN_TAC THEN SIMP_TAC[ec_jinv; jfe_fibre_c4disc] THEN FIELD_TAC) in
  let jfe_hasse_in = prove
   (`!q (f:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_hasse_invariant q (f,a1,a2,a3,a4,a6) IN ring_carrier f`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ec_hasse_invariant] THEN
    MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
    MATCH_MP_TAC(MESON[POLY_RING_CLAUSES; IN_ELIM_THM]
     `!x. x IN ring_carrier(poly_ring (f:A ring) (:1)) ==> ring_polynomial f x`)
    THEN
    REPEAT(((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL) THEN
            CONJ_TAC) ORELSE MATCH_MP_TAC RING_POW) THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV; RING_OF_NUM; RING_ADD; RING_MUL;
                 RING_POW; ec_b2; ec_b4; ec_b6]) in
  prove
   (`!q (k:A ring) t.
       prime q /\ 5 <= q /\ algebraically_closed_field k /\ ring_char k = q /\
       t IN ring_carrier k /\
       poly_eval k
        (ec_hasse_invariant q
          (poly_ring k (:1),ring_1 (poly_ring k (:1)),
           ring_0 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
           ring_mul (poly_ring k (:1))
            (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 36))
            (poly_var k one),
           ring_neg (poly_ring k (:1)) (poly_var k one))) t = ring_0 k /\
       ~(ring_add k (ring_1 k) (ring_mul k (ring_of_num k 1728) t) = ring_0 k)
       ==> ~(t = ring_0 k) /\
           ring_add k (ring_of_num k 1728) (ring_inv k t) IN ec_ssjset q k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`q:num`; `k:A ring`] EC_HASSE_INVARIANT_JFAMILY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      W(fun (asl,w) ->
        let h = rand(lhand(lhand w)) in
        SUBGOAL_THEN (mk_comb(mk_comb(
          `(IN):((1->num)->A)->(((1->num)->A)->bool)->bool`, h),
          `ring_carrier(poly_ring (k:A ring) (:1))`)) ASSUME_TAC THENL
         [MATCH_MP_TAC jfe_hasse_in THEN
          SIMP_TAC[RING_1; RING_0; RING_MUL; RING_NEG; RING_OF_NUM;
                   POLY_VAR_UNIV];
          ALL_TAC]) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=)
        `poly_eval:A ring->((1->num)->A)->A->A`)) (concl th))) THEN
      ASM_SIMP_TAC[POLY_EVAL_AT_0] THEN
      MP_TAC(ISPEC `k:A ring` FIELD_NONTRIVIAL) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`; `ring_1 (k:A ring)`;
      `ring_0 (k:A ring)`;
      `ring_0 (k:A ring)`; `ring_mul k (ring_neg k (ring_of_num k 36)) (t:A)`;
      `ring_neg k (t:A)`; `ring_add k (ring_of_num k 1728) (ring_inv k (t:A))`]
      SS_JSET_HASSE_JINV_EQ) THEN
    ASM_SIMP_TAC[jfe_fibre_jinv; RING_1; RING_0; RING_MUL; RING_NEG;
                 RING_OF_NUM] THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`; `t:A`] jfe_eval_hasse) THEN
    ASM_REWRITE_TAC[GSYM poly_eval] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ec_ssjset q (k:A ring) = ss_jset_hasse q k` SUBST1_TAC THENL
     [MATCH_MP_TAC EC_SSJSET_EQ_SS_JSET_HASSE THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      ASM_REWRITE_TAC[]]);;
