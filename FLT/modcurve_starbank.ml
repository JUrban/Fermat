(* ========================================================================= *)
(* Over an algebraically closed field k: if R is monic of degree p (p <> 0   *)
(* in k, 2 <= p) and G o R divides c G^(p+1), then G has only one root b0    *)
(* and R = (X - b0)^p + b0.                                                  *)
(*                                                                           *)
(* Main statement: STARBANK_COUNT, for univariate polynomials of             *)
(* Library/ringtheory.ml: G o R is poly_extend with the                      *)
(* constants poly_const k and X |-> R.                                       *)
(*                                                                           *)
(* Proof: G(R x) = 0 ==> G x = 0 by the divisibility, so R maps the finite   *)
(* root set S of G onto itself; each root b of G has exactly one solution    *)
(* a of R x = b, and R = (X - a)^p + b by splitting; the coefficient of      *)
(* X^(p-1) gives p a = p a1, so every root equals b1 and a1 = b1.            *)
(* Local helpers: sbk_eval_extend, sbk_closure, sbk_unique_root_pow,         *)
(* sbk_sub_coeff, sbk_preimage.                                              *)
(* Main statement: STARBANK_EISINT_NOT_DVD_NUM:                              *)
(* for a prime l >= 5, l does not divide the                                 *)
(* numerator of the Bernoulli number B_(l-1) (bernoulli of                   *)
(* Multivariate/realanalysis.ml), from the theorem                           *)
(* BERNOULLI_PRED_PRIME_CONG (for a prime l >= 3,                            *)
(* b * (l * B_(l-1) + 1) = l * c with l not dividing b and c an integer;     *)
(* a corollary of the theorem BERNOULLI_VSC_PRIME_CONG (the p-part of von    *)
(* Staudt-Clausen, b * (p * B_k + 1) = p * c for a prime p                   *)
(* and an even k >= 2 with (p - 1) dividing k; local helpers sbe_faul,       *)
(* sbe_lsum, sbe_pv, sbe_ib, sbe_va, sbe_rec, sbe_pb, sbe_fsum, sbe_tq)).    *)
(* The file needs Library/ringtheory.ml, Library/fieldtheory.ml and          *)
(* Multivariate/realanalysis.ml.                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "Multivariate/realanalysis.ml";;

(* G o R divides c G^(p+1) with R monic of degree p: G has one root b0 and R *)
(* = (X - b0)^p + b0.                                                        *)
let STARBANK_COUNT =
  let sbk_eval_extend = prove
   (`!(k:A ring) (R:(1->num)->A) (G:(1->num)->A) (x:A).
       R IN ring_carrier(poly_ring k (:1)) /\
       G IN ring_carrier(poly_ring k (:1)) /\ x IN ring_carrier k
       ==> poly_eval k (poly_extend (k,poly_ring k (:1)) (poly_const k)
                          (\v:1. R) G) x =
           poly_eval k G (poly_eval k R x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `(:1)`; `I:A->A`;
      `(\v:1. poly_eval k (R:(1->num)->A) x)`;
      `\q:(1->num)->A. poly_eval k (poly_extend (k,poly_ring k (:1))
          (poly_const k) (\v:1. R) q) (x:A)`;
      `G:(1->num)->A`] POLY_EXTEND_UNIQUE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_I; I_THM; POLY_EXTEND_CONST;
      POLY_EXTEND_VAR; RING_HOMOMORPHISM_POLY_CONST; POLY_EVAL_CONST;
      IN_UNIV] THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       `(\q:(1->num)->A. poly_eval k (poly_extend (k,poly_ring k (:1))
          (poly_const k) (\v:1. R) q) (x:A)) =
        (\p. poly_eval k p x) o
        poly_extend (k,poly_ring k (:1)) (poly_const k) (\v:1. R)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `poly_ring k (:1):((1->num)->A)ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND;
        RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_POLY_EVAL];
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SIMP_TAC[POLY_EXTEND_EVALUATE; RING_HOMOMORPHISM_I; poly_eval;
        I_O_ID]]) in
  let sbk_closure = prove
   (`!(k:A ring) p (R:(1->num)->A) (G:(1->num)->A) c x.
       field k /\
       R IN ring_carrier(poly_ring k (:1)) /\
       G IN ring_carrier(poly_ring k (:1)) /\
       c IN ring_carrier k /\ ~(c = ring_0 k) /\
       ring_divides (poly_ring k (:1))
         (poly_extend (k,poly_ring k (:1)) (poly_const k) (\v:1. R) G)
         (ring_mul (poly_ring k (:1)) (poly_const k c)
                   (ring_pow (poly_ring k (:1)) G (p + 1))) /\
       x IN ring_carrier k /\ poly_eval k G (poly_eval k R x) = ring_0 k
       ==> poly_eval k G x = ring_0 k`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ring_divides] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\q:(1->num)->A. poly_eval k q (x:A)`) THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`; `x:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      MP_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
      MP_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW th))) THEN
    REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[POLY_CONST; RING_POW; POLY_EVAL_CONST; sbk_eval_extend;
      RING_MUL_LZERO; POLY_EVAL] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0; RING_POW;
      INTEGRAL_DOMAIN_POW_EQ_0; POLY_EVAL; ADD_EQ_0; ARITH_EQ]) in
  let sbk_unique_root_pow = prove
   (`!(k:A ring) (R:(1->num)->A) p a b.
       algebraically_closed_field k /\
       R IN ring_carrier(poly_ring k (:1)) /\ monic k R /\
       poly_deg k R = p /\ ~(p = 0) /\
       a IN ring_carrier k /\ b IN ring_carrier k /\
       (!x. x IN ring_carrier k /\ poly_eval k R x = b ==> x = a)
       ==> R = ring_add (poly_ring k (:1))
                 (ring_pow (poly_ring k (:1))
                    (ring_sub (poly_ring k (:1)) (poly_var k one)
                              (poly_const k a)) p)
                 (poly_const k b)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_polynomial k (R:(1->num)->A)` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_POLY_RING_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `field(k:A ring) /\ ~trivial_ring k` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
        FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `ring_sub (poly_ring k (:1)) R (poly_const k (b:A))`]
      ALGEBRAICALLY_CLOSED_FIELD_POLY_SPLITS) THEN
    ASM_SIMP_TAC[RING_SUB; POLY_CONST] THEN
    REWRITE_TAC[poly_splits; CONJUNCT2 POLY_RING_CLAUSES] THEN
    ASM_SIMP_TAC[POLY_DEG_SUB_CONST] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:A`; `r:num->A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(LABEL_TAC "split" o check (is_eq o concl)) THEN
    SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      USE_THEN "split"
       (MP_TAC o AP_TERM `poly_deg (k:A ring):((1->num)->A)->num`) THEN
      ASM_SIMP_TAC[POLY_DEG_SUB_CONST; POLY_CONST_0] THEN
      SUBGOAL_THEN
       `ring_polynomial k (ring_product (poly_ring k (:1)) (1..p)
          (\i. poly_sub k (poly_var k one) (poly_const k ((r:num->A) i))))`
       (fun th -> ASM_SIMP_TAC[th; POLY_MUL_0; POLY_DEG_0]) THEN
      MESON_TAC[IN_POLY_RING_CARRIER; RING_PRODUCT];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. 1 <= i /\ i <= p ==> (r:num->A) i = a` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `c:A`; `r:num->A`; `p:num`;
        `(r:num->A) i`] POLY_ROOTS_SPLIT) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
      CONJ_TAC THENL [REWRITE_TAC[IN_IMAGE; IN_NUMSEG] THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
      USE_THEN "split" (fun th -> REWRITE_TAC[GSYM th]) THEN
      ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_CONST; RING_SUB_EQ_0; POLY_EVAL;
        RING_POLYNOMIAL_CONST];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_product (poly_ring k (:1)) (1..p)
       (\i. poly_sub k (poly_var k one) (poly_const k ((r:num->A) i))) =
       poly_pow k (poly_sub k (poly_var k one) (poly_const k a)) p`
     (fun th -> USE_THEN "split" (MP_TAC o REWRITE_RULE[th])) THENL
     [TRANS_TAC EQ_TRANS `ring_product (poly_ring k (:1)) (1..p)
        (\i. poly_sub k (poly_var k one) (poly_const k (a:A)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[IN_NUMSEG]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_PRODUCT_CONST; FINITE_NUMSEG; CARD_NUMSEG_1;
        IN_POLY_RING_CARRIER; SUBSET_UNIV; RING_POLYNOMIAL_X_MINUS_A;
        CONJUNCT2 POLY_RING_CLAUSES];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `coeff p (poly_pow k (poly_sub k (poly_var k one) (poly_const k a)) p) =
      ring_1 (k:A ring) /\ coeff p (R:(1->num)->A) = ring_1 k`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[monic]] THEN
      MP_TAC(ISPECL [`k:A ring`;
        `poly_sub k (poly_var k one) (poly_const k (a:A))`; `p:num`]
        MONIC_POLY_POW) THEN
      MP_TAC(ISPECL [`k:A ring`;
        `poly_sub k (poly_var k one) (poly_const k (a:A))`; `p:num`]
        POLY_DEG_POW_MONIC) THEN
      ASM_SIMP_TAC[MONIC_X_MINUS_A; RING_POLYNOMIAL_X_MINUS_A;
        POLY_DEG_X_MINUS_A; MULT_CLAUSES] THEN
      SIMP_TAC[monic];
      ALL_TAC] THEN
    SUBGOAL_THEN `c:A = ring_1 k` SUBST_ALL_TAC THENL
     [FIRST_ASSUM(MP_TAC o AP_TERM `coeff p:((1->num)->A)->A` o
        check (is_eq o concl)) THEN
      ASM_SIMP_TAC[COEFF_POLY_SUB; COEFF_POLY_CONST] THEN
      MP_TAC(ISPECL [`k:A ring`; `c:A`;
        `poly_pow k (poly_sub k (poly_var k one) (poly_const k (a:A))) p`;
        `p:num`] COEFF_POLY_LMUL) THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL_POW;
        RING_POLYNOMIAL_X_MINUS_A] THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_SUB_RZERO; RING_1] THEN MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in
      `poly_sub k (R:(1->num)->A) (poly_const k b)` (concl th))) THEN
    REWRITE_TAC[GSYM poly_1] THEN
    SUBGOAL_THEN `ring_polynomial k
      (poly_pow k (poly_sub k (poly_var k one) (poly_const k (a:A))) p)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_X_MINUS_A];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP POLY_MUL_LID
      (MATCH_MP RING_POLYNOMIAL_IMP_POWERSERIES th)]) THEN
    MP_TAC(ISPECL [`poly_ring k (:1):((1->num)->A)ring`; `R:(1->num)->A`;
      `poly_const k (b:A):(1->num)->A`;
      `poly_pow k (poly_sub k (poly_var k one) (poly_const k (a:A))) p`]
      RING_EQ_SUB_RADD) THEN
    REWRITE_TAC[CONJUNCT2 POLY_RING_CLAUSES] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[POLY_CONST; IN_POLY_RING_CARRIER; SUBSET_UNIV;
        RING_POLYNOMIAL_CONST];
      MESON_TAC[]]) in
  let sbk_sub_coeff = prove
   (`!(k:A ring) p a b.
       a IN ring_carrier k /\ b IN ring_carrier k /\ 2 <= p
       ==> coeff (p - 1)
            (ring_add (poly_ring k (:1))
               (ring_pow (poly_ring k (:1))
                  (ring_sub (poly_ring k (:1)) (poly_var k one)
                            (poly_const k a)) p)
               (poly_const k b)) =
           ring_neg k (ring_mul k (ring_of_num k p) a)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[CONJUNCT2 POLY_RING_CLAUSES] THEN
    REWRITE_TAC[COEFF_POLY_ADD; COEFF_POLY_CONST] THEN
    ASM_SIMP_TAC[COEFF_POLY_POW_X_MINUS_A_SUBLEADING;
      ARITH_RULE `2 <= p ==> ~(p = 0) /\ ~(p - 1 = 0)`] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; RING_NEG; RING_MUL; RING_OF_NUM]) in
  let sbk_preimage = prove
   (`!(k:A ring) p (R:(1->num)->A) (G:(1->num)->A) c.
       algebraically_closed_field k /\
       R IN ring_carrier(poly_ring k (:1)) /\ poly_deg k R = p /\
       ~(p = 0) /\
       G IN ring_carrier(poly_ring k (:1)) /\ 0 < poly_deg k G /\
       c IN ring_carrier k /\ ~(c = ring_0 k) /\
       ring_divides (poly_ring k (:1))
         (poly_extend (k,poly_ring k (:1)) (poly_const k) (\v:1. R) G)
         (ring_mul (poly_ring k (:1)) (poly_const k c)
                   (ring_pow (poly_ring k (:1)) G (p + 1)))
       ==> !b. b IN ring_carrier k /\ poly_eval k G b = ring_0 k
               ==> ?a. a IN ring_carrier k /\ poly_eval k G a = ring_0 k /\
                       poly_eval k R a = b /\
                       (!x. x IN ring_carrier k /\ poly_eval k R x = b
                            ==> x = a)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring) /\ ring_polynomial k (R:(1->num)->A)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; IN_POLY_RING_CARRIER];
      ALL_TAC] THEN
    ABBREV_TAC `S = {x | x IN ring_carrier k /\
                         poly_eval k (G:(1->num)->A) x = ring_0 k}` THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k /\
        poly_eval k G (poly_eval k R x) = ring_0 k
        ==> poly_eval k (G:(1->num)->A) x = ring_0 k` (LABEL_TAC "clos") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC sbk_closure THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `R:(1->num)->A`; `c:A`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(S:A->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `G:(1->num)->A`] POLY_ROOT_BOUND) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN ANTS_TAC THENL
       [ASM_SMT_TAC[POLY_DEG_0; POLY_RING_CLAUSES; LT_REFL]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!b. b IN S ==> ?a. a IN S /\
      poly_eval k (R:(1->num)->A) a = b`
    (LABEL_TAC "surj") THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `b:A` THEN
      STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o
        SPEC `ring_sub (poly_ring k (:1)) R (poly_const k (b:A))` o
        CONJUNCT2 o GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
      ASM_SIMP_TAC[RING_SUB; POLY_CONST] THEN
      REWRITE_TAC[CONJUNCT2 POLY_RING_CLAUSES] THEN
      ASM_SIMP_TAC[POLY_DEG_SUB_CONST] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `x:A` THEN
      SUBGOAL_THEN `poly_eval k (R:(1->num)->A) x = b` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
        ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_CONST; RING_SUB_EQ_0; POLY_EVAL;
          RING_POLYNOMIAL_CONST];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "clos" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x y. x IN S /\ y IN S /\
        poly_eval k (R:(1->num)->A) x = poly_eval k R y ==> x = y`
    (LABEL_TAC "inj") THENL
     [MP_TAC(ISPECL [`\x. poly_eval k (R:(1->num)->A) x`; `S:A->bool`]
        CARD_IMAGE_EQ_INJ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[CARD_IMAGE_LE];
        MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
        REWRITE_TAC[SUBSET; IN_IMAGE] THEN ASM_MESON_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `b:A` THEN STRIP_TAC THEN
    USE_THEN "surj" (MP_TAC o SPEC `b:A`) THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "clos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(k:A ring) (p:num) (R:(1->num)->A) (G:(1->num)->A) (c:A).
       algebraically_closed_field k /\
       ~(ring_of_num k p = ring_0 k) /\ 2 <= p /\
       R IN ring_carrier(poly_ring k (:1)) /\ monic k R /\ poly_deg k R = p /\
       G IN ring_carrier(poly_ring k (:1)) /\ 0 < poly_deg k G /\
       c IN ring_carrier k /\ ~(c = ring_0 k) /\
       ring_divides (poly_ring k (:1))
         (poly_extend (k,poly_ring k (:1)) (poly_const k) (\v:1. R) G)
         (ring_mul (poly_ring k (:1)) (poly_const k c)
                   (ring_pow (poly_ring k (:1)) G (p + 1)))
       ==> ?b0. b0 IN ring_carrier k /\
                (!b. b IN ring_carrier k /\ poly_eval k G b = ring_0 k
                     ==> b = b0) /\
                R = ring_add (poly_ring k (:1))
                      (ring_pow (poly_ring k (:1))
                         (ring_sub (poly_ring k (:1)) (poly_var k one)
                                   (poly_const k b0)) p)
                      (poly_const k b0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `R:(1->num)->A`; `G:(1->num)->A`;
      `c:A`] sbk_preimage) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_THEN(LABEL_TAC "pre")] THEN
    FIRST_ASSUM(MP_TAC o SPEC `G:(1->num)->A` o CONJUNCT2 o
      GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < n ==> ~(n = 0)`] THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "pre" (MP_TAC o SPEC `b1:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!b a. b IN ring_carrier (k:A ring) /\ a IN ring_carrier k /\
            (!x. x IN ring_carrier k /\ poly_eval k (R:(1->num)->A) x = b
                 ==> x = a)
            ==> R = ring_add (poly_ring k (:1))
                     (ring_pow (poly_ring k (:1))
                        (ring_sub (poly_ring k (:1)) (poly_var k one)
                                  (poly_const k a)) p)
                     (poly_const k b)`
    (LABEL_TAC "pow") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC sbk_unique_root_pow THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b a. b IN ring_carrier (k:A ring) /\ a IN ring_carrier k /\
            (!x. x IN ring_carrier k /\ poly_eval k (R:(1->num)->A) x = b
                 ==> x = a)
            ==> coeff (p - 1) R =
                ring_neg k (ring_mul k (ring_of_num k p) (a:A))`
    (LABEL_TAC "co") THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "pow" (MP_TAC o SPECL [`b:A`; `a:A`]) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC sbk_sub_coeff THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!b. b IN ring_carrier (k:A ring) /\
                      poly_eval k (G:(1->num)->A) b = ring_0 k
                      ==> b = (b1:A)` ASSUME_TAC THENL
     [X_GEN_TAC `b:A` THEN STRIP_TAC THEN
      USE_THEN "pre" (MP_TAC o SPEC `b:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `a:A = a1` (fun th -> SUBST_ALL_TAC th THEN
        REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun t -> is_eq(concl t) &&
          lhand(concl t) = `poly_eval k (R:(1->num)->A) a1`))) THEN
        MESON_TAC[]) THEN
      SUBGOAL_THEN
       `coeff (p - 1) (R:(1->num)->A) =
        ring_neg k (ring_mul k (ring_of_num k p) a) /\
        coeff (p - 1) R = ring_neg k (ring_mul k (ring_of_num k p) a1)`
      MP_TAC THENL
       [CONJ_TAC THEN USE_THEN "co" MATCH_MP_TAC THENL
         [EXISTS_TAC `b:A`; EXISTS_TAC `b1:A`] THEN ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o MATCH_MP (MESON[]
          `x:A = y /\ x = z ==> y = z`))] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl))) THEN
      ASM_SIMP_TAC[RING_NEG_EQ; RING_MUL; RING_OF_NUM] THEN
      DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_num k p:A`] THEN
      ASM_SIMP_TAC[RING_OF_NUM; FIELD_IMP_INTEGRAL_DOMAIN;
        ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN `a1:A = b1` SUBST_ALL_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `b1:A` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "pow" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* For a prime l                                                             *)
(*     with 5 <= l, l does not divide the numerator p of the Bernoulli       *)
(*     number B_(l-1) = bernoulli (l - 1) (&0) = p / q (p, q coprime         *)
(*     integers, q <> 0). Proof (the l-part of von Staudt-Clausen):          *)
(*     by SUM_OF_POWERS and BERNOULLI_EXPANSION, l * B_k is l-integral       *)
(*     for k + 1 < l, and l * B_(l-1) == -1 (mod l) by Fermat.               *)
(*     Helper (the p-part of von Staudt-Clausen): for a                      *)
(*     prime p and an even k >= 2 with (p - 1) dividing k (4 <= k if p = 2), *)
(*     b * (p * B_k + 1) = p * c with p not dividing b and c an integer      *)
(*     (p * B_k == -1 (mod p)).                                              *)
let BERNOULLI_VSC_PRIME_CONG =
  let sbe_faul = prove
   (`!m n. 1 <= n
           ==> (&m + &1) * sum(0..n - 1) (\k. &k pow m) =
               sum(0..m) (\k. &(binom(m + 1,k)) * bernoulli k (&0) *
                              &n pow ((m + 1) - k))`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[SUM_OF_POWERS; REAL_OF_NUM_ADD] THEN
    ASM_SIMP_TAC[SUB_ADD] THEN
    REWRITE_TAC[SPECL [`m + 1`; `&n:real`] BERNOULLI_EXPANSION] THEN
    REWRITE_TAC[GSYM ADD1; SUM_CLAUSES_NUMSEG; LE_0; BINOM_REFL; SUB_REFL;
                real_pow; REAL_MUL_LID; REAL_MUL_RID] THEN
    SUBGOAL_THEN
     `sum (0..m) (\k. &(binom (SUC m,k)) * bernoulli k (&0) *
                      &0 pow (SUC m - k)) = &0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[REAL_POW_ZERO; ARITH_RULE `k <= m ==> ~(SUC m - k = 0)`;
                   REAL_MUL_RZERO];
      REWRITE_TAC[REAL_ARITH `(a + b) - (&0 + b):real = a`]] THEN
    SIMP_TAC[REAL_DIV_LMUL; REAL_OF_NUM_EQ; NOT_SUC] THEN
    REWRITE_TAC[ADD1]) in
  let sbe_lsum = prove
   (`!l (f:num->real) m.
       prime l /\ (!k. k <= m ==> ?b. ~(l divides b) /\ integer(&b * f k))
       ==> ?b. ~(l divides b) /\ integer(&b * sum(0..m) f)`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THENL
     [MESON_TAC[LE_REFL]; ALL_TAC] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `k <= m ==> k <= SUC m`]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC m`) THEN REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `b2:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `b1 * b2:num` THEN ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN
    SUBGOAL_THEN
     `&(b1 * b2) * (sum(0..m) f + f(SUC m)) =
      &b2 * (&b1 * sum(0..m) f) + &b1 * (&b2 * f(SUC m))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[INTEGER_CLOSED]]) in
  let sbe_pv = prove
   (`!p j d. prime p /\ ~(j = 0) /\ index p j <= d
             ==> ?u. ~(p divides u) /\ integer(&u * &p pow d / &j)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 1) /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_1; PRIME_0]; ALL_TAC] THEN
    MP_TAC(SPECL [`j:num`; `p:num`] INDEX_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    SUBGOAL_THEN `d = (d - index p j) + index p j` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; REAL_POW_ADD] THEN
    SUBGOAL_THEN `~(&p pow index p j = &0:real) /\ ~(&m = &0:real)`
    STRIP_ASSUME_TAC
    THENL [ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_FIELD
     `~(b = &0) /\ ~(m = &0) ==> m * (a * b) / (b * m) = a`] THEN
    SIMP_TAC[INTEGER_CLOSED]) in
  let sbe_ib = prove
   (`!p j. prime p /\ 2 <= j /\ (3 <= p \/ 3 <= j) ==> index p j <= j - 2`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `?t. j = SUC(SUC t)` (X_CHOOSE_THEN `t:num` SUBST_ALL_TAC)
    THENL [EXISTS_TAC `j - 2` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `SUC(SUC t) - 2 = t`] THEN
    MATCH_MP_TAC(ARITH_RULE `i < SUC t ==> i <= t`) THEN
    MATCH_MP_TAC INDEX_LT THEN REWRITE_TAC[NOT_SUC] THEN
    MP_TAC(SPEC `t:num` LT_POW2_REFL) THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [MP_TAC(SPECL [`3`; `p:num`; `SUC t`] EXP_MONO_LE_IMP) THEN
      MP_TAC(SPECL [`2`; `3`; `t:num`] EXP_MONO_LE_IMP) THEN
      ASM_REWRITE_TAC[EXP; ARITH] THEN ARITH_TAC;
      MP_TAC(SPECL [`2`; `p:num`; `SUC t`] EXP_MONO_LE_IMP) THEN
      ASM_SIMP_TAC[PRIME_GE_2] THEN REWRITE_TAC[EXP] THEN ASM_ARITH_TAC]) in
  let sbe_va = prove
   (`!p j. prime p /\ ~(j = 0)
           ==> ?u. ~(p divides u) /\ integer(&u * &p pow (j - 1) / &j)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC sbe_pv THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE `i < j ==> i <= j - 1`) THEN
    MATCH_MP_TAC INDEX_LT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP j` THEN
    REWRITE_TAC[LT_POW2_REFL] THEN MATCH_MP_TAC EXP_MONO_LE_IMP THEN
    ASM_SIMP_TAC[PRIME_GE_2]) in
  let sbe_rec = prove
   (`!p j. 1 <= p
           ==> &p * bernoulli (SUC j) (&0) =
               sum(0..p - 1) (\i. &i pow SUC j) -
               sum(0..j) (\k. &(binom(SUC j,k)) * (&p * bernoulli k (&0)) *
                              (&p pow (SUC j - k) / &(SUC(SUC j) - k)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`SUC j`; `p:num`] sbe_faul) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ADD1; SUM_CLAUSES_NUMSEG; LE_0; BINOM_PENULT;
                ARITH_RULE `SUC(SUC j) - SUC j = 1`; REAL_POW_1] THEN
    SUBGOAL_THEN
     `sum(0..j) (\k. &(binom(SUC(SUC j),k)) * bernoulli k (&0) *
                     &p pow (SUC(SUC j) - k)) =
      &(SUC(SUC j)) *
      sum(0..j) (\k. &(binom(SUC j,k)) * (&p * bernoulli k (&0)) *
                     (&p pow (SUC j - k) / &(SUC(SUC j) - k)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
      X_GEN_TAC `k:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[ARITH_RULE `k <= j ==> SUC(SUC j) - k = SUC(SUC j - k)`;
                   real_pow] THEN
      MP_TAC(SPECL [`SUC j`; `k:num`] BINOM_TOP_STEP) THEN
      REWRITE_TAC[GSYM ADD1] THEN
      ASM_SIMP_TAC[ARITH_RULE `k <= j ==> SUC(SUC j) - k = SUC(SUC j - k)`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
      MATCH_MP_TAC(REAL_FIELD
       `~(d = &0)
        ==> d * c' = n * c
            ==> c' * b * p * q = n * (c * (p * b) * (q / d))`) THEN
      REWRITE_TAC[REAL_OF_NUM_EQ; NOT_SUC];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    MATCH_MP_TAC(REAL_FIELD
     `~(n = &0:real) ==> n * s = n * t + n * b * p ==> p * b = s - t`) THEN
    REAL_ARITH_TAC) in
  let sbe_pb = prove
   (`!p m. prime p
           ==> ?b. ~(p divides b) /\ integer(&b * &p * bernoulli m (&0))`,
    GEN_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN
    DISCH_TAC THEN DISCH_TAC THEN
    ASM_CASES_TAC `m = 0` THENL
     [EXISTS_TAC `1` THEN ASM_REWRITE_TAC[CONJUNCT1 bernoulli; DIVIDES_ONE] THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[PRIME_1];
        REWRITE_TAC[REAL_MUL_LID; REAL_MUL_RID; INTEGER_CLOSED]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?j. m = SUC j` (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THENL
     [ASM_MESON_TAC[num_CASES]; ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `j:num`] sbe_rec) THEN ANTS_TAC THENL
     [ASM_MESON_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 <= p`];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`p:num`;
     `\k. &(binom(SUC j,k)) * (&p * bernoulli k (&0)) *
          (&p pow (SUC j - k) / &(SUC(SUC j) - k))`; `j:num`] sbe_lsum) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
      DISCH_THEN(X_CHOOSE_THEN `b1:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPECL [`p:num`; `SUC(SUC j) - k`] sbe_va) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `SUC(SUC j) - k - 1 = SUC j - k`] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `b1 * u:num` THEN ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN
      SUBGOAL_THEN
       `!x y z:real. &(b1 * u) * (z * x * y) = z * (&b1 * x) * (&u * y)`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC;
        ASM_SIMP_TAC[INTEGER_CLOSED]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b2:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `b2:num` THEN ASM_REWRITE_TAC[REAL_SUB_LDISTRIB] THEN
    MATCH_MP_TAC(el 2 (CONJUNCTS INTEGER_CLOSED)) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(el 3 (CONJUNCTS INTEGER_CLOSED)) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN MATCH_MP_TAC INTEGER_SUM THEN
    SIMP_TAC[INTEGER_CLOSED]) in
  let sbe_fsum = prove
   (`!p t. prime p /\ ~(t = 0)
           ==> p divides (nsum(0..p - 1) (\i. i EXP ((p - 1) * t)) + 1)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    SUBGOAL_THEN `~((p - 1) * t = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NSUM_CLAUSES_LEFT; LE_0; EXP_ZERO; ARITH; ADD_CLAUSES] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!n m l:num. (n == m) (mod l) /\ m + 1 = l ==> l divides (n + 1)`) THEN
    EXISTS_TAC `p - 1` THEN CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `nsum(1..p - 1) (\k. 1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONG_NSUM THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM EXP_EXP] THEN
      MATCH_MP_TAC CONG_EXP_1 THEN
      MATCH_MP_TAC FERMAT_LITTLE_PRIME THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PRIME_COPRIME_LT THEN
      ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      REWRITE_TAC[NSUM_CONST_NUMSEG; MULT_CLAUSES;
                  ARITH_RULE `((p - 1) + 1) - 1 = p - 1`; CONG_REFL]]) in
  let sbe_tq = prove
   (`!p j k. prime p /\ ODD j /\ (3 <= p \/ 3 <= j) /\ k <= j
             ==> ?b. ~(p divides b) /\
                     integer(&b *
                             ((&(binom(SUC j,k)) * (&p * bernoulli k (&0)) *
                                    (&p pow (SUC j - k) / &(SUC(SUC j) - k))) /
                                   &p))`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_CASES_TAC `3 <= p \/ 3 <= SUC(SUC j) - k` THENL
     [MP_TAC(SPECL [`p:num`; `k:num`] sbe_pb) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `b1:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPECL [`p:num`; `SUC(SUC j) - k`; `j - k:num`] sbe_pv) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(SPECL [`p:num`; `SUC(SUC j) - k`] sbe_ib) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ARITH_TAC];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `b1 * u:num` THEN ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN
      SUBGOAL_THEN `(&p:real) pow (SUC j - k) = &p * &p pow (j - k)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[ARITH_RULE `k <= j ==> SUC j - k = SUC(j - k)`; real_pow];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(&p = &0:real)` ASSUME_TAC THENL
       [ASM_MESON_TAC[REAL_OF_NUM_EQ; PRIME_0]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!c x q d:real. &(b1 * u) * ((c * x * ((&p * q) / d)) / &p) =
                       c * (&b1 * x) * (&u * q / d)`
      (fun th -> REWRITE_TAC[th]) THENL
       [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
        UNDISCH_TAC `~(&p = &0:real)` THEN CONV_TAC REAL_FIELD;
        ASM_SIMP_TAC[INTEGER_CLOSED]];
      SUBGOAL_THEN `k = j /\ 3 <= j` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `bernoulli j (&0) = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC BERNOULLI_NUMBER_ZERO THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      EXISTS_TAC `1` THEN
      REWRITE_TAC[DIVIDES_ONE; REAL_MUL_LZERO; REAL_MUL_RZERO; real_div;
                  INTEGER_CLOSED] THEN
      ASM_MESON_TAC[PRIME_1]]) in
  prove
   (`!p k. prime p /\ EVEN k /\ 2 <= k /\ (p - 1) divides k /\
           (p = 2 ==> 4 <= k)
           ==> ?b c. ~(p divides b) /\ integer c /\
                     &b * (&p * bernoulli k (&0) + &1) = &p * c`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `?j. k = SUC j` (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `k - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    SUBGOAL_THEN `ODD j /\ (3 <= p \/ 3 <= j)`
     (CONJUNCTS_THEN ASSUME_TAC) THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[EVEN; NOT_EVEN]; ASM_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(&p = &0:real)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `(p - 1) divides SUC j` THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num` (ASSUME_TAC o SYM) o
      REWRITE_RULE[divides]) THEN
    MP_TAC(SPECL [`p:num`; `t:num`] sbe_fsum) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MULT_CLAUSES; NOT_SUC]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` (MP_TAC o AP_TERM `real_of_num`) o
      REWRITE_RULE[divides]) THEN
    REWRITE_TAC[REAL_OF_NUM_SUM_NUMSEG; GSYM REAL_OF_NUM_POW;
                GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
    DISCH_THEN(ASSUME_TAC o
      MATCH_MP (REAL_ARITH `s + &1 = x:real ==> s = x - &1`)) THEN
    MP_TAC(SPECL [`p:num`; `j:num`] sbe_rec) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`p:num`;
     `\k. (&(binom(SUC j,k)) * (&p * bernoulli k (&0)) *
           (&p pow (SUC j - k) / &(SUC(SUC j) - k))) / &p`; `j:num`]
     sbe_lsum) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(fun th -> MP_TAC(SPECL
        [`p:num`; `j:num`; rand(rator(concl th))] sbe_tq)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`b:num`;
      `&b * &d -
       &b * sum(0..j) (\k. (&(binom(SUC j,k)) * (&p * bernoulli k (&0)) *
                            (&p pow (SUC j - k) / &(SUC(SUC j) - k))) /
                       &p)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[INTEGER_CLOSED];
      ALL_TAC] THEN
    REWRITE_TAC[real_div; SUM_RMUL] THEN
    UNDISCH_TAC `~(&p = &0:real)` THEN CONV_TAC REAL_FIELD);;

(*     Helper: for a prime l >= 3, b * (l * B_(l-1) + 1) = l * c with l not  *)
(*     dividing b and c an integer; the case p = l, k = l - 1 of             *)
(*     BERNOULLI_VSC_PRIME_CONG.                                             *)
let BERNOULLI_PRED_PRIME_CONG = prove
 (`!l. prime l /\ 3 <= l
       ==> ?b c. ~(l divides b) /\ integer c /\
                 &b * (&l * bernoulli (l - 1) (&0) + &1) = &l * c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BERNOULLI_VSC_PRIME_CONG THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN
  SUBGOAL_THEN `ODD l` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_ODD; ARITH_RULE `3 <= l ==> ~(l = 2)`]; ALL_TAC] THEN
  ASM_REWRITE_TAC[EVEN_SUB; GSYM NOT_ODD; ARITH] THEN
  UNDISCH_TAC `3 <= l` THEN ARITH_TAC);;
