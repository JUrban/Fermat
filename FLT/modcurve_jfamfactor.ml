(* ========================================================================= *)
(* The factorization of the Hasse invariant of the j-family: for a prime q   *)
(* >= 5 with q - 1 = 12 m + 4 e4 + 6 e6 (e4 <= 2, e6 <= 1) and an            *)
(* algebraically closed field k of characteristic q, the Hasse invariant of  *)
(* the j-family (1, 0, 0, -36 t, -t) over k[t] (FLT/modcurve_hassejfam.ml)   *)
(* is (1 + 1728 t)^(2 m + e4 + e6) times the product of 1 + (1728 - a) t     *)
(* over the supersingular j-invariants a <> 0, 1728.                         *)
(* ========================================================================= *)

needs "FLT/modcurve_jfamroot.ml";;
needs "FLT/modcurve_ssjcount.ml";;

(* ------------------------------------------------------------------------- *)
(* EC_HASSE_INVARIANT_JFAMILY_FACTORS: over an algebraically closed field k  *)
(* of prime characteristic q >= 5 with q - 1 = 12 m + 4 e4 + 6 e6, e4 <= 2   *)
(* and e6 <= 1, the Hasse invariant H of the j-family over k[X] is (1 + 1728 *)
(* X)^(2 m + e4 + e6) times the product G of the factors 1 + (1728           *)
(* - a) X over the supersingular j-invariants a <> 0, 1728. Route: (1) G     *)
(* divides H, since each factor (degree 1, jx_deg1) divides H                *)
(* (EC_HASSE_INVARIANT_JFAMILY_EVAL_SSJSET) and distinct factors are coprime *)
(* (jx_proddiv, jx_ldiv, jx_gdiv); (2) if H = G Q, every root x of Q is -1 / *)
(* 1728 (jx_qroot): otherwise 1728 + 1 / x is a supersingular j-invariant a  *)
(* <> 0, 1728 (EC_SSJSET_OF_HASSE_INVARIANT_JFAMILY_EVAL) and the factor of  *)
(* a would divide H twice, against the simple root                           *)
(* (EC_HASSE_INVARIANT_JFAMILY_SIMPLE_ROOT); (3) so Q = c (1 + 1728 X)^(deg  *)
(* Q) over the algebraically closed k (jx_only2), and the degrees            *)
(* (POLY_DEG_MUL, jx_degprod, jx_card) give deg Q = 2 m + e4 + e6; (4) c = 1 *)
(* by evaluation at 0 (POLY_EVAL_AT_0).                                      *)
(* ------------------------------------------------------------------------- *)

let EC_HASSE_INVARIANT_JFAMILY_FACTORS =
  let jx_arith = prove
   (`!q (m:num) (e4:num) (e6:num).
       prime q /\ 5 <= q /\ 12 * m + 4 * e4 + 6 * e6 = q - 1 /\
         e4 <= 2 /\ e6 <= 1
       ==> q DIV 12 = m /\ (q - 1) DIV 4 = 3 * m + e4 + e6`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((e4:num) = 2)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `3` o CONJUNCT2 o GEN_REWRITE_RULE I
        [prime]) THEN
      REWRITE_TAC[divides; NOT_IMP] THEN CONJ_TAC THENL
       [EXISTS_TAC `4 * (m:num) + 3 + 2 * (e6:num)` THEN ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      CONJ_TAC THEN MATCH_MP_TAC DIV_UNIQ THENL
       [EXISTS_TAC `1 + 4 * (e4:num) + 6 * (e6:num)` THEN ASM_ARITH_TAC;
        EXISTS_TAC `2 * (e6:num)` THEN ASM_ARITH_TAC]]) in
  let jx_1728 = prove
   (`!q (k:A ring).
       prime q /\ 5 <= q /\ field k /\ ring_char k = q
       ==> ~(ring_of_num k 1728 = ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    SUBGOAL_THEN `1728 = 2 EXP 6 * 3 EXP 3` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; ARITH_EQ] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    ASM_ARITH_TAC) in
  let jx_card = prove
   (`!q (k:A ring).
       prime q /\ 5 <= q /\ algebraically_closed_field k /\ ring_char k = q
       ==> FINITE (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728}) /\
           CARD (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728}) = q DIV 12`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE (ec_ssjset q (k:A ring))` ASSUME_TAC THENL
     [SUBGOAL_THEN `~(q = 2)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_MESON_TAC[EC_SSJSET_EQ_SS_JSET_HASSE; SS_JSET_HASSE_FINITE];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num k 1728 = ring_0 (k:A ring))` ASSUME_TAC THENL
     [MATCH_MP_TAC jx_1728 THEN EXISTS_TAC `q:num` THEN
      ASM_SMT_TAC[algebraically_closed_field];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_DIFF] THEN
    REWRITE_TAC[SET_RULE `(s:A->bool) DIFF {a,b} = (s DELETE a) DELETE b`] THEN
    ASM_SIMP_TAC[CARD_DELETE; FINITE_DELETE; IN_DELETE; EC_SSJSET_ZERO;
                 EC_SSJSET_1728; EC_SSJSET_CARD] THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC) in
  let jx_ids = prove
   (`!(r:A ring) d c x s.
       d IN ring_carrier r /\ c IN ring_carrier r /\ x IN ring_carrier r /\
       s IN ring_carrier r /\ ring_mul r d c = ring_1 r
       ==> ring_mul r (ring_add r (ring_1 r) (ring_mul r d x)) s =
           ring_mul r (ring_sub r x (ring_neg r c)) (ring_mul r d s) /\
           ring_mul r (ring_sub r x (ring_neg r c)) s =
           ring_mul r (ring_add r (ring_1 r) (ring_mul r d x))
             (ring_mul r c s)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_add r (ring_mul r (ring_mul r d c) s)
                   (ring_mul r (ring_mul r d x) s):A` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN RING_TAC; RING_TAC];
      TRANS_TAC EQ_TRANS
       `ring_add r (ring_mul r c s)
                   (ring_mul r (ring_mul r (ring_mul r d c) x) s):A` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN RING_TAC; RING_TAC]]) in
  let jx_ldiv = prove
   (`!(k:A ring) w p.
       field k /\ w IN ring_carrier k /\ ~(w = ring_0 k) /\
       p IN ring_carrier (poly_ring k (:1))
       ==> (ring_divides (poly_ring k (:1))
             (ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
               (ring_mul (poly_ring k (:1)) (poly_const k w) (poly_var k one)))
             p <=>
            poly_eval k p (ring_neg k (ring_inv k w)) = ring_0 k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_inv k w IN ring_carrier (k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k
                      ==> poly_const k x IN ring_carrier (poly_ring (k:A
                        ring) (:1))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism (k,poly_ring (k:A ring) (:1))
       (poly_const k)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_neg k (ring_inv k w):A`; `p:(1->num)->A`]
      POLY_DIVIDES_X_MINUS_ROOT_EQ) THEN
    ASM_SIMP_TAC[RING_NEG] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `!x y. poly_sub k x y = ring_sub (poly_ring (k:A
      ring) (:1)) x y`
    (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[POLY_RING_CLAUSES];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG
      (ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST)] THEN
    SUBGOAL_THEN `ring_mul (poly_ring k (:1)) (poly_const k w)
                    (poly_const k (ring_inv k w)) = ring_1 (poly_ring (k:A
                      ring) (:1))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
        (ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST));
       FIELD_MUL_RINV; MATCH_MP RING_HOMOMORPHISM_1
        (ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST)];
      ALL_TAC] THEN
    SUBGOAL_THEN `poly_const k w IN ring_carrier (poly_ring (k:A ring) (:1)) /\
                  poly_const k (ring_inv k w) IN ring_carrier
                    (poly_ring k (:1)) /\
                  poly_var k one IN ring_carrier (poly_ring k (:1))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_VAR_UNIV]; ALL_TAC] THEN
    REWRITE_TAC[ring_divides] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1; RING_SUB; RING_NEG] THEN
    EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `s:(1->num)->A` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_mul (poly_ring k (:1)) (poly_const k w) (s:(1->num)->A)`;
      EXISTS_TAC `ring_mul (poly_ring k (:1)) (poly_const k (ring_inv k w))
                    (s:(1->num)->A)`] THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `poly_const (k:A ring)
      w:(1->num)->A`;
      `poly_const k (ring_inv k w):(1->num)->A`; `poly_var (k:A ring)
        one:(1->num)->A`;
      `s:(1->num)->A`] jx_ids) THEN
    ASM_SIMP_TAC[RING_MUL]) in
  let jx_proddiv = prove
   (`!(k:A ring) (s:B->bool) l r p.
       field k /\ FINITE s /\ p IN ring_carrier (poly_ring k (:1)) /\
       (!a. a IN s
            ==> l a IN ring_carrier (poly_ring k (:1)) /\
              r a IN ring_carrier k /\
                poly_eval k p (r a) = ring_0 k /\
                !g. g IN ring_carrier (poly_ring k (:1))
                    ==> (ring_divides (poly_ring k (:1)) (l a) g <=>
                         poly_eval k g (r a) = ring_0 k)) /\
       (!a b. a IN s /\ b IN s /\ poly_eval k (l b) (r a) = ring_0 k ==> a = b)
       ==> ring_divides (poly_ring k (:1)) (ring_product (poly_ring k
         (:1)) s l) p`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `integral_domain (k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. FINITE t
          ==> t SUBSET (s:B->bool)
              ==> ring_divides (poly_ring k (:1))
                    (ring_product (poly_ring k (:1)) t l) (p:(1->num)->A)`
     (fun th -> ASM_MESON_TAC[th; SUBSET_REFL]) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[RING_PRODUCT_CLAUSES; ring_divides] THEN
      ASM_REWRITE_TAC[RING_1] THEN EXISTS_TAC `p:(1->num)->A` THEN
      ASM_SIMP_TAC[RING_MUL_LID];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:B`; `t:B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[INSERT_SUBSET] THEN DISCH_THEN(fun ih -> STRIP_TAC THEN
      MP_TAC ih) THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
      [ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (X_CHOOSE_THEN `g:(1->num)->A` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `!b. b IN t ==> (l:B->(1->num)->A) b IN ring_carrier
      (poly_ring k (:1))`
    ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(l:B->(1->num)->A) a IN ring_carrier (poly_ring k (:1)) /\
                  (r:B->A) a IN ring_carrier k /\
                  poly_eval k (p:(1->num)->A) (r a) = ring_0 k`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(poly_eval k (ring_product (poly_ring k (:1)) (t:B->bool)
      (l:B->(1->num)->A)) ((r:B->A) a) =
                    ring_0 k)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[POLY_EVAL_RING_PRODUCT; INTEGRAL_DOMAIN_PRODUCT_EQ_0] THEN
      ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `poly_eval k (g:(1->num)->A) ((r:B->A) a) = ring_0 k`
      MP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(:1)`; `(r:B->A) a`]
       RING_HOMOMORPHISM_POLY_EVAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `!h. h IN ring_carrier (poly_ring k (:1))
                        ==> poly_eval k h ((r:B->A) a) IN ring_carrier k`
      ASSUME_TAC THENL
       [UNDISCH_TAC `ring_homomorphism (poly_ring k (:1),k)
                       (\p. poly_eval k p ((r:B->A) a))` THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          MESON_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
        [`ring_product (poly_ring k (:1)) t (l:B->(1->num)->A)`;
         `g:(1->num)->A`] o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[RING_PRODUCT] THEN
      FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        lhs(concl th) = `p:(1->num)->A` then REWRITE_TAC[GSYM th]
        else failwith "") THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_PRODUCT];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_divides (poly_ring k (:1)) ((l:B->(1->num)->A) a) g <=>
                  poly_eval k (g:(1->num)->A) ((r:B->A) a) = ring_0 k`
    (fun th -> REWRITE_TAC[GSYM th]) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (X_CHOOSE_THEN `h:(1->num)->A` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; RING_PRODUCT] THEN
    EXISTS_TAC `h:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_product (poly_ring k (:1)) (t:B->bool)
      (l:B->(1->num)->A) IN
                  ring_carrier (poly_ring (k:A ring) (:1))` ASSUME_TAC THENL
     [REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]) in
  let jx_only = prove
   (`!(k:A ring) r p.
       algebraically_closed_field k /\ r IN ring_carrier k /\
       p IN ring_carrier (poly_ring k (:1)) /\
       (!x. x IN ring_carrier k /\ poly_eval k p x = ring_0 k ==> x = r)
       ==> ?c. c IN ring_carrier k /\
               p = ring_mul (poly_ring k (:1)) (poly_const k c)
                     (ring_pow (poly_ring k (:1))
                       (ring_sub (poly_ring k (:1)) (poly_var k one)
                         (poly_const k r))
                       (poly_deg k p))`,
    let mc3 = prove
     (`!(r:B ring) x y z.
         x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
         ==> ring_mul r x (ring_mul r y z) = ring_mul r y (ring_mul r x z)`,
      REPEAT STRIP_TAC THEN RING_TAC) in
    GEN_TAC THEN GEN_TAC THEN
    SUBGOAL_THEN
     `!n p. p IN ring_carrier (poly_ring k (:1)) /\ poly_deg k p = n /\
            algebraically_closed_field (k:A ring) /\ r IN ring_carrier k /\
            (!x. x IN ring_carrier k /\ poly_eval k p x = ring_0 k ==> x = r)
            ==> ?c. c IN ring_carrier k /\
                    p = ring_mul (poly_ring k (:1)) (poly_const k c)
                          (ring_pow (poly_ring k (:1))
                            (ring_sub (poly_ring k (:1)) (poly_var k one)
                              (poly_const k r)) n)`
     (fun th -> SMT_TAC[th]) THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k
                      ==> poly_const k x IN ring_carrier (poly_ring (k:A
                        ring) (:1))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `poly_var k one IN ring_carrier (poly_ring (k:A ring) (:1))`
    ASSUME_TAC THENL [REWRITE_TAC[POLY_VAR_UNIV]; ALL_TAC] THEN
    INDUCT_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] POLY_DEG_EQ_0) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `p IN ring_carrier (poly_ring (k:A ring) (:1))` THEN
        REWRITE_TAC[CONJUNCT1 POLY_RING; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN
        `c:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `c:A` THEN ASM_SIMP_TAC[ring_pow; RING_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
      ALGEBRAICALLY_CLOSED_FIELD_DECOMPOSE) THEN
    ASM_REWRITE_TAC[NOT_SUC] THEN
    REWRITE_TAC[GSYM(REWRITE_CONV[POLY_RING_CLAUSES]
      `ring_mul (poly_ring (k:A ring) (:1)) x y`);
      GSYM(REWRITE_CONV[POLY_RING_CLAUSES]
      `ring_sub (poly_ring (k:A ring) (:1)) x y`)] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `q:(1->num)->A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `a:A = r` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `a:A`; `p:(1->num)->A`]
        POLY_DIVIDES_X_MINUS_ROOT_EQ) THEN
      ASM_REWRITE_TAC[GSYM(REWRITE_CONV[POLY_RING_CLAUSES]
        `ring_sub (poly_ring (k:A ring) (:1)) x y`)] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ring_divides] THEN
      ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN EXISTS_TAC `q:(1->num)->A` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:(1->num)->A`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `(:1)`; `x:A`]
        RING_HOMOMORPHISM_POLY_EVAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL
        [`ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k
          r):(1->num)->A`;
         `q:(1->num)->A`] o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN
      UNDISCH_TAC `ring_homomorphism (poly_ring k (:1),k)
                     (\p. poly_eval k p (x:A))` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[RING_SUB];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `q = ring_mul (poly_ring k (:1)) (poly_const k c)
                      (ring_pow (poly_ring k (:1))
                        (ring_sub (poly_ring k (:1)) (poly_var k one)
                          (poly_const k r)) n):(1->num)->A` THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ring_pow] THEN
    MATCH_MP_TAC mc3 THEN ASM_SIMP_TAC[RING_SUB; RING_POW]) in
  let jx_hin =
    let jfe_hasse_in = prove
     (`!q (f:A ring) a1 a2 a3 a4 a6.
          a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
            a3 IN ring_carrier f /\
          a4 IN ring_carrier f /\ a6 IN ring_carrier f
          ==> ec_hasse_invariant q (f,a1,a2,a3,a4,a6) IN ring_carrier f`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[ec_hasse_invariant] THEN
      MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
      MATCH_MP_TAC(MESON[POLY_RING_CLAUSES; IN_ELIM_THM]
       `!x. x IN ring_carrier(poly_ring (f:A ring) (:1)) ==>
         ring_polynomial f x`)
      THEN
      REPEAT(((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL) THEN
              CONJ_TAC) ORELSE MATCH_MP_TAC RING_POW) THEN
      ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV; RING_OF_NUM; RING_ADD; RING_MUL;
                   RING_POW; ec_b2; ec_b4; ec_b6]) in
    prove
     (`!q (k:A ring).
         ec_hasse_invariant q
          (poly_ring k (:1),ring_1 (poly_ring k (:1)),
           ring_0 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
           ring_mul (poly_ring k (:1))
            (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 36))
            (poly_var k one),
           ring_neg (poly_ring k (:1)) (poly_var k one))
         IN ring_carrier (poly_ring k (:1))`,
      REPEAT GEN_TAC THEN MATCH_MP_TAC jfe_hasse_in THEN
      SIMP_TAC[RING_1; RING_0; RING_MUL; RING_NEG; RING_OF_NUM;
        POLY_VAR_UNIV]) in
  let jx_degprod = prove
   (`!(k:A ring) (s:B->bool) l.
       field k /\ FINITE s /\
       (!a. a IN s ==> l a IN ring_carrier (poly_ring k (:1)) /\
                       poly_deg k (l a) = 1)
       ==> ~(ring_product (poly_ring k (:1)) s l = ring_0 (poly_ring k (:1))) /\
           poly_deg k (ring_product (poly_ring k (:1)) s l) = CARD s`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
    SUBGOAL_THEN `integral_domain (poly_ring (k:A ring) (:1))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p q. p IN ring_carrier (poly_ring k (:1)) /\
            q IN ring_carrier (poly_ring k (:1)) /\
            ~(p = ring_0 (poly_ring k (:1))) /\
            ~(q = ring_0 (poly_ring (k:A ring) (:1)))
            ==> poly_deg k (ring_mul (poly_ring k (:1)) p q) =
                poly_deg k p + poly_deg k q`
    ASSUME_TAC THENL
     [REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN
      ASM_MESON_TAC[POLY_DEG_MUL; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[RING_PRODUCT_CLAUSES; CARD_CLAUSES; NOT_IN_EMPTY] THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[integral_domain];
        REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_1]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `s:B->bool`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN(fun ih -> DISCH_THEN(fun h ->
      STRIP_ASSUME_TAC h THEN MP_TAC(MP ih (CONJUNCT2 h)))) THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; CARD_CLAUSES] THEN
    SUBGOAL_THEN `~((l:B->(1->num)->A) x = ring_0 (poly_ring k (:1)))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `poly_deg k ((l:B->(1->num)->A) x) = 1` THEN
      ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT; INTEGRAL_DOMAIN_MUL_EQ_0] THEN ARITH_TAC) in
  let jx_only2 = prove
   (`!(k:A ring) w p.
       algebraically_closed_field k /\ w IN ring_carrier k /\
       ~(w = ring_0 k) /\ p IN ring_carrier (poly_ring k (:1)) /\
       (!x. x IN ring_carrier k /\ poly_eval k p x = ring_0 k
            ==> x = ring_neg k (ring_inv k w))
       ==> ?c. c IN ring_carrier k /\
               p = ring_mul (poly_ring k (:1)) (poly_const k c)
                    (ring_pow (poly_ring k (:1))
                      (ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                        (ring_mul (poly_ring k (:1)) (poly_const k w)
                          (poly_var k one)))
                      (poly_deg k p))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[algebraically_closed_field]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k w IN ring_carrier (k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_neg k (ring_inv k w):A`; `p:(1->num)->A`]
      jx_only) THEN
    ASM_SIMP_TAC[RING_NEG] THEN
    SPEC_TAC(`poly_deg k (p:(1->num)->A)`,`n:num`) THEN GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC `ring_mul k c (ring_pow k (ring_inv k w) n):A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k
                      ==> poly_const k x IN ring_carrier (poly_ring (k:A
                        ring) (:1))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism (k,poly_ring (k:A ring) (:1))
       (poly_const k)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (poly_ring k (:1)) (poly_const k w)
                    (poly_const k (ring_inv k w)) = ring_1 (poly_ring (k:A
                      ring) (:1))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
        (ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST));
       FIELD_MUL_RINV; MATCH_MP RING_HOMOMORPHISM_1
        (ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST)];
      ALL_TAC] THEN
    SUBGOAL_THEN `poly_const k w IN ring_carrier (poly_ring (k:A ring) (:1)) /\
                  poly_const k (ring_inv k w) IN ring_carrier
                    (poly_ring k (:1)) /\
                  poly_const k c IN ring_carrier (poly_ring k (:1)) /\
                  poly_var k one IN ring_carrier (poly_ring k (:1))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_VAR_UNIV]; ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG
      (ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST);
      MATCH_MP RING_HOMOMORPHISM_MUL
      (ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST);
      MATCH_MP RING_HOMOMORPHISM_POW
      (ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST); RING_POW] THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `poly_const (k:A ring)
      w:(1->num)->A`;
      `poly_const k (ring_inv k w):(1->num)->A`; `poly_var (k:A ring)
        one:(1->num)->A`;
      `ring_1 (poly_ring (k:A ring) (:1))`] jx_ids) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_1; RING_MUL; RING_ADD; RING_SUB;
      RING_NEG] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_ADD; RING_MUL; RING_1] THEN
    MATCH_MP_TAC(prove
     (`!(r:B ring) x y z.
         x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
         ==> ring_mul r x (ring_mul r y z) = ring_mul r (ring_mul r x z) y`,
      REPEAT STRIP_TAC THEN RING_TAC)) THEN
    ASM_SIMP_TAC[RING_POW; RING_ADD; RING_MUL; RING_1]) in
  let jx_evl = prove
   (`!(k:A ring) v x.
       v IN ring_carrier k /\ x IN ring_carrier k
       ==> poly_eval k (ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
              (ring_mul (poly_ring k (:1)) (poly_const k v) (poly_var
                k one))) x =
           ring_add k (ring_1 k) (ring_mul k v x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `poly_const k v IN ring_carrier (poly_ring (k:A ring) (:1))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism (k,poly_ring (k:A ring) (:1))
       (poly_const k)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`; `x:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[BETA_RULE(MATCH_MP
      RING_HOMOMORPHISM_ADD th);
      BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
      BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 th);
      RING_1; RING_MUL; POLY_VAR_UNIV; POLY_EVAL_CONST; POLY_EVAL_VAR])) in
  let jx_fld = prove
   (`(!(r:B ring) u iu v.
        u IN ring_carrier r /\ iu IN ring_carrier r /\ v IN ring_carrier r /\
        ring_mul r u iu = ring_1 r /\
        ring_add r (ring_1 r) (ring_mul r v (ring_neg r iu)) = ring_0 r
        ==> u = v) /\
     (!(r:B ring) a c.
        field r /\ a IN ring_carrier r /\ c IN ring_carrier r /\ ~(a = c)
        ==> ring_inv r (ring_sub r a c) =
            ring_neg r (ring_inv r (ring_sub r c a)))`,
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `ring_sub r u v = ring_0 (r:B ring)` MP_TAC THENL
       [TRANS_TAC EQ_TRANS
         `ring_mul r u (ring_add r (ring_1 r) (ring_mul r v (ring_neg r
           iu))):B` THEN
        CONJ_TAC THENL
         [TRANS_TAC EQ_TRANS `ring_sub r u (ring_mul r v (ring_mul r u
           iu)):B` THEN
          CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN RING_TAC; RING_TAC];
          ASM_REWRITE_TAC[] THEN RING_TAC];
        ASM_SIMP_TAC[RING_SUB_EQ_0]];
      SUBGOAL_THEN `~(ring_sub r c a = ring_0 (r:B ring))` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_inv r (ring_sub r c a) IN ring_carrier (r:B ring)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_SUB]; ALL_TAC] THEN
      MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_SIMP_TAC[RING_SUB; RING_NEG] THEN
      TRANS_TAC EQ_TRANS
       `ring_mul r (ring_sub r c a) (ring_inv r (ring_sub r c a)):B` THEN
      CONJ_TAC THENL [RING_TAC; ASM_SIMP_TAC[FIELD_MUL_RINV; RING_SUB]]]) in
  let jx_gdiv = prove
   (`!q (k:A ring).
       prime q /\ 5 <= q /\ algebraically_closed_field k /\ ring_char k = q
       ==> ring_divides (poly_ring k (:1))
            (ring_product (poly_ring k (:1))
               (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
               (\a. ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                      (ring_mul (poly_ring k (:1))
                        (poly_const k (ring_sub k (ring_of_num k 1728) a))
                        (poly_var k one))))
            (ec_hasse_invariant q
                 (poly_ring k (:1),ring_1 (poly_ring k (:1)),
                     ring_0 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
                     ring_mul (poly_ring k (:1))
                      (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring
                        k (:1)) 36))
                      (poly_var k one),
                     ring_neg (poly_ring k (:1)) (poly_var k one)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[algebraically_closed_field]; ALL_TAC] THEN
    SUBGOAL_THEN `!a. a IN ec_ssjset q k ==> a IN ring_carrier (k:A ring)`
    ASSUME_TAC THENL [REWRITE_TAC[ec_ssjset; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k
                      ==> poly_const k x IN ring_carrier (poly_ring (k:A
                        ring) (:1))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC jx_proddiv THEN
    EXISTS_TAC `\a. ring_neg k (ring_inv k (ring_sub k (ring_of_num k
      1728) a)):A` THEN
    ASM_SIMP_TAC[jx_card; jx_hin] THEN CONJ_TAC THENL
     [X_GEN_TAC `a:A` THEN
      REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
        STRIP_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(ring_sub k (ring_of_num k 1728) a = ring_0 (k:A ring))`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_OF_NUM] THEN ASM_MESON_TAC[];
         ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_ADD THEN REWRITE_TAC[RING_1] THEN
        MATCH_MP_TAC RING_MUL THEN SIMP_TAC[POLY_VAR_UNIV] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_OF_NUM];
        ASM_SIMP_TAC[RING_NEG; RING_INV; RING_SUB; RING_OF_NUM];
        MP_TAC(ISPECL [`k:A ring`; `a:A`; `ring_of_num k 1728:A`]
          (CONJUNCT2 jx_fld)) THEN
        ASM_SIMP_TAC[RING_OF_NUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC EC_HASSE_INVARIANT_JFAMILY_EVAL_SSJSET THEN
          ASM_REWRITE_TAC[];
        X_GEN_TAC `g:(1->num)->A` THEN DISCH_TAC THEN MATCH_MP_TAC jx_ldiv THEN
        ASM_SIMP_TAC[RING_SUB; RING_OF_NUM]];
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
      REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
        STRIP_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(ring_sub k (ring_of_num k 1728) a = ring_0 (k:A ring))`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_OF_NUM] THEN ASM_MESON_TAC[];
         ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_sub k (ring_of_num k 1728) (b:A)`;
        `ring_neg k (ring_inv k (ring_sub k (ring_of_num k 1728) a)):A`]
          jx_evl) THEN
      ASM_SIMP_TAC[RING_SUB; RING_OF_NUM; RING_NEG; RING_INV] THEN
      DISCH_THEN(ASSUME_TAC o SYM) THEN
      MATCH_MP_TAC(ISPEC `k:A ring` (prove
       (`!(r:B ring) a b c.
           a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
           ring_sub r c a = ring_sub r c b ==> a = b`,
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `a = ring_sub r c (ring_sub r c (a:B))` SUBST1_TAC THENL
         [RING_TAC; ASM_REWRITE_TAC[] THEN RING_TAC]))) THEN
      EXISTS_TAC `ring_of_num k 1728:A` THEN ASM_SIMP_TAC[RING_OF_NUM] THEN
      MATCH_MP_TAC(ISPEC `k:A ring` (CONJUNCT1 jx_fld)) THEN
      EXISTS_TAC `ring_inv k (ring_sub k (ring_of_num k 1728) a):A` THEN
      ASM_SIMP_TAC[RING_SUB; RING_OF_NUM; RING_INV; FIELD_MUL_RINV]]) in
  let jx_deg1 = prove
   (`!(k:A ring) w.
       field k /\ w IN ring_carrier k /\ ~(w = ring_0 k)
       ==> poly_deg k (ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
              (ring_mul (poly_ring k (:1)) (poly_const k w) (poly_var k
                one))) = 1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k
                      ==> poly_const k x IN ring_carrier (poly_ring (k:A
                        ring) (:1))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism (k,poly_ring (k:A ring) (:1))
       (poly_const k)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (poly_ring k (:1)) (poly_const k w) (poly_var k one)
                  IN ring_carrier (poly_ring (k:A ring) (:1))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[POLY_VAR_UNIV]; ALL_TAC] THEN
    SUBGOAL_THEN `poly_deg (k:A ring) (ring_mul (poly_ring k (:1))
      (poly_const k w)
                    (poly_var k one)) = 1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[POLY_DEG_CONST_MUL; POLY_VAR_UNIV; POLY_DEG_VAR] THEN
      ASM_SMT_TAC[field];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
      RING_HOMOMORPHISM_1 th)]) THEN
    SUBGOAL_THEN `!x y. ring_add (poly_ring (k:A ring) (:1)) x y =
      poly_add k x y`
    (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[POLY_RING_CLAUSES];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `ring_mul (poly_ring k (:1)) (poly_const k w) (poly_var k
        one):(1->num)->A`;
      `ring_1 k:A`] POLY_DEG_ADD_CONST) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_1] THEN
      UNDISCH_TAC `ring_mul (poly_ring k (:1)) (poly_const k w) (poly_var k one)
                  IN ring_carrier (poly_ring (k:A ring) (:1))` THEN
      REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN MESON_TAC[];
      ASM_SIMP_TAC[]]) in
  let jx_fld2 = prove
   (`!(r:B ring) c x.
       field r /\ c IN ring_carrier r /\ x IN ring_carrier r
       ==> (ring_add r (ring_1 r) (ring_mul r c x) = ring_0 r
            ==> x = ring_neg r (ring_inv r c)) /\
           (~(x = ring_0 r)
            ==> ring_inv r (ring_sub r (ring_add r c (ring_inv r x)) c) = x /\
                ~(ring_add r c (ring_inv r x) = c) /\
                (ring_add r c (ring_inv r x) = ring_0 r
                 ==> ring_add r (ring_1 r) (ring_mul r c x) = ring_0 r) /\
                ring_add r (ring_1 r)
                  (ring_mul r (ring_sub r c (ring_add r c (ring_inv r x))) x) =
                ring_0 r)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `ring_inv r c = ring_neg r (x:B)` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_NEG] THEN
        TRANS_TAC EQ_TRANS
         `ring_sub r (ring_1 r) (ring_add r (ring_1 r) (ring_mul r c x)):B` THEN
        CONJ_TAC THENL [RING_TAC; ASM_REWRITE_TAC[] THEN RING_TAC];
        ASM_SIMP_TAC[RING_NEG_NEG]];
      DISCH_TAC THEN
      SUBGOAL_THEN `ring_inv r x IN ring_carrier (r:B ring) /\
                    ring_mul r x (ring_inv r x) = ring_1 r /\
                    ~(ring_inv r x = ring_0 r)` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; FIELD_INV_EQ_0]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub r (ring_add r c (ring_inv r x)) c =
        ring_inv r (x:B)`
      SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_MESON_TAC[RING_MUL_SYM];
        DISCH_TAC THEN UNDISCH_TAC `~(ring_inv r x = ring_0 (r:B ring))` THEN
        REWRITE_TAC[] THEN
        TRANS_TAC EQ_TRANS `ring_sub r (ring_add r c (ring_inv r x)) (c:B)` THEN
        CONJ_TAC THENL [RING_TAC; ASM_REWRITE_TAC[] THEN RING_TAC];
        DISCH_TAC THEN
        TRANS_TAC EQ_TRANS `ring_mul r x (ring_add r c (ring_inv r x)):B` THEN
        CONJ_TAC THENL
         [TRANS_TAC EQ_TRANS
           `ring_add r (ring_mul r x (ring_inv r x)) (ring_mul r c x):B` THEN
          CONJ_TAC THENL [ASM_REWRITE_TAC[]; RING_TAC];
          ASM_REWRITE_TAC[] THEN RING_TAC];
        TRANS_TAC EQ_TRANS
         `ring_sub r (ring_1 r) (ring_mul r x (ring_inv r x)):B` THEN
        CONJ_TAC THENL [RING_TAC; ASM_REWRITE_TAC[] THEN RING_TAC]]]) in
  let jx_qroot = prove
   (`!q (k:A ring) Q x.
       prime q /\ 5 <= q /\ algebraically_closed_field k /\ ring_char k = q /\
       Q IN ring_carrier (poly_ring k (:1)) /\
       ec_hasse_invariant q (poly_ring k (:1),ring_1 (poly_ring k (:1)),
         ring_0 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
         ring_mul (poly_ring k (:1))
          (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 36))
          (poly_var k one),
         ring_neg (poly_ring k (:1)) (poly_var k one)) =
       ring_mul (poly_ring k (:1)) (ring_product (poly_ring k (:1))
          (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
          (\a. ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                 (ring_mul (poly_ring k (:1))
                   (poly_const k (ring_sub k (ring_of_num k 1728) a))
                   (poly_var k one)))) Q /\
       x IN ring_carrier k /\ poly_eval k Q x = ring_0 k
       ==> x = ring_neg k (ring_inv k (ring_of_num k 1728))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[algebraically_closed_field]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num k 1728 IN ring_carrier (k:A ring)`
      ASSUME_TAC THENL
     [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
    ASM_CASES_TAC
     `ring_add k (ring_1 k) (ring_mul k (ring_of_num k 1728) x) =
       ring_0 (k:A ring)`
    THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_of_num k 1728:A`; `x:A`] jx_fld2) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a. a IN ec_ssjset q k ==> a IN ring_carrier (k:A ring)`
    ASSUME_TAC THENL [REWRITE_TAC[ec_ssjset; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k
                      ==> poly_const k x IN ring_carrier (poly_ring (k:A
                        ring) (:1))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. b IN ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728}
          ==> ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
               (ring_mul (poly_ring k (:1))
                 (poly_const k (ring_sub k (ring_of_num k 1728) b))
                 (poly_var k one)) IN ring_carrier (poly_ring (k:A ring) (:1))`
    ASSUME_TAC THENL
     [X_GEN_TAC `b:A` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
      MATCH_MP_TAC RING_ADD THEN REWRITE_TAC[RING_1] THEN
      MATCH_MP_TAC RING_MUL THEN SIMP_TAC[POLY_VAR_UNIV] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC RING_SUB THEN
      ASM_SMT_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ring_product (poly_ring k (:1))
          (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
          (\a. ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                 (ring_mul (poly_ring k (:1))
                   (poly_const k (ring_sub k (ring_of_num k 1728) a))
                   (poly_var k one)))) IN ring_carrier (poly_ring (k:A
                     ring) (:1))`
    ASSUME_TAC THENL [REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`; `x:A`]
      EC_SSJSET_OF_HASSE_INVARIANT_JFAMILY_EVAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(:1)`; `x:A`]
       RING_HOMOMORPHISM_POLY_EVAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[BETA_RULE(MATCH_MP
        RING_HOMOMORPHISM_MUL th)]) THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN REWRITE_TAC[POLY_EVAL];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_num k 1728:A`; `x:A`] jx_fld2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`;
      `ring_add k (ring_of_num k 1728) (ring_inv k x):A`]
      EC_HASSE_INVARIANT_JFAMILY_SIMPLE_ROOT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    ASM_SIMP_TAC[RING_POW_2; RING_SUB; POLY_VAR_UNIV] THEN
    MATCH_MP_TAC RING_DIVIDES_MUL2 THEN
    SUBGOAL_THEN `!y z. poly_sub k y z = ring_sub (poly_ring (k:A
      ring) (:1)) y z`
    ASSUME_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `x:A`; `(ring_product (poly_ring k (:1))
          (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
          (\a. ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                 (ring_mul (poly_ring k (:1))
                   (poly_const k (ring_sub k (ring_of_num k 1728) a))
                   (poly_var k one)))):(1->num)->A`]
                     POLY_DIVIDES_X_MINUS_ROOT_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `ec_ssjset q (k:A ring) DIFF {ring_0 k,
        ring_of_num k 1728}`;
        `\a. ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
               (ring_mul (poly_ring k (:1))
                 (poly_const k (ring_sub k (ring_of_num k 1728) a))
                 (poly_var k one)):(1->num)->A`; `x:A`]
                   POLY_EVAL_RING_PRODUCT) THEN
      ASM_SIMP_TAC[jx_card] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
        jx_card] THEN
      EXISTS_TAC `ring_add k (ring_of_num k 1728) (ring_inv k x):A` THEN
      ASM_SIMP_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY; jx_evl; RING_SUB;
        RING_OF_NUM;
                   RING_ADD; RING_INV];
      MP_TAC(ISPECL [`k:A ring`; `x:A`; `Q:(1->num)->A`]
        POLY_DIVIDES_X_MINUS_ROOT_EQ) THEN
      ASM_REWRITE_TAC[]]) in
  prove
   (`!(q:num) (k:A ring) (m:num) (e4:num) (e6:num).
       prime q /\ 5 <= q /\ 12 * m + 4 * e4 + 6 * e6 = q - 1 /\
       e4 <= 2 /\ e6 <= 1 /\ algebraically_closed_field k /\ ring_char k = q
       ==> ec_hasse_invariant q (poly_ring k (:1),ring_1 (poly_ring k (:1)),
         ring_0 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
         ring_mul (poly_ring k (:1))
          (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 36))
          (poly_var k one),
         ring_neg (poly_ring k (:1)) (poly_var k one)) =
           ring_mul (poly_ring k (:1))
            (ring_pow (poly_ring k (:1))
              (ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                (ring_mul (poly_ring k (:1)) (ring_of_num (poly_ring k (:1))
                  1728)
                  (poly_var k one)))
              (2 * m + e4 + e6))
            (ring_product (poly_ring k (:1))
          (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
          (\a. ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                 (ring_mul (poly_ring k (:1))
                   (poly_const k (ring_sub k (ring_of_num k 1728) a))
                   (poly_var k one))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[algebraically_closed_field]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num k 1728 IN ring_carrier (k:A ring) /\
                  ~(ring_of_num k 1728 = ring_0 k)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[jx_1728; RING_OF_NUM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`q:num`; `m:num`; `e4:num`; `e6:num`] jx_arith) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`] jx_card) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!a. a IN ec_ssjset q k ==> a IN ring_carrier (k:A ring)`
    ASSUME_TAC THENL [REWRITE_TAC[ec_ssjset; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k
                      ==> poly_const k x IN ring_carrier (poly_ring (k:A
                        ring) (:1))`
    ASSUME_TAC THENL
     [MP_TAC (ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. b IN (ec_ssjset q (k:A ring) DIFF {ring_0 k, ring_of_num k 1728}) ==>
       (\a. ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
               (ring_mul (poly_ring k (:1))
                 (poly_const k (ring_sub k (ring_of_num k 1728) a))
                 (poly_var k one)):(1->num)->A) b IN ring_carrier
                   (poly_ring k (:1)) /\
                      poly_deg k ((\a. ring_add (poly_ring k (:1)) (ring_1
                        (poly_ring k (:1)))
               (ring_mul (poly_ring k (:1))
                 (poly_const k (ring_sub k (ring_of_num k 1728) a))
                 (poly_var k one)):(1->num)->A) b) = 1`
    ASSUME_TAC THENL
     [X_GEN_TAC `b:A` THEN
      REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
        STRIP_TAC THEN
      SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_ADD THEN REWRITE_TAC[RING_1] THEN
        MATCH_MP_TAC RING_MUL THEN SIMP_TAC[POLY_VAR_UNIV] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB];
        MATCH_MP_TAC jx_deg1 THEN ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(ec_ssjset q (k:A ring) DIFF {ring_0 k,
      ring_of_num k 1728})`; `(\a. ring_add (poly_ring k (:1)) (ring_1
        (poly_ring k (:1)))
               (ring_mul (poly_ring k (:1))
                 (poly_const k (ring_sub k (ring_of_num k 1728) a))
                 (poly_var k one)):(1->num)->A)`] jx_degprod) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
    SUBGOAL_THEN `(ring_product (poly_ring k (:1))
          (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
          (\a. ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                 (ring_mul (poly_ring k (:1))
                   (poly_const k (ring_sub k (ring_of_num k 1728) a))
                   (poly_var k one)))) IN ring_carrier (poly_ring (k:A
                     ring) (:1))`
    ASSUME_TAC THENL [REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`] jx_gdiv) THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`] jx_hin) THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`] EC_HASSE_INVARIANT_JFAMILY) THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`] jx_qroot) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ec_hasse_invariant q (poly_ring k (:1),ring_1 (poly_ring k (:1)),
         ring_0 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
         ring_mul (poly_ring k (:1))
          (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 36))
          (poly_var k one),
         ring_neg (poly_ring k (:1)) (poly_var k
           one)):(1->num)->A`,`h:(1->num)->A`) THEN
    GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    DISCH_TAC THEN REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `Q:(1->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST_ALL_TAC)))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:(1->num)->A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      MP_TAC(ISPECL [`k:A ring`; `ring_of_num k 1728:A`;
        `Q:(1->num)->A`] jx_only2) THEN
      ASM_REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    SUBGOAL_THEN
     `poly_eval k (ring_mul (poly_ring k (:1)) (ring_product (poly_ring k (:1))
          (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
          (\a. ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                 (ring_mul (poly_ring k (:1))
                   (poly_const k (ring_sub k (ring_of_num k 1728) a))
                   (poly_var k one)))) Q) (ring_0 k) = ring_1 (k:A ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_EVAL_AT_0; RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `~(Q = ring_0 (poly_ring (k:A ring) (:1)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `poly_eval k (ring_mul (poly_ring k (:1)) (ring_product
         (poly_ring k (:1))
          (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
          (\a. ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                 (ring_mul (poly_ring k (:1))
                   (poly_const k (ring_sub k (ring_of_num k 1728) a))
                   (poly_var k one)))) Q) (ring_0 k) = ring_1 (k:A ring)` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO] THEN REWRITE_TAC[POLY_RING_CLAUSES;
        POLY_EVAL_0] THEN
      ASM_SMT_TAC[field];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(ring_product (poly_ring k (:1))
          (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
          (\a. ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                 (ring_mul (poly_ring k (:1))
                   (poly_const k (ring_sub k (ring_of_num k 1728) a))
                   (poly_var k one)))):(1->num)->A`; `Q:(1->num)->A`] (prove
     (`!(k:A ring) p q.
         field k /\ p IN ring_carrier (poly_ring k (:1)) /\
         q IN ring_carrier (poly_ring k (:1)) /\
         ~(p = ring_0 (poly_ring k (:1))) /\ ~(q = ring_0 (poly_ring k (:1)))
         ==> poly_deg k (ring_mul (poly_ring k (:1)) p q) =
             poly_deg k p + poly_deg k q`,
      REPEAT GEN_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN
      MESON_TAC[POLY_DEG_MUL; FIELD_IMP_INTEGRAL_DOMAIN]))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `poly_deg k (Q:(1->num)->A) = 2 * m + e4 + e6` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (free_in `poly_deg (k:A ring)
       (Q:(1->num)->A)` o concl)) THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `poly_eval k (ring_product (poly_ring k (:1))
          (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
          (\a. ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                 (ring_mul (poly_ring k (:1))
                   (poly_const k (ring_sub k (ring_of_num k 1728) a))
                   (poly_var k one)))) (ring_0 k) = ring_1 (k:A ring)`
                     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(ec_ssjset q (k:A ring) DIFF {ring_0 k,
       ring_of_num k 1728})`; `(\a. ring_add (poly_ring k (:1)) (ring_1
         (poly_ring k (:1)))
               (ring_mul (poly_ring k (:1))
                 (poly_const k (ring_sub k (ring_of_num k 1728) a))
                 (poly_var k one)):(1->num)->A)`; `ring_0 k:A`]
                   POLY_EVAL_RING_PRODUCT) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[RING_0]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN X_GEN_TAC `b:A` THEN
      REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_DIFF]; ALL_TAC] THEN
      ASM_SIMP_TAC[jx_evl; RING_SUB; RING_0; RING_MUL_RZERO;
        RING_ADD_RZERO; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_eval k (ring_mul (poly_ring k (:1)) (poly_const k c)
        (ring_pow (poly_ring k (:1)) (ring_add (poly_ring k (:1)) (ring_1
          (poly_ring k (:1)))
   (ring_mul (poly_ring k (:1)) (poly_const k (ring_of_num k 1728)) (poly_var k
     one))) (2 * m + e4 + e6))) (ring_0 k) = (c:A)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
   (ring_mul (poly_ring k (:1)) (poly_const k (ring_of_num k 1728)) (poly_var k
     one))) IN ring_carrier (poly_ring (k:A ring) (:1)) /\
                    poly_const k c IN ring_carrier (poly_ring (k:A ring) (:1))`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1; POLY_VAR_UNIV; RING_OF_NUM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `(:1)`; `ring_0 k:A`]
        RING_HOMOMORPHISM_POLY_EVAL) THEN
      REWRITE_TAC[RING_0] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[BETA_RULE(MATCH_MP
        RING_HOMOMORPHISM_MUL th);
        BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW th); RING_POW; POLY_EVAL_CONST;
        jx_evl; RING_0; RING_1; RING_MUL_RZERO; RING_ADD_RZERO; RING_POW_ONE;
        RING_MUL_RID; RING_OF_NUM]);
      ALL_TAC] THEN
    SUBGOAL_THEN `c = ring_1 (k:A ring)` SUBST_ALL_TAC THENL
    [UNDISCH_TAC
     `poly_eval k (ring_mul (poly_ring k (:1)) (ring_product (poly_ring k (:1))
          (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
          (\a. ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                 (ring_mul (poly_ring k (:1))
                   (poly_const k (ring_sub k (ring_of_num k 1728) a))
                   (poly_var k one))))
        (ring_mul (poly_ring k (:1)) (poly_const k c)
          (ring_pow (poly_ring k (:1)) (ring_add (poly_ring k (:1)) (ring_1
            (poly_ring k (:1)))
   (ring_mul (poly_ring k (:1)) (poly_const k (ring_of_num k 1728)) (poly_var k
     one))) (2 * m + e4 + e6)))) (ring_0 k) =
      ring_1 (k:A ring)` THEN
     MP_TAC(ISPECL [`k:A ring`; `(:1)`; `ring_0 k:A`]
       RING_HOMOMORPHISM_POLY_EVAL) THEN
     REWRITE_TAC[RING_0] THEN
     DISCH_THEN(fun th -> ASM_SIMP_TAC[BETA_RULE(MATCH_MP
       RING_HOMOMORPHISM_MUL th);
      BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW th); RING_MUL;
        RING_POW; RING_ADD;
      RING_1; POLY_VAR_UNIV; POLY_EVAL_CONST; jx_evl; RING_0; RING_MUL_RZERO;
      RING_ADD_RZERO; RING_POW_ONE; RING_MUL_LID; RING_MUL_RID; RING_OF_NUM]);
     ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ISPECL [`k:A ring`;
      `(:1)`] RING_HOMOMORPHISM_POLY_CONST);
      GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ISPECL [`k:A ring`;
        `(:1)`] RING_HOMOMORPHISM_POLY_CONST))] THEN
    SUBGOAL_THEN `(ring_add (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
   (ring_mul (poly_ring k (:1)) (poly_const k (ring_of_num k 1728)) (poly_var k
     one))) IN ring_carrier (poly_ring (k:A ring) (:1))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1; POLY_VAR_UNIV; RING_OF_NUM];
       ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_POW] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW]);;
