(* ========================================================================= *)
(* The Hasse invariant of the j-family: for a prime q >= 5 and a field k of  *)
(* characteristic q, the Hasse invariant (ec_hasse_invariant of              *)
(* FLT/eclegendrevr.ml) of the curve y^2 + x y = x^3 - 36 t x - t over the   *)
(* polynomial ring k[t] (stated inline) is a polynomial in t of degree (q -  *)
(* 1) DIV 4 with constant coefficient 1.                                     *)
(* ========================================================================= *)

needs "FLT/eclegendrevr.ml";;

(* ------------------------------------------------------------------------- *)
(* EC_HASSE_INVARIANT_JFAMILY: for a prime q >= 5 and a field k of           *)
(* characteristic q, the Hasse invariant ec_hasse_invariant q of the curve   *)
(* y^2 + x y = x^3 - 36 t x - t over the polynomial ring k[t] = poly_ring k  *)
(* (:1) (t = poly_var k one) is a polynomial in t of degree (q               *)
(* - 1) DIV 4 with constant coefficient 1. Proof: write q = 2 m + 1; the     *)
(* local jfam_hasse_sum (with jfam_baux, the normalization of b2, 2 b4 and   *)
(* b6) writes the Hasse invariant, the coefficient of X^(2m) in (4 X^3 + b2  *)
(* X^2 + 2 b4 X + b6)^m, as the sum over l <= m of binom(m,l) times the      *)
(* coefficient of X^(2m) in b^l a^(m-l) times t^l, with a = 4 X^3 + X^2 and  *)
(* b = -(144 X + 4) (jfam_coeff_binom, the binomial expansion in k[t][X],    *)
(* with jfam_homin); jfam_e_coeff (with jfam_coeff_linpow) evaluates that    *)
(* coefficient as (-4)^l times the integer N(m,l) = sum over i of binom(l,i) *)
(* 36^i binom(m-l,2l-i) 4^(2l-i); jfam_n_zero (N(m,l) = 0 for m < 2 l)       *)
(* bounds the degree by m DIV 2 = (q - 1) DIV 4, jfam_n_top gives the top    *)
(* coefficient N(m, m DIV 2), which is nonzero in k, and N(m,0) = 1 gives    *)
(* the constant coefficient.                                                 *)
(* ------------------------------------------------------------------------- *)

let EC_HASSE_INVARIANT_JFAMILY =
  let jfam_homin = prove
   (`!r r' (f:A->B) x.
       ring_homomorphism(r,r') f /\ x IN ring_carrier r ==>
         f x IN ring_carrier r'`,
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[]) in
  let jfam_coeff_binom = prove
   (`!(k:A ring) a b m d.
       a IN ring_carrier(poly_ring k (:1)) /\ b IN
         ring_carrier(poly_ring k (:1))
       ==> coeff d
            (ring_pow (poly_ring (poly_ring k (:1)) (:1))
              (ring_add (poly_ring (poly_ring k (:1)) (:1))
                (ring_mul (poly_ring (poly_ring k (:1)) (:1))
                  (poly_const (poly_ring k (:1)) (poly_var k one))
                  (poly_const k o b))
                (poly_const k o a)) m) =
           ring_sum (poly_ring k (:1)) {l | l < m + 1}
            (\l. ring_mul (poly_ring k (:1))
                   (poly_const k
                     (ring_mul k (ring_of_num k (binom(m,l)))
                       (coeff d (ring_mul (poly_ring k (:1))
                                  (ring_pow (poly_ring k (:1)) b l)
                                  (ring_pow (poly_ring k (:1)) a (m - l))))))
                   (ring_pow (poly_ring k (:1)) (poly_var k one) l))`,
    REPEAT GEN_TAC THEN ABBREV_TAC `R = poly_ring (k:A ring) (:1)` THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `(:1)` (MATCH_MP RING_HOMOMORPHISM_POLY_RINGS
      (ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R:((1->num)->A) ring`; `(:1)`]
      RING_HOMOMORPHISM_POLY_CONST) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `poly_var (k:A ring) one IN ring_carrier (R:((1->num)->A)
      ring)` ASSUME_TAC THENL
     [EXPAND_TAC "R" THEN REWRITE_TAC[POLY_VAR_UNIV]; ALL_TAC] THEN
    SUBGOAL_THEN `!g. g IN ring_carrier R
                      ==> poly_const (k:A ring) o g IN
                          ring_carrier(poly_ring R (:1))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`R:((1->num)->A) ring`;
                     `poly_ring (R:((1->num)->A) ring) (:1)`;
                     `\p:(1->num)->A. (poly_const (k:A ring):A->(1->num)->A) o
                       p`; `g:(1->num)->A`]
        jfam_homin) THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!c. c IN ring_carrier R
                      ==> poly_const R c IN
                          ring_carrier (poly_ring (R:((1->num)->A) ring) (:1))`
    ASSUME_TAC THENL [SIMP_TAC[POLY_CONST]; ALL_TAC] THEN
    SUBGOAL_THEN `!p. p IN ring_carrier (R:((1->num)->A) ring) ==>
      ring_powerseries (k:A ring) p`
    ASSUME_TAC THENL
     [EXPAND_TAC "R" THEN
      SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; RING_POLYNOMIAL_IMP_POWERSERIES];
      ALL_TAC] THEN
    SUBGOAL_THEN `!p. p IN ring_carrier (poly_ring R (:1))
                      ==> ring_polynomial (R:((1->num)->A) ring) p`
    ASSUME_TAC THENL [SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow (poly_ring R (:1))
       (ring_add (poly_ring R (:1))
         (ring_mul (poly_ring R (:1)) (poly_const R (poly_var k one))
                                      (poly_const k o b))
         (poly_const k o a)) m =
      ring_sum (poly_ring R (:1)) (0..m)
       (\l. ring_mul (poly_ring R (:1))
             (poly_const R (ring_mul R (ring_of_num R (binom(m,l)))
                                     (ring_pow R (poly_var (k:A ring) one) l)))
             (poly_const k o
              ring_mul R (ring_pow R b l) (ring_pow R a (m - l))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_BINOMIAL_THEOREM; RING_MUL] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ASSUME `ring_homomorphism(R:((1->num)->A) ring,poly_ring R (:1))
                       (\p:(1->num)->A. poly_const (k:A ring) o p)`) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC(map (fun l -> BETA_RULE(MATCH_MP l th))
        [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW] @ [RING_POW])) THEN
      MP_TAC(ASSUME `ring_homomorphism(R:((1->num)->A) ring,poly_ring R (:1))
                       (poly_const (R:((1->num)->A) ring))`) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC(map (fun l -> MATCH_MP l th)
        [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW;
         RING_HOMOMORPHISM_RING_OF_NUM] @ [RING_POW; RING_OF_NUM])) THEN
      ASM_SIMP_TAC[RING_MUL_POW] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul r c (ring_mul r (ring_mul r x y) z) =
        ring_mul r (ring_mul r c x) (ring_mul r y (z:A))`) THEN
      ASM_SIMP_TAC[RING_POW; RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `{l | l < m + 1} = 0..m` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC;
       ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) COEFF_POLY_SUM o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_POW;
        RING_OF_NUM];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `coeff d (ring_mul (poly_ring R (:1))
             (poly_const R (ring_mul R (ring_of_num R (binom(m,l)))
                                     (ring_pow R (poly_var (k:A ring) one) l)))
             (poly_const k o
              ring_mul R (ring_pow R b l) (ring_pow R a (m - l)))) =
      ring_mul R (ring_mul R (ring_of_num R (binom(m,l)))
                             (ring_pow R (poly_var (k:A ring) one) l))
       (poly_const k (coeff d (ring_mul R (ring_pow R b l)
                                          (ring_pow R a (m - l)))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[POLY_RING_CLAUSES] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) COEFF_POLY_LMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM];
          MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
          FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_SIMP_TAC[RING_MUL; RING_POW]];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[coeff; o_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN `coeff d (ring_mul R (ring_pow R b l) (ring_pow R a (m - l)))
                  IN ring_carrier (k:A ring)` ASSUME_TAC THENL
     [MATCH_MP_TAC COEFF_IN_CARRIER THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
    MP_TAC(ASSUME `ring_homomorphism(k,R:((1->num)->A) ring) (poly_const (k:A
      ring))`) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC(map (fun l -> MATCH_MP l th)
      [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_RING_OF_NUM] @
        [RING_OF_NUM])) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_mul r c x) y = ring_mul r (ring_mul r c y) (x:A)`) THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_NUM] THEN
    ASM_SMT_TAC[jfam_homin]) in
  let jfam_baux = prove
   (`!r x:A. x IN ring_carrier r
      ==> ring_add r (ring_pow r (ring_1 r) 2)
            (ring_mul r (ring_of_num r 4) (ring_0 r)) = ring_1 r /\
          ring_mul r (ring_of_num r 2)
           (ring_add r (ring_mul r (ring_of_num r 2)
                         (ring_mul r (ring_neg r (ring_of_num r 36)) x))
                       (ring_mul r (ring_1 r) (ring_0 r))) =
          ring_neg r (ring_mul r (ring_of_num r 144) x) /\
          ring_add r (ring_pow r (ring_0 r) 2)
            (ring_mul r (ring_of_num r 4) (ring_neg r x)) =
          ring_neg r (ring_mul r (ring_of_num r 4) x)`,
    REPEAT STRIP_TAC THEN REPEAT CONJ_TAC THEN RING_TAC) in
  let jfam_hasse_sum = prove
   (`!q (k:A ring).
       ec_hasse_invariant q
        (poly_ring k (:1),ring_1 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
         ring_0 (poly_ring k (:1)),
         ring_mul (poly_ring k (:1))
          (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 36))
          (poly_var k one),
         ring_neg (poly_ring k (:1)) (poly_var k one)) =
       ring_sum (poly_ring k (:1)) {l | l < (q - 1) DIV 2 + 1}
        (\l. ring_mul (poly_ring k (:1))
               (poly_const k
                 (ring_mul k (ring_of_num k (binom((q - 1) DIV 2,l)))
                   (coeff (q - 1)
                     (ring_mul (poly_ring k (:1))
                       (ring_pow (poly_ring k (:1))
                         (ring_neg (poly_ring k (:1))
                           (ring_add (poly_ring k (:1))
                             (ring_mul (poly_ring k (:1))
                               (ring_of_num (poly_ring k (:1)) 144)
                               (poly_var k one))
                             (ring_of_num (poly_ring k (:1)) 4))) l)
                       (ring_pow (poly_ring k (:1))
                         (ring_add (poly_ring k (:1))
                           (ring_mul (poly_ring k (:1))
                             (ring_of_num (poly_ring k (:1)) 4)
                             (ring_pow (poly_ring k (:1)) (poly_var k one) 3))
                           (ring_pow (poly_ring k (:1)) (poly_var k one) 2))
                         ((q - 1) DIV 2 - l))))))
               (ring_pow (poly_ring k (:1)) (poly_var k one) l))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ec_hasse_invariant; ec_b2;
      ec_b4; ec_b6] THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `poly_var (k:A ring) one`]
      jfam_baux) THEN
    REWRITE_TAC[POLY_VAR_UNIV] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `ring_add (poly_ring (k:A ring) (:1))
        (ring_mul (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 4)
          (ring_pow (poly_ring k (:1)) (poly_var k one) 3))
        (ring_pow (poly_ring k (:1)) (poly_var k one) 2)`;
      `ring_neg (poly_ring (k:A ring) (:1))
        (ring_add (poly_ring k (:1))
          (ring_mul (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 144)
            (poly_var k one))
          (ring_of_num (poly_ring k (:1)) 4))`;
      `(q - 1) DIV 2`; `q - 1`] jfam_coeff_binom) THEN
    ANTS_TAC THENL
     [SIMP_TAC[RING_ADD; RING_MUL; RING_POW; RING_NEG; RING_OF_NUM;
               POLY_VAR_UNIV];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPEC `(:1)` (MATCH_MP RING_HOMOMORPHISM_POLY_RINGS
      (ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST))) THEN
    DISCH_THEN(fun th -> SIMP_TAC(map (fun l -> BETA_RULE(MATCH_MP l th))
      [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW;
       RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_RING_OF_NUM] @
      [RING_ADD; RING_MUL; RING_POW; RING_NEG; RING_OF_NUM;
        POLY_VAR_UNIV])) THEN
    SIMP_TAC[MATCH_MP POLY_COMPOSE_HOMOMORPHISM_VAR
      (ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST)] THEN
    MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `(:1)`]
      RING_HOMOMORPHISM_POLY_CONST) THEN
    DISCH_THEN(fun th -> SIMP_TAC(map (fun l -> MATCH_MP l th)
      [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW;
       RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_RING_OF_NUM;
       RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1] @
      [RING_ADD; RING_MUL; RING_POW; RING_NEG; RING_OF_NUM; RING_0; RING_1;
       POLY_VAR_UNIV])) THEN
    SUBGOAL_THEN
     `poly_var (poly_ring (k:A ring) (:1)) one IN
        ring_carrier(poly_ring (poly_ring k (:1)) (:1)) /\
      poly_const (poly_ring k (:1)) (poly_var k one) IN
        ring_carrier(poly_ring (poly_ring k (:1)) (:1))`
    MP_TAC THENL [SIMP_TAC[POLY_VAR_UNIV; POLY_CONST]; ALL_TAC] THEN
    SPEC_TAC(`poly_var (poly_ring (k:A ring) (:1)) one`,
             `x:(1->num)->(1->num)->A`) THEN
    SPEC_TAC(`poly_const (poly_ring (k:A ring) (:1)) (poly_var k
      one):(1->num)->(1->num)->A`,
             `t:(1->num)->(1->num)->A`) THEN
    SPEC_TAC(`poly_ring (poly_ring (k:A ring) (:1)) (:1)`,
             `r:((1->num)->(1->num)->A) ring`) THEN
    REPEAT STRIP_TAC THEN RING_TAC) in
  let jfam_coeff_linpow = prove
   (`!(r:A ring) c n d.
       c IN ring_carrier r
       ==> coeff d (ring_pow (poly_ring r (:1))
                     (ring_add (poly_ring r (:1))
                       (ring_mul (poly_ring r (:1)) (poly_const r c)
                         (poly_var r one))
                       (ring_1 (poly_ring r (:1)))) n) =
           ring_mul r (ring_of_num r (binom(n,d))) (ring_pow r c d)`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_BINOMIAL_THEOREM; RING_MUL; RING_1; POLY_CONST;
                 POLY_VAR_UNIV] THEN
    SUBGOAL_THEN `0..n = {t | t < n + 1}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC;
       ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_sum (poly_ring r (:1)) {t | t < n + 1}
       (\k. ring_mul (poly_ring r (:1)) (ring_of_num (poly_ring r (:1))
         (binom(n,k)))
         (ring_mul (poly_ring r (:1))
           (ring_pow (poly_ring r (:1))
             (ring_mul (poly_ring r (:1)) (poly_const r c) (poly_var r one)) k)
           (ring_pow (poly_ring r (:1)) (ring_1 (poly_ring r (:1))) (n - k)))) =
      ring_sum (poly_ring r (:1)) {t | t < n + 1}
       (\t. ring_mul (poly_ring r (:1))
             (poly_const r (ring_mul (r:A ring) (ring_of_num r (binom(n,t)))
                                    (ring_pow r c t)))
             (ring_pow (poly_ring r (:1)) (poly_var r one) t))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ASSUME `ring_homomorphism(r,poly_ring r (:1)) (poly_const (r:A
        ring))`) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC(map (fun l -> MATCH_MP l th)
        [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW;
         RING_HOMOMORPHISM_RING_OF_NUM] @ [RING_POW; RING_OF_NUM])) THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_POW_ONE; RING_MUL_RID; RING_MUL; RING_POW;
                   RING_OF_NUM; POLY_CONST; POLY_VAR_UNIV; RING_MUL_ASSOC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `\t. ring_mul (r:A ring) (ring_of_num r (binom(n,t)))
                                  (ring_pow r c t)`;
                   `n + 1`; `d:num`] COEFF_RING_SUM_MONOMIALS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW]; DISCH_THEN SUBST1_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `binom(n,d) = 0` SUBST1_TAC THENL
     [MATCH_MP_TAC BINOM_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_OF_NUM_0; RING_MUL_LZERO; RING_POW]) in
  let jfam_e_coeff = prove
   (`!(k:A ring) m j.
       j <= m
       ==> coeff (2 * m) (ring_mul (poly_ring (k:A ring) (:1)) (ring_pow
         (poly_ring k (:1)) (ring_neg (poly_ring k (:1)) (ring_add (poly_ring k
           (:1)) (ring_mul (poly_ring k (:1)) (ring_of_num (poly_ring k (:1))
             144) (poly_var k one)) (ring_of_num (poly_ring k (:1)) 4))) j)
                            (ring_pow (poly_ring k (:1)) (ring_add (poly_ring k
                              (:1)) (ring_mul (poly_ring k (:1)) (ring_of_num
                                (poly_ring k (:1)) 4) (ring_pow (poly_ring k
                                  (:1)) (poly_var k one) 3)) (ring_pow
                                    (poly_ring k (:1)) (poly_var k one)
                                      2)) (m - j))) =
           ring_mul k (ring_pow k (ring_neg k (ring_of_num k 4)) j) (ring_of_num
             k (nsum (0..2 * j) (\i. binom(j,i) * 36 EXP i * binom(m - j,2 * j -
               i) * 4 EXP (2 * j - i))))`,
    let AUX1 = prove
     (`!r x:A. x IN ring_carrier r
        ==> ring_neg r (ring_add r (ring_mul r (ring_of_num r 144) x)
                                   (ring_of_num r 4)) =
            ring_mul r (ring_neg r (ring_of_num r 4))
              (ring_add r (ring_mul r (ring_of_num r 36) x) (ring_1 r)) /\
            ring_add r (ring_mul r (ring_of_num r 4) (ring_pow r x 3))
                       (ring_pow r x 2) =
            ring_mul r (ring_pow r x 2)
              (ring_add r (ring_mul r (ring_of_num r 4) x) (ring_1 r))`,
      REPEAT STRIP_TAC THEN RING_TAC)
    and AUX2 = prove
     (`!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_mul r (ring_mul r a b) (ring_mul r c d) =
            ring_mul r a (ring_mul r c (ring_mul r b d))`,
      REPEAT STRIP_TAC THEN RING_TAC)
    and CL1 = prove
     (`!r c p d. c IN ring_carrier r /\ p IN ring_carrier(poly_ring r (:1))
        ==> coeff d (ring_mul (poly_ring r (:1)) (poly_const r c) p) =
            ring_mul (r:A ring) c (coeff d p)`,
      REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN
      SIMP_TAC[COEFF_POLY_LMUL; RING_POLYNOMIAL_IMP_POWERSERIES])
    and CL2 = prove
     (`!r p n d. p IN ring_carrier(poly_ring r (:1))
        ==> coeff d (ring_mul (poly_ring r (:1))
                      (ring_pow (poly_ring r (:1)) (poly_var r one) n) p) =
            if d < n then ring_0 (r:A ring) else coeff (d - n) p`,
      REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN
      SIMP_TAC[COEFF_POLY_VARPOW_MUL; RING_POLYNOMIAL_IMP_POWERSERIES])
    and CL3 = prove
     (`!r p q d. coeff d (ring_mul (poly_ring r (:1)) p q) =
                 ring_sum (r:A ring) (0..d)
                   (\a. ring_mul r (coeff a p) (coeff (d - a) q))`,
      REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_MUL]) in
    let CTAC =
      REPEAT((MATCH_MP_TAC RING_MUL THEN CONJ_TAC) ORELSE
             (MATCH_MP_TAC RING_ADD THEN CONJ_TAC) ORELSE
             MATCH_MP_TAC RING_POW ORELSE MATCH_MP_TAC RING_NEG) THEN
      ASM_REWRITE_TAC[POLY_CONST; RING_OF_NUM; RING_1; POLY_VAR_UNIV] in
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `poly_var (k:A ring) one IN ring_carrier(poly_ring k (:1))`
    ASSUME_TAC THENL [REWRITE_TAC[POLY_VAR_UNIV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (poly_ring (k:A ring) (:1)) (ring_pow (poly_ring k (:1))
       (ring_neg (poly_ring k (:1)) (ring_add (poly_ring k (:1)) (ring_mul
         (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 144) (poly_var k
           one)) (ring_of_num (poly_ring k (:1)) 4))) j)
                            (ring_pow (poly_ring k (:1)) (ring_add (poly_ring k
                              (:1)) (ring_mul (poly_ring k (:1)) (ring_of_num
                                (poly_ring k (:1)) 4) (ring_pow (poly_ring k
                                  (:1)) (poly_var k one) 3)) (ring_pow
                                    (poly_ring k (:1)) (poly_var k one)
                                      2)) (m - j)) =
      ring_mul (poly_ring k (:1)) (poly_const k (ring_pow k (ring_neg k
        (ring_of_num k 4)) j))
       (ring_mul (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) (poly_var k
         one) (2 * (m - j)))
         (ring_mul (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) (ring_add
           (poly_ring k (:1)) (ring_mul (poly_ring k (:1)) (poly_const k
             (ring_of_num k 36)) (poly_var k one)) (ring_1 (poly_ring
               k (:1)))) j)
                         (ring_pow (poly_ring k (:1)) (ring_add (poly_ring k
                           (:1)) (ring_mul (poly_ring k (:1)) (poly_const k
                             (ring_of_num k 4)) (poly_var k one)) (ring_1
                               (poly_ring k (:1)))) (m - j))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[AUX1] THEN
      MP_TAC(ASSUME `ring_homomorphism(k,poly_ring k (:1)) (poly_const (k:A
        ring))`) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC(map (fun l -> MATCH_MP l th)
        [RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_NEG;
         RING_HOMOMORPHISM_RING_OF_NUM] @ [RING_OF_NUM; RING_NEG])) THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_ADD; RING_MUL; RING_POW; RING_NEG;
                   RING_OF_NUM; RING_1] THEN
      ASM_SIMP_TAC[GSYM RING_POW_MUL] THEN
      MATCH_MP_TAC AUX2 THEN
      ASM_SIMP_TAC[RING_POW; RING_NEG; RING_OF_NUM; RING_ADD; RING_MUL; RING_1];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CL1 o lhand o snd) THEN
    ANTS_TAC THENL [CONJ_TAC THEN CTAC; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CL2 o lhand o snd) THEN
    ANTS_TAC THENL [CTAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[ARITH_RULE `j <= m ==> ~(2 * m < 2 * (m - j)) /\
                                        2 * m - 2 * (m - j) = 2 * j`] THEN
    REWRITE_TAC[CL3] THEN
    ASM_SIMP_TAC[jfam_coeff_linpow; RING_OF_NUM] THEN
    SIMP_TAC[SSB_RING_OF_NUM_NSUM; FINITE_NUMSEG] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_NUM; RING_POW; RING_MUL]) in
  let jfam_n_zero = prove
   (`!m j. j <= m /\ m < 2 * j
           ==> nsum (0..2 * j)
                (\i. binom(j,i) * 36 EXP i * binom(m - j,2 * j - i) *
                     4 EXP (2 * j - i)) = 0`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN
    REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[MULT_EQ_0; BINOM_EQ_0] THEN ASM_ARITH_TAC) in
  let jfam_n_top = prove
   (`(!L. nsum (0..2 * L)
           (\i. binom(L,i) * 36 EXP i * binom(2 * L - L,2 * L - i) *
                4 EXP (2 * L - i)) = 36 EXP L * 4 EXP L) /\
     (!n. nsum (0..2 * (n + 1))
           (\i. binom(n + 1,i) * 36 EXP i *
                binom((2 * (n + 1) + 1) - (n + 1),2 * (n + 1) - i) *
                4 EXP (2 * (n + 1) - i)) =
          (n + 1) * 36 EXP n * 4 EXP (n + 2) +
          36 EXP (n + 1) * (n + 2) * 4 EXP (n + 1))`,
    CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[ARITH_RULE `2 * L - L = L`] THEN
      TRANS_TAC EQ_TRANS
       `nsum (0..2 * L) (\i. if i = L then 36 EXP L * 4 EXP L else 0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN COND_CASES_TAC THENL
         [ASM_REWRITE_TAC[BINOM_REFL; ARITH_RULE `2 * L - L = L`; MULT_CLAUSES];
          REWRITE_TAC[MULT_EQ_0; BINOM_EQ_0] THEN ASM_ARITH_TAC];
        REWRITE_TAC[NSUM_DELTA; IN_NUMSEG; LE_0; ARITH_RULE `L <= 2 * L`]];
      GEN_TAC THEN
      SUBGOAL_THEN `binom(n + 1,n) = n + 1 /\ binom(n + 2,n + 1) = n + 2 /\
                    binom(n + 1,n + 1) = 1 /\ binom(n + 2,n + 2) = 1`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[BINOM_REFL] THEN
        REWRITE_TAC[ARITH_RULE `n + 2 = SUC(n + 1)`] THEN
        REWRITE_TAC[BINOM_PENULT; GSYM ADD1]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `nsum (0..2 * (n + 1))
         (\i. (if i = n then (n + 1) * 36 EXP n * 4 EXP (n + 2) else 0) +
              (if i = n + 1 then 36 EXP (n + 1) * (n + 2) * 4 EXP (n + 1)
               else 0))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        ASM_CASES_TAC `i:num = n` THENL
         [ASM_REWRITE_TAC[ARITH_RULE `~(n = n + 1)`;
            ARITH_RULE `(2 * (n + 1) + 1) - (n + 1) = n + 2 /\
                        2 * (n + 1) - n = n + 2`] THEN ARITH_TAC;
          ALL_TAC] THEN
        ASM_CASES_TAC `i = n + 1` THENL
         [ASM_REWRITE_TAC[ARITH_RULE `(2 * (n + 1) + 1) - (n + 1) = n + 2 /\
                        2 * (n + 1) - (n + 1) = n + 1`] THEN ARITH_TAC;
          ALL_TAC] THEN
        ASM_REWRITE_TAC[ADD_CLAUSES; MULT_EQ_0; BINOM_EQ_0] THEN ASM_ARITH_TAC;
        SIMP_TAC[NSUM_ADD; FINITE_NUMSEG] THEN
        REWRITE_TAC[NSUM_DELTA; IN_NUMSEG; LE_0;
                    ARITH_RULE `n <= 2 * (n + 1) /\ n + 1 <= 2 * (n + 1)`]]]) in
  prove
   (`!q (k:A ring).
       prime q /\ 5 <= q /\ field k /\ ring_char k = q
       ==> poly_deg k
            (ec_hasse_invariant q
              (poly_ring k (:1),ring_1 (poly_ring k (:1)),
               ring_0 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
               ring_mul (poly_ring k (:1))
                (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring
                  k (:1)) 36))
                (poly_var k one),
               ring_neg (poly_ring k (:1)) (poly_var k one))) =
           (q - 1) DIV 4 /\
           coeff 0
            (ec_hasse_invariant q
              (poly_ring k (:1),ring_1 (poly_ring k (:1)),
               ring_0 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
               ring_mul (poly_ring k (:1))
                (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring
                  k (:1)) 36))
                (poly_var k one),
               ring_neg (poly_ring k (:1)) (poly_var k one))) =
           ring_1 k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[jfam_hasse_sum] THEN
    SUBGOAL_THEN `?m. q = 2 * m + 1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
     [SUBGOAL_THEN `ODD q` MP_TAC THENL
       [ASM_MESON_TAC[PRIME_ODD; ARITH_RULE `5 <= q ==> ~(q = 2)`];
        REWRITE_TAC[ODD_EXISTS; ADD1]];
      ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `(2 * m + 1) - 1 = 2 * m`] THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN
    SUBGOAL_THEN
     `!j. coeff j (ring_sum (poly_ring k (:1)) {l | l < m + 1} (\l. ring_mul
       (poly_ring k (:1)) (poly_const k (ring_mul (k:A ring) (ring_of_num k
         (binom(m,l))) (coeff (2 * m) (ring_mul (poly_ring k (:1)) (ring_pow
           (poly_ring k (:1)) (ring_neg (poly_ring k (:1)) (ring_add (poly_ring
             k (:1)) (ring_mul (poly_ring k (:1)) (ring_of_num (poly_ring k
               (:1)) 144) (poly_var k one)) (ring_of_num (poly_ring k (:1)) 4)))
                 l) (ring_pow (poly_ring k (:1)) (ring_add (poly_ring k (:1))
                   (ring_mul (poly_ring k (:1)) (ring_of_num (poly_ring k (:1))
                     4) (ring_pow (poly_ring k (:1)) (poly_var k one) 3))
                       (ring_pow (poly_ring k (:1)) (poly_var k one) 2)) (m -
                         l)))))) (ring_pow (poly_ring k (:1)) (poly_var
                           k one) l))) =
          if j < m + 1
          then ring_mul k (ring_of_num k (binom(m,j)))
                (ring_mul k (ring_pow k (ring_neg k (ring_of_num k 4)) j)
                  (ring_of_num k (nsum (0..2 * j) (\i. binom(j,i) * 36 EXP i *
                    binom(m - j,2 * j - i) * 4 EXP (2 * j - i)))))
          else ring_0 k`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `\l. ring_mul (k:A ring) (ring_of_num k
        (binom(m,l))) (coeff (2 * m) (ring_mul (poly_ring k (:1)) (ring_pow
          (poly_ring k (:1)) (ring_neg (poly_ring k (:1)) (ring_add (poly_ring k
            (:1)) (ring_mul (poly_ring k (:1)) (ring_of_num (poly_ring k (:1))
              144) (poly_var k one)) (ring_of_num (poly_ring k (:1)) 4))) l)
                (ring_pow (poly_ring k (:1)) (ring_add (poly_ring k (:1))
                  (ring_mul (poly_ring k (:1)) (ring_of_num (poly_ring k (:1))
                    4) (ring_pow (poly_ring k (:1)) (poly_var k one) 3))
                      (ring_pow (poly_ring k (:1)) (poly_var k one) 2)) (m -
                        l))))`; `m + 1`; `j:num`]
        COEFF_RING_SUM_MONOMIALS) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[jfam_e_coeff; ARITH_RULE `t < m + 1 ==> t <= m`] THEN
        REPEAT((MATCH_MP_TAC RING_MUL THEN CONJ_TAC) ORELSE
               MATCH_MP_TAC RING_POW ORELSE MATCH_MP_TAC RING_NEG) THEN
        REWRITE_TAC[RING_OF_NUM];
        DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[jfam_e_coeff; ARITH_RULE `j < m + 1 ==> j <= m`]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?L. m = 2 * L \/ m = 2 * L + 1` (X_CHOOSE_TAC `L:num`) THENL
     [MESON_TAC[EVEN_OR_ODD; EVEN_EXISTS; ODD_EXISTS; ADD1]; ALL_TAC] THEN
    SUBGOAL_THEN `(2 * m) DIV 4 = L` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN
      FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THENL
       [EXISTS_TAC `0`; EXISTS_TAC `2`] THEN ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[ARITH_RULE `0 < m + 1`] THEN
      REWRITE_TAC[binom; MULT_CLAUSES; NUMSEG_SING; NSUM_SING; SUB_0; EXP;
                  RING_OF_NUM_1; RING_POW_0] THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_1]] THEN
    MATCH_MP_TAC POLY_DEG_EQ_COEFF THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
      MATCH_MP_TAC(SET_RULE `!s. (x:(1->num)->A) IN s /\
        s SUBSET {p | P p} ==> P x`) THEN
      EXISTS_TAC `ring_carrier(poly_ring (k:A ring) (:1))` THEN
      REWRITE_TAC[RING_SUM] THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN SET_TAC[];
      X_GEN_TAC `d:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LE] THEN
      DISCH_TAC THEN MP_TAC(SPECL [`m:num`; `d:num`] jfam_n_zero) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[RING_OF_NUM_0] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; RING_NEG; RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `L < m + 1 /\ L <= m` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `integral_domain (k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (prove
     (`!r a b c:A. integral_domain r /\ a IN ring_carrier r /\
                   b IN ring_carrier r /\ c IN ring_carrier r
                   ==> (ring_mul r a (ring_mul r b c) = ring_0 r <=>
                        a = ring_0 r \/ b = ring_0 r \/ c = ring_0 r)`,
      SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL])) o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM] THEN MATCH_MP_TAC RING_POW THEN
      MATCH_MP_TAC RING_NEG THEN REWRITE_TAC[RING_OF_NUM];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; RING_NEG_EQ_0; RING_OF_NUM_EQ_0;
                 RING_OF_NUM; RING_NEG] THEN
    ONCE_REWRITE_TAC[DE_MORGAN_THM] THEN ONCE_REWRITE_TAC[DE_MORGAN_THM] THEN
    REPEAT CONJ_TAC THENL
     [DISCH_TAC THEN SUBGOAL_THEN `2 * m + 1 divides FACT m` MP_TAC THENL
       [MP_TAC(SPECL [`m - L:num`; `L:num`] BINOM_FACT) THEN
        ASM_SIMP_TAC[SUB_ADD] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[DIVIDES_LMUL];
        ASM_SIMP_TAC[DIVIDES_FACT_PRIME] THEN ARITH_TAC];
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE o CONJUNCT1) THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
       [REWRITE_TAC[CONJUNCT1 jfam_n_top] THEN
        ONCE_REWRITE_TAC[ARITH_RULE `36 = 2 EXP 2 * 3 EXP 2 /\
          4 = 2 EXP 2`] THEN
        ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; DIVIDES_PRIME_PRIME;
                     PRIME_2; PRIME_3] THEN ASM_ARITH_TAC;
        SUBGOAL_THEN `?n. L = n + 1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
         [EXISTS_TAC `L - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[CONJUNCT2 jfam_n_top] THEN
        SUBGOAL_THEN
         `(n + 1) * 36 EXP n * 4 EXP (n + 2) +
          36 EXP (n + 1) * (n + 2) * 4 EXP (n + 1) =
          4 EXP (n + 2) * 36 EXP n * (10 * n + 19)`
        SUBST1_TAC THENL [REWRITE_TAC[EXP_ADD] THEN CONV_TAC NUM_RING;
          ALL_TAC] THEN
        SUBGOAL_THEN `~(2 * (2 * (n + 1) + 1) + 1 divides 10 * n + 19)`
        ASSUME_TAC THENL
         [DISCH_TAC THEN
          SUBGOAL_THEN `2 * (2 * (n + 1) + 1) + 1 divides 2 * n + 5`
            MP_TAC THENL
           [MATCH_MP_TAC DIVIDES_ADD_REVR THEN
            EXISTS_TAC `2 * (2 * (2 * (n + 1) + 1) + 1)` THEN
            ASM_SIMP_TAC[ARITH_RULE
             `2 * (2 * (2 * (n + 1) + 1) + 1) + 2 * n + 5 = 10 * n + 19`;
             DIVIDES_LMUL; DIVIDES_REFL];
            DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ARITH_TAC];
          ALL_TAC] THEN
        ONCE_REWRITE_TAC[ARITH_RULE `36 = 2 EXP 2 * 3 EXP 2 /\
          4 = 2 EXP 2`] THEN
        ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; DIVIDES_PRIME_PRIME;
                     PRIME_2; PRIME_3] THEN ASM_ARITH_TAC]]);;
