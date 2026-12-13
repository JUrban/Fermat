(* ========================================================================= *)
(* The supersingular j-set defined by the Hasse invariant and the theorems   *)
(* SS_JSET_HASSE_JINV_EQ, SS_JSET_HASSE_1728 and SS_JSET_HASSE_0, over       *)
(* fields. The Hasse invariant is ec_hasse_invariant of                      *)
(* FLT/eclegendrevr.ml, the curves of j-invariant 0 and 1728 are ec_ofj0     *)
(* and ec_ofj1728 of FLT/modcurve_ofj.ml; the Legendre curve is ec_legendre  *)
(* of Elliptic/supersing.ml.                                                 *)
(* ========================================================================= *)

needs "FLT/eclegendrevr.ml";;
needs "FLT/modcurve_ofj.ml";;

(* ------------------------------------------------------------------------- *)
(* ss_jset_hasse: the j in k such that every Weierstrass curve over k with   *)
(* nonzero discriminant and j-invariant j has Hasse invariant 0; q enters    *)
(* only through the Hasse invariant.                                         *)
(* ------------------------------------------------------------------------- *)

let ss_jset_hasse = new_definition
 `ss_jset_hasse q (k:A ring) =
        {j | j IN ring_carrier k /\
             !a1 a2 a3 a4 a6.
               a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
               a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
               a6 IN ring_carrier k /\
               ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
               ec_jinv(k,a1,a2,a3,a4,a6) = j
               ==> ec_hasse_invariant q (k,a1,a2,a3,a4,a6) = ring_0 k}`;;

(* ------------------------------------------------------------------------- *)
(* SS_JSET_HASSE_JINV_EQ: over a field of characteristic q prime, j is in    *)
(* the set iff one curve with j-invariant j has Hasse invariant 0. Proof:    *)
(* two curves with the same j-invariant have Hasse invariants equal up to a  *)
(* nonzero factor (EC_HASSE_INVARIANT_JINV_EQ).                              *)
(* ------------------------------------------------------------------------- *)

let SS_JSET_HASSE_JINV_EQ =
  let HCAR = prove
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
                 RING_POW; ec_b2; ec_b4; ec_b6])
  and CHAIN_TAC =
    REPEAT(((MATCH_MP_TAC RING_DIV ORELSE MATCH_MP_TAC RING_ADD ORELSE
             MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_SUB) THEN CONJ_TAC)
           ORELSE MATCH_MP_TAC RING_POW ORELSE MATCH_MP_TAC RING_NEG) THEN
    ASM_REWRITE_TAC[RING_OF_NUM; RING_0; RING_1] in
  let DCAR = prove
   (`!(k:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ec_disc(k,a1,a2,a3,a4,a6) IN ring_carrier k`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    CHAIN_TAC) in
  prove
   (`!q (k:A ring) a1 a2 a3 a4 a6 j.
        field k /\ prime q /\ ring_char k = q /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_jinv(k,a1,a2,a3,a4,a6) = j
        ==> (j IN ss_jset_hasse q k <=>
             ec_hasse_invariant q (k,a1,a2,a3,a4,a6) = ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    REWRITE_TAC[ss_jset_hasse; IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[ec_jinv; ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
        CHAIN_TAC;
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`q:num`; `k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                     `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
                    EC_HASSE_INVARIANT_JINV_EQ) THEN
      ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
      DISCH_THEN(MP_TAC o SYM) THEN
      ASM_SIMP_TAC[DCAR; RING_MUL_LZERO; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
                   INTEGRAL_DOMAIN_POW_EQ_0; HCAR; ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* COEFF_POLY_BINOMIAL_MONOMIALS (helper): the coefficient of X^d in (c X^a  *)
(* + e X^b)^n is the sum of binom(n,i) c^i e^(n-i) over the i with d = a i + *)
(* b (n - i). Proof: RING_BINOMIAL_THEOREM and COEFF_POLY_SUM,               *)
(* COEFF_POLY_LMUL, COEFF_POLY_VARPOW.                                       *)
(* ------------------------------------------------------------------------- *)

let COEFF_POLY_BINOMIAL_MONOMIALS = prove
 (`!(f:A ring) c e a b n d.
     c IN ring_carrier f /\ e IN ring_carrier f
     ==> coeff d (ring_pow (poly_ring f (:1))
                   (ring_add (poly_ring f (:1))
                     (ring_mul (poly_ring f (:1)) (poly_const f c)
                        (ring_pow (poly_ring f (:1)) (poly_var f one) a))
                     (ring_mul (poly_ring f (:1)) (poly_const f e)
                        (ring_pow (poly_ring f (:1)) (poly_var f one) b))) n) =
         ring_sum f (0..n)
          (\i. if d = a * i + b * (n - i)
               then ring_mul f (ring_of_num f (binom(n,i)))
                      (ring_mul f (ring_pow f c i) (ring_pow f e (n - i)))
               else ring_0 f)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_BINOMIAL_THEOREM; RING_MUL; POLY_CONST; RING_POW;
               POLY_VAR_UNIV] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) COEFF_POLY_SUM o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[POLY_RING_CLAUSES; IN_ELIM_THM]
     `!x. x IN ring_carrier(poly_ring (f:A ring) (:1)) ==> ring_polynomial f x`)
    THEN BETA_TAC THEN
    REPEAT((MATCH_MP_TAC RING_MUL THEN CONJ_TAC) ORELSE MATCH_MP_TAC RING_POW)
    THEN ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV; RING_OF_NUM; RING_POW];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN
   `!(c:A) a i. c IN ring_carrier f
      ==> ring_pow (poly_ring f (:1))
           (ring_mul (poly_ring f (:1)) (poly_const f c)
             (ring_pow (poly_ring f (:1)) (poly_var f one) a)) i =
          ring_mul (poly_ring f (:1)) (poly_const f (ring_pow f c i))
           (ring_pow (poly_ring f (:1)) (poly_var f one) (a * i))`
   (fun th -> ASM_SIMP_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_POW; POLY_CONST; RING_POW; POLY_VAR_UNIV;
                 RING_POW_POW] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
     (MATCH_MP RING_HOMOMORPHISM_POW
       (ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring f (:1)) (ring_of_num (poly_ring f (:1)) (binom (n,i)))
     (ring_mul (poly_ring f (:1))
       (ring_mul (poly_ring f (:1)) (poly_const f (ring_pow f c i))
         (ring_pow (poly_ring f (:1)) (poly_var f one) (a * i)))
       (ring_mul (poly_ring f (:1)) (poly_const f (ring_pow f e (n - i)))
         (ring_pow (poly_ring f (:1)) (poly_var f one) (b * (n - i))))) =
    ring_mul (poly_ring f (:1))
     (poly_const f (ring_mul f (ring_of_num f (binom(n,i)))
        (ring_mul f (ring_pow f (c:A) i) (ring_pow f e (n - i)))))
     (ring_pow (poly_ring f (:1)) (poly_var f one) (a * i + b * (n - i)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_POW_ADD; POLY_VAR_UNIV; RING_POW; RING_MUL; RING_OF_NUM;
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(f,poly_ring f (:1))
                             (poly_const (f:A ring))`);
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
                  (ASSUME `ring_homomorphism(f,poly_ring f (:1))
                             (poly_const (f:A ring))`)] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r a (ring_mul r (ring_mul r b d) (ring_mul r c e)) =
      ring_mul r (ring_mul r a (ring_mul r b c)) (ring_mul r d (e:A))`) THEN
    ASM_SIMP_TAC[POLY_CONST; RING_POW; POLY_VAR_UNIV; RING_OF_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) COEFF_POLY_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[RING_POWERSERIES_POW; RING_POWERSERIES_VAR] THEN
    REPEAT((MATCH_MP_TAC RING_MUL THEN CONJ_TAC) ORELSE MATCH_MP_TAC RING_POW)
    THEN ASM_REWRITE_TAC[RING_OF_NUM];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COEFF_POLY_VARPOW] THEN COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [MATCH_MP_TAC RING_MUL_RID; MATCH_MP_TAC RING_MUL_RZERO] THEN
  REPEAT((MATCH_MP_TAC RING_MUL THEN CONJ_TAC) ORELSE
         MATCH_MP_TAC RING_POW) THEN
  ASM_REWRITE_TAC[RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* PRIME_NOT_DIVIDES_BINOM (helper): a prime p with n < p does not divide    *)
(* binom(n,k) for k <= n. Proof: BINOM_FACT and DIVIDES_FACT_PRIME.          *)
(* ------------------------------------------------------------------------- *)

let PRIME_NOT_DIVIDES_BINOM = prove
 (`!p n k. prime p /\ n < p /\ k <= n ==> ~(p divides binom(n,k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(p:num) divides FACT n` MP_TAC THENL
   [MP_TAC(SPECL [`n - k:num`; `k:num`] BINOM_FACT) THEN
    ASM_SIMP_TAC[SUB_ADD] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[DIVIDES_LMUL];
    ASM_SIMP_TAC[DIVIDES_FACT_PRIME; NOT_LE]]);;

(* ------------------------------------------------------------------------- *)
(* EC_HASSE_INVARIANT_J1728 (helper): for q an odd prime equal to the        *)
(* characteristic, ec_ofj1728 (y^2 = x^3 + x) has Hasse invariant 0 iff (q - *)
(* 1) DIV 2 is odd: with m = (q - 1) DIV 2, the polynomial is 4 X^3 + 4 X    *)
(* and only i = m DIV 2 contributes to the coefficient of X^(2 m),           *)
(* binom(m,i) 4^m, nonzero mod q.                                            *)
(* ------------------------------------------------------------------------- *)

let EC_HASSE_INVARIANT_J1728 = prove
 (`!q (f:A ring).
     prime q /\ ring_char f = q /\ ~(q = 2)
     ==> (ec_hasse_invariant q (ec_ofj1728 f) = ring_0 f <=>
          ODD((q - 1) DIV 2))`,
  let AUX = prove
   (`!r a b c x:A.
       a IN ring_carrier r /\ b IN ring_carrier r /\
       c IN ring_carrier r /\ x IN ring_carrier r
       ==> ring_add r a (ring_add r (ring_mul r (ring_0 r) b)
                          (ring_add r (ring_mul r c x) (ring_0 r))) =
           ring_add r a (ring_mul r c (ring_pow r x 1))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?m. q = 2 * m + 1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[PRIME_ODD; ODD_EXISTS; ADD1]; ALL_TAC] THEN
  REWRITE_TAC[ec_ofj1728; ec_hasse_invariant; ec_b2; ec_b4; ec_b6] THEN
  SUBGOAL_THEN
   `ring_add f (ring_pow f (ring_0 f) 2)
             (ring_mul f (ring_of_num f 4) (ring_0 f)) =
    ring_0 (f:A ring) /\
    ring_mul f (ring_of_num f 2)
     (ring_add f (ring_mul f (ring_of_num f 2) (ring_1 f))
       (ring_mul f (ring_0 f) (ring_0 f))) = ring_of_num f 4`
   (fun th -> REWRITE_TAC[th]) THENL [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
   (ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST)] THEN
  ASM_SIMP_TAC[AUX; RING_MUL; RING_POW; POLY_CONST; POLY_VAR_UNIV;
               RING_OF_NUM] THEN
  ASM_SIMP_TAC[COEFF_POLY_BINOMIAL_MONOMIALS; RING_OF_NUM] THEN
  REWRITE_TAC[ARITH_RULE `(2 * m + 1) - 1 = 2 * m`] THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ] THEN
  ASM_CASES_TAC `EVEN m` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
      REWRITE_RULE[EVEN_EXISTS]) THEN
    REWRITE_TAC[GSYM NOT_EVEN; EVEN_DOUBLE] THEN
    SUBGOAL_THEN
     `!g. ring_sum f (0..2 * k)
           (\i. if 2 * (2 * k) = 3 * i + 1 * (2 * k - i) then g i
                else ring_0 f) =
          if g k IN ring_carrier f then g k else ring_0 (f:A ring)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      TRANS_TAC EQ_TRANS
       `ring_sum f (0..2 * k) (\i. if i = k then g i else ring_0 (f:A ring))`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        ASM_SIMP_TAC[ARITH_RULE
         `i <= 2 * k ==> (2 * (2 * k) = 3 * i + 1 * (2 * k - i) <=> i = k)`];
        REWRITE_TAC[SSB_RING_SUM_DELTA; IN_NUMSEG; LE_0;
                    ARITH_RULE `k <= 2 * k`]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_EXP; GSYM RING_OF_NUM_MUL;
                RING_OF_NUM_EQ_0] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(2 * (2 * k) + 1 divides 4)` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[ARITH_RULE `4 = 2 EXP 2`] THEN
      ASM_SIMP_TAC[PRIME_DIVEXP_EQ; DIVIDES_PRIME_PRIME; PRIME_2] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ;
                 PRIME_NOT_DIVIDES_BINOM;
                 ARITH_RULE `2 * k < 2 * (2 * k) + 1`; ARITH_RULE `k <= 2 * k`];
    ASM_REWRITE_TAC[GSYM NOT_EVEN] THEN
    TRANS_TAC EQ_TRANS `ring_sum f (0..m) (\i. ring_0 (f:A ring))` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[RING_SUM_0]] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_MESON_TAC[EVEN_EXISTS;
     ARITH_RULE `i <= m /\ 2 * m = 3 * i + 1 * (m - i) ==> m = 2 * i`]]);;

(* ------------------------------------------------------------------------- *)
(* EC_HASSE_INVARIANT_J0 (helper): for q an odd prime equal to the           *)
(* characteristic, ec_ofj0 (y^2 + y = x^3) has Hasse invariant 0 iff 3 does  *)
(* not divide (q - 1) DIV 2: the polynomial is 4 X^3 + 1 and only i = 2 m    *)
(* DIV 3 can contribute.                                                     *)
(* ------------------------------------------------------------------------- *)

let EC_HASSE_INVARIANT_J0 = prove
 (`!q (f:A ring).
     prime q /\ ring_char f = q /\ ~(q = 2)
     ==> (ec_hasse_invariant q (ec_ofj0 f) = ring_0 f <=>
          ~(3 divides ((q - 1) DIV 2)))`,
  let AUX = prove
   (`!r a b c x:A.
       a IN ring_carrier r /\ b IN ring_carrier r /\
       c IN ring_carrier r /\ x IN ring_carrier r
       ==> ring_add r a (ring_add r (ring_mul r (ring_0 r) b)
                          (ring_add r (ring_mul r (ring_0 r) x) c)) =
           ring_add r a (ring_mul r c (ring_pow r x 0))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?m. q = 2 * m + 1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[PRIME_ODD; ODD_EXISTS; ADD1]; ALL_TAC] THEN
  REWRITE_TAC[ec_ofj0; ec_hasse_invariant; ec_b2; ec_b4; ec_b6] THEN
  SUBGOAL_THEN
   `ring_add f (ring_pow f (ring_0 f) 2)
             (ring_mul f (ring_of_num f 4) (ring_0 f)) =
    ring_0 (f:A ring) /\
    ring_mul f (ring_of_num f 2)
     (ring_add f (ring_mul f (ring_of_num f 2) (ring_0 f))
       (ring_mul f (ring_0 f) (ring_1 f))) = ring_0 f /\
    ring_add f (ring_pow f (ring_1 f) 2)
             (ring_mul f (ring_of_num f 4) (ring_0 f)) =
    ring_1 f`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
   (ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST)] THEN
  ASM_SIMP_TAC[AUX; RING_MUL; RING_POW; POLY_CONST; POLY_VAR_UNIV;
               RING_OF_NUM; RING_1] THEN
  ASM_SIMP_TAC[COEFF_POLY_BINOMIAL_MONOMIALS; RING_OF_NUM; RING_1] THEN
  REWRITE_TAC[ARITH_RULE `(2 * m + 1) - 1 = 2 * m`] THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ] THEN
  ASM_CASES_TAC `3 divides m` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
      REWRITE_RULE[divides]) THEN
    REWRITE_TAC[MESON[divides] `3 divides 3 * k`] THEN
    SUBGOAL_THEN
     `!g. ring_sum f (0..3 * k)
           (\i. if 2 * (3 * k) = 3 * i + 0 * (3 * k - i) then g i
                else ring_0 f) =
          if g (2 * k) IN ring_carrier f then g (2 * k) else ring_0 (f:A ring)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      TRANS_TAC EQ_TRANS
       `ring_sum f (0..3 * k)
         (\i. if i = 2 * k then g i else ring_0 (f:A ring))`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        REWRITE_TAC[ARITH_RULE
         `2 * (3 * k) = 3 * i + 0 * (3 * k - i) <=> i = 2 * k`];
        REWRITE_TAC[SSB_RING_SUM_DELTA; IN_NUMSEG; LE_0;
                    ARITH_RULE `2 * k <= 3 * k`]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM; RING_1] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_1] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_EXP; GSYM RING_OF_NUM_MUL;
                RING_OF_NUM_EQ_0] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(2 * (3 * k) + 1 divides 4) /\ ~(2 * (3 * k) + 1 divides 1)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[DIVIDES_ONE] THEN CONJ_TAC THENL
       [ONCE_REWRITE_TAC[ARITH_RULE `4 = 2 EXP 2`] THEN
        ASM_SIMP_TAC[PRIME_DIVEXP_EQ; DIVIDES_PRIME_PRIME; PRIME_2] THEN
        ARITH_TAC;
        ASM_MESON_TAC[PRIME_1]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ;
                 PRIME_NOT_DIVIDES_BINOM;
                 ARITH_RULE `3 * k < 2 * (3 * k) + 1`;
                 ARITH_RULE `2 * k <= 3 * k`];
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `ring_sum f (0..m) (\i. ring_0 (f:A ring))` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[RING_SUM_0]] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_MESON_TAC[divides;
     ARITH_RULE `2 * m = 3 * i + 0 * (m - i) ==> m = 3 * (m - i)`]]);;

(* ------------------------------------------------------------------------- *)
(* SS_JSET_HASSE_1728 (for any field of odd prime characteristic q): 1728 is *)
(* in the set iff q MOD 4 = 3. Proof: SS_JSET_HASSE_JINV_EQ at ec_ofj1728    *)
(* and EC_HASSE_INVARIANT_J1728.                                             *)
(* ------------------------------------------------------------------------- *)

let SS_JSET_HASSE_1728 = prove
 (`!q (k:A ring).
     field k /\ prime q /\ ~(q = 2) /\ ring_char k = q
     ==> (ring_of_num k 1728 IN ss_jset_hasse q k <=> q MOD 4 = 3)`,
  let ARITH4 = prove
   (`!m. (2 * m + 1) MOD 4 = 3 <=> ODD m`,
    GEN_TAC THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `t:num` SUBST1_TAC)
     (REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS] (SPEC `m:num` EVEN_OR_ODD)) THEN
    REWRITE_TAC[ARITH_RULE `2 * 2 * t + 1 = t * 4 + 1`;
                ARITH_RULE `2 * SUC(2 * t) + 1 = t * 4 + 3`; MOD_MULT_ADD] THEN
    REWRITE_TAC[ODD; ODD_MULT; ARITH_ODD] THEN CONV_TAC NUM_REDUCE_CONV) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit k (ring_of_num k 2:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0;
                 DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
                 `ring_1 k:A`; `ring_0 k:A`; `ring_of_num k 1728:A`]
         SS_JSET_HASSE_JINV_EQ) THEN
  REWRITE_TAC[GSYM ec_ofj1728] THEN
  ASM_SIMP_TAC[EC_OFJ1728_JINV; RING_0; RING_1] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[EC_OFJ1728_DISC_UNIT; FIELD_UNIT]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[EC_HASSE_INVARIANT_J1728] THEN
  SUBGOAL_THEN `?m. q = 2 * m + 1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[PRIME_ODD; ODD_EXISTS; ADD1]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(2 * m + 1) - 1 = 2 * m`] THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ; ARITH4]);;

(* ------------------------------------------------------------------------- *)
(* SS_JSET_HASSE_0 (here for any field of prime characteristic q >= 5): 0    *)
(* is in the set iff q MOD 3 =                                               *)
(* 2. Proof: SS_JSET_HASSE_JINV_EQ at ec_ofj0 and EC_HASSE_INVARIANT_J0.     *)
(* ------------------------------------------------------------------------- *)

let SS_JSET_HASSE_0 = prove
 (`!q (k:A ring).
     field k /\ prime q /\ 5 <= q /\ ring_char k = q
     ==> (ring_0 k IN ss_jset_hasse q k <=> q MOD 3 = 2)`,
  let ARITH3 = prove
   (`!m. ~(3 divides 2 * m + 1) ==> (~(3 divides m) <=> (2 * m + 1) MOD 3 = 2)`,
    GEN_TAC THEN REWRITE_TAC[DIVIDES_MOD] THEN
    MP_TAC(SPECL [`m:num`; `3`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
    MAP_EVERY ABBREV_TAC [`t = m DIV 3`; `r = m MOD 3`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
    REWRITE_TAC[ARITH_RULE `2 * (t * 3 + r) + 1 = (2 * t) * 3 + (2 * r + 1)`;
                MOD_MULT_ADD] THEN
    REWRITE_TAC[ARITH_RULE `r < 3 <=> r = 0 \/ r = 1 \/ r = 2`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 2) /\ ~(q = 3) /\ ~(3 = q)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (ring_of_num k 3:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; RING_OF_NUM_EQ_0;
                 DIVIDES_PRIME_PRIME; PRIME_3];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_1 k:A`;
                 `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`]
         SS_JSET_HASSE_JINV_EQ) THEN
  REWRITE_TAC[GSYM ec_ofj0] THEN
  ASM_SIMP_TAC[EC_OFJ0_JINV; RING_0; RING_1] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[EC_OFJ0_DISC_UNIT; FIELD_UNIT]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[EC_HASSE_INVARIANT_J0] THEN
  SUBGOAL_THEN `~(3 divides q)` MP_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_3]; ALL_TAC] THEN
  SUBGOAL_THEN `?m. q = 2 * m + 1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[PRIME_ODD; ODD_EXISTS; ADD1]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(2 * m + 1) - 1 = 2 * m`] THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ] THEN MATCH_ACCEPT_TAC(SPEC `m:num` ARITH3));;
