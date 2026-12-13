(* ========================================================================= *)
(* Division polynomials and multiplication by n on a Weierstrass curve.      *)
(*                                                                           *)
(* For P = (x,y) on E(k), k a field with disc <> 0: the values psi_n(P)      *)
(* (ec_psi_at of FLT/ecdivpoly.ml) form a normalised elliptic                *)
(* divisibility sequence (EC_PSI_AT_EDS, EC_PSI_AT_NET, EC_PSI_AT_ELLSEQ, by *)
(* FLT/ecedsnet.ml); the Jacobian doubling and addition formulas ec_jdbl,    *)
(* ec_jadd (new constants) represent the group law (EC_JDBL_REP,             *)
(* EC_JADD_REP); at a non-torsion point the triples (phi_n, om n, psi_n)     *)
(* satisfy the Jacobian ladder (EC_NT_JLADDER), which transfers along ring   *)
(* homomorphisms from the generic point of the function field to every       *)
(* affine point (EC_JLADDER, EC_JLADDER_REP). Hence nP = O iff               *)
(* psi_n(P) = 0, and x(nP) psi_n(P)^2 = phi_n(P) otherwise (EC_ZPOW_PSI);    *)
(* the statements EC_ZPOW_EQ_NONE_PSI, EC_ZPOW_X_PSI_SQ, EC_ZPOW_DIVPOLY,    *)
(* EC_POW_EQ_NONE_PREPSI_ODD; and, by base change to an algebraic closure,   *)
(* EC_BIGPHI_PSISQ_COPRIME (Phi_n and PsiSq_n are coprime).                  *)
(* ========================================================================= *)
(* Pruned for this repository: 38 of the 42 theorems of this file are kept.  *)

needs "Elliptic/ectors.ml";;
needs "Elliptic/ecisog.ml";;
needs "FLT/ecdivpoly.ml";;
needs "FLT/ecedsnet.ml";;

(* ------------------------------------------------------------------------- *)
(* Psi at a point is a normalised EDS (E4): the hypotheses of EDS_NET for    *)
(* W n = sgn n P(|n|) e(|n|), P = ec_preeds r (b^4,c,d), and their instance  *)
(* at ec_psi_at; the net and elliptic sequence relations.                    *)
(* ------------------------------------------------------------------------- *)

let EC_NORMEDS_OF_NUM = prove
 (`!(r:A ring) (b:A) (c:A) (d:A) (W:int->A) (k:num).
     b IN ring_carrier r /\ c IN ring_carrier r /\ d IN ring_carrier r /\
     (!n. W n =
          ring_mul r (ring_of_int r (int_sgn n))
           (ring_mul r (ec_preeds r (ring_pow r b 4,c,d) (num_of_int(abs n)))
                       (if EVEN(num_of_int(abs n)) then b else ring_1 r)))
     ==> W(&k) =
         ring_mul r (ec_preeds r (ring_pow r b 4,c,d) k)
                    (if EVEN k then b else ring_1 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
  SUBGOAL_THEN
   `ec_preeds r (ring_pow r b 4,c,d) k IN ring_carrier r /\
    (if EVEN k then b else ring_1 r) IN ring_carrier (r:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_PREEDS_IN_CARRIER; RING_POW] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  ASM_CASES_TAC `k = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[INT_SGN_0; RING_OF_INT_0; EC_PREEDS_SMALL] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL; RING_0];
    SUBGOAL_THEN `int_sgn(&k) = &1:int` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[INT_SGN; INT_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_OF_INT_1; RING_MUL_LID; RING_MUL]]);;

let EC_NORMEDS_HYPS = prove
 (`!(r:A ring) (b:A) (c:A) (d:A) (W:int->A).
     b IN ring_carrier r /\ c IN ring_carrier r /\ d IN ring_carrier r /\
     (!n. W n =
          ring_mul r (ring_of_int r (int_sgn n))
           (ring_mul r (ec_preeds r (ring_pow r b 4,c,d) (num_of_int(abs n)))
                       (if EVEN(num_of_int(abs n)) then b else ring_1 r)))
     ==> (!n. W n IN ring_carrier r) /\ W(&0) = ring_0 r /\
         W(&1) = ring_1 r /\ W(&2) = b /\
         (!n. W(--n) = ring_neg r (W n)) /\
         (!m. &2 <= m
              ==> W(&2 * m + &1) =
                  ring_sub r (ring_mul r (W(m + &2)) (ring_pow r (W m) 3))
                    (ring_mul r (W(m - &1)) (ring_pow r (W(m + &1)) 3))) /\
         (!m. &3 <= m
              ==> ring_mul r (W(&2 * m)) (W(&2)) =
                  ring_mul r (W m)
                   (ring_sub r
                     (ring_mul r (ring_pow r (W(m - &1)) 2) (W(m + &2)))
                     (ring_mul r (W(m - &2)) (ring_pow r (W(m + &1)) 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!k. ec_preeds r (ring_pow r b 4,c,d) k IN ring_carrier r) /\
    (!k. (if EVEN k then b else ring_1 r) IN ring_carrier (r:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_PREEDS_IN_CARRIER; RING_POW] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:A ring`; `b:A`; `c:A`; `d:A`; `W:int->A`]
    EC_NORMEDS_OF_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "numf") THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:int` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_INT];
    USE_THEN "numf" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EC_PREEDS_SMALL; ARITH_EVEN] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    USE_THEN "numf" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EC_PREEDS_SMALL; ARITH_EVEN] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1];
    USE_THEN "numf" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EC_PREEDS_SMALL; ARITH_EVEN] THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    X_GEN_TAC `n:int` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_ABS_NEG; INT_SGN_NEG; RING_OF_INT_NEG] THEN
    ASM_SIMP_TAC[RING_MUL_LNEG; RING_OF_INT; RING_MUL];
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?k:num. m = &k + &2:int`
     (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THENL
     [SUBGOAL_THEN `&0:int <= m - &2` MP_TAC THENL
       [ASM_INT_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN MATCH_MP_TAC MONO_EXISTS THEN
      GEN_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&2 * (&k + &2) + &1 = &(2 * k + 5):int /\
      (&k + &2) + &2 = &(k + 4):int /\ (&k + &2) - &1 = &(k + 1):int /\
      (&k + &2) + &1 = &(k + 3):int /\ &k + &2 = &(k + 2):int`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "numf" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EC_PREEDS_STEP; EVEN_ADD; EVEN_MULT; ARITH_EVEN] THEN
    ASM_CASES_TAC `EVEN k` THEN ASM_REWRITE_TAC[] THEN EDS_RING_TAC;
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?k:num. m = &k + &3:int`
     (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THENL
     [SUBGOAL_THEN `&0:int <= m - &3` MP_TAC THENL
       [ASM_INT_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN MATCH_MP_TAC MONO_EXISTS THEN
      GEN_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&2 * (&k + &3) = &(2 * k + 6):int /\
      (&k + &3) - &1 = &(k + 2):int /\ (&k + &3) + &2 = &(k + 5):int /\
      (&k + &3) - &2 = &(k + 1):int /\ (&k + &3) + &1 = &(k + 4):int /\
      &k + &3 = &(k + 3):int`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "numf" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EC_PREEDS_STEP; EC_PREEDS_SMALL; EVEN_ADD; EVEN_MULT;
                ARITH_EVEN] THEN
    ASM_CASES_TAC `EVEN k` THEN ASM_REWRITE_TAC[] THEN EDS_RING_TAC]);;

let EC_PSI_AT_EDS = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (x:A) (y:A).
     a1 IN ring_carrier r /\ a3 IN ring_carrier r /\
     x IN ring_carrier r /\ y IN ring_carrier r
     ==> (!n. ec_psi_at (r,a1,a2,a3,a4,a6) n (x,y) IN ring_carrier r) /\
         ec_psi_at (r,a1,a2,a3,a4,a6) (&0) (x,y) = ring_0 r /\
         ec_psi_at (r,a1,a2,a3,a4,a6) (&1) (x,y) = ring_1 r /\
         ec_psi_at (r,a1,a2,a3,a4,a6) (&2) (x,y) =
         ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y)
                                (ring_mul r a1 x)) a3 /\
         (!n. ec_psi_at (r,a1,a2,a3,a4,a6) (--n) (x,y) =
              ring_neg r (ec_psi_at (r,a1,a2,a3,a4,a6) n (x,y))) /\
         (!m. &2 <= m
              ==> ec_psi_at (r,a1,a2,a3,a4,a6) (&2 * m + &1) (x,y) =
                  ring_sub r
                   (ring_mul r (ec_psi_at (r,a1,a2,a3,a4,a6) (m + &2) (x,y))
                     (ring_pow r (ec_psi_at (r,a1,a2,a3,a4,a6) m (x,y)) 3))
                   (ring_mul r (ec_psi_at (r,a1,a2,a3,a4,a6) (m - &1) (x,y))
                     (ring_pow r
                       (ec_psi_at (r,a1,a2,a3,a4,a6) (m + &1) (x,y)) 3))) /\
         (!m. &3 <= m
              ==> ring_mul r (ec_psi_at (r,a1,a2,a3,a4,a6) (&2 * m) (x,y))
                    (ec_psi_at (r,a1,a2,a3,a4,a6) (&2) (x,y)) =
                  ring_mul r (ec_psi_at (r,a1,a2,a3,a4,a6) m (x,y))
                   (ring_sub r
                     (ring_mul r
                       (ring_pow r
                         (ec_psi_at (r,a1,a2,a3,a4,a6) (m - &1) (x,y)) 2)
                       (ec_psi_at (r,a1,a2,a3,a4,a6) (m + &2) (x,y)))
                     (ring_mul r
                       (ec_psi_at (r,a1,a2,a3,a4,a6) (m - &2) (x,y))
                       (ring_pow r
                         (ec_psi_at (r,a1,a2,a3,a4,a6) (m + &1) (x,y)) 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y)
                            (ring_mul r a1 x)) (a3:A)`;
    `poly_eval r (ec_prepsi (r,a1,a2,a3,a4,a6) (&3:int)) (x:A)`;
    `poly_eval r (ec_prepsi (r,a1,a2,a3,a4,a6) (&4:int)) (x:A)`;
    `\n:int. ec_psi_at (r,a1,a2,a3,a4,a6) n (x:A,y:A)`]
   EC_NORMEDS_HYPS) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM; POLY_EVAL] THEN
    REWRITE_TAC[ec_psi_at; LET_DEF; LET_END_DEF];
    DISCH_THEN ACCEPT_TAC]);;

let EC_PSI_AT_NET = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (x:A) (y:A).
     a1 IN ring_carrier r /\ a3 IN ring_carrier r /\
     x IN ring_carrier r /\ y IN ring_carrier r /\
     (!z. z IN ring_carrier r /\
          ring_mul r (ec_psi_at (r,a1,a2,a3,a4,a6) (&2) (x,y)) z = ring_0 r
          ==> z = ring_0 r)
     ==> !p q s t.
           ring_add r
            (ring_sub r
              (ring_mul r
                (ring_mul r (ec_psi_at (r,a1,a2,a3,a4,a6) (p + q + t) (x,y))
                            (ec_psi_at (r,a1,a2,a3,a4,a6) (p - q) (x,y)))
                (ring_mul r (ec_psi_at (r,a1,a2,a3,a4,a6) (s + t) (x,y))
                            (ec_psi_at (r,a1,a2,a3,a4,a6) s (x,y))))
              (ring_mul r
                (ring_mul r (ec_psi_at (r,a1,a2,a3,a4,a6) (p + s + t) (x,y))
                            (ec_psi_at (r,a1,a2,a3,a4,a6) (p - s) (x,y)))
                (ring_mul r (ec_psi_at (r,a1,a2,a3,a4,a6) (q + t) (x,y))
                            (ec_psi_at (r,a1,a2,a3,a4,a6) q (x,y)))))
            (ring_mul r
              (ring_mul r (ec_psi_at (r,a1,a2,a3,a4,a6) (q + s + t) (x,y))
                          (ec_psi_at (r,a1,a2,a3,a4,a6) (q - s) (x,y)))
              (ring_mul r (ec_psi_at (r,a1,a2,a3,a4,a6) (p + t) (x,y))
                          (ec_psi_at (r,a1,a2,a3,a4,a6) p (x,y)))) =
           ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_PSI_AT_EDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`r:A ring`; `\n:int. ec_psi_at (r,a1,a2,a3,a4,a6) n (x:A,y:A)`]
   EDS_NET)) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let EC_PSI_AT_ELLSEQ = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (x:A) (y:A).
     a1 IN ring_carrier r /\ a3 IN ring_carrier r /\
     x IN ring_carrier r /\ y IN ring_carrier r /\
     (!z. z IN ring_carrier r /\
          ring_mul r (ec_psi_at (r,a1,a2,a3,a4,a6) (&2) (x,y)) z = ring_0 r
          ==> z = ring_0 r)
     ==> !m n s.
           ring_mul r
            (ring_mul r (ec_psi_at (r,a1,a2,a3,a4,a6) (m + n) (x,y))
                        (ec_psi_at (r,a1,a2,a3,a4,a6) (m - n) (x,y)))
            (ring_pow r (ec_psi_at (r,a1,a2,a3,a4,a6) s (x,y)) 2) =
           ring_sub r
            (ring_mul r
              (ring_mul r (ec_psi_at (r,a1,a2,a3,a4,a6) (m + s) (x,y))
                          (ec_psi_at (r,a1,a2,a3,a4,a6) (m - s) (x,y)))
              (ring_pow r (ec_psi_at (r,a1,a2,a3,a4,a6) n (x,y)) 2))
            (ring_mul r
              (ring_mul r (ec_psi_at (r,a1,a2,a3,a4,a6) (n + s) (x,y))
                          (ec_psi_at (r,a1,a2,a3,a4,a6) (n - s) (x,y)))
              (ring_pow r (ec_psi_at (r,a1,a2,a3,a4,a6) m (x,y)) 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_PSI_AT_EDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`r:A ring`; `\n:int. ec_psi_at (r,a1,a2,a3,a4,a6) n (x:A,y:A)`]
   EDS_ELLSEQ)) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Jacobian doubling and addition (E5): the constants ec_jdbl, ec_jadd and   *)
(* their representation of ec_add (EC_JDBL_REP, EC_JADD_REP).                *)
(* ------------------------------------------------------------------------- *)

let ec_jdbl = define
 `ec_jdbl (r:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x:A,y:A,z:A) =
    let e =
      ring_add r
       (ring_add r (ring_mul r (ring_of_num r 2) y)
         (ring_mul r (ring_mul r a1 x) z))
       (ring_mul r a3 (ring_pow r z 3)) in
    let u =
      ring_sub r (ring_mul r (ring_mul r a1 y) z)
       (ring_add r
         (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x 2))
           (ring_mul r (ring_mul r (ring_mul r (ring_of_num r 2) a2) x)
             (ring_pow r z 2)))
         (ring_mul r a4 (ring_pow r z 4))) in
    let x3 =
      ring_sub r
       (ring_sub r
         (ring_sub r (ring_pow r u 2)
           (ring_mul r (ring_mul r (ring_mul r a1 u) z) e))
         (ring_mul r (ring_mul r a2 (ring_pow r z 2)) (ring_pow r e 2)))
       (ring_mul r (ring_mul r (ring_of_num r 2) x) (ring_pow r e 2)) in
    let y3 =
      ring_add r
       (ring_mul r (ring_neg r u)
         (ring_sub r x3 (ring_mul r x (ring_pow r e 2))))
       (ring_mul r y (ring_pow r e 3)) in
    let z3 = ring_mul r z e in
    x3,
    ring_sub r (ring_sub r (ring_neg r y3) (ring_mul r (ring_mul r a1 x3) z3))
     (ring_mul r a3 (ring_pow r z3 3)),z3`;;

let ec_jadd = define
 `ec_jadd (r:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x1:A,y1:A,z1:A)
         (x2:A,y2:A,z2:A) =
    let p1 =
      ring_add r
       (ring_sub r
         (ring_mul r (ring_mul r x1 (ring_pow r x2 2)) (ring_pow r z1 2))
         (ring_mul r
           (ring_mul r (ring_mul r (ring_mul r (ring_of_num r 2) y1) y2) z1)
           z2))
       (ring_mul r (ring_mul r (ring_pow r x1 2) x2) (ring_pow r z2 2)) in
    let p2 =
      ring_sub r
       (ring_mul r a1
         (ring_add r
           (ring_mul r (ring_mul r (ring_mul r x1 y2) (ring_pow r z1 2)) z2)
           (ring_mul r (ring_mul r (ring_mul r y1 x2) z1) (ring_pow r z2 2))))
       (ring_mul r
         (ring_mul r
           (ring_mul r (ring_mul r (ring_mul r (ring_of_num r 2) a2) x1) x2)
           (ring_pow r z1 2))
         (ring_pow r z2 2)) in
    let p3 =
      ring_sub r
       (ring_mul r a3
         (ring_add r (ring_mul r (ring_mul r y2 (ring_pow r z1 4)) z2)
           (ring_mul r (ring_mul r y1 z1) (ring_pow r z2 4))))
       (ring_mul r a4
         (ring_add r
           (ring_mul r (ring_mul r x2 (ring_pow r z1 4)) (ring_pow r z2 2))
           (ring_mul r (ring_mul r x1 (ring_pow r z1 2)) (ring_pow r z2 4)))) in
    let x3 =
      ring_add r (ring_sub r (ring_sub r p1 p2) p3)
       (ring_mul r
         (ring_mul r (ring_mul r (ring_of_num r 2) a6) (ring_pow r z1 4))
         (ring_pow r z2 4)) in
    let q1 =
      ring_sub r
       (ring_add r
         (ring_mul r (ring_mul r (ring_neg r y1) (ring_pow r x2 3))
           (ring_pow r z1 3))
         (ring_mul r
           (ring_mul r (ring_mul r (ring_of_num r 2) y1) (ring_pow r y2 2))
           (ring_pow r z1 3)))
       (ring_mul r
         (ring_mul r
           (ring_mul r
             (ring_mul r (ring_mul r (ring_of_num r 3) (ring_pow r x1 2)) x2)
             y2)
           (ring_pow r z1 2))
         z2) in
    let q2 =
      ring_sub r
       (ring_add r
         (ring_mul r
           (ring_mul r
             (ring_mul r (ring_mul r (ring_mul r (ring_of_num r 3) x1) y1)
               (ring_pow r x2 2))
             z1)
           (ring_pow r z2 2))
         (ring_mul r (ring_mul r (ring_pow r x1 3) y2) (ring_pow r z2 3)))
       (ring_mul r
         (ring_mul r (ring_mul r (ring_of_num r 2) (ring_pow r y1 2)) y2)
         (ring_pow r z2 3)) in
    let q3 =
      ring_sub r
       (ring_sub r
         (ring_add r
           (ring_mul r (ring_mul r x1 (ring_pow r y2 2)) (ring_pow r z1 4))
           (ring_mul r
             (ring_mul r (ring_mul r (ring_mul r y1 x2) y2) (ring_pow r z1 3))
             z2))
         (ring_mul r (ring_mul r (ring_mul r (ring_mul r x1 y1) y2) z1)
           (ring_pow r z2 3)))
       (ring_mul r (ring_mul r (ring_pow r y1 2) x2) (ring_pow r z2 4)) in
    let q4 =
      ring_sub r
       (ring_mul r (ring_mul r (ring_mul r (ring_mul r x1 y1) x2) z1)
         (ring_pow r z2 4))
       (ring_mul r
         (ring_mul r (ring_mul r (ring_mul r x1 x2) y2) (ring_pow r z1 4))
         z2) in
    let q5 =
      ring_sub r
       (ring_sub r
         (ring_add r
           (ring_mul r (ring_mul r (ring_mul r y1 x2) (ring_pow r z1 3))
             (ring_pow r z2 4))
           (ring_mul r (ring_mul r (ring_mul r x1 y1) z1) (ring_pow r z2 6)))
         (ring_mul r (ring_mul r (ring_mul r x2 y2) (ring_pow r z1 6)) z2))
       (ring_mul r (ring_mul r (ring_mul r x1 y2) (ring_pow r z1 4))
         (ring_pow r z2 3)) in
    let q6 =
      ring_sub r (ring_mul r (ring_pow r y2 2) (ring_pow r z1 6))
       (ring_mul r (ring_pow r y1 2) (ring_pow r z2 6)) in
    let q7 =
      ring_sub r
       (ring_mul r (ring_mul r y1 (ring_pow r z1 3)) (ring_pow r z2 6))
       (ring_mul r (ring_mul r y2 (ring_pow r z1 6)) (ring_pow r z2 3)) in
    let y3 =
      ring_add r
       (ring_add r
         (ring_add r
           (ring_add r (ring_add r (ring_add r q1 q2) (ring_mul r a1 q3))
             (ring_mul r (ring_mul r (ring_of_num r 2) a2) q4))
           (ring_mul r a3 q6))
         (ring_mul r a4 q5))
       (ring_mul r (ring_mul r (ring_of_num r 2) a6) q7) in
    let z3 =
      ring_sub r (ring_mul r x1 (ring_pow r z2 2))
       (ring_mul r x2 (ring_pow r z1 2)) in
    x3,
    ring_sub r (ring_sub r (ring_neg r y3) (ring_mul r (ring_mul r a1 x3) z3))
     (ring_mul r a3 (ring_pow r z3 3)),z3`;;

let JAC_CARRIER_TAC : tactic =
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC;;

let JAC_RING_TAC : tactic =
  W(fun (asl,w) ->
     let th = RING_RULE w in
     MATCH_ACCEPT_TAC th ORELSE
     (MATCH_MP_TAC th THEN JAC_CARRIER_TAC THEN NO_TAC));;

let JAC_EXPAND_TAC : tactic =
  let is_jac th = match concl th with
      Comb(Comb(Const("=",_),l),_) ->
        (match fst(strip_comb l) with
           Const(n,_) -> n = "ec_jdbl" || n = "ec_jadd"
         | _ -> false)
    | _ -> false in
  FIRST_X_ASSUM(fun th ->
    if not(is_jac th) then failwith "JAC_EXPAND_TAC" else
    MP_TAC th THEN REWRITE_TAC[ec_jdbl; ec_jadd] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)));;

let JAC_HYPS_TAC : tactic =
  let is_req th =
    is_eq(concl th) && is_vartype(type_of(lhs(concl th))) in
  REPEAT(FIRST_X_ASSUM(MP_TAC o check is_req));;

let JAC_SUBST_TAC : tactic =
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)));;

let JAC_NZ_SUB = prove
 (`!(f:A ring) a b.
     a IN ring_carrier f /\ b IN ring_carrier f /\ ~(a = b)
     ==> ~(ring_sub f a b = ring_0 f)`,
  SIMP_TAC[RING_SUB_EQ_0]);;

let JAC_NZ_VIA = prove
 (`!(a:A) b c. a = b /\ ~(b = c) ==> ~(a = c)`,
  MESON_TAC[]);;

let EC_JDBL_REP = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (x:A) (y:A) (z:A) (p:(A#A)option)
    (x3:A) (y3:A) (z3:A).
     field f /\
     a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
     a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
     ec_points(f,a1,a2,a3,a4,a6) p /\
     ((z = ring_0 f /\ p = NONE /\
       ?u. u IN ring_carrier f /\ ~(u = ring_0 f) /\
           x = ring_pow f u 2 /\ y = ring_pow f u 3) \/
      (z IN ring_carrier f /\ ~(z = ring_0 f) /\
       ?x' y'. p = SOME(x',y') /\
               x = ring_mul f (ring_pow f z 2) x' /\
               y = ring_mul f (ring_pow f z 3) y')) /\
     ec_jdbl (f,a1,a2,a3,a4,a6) (x,y,z) = (x3,y3,z3)
     ==> (z3 = ring_0 f /\ ec_add(f,a1,a2,a3,a4,a6) p p = NONE /\
          ?u. u IN ring_carrier f /\ ~(u = ring_0 f) /\
              x3 = ring_pow f u 2 /\ y3 = ring_pow f u 3) \/
         (z3 IN ring_carrier f /\ ~(z3 = ring_0 f) /\
          ?x' y'. ec_add(f,a1,a2,a3,a4,a6) p p = SOME(x',y') /\
                  x3 = ring_mul f (ring_pow f z3 2) x' /\
                  y3 = ring_mul f (ring_pow f z3 3) y')`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check (is_disj o concl)) THEN
  JAC_SUBST_TAC THEN JAC_EXPAND_TAC THENL
   [(* the point at infinity *)
    DISJ1_TAC THEN REWRITE_TAC[ec_add] THEN CONJ_TAC THENL
     [JAC_RING_TAC; ALL_TAC] THEN
    EXISTS_TAC `ring_pow f (u:A) 4` THEN
    REPEAT CONJ_TAC THENL
     [JAC_CARRIER_TAC;
      MATCH_MP_TAC FIELD_POW_NONZERO THEN ASM_REWRITE_TAC[];
      JAC_RING_TAC; JAC_RING_TAC];
    ALL_TAC] THEN
  (* an affine point *)
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    match concl th with
      Comb(Comb(Const("ec_points",_),_),_) -> true | _ -> false)) THEN
  REWRITE_TAC[ec_points; ec_curve] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `ring_add f (ring_mul f (ring_of_num f 2) (y':A))
               (ring_add f (ring_mul f a1 x') a3) = ring_0 f` THENL
   [(* two-torsion *)
    DISJ1_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_add f (ring_mul f (ring_of_num f 2) (y':A))
                   (ring_add f (ring_mul f a1 x') a3) = ring_0 f` THEN
      JAC_RING_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EC_ADD_EQ_NONE] THEN
      UNDISCH_TAC
       `ring_add f (ring_mul f (ring_of_num f 2) (y':A))
                   (ring_add f (ring_mul f a1 x') a3) = ring_0 f` THEN
      JAC_RING_TAC;
      ALL_TAC] THEN
    EXISTS_TAC
     `ring_mul f (ring_pow f z 4)
       (ring_sub f (ring_mul f a1 (y':A))
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x' 2))
           (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x'))
                       a4)))` THEN
    REPEAT CONJ_TAC THENL
     [JAC_CARRIER_TAC;
      MATCH_MP_TAC FIELD_MUL_NONZERO THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; JAC_CARRIER_TAC; JAC_CARRIER_TAC;
        MATCH_MP_TAC FIELD_POW_NONZERO THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC JAC_NZ_SUB THEN REPEAT CONJ_TAC THENL
         [JAC_CARRIER_TAC; JAC_CARRIER_TAC; ASM_MESON_TAC[]]];
      UNDISCH_TAC
       `ring_add f (ring_mul f (ring_of_num f 2) (y':A))
                   (ring_add f (ring_mul f a1 x') a3) = ring_0 f` THEN
      JAC_RING_TAC;
      UNDISCH_TAC
       `ring_add f (ring_mul f (ring_of_num f 2) (y':A))
                   (ring_add f (ring_mul f a1 x') a3) = ring_0 f` THEN
      JAC_RING_TAC];
    ALL_TAC] THEN
  (* the general doubling *)
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x':A`; `y':A`; `x':A`; `y':A`] EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[ec_curve] THEN ANTS_TAC THENL
   [UNDISCH_TAC
     `~(ring_add f (ring_mul f (ring_of_num f 2) (y':A))
                   (ring_add f (ring_mul f a1 x') a3) = ring_0 f)` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN JAC_RING_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  REWRITE_TAC[injectivity "option"; PAIR_EQ; GSYM CONJ_ASSOC] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
  REPEAT CONJ_TAC THENL
   [JAC_CARRIER_TAC;
    MATCH_MP_TAC JAC_NZ_VIA THEN
    EXISTS_TAC
     `ring_mul f (ring_pow f z 4)
       (ring_add f (ring_mul f (ring_of_num f 2) (y':A))
                   (ring_add f (ring_mul f a1 x') a3))` THEN
    CONJ_TAC THENL [JAC_RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FIELD_MUL_NONZERO THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; JAC_CARRIER_TAC; JAC_CARRIER_TAC;
      MATCH_MP_TAC FIELD_POW_NONZERO THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    JAC_HYPS_TAC THEN JAC_RING_TAC;
    JAC_HYPS_TAC THEN JAC_RING_TAC]);;

let JAC_NZ_NEG = prove
 (`!(f:A ring) a.
     a IN ring_carrier f /\ ~(a = ring_0 f)
     ==> ~(ring_neg f a = ring_0 f)`,
  SIMP_TAC[RING_NEG_EQ_0]);;

let JAC_CURVE_TAC : tactic =
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve] o
    check (fun th -> match concl th with
      Comb(Comb(Const("ec_curve",_),_),Comb(Const("SOME",_),_)) -> true
    | _ -> false)));;

let JAC_UNWIND_TAC : tactic =
  REWRITE_TAC[injectivity "option"; PAIR_EQ; GSYM CONJ_ASSOC] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM1];;

let EC_JADD_REP = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (x1:A) (y1:A) (z1:A) (x2:A) (y2:A) (z2:A)
    (p1:(A#A)option) (p2:(A#A)option) (x3:A) (y3:A) (z3:A).
     field f /\
     a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
     a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
     ec_curve(f,a1,a2,a3,a4,a6) p1 /\ ec_curve(f,a1,a2,a3,a4,a6) p2 /\
     ~(p1 = p2) /\
     ((z1 = ring_0 f /\ p1 = NONE /\
       ?u1. u1 IN ring_carrier f /\ ~(u1 = ring_0 f) /\
            x1 = ring_pow f u1 2 /\ y1 = ring_pow f u1 3) \/
      (z1 IN ring_carrier f /\ ~(z1 = ring_0 f) /\
       ?x1' y1'. p1 = SOME(x1',y1') /\
                 x1 = ring_mul f (ring_pow f z1 2) x1' /\
                 y1 = ring_mul f (ring_pow f z1 3) y1')) /\
     ((z2 = ring_0 f /\ p2 = NONE /\
       ?u2. u2 IN ring_carrier f /\ ~(u2 = ring_0 f) /\
            x2 = ring_pow f u2 2 /\ y2 = ring_pow f u2 3) \/
      (z2 IN ring_carrier f /\ ~(z2 = ring_0 f) /\
       ?x2' y2'. p2 = SOME(x2',y2') /\
                 x2 = ring_mul f (ring_pow f z2 2) x2' /\
                 y2 = ring_mul f (ring_pow f z2 3) y2')) /\
     ec_jadd (f,a1,a2,a3,a4,a6) (x1,y1,z1) (x2,y2,z2) = (x3,y3,z3)
     ==> (z3 = ring_0 f /\ ec_add(f,a1,a2,a3,a4,a6) p1 p2 = NONE /\
          ?u. u IN ring_carrier f /\ ~(u = ring_0 f) /\
              x3 = ring_pow f u 2 /\ y3 = ring_pow f u 3) \/
         (z3 IN ring_carrier f /\ ~(z3 = ring_0 f) /\
          ?x' y'. ec_add(f,a1,a2,a3,a4,a6) p1 p2 = SOME(x',y') /\
                  x3 = ring_mul f (ring_pow f z3 2) x' /\
                  y3 = ring_mul f (ring_pow f z3 3) y')`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
    check (fun th -> is_disj(concl th) && free_in `z1:A` (concl th))) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
    check (fun th -> is_disj(concl th) && free_in `z2:A` (concl th))) THEN
  JAC_SUBST_TAC THEN JAC_EXPAND_TAC THEN JAC_CURVE_TAC THENL
   [(* both at infinity *)
    ASM_SMT_TAC[];
    (* left at infinity *)
    DISJ2_TAC THEN REWRITE_TAC[ec_add] THEN JAC_UNWIND_TAC THEN
    REPEAT CONJ_TAC THENL
     [JAC_CARRIER_TAC;
      MATCH_MP_TAC JAC_NZ_VIA THEN
      EXISTS_TAC `ring_mul f (ring_pow f u1 2) (ring_pow f z2 2):A` THEN
      CONJ_TAC THENL [JAC_RING_TAC; ALL_TAC] THEN
      MATCH_MP_TAC FIELD_MUL_NONZERO THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; JAC_CARRIER_TAC; JAC_CARRIER_TAC;
        MATCH_MP_TAC FIELD_POW_NONZERO THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FIELD_POW_NONZERO THEN ASM_REWRITE_TAC[]];
      JAC_HYPS_TAC THEN JAC_RING_TAC;
      JAC_HYPS_TAC THEN JAC_RING_TAC];
    (* right at infinity *)
    DISJ2_TAC THEN REWRITE_TAC[ec_add] THEN JAC_UNWIND_TAC THEN
    REPEAT CONJ_TAC THENL
     [JAC_CARRIER_TAC;
      MATCH_MP_TAC JAC_NZ_VIA THEN
      EXISTS_TAC
       `ring_neg f (ring_mul f (ring_pow f u2 2) (ring_pow f z1 2)):A` THEN
      CONJ_TAC THENL [JAC_RING_TAC; ALL_TAC] THEN
      MATCH_MP_TAC JAC_NZ_NEG THEN CONJ_TAC THENL
       [JAC_CARRIER_TAC; ALL_TAC] THEN
      MATCH_MP_TAC FIELD_MUL_NONZERO THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; JAC_CARRIER_TAC; JAC_CARRIER_TAC;
        MATCH_MP_TAC FIELD_POW_NONZERO THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FIELD_POW_NONZERO THEN ASM_REWRITE_TAC[]];
      JAC_HYPS_TAC THEN JAC_RING_TAC;
      JAC_HYPS_TAC THEN JAC_RING_TAC];
    ALL_TAC] THEN
  (* two affine points *)
  ASM_CASES_TAC `x1':A = x2'` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x2':A`; `y1':A`; `y2':A`] EC_CURVE_SAME_X) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ec_curve] THEN
    DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    DISJ1_TAC THEN ASM_REWRITE_TAC[EC_ADD_EQ_NONE] THEN
    CONJ_TAC THENL [JAC_RING_TAC; ALL_TAC] THEN
    EXISTS_TAC
     `ring_neg f (ring_mul f (ring_pow f (ring_mul f z1 z2) 2)
       (ring_add f (ring_mul f (ring_of_num f 2) y1')
                   (ring_add f (ring_mul f a1 x2') a3))):A` THEN
    REPEAT CONJ_TAC THENL
     [JAC_CARRIER_TAC;
      MATCH_MP_TAC JAC_NZ_NEG THEN CONJ_TAC THENL
       [JAC_CARRIER_TAC; ALL_TAC] THEN
      MATCH_MP_TAC FIELD_MUL_NONZERO THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; JAC_CARRIER_TAC; JAC_CARRIER_TAC;
        MATCH_MP_TAC FIELD_POW_NONZERO THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        CONJ_TAC THENL [JAC_CARRIER_TAC; ALL_TAC] THEN
        MATCH_MP_TAC FIELD_MUL_NONZERO THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        SUBGOAL_THEN `y2':A = y1'` SUBST_ALL_TAC THENL
         [JAC_HYPS_TAC THEN JAC_RING_TAC; ASM_MESON_TAC[]]];
      JAC_HYPS_TAC THEN JAC_RING_TAC;
      JAC_HYPS_TAC THEN JAC_RING_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1':A`; `y1':A`; `x2':A`; `y2':A`] EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[ec_curve] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN JAC_UNWIND_TAC THEN
  REPEAT CONJ_TAC THENL
   [JAC_CARRIER_TAC;
    MATCH_MP_TAC JAC_NZ_VIA THEN
    EXISTS_TAC
     `ring_mul f (ring_pow f (ring_mul f z1 z2) 2) (ring_sub f x1' x2'):A` THEN
    CONJ_TAC THENL [JAC_RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FIELD_MUL_NONZERO THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; JAC_CARRIER_TAC; JAC_CARRIER_TAC;
      MATCH_MP_TAC FIELD_POW_NONZERO THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [JAC_CARRIER_TAC; ALL_TAC] THEN
      MATCH_MP_TAC FIELD_MUL_NONZERO THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC JAC_NZ_SUB THEN ASM_REWRITE_TAC[]];
    JAC_HYPS_TAC THEN JAC_RING_TAC;
    JAC_HYPS_TAC THEN JAC_RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The ladder at a non-torsion point (E6): x and eta of jP from psi,         *)
(* by induction on j (EC_NT_STEP, EC_NT_DOUBLE, EC_NT_LADDER), and           *)
(* psi_n(P) <> 0 for n <> 0 (EC_PSI_NONTORSION).                             *)
(* ------------------------------------------------------------------------- *)

let JAC_TAKEX_TAC (vs:term list) (ws:term list) : tactic =
  FIRST_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && forall (fun v -> free_in v (concl th)) vs &&
    not(exists (fun v -> free_in v (concl th)) ws)));;

let JAC_TAKE_TAC (vs:term list) : tactic = JAC_TAKEX_TAC vs [];;

(* x-step: x(n+1) psi(n+1)^2 = phi(n+1), cancelled by psi(n-1)^4.         *)
(* w0..w4 = W(n-2)..W(n+2), u2 = W(2n), e0 = W(2), eb = eta(n P).        *)
let EC_NT_XSTEP = prove
 (`!(r:A ring) w0 w1 w2 w3 w4 u2 e0 eb xp xa xb x.
     w0 IN ring_carrier r /\ w1 IN ring_carrier r /\ w2 IN ring_carrier r /\
     w3 IN ring_carrier r /\ w4 IN ring_carrier r /\ u2 IN ring_carrier r /\
     e0 IN ring_carrier r /\ eb IN ring_carrier r /\ xp IN ring_carrier r /\
     xa IN ring_carrier r /\ xb IN ring_carrier r /\ x IN ring_carrier r /\
     ring_mul r (ring_sub r xp xa) (ring_pow r (ring_sub r x xb) 2) =
     ring_neg r (ring_mul r eb e0) /\
     ring_mul r xa (ring_pow r w1 2) =
     ring_sub r (ring_mul r x (ring_pow r w1 2)) (ring_mul r w2 w0) /\
     ring_mul r xb (ring_pow r w2 2) =
     ring_sub r (ring_mul r x (ring_pow r w2 2)) (ring_mul r w3 w1) /\
     ring_mul r eb (ring_pow r w2 4) = u2 /\
     ring_add r (ring_sub r (ring_mul r u2 e0)
                            (ring_mul r (ring_mul r w4 w2) (ring_pow r w1 2)))
                (ring_mul r (ring_mul r w2 w0) (ring_pow r w3 2)) = ring_0 r
     ==> ring_mul r (ring_pow r w1 4) (ring_mul r xp (ring_pow r w3 2)) =
         ring_mul r (ring_pow r w1 4)
          (ring_sub r (ring_mul r x (ring_pow r w3 2)) (ring_mul r w4 w2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul r (ring_sub r x xb) (ring_pow r w2 2) = ring_mul r w3 (w1:A)`
  ASSUME_TAC THENL [JAC_TAKE_TAC [`xb:A`; `w3:A`] THEN JAC_RING_TAC;
                    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_sub r (ring_mul r xp (ring_pow r w1 2))
                           (ring_mul r xa (ring_pow r w1 2)))
               (ring_pow r (ring_mul r w3 w1) 2) =
    ring_neg r (ring_mul r (ring_mul r u2 e0) (ring_pow r (w1:A) 2))`
  ASSUME_TAC THENL
   [JAC_TAKE_TAC [`xp:A`; `xa:A`; `eb:A`] THEN
    JAC_TAKE_TAC [`x:A`; `xb:A`; `w3:A`; `w1:A`] THEN
    JAC_TAKE_TAC [`eb:A`; `u2:A`] THEN JAC_RING_TAC;
    ALL_TAC] THEN
  JAC_TAKE_TAC [`xp:A`; `xa:A`; `u2:A`] THEN
  JAC_TAKE_TAC [`xa:A`; `w0:A`] THEN
  JAC_TAKE_TAC [`u2:A`; `w4:A`] THEN JAC_RING_TAC);;

(* eta-step: eta((n+1)P) psi(n+1)^4 = psi(2n+2), cancelled by             *)
(* psi(n)^4 psi(n-1); w1..w4 = W(n-1)..W(n+2), u2..u4 = W(2n)..W(2n+2).   *)
let EC_NT_ESTEP = prove
 (`!(r:A ring) w1 w2 w3 w4 u2 u3 u4 e0 eb ep xp xb x.
     w1 IN ring_carrier r /\ w2 IN ring_carrier r /\ w3 IN ring_carrier r /\
     w4 IN ring_carrier r /\ u2 IN ring_carrier r /\ u3 IN ring_carrier r /\
     u4 IN ring_carrier r /\ e0 IN ring_carrier r /\ eb IN ring_carrier r /\
     ep IN ring_carrier r /\ xp IN ring_carrier r /\ xb IN ring_carrier r /\
     x IN ring_carrier r /\
     ring_mul r (ring_add r ep eb) (ring_sub r x xb) =
     ring_neg r (ring_mul r (ring_sub r e0 eb) (ring_sub r xp xb)) /\
     ring_mul r xp (ring_pow r w3 2) =
     ring_sub r (ring_mul r x (ring_pow r w3 2)) (ring_mul r w4 w2) /\
     ring_mul r xb (ring_pow r w2 2) =
     ring_sub r (ring_mul r x (ring_pow r w2 2)) (ring_mul r w3 w1) /\
     ring_mul r eb (ring_pow r w2 4) = u2 /\
     ring_add r (ring_sub r u3 (ring_mul r w4 (ring_pow r w2 3)))
                (ring_mul r (ring_pow r w3 3) w1) = ring_0 r /\
     ring_add r (ring_sub r (ring_neg r (ring_mul r (ring_mul r u4 w1) w2))
                            (ring_mul r (ring_mul r u2 w3) w4))
                (ring_mul r (ring_mul r (ring_mul r w3 e0) u3) w2) = ring_0 r
     ==> ring_mul r (ring_mul r (ring_pow r w2 4) w1)
                    (ring_mul r ep (ring_pow r w3 4)) =
         ring_mul r (ring_mul r (ring_pow r w2 4) w1) u4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `u2:A`)) THEN
  SUBGOAL_THEN
   `u3 = ring_sub r (ring_mul r w4 (ring_pow r w2 3))
                    (ring_mul r (ring_pow r w3 3) (w1:A))`
  SUBST_ALL_TAC THENL
   [JAC_TAKEX_TAC [`u3:A`; `w1:A`] [`u4:A`] THEN JAC_RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_sub r x xb) (ring_pow r w2 2) = ring_mul r w3 (w1:A)`
  ASSUME_TAC THENL [JAC_TAKE_TAC [`xb:A`; `w1:A`] THEN JAC_RING_TAC;
                    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_mul r (ring_sub r xp xb) (ring_pow r w2 2))
               (ring_pow r w3 2) =
    ring_neg r (ring_sub r (ring_mul r w4 (ring_pow r w2 3))
                           (ring_mul r (ring_pow r w3 3) (w1:A)))`
  ASSUME_TAC THENL
   [JAC_TAKE_TAC [`xp:A`; `w4:A`] THEN
    JAC_TAKE_TAC [`x:A`; `xb:A`; `w1:A`] THEN JAC_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_mul r (ring_add r ep eb) (ring_pow r w2 4))
               (ring_mul r (ring_pow r w3 4) w1) =
    ring_mul r (ring_mul r (ring_sub r e0 eb) (ring_pow r w2 4))
     (ring_mul r (ring_sub r (ring_mul r w4 (ring_pow r w2 3))
                             (ring_mul r (ring_pow r w3 3) w1)) (w3:A))`
  ASSUME_TAC THENL
   [JAC_TAKE_TAC [`ep:A`; `eb:A`] THEN
    JAC_TAKE_TAC [`x:A`; `xb:A`; `w3:A`; `w1:A`] THEN
    JAC_TAKEX_TAC [`xp:A`; `xb:A`] [`x:A`] THEN JAC_RING_TAC;
    ALL_TAC] THEN
  JAC_TAKEX_TAC [`ep:A`; `eb:A`; `w4:A`] [`x:A`] THEN
  JAC_TAKE_TAC [`u4:A`] THEN JAC_RING_TAC);;

let EC_ADD_CHORD = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (x1:A) (y1:A) (x2:A) (y2:A).
     field f /\
     a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
     a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
     ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
     ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\ ~(x1 = x2)
     ==> ?l x3 y3.
           l IN ring_carrier f /\ x3 IN ring_carrier f /\
           y3 IN ring_carrier f /\
           ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 y1 /\
           x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                           (ring_add f a2 (ring_add f x1 x2)) /\
           y3 = ring_sub f
                 (ring_neg f (ring_add f (ring_mul f (ring_add f l a1) x3)
                                         (ring_sub f y1 (ring_mul f l x1))))
                 a3 /\
           ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
           SOME(x3,y3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `l:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `l:A` THEN
  EXISTS_TAC `ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                         (ring_add f a2 (ring_add f x1 x2)):A` THEN
  EXISTS_TAC
   `ring_sub f
     (ring_neg f
       (ring_add f
         (ring_mul f (ring_add f l a1)
           (ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                       (ring_add f a2 (ring_add f x1 x2))))
         (ring_sub f y1 (ring_mul f l x1))))
     a3:A` THEN
  JAC_CURVE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN JAC_CARRIER_TAC);;

let NT_NET_TAC (ps:term list) : tactic =
  FIRST_ASSUM(MP_TAC o SPECL ps o check (fun th ->
    length(fst(strip_forall(concl th))) = 4));;

let NT_CARRIER_TAC : tactic =
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
         MATCH_ACCEPT_TAC RING_0 ORELSE MATCH_ACCEPT_TAC RING_1 ORELSE
         MATCH_ACCEPT_TAC RING_OF_NUM ORELSE MATCH_MP_TAC RING_NEG ORELSE
         MATCH_MP_TAC RING_POW ORELSE
         ((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_SUB ORELSE
           MATCH_MP_TAC RING_MUL) THEN CONJ_TAC));;

let NT_RING_TAC : tactic =
  W(fun (asl,w) ->
     let th = RING_RULE w in
     MATCH_ACCEPT_TAC th ORELSE
     (MATCH_MP_TAC th THEN NT_CARRIER_TAC THEN NO_TAC));;

let NT_DEF_TAC (v:term) : tactic =
  FIRST_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = v));;

let NT_REWR_TAC (p:term->bool) : tactic =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && p(lhs(concl th)) then REWRITE_TAC[th]
    else failwith "NT_REWR_TAC");;

let NT_CURVES_TAC : tactic =
  ASSUM_LIST(fun ths -> MAP_EVERY (STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve])
   (filter (fun th -> match concl th with
      Comb(Comb(Const("ec_curve",_),_),Comb(Const("SOME",_),_)) -> true
    | _ -> false) ths));;

let NT_NZ_TAC : tactic =
  REPEAT((MATCH_MP_TAC FIELD_MUL_NONZERO ORELSE
          MATCH_MP_TAC FIELD_POW_NONZERO ORELSE
          MATCH_MP_TAC JAC_NZ_SUB) THEN REPEAT CONJ_TAC) THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY(NT_CARRIER_TAC THEN NO_TAC);;

let NT_CANCEL_TAC (c:term) : tactic =
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; c] THEN
  REPEAT CONJ_TAC THEN
  FIRST [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN NO_TAC;
         NT_CARRIER_TAC THEN NO_TAC;
         FIRST_ASSUM ACCEPT_TAC;
         NT_NZ_TAC THEN NO_TAC];;

let NT_KNET_TAC (ps:term list) : tactic =
  NT_NET_TAC ps THEN NT_DEF_TAC `(W:int->A)(&1)` THEN
  NT_DEF_TAC `(W:int->A)(-- &1)` THEN
  CONV_TAC(EDS_ARG_CONV `W:int->A`) THEN NT_RING_TAC;;

let EC_NT_STEP = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 (x:A) (y:A) (W:int->A) (j:num)
    (xa:A) (ya:A) (xb:A) (yb:A).
     field k /\
     a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
     a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
     ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
     ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
     (!n. ~(n = 0)
          ==> ~(group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) n =
                NONE)) /\
     (!n. W n IN ring_carrier k) /\ W(&1) = ring_1 k /\
     W(-- &1) = ring_neg k (ring_1 k) /\
     W(&2) = ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                                    (ring_mul k a1 x)) a3 /\
     (!p q s t.
        ring_add k
         (ring_sub k
           (ring_mul k (ring_mul k (W(p + q + t)) (W(p - q)))
                       (ring_mul k (W(s + t)) (W s)))
           (ring_mul k (ring_mul k (W(p + s + t)) (W(p - s)))
                       (ring_mul k (W(q + t)) (W q))))
         (ring_mul k (ring_mul k (W(q + s + t)) (W(q - s)))
                     (ring_mul k (W(p + t)) (W p))) =
        ring_0 k) /\
     ~(j = 0) /\
     group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) j = SOME(xa,ya) /\
     group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) (j + 1) =
     SOME(xb,yb) /\
     ~(W(&j) = ring_0 k) /\ ~(W(&j + &1) = ring_0 k) /\
     ring_mul k xa (ring_pow k (W(&j)) 2) =
     ring_sub k (ring_mul k x (ring_pow k (W(&j)) 2))
                (ring_mul k (W(&j + &1)) (W(&j - &1))) /\
     ring_mul k xb (ring_pow k (W(&j + &1)) 2) =
     ring_sub k (ring_mul k x (ring_pow k (W(&j + &1)) 2))
                (ring_mul k (W(&j + &2)) (W(&j))) /\
     ring_mul k
      (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) yb)
                              (ring_mul k a1 xb)) a3)
      (ring_pow k (W(&j + &1)) 4) = W(&2 * &j + &2)
     ==> ~(W(&j + &2) = ring_0 k) /\
         ?x' y'.
           group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) (j + 2) =
           SOME(x',y') /\
           ring_mul k x' (ring_pow k (W(&j + &2)) 2) =
           ring_sub k (ring_mul k x (ring_pow k (W(&j + &2)) 2))
                      (ring_mul k (W(&j + &3)) (W(&j + &1))) /\
           ring_mul k
            (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y')
                                    (ring_mul k a1 x')) a3)
            (ring_pow k (W(&j + &2)) 4) = W(&2 * &j + &4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(k:A ring,a1,a2,a3,a4,a6)) =
    ec_curve(k,a1,a2,a3,a4,a6) /\
    group_inv(ec_group(k,a1,a2,a3,a4,a6)) = ec_neg(k,a1,a2,a3,a4,a6) /\
    group_mul(ec_group(k,a1,a2,a3,a4,a6)) = ec_add(k,a1,a2,a3,a4,a6)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC EC_GROUP_NONSINGULAR THEN ASM_REWRITE_TAC[ec_nonsingular];
      ASM_SIMP_TAC[EC_GROUP]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `SOME(x:A,y:A)`;
                 `(j:num) + 1`; `1:num`] GROUP_POW_ADD) THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `SOME(x:A,y:A)`;
                 `(j:num) + 1`; `1:num`] GROUP_POW_SUB) THEN
  ASM_SIMP_TAC[GROUP_POW_1; IN; ADD_SUB; group_div;
               ARITH_RULE `1 <= (j:num) + 1 /\ (j + 1) + 1 = j + 2`] THEN
  REWRITE_TAC[ec_neg] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `SOME(x:A,y:A)`;
                 `(j:num) + 1`]
         GROUP_POW) THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `SOME(x:A,y:A)`; `j:num`]
         GROUP_POW) THEN
  ASM_REWRITE_TAC[IN] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(xb:A = x)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`; `yb:A`] EC_CURVE_SAME_X) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN
       `ec_add(k:A ring,a1,a2,a3,a4,a6) (SOME(x,y))
          (SOME(x,ring_neg k (ring_add k y (ring_add k (ring_mul k a1 x)
                                                       a3)))) = NONE`
      ASSUME_TAC THENL
       [REWRITE_TAC[EC_ADD_EQ_NONE] THEN NT_CURVES_TAC THEN NT_RING_TAC;
        ASM_SMT_TAC[distinctness "option"]];
      SUBGOAL_THEN
       `ec_add(k:A ring,a1,a2,a3,a4,a6) (SOME(x,yb)) (SOME(x,y)) = NONE`
      ASSUME_TAC THENL
       [REWRITE_TAC[EC_ADD_EQ_NONE] THEN NT_CURVES_TAC THEN
        UNDISCH_TAC
         `ring_add k y (ring_add k yb (ring_add k (ring_mul k a1 x) a3)) =
          ring_0 (k:A ring)` THEN NT_RING_TAC;
        FIRST_X_ASSUM(MP_TAC o SPEC `(j:num) + 2`) THEN
        ASM_REWRITE_TAC[ARITH_RULE `~((j:num) + 2 = 0)`]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `xb:A`; `yb:A`; `x:A`; `y:A`] EC_ADD_CHORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (X_CHOOSE_THEN `xp:A`
   (X_CHOOSE_THEN `yp:A` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `xb:A`; `yb:A`; `x:A`;
                 `ring_neg k (ring_add k y
                    (ring_add k (ring_mul k a1 x) a3)):A`]
         EC_ADD_CHORD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(x:A,y:A)`] EC_CURVE_NEG) THEN
    ASM_REWRITE_TAC[ec_neg];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l':A` (X_CHOOSE_THEN `xm:A`
   (X_CHOOSE_THEN `ym:A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `xm:A = xa /\ ym:A = ya` (CONJUNCTS_THEN SUBST_ALL_TAC)
  THENL [ASM_SMT_TAC[injectivity "option"; PAIR_EQ]; ALL_TAC] THEN
  NT_CURVES_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_sub k xp xa) (ring_pow k (ring_sub k x xb) 2) =
    ring_neg k (ring_mul k
     (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) yb)
                             (ring_mul k a1 xb)) a3) ((W:int->A)(&2)))`
  ASSUME_TAC THENL
   [JAC_TAKE_TAC [`l:A`; `y:A`] THEN JAC_TAKE_TAC [`l':A`; `y:A`] THEN
    NT_DEF_TAC `xp:A` THEN NT_DEF_TAC `xa:A` THEN
    NT_DEF_TAC `(W:int->A)(&2)` THEN NT_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k
     (ring_add k
       (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) yp)
                               (ring_mul k a1 xp)) a3)
       (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) yb)
                               (ring_mul k a1 xb)) a3))
     (ring_sub k x xb) =
    ring_neg k
     (ring_mul k
       (ring_sub k ((W:int->A)(&2))
         (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) yb)
                                 (ring_mul k a1 xb)) a3))
       (ring_sub k xp xb))`
  ASSUME_TAC THENL
   [JAC_TAKE_TAC [`l:A`; `y:A`] THEN NT_DEF_TAC `xp:A` THEN
    NT_DEF_TAC `yp:A` THEN NT_DEF_TAC `(W:int->A)(&2)` THEN NT_RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(W:int->A)(&j - &1)`; `(W:int->A)(&j)`;
    `(W:int->A)(&j + &1)`; `(W:int->A)(&j + &2)`; `(W:int->A)(&j + &3)`;
    `(W:int->A)(&2 * &j + &2)`; `(W:int->A)(&2)`;
    `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) yb)
                            (ring_mul k a1 xb)) a3:A`;
    `xp:A`; `xa:A`; `xb:A`; `x:A`] EC_NT_XSTEP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(NT_CARRIER_TAC THEN NO_TAC) THEN
    NT_KNET_TAC [`(&j + &2):int`; `(&j):int`; `&1:int`; `&0:int`];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k xp (ring_pow k ((W:int->A)(&j + &2)) 2) =
    ring_sub k (ring_mul k x (ring_pow k ((W:int->A)(&j + &2)) 2))
               (ring_mul k ((W:int->A)(&j + &3)) ((W:int->A)(&j + &1)))`
  ASSUME_TAC THENL [NT_CANCEL_TAC `ring_pow k ((W:int->A)(&j)) 4`;
                    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(W:int->A)(&j)`; `(W:int->A)(&j + &1)`;
    `(W:int->A)(&j + &2)`; `(W:int->A)(&j + &3)`;
    `(W:int->A)(&2 * &j + &2)`; `(W:int->A)(&2 * &j + &3)`;
    `(W:int->A)(&2 * &j + &4)`; `(W:int->A)(&2)`;
    `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) yb)
                            (ring_mul k a1 xb)) a3:A`;
    `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) yp)
                            (ring_mul k a1 xp)) a3:A`;
    `xp:A`; `xb:A`; `x:A`] EC_NT_ESTEP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(NT_CARRIER_TAC THEN NO_TAC) THEN
    W(fun (_,w) ->
      if free_in `(W:int->A)(&2 * &j + &4)` w
      then NT_KNET_TAC [`(&j + &1):int`; `&1:int`; `-- &1:int`;
                        `(&j + &2):int`]
      else NT_KNET_TAC [`(&j + &2):int`; `(&j + &1):int`; `&1:int`;
                        `&0:int`]);
    DISCH_TAC] THEN
  NT_REWR_TAC (fun t -> rand t = `(j:num) + 2`) THEN
  NT_REWR_TAC (fun t -> t = `ec_add(k,a1,a2,a3,a4,a6) (SOME(xb,yb))
                                   (SOME(x:A,y:A))`) THEN
  JAC_UNWIND_TAC THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_sub k x xb:A`;
                   `ring_pow k ((W:int->A)(&j + &1)) 2`] FIELD_MUL_NONZERO) THEN
    REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; NT_CARRIER_TAC; NT_CARRIER_TAC;
      MATCH_MP_TAC JAC_NZ_SUB THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC FIELD_POW_NONZERO THEN ASM_REWRITE_TAC[] THEN NT_CARRIER_TAC;
      JAC_TAKE_TAC [`xb:A`; `x:A`; `(W:int->A)(&j)`] THEN
      UNDISCH_TAC `(W:int->A)(&j + &2) = ring_0 k` THEN NT_RING_TAC];
    FIRST_ASSUM ACCEPT_TAC;
    NT_CANCEL_TAC
     `ring_mul k (ring_pow k ((W:int->A)(&j + &1)) 4) ((W:int->A)(&j))`]);;

let EC_NT_DOUBLE = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 (x:A) (y:A).
     field k /\
     a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
     a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
     ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
     ~(ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                              (ring_mul k a1 x)) a3 = ring_0 k)
     ==> ?x' y'.
           ec_add(k,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y)) = SOME(x',y') /\
           x' IN ring_carrier k /\ y' IN ring_carrier k /\
           ring_mul k x'
            (ring_pow k (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                                                (ring_mul k a1 x)) a3) 2) =
           ring_sub k
            (ring_mul k x
              (ring_pow k (ring_add k (ring_add k (ring_mul k
                                                     (ring_of_num k 2) y)
                                                  (ring_mul k a1 x)) a3) 2))
            (poly_eval k (ec_prepsi (k,a1,a2,a3,a4,a6) (&3)) x) /\
           ring_mul k
            (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y')
                                    (ring_mul k a1 x')) a3)
            (ring_pow k (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                                                (ring_mul k a1 x)) a3) 3) =
           poly_eval k (ec_prepsi (k,a1,a2,a3,a4,a6) (&4)) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NT_CURVES_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `x:A`; `y:A`] EC_ADD_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `~(ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                               (ring_mul k a1 x)) a3 = ring_0 (k:A ring))` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN NT_RING_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN
  NT_REWR_TAC (fun t -> t = `ec_add(k,a1,a2,a3,a4,a6) (SOME(x,y))
                                   (SOME(x:A,y:A))`) THEN
  JAC_UNWIND_TAC THEN CONJ_TAC THENL [NT_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [NT_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`]
         EC_PREPSI_EVAL_3) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`]
         EC_PREPSI_EVAL_4) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8] THEN
  CONJ_TAC THEN JAC_TAKEX_TAC [`l:A`] [`a6:A`] THEN
  JAC_TAKEX_TAC [`a6:A`; `y:A`] [`l:A`] THEN NT_RING_TAC);;

let NT2_CARRIER_TAC : tactic =
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE MATCH_ACCEPT_TAC POLY_EVAL ORELSE
         MATCH_ACCEPT_TAC RING_0 ORELSE MATCH_ACCEPT_TAC RING_1 ORELSE
         MATCH_ACCEPT_TAC RING_OF_NUM ORELSE MATCH_MP_TAC RING_NEG ORELSE
         MATCH_MP_TAC RING_POW ORELSE
         ((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_SUB ORELSE
           MATCH_MP_TAC RING_MUL) THEN CONJ_TAC));;

let NT2_RING_TAC : tactic =
  W(fun (asl,w) ->
     let th = RING_RULE w in
     MATCH_ACCEPT_TAC th ORELSE
     (MATCH_MP_TAC th THEN NT2_CARRIER_TAC THEN NO_TAC));;

let NT_JARG_CONV (j:term) : conv =
  ONCE_DEPTH_CONV(fun tm ->
    if is_comb tm && rator tm = `W:int->A` && free_in j (rand tm)
    then RAND_CONV INT_POLY_CONV tm else failwith "NT_JARG_CONV");;

let EC_NT_ETA0 = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 (x:A) (y:A).
     field k /\
     a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
     a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
     ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
     ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
     ~(group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) 2 = NONE)
     ==> ~(ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                                  (ring_mul k a1 x)) a3 = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(k:A ring,a1,a2,a3,a4,a6)) =
    ec_curve(k,a1,a2,a3,a4,a6) /\
    group_mul(ec_group(k,a1,a2,a3,a4,a6)) = ec_add(k,a1,a2,a3,a4,a6)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC EC_GROUP_NONSINGULAR THEN ASM_REWRITE_TAC[ec_nonsingular];
      ASM_SIMP_TAC[EC_GROUP]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~(group_pow (ec_group(k:A ring,a1,a2,a3,a4,a6)) (SOME(x,y)) 2 = NONE)` THEN
  ASM_SIMP_TAC[GROUP_POW_2; IN; EC_ADD_EQ_NONE] THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN NT_CURVES_TAC THEN NT2_RING_TAC);;

let EC_NT_LADDER = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 (x:A) (y:A) (W:int->A).
     field k /\
     a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
     a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
     ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
     ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
     (!n. ~(n = 0)
          ==> ~(group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) n =
                NONE)) /\
     (!n. W n IN ring_carrier k) /\ W(&0) = ring_0 k /\ W(&1) = ring_1 k /\
     W(-- &1) = ring_neg k (ring_1 k) /\
     W(&2) = ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                                    (ring_mul k a1 x)) a3 /\
     W(&3) = poly_eval k (ec_prepsi (k,a1,a2,a3,a4,a6) (&3)) x /\
     W(&4) = ring_mul k (poly_eval k (ec_prepsi (k,a1,a2,a3,a4,a6) (&4)) x)
              (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                                      (ring_mul k a1 x)) a3) /\
     (!p q s t.
        ring_add k
         (ring_sub k
           (ring_mul k (ring_mul k (W(p + q + t)) (W(p - q)))
                       (ring_mul k (W(s + t)) (W s)))
           (ring_mul k (ring_mul k (W(p + s + t)) (W(p - s)))
                       (ring_mul k (W(q + t)) (W q))))
         (ring_mul k (ring_mul k (W(q + s + t)) (W(q - s)))
                     (ring_mul k (W(p + t)) (W p))) =
        ring_0 k)
     ==> !n. ~(n = 0)
             ==> ~(W(&n) = ring_0 k) /\
                 ?x' y'.
                   group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) n =
                   SOME(x',y') /\
                   ring_mul k x' (ring_pow k (W(&n)) 2) =
                   ring_sub k (ring_mul k x (ring_pow k (W(&n)) 2))
                              (ring_mul k (W(&n + &1)) (W(&n - &1))) /\
                   ring_mul k
                    (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y')
                                            (ring_mul k a1 x')) a3)
                    (ring_pow k (W(&n)) 4) = W(&2 * &n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NT_CURVES_TAC THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(k:A ring,a1,a2,a3,a4,a6)) =
    ec_curve(k,a1,a2,a3,a4,a6) /\
    group_mul(ec_group(k,a1,a2,a3,a4,a6)) = ec_add(k,a1,a2,a3,a4,a6)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC EC_GROUP_NONSINGULAR THEN ASM_REWRITE_TAC[ec_nonsingular];
      ASM_SIMP_TAC[EC_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(group_pow (ec_group(k:A ring,a1,a2,a3,a4,a6)) (SOME(x,y)) 2 = NONE)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `2:num`) THEN REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_NT_ETA0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j:num.
      (~((W:int->A)(&j + &1) = ring_0 k) /\
       ?x' y'.
         group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) (j + 1) =
         SOME(x',y') /\
         ring_mul k x' (ring_pow k (W(&j + &1)) 2) =
         ring_sub k (ring_mul k x (ring_pow k (W(&j + &1)) 2))
                    (ring_mul k (W(&j + &2)) (W(&j))) /\
         ring_mul k
          (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y')
                                  (ring_mul k a1 x')) a3)
          (ring_pow k (W(&j + &1)) 4) = W(&2 * &j + &2)) /\
      (~(W(&j + &2) = ring_0 k) /\
       ?x' y'.
         group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) (j + 2) =
         SOME(x',y') /\
         ring_mul k x' (ring_pow k (W(&j + &2)) 2) =
         ring_sub k (ring_mul k x (ring_pow k (W(&j + &2)) 2))
                    (ring_mul k (W(&j + &3)) (W(&j + &1))) /\
         ring_mul k
          (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y')
                                  (ring_mul k a1 x')) a3)
          (ring_pow k (W(&j + &2)) 4) = W(&2 * &j + &4))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [CONV_TAC(EDS_ARG_CONV `W:int->A`) THEN REWRITE_TAC[ADD_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [CONJ_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_POW_1; IN];
                        CONJ_TAC THEN NT2_RING_TAC];
        MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                       `x:A`; `y:A`] EC_NT_DOUBLE) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A`
          STRIP_ASSUME_TAC)) THEN
        MAP_EVERY EXISTS_TAC [`x2:A`; `y2:A`] THEN
        ASM_SIMP_TAC[GROUP_POW_2; IN; RING_MUL_RID; POLY_EVAL] THEN
        JAC_TAKEX_TAC [`y2:A`] [`SOME(x2:A,y2:A)`] THEN NT2_RING_TAC];
      REWRITE_TAC[ADD1; GSYM INT_OF_NUM_ADD;
                  ARITH_RULE `((j:num) + 1) + 1 = j + 2 /\
                              ((j:num) + 1) + 2 = j + 3`] THEN
      CONV_TAC(NT_JARG_CONV `j:num`) THEN
      FIRST_X_ASSUM(fun ih ->
        let ih' = CONV_RULE (NT_JARG_CONV `j:num`) ih in
        CONJ_TAC THENL [ACCEPT_TAC(CONJUNCT2 ih'); MP_TAC ih']) THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `xa:A` (X_CHOOSE_THEN `ya:A` STRIP_ASSUME_TAC)))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `xb:A` (X_CHOOSE_THEN `yb:A` STRIP_ASSUME_TAC)))) THEN
      MP_TAC(CONV_RULE (NT_JARG_CONV `j:num`)
       (REWRITE_RULE[GSYM INT_OF_NUM_ADD;
                     ARITH_RULE `((j:num) + 1) + 1 = j + 2 /\
                                 ((j:num) + 1) + 2 = j + 3`]
        (ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `W:int->A`; `(j:num) + 1`;
                 `xa:A`; `ya:A`; `xb:A`; `yb:A`] EC_NT_STEP))) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[ARITH_RULE `~((j:num) + 1 = 0)`];
        DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o SPEC `j:num`) THEN
  REWRITE_TAC[ADD1; GSYM INT_OF_NUM_ADD] THEN
  CONV_TAC(NT_JARG_CONV `j:num`) THEN REWRITE_TAC[]);;

let EC_PSI_NONTORSION = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 (x:A) (y:A).
     field k /\
     a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
     a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
     ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
     ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
     (!n. ~(n = 0)
          ==> ~(group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) n =
                NONE))
     ==> !n. ~(n = 0)
             ==> ~(ec_psi_at (k,a1,a2,a3,a4,a6) (&n) (x,y) = ring_0 k) /\
                 ?x' y'.
                   group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) n =
                   SOME(x',y') /\
                   ring_mul k x'
                    (ring_pow k (ec_psi_at (k,a1,a2,a3,a4,a6) (&n) (x,y)) 2) =
                   ec_phi_at (k,a1,a2,a3,a4,a6) (&n) (x,y) /\
                   ring_mul k
                    (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y')
                                            (ring_mul k a1 x')) a3)
                    (ring_pow k (ec_psi_at (k,a1,a2,a3,a4,a6) (&n) (x,y)) 4) =
                   ec_psi_at (k,a1,a2,a3,a4,a6) (&2 * &n) (x,y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NT_CURVES_TAC THEN
  REWRITE_TAC[ec_phi_at] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_PSI_AT_EDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `2:num`) THEN REWRITE_TAC[ARITH_EQ] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_NT_ETA0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                           (ring_mul k a1 x)) a3 IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [NT2_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`;
                 `\n. ec_psi_at (k:A ring,a1,a2,a3,a4,a6) n (x:A,y:A)`]
         EC_NT_LADDER) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[EC_PSI_AT_PREPSI] THEN
    REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_RID; POLY_EVAL];
    ASM_SIMP_TAC[EC_PSI_AT_PREPSI] THEN
    REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    MATCH_MP_TAC EC_PSI_AT_NET THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                                (ring_mul k a1 x)) a3:A`; `z:A`]
           INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]]);;

(* ------------------------------------------------------------------------- *)
(* Ring homomorphisms; the Jacobian ladder at a non-torsion point            *)
(* (EC_NT_JLADDER), its transfer (EC_JLADDER_TRANSFER) and the ladder at     *)
(* every affine point (EC_JLADDER, EC_JLADDER_REP) (E7).                     *)
(* ------------------------------------------------------------------------- *)

let EC_HOM_ATOMS_TAC : tactic =
  REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("ring_homomorphism",_),Comb(Comb(_,r),_)),_) ->
        EXISTS_TAC r THEN ASM_REWRITE_TAC[]
    | _ -> failwith "EC_HOM_ATOMS_TAC");;

let EC_PSI_AT_HOM = prove
 (`!(r:A ring) (s:B ring) (h:A->B) a1 a2 a3 a4 a6 (x:A) (y:A) (n:int).
     ring_homomorphism(r,s) h /\
     a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
     a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
     x IN ring_carrier r /\ y IN ring_carrier r
     ==> h(ec_psi_at (r,a1,a2,a3,a4,a6) n (x,y)) =
         ec_psi_at (s,h a1,h a2,h a3,h a4,h a6) n (h x,h y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier s /\ h a2 IN ring_carrier s /\
    h a3 IN ring_carrier s /\ h a4 IN ring_carrier s /\
    h a6 IN ring_carrier s /\ h x IN ring_carrier s /\ h y IN ring_carrier s`
  STRIP_ASSUME_TAC THENL [EC_HOM_ATOMS_TAC; ALL_TAC] THEN
  REWRITE_TAC[ec_psi_at] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`]
         EC_PREPSI_EVAL_3) THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`]
         EC_PREPSI_EVAL_4) THEN
  MP_TAC(ISPECL [`s:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `(h:A->B) x`]
         EC_PREPSI_EVAL_3) THEN
  MP_TAC(ISPECL [`s:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `(h:A->B) x`]
         EC_PREPSI_EVAL_4) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8] THEN
  COND_CASES_TAC THEN RING_SUBTERMS_CARRIER_TAC THEN
  FIRST_ASSUM(fun hth ->
    let ths = map (fun th -> BETA_RULE(MATCH_MP th hth))
     [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
      RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
      RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_RING_OF_NUM;
      RING_HOMOMORPHISM_RING_OF_INT;
      REWRITE_RULE[IMP_CONJ] EC_PREEDS_HOMOMORPHISM] in
    ASM_SIMP_TAC(RING_0 :: RING_1 :: RING_OF_NUM :: RING_OF_INT ::
                 RING_MUL :: EC_PREEDS_IN_CARRIER :: ths)));;

let EC_PHI_AT_HOM = prove
 (`!(r:A ring) (s:B ring) (h:A->B) a1 a2 a3 a4 a6 (x:A) (y:A) (n:int).
     ring_homomorphism(r,s) h /\
     a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
     a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
     x IN ring_carrier r /\ y IN ring_carrier r
     ==> h(ec_phi_at (r,a1,a2,a3,a4,a6) n (x,y)) =
         ec_phi_at (s,h a1,h a2,h a3,h a4,h a6) n (h x,h y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_phi_at] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `x:A`; `y:A`; `n:int`] EC_PSI_AT_HOM) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `x:A`; `y:A`; `n + &1:int`] EC_PSI_AT_HOM) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `x:A`; `y:A`; `n - &1:int`] EC_PSI_AT_HOM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_PSI_AT_EDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

let EC_JDBL_HOM = prove
 (`!(r:A ring) (s:B ring) (h:A->B) a1 a2 a3 a4 a6 (x:A) (y:A) (z:A)
    (x3:A) (y3:A) (z3:A).
     ring_homomorphism(r,s) h /\
     a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
     a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
     x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
     ec_jdbl (r,a1,a2,a3,a4,a6) (x,y,z) = (x3,y3,z3)
     ==> x3 IN ring_carrier r /\ y3 IN ring_carrier r /\
         z3 IN ring_carrier r /\
         ec_jdbl (s,h a1,h a2,h a3,h a4,h a6) (h x,h y,h z) =
         (h x3,h y3,h z3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_jdbl] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && mem (rhs(concl th)) [`x3:A`; `y3:A`; `z3:A`]))) THEN
  REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THEN
  CONV_TAC SYM_CONV THEN FIRST_ASSUM(fun th ->
    RING_HOMOMORPHISM_IMAGE_TAC th []));;

let EC_JADD_HOM = prove
 (`!(r:A ring) (s:B ring) (h:A->B) a1 a2 a3 a4 a6 (x1:A) (y1:A) (z1:A)
    (x2:A) (y2:A) (z2:A) (x3:A) (y3:A) (z3:A).
     ring_homomorphism(r,s) h /\
     a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
     a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
     x1 IN ring_carrier r /\ y1 IN ring_carrier r /\ z1 IN ring_carrier r /\
     x2 IN ring_carrier r /\ y2 IN ring_carrier r /\ z2 IN ring_carrier r /\
     ec_jadd (r,a1,a2,a3,a4,a6) (x1,y1,z1) (x2,y2,z2) = (x3,y3,z3)
     ==> x3 IN ring_carrier r /\ y3 IN ring_carrier r /\
         z3 IN ring_carrier r /\
         ec_jadd (s,h a1,h a2,h a3,h a4,h a6) (h x1,h y1,h z1)
                 (h x2,h y2,h z2) =
         (h x3,h y3,h z3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_jadd] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && mem (rhs(concl th)) [`x3:A`; `y3:A`; `z3:A`]))) THEN
  REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THEN
  CONV_TAC SYM_CONV THEN FIRST_ASSUM(fun th ->
    RING_HOMOMORPHISM_IMAGE_TAC th []));;

let EC_JDBL_Z = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (x:A) (y:A) (z:A) (x3:A) (y3:A) (z3:A).
     ec_jdbl (r,a1,a2,a3,a4,a6) (x,y,z) = (x3,y3,z3)
     ==> z3 = ring_mul r z
               (ring_add r
                 (ring_add r (ring_mul r (ring_of_num r 2) y)
                             (ring_mul r (ring_mul r a1 x) z))
                 (ring_mul r a3 (ring_pow r z 3)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_jdbl] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  SMT_TAC[]);;

let EC_JADD_Z = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (x1:A) (y1:A) (z1:A) (x2:A) (y2:A) (z2:A)
    (x3:A) (y3:A) (z3:A).
     ec_jadd (r,a1,a2,a3,a4,a6) (x1,y1,z1) (x2,y2,z2) = (x3,y3,z3)
     ==> z3 = ring_sub r (ring_mul r x1 (ring_pow r z2 2))
                         (ring_mul r x2 (ring_pow r z1 2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_jadd] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  SMT_TAC[]);;

let EC_PSIARG_CONV : conv =
  ONCE_DEPTH_CONV(fun tm ->
    match tm with
      Comb(Comb(Comb(Const("ec_psi_at",_),_),_),_) ->
        RATOR_CONV(RAND_CONV INT_POLY_CONV) tm
    | _ -> failwith "EC_PSIARG_CONV");;

let NT3_GROUP_TAC : tactic =
  SUBGOAL_THEN
   `group_carrier(ec_group(k:A ring,a1,a2,a3,a4,a6)) =
    ec_curve(k,a1,a2,a3,a4,a6)` ASSUME_TAC THENL
   [MATCH_MP_TAC EC_GROUP_NONSINGULAR THEN ASM_REWRITE_TAC[ec_nonsingular];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_points(k:A ring,a1,a2,a3,a4,a6) = ec_curve(k,a1,a2,a3,a4,a6) /\
    group_id(ec_group(k,a1,a2,a3,a4,a6)) = NONE /\
    group_mul(ec_group(k,a1,a2,a3,a4,a6)) = ec_add(k,a1,a2,a3,a4,a6)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
           EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC];;

let EC_JDBL_AFF = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (x:A) (y:A) (z:A) (x3:A) (y3:A) (z3:A)
    (x1:A) (y1:A) (x2:A) (y2:A).
     ec_jdbl (f,a1,a2,a3,a4,a6) (x,y,z) = (x3,y3,z3) /\
     field f /\
     a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
     a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
     ec_points(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
     z IN ring_carrier f /\ ~(z = ring_0 f) /\
     ring_mul f x1 (ring_pow f z 2) = x /\
     ring_mul f y1 (ring_pow f z 3) = y /\
     ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x1,y1)) = SOME(x2,y2) /\
     x2 IN ring_carrier f /\ y2 IN ring_carrier f /\ ~(z3 = ring_0 f)
     ==> ring_mul f x2 (ring_pow f z3 2) = x3 /\
         ring_mul f y2 (ring_pow f z3 3) = y3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x1:A) IN ring_carrier f /\ (y1:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_points(f:A ring,a1,a2,a3,a4,a6) (SOME(x1,y1))` THEN
    SIMP_TAC[ec_points; ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `z:A`; `SOME(x1:A,y1:A)`;
                 `x3:A`; `y3:A`; `z3:A`] EC_JDBL_REP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN TRY DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`x1:A`; `y1:A`] THEN
    MAP_EVERY EXPAND_TAC ["x"; "y"] THEN REWRITE_TAC[] THEN
    CONJ_TAC THEN NT2_RING_TAC;
    ASM_REWRITE_TAC[distinctness "option"; injectivity "option"; PAIR_EQ;
                    GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN NT2_RING_TAC]);;

let EC_JADD_AFF = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (x1:A) (y1:A) (z1:A) (x2:A) (y2:A) (z2:A)
    (x3:A) (y3:A) (z3:A) (u1:A) (v1:A) (u2:A) (v2:A) (u3:A) (v3:A).
     ec_jadd (f,a1,a2,a3,a4,a6) (x1,y1,z1) (x2,y2,z2) = (x3,y3,z3) /\
     field f /\
     a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
     a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
     ec_curve(f,a1,a2,a3,a4,a6) (SOME(u1,v1)) /\
     ec_curve(f,a1,a2,a3,a4,a6) (SOME(u2,v2)) /\
     ~(SOME(u1,v1) = SOME(u2,v2)) /\
     z1 IN ring_carrier f /\ ~(z1 = ring_0 f) /\
     ring_mul f u1 (ring_pow f z1 2) = x1 /\
     ring_mul f v1 (ring_pow f z1 3) = y1 /\
     z2 IN ring_carrier f /\ ~(z2 = ring_0 f) /\
     ring_mul f u2 (ring_pow f z2 2) = x2 /\
     ring_mul f v2 (ring_pow f z2 3) = y2 /\
     ec_add(f,a1,a2,a3,a4,a6) (SOME(u1,v1)) (SOME(u2,v2)) = SOME(u3,v3) /\
     u3 IN ring_carrier f /\ v3 IN ring_carrier f /\ ~(z3 = ring_0 f)
     ==> ring_mul f u3 (ring_pow f z3 2) = x3 /\
         ring_mul f v3 (ring_pow f z3 3) = y3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NT_CURVES_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `z1:A`; `x2:A`; `y2:A`; `z2:A`;
                 `SOME(u1:A,v1:A)`; `SOME(u2:A,v2:A)`;
                 `x3:A`; `y3:A`; `z3:A`] EC_JADD_REP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN TRY DISJ2_TAC THEN
    ASM_REWRITE_TAC[] THENL
     [MAP_EVERY EXISTS_TAC [`u1:A`; `v1:A`] THEN
      MAP_EVERY EXPAND_TAC ["x1"; "y1"];
      MAP_EVERY EXISTS_TAC [`u2:A`; `v2:A`] THEN
      MAP_EVERY EXPAND_TAC ["x2"; "y2"]] THEN
    REWRITE_TAC[] THEN CONJ_TAC THEN NT2_RING_TAC;
    ASM_REWRITE_TAC[distinctness "option"; injectivity "option"; PAIR_EQ;
                    GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN NT2_RING_TAC]);;

let NT3_TRIPLE_TAC : tactic =
  W(fun (asl,w) ->
    let t = lhs w in
    let aty = hd(snd(dest_type(type_of t))) in
    let x3 = mk_var("x3",aty) and y3 = mk_var("y3",aty)
    and z3 = mk_var("z3",aty) in
    let tm = list_mk_exists([x3;y3;z3],mk_eq(t,mk_pair(x3,mk_pair(y3,z3)))) in
    SUBGOAL_THEN tm (X_CHOOSE_THEN x3 (X_CHOOSE_THEN y3 (X_CHOOSE_THEN z3
      (fun th -> ASSUME_TAC th THEN SUBST1_TAC th)))) THENL
     [MESON_TAC[PAIR]; ALL_TAC]);;

let NT3_INST_TAC (lab:string) (t:term) : tactic =
  USE_THEN lab (fun th ->
    let th1 = SPEC t th in
    SUBGOAL_THEN (lhand(concl th1)) (fun a -> STRIP_ASSUME_TAC(MP th1 a))
    THENL [ASM_ARITH_TAC; ALL_TAC]);;

let NT3_TAKE_TAC (p:term->bool) : tactic =
  FIRST_ASSUM(MP_TAC o check (p o concl));;

let EC_NT_JLADDER = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 (x:A) (y:A).
     field k /\
     a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
     a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
     ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
     ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
     (!n. ~(n = 0)
          ==> ~(group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) n =
                NONE))
     ==> ?om:num->A.
           om 1 = y /\
           (!n. ~(n = 0) ==> om n IN ring_carrier k) /\
           (!n. ~(n = 0)
                ==> ec_jdbl (k,a1,a2,a3,a4,a6)
                     (ec_phi_at (k,a1,a2,a3,a4,a6) (&n) (x,y),om n,
                      ec_psi_at (k,a1,a2,a3,a4,a6) (&n) (x,y)) =
                    (ec_phi_at (k,a1,a2,a3,a4,a6) (&2 * &n) (x,y),om(2 * n),
                     ec_psi_at (k,a1,a2,a3,a4,a6) (&2 * &n) (x,y)) /\
                    ec_jadd (k,a1,a2,a3,a4,a6)
                     (ec_phi_at (k,a1,a2,a3,a4,a6) (&n) (x,y),om n,
                      ec_psi_at (k,a1,a2,a3,a4,a6) (&n) (x,y))
                     (ec_phi_at (k,a1,a2,a3,a4,a6) (&n + &1) (x,y),
                      om(n + 1),
                      ec_psi_at (k,a1,a2,a3,a4,a6) (&n + &1) (x,y)) =
                    (ec_phi_at (k,a1,a2,a3,a4,a6) (&2 * &n + &1) (x,y),
                     om(2 * n + 1),
                     ec_psi_at (k,a1,a2,a3,a4,a6) (&2 * &n + &1) (x,y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NT_CURVES_TAC THEN NT3_GROUP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_PSI_AT_EDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ec_phi_at (k,a1,a2,a3,a4,a6) n (x,y) IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ec_phi_at] THEN NT2_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_PSI_NONTORSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM;
                                   SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:num->A` (X_CHOOSE_THEN `ys:num->A`
    (LABEL_TAC "e6"))) THEN
  SUBGOAL_THEN
   `!n. ~(n = 0)
        ==> ec_curve(k,a1,a2,a3,a4,a6)
             (SOME((xs:num->A) n,(ys:num->A) n))`
  (LABEL_TAC "cv") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    NT3_INST_TAC "e6" `n:num` THEN
    MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `SOME(x:A,y:A)`;
                   `n:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(n = 0)
        ==> (xs:num->A) n IN ring_carrier k /\ (ys:num->A) n IN ring_carrier k`
  (LABEL_TAC "cr") THENL
   [GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "cv" (MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  NT3_INST_TAC "e6" `2:num` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
    `~(ec_psi_at (k,a1,a2,a3,a4,a6) (&2) (x:A,y:A) = ring_0 k)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_PSI_AT_ELLSEQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                                (ring_mul k a1 x)) a3:A`; `z:A`]
           INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN NT2_CARRIER_TAC;
      ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "ell")] THEN
  EXISTS_TAC
   `\n. ring_mul k ((ys:num->A) n)
         (ring_pow k (ec_psi_at (k,a1,a2,a3,a4,a6) (&n) (x,y)) 3)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [NT3_INST_TAC "e6" `1:num` THEN NT3_INST_TAC "cr" `1:num` THEN
    SUBGOAL_THEN `(y:A) = ys 1` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `SOME(x:A,y:A)`]
             GROUP_POW_1) THEN
      ASM_REWRITE_TAC[IN; injectivity "option"; PAIR_EQ] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(y:A) = ys 1` THEN NT2_RING_TAC;
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN NT3_INST_TAC "cr" `n:num` THEN
    NT2_CARRIER_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((n:num) + 1 = 0) /\ ~(2 * n = 0) /\ ~(2 * n + 1 = 0)`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun t -> NT3_INST_TAC "e6" t THEN NT3_INST_TAC "cr" t THEN
                      NT3_INST_TAC "cv" t)
   [`n:num`; `(n:num) + 1`; `2 * (n:num)`; `2 * (n:num) + 1`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL]) THEN
  RULE_ASSUM_TAC(CONV_RULE EC_PSIARG_CONV) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC EC_PSIARG_CONV THEN
  SUBGOAL_THEN
   `ec_add(k,a1,a2,a3,a4,a6) (SOME((xs:num->A) n,(ys:num->A) n))
      (SOME(xs n,ys n)) = SOME(xs(2 * n),ys(2 * n)) /\
    ec_add(k,a1,a2,a3,a4,a6) (SOME(xs n,ys n)) (SOME(xs(n + 1),ys(n + 1))) =
    SOME(xs(2 * n + 1),ys(2 * n + 1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `SOME(x:A,y:A)`;
                     `n:num`; `n:num`] GROUP_POW_ADD);
      MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `SOME(x:A,y:A)`;
                     `n:num`; `(n:num) + 1`] GROUP_POW_ADD)] THEN
    ASM_REWRITE_TAC[IN; ARITH_RULE `(n:num) + n = 2 * n /\
                                    n + n + 1 = 2 * n + 1`] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(SOME((xs:num->A) n,(ys:num->A) n) = SOME(xs(n + 1),ys(n + 1)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `~(group_pow (ec_group(k:A ring,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) n =
        group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) (n + 1))`
    MP_TAC THENL
     [MATCH_MP_TAC(prove
       (`!G (p:B) m. p IN group_carrier G /\ ~(p = group_id G)
                     ==> ~(group_pow G p m = group_pow G p (m + 1))`,
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1] THEN
        MP_TAC(ISPECL [`G:B group`; `group_pow G (p:B) m`; `p:B`;
                       `group_id G:B`] GROUP_MUL_LCANCEL) THEN
        ASM_SIMP_TAC[GROUP_POW; GROUP_ID; GROUP_MUL_RID] THEN MESON_TAC[])) THEN
      ASM_REWRITE_TAC[IN; distinctness "option"; GSYM(distinctness "option")];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THEN NT3_TRIPLE_TAC THENL
   [SUBGOAL_THEN `z3 = ec_psi_at (k,a1,a2,a3,a4,a6) (&2 * &n) (x:A,y:A)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o MATCH_MP EC_JDBL_Z) THEN
      NT3_TAKE_TAC (fun t -> is_eq t && rhs t =
        `ec_phi_at (k,a1,a2,a3,a4,a6) (&n) (x:A,y:A)`) THEN
      NT3_TAKE_TAC (fun t -> is_eq t && rhs t =
        `ec_psi_at (k,a1,a2,a3,a4,a6) (&2 * &n) (x:A,y:A)`) THEN
      NT2_RING_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`(xs:num->A) n`; `(ys:num->A) n`;
                               `(xs:num->A)(2 * n)`; `(ys:num->A)(2 * n)`] o
                MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] EC_JDBL_AFF)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[PAIR_EQ];
    SUBGOAL_THEN `z3 = ec_psi_at (k,a1,a2,a3,a4,a6) (&2 * &n + &1) (x:A,y:A)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o MATCH_MP EC_JADD_Z) THEN
      USE_THEN "ell" (MP_TAC o SPECL [`&n + &1:int`; `&n:int`; `&1:int`]) THEN
      REWRITE_TAC[ec_phi_at] THEN CONV_TAC EC_PSIARG_CONV THEN
      ASM_REWRITE_TAC[] THEN NT2_RING_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`(xs:num->A) n`; `(ys:num->A) n`;
                               `(xs:num->A)(n + 1)`; `(ys:num->A)(n + 1)`;
                               `(xs:num->A)(2 * n + 1)`;
                               `(ys:num->A)(2 * n + 1)`] o
                MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] EC_JADD_AFF)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[PAIR_EQ]]);;

let nt4_has (c:string) (t:term) =
  can (find_term (fun u -> is_const u && fst(dest_const u) = c)) t;;

let NT4_LAB_TAC (lab:string) (p:term->bool) : tactic =
  FIRST_X_ASSUM(LABEL_TAC lab o check (p o concl));;

let NT4_IH_TAC (t:term) (v:term) : tactic =
  USE_THEN "ih" (fun th ->
    let th1 = SPEC t th in
    SUBGOAL_THEN (lhand(concl th1)) (fun a ->
      let th2 = MP th1 a in
      SUBGOAL_THEN (lhand(concl th2)) (fun b ->
        X_CHOOSE_THEN v (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))
          (MP th2 b)))
    THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; ALL_TAC]);;

let NT4_HOM_TAC (th:thm) (rs:term list) (ts:term list) : tactic =
  MP_TAC(ISPECL (rs @ [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] @ ts) th);;

let EC_JLADDER_TRANSFER = prove
 (`!(r:A ring) (s:B ring) (k:C ring) (h:A->B) (ev:A->C) a1 a2 a3 a4 a6
    (x:A) (y:A) (om:num->B).
     ring_monomorphism(r,s) h /\ ring_homomorphism(r,k) ev /\
     a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
     a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
     x IN ring_carrier r /\ y IN ring_carrier r /\
     om 1 = h y /\
     (!n. ~(n = 0) ==> om n IN ring_carrier s) /\
     (!n. ~(n = 0)
          ==> ec_jdbl (s,h a1,h a2,h a3,h a4,h a6)
               (ec_phi_at (s,h a1,h a2,h a3,h a4,h a6) (&n) (h x,h y),om n,
                ec_psi_at (s,h a1,h a2,h a3,h a4,h a6) (&n) (h x,h y)) =
              (ec_phi_at (s,h a1,h a2,h a3,h a4,h a6) (&2 * &n) (h x,h y),
               om(2 * n),
               ec_psi_at (s,h a1,h a2,h a3,h a4,h a6) (&2 * &n)
                         (h x,h y)) /\
              ec_jadd (s,h a1,h a2,h a3,h a4,h a6)
               (ec_phi_at (s,h a1,h a2,h a3,h a4,h a6) (&n) (h x,h y),om n,
                ec_psi_at (s,h a1,h a2,h a3,h a4,h a6) (&n) (h x,h y))
               (ec_phi_at (s,h a1,h a2,h a3,h a4,h a6) (&n + &1) (h x,h y),
                om(n + 1),
                ec_psi_at (s,h a1,h a2,h a3,h a4,h a6) (&n + &1)
                          (h x,h y)) =
              (ec_phi_at (s,h a1,h a2,h a3,h a4,h a6) (&2 * &n + &1)
                         (h x,h y),
               om(2 * n + 1),
               ec_psi_at (s,h a1,h a2,h a3,h a4,h a6) (&2 * &n + &1)
                         (h x,h y)))
     ==> ?oz:num->C.
           oz 1 = ev y /\
           (!n. ~(n = 0) ==> oz n IN ring_carrier k) /\
           (!n. ~(n = 0)
                ==> ec_jdbl (k,ev a1,ev a2,ev a3,ev a4,ev a6)
                     (ec_phi_at (k,ev a1,ev a2,ev a3,ev a4,ev a6) (&n)
                                (ev x,ev y),oz n,
                      ec_psi_at (k,ev a1,ev a2,ev a3,ev a4,ev a6) (&n)
                                (ev x,ev y)) =
                    (ec_phi_at (k,ev a1,ev a2,ev a3,ev a4,ev a6) (&2 * &n)
                               (ev x,ev y),
                     oz(2 * n),
                     ec_psi_at (k,ev a1,ev a2,ev a3,ev a4,ev a6) (&2 * &n)
                               (ev x,ev y)) /\
                    ec_jadd (k,ev a1,ev a2,ev a3,ev a4,ev a6)
                     (ec_phi_at (k,ev a1,ev a2,ev a3,ev a4,ev a6) (&n)
                                (ev x,ev y),oz n,
                      ec_psi_at (k,ev a1,ev a2,ev a3,ev a4,ev a6) (&n)
                                (ev x,ev y))
                     (ec_phi_at (k,ev a1,ev a2,ev a3,ev a4,ev a6) (&n + &1)
                                (ev x,ev y),
                      oz(n + 1),
                      ec_psi_at (k,ev a1,ev a2,ev a3,ev a4,ev a6) (&n + &1)
                                (ev x,ev y)) =
                    (ec_phi_at (k,ev a1,ev a2,ev a3,ev a4,ev a6)
                               (&2 * &n + &1) (ev x,ev y),
                     oz(2 * n + 1),
                     ec_psi_at (k,ev a1,ev a2,ev a3,ev a4,ev a6)
                               (&2 * &n + &1) (ev x,ev y)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  NT4_LAB_TAC "lad" (nt4_has "ec_jdbl") THEN
  NT4_LAB_TAC "inj" (fun t -> is_forall t && is_forall(snd(dest_forall t))) THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_PSI_AT_EDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!n. ec_phi_at (r,a1,a2,a3,a4,a6) n (x,y) IN ring_carrier (r:A ring)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ec_phi_at] THEN NT2_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (h:A->B)(ec_phi_at (r,a1,a2,a3,a4,a6) n (x,y)) =
        ec_phi_at (s,h a1,h a2,h a3,h a4,h a6) n (h x,h y) /\
        h(ec_psi_at (r,a1,a2,a3,a4,a6) n (x,y)) =
        ec_psi_at (s,h a1,h a2,h a3,h a4,h a6) n (h x,h y)`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC EC_PHI_AT_HOM; MATCH_MP_TAC EC_PSI_AT_HOM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (ev:A->C)(ec_phi_at (r,a1,a2,a3,a4,a6) n (x,y)) =
        ec_phi_at (k,ev a1,ev a2,ev a3,ev a4,ev a6) n (ev x,ev y) /\
        ev(ec_psi_at (r,a1,a2,a3,a4,a6) n (x,y)) =
        ec_psi_at (k,ev a1,ev a2,ev a3,ev a4,ev a6) n (ev x,ev y)`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC EC_PHI_AT_HOM; MATCH_MP_TAC EC_PSI_AT_HOM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(n = 0) ==> ?v. v IN ring_carrier r /\ (h:A->B) v = om n`
  MP_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
    DISJ_CASES_TAC(SPEC `n:num` EVEN_OR_ODD) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
                  REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS; ADD1]) THENL
     [SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      NT3_INST_TAC "lad" `m:num` THEN NT4_IH_TAC `m:num` `v:A` THEN
      SUBGOAL_THEN
       `?x3 y3 z3. ec_jdbl (r,a1,a2,a3,a4,a6)
                    (ec_phi_at (r,a1,a2,a3,a4,a6) (&m) (x,y),(v:A),
                     ec_psi_at (r,a1,a2,a3,a4,a6) (&m) (x,y)) =
                   (x3:A,y3:A,z3:A)`
      STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR]; ALL_TAC] THEN
      NT4_HOM_TAC EC_JDBL_HOM [`r:A ring`; `s:B ring`; `h:A->B`]
       [`ec_phi_at (r,a1,a2,a3,a4,a6) (&m) (x:A,y:A)`; `v:A`;
        `ec_psi_at (r,a1,a2,a3,a4,a6) (&m) (x:A,y:A)`;
        `x3:A`; `y3:A`; `z3:A`] THEN
      ASM_REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
      EXISTS_TAC `y3:A` THEN ASM_REWRITE_TAC[];
      ASM_CASES_TAC `m = 0` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
        EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      NT3_INST_TAC "lad" `m:num` THEN
      NT4_IH_TAC `m:num` `v1:A` THEN NT4_IH_TAC `(m:num) + 1` `v2:A` THEN
      SUBGOAL_THEN
       `?x3 y3 z3. ec_jadd (r,a1,a2,a3,a4,a6)
                    (ec_phi_at (r,a1,a2,a3,a4,a6) (&m) (x,y),(v1:A),
                     ec_psi_at (r,a1,a2,a3,a4,a6) (&m) (x,y))
                    (ec_phi_at (r,a1,a2,a3,a4,a6) (&m + &1) (x,y),(v2:A),
                     ec_psi_at (r,a1,a2,a3,a4,a6) (&m + &1) (x,y)) =
                   (x3:A,y3:A,z3:A)`
      STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR]; ALL_TAC] THEN
      NT4_HOM_TAC EC_JADD_HOM [`r:A ring`; `s:B ring`; `h:A->B`]
       [`ec_phi_at (r,a1,a2,a3,a4,a6) (&m) (x:A,y:A)`; `v1:A`;
        `ec_psi_at (r,a1,a2,a3,a4,a6) (&m) (x:A,y:A)`;
        `ec_phi_at (r,a1,a2,a3,a4,a6) (&m + &1) (x:A,y:A)`; `v2:A`;
        `ec_psi_at (r,a1,a2,a3,a4,a6) (&m + &1) (x:A,y:A)`;
        `x3:A`; `y3:A`; `z3:A`] THEN
      ASM_REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
      EXISTS_TAC `y3:A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->A` (LABEL_TAC "w")) THEN
  SUBGOAL_THEN
   `!n. ~(n = 0)
        ==> ec_jdbl (r,a1,a2,a3,a4,a6)
             (ec_phi_at (r,a1,a2,a3,a4,a6) (&n) (x,y),(w:num->A) n,
              ec_psi_at (r,a1,a2,a3,a4,a6) (&n) (x,y)) =
            (ec_phi_at (r,a1,a2,a3,a4,a6) (&2 * &n) (x,y),w(2 * n),
             ec_psi_at (r,a1,a2,a3,a4,a6) (&2 * &n) (x,y)) /\
            ec_jadd (r,a1,a2,a3,a4,a6)
             (ec_phi_at (r,a1,a2,a3,a4,a6) (&n) (x,y),w n,
              ec_psi_at (r,a1,a2,a3,a4,a6) (&n) (x,y))
             (ec_phi_at (r,a1,a2,a3,a4,a6) (&n + &1) (x,y),w(n + 1),
              ec_psi_at (r,a1,a2,a3,a4,a6) (&n + &1) (x,y)) =
            (ec_phi_at (r,a1,a2,a3,a4,a6) (&2 * &n + &1) (x,y),w(2 * n + 1),
             ec_psi_at (r,a1,a2,a3,a4,a6) (&2 * &n + &1) (x,y))`
  (LABEL_TAC "rlad") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((n:num) + 1 = 0) /\ ~(2 * n = 0) /\ ~(2 * n + 1 = 0)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    NT3_INST_TAC "lad" `n:num` THEN
    MAP_EVERY (fun t -> NT3_INST_TAC "w" t)
     [`n:num`; `(n:num) + 1`; `2 * (n:num)`; `2 * (n:num) + 1`] THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(rhs(concl th)) &&
      rator(rhs(concl th)) = `om:num->B`))) THEN
    CONJ_TAC THEN NT3_TRIPLE_TAC THENL
     [NT4_HOM_TAC EC_JDBL_HOM [`r:A ring`; `s:B ring`; `h:A->B`]
       [`ec_phi_at (r,a1,a2,a3,a4,a6) (&n) (x:A,y:A)`; `(w:num->A) n`;
        `ec_psi_at (r,a1,a2,a3,a4,a6) (&n) (x:A,y:A)`;
        `x3:A`; `y3:A`; `z3:A`];
      NT4_HOM_TAC EC_JADD_HOM [`r:A ring`; `s:B ring`; `h:A->B`]
       [`ec_phi_at (r,a1,a2,a3,a4,a6) (&n) (x:A,y:A)`; `(w:num->A) n`;
        `ec_psi_at (r,a1,a2,a3,a4,a6) (&n) (x:A,y:A)`;
        `ec_phi_at (r,a1,a2,a3,a4,a6) (&n + &1) (x:A,y:A)`;
        `(w:num->A)(n + 1)`;
        `ec_psi_at (r,a1,a2,a3,a4,a6) (&n + &1) (x:A,y:A)`;
        `x3:A`; `y3:A`; `z3:A`]] THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\n. (ev:A->C)((w:num->A) n)` THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [AP_TERM_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    NT3_INST_TAC "w" `1:num` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN NT3_INST_TAC "w" `n:num` THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((n:num) + 1 = 0) /\ ~(2 * n = 0) /\ ~(2 * n + 1 = 0)`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  NT3_INST_TAC "rlad" `n:num` THEN
  MAP_EVERY (fun t -> NT3_INST_TAC "w" t)
   [`n:num`; `(n:num) + 1`; `2 * (n:num)`; `2 * (n:num) + 1`] THEN
  CONJ_TAC THENL
   [NT4_HOM_TAC EC_JDBL_HOM [`r:A ring`; `k:C ring`; `ev:A->C`]
     [`ec_phi_at (r,a1,a2,a3,a4,a6) (&n) (x:A,y:A)`; `(w:num->A) n`;
      `ec_psi_at (r,a1,a2,a3,a4,a6) (&n) (x:A,y:A)`;
      `ec_phi_at (r,a1,a2,a3,a4,a6) (&2 * &n) (x:A,y:A)`;
      `(w:num->A)(2 * n)`;
      `ec_psi_at (r,a1,a2,a3,a4,a6) (&2 * &n) (x:A,y:A)`];
    NT4_HOM_TAC EC_JADD_HOM [`r:A ring`; `k:C ring`; `ev:A->C`]
     [`ec_phi_at (r,a1,a2,a3,a4,a6) (&n) (x:A,y:A)`; `(w:num->A) n`;
      `ec_psi_at (r,a1,a2,a3,a4,a6) (&n) (x:A,y:A)`;
      `ec_phi_at (r,a1,a2,a3,a4,a6) (&n + &1) (x:A,y:A)`;
      `(w:num->A)(n + 1)`;
      `ec_psi_at (r,a1,a2,a3,a4,a6) (&n + &1) (x:A,y:A)`;
      `ec_phi_at (r,a1,a2,a3,a4,a6) (&2 * &n + &1) (x:A,y:A)`;
      `(w:num->A)(2 * n + 1)`;
      `ec_psi_at (r,a1,a2,a3,a4,a6) (&2 * &n + &1) (x:A,y:A)`]] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let nt5_oml =
  mk_var("oml",mk_fun_ty `:num`
    (type_of `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`));;

let EC_JLADDER = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (x:A) (y:A).
     field f /\
     a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
     a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
     ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
     ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
     ==> ?om:num->A.
           om 1 = y /\
           (!n. ~(n = 0) ==> om n IN ring_carrier f) /\
           (!n. ~(n = 0)
                ==> ec_jdbl (f,a1,a2,a3,a4,a6)
                     (ec_phi_at (f,a1,a2,a3,a4,a6) (&n) (x,y),om n,
                      ec_psi_at (f,a1,a2,a3,a4,a6) (&n) (x,y)) =
                    (ec_phi_at (f,a1,a2,a3,a4,a6) (&2 * &n) (x,y),om(2 * n),
                     ec_psi_at (f,a1,a2,a3,a4,a6) (&2 * &n) (x,y)) /\
                    ec_jadd (f,a1,a2,a3,a4,a6)
                     (ec_phi_at (f,a1,a2,a3,a4,a6) (&n) (x,y),om n,
                      ec_psi_at (f,a1,a2,a3,a4,a6) (&n) (x,y))
                     (ec_phi_at (f,a1,a2,a3,a4,a6) (&n + &1) (x,y),
                      om(n + 1),
                      ec_psi_at (f,a1,a2,a3,a4,a6) (&n + &1) (x,y)) =
                    (ec_phi_at (f,a1,a2,a3,a4,a6) (&2 * &n + &1) (x,y),
                     om(2 * n + 1),
                     ec_psi_at (f,a1,a2,a3,a4,a6) (&2 * &n + &1) (x,y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x:A,y:A))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
         EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
         EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
         EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[ec_fcurve; EC_FPOLY_CONST] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
         EC_GENERIC_POINT) THEN
  ASM_REWRITE_TAC[EC_FPOLY_CONST] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> ec_fembed(f,a1,a2,a3,a4,a6) (ec_const f c) IN
            ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_const f a1)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_const f a2)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_const f a3)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_const f a4)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_const f a6)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`] EC_NT_JLADDER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `n:num`] EC_GENERIC_POW_X) THEN
    ASM_REWRITE_TAC[ec_fcurve; ec_generic; EC_FPOLY_CONST] THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[distinctness "option"; GSYM(distinctness "option")];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN nt5_oml STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `f:A ring`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`; `ec_eval f (x:A,y:A)`;
    `ec_const f (a1:A)`; `ec_const f (a2:A)`; `ec_const f (a3:A)`;
    `ec_const f (a4:A)`; `ec_const f (a6:A)`; `ec_X (f:A ring)`;
    `ec_Y (f:A ring)`; nt5_oml] EC_JLADDER_TRANSFER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_EC_EVAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_eval f (x,y) (ec_X f) = (x:A) /\ ec_eval f (x,y) (ec_Y f) = y /\
    (!c. c IN ring_carrier f ==> ec_eval f (x,y) (ec_const f c) = c)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_eval; ec_X; ec_Y; ec_const] THEN
    ASM_SIMP_TAC[POLY_EVAL_VAR; POLY_EVAL_0; POLY_EVAL_1; POLY_EVAL_CONST;
                 RING_MUL_LZERO; RING_MUL_LID; RING_ADD_RZERO; RING_ADD_LZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let NT6_IH_TAC (t:term) : tactic =
  USE_THEN "ih" (fun th ->
    let th1 = SPEC t th in
    SUBGOAL_THEN (lhand(concl th1)) (fun a ->
      let th2 = MP th1 a in
      SUBGOAL_THEN (lhand(concl th2)) (fun b ->
        ASSUME_TAC(REWRITE_RULE[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL]
                     (MP th2 b))))
    THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; ALL_TAC]);;

let EC_JLADDER_REP = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 (x:A) (y:A) (om:num->A).
     field k /\
     a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
     a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
     ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
     ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
     om 1 = y /\
     (!n. ~(n = 0) ==> om n IN ring_carrier k) /\
     (!n. ~(n = 0)
          ==> ec_jdbl (k,a1,a2,a3,a4,a6)
               (ec_phi_at (k,a1,a2,a3,a4,a6) (&n) (x,y),om n,
                ec_psi_at (k,a1,a2,a3,a4,a6) (&n) (x,y)) =
              (ec_phi_at (k,a1,a2,a3,a4,a6) (&2 * &n) (x,y),om(2 * n),
               ec_psi_at (k,a1,a2,a3,a4,a6) (&2 * &n) (x,y)) /\
              ec_jadd (k,a1,a2,a3,a4,a6)
               (ec_phi_at (k,a1,a2,a3,a4,a6) (&n) (x,y),om n,
                ec_psi_at (k,a1,a2,a3,a4,a6) (&n) (x,y))
               (ec_phi_at (k,a1,a2,a3,a4,a6) (&n + &1) (x,y),
                om(n + 1),
                ec_psi_at (k,a1,a2,a3,a4,a6) (&n + &1) (x,y)) =
              (ec_phi_at (k,a1,a2,a3,a4,a6) (&2 * &n + &1) (x,y),
               om(2 * n + 1),
               ec_psi_at (k,a1,a2,a3,a4,a6) (&2 * &n + &1) (x,y)))
     ==> !n. ~(n = 0)
             ==> (ec_psi_at (k,a1,a2,a3,a4,a6) (&n) (x,y) = ring_0 k /\
                  group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) n =
                  NONE /\
                  ?u. u IN ring_carrier k /\ ~(u = ring_0 k) /\
                      ec_phi_at (k,a1,a2,a3,a4,a6) (&n) (x,y) =
                      ring_pow k u 2 /\
                      om n = ring_pow k u 3) \/
                 (ec_psi_at (k,a1,a2,a3,a4,a6) (&n) (x,y) IN
                  ring_carrier k /\
                  ~(ec_psi_at (k,a1,a2,a3,a4,a6) (&n) (x,y) = ring_0 k) /\
                  ?x' y'.
                    group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) n =
                    SOME(x',y') /\
                    ec_phi_at (k,a1,a2,a3,a4,a6) (&n) (x,y) =
                    ring_mul k
                     (ring_pow k (ec_psi_at (k,a1,a2,a3,a4,a6) (&n) (x,y)) 2)
                     x' /\
                    om n =
                    ring_mul k
                     (ring_pow k (ec_psi_at (k,a1,a2,a3,a4,a6) (&n) (x,y)) 3)
                     y')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NT_CURVES_TAC THEN NT3_GROUP_TAC THEN
  NT4_LAB_TAC "lad" (nt4_has "ec_jdbl") THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_PSI_AT_EDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ec_phi_at (k,a1,a2,a3,a4,a6) n (x,y) IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ec_phi_at] THEN NT2_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ec_curve(k,a1,a2,a3,a4,a6)
         (group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) j)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `SOME(x:A,y:A)`;
                   `j:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
  DISJ_CASES_TAC(SPEC `n:num` EVEN_OR_ODD) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
                REWRITE_RULE[EVEN_EXISTS; ODD_EXISTS; ADD1]) THENL
   [SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    NT3_INST_TAC "lad" `m:num` THEN NT6_IH_TAC `m:num` THEN
    SUBGOAL_THEN
     `ec_add(k,a1,a2,a3,a4,a6)
       (group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) m)
       (group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) m) =
      group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) (2 * m)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `SOME(x:A,y:A)`;
                     `m:num`; `m:num`] GROUP_POW_ADD) THEN
      ASM_REWRITE_TAC[IN; ARITH_RULE `(m:num) + m = 2 * m`] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `ec_phi_at (k,a1,a2,a3,a4,a6) (&m) (x:A,y:A)`; `(om:num->A) m`;
      `ec_psi_at (k,a1,a2,a3,a4,a6) (&m) (x:A,y:A)`;
      `group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) m`;
      `ec_phi_at (k,a1,a2,a3,a4,a6) (&2 * &m) (x:A,y:A)`;
      `(om:num->A)(2 * m)`;
      `ec_psi_at (k,a1,a2,a3,a4,a6) (&2 * &m) (x:A,y:A)`] EC_JDBL_REP) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `m = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN
     `group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) 1 = SOME(x,y)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_POW_1 THEN ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    DISJ2_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN
      REWRITE_TAC[ec_phi_at] THEN CONV_TAC EC_PSIARG_CONV THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN NT2_RING_TAC];
    ALL_TAC] THEN
  NT3_INST_TAC "lad" `m:num` THEN
  NT6_IH_TAC `m:num` THEN NT6_IH_TAC `(m:num) + 1` THEN
  SUBGOAL_THEN
   `ec_add(k,a1,a2,a3,a4,a6)
     (group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) m)
     (group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) (m + 1)) =
    group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) (2 * m + 1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `SOME(x:A,y:A)`;
                   `m:num`; `(m:num) + 1`] GROUP_POW_ADD) THEN
    ASM_REWRITE_TAC[IN; ARITH_RULE `(m:num) + m + 1 = 2 * m + 1`] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(group_pow (ec_group(k:A ring,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) m =
      group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) (m + 1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(prove
     (`!G (p:B) m. p IN group_carrier G /\ ~(p = group_id G)
                   ==> ~(group_pow G p m = group_pow G p (m + 1))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1] THEN
      MP_TAC(ISPECL [`G:B group`; `group_pow G (p:B) m`; `p:B`;
                     `group_id G:B`] GROUP_MUL_LCANCEL) THEN
      ASM_SIMP_TAC[GROUP_POW; GROUP_ID; GROUP_MUL_RID] THEN MESON_TAC[])) THEN
    ASM_REWRITE_TAC[IN; distinctness "option"; GSYM(distinctness "option")];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `ec_phi_at (k,a1,a2,a3,a4,a6) (&m) (x:A,y:A)`; `(om:num->A) m`;
    `ec_psi_at (k,a1,a2,a3,a4,a6) (&m) (x:A,y:A)`;
    `ec_phi_at (k,a1,a2,a3,a4,a6) (&m + &1) (x:A,y:A)`; `(om:num->A)(m + 1)`;
    `ec_psi_at (k,a1,a2,a3,a4,a6) (&m + &1) (x:A,y:A)`;
    `group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) m`;
    `group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) (m + 1)`;
    `ec_phi_at (k,a1,a2,a3,a4,a6) (&2 * &m + &1) (x:A,y:A)`;
    `(om:num->A)(2 * m + 1)`;
    `ec_psi_at (k,a1,a2,a3,a4,a6) (&2 * &m + &1) (x:A,y:A)`] EC_JADD_REP) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication by n: EC_ZPOW_PSI and the statements                       *)
(* EC_ZPOW_EQ_NONE_PSI,                                                      *)
(* EC_ZPOW_X_PSI_SQ,                                                         *)
(* EC_ZPOW_DIVPOLY,                                                          *)
(* EC_POW_EQ_NONE_PREPSI_ODD,                                                *)
(* EC_BIGPHI_PSISQ_COPRIME.                                                  *)
(* ------------------------------------------------------------------------- *)

let EC_PHI_AT_NEG = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (x:A) (y:A) (n:int).
     a1 IN ring_carrier r /\ a3 IN ring_carrier r /\
     x IN ring_carrier r /\ y IN ring_carrier r
     ==> ec_phi_at (r,a1,a2,a3,a4,a6) (--n) (x,y) =
         ec_phi_at (r,a1,a2,a3,a4,a6) n (x,y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_PSI_AT_EDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_phi_at;
              INT_ARITH `--(n:int) + &1 = --(n - &1) /\
                         --n - &1 = --(n + &1)`] THEN
  ASM_REWRITE_TAC[] THEN NT2_RING_TAC);;

let EC_ZPOW_PSI = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 (x:A) (y:A) (n:int).
     field k /\
     a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
     a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
     ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
     ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y))
     ==> (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) n = NONE <=>
          ec_psi_at (k,a1,a2,a3,a4,a6) n (x,y) = ring_0 k) /\
         (!x' y'. group_zpow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) n =
                  SOME(x',y')
                  ==> x' IN ring_carrier k /\
                      ring_mul k x'
                       (ring_pow k (ec_psi_at (k,a1,a2,a3,a4,a6) n (x,y)) 2) =
                      ec_phi_at (k,a1,a2,a3,a4,a6) n (x,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_JLADDER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `om:num->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `om:num->A`] EC_JLADDER_REP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rep") THEN
  NT_CURVES_TAC THEN NT3_GROUP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_PSI_AT_EDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv(ec_group(k,a1,a2,a3,a4,a6)) = ec_neg(k:A ring,a1,a2,a3,a4,a6)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
           EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ec_curve(k,a1,a2,a3,a4,a6)
         (group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) j)`
  (LABEL_TAC "pc") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `SOME(x:A,y:A)`;
                   `j:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. (group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) m = NONE <=>
         ec_psi_at (k,a1,a2,a3,a4,a6) (&m) (x,y) = ring_0 k) /\
        (!x' y'. group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) m =
                 SOME(x',y')
                 ==> x' IN ring_carrier k /\
                     ring_mul k x'
                      (ring_pow k (ec_psi_at (k,a1,a2,a3,a4,a6) (&m) (x,y))
                                2) =
                     ec_phi_at (k,a1,a2,a3,a4,a6) (&m) (x,y))`
  (LABEL_TAC "num") THENL
   [X_GEN_TAC `m:num` THEN ASM_CASES_TAC `m = 0` THENL
     [ASM_REWRITE_TAC[GROUP_POW_0; distinctness "option"]; ALL_TAC] THEN
    USE_THEN "rep" (fun th ->
      MP_TAC(MP (SPEC `m:num` th) (ASSUME `~(m = 0)`))) THEN
    DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[distinctness "option"; injectivity "option"; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (K ALL_TAC)) THEN
    REMOVE_THEN "pc" (MP_TAC o SPEC `m:num`) THEN
    ASM_REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC) (SPEC `n:int` INT_IMAGE)
  THENL
   [REWRITE_TAC[GROUP_ZPOW_POW] THEN USE_THEN "num" (ACCEPT_TAC o SPEC `m:num`);
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_ZPOW_POW] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `&m:int`] EC_PHI_AT_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) m = NONE \/
    ?u v. group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) m =
          SOME(u:A,v:A)`
  (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MESON_TAC[cases "option"; PAIR];
    REMOVE_THEN "num" (MP_TAC o SPEC `m:num`) THEN
    ASM_REWRITE_TAC[ec_neg; distinctness "option"] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_NEG_0];
    ALL_TAC] THEN
  REMOVE_THEN "num" (MP_TAC o SPEC `m:num`) THEN
  ASM_REWRITE_TAC[ec_neg; distinctness "option"; injectivity "option";
                  PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL [`u:A`; `v:A`])) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow k (ring_neg k (ec_psi_at (k,a1,a2,a3,a4,a6) (&m) (x:A,y:A))) 2 =
    ring_pow k (ec_psi_at (k,a1,a2,a3,a4,a6) (&m) (x,y)) 2`
  SUBST1_TAC THENL [NT2_RING_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_NEG_EQ_0]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u':A`; `v':A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (K ALL_TAC)) THEN
  ASM_REWRITE_TAC[]);;

let EC_ZPOW_EQ_NONE_PSI = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (x:A) (y:A) (n:int).
    field f /\
    a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
    a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
    ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
    ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
    ==> (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) n = NONE <=>
         ec_psi_at (f,a1,a2,a3,a4,a6) n (x,y) = ring_0 f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `n:int`] EC_ZPOW_PSI) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let EC_ZPOW_DIVPOLY = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (x:A) (y:A) (n:int).
    field f /\
    a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
    a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
    ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
    ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
    ~(ec_psi_at (f,a1,a2,a3,a4,a6) n (x,y) = ring_0 f)
    ==> ?y'. group_zpow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) n =
             SOME(ring_div f (poly_eval f (ec_bigphi (f,a1,a2,a3,a4,a6) n) x)
                             (poly_eval f (ec_psisq (f,a1,a2,a3,a4,a6) n) x),
                  y')`,
  REPEAT STRIP_TAC THEN NT_CURVES_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_PSI_AT_EDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `n:int`] EC_ZPOW_PSI) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC
   `group_zpow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) n`
   (cases "option")) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_TAC `v:A`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:A`; `v:A`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `v:A` THEN ASM_REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `n:int`] EC_PHI_AT) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `n:int`] EC_PSI_AT_SQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    rhs(concl th) = `ec_phi_at (f,a1,a2,a3,a4,a6) n (x:A,y:A)`)) THEN
  SUBGOAL_THEN
   `ring_inv f (ring_pow f (ec_psi_at (f,a1,a2,a3,a4,a6) n (x:A,y:A)) 2) IN
    ring_carrier f`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_INV THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `ring_pow f (ec_psi_at (f,a1,a2,a3,a4,a6) n (x:A,y:A)) 2`]
   FIELD_MUL_RINV) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[ring_div] THEN NT2_RING_TAC]);;

let EC_POW_EQ_NONE_PREPSI_ODD = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (x:A) (y:A) (n:num).
    field f /\
    a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
    a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
    ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
    ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\ ODD n
    ==> (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) n = NONE <=>
         poly_eval f (ec_prepsi (f,a1,a2,a3,a4,a6) (&n)) x = ring_0 f)`,
  REPEAT STRIP_TAC THEN NT_CURVES_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `&n:int`] EC_ZPOW_PSI) THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `&n:int`; `x:A`; `y:A`] EC_PSI_AT_PREPSI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM; GSYM NOT_ODD] THEN
  ASM_SIMP_TAC[RING_MUL_RID; POLY_EVAL]);;

let EC_B_HOMOMORPHISM = prove
 (`!(r:A ring) (s:B ring) (h:A->B) a1 a2 a3 a4 a6.
     ring_homomorphism(r,s) h /\
     a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
     a4 IN ring_carrier r /\ a6 IN ring_carrier r
     ==> h(ec_b2(r,a1,a2,a3,a4,a6)) = ec_b2(s,h a1,h a2,h a3,h a4,h a6) /\
         h(ec_b4(r,a1,a2,a3,a4,a6)) = ec_b4(s,h a1,h a2,h a3,h a4,h a6) /\
         h(ec_b6(r,a1,a2,a3,a4,a6)) = ec_b6(s,h a1,h a2,h a3,h a4,h a6) /\
         h(ec_b8(r,a1,a2,a3,a4,a6)) = ec_b8(s,h a1,h a2,h a3,h a4,h a6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

(* Push the ring homomorphism poly_extend (r,s) h (\i. x) (an assumption)  *)
(* through a polynomial expression, with extra rewrites xths.              *)
let EC_EXTEND_PUSH_TAC (xths:thm list) : tactic =
  fun (asl,w as g) ->
    let is_ph th =
      match concl th with
        Comb(Comb(Const("ring_homomorphism",_),_),hf) ->
          (match strip_comb hf with
             Const("poly_extend",_),[_;_;_] -> true
           | _ -> false)
      | _ -> false in
    let hth = snd(find (is_ph o snd) asl) in
    let ths = map (fun th -> MATCH_MP th hth)
     [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
      RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
      RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_RING_OF_NUM;
      RING_HOMOMORPHISM_RING_OF_INT;
      REWRITE_RULE[IMP_CONJ] EC_PREEDS_HOMOMORPHISM] in
    (EC_ATOM_FACTS_TAC THEN RING_SUBTERMS_CARRIER_TAC THEN
     ASM_SIMP_TAC(POLY_EXTEND_VAR :: POLY_EXTEND_CONST :: EC_B_IN_CARRIER ::
                  RING_0 :: RING_1 :: RING_OF_NUM :: RING_OF_INT ::
                  (xths @ ths))) g;;

(* The common start: carriers of the images, the homomorphism, the b's.    *)
let EC_EXTEND_SETUP_TAC : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier s /\ h a2 IN ring_carrier s /\
    h a3 IN ring_carrier s /\ h a4 IN ring_carrier s /\
    h a6 IN ring_carrier s`
  STRIP_ASSUME_TAC THENL [EC_HOM_ATOMS_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring r (:1),s)
      (poly_extend (r,s) (h:A->B) (\i:1. x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_B_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let EC_PREPSI_EXTEND = prove
 (`!(r:A ring) (s:B ring) (h:A->B) a1 a2 a3 a4 a6 (n:int) (x:B).
     ring_homomorphism(r,s) h /\
     a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
     a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ x IN ring_carrier s
     ==> poly_extend (r,s) h (\i:1. x) (ec_prepsi (r,a1,a2,a3,a4,a6) n) =
         poly_eval s (ec_prepsi (s,h a1,h a2,h a3,h a4,h a6) n) x`,
  EC_EXTEND_SETUP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:int`; `x:B`]
         EC_PREPSI_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[EC_PSISQ_EVAL_2; EC_PREPSI_EVAL_3; EC_PREPSI_EVAL_4] THEN
  REWRITE_TAC[ec_prepsi] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  EC_EXTEND_PUSH_TAC []);;

let EC_PSISQ_EXTEND = prove
 (`!(r:A ring) (s:B ring) (h:A->B) a1 a2 a3 a4 a6 (n:int) (x:B).
     ring_homomorphism(r,s) h /\
     a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
     a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ x IN ring_carrier s
     ==> poly_extend (r,s) h (\i:1. x) (ec_psisq (r,a1,a2,a3,a4,a6) n) =
         poly_eval s (ec_psisq (s,h a1,h a2,h a3,h a4,h a6) n) x`,
  EC_EXTEND_SETUP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:int`; `x:B`]
         EC_PSISQ_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[EC_PSISQ_EVAL_2] THEN
  REWRITE_TAC[ec_psisq] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_CASES_TAC `EVEN(num_of_int(abs(n:int)))` THEN ASM_REWRITE_TAC[] THEN
  EC_EXTEND_PUSH_TAC [EC_PREPSI_EXTEND]);;
