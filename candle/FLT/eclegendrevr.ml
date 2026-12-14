(* ========================================================================= *)
(* Legendre form of an elliptic curve over a valuation subring.              *)
(*                                                                           *)
(* Let v be a valuation subring of a field k of characteristic not 2 with    *)
(* 1/2 in v, and E = (k,a1,a2,a3,a4,a6) a Weierstrass curve with nonzero     *)
(* discriminant and j-invariant in v. Let e1, e2, e3 be the roots of the     *)
(* 2-torsion polynomial 4 x^3 + b2 x^2 + 2 b4 x + b6 of E (encoded by the    *)
(* Vieta formulas for b2, b4, b6) and w a square root of e2 - e1. Then       *)
(* lam = (e3 - e1) / (e2 - e1) and 1 - lam are units of v, so is the         *)
(* discriminant of the Legendre curve y^2 = x (x - 1) (x - lam), and the     *)
(* change of variables (w, e1, -a1 / 2, -(a3 + e1 a1) / 2) takes E to it     *)
(* (EC_LEGENDRE_FORM_VALUATION_SUBRING).                                     *)
(*                                                                           *)
(* The second section defines the Hasse invariant ec_hasse_invariant q E:    *)
(* the coefficient of X^(q - 1) in the ((q - 1) DIV 2)-th power of the       *)
(* 2-torsion polynomial 4 X^3 + b2 X^2 + 2 b4 X + b6 of E, and proves its    *)
(* bridge to ec_hasse of supersing.ml, its images under ring homomorphisms   *)
(* and changes of variables, its value on the Legendre curve, the            *)
(* separability of the Deuring polynomial and the lift over the dual numbers *)
(* with nonzero Hasse invariant.                                             *)
(*                                                                           *)
(* Two more statements: the j-invariant of the Legendre curve                *)
(* (EC_LEGENDRE_CURVE_JINV, in the first section) and: curves with equal     *)
(* j-invariants have H^12 Delta'^(q - 1) = H'^12 Delta^(q - 1) over any      *)
(* field of prime characteristic q (EC_HASSE_INVARIANT_JINV_EQ, after        *)
(* EC_HASSE_INVARIANT_COV; its two helpers are local lemmas).                *)
(*                                                                           *)
(* The Deuring polynomial takes the value 1 at 0, over any ring              *)
(* (HASSE_POLY_EVAL_0, after HASSE_POLY_SEPARABLE).                          *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 10 theorems of this file are kept.   *)

needs "ANT/valuation_ring.ml";;
needs "Elliptic/supersing.ml";;
needs "FLT/artinlocal.ml";;

(* ------------------------------------------------------------------------- *)
(* The helpers (local lemmas): EC_DISC_ROOTS, the discriminant in terms of   *)
(* the roots; EC_COV_LEGENDRE_ROOTS, the change of variables to the Legendre *)
(* form; EC_LEGENDRE_JINV, the j-invariant of the Legendre curve;            *)
(* EC_LEGENDRE_VALUATION_UNITS, the units of v for a Legendre curve with     *)
(* j-invariant in v.                                                         *)
(* ------------------------------------------------------------------------- *)

let EC_LEGENDRE_FORM_VALUATION_SUBRING =
  let EC_DISC_ROOTS = prove
   (`!k a1 a2 a3 a4 a6 e1 e2 e3:A.
          field k /\ ~(ring_char k = 2) /\
          a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
          a3 IN ring_carrier k /\
          a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
          e1 IN ring_carrier k /\ e2 IN ring_carrier k /\
          e3 IN ring_carrier k /\
          ec_b2(k,a1,a2,a3,a4,a6) =
          ring_neg k (ring_mul k (ring_of_num k 4) (ring_add k e1
            (ring_add k e2 e3))) /\
          ec_b4(k,a1,a2,a3,a4,a6) =
          ring_mul k (ring_of_num k 2)
           (ring_add k (ring_mul k e1 e2)
                       (ring_add k (ring_mul k e1 e3) (ring_mul k e2 e3))) /\
          ec_b6(k,a1,a2,a3,a4,a6) =
          ring_neg k (ring_mul k (ring_of_num k 4) (ring_mul k e1
            (ring_mul k e2 e3)))
          ==> ec_disc(k,a1,a2,a3,a4,a6) =
              ring_mul k (ring_of_num k 16)
               (ring_pow k (ring_mul k (ring_sub k e1 e2)
                             (ring_mul k (ring_sub k e1 e3)
                               (ring_sub k e2 e3))) 2)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul k (ring_of_num k 4) (ec_disc(k,a1,a2,a3,a4,a6)) =
      ring_sub k
       (ring_add k
         (ring_mul k (ring_pow k (ec_b2(k,a1,a2,a3,a4,a6):A) 2) (ring_pow k
           (ec_b4(k,a1,a2,a3,a4,a6):A) 2))
         (ring_mul k (ring_of_num k 36) (ring_mul k (ec_b2(k,a1,a2,a3,a4,a6):A)
           (ring_mul k (ec_b4(k,a1,a2,a3,a4,a6):A)
             (ec_b6(k,a1,a2,a3,a4,a6):A)))))
       (ring_add k (ring_mul k (ring_pow k (ec_b2(k,a1,a2,a3,a4,a6):A) 3)
         (ec_b6(k,a1,a2,a3,a4,a6):A))
         (ring_add k (ring_mul k (ring_of_num k 32) (ring_pow k
           (ec_b4(k,a1,a2,a3,a4,a6):A) 3))
                     (ring_mul k (ring_of_num k 108) (ring_pow k
                       (ec_b6(k,a1,a2,a3,a4,a6):A) 2))))`
    MP_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC;
       ALL_TAC] THEN
    FIRST_X_ASSUM STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `2`] SSD_RING_OF_NUM_2POW) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    DISCH_TAC THEN MATCH_MP_TAC(ISPEC `k:A ring`
      INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
    EXISTS_TAC `ring_of_num (k:A ring) 4` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      REWRITE_TAC[RING_OF_NUM];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
      RING_CARRIER_TAC;
      ASM_REWRITE_TAC[] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC]) in
  let EC_COV_LEGENDRE_ROOTS = prove
   (`!k a1 a2 a3 a4 a6 e1 e2 e3 w:A.
          field k /\ ~(ring_char k = 2) /\
          a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
          a3 IN ring_carrier k /\
          a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
          e1 IN ring_carrier k /\ e2 IN ring_carrier k /\
          e3 IN ring_carrier k /\
          ec_b2(k,a1,a2,a3,a4,a6) =
          ring_neg k (ring_mul k (ring_of_num k 4) (ring_add k e1
            (ring_add k e2 e3))) /\
          ec_b4(k,a1,a2,a3,a4,a6) =
          ring_mul k (ring_of_num k 2)
           (ring_add k (ring_mul k e1 e2)
                       (ring_add k (ring_mul k e1 e3) (ring_mul k e2 e3))) /\
          ec_b6(k,a1,a2,a3,a4,a6) =
          ring_neg k (ring_mul k (ring_of_num k 4) (ring_mul k e1
            (ring_mul k e2 e3))) /\
          w IN ring_carrier k /\ ring_pow k w 2 = ring_sub k e2 e1 /\ ~(e2 = e1)
          ==> (w,e1,ring_div k (ring_neg k a1) (ring_of_num k 2),
               ring_div k (ring_neg k (ring_add k a3 (ring_mul k e1 a1)))
                          (ring_of_num k 2)) IN ec_covs k /\
              ec_cov(k,a1,a2,a3,a4,a6)
               (w,e1,ring_div k (ring_neg k a1) (ring_of_num k 2),
                ring_div k (ring_neg k (ring_add k a3 (ring_mul k e1 a1)))
                           (ring_of_num k 2)) =
              ec_legendre k (ring_div k (ring_sub k e3 e1) (ring_sub k e2 e1))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((w:A) = ring_0 (k:A ring))` ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `!(k:A ring) (w:A) (e1:A) (e2:A).
          ring_pow k w 2 = ring_sub k e2 e1 /\ ~(e2 = e1)
          ==> ~(w = ring_0 k)`)) THEN
      EXISTS_TAC `e1:A` THEN EXISTS_TAC `e2:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num (k:A ring) 2 = ring_0 k)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_TWO_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_sub (k:A ring) (e2:A) (e1:A) = ring_0 k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_EC_COVS] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      RING_CARRIER_TAC;
      ALL_TAC] THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t] FIELD_MUL_RINV) THEN
                        ANTS_TAC THENL
                         [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; DISCH_TAC])
     [`ring_of_num (k:A ring) 2`; `w:A`; `ring_sub (k:A ring) (e2:A)
       (e1:A)`] THEN
    SUBGOAL_THEN
     `ring_inv (k:A ring) (ring_of_num k 2) IN ring_carrier k /\
      ring_inv (k:A ring) (w:A) IN ring_carrier k /\
      ring_inv (k:A ring) (ring_sub k (e2:A) (e1:A)) IN ring_carrier k`
    MP_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
    REWRITE_TAC[ec_cov; ec_legendre; PAIR_EQ; ring_div] THEN
    REWRITE_TAC[MATCH_MP RING_INV_POW (ASSUME `(w:A) IN ring_carrier
      (k:A ring)`)] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_b2; ec_b4; ec_b6]) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    SPEC_TAC(`ring_inv (k:A ring) (ring_of_num k 2)`, `j2:A`) THEN
    SPEC_TAC(`ring_inv (k:A ring) (w:A)`, `jw:A`) THEN
    SPEC_TAC(`ring_inv (k:A ring) (ring_sub k (e2:A) (e1:A))`, `jd:A`) THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(LABEL_TAC "b2") THEN DISCH_THEN(LABEL_TAC "b4") THEN
    DISCH_THEN(LABEL_TAC "b6") THEN DISCH_THEN(LABEL_TAC "w2") THEN
    DISCH_THEN(LABEL_TAC "j2") THEN DISCH_THEN(LABEL_TAC "jw") THEN
    DISCH_THEN(LABEL_TAC "jd") THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_pow k (jw:A) 2 = jd /\ ring_pow k jw 4 = ring_pow k jd 2 /\
      ring_pow k jw 6 = ring_pow k jd 3`
    (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
     [MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC))
       ["b2"; "b4"; "b6"; "j2"] THEN
      RING_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "w2" (K ALL_TAC) THEN REMOVE_THEN "jw" (K ALL_TAC) THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC))
       ["b2"; "b4"; "b6"; "jd"] THEN
      RING_TAC;
      MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC)) ["b4"; "b6"] THEN
      RING_TAC;
      MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC))
       ["b2"; "b4"; "b6"; "jd"] THEN
      RING_TAC;
      REMOVE_THEN "b6" (K ALL_TAC) THEN RING_TAC;
      REMOVE_THEN "jd" (K ALL_TAC) THEN
      MATCH_MP_TAC(MESON[RING_MUL_LZERO; RING_POW]
       `!r x y:A. y IN ring_carrier r /\ x = ring_0 r
                  ==> ring_mul r x (ring_pow r y 3) = ring_0 r`) THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; RING_TAC]]) in
  let EC_LEGENDRE_VALUATION_UNITS =
    let EC_LEGENDRE_JINV = prove
     (`!k lam:A.
            field k /\ lam IN ring_carrier k /\
            ~(ec_disc(ec_legendre k lam) = ring_0 k)
            ==> ec_jinv(ec_legendre k lam) =
                ring_div k
                 (ring_mul k (ring_of_num k 256)
                   (ring_pow k (ring_add k (ring_sub k (ring_pow k lam 2) lam)
                     (ring_1 k)) 3))
                 (ring_mul k (ring_pow k lam 2) (ring_pow k (ring_sub k lam
                   (ring_1 k)) 2))`,
      X_GEN_TAC `f:A ring` THEN X_GEN_TAC `lam:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ec_jinv(ec_legendre (f:A ring) (lam:A)) =
        ring_div f (ring_pow f (ec_c4(ec_legendre f lam)) 3)
                   (ec_disc(ec_legendre f lam))`
      SUBST1_TAC THENL [REWRITE_TAC[ec_legendre; ec_jinv]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ec_c4(ec_legendre (f:A ring) (lam:A)) =
        ring_mul f (ring_of_num f 16)
         (ring_add f (ring_sub f (ring_pow f lam 2) lam) (ring_1 f)) /\
        ec_disc(ec_legendre f lam) =
        ring_mul f (ring_of_num f 16)
         (ring_mul f (ring_pow f lam 2) (ring_pow f (ring_sub f lam
           (ring_1 f)) 2))`
      (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
       [CONJ_TAC THEN
        REWRITE_TAC[ec_legendre; ec_c4; ec_disc; ec_b2; ec_b4; ec_b6;
          ec_b8] THEN
        CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN RING_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ASM_CASES_TAC
       `ring_mul f (ring_pow f (lam:A) 2)
         (ring_pow f (ring_sub f lam (ring_1 (f:A ring))) 2) = ring_0 f` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM] THEN DISCH_TAC THEN
      MAP_EVERY (fun t -> MP_TAC(ISPECL [`f:A ring`; t] FIELD_MUL_RINV) THEN
                          ANTS_TAC THENL
                           [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; DISCH_TAC])
       [`ring_mul f (ring_of_num f 16)
          (ring_mul f (ring_pow f (lam:A) 2)
            (ring_pow f (ring_sub f lam (ring_1 (f:A ring))) 2))`;
        `ring_mul f (ring_pow f (lam:A) 2)
          (ring_pow f (ring_sub f lam (ring_1 (f:A ring))) 2)`] THEN
      REWRITE_TAC[ring_div] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `!f x y i1 i2:A.
          ring_mul f (ring_mul f (ring_of_num f 16) y) i1 = ring_1 f /\
          ring_mul f y i2 = ring_1 f
          ==> ring_mul f (ring_pow f (ring_mul f (ring_of_num f 16) x) 3) i1 =
              ring_mul f (ring_mul f (ring_of_num f 256) (ring_pow f x 3))
                i2`)) THEN
      EXISTS_TAC `ring_mul f (ring_pow f (lam:A) 2)
                   (ring_pow f (ring_sub f lam (ring_1 (f:A ring))) 2)` THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC) in
    prove
     (`!k v lam:A.
            valuation_subring k v /\ ~(ring_char k = 2) /\
            ring_inv k (ring_of_num k 2) IN v /\
            lam IN ring_carrier k /\ ~(ec_disc(ec_legendre k lam) = ring_0 k) /\
            ec_jinv(ec_legendre k lam) IN v
            ==> lam IN v /\ ~(lam = ring_0 k) /\ ring_inv k lam IN v /\
                ring_sub k (ring_1 k) lam IN v /\
                ~(ring_sub k (ring_1 k) lam = ring_0 k) /\
                ring_inv k (ring_sub k (ring_1 k) lam) IN v /\
                ec_disc(ec_legendre k lam) IN v /\
                ~(ec_disc(ec_legendre k lam) = ring_0 k) /\
                ring_inv k (ec_disc(ec_legendre k lam)) IN v`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
        [valuation_subring]) THEN
      SUBGOAL_THEN
       `~(ring_mul (k:A ring) (ring_of_num k 16)
           (ring_mul k (ring_pow k (lam:A) 2)
             (ring_pow k (ring_sub k lam (ring_1 k)) 2)) = ring_0 k) /\
        ~(ring_mul (k:A ring) (ring_pow k (lam:A) 2)
           (ring_pow k (ring_sub k lam (ring_1 k)) 2) = ring_0 k) /\
        ~((lam:A) = ring_0 (k:A ring)) /\
        ~(ring_sub (k:A ring) (ring_1 k) (lam:A) = ring_0 k)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `~(ec_disc(ec_legendre (k:A ring) (lam:A)) = ring_0 k)` THEN
        REWRITE_TAC[ec_legendre; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
        CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN RING_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ec_disc(ec_legendre (k:A ring) (lam:A)) =
        ring_mul k (ring_of_num k 16)
         (ring_mul k (ring_pow k lam 2) (ring_pow k (ring_sub k lam
           (ring_1 k)) 2))`
      SUBST1_TAC THENL
       [REWRITE_TAC[ec_legendre; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
        CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN RING_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `~(ring_of_num (k:A ring) 2 = ring_0 k)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_TWO_NZ]; ALL_TAC] THEN
      MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t] FIELD_MUL_RINV) THEN
                          ANTS_TAC THENL
                           [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; DISCH_TAC])
       [`ring_of_num (k:A ring) 2`; `lam:A`; `ring_sub (k:A ring) (ring_1 k)
         (lam:A)`;
        `ring_mul (k:A ring) (ring_pow k (lam:A) 2)
          (ring_pow k (ring_sub k lam (ring_1 k)) 2)`;
        `ring_mul (k:A ring) (ring_of_num k 16)
          (ring_mul k (ring_pow k (lam:A) 2)
            (ring_pow k (ring_sub k lam (ring_1 k)) 2))`] THEN
      SUBGOAL_THEN
       `ring_inv (k:A ring)
         (ring_mul k (ring_of_num k 16)
           (ring_mul k (ring_pow k (lam:A) 2)
             (ring_pow k (ring_sub k lam (ring_1 k)) 2))) =
        ring_mul k (ring_pow k (ring_inv k (ring_of_num k 2)) 4)
         (ring_mul k (ring_pow k (ring_inv k lam) 2)
           (ring_pow k (ring_inv k (ring_sub k (ring_1 k) lam)) 2)) /\
        ring_inv (k:A ring) (lam:A) =
        ring_add k
         (ring_mul k (ring_pow k (ring_inv k (ring_of_num k 2)) 8)
           (ring_mul k (ec_jinv(ec_legendre k lam))
             (ring_mul k lam (ring_pow k (ring_sub k (ring_1 k) lam) 2))))
         (ring_mul k (ring_sub k (ring_1 k) lam)
           (ring_add k
             (ring_pow k (ring_add k (ring_sub k (ring_pow k lam 2) lam)
               (ring_1 k)) 2)
             (ring_add k (ring_add k (ring_sub k (ring_pow k lam 2) lam)
               (ring_1 k))
                         (ring_1 k)))) /\
        ring_inv (k:A ring) (ring_sub k (ring_1 k) (lam:A)) =
        ring_add k
         (ring_mul k (ring_pow k (ring_inv k (ring_of_num k 2)) 8)
           (ring_mul k (ec_jinv(ec_legendre k lam))
             (ring_mul k (ring_pow k lam 2) (ring_sub k (ring_1 k) lam))))
         (ring_mul k lam
           (ring_add k
             (ring_pow k (ring_add k (ring_sub k (ring_pow k lam 2) lam)
               (ring_1 k)) 2)
             (ring_add k (ring_add k (ring_sub k (ring_pow k lam 2) lam)
               (ring_1 k))
                         (ring_1 k)))) /\
        ring_add (k:A ring)
         (ring_mul k (ring_pow k (ring_inv k (ring_of_num k 2)) 8)
           (ring_mul k (ec_jinv(ec_legendre k (lam:A)))
             (ring_mul k (ring_inv k lam)
               (ring_pow k (ring_sub k (ring_1 k) (ring_inv k lam)) 2))))
         (ring_mul k (ring_sub k (ring_1 k) (ring_inv k lam))
           (ring_add k
             (ring_pow k (ring_add k (ring_sub k (ring_1 k) (ring_inv k lam))
                                     (ring_pow k (ring_inv k lam) 2)) 2)
             (ring_add k (ring_add k (ring_sub k (ring_1 k) (ring_inv k lam))
                                     (ring_pow k (ring_inv k lam) 2))
                         (ring_1 k)))) = lam`
      MP_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `lam:A`] EC_LEGENDRE_JINV) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        SUBGOAL_THEN
         `ring_inv (k:A ring) (ring_of_num k 2) IN ring_carrier k /\
          ring_inv (k:A ring) (lam:A) IN ring_carrier k /\
          ring_inv (k:A ring) (ring_sub k (ring_1 k) (lam:A))
            IN ring_carrier k /\
          ring_inv (k:A ring) (ring_mul k (ring_pow k (lam:A) 2)
            (ring_pow k (ring_sub k lam (ring_1 k)) 2)) IN ring_carrier k /\
          ring_inv (k:A ring) (ring_mul k (ring_of_num k 16)
            (ring_mul k (ring_pow k (lam:A) 2)
              (ring_pow k (ring_sub k lam (ring_1 k)) 2))) IN ring_carrier k`
        MP_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
        REWRITE_TAC[ring_div] THEN
        REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
        SPEC_TAC(`ring_inv (k:A ring) (ring_of_num k 2)`, `j2:A`) THEN
        SPEC_TAC(`ring_inv (k:A ring) (lam:A)`, `jl:A`) THEN
        SPEC_TAC(`ring_inv (k:A ring) (ring_sub k (ring_1 k) (lam:A))`,
          `jn:A`) THEN
        SPEC_TAC(`ring_inv (k:A ring) (ring_mul k (ring_pow k (lam:A) 2)
                   (ring_pow k (ring_sub k lam (ring_1 k)) 2))`, `jd:A`) THEN
        SPEC_TAC(`ring_inv (k:A ring) (ring_mul k (ring_of_num k 16)
                   (ring_mul k (ring_pow k (lam:A) 2)
                     (ring_pow k (ring_sub k lam (ring_1 k)) 2)))`, `je:A`) THEN
        REPEAT STRIP_TAC THENL
         [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
           `!(k:A ring) (lam:A) (je:A) (j2:A) (jl:A) (jn:A).
              ring_mul k (ring_of_num k 2) j2 = ring_1 k /\
              ring_mul k lam jl = ring_1 k /\
              ring_mul k (ring_sub k (ring_1 k) lam) jn = ring_1 k /\
              ring_mul k (ring_mul k (ring_of_num k 16)
                (ring_mul k (ring_pow k lam 2)
                  (ring_pow k (ring_sub k lam (ring_1 k)) 2))) je = ring_1 k
              ==> je = ring_mul k (ring_pow k j2 4)
                        (ring_mul k (ring_pow k jl 2) (ring_pow k jn 2))`)) THEN
          EXISTS_TAC `lam:A` THEN ASM_REWRITE_TAC[];
          RING_TAC; RING_TAC; RING_TAC];
        ALL_TAC] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
      SUBGOAL_THEN `(lam:A) IN v` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `lam:A`) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
        REPEAT(FIRST [CONJ_TAC; MATCH_MP_TAC IN_SUBRING_ADD;
                      MATCH_MP_TAC IN_SUBRING_MUL; MATCH_MP_TAC IN_SUBRING_SUB;
                      MATCH_MP_TAC IN_SUBRING_POW; MATCH_MP_TAC IN_SUBRING_NUM;
                      MATCH_MP_TAC IN_SUBRING_1; FIRST_ASSUM ACCEPT_TAC]);
        ALL_TAC] THEN
      REPEAT(FIRST [CONJ_TAC; MATCH_MP_TAC IN_SUBRING_ADD;
                    MATCH_MP_TAC IN_SUBRING_MUL; MATCH_MP_TAC IN_SUBRING_SUB;
                    MATCH_MP_TAC IN_SUBRING_POW; MATCH_MP_TAC IN_SUBRING_NUM;
                    MATCH_MP_TAC IN_SUBRING_1; FIRST_ASSUM ACCEPT_TAC])) in
  prove
   (`!k v a1 a2 a3 a4 a6 e1 e2 e3 w:A.
          valuation_subring k v /\ ~(ring_char k = 2) /\
          ring_inv k (ring_of_num k 2) IN v /\
          a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
          a3 IN ring_carrier k /\
          a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
          ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
          ec_jinv(k,a1,a2,a3,a4,a6) IN v /\
          e1 IN ring_carrier k /\ e2 IN ring_carrier k /\
          e3 IN ring_carrier k /\
          ec_b2(k,a1,a2,a3,a4,a6) =
          ring_neg k (ring_mul k (ring_of_num k 4) (ring_add k e1
            (ring_add k e2 e3))) /\
          ec_b4(k,a1,a2,a3,a4,a6) =
          ring_mul k (ring_of_num k 2)
           (ring_add k (ring_mul k e1 e2)
                       (ring_add k (ring_mul k e1 e3) (ring_mul k e2 e3))) /\
          ec_b6(k,a1,a2,a3,a4,a6) =
          ring_neg k (ring_mul k (ring_of_num k 4) (ring_mul k e1
            (ring_mul k e2 e3))) /\
          w IN ring_carrier k /\ ring_pow k w 2 = ring_sub k e2 e1
          ==> ?lam. lam = ring_div k (ring_sub k e3 e1) (ring_sub k e2 e1) /\
                    lam IN v /\ ~(lam = ring_0 k) /\ ring_inv k lam IN v /\
                    ring_sub k (ring_1 k) lam IN v /\
                    ~(ring_sub k (ring_1 k) lam = ring_0 k) /\
                    ring_inv k (ring_sub k (ring_1 k) lam) IN v /\
                    ec_disc(ec_legendre k lam) IN v /\
                    ~(ec_disc(ec_legendre k lam) = ring_0 k) /\
                    ring_inv k (ec_disc(ec_legendre k lam)) IN v /\
                    (w,e1,ring_div k (ring_neg k a1) (ring_of_num k 2),
                     ring_div k (ring_neg k (ring_add k a3 (ring_mul k e1 a1)))
                                (ring_of_num k 2)) IN ec_covs k /\
                    ec_cov(k,a1,a2,a3,a4,a6)
                     (w,e1,ring_div k (ring_neg k a1) (ring_of_num k 2),
                      ring_div k (ring_neg k (ring_add k a3 (ring_mul k e1 a1)))
                                 (ring_of_num k 2)) =
                    ec_legendre k lam`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [valuation_subring] th))) THEN
    SUBGOAL_THEN `~(e2:A = e1)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `e1:A`; `e2:A`; `e3:A`] EC_DISC_ROOTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `~(ring_mul (k:A ring) (ring_of_num k 16)
           (ring_pow k (ring_mul k (ring_sub k (e1:A) e1)
                        (ring_mul k (ring_sub k e1 (e3:A))
                          (ring_sub k e1 e3))) 2) =
          ring_0 k)` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
      MP_TAC(ISPECL [`k:A ring`; `e1:A`; `e3:A`] (RING_RULE
       `!(k:A ring) (x:A) (z:A).
          ring_mul k (ring_of_num k 16)
           (ring_pow k (ring_mul k (ring_sub k x x)
                        (ring_mul k (ring_sub k x z) (ring_sub k x z))) 2) =
          ring_0 k`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `e1:A`; `e2:A`; `e3:A`; `w:A`] EC_COV_LEGENDRE_ROOTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_EC_COVS]) THEN
    SUBGOAL_THEN
     `ring_div (k:A ring) (ring_sub k (e3:A) e1) (ring_sub k (e2:A) e1) IN
      ring_carrier k`
    ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `w:A`; `e1:A`;
      `ring_div (k:A ring) (ring_neg k (a1:A)) (ring_of_num k 2)`;
      `ring_div (k:A ring) (ring_neg k (ring_add k (a3:A) (ring_mul k
        (e1:A) a1)))
                (ring_of_num k 2)`;
      `ring_0 (k:A ring)`;
      `ring_neg (k:A ring) (ring_add k (ring_1 k)
        (ring_div k (ring_sub k (e3:A) e1) (ring_sub k (e2:A) e1)))`;
      `ring_0 (k:A ring)`;
      `ring_div (k:A ring) (ring_sub k (e3:A) e1) (ring_sub k (e2:A) e1)`;
      `ring_0 (k:A ring)`] EC_COV_DISC_NZ) THEN
    ASM_REWRITE_TAC[GSYM ec_legendre] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `w:A`; `e1:A`;
      `ring_div (k:A ring) (ring_neg k (a1:A)) (ring_of_num k 2)`;
      `ring_div (k:A ring) (ring_neg k (ring_add k (a3:A) (ring_mul k
        (e1:A) a1)))
                (ring_of_num k 2)`] EC_COV_JINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->bool`;
      `ring_div (k:A ring) (ring_sub k (e3:A) e1) (ring_sub k (e2:A) e1)`]
     EC_LEGENDRE_VALUATION_UNITS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC
     `ring_div (k:A ring) (ring_sub k (e3:A) e1) (ring_sub k (e2:A) e1)` THEN
    ASM_REWRITE_TAC[]);;

(* The j-invariant of the Legendre curve is 2^8 (t^2 - t + 1)^3 / (t^2 (t -  *)
(* 1)^2).                                                                    *)
let EC_LEGENDRE_CURVE_JINV = prove
 (`!(f:A ring) lam.
     field f /\ lam IN ring_carrier f
     ==> ec_jinv(ec_legendre f lam) =
         ring_div f
          (ring_mul f (ring_of_num f 256)
            (ring_pow f
              (ring_add f (ring_sub f (ring_pow f lam 2) lam) (ring_1 f)) 3))
          (ring_mul f (ring_pow f lam 2)
            (ring_pow f (ring_sub f lam (ring_1 f)) 2))`,
  X_GEN_TAC `f:A ring` THEN X_GEN_TAC `lam:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_jinv(ec_legendre (f:A ring) (lam:A)) =
    ring_div f (ring_pow f (ec_c4(ec_legendre f lam)) 3)
               (ec_disc(ec_legendre f lam))`
  SUBST1_TAC THENL [REWRITE_TAC[ec_legendre; ec_jinv]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_c4(ec_legendre (f:A ring) (lam:A)) =
    ring_mul f (ring_of_num f 16)
     (ring_add f (ring_sub f (ring_pow f lam 2) lam) (ring_1 f)) /\
    ec_disc(ec_legendre f lam) =
    ring_mul f (ring_of_num f 16)
     (ring_mul f (ring_pow f lam 2) (ring_pow f (ring_sub f lam
       (ring_1 f)) 2))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN
    REWRITE_TAC[ec_legendre; ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN RING_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d = ring_mul f (ring_pow f (lam:A) 2)
                   (ring_pow f (ring_sub f lam (ring_1 f)) 2)` THEN
  ABBREV_TAC `l = ring_add f (ring_sub f (ring_pow f (lam:A) 2) lam)
                   (ring_1 f)` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier f /\ (l:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["d"; "l"] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  ASM_CASES_TAC `ring_of_num f 16 = ring_0 (f:A ring)` THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `!f l i j:A.
        ring_of_num f 16 = ring_0 f
        ==> ring_mul f (ring_pow f (ring_mul f (ring_of_num f 16) l) 3) i =
            ring_mul f (ring_mul f (ring_of_num f 256) (ring_pow f l 3)) j`))
    THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `d = ring_0 (f:A ring)` THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO; RING_INV_0; RING_OF_NUM; RING_POW;
                 RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_mul f (ring_of_num f 16) d = ring_0 (f:A ring))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                  RING_OF_NUM];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`f:A ring`; t] FIELD_MUL_RINV) THEN
                      ANTS_TAC THENL
                       [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; DISCH_TAC])
   [`ring_mul f (ring_of_num f 16) (d:A)`; `d:A`] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
   `!f x y i1 i2:A.
      ring_mul f (ring_mul f (ring_of_num f 16) y) i1 = ring_1 f /\
      ring_mul f y i2 = ring_1 f
      ==> ring_mul f (ring_pow f (ring_mul f (ring_of_num f 16) x) 3) i1 =
          ring_mul f (ring_mul f (ring_of_num f 256) (ring_pow f x 3))
            i2`)) THEN
  EXISTS_TAC `d:A` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Hasse invariant. EC_HASSE_INVARIANT_EC_HASSE, the bridge to ec_hasse; *)
(* EC_HASSE_INVARIANT_MAP, the image under a ring homomorphism;              *)
(* EC_HASSE_INVARIANT_LEGENDRE (ring form); EC_HASSE_INVARIANT_COV;          *)
(* HASSE_POLY_SEPARABLE; EC_HASSE_INVARIANT_DUAL_LIFT, whose helpers are     *)
(* local lemmas.                                                             *)
(* ------------------------------------------------------------------------- *)

let ec_hasse_invariant = define
`ec_hasse_invariant q (f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        coeff (q - 1)
         (ring_pow (poly_ring f (:1))
           (ring_add (poly_ring f (:1))
             (ring_mul (poly_ring f (:1)) (poly_const f (ring_of_num f 4))
                       (ring_pow (poly_ring f (:1)) (poly_var f one) 3))
             (ring_add (poly_ring f (:1))
               (ring_mul (poly_ring f (:1))
                         (poly_const f (ec_b2(f,a1,a2,a3,a4,a6)))
                         (ring_pow (poly_ring f (:1)) (poly_var f one) 2))
               (ring_add (poly_ring f (:1))
                 (ring_mul (poly_ring f (:1))
                   (poly_const f
                     (ring_mul f (ring_of_num f 2) (ec_b4(f,a1,a2,a3,a4,a6))))
                   (poly_var f one))
                 (poly_const f (ec_b6(f,a1,a2,a3,a4,a6))))))
           ((q - 1) DIV 2))`;;

let EC_HASSE_INVARIANT_MAP =
  let CTHS = [POLY_CONST; POLY_VAR_UNIV; RING_OF_NUM; RING_ADD; RING_MUL;
      RING_POW] in
  let CTAC = REPEAT(((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL) THEN
      CONJ_TAC) ORELSE
                    MATCH_MP_TAC RING_POW) THEN ASM_SIMP_TAC CTHS in
  let CARR_TAC = W(fun (asl,w) ->
    let ts = find_terms (fun t -> try let h,args = strip_comb t in
      mem (fst(dest_const h)) ["ring_add";"ring_mul";"ring_pow"] && length args
          = 3 with _ -> false) (rand w) in
    let gs = map (fun t -> mk_icomb(mk_icomb(`(IN):A->(A->bool)->bool`,t),
                                    mk_icomb(`ring_carrier:A ring->A->bool`,
                                        hd(snd(strip_comb t))))) ts in
    MAP_EVERY (fun g -> (SUBGOAL_THEN g ASSUME_TAC THENL [CTAC THEN NO_TAC;
        ALL_TAC]) ORELSE ALL_TAC) gs) in
  prove
   (`!q k k' (h:A->B) a1 a2 a3 a4 a6.
        ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ec_hasse_invariant q (k',h a1,h a2,h a3,h a4,h a6) =
            h(ec_hasse_invariant q (k,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o ISPEC `(:1)` o MATCH_MP
      RING_HOMOMORPHISM_POLY_RINGS) THEN
  SUBGOAL_THEN
   `ec_b2(k,a1,a2,a3,a4,a6) IN ring_carrier k /\ ec_b4(k,a1,a2,a3,a4,a6) IN
       ring_carrier k /\
    ec_b6(k,a1,a2,a3,a4,a6) IN ring_carrier (k:A ring)` STRIP_ASSUME_TAC THENL
  [REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN REPEAT CONJ_TAC THEN CTAC; ALL_TAC]
      THEN
  SUBGOAL_THEN
   `(h:A->B)(ec_b2(k,a1,a2,a3,a4,a6)) = ec_b2(k',h a1,h a2,h a3,h a4,h a6) /\
    h(ec_b4(k,a1,a2,a3,a4,a6)) = ec_b4(k',h a1,h a2,h a3,h a4,h a6) /\
    h(ec_b6(k,a1,a2,a3,a4,a6)) = ec_b6(k',h a1,h a2,h a3,h a4,h a6)`
        STRIP_ASSUME_TAC THENL
  [REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN
   MP_TAC(ASSUME `ring_homomorphism(k,k') (h:A->B)`) THEN
   DISCH_THEN(fun th -> ASM_SIMP_TAC(map (fun l -> MATCH_MP l th)
     [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW;
         RING_HOMOMORPHISM_RING_OF_NUM] @
     [RING_ADD; RING_MUL; RING_POW; RING_OF_NUM]));
   ALL_TAC] THEN
  REWRITE_TAC[ec_hasse_invariant] THEN
  SUBGOAL_THEN `!d (p:(1->num)->A). (h:A->B)(coeff d p) = coeff d (h o p)` (fun
      th -> REWRITE_TAC[th]) THENL
  [REWRITE_TAC[coeff] THEN BETA_TAC THEN REWRITE_TAC[o_THM]; ALL_TAC] THEN
  AP_TERM_TAC THEN CARR_TAC THEN
  MP_TAC(ASSUME `ring_homomorphism(poly_ring k (:1),poly_ring k' (:1)) (\p.
      (h:A->B) o p)`) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC(map (fun l -> BETA_RULE(MATCH_MP l th))
     [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW] @
         CTHS)) THEN
  MP_TAC(ASSUME `ring_homomorphism(k,k') (h:A->B)`) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC(map (fun l -> MATCH_MP l th)
     [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_RING_OF_NUM] @
     map (fun l -> REWRITE_RULE[th] (ISPECL [`k:A ring`; `k':B ring`; `h:A->B`]
         l))
       [POLY_COMPOSE_HOMOMORPHISM_CONST; POLY_COMPOSE_HOMOMORPHISM_VAR] @
           [RING_OF_NUM; RING_MUL])));;

let EC_HASSE_INVARIANT_LEGENDRE =
  let RINGW = W(fun (_,w) -> let th = RING_RULE w in
    if is_imp(concl th) then
      MATCH_MP_TAC th THEN
      ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_POW; RING_OF_NUM; RING_0;
          RING_1]
    else MATCH_ACCEPT_TAC th) in
  let LFAC = RING_RULE
   `ring_add r (ring_mul r c (ring_pow r x 3))
     (ring_add r (ring_mul r (ring_mul r c y) (ring_pow r x 2))
       (ring_add r (ring_mul r (ring_mul r c z) x) (ring_mul r c w))) =
    ring_mul r c (ring_add r (ring_pow r x 3)
     (ring_add r (ring_mul r y (ring_pow r x 2))
       (ring_add r (ring_mul r z x) (w:(1->num)->A))))` in
  let LMUL = prove
   (`!(f:A ring) c p d.
        c IN ring_carrier f /\ p IN ring_carrier(poly_ring f (:1))
        ==> coeff d (ring_mul (poly_ring f (:1)) (poly_const f c) p) =
            ring_mul f c (coeff d p)`,
    REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN
    MESON_TAC[COEFF_POLY_LMUL; RING_POLYNOMIAL_IMP_POWERSERIES]) in
  let LPOW4 = prove
   (`!(f:A ring) d m x.
        x IN ring_carrier(poly_ring f (:1))
        ==> coeff d (ring_pow (poly_ring f (:1))
                      (ring_mul (poly_ring f (:1))
                        (poly_const f (ring_of_num f 4)) x) m) =
            ring_mul f (ring_pow f (ring_of_num f 4) m)
                       (coeff d (ring_pow (poly_ring f (:1)) x m))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_POW; POLY_CONST; RING_OF_NUM] THEN
    MP_TAC(ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th); RING_OF_NUM]) THEN
    ASM_SIMP_TAC[LMUL; RING_POW; RING_OF_NUM]) in
  let LODD = prove
   (`!q. ODD q ==> q - 1 = (q - 1) DIV 2 + (q - 1) DIV 2`,
    REWRITE_TAC[ODD_EXISTS] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH_RULE `SUC(2 * m) - 1 = 2 * m`] THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ARITH_TAC) in
  let LAC = prove
   (`!r a b c:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_mul r a (ring_mul r b c) = ring_mul r (ring_mul r b a) c`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let LCUB = prove
   (`!(f:A ring) lam m.
        lam IN ring_carrier f
        ==> coeff (m + m)
             (ring_pow (poly_ring f (:1))
               (ec_cubic(f,ring_0 f,ring_neg f (ring_add f (ring_1 f) lam),
                         ring_0 f,lam,ring_0 f)) m) =
            ring_mul f (ring_pow f (ring_neg f (ring_1 f)) m)
             (ring_sum f (0..m)
               (\i. ring_mul f (ring_of_num f (binom(m,i) EXP 2))
                               (ring_pow f lam i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_cubic(f,ring_0 f,ring_neg f (ring_add f (ring_1 f) lam),ring_0 f,lam,
             ring_0 f) =
    ring_mul (poly_ring f (:1)) (poly_var f one)
     (ring_mul (poly_ring f (:1))
       (ring_sub (poly_ring f (:1)) (poly_var f one)
                 (ring_1 (poly_ring f (:1))))
       (ring_sub (poly_ring f (:1)) (poly_var (f:A ring) one)
                 (poly_const f (lam:A))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[ec_cubic] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th;
                   MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_0 th;
                   MATCH_MP RING_HOMOMORPHISM_1 th; RING_1; RING_ADD]) THEN
    MATCH_MP_TAC SSC_CUBIC_RING THEN
    ASM_REWRITE_TAC[POLY_VAR_UNIV; POLY_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_MUL; RING_SUB; POLY_VAR_UNIV; POLY_CONST;
               RING_1] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; GSYM POLY_CONST_1] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> ring_powerseries f
             (poly_pow f (poly_sub f (poly_var f one) (poly_const f c))
                       m:(1->num)->A)`
  ASSUME_TAC THENL
   [SIMP_TAC[RING_POWERSERIES_POW; RING_POWERSERIES_SUB;
             RING_POWERSERIES_VAR; RING_POWERSERIES_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COEFF_POLY_VARPOW_MUL; RING_POWERSERIES_MUL; RING_1;
               ARITH_RULE `~(m + m < m:num)`;
               ARITH_RULE `(m + m) - m:num = m`] THEN
  REWRITE_TAC[COEFF_POLY_MUL] THEN
  ASM_SIMP_TAC[SSC_COEFF_X_MINUS_POW; RING_1] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_NEG; RING_1; FINITE_NUMSEG; RING_MUL;
                 RING_OF_NUM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `m - a <= m:num`; BINOM_SYM;
               ARITH_RULE `a <= m ==> m - (m - a) = a:num`] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_of_num f (binom(m,a)):A`; `lam:A`;
                 `m - a:num`; `a:num`] SSC_SIGN_RING) THEN
  ASM_SIMP_TAC[RING_OF_NUM; SUB_ADD; RING_OF_NUM_EXP]) in
  prove
   (`!q f lam:A.
        ODD q /\ lam IN ring_carrier f
        ==> ec_hasse_invariant q (ec_legendre f lam) =
            ring_mul f
             (ring_pow f (ring_neg f (ring_of_num f 4)) ((q - 1) DIV 2))
             (ring_sum f (0..(q - 1) DIV 2)
               (\i. ring_mul f (ring_of_num f (binom((q - 1) DIV 2,i) EXP 2))
                               (ring_pow f lam i)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_legendre; ec_hasse_invariant; ec_b2; ec_b4; ec_b6] THEN
  SUBGOAL_THEN
   `ring_add f (ring_pow f (ring_0 f) 2)
      (ring_mul f (ring_of_num f 4) (ring_neg f (ring_add f (ring_1 f) lam))) =
      ring_mul f (ring_of_num f 4) (ring_neg f (ring_add f (ring_1 f) (lam:A)))
          /\
    ring_mul f (ring_of_num f 2)
     (ring_add f (ring_mul f (ring_of_num f 2) lam) (ring_mul f (ring_0 f)
         (ring_0 f))) =
      ring_mul f (ring_of_num f 4) (lam:A) /\
    ring_add f (ring_pow f (ring_0 f) 2) (ring_mul f (ring_of_num f 4) (ring_0
        f)) =
      ring_mul f (ring_of_num f 4) (ring_0 f:A)`
  (fun th -> REWRITE_TAC[th]) THENL
  [REPEAT CONJ_TAC THEN RINGW; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      RING_OF_NUM;
    RING_NEG; RING_ADD; RING_1; RING_0]) THEN
  ASM_SIMP_TAC[LFAC; POLY_CONST; POLY_VAR_UNIV; RING_POW; RING_MUL; RING_ADD;
    RING_OF_NUM; RING_NEG; RING_1; RING_0] THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) LPOW4 (lhand w))) THEN
  ANTS_TAC THENL
  [REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL) THEN CONJ_TAC)
      THEN
   ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV; RING_POW; RING_OF_NUM; RING_NEG;
     RING_ADD; RING_1; RING_0];
   DISCH_THEN SUBST1_TAC] THEN
  ABBREV_TAC `m = (q - 1) DIV 2` THEN
  SUBGOAL_THEN `q - 1 = m + m` SUBST1_TAC THENL
  [EXPAND_TAC "m" THEN MATCH_MP_TAC LODD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REWRITE_RULE[ec_cubic] LCUB] THEN
  SUBGOAL_THEN
   `ring_neg f (ring_of_num f 4) = ring_mul f (ring_neg f (ring_1 f))
       (ring_of_num f 4):A`
  SUBST1_TAC THENL [RINGW; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_NEG; RING_1; RING_OF_NUM] THEN
  MATCH_MP_TAC LAC THEN
  ASM_SIMP_TAC[RING_SUM; RING_POW; RING_NEG; RING_1; RING_OF_NUM]);;

let EC_HASSE_INVARIANT_COV =
  let uc_LBIN = prove
   (`!q j. prime q /\ q - 1 < j /\ j <= 2 * q - 2 ==> q divides binom(j,q - 1)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    MP_TAC(SPECL [`j - (q - 1)`; `q - 1`] BINOM_FACT) THEN
    ASM_SIMP_TAC[ARITH_RULE `q - 1 < j ==> j - (q - 1) + q - 1 = j`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `q divides FACT j` MP_TAC THENL
     [ASM_SIMP_TAC[DIVIDES_FACT_PRIME] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `~(q divides FACT(j - (q - 1))) /\ ~(q divides FACT(q - 1))`
    MP_TAC THENL
     [ASM_SIMP_TAC[DIVIDES_FACT_PRIME] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[PRIME_DIVPROD]) in
  let uc_LAC2 = prove
   (`!r c x y w:A.
       c IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
       w IN ring_carrier r
       ==> ring_mul r c (ring_mul r (ring_mul r x w) y) =
           ring_mul r (ring_mul r c (ring_mul r x y)) w`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let uc_LZK = prove
   (`!(f:A ring) a b j.
       a IN ring_carrier f /\ b IN ring_carrier f
       ==> ring_pow (poly_ring f (:1))
             (ring_add (poly_ring f (:1))
               (ring_mul (poly_ring f (:1)) (poly_const f a) (poly_var f one))
               (poly_const f b)) j =
           ring_sum (poly_ring f (:1)) (0..j)
            (\k. ring_mul (poly_ring f (:1))
                  (poly_const f (ring_mul f (ring_of_num f (binom(j,k)))
                                  (ring_mul f (ring_pow f a k) (ring_pow f b (j
                                      - k)))))
                  (ring_pow (poly_ring f (:1)) (poly_var f one) k))`,
    REPEAT STRIP_TAC THEN
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
      (ISPEC `poly_ring (f:A ring) (:1)` RING_BINOMIAL_THEOREM) (lhand w))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; POLY_CONST; POLY_VAR_UNIV];
        DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
          th;
      RING_MUL; RING_POW; RING_OF_NUM]) THEN
    ASM_SIMP_TAC[RING_MUL_POW; POLY_CONST; POLY_VAR_UNIV] THEN
    MATCH_MP_TAC uc_LAC2 THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_POW; POLY_CONST; POLY_VAR_UNIV]) in
  let uc_LCZ = prove
   (`!(f:A ring) a b j d.
       a IN ring_carrier f /\ b IN ring_carrier f
       ==> coeff d (ring_pow (poly_ring f (:1))
                     (ring_add (poly_ring f (:1))
                       (ring_mul (poly_ring f (:1)) (poly_const f a) (poly_var
                           f one))
                       (poly_const f b)) j) =
           if d <= j
           then ring_mul f (ring_of_num f (binom(j,d)))
                           (ring_mul f (ring_pow f a d) (ring_pow f b (j - d)))
           else ring_0 f`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[uc_LZK] THEN
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) SSC_COEFF_SUM (lhand w)))
        THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW];
      DISCH_THEN SUBST1_TAC THEN SIMP_TAC[]]) in
  let uc_LSIG =
    let LPOLY = prove
     (`!(f:A ring) x. x IN ring_carrier(poly_ring f (:1)) ==> ring_polynomial f
         x`,
      REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN (MESON_TAC[] ORELSE
          SIMP_TAC[])) in
    let LCO = prove
     (`!(f:A ring) p i. p IN ring_carrier(poly_ring f (:1)) ==> coeff i p IN
         ring_carrier f`,
      MESON_TAC[LPOLY; COEFF_IN_CARRIER; COEFF_IN_CARRIER_ALT;
          RING_POLYNOMIAL_IMP_POWERSERIES]) in
    let LMUL = prove
     (`!(f:A ring) c p d.
          c IN ring_carrier f /\ p IN ring_carrier(poly_ring f (:1))
          ==> coeff d (ring_mul (poly_ring f (:1)) (poly_const f c) p) =
              ring_mul f c (coeff d p)`,
      REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN
      MESON_TAC[COEFF_POLY_LMUL; RING_POLYNOMIAL_IMP_POWERSERIES]) in
    let LZP = prove
     (`!(f:A ring) a b n. a IN ring_carrier f /\ b IN ring_carrier f
         ==> ring_pow (poly_ring f (:1))
              (ring_add (poly_ring f (:1))
                (ring_mul (poly_ring f (:1)) (poly_const f a) (poly_var f one))
                (poly_const f b)) n IN ring_carrier (poly_ring f (:1))`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_POW THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; POLY_CONST; POLY_VAR_UNIV]) in
    let RINGW2 = W(fun (_,w) -> let th = RING_RULE w in
      if is_imp(concl th) then
        MATCH_MP_TAC th THEN ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_POW; RING_0;
            RING_1; LCO]
      else MATCH_ACCEPT_TAC th) in
    prove
    (`!(f:A ring) q a b p.
       prime q /\ ring_char f = q /\ a IN ring_carrier f /\ b IN ring_carrier f
           /\
       p IN ring_carrier(poly_ring f (:1)) /\ poly_deg f p <= 2 * q - 2
       ==> coeff (q - 1)
            (poly_extend (f,poly_ring f (:1)) (poly_const f)
              (\i:1. ring_add (poly_ring f (:1))
                     (ring_mul (poly_ring f (:1)) (poly_const f a) (poly_var f
                         one))
                     (poly_const f b)) p) =
           ring_mul f (ring_pow f a (q - 1)) (coeff (q - 1) p)`,
    REPEAT STRIP_TAC THEN
    W(fun (_,w) -> let sg = rator(rand(lhand w)) in
      SUBGOAL_THEN (mk_comb(`ring_homomorphism (poly_ring (f:A ring) (:1),
          poly_ring f (:1))`,sg))
      ASSUME_TAC) THENL
    [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
     ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; IN_UNIV; RING_ADD; RING_MUL;
         POLY_CONST; POLY_VAR_UNIV];
     ALL_TAC] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
        [MATCH_MP POLY_EXPAND th]) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th; MATCH_MP
          RING_HOMOMORPHISM_MUL th;
        MATCH_MP RING_HOMOMORPHISM_POW th; FINITE_NUMSEG; o_DEF;
            POLY_EXTEND_CONST; POLY_EXTEND_VAR;
        RING_HOMOMORPHISM_POLY_CONST; LCO; POLY_CONST; POLY_VAR_UNIV; RING_POW;
            RING_MUL; RING_ADD]) THEN
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) COEFF_POLY_SUM (lhand w)))
        THEN
    ANTS_TAC THENL
    [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
     MATCH_MP_TAC LPOLY THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN
         ASM_SIMP_TAC[POLY_CONST; LCO; LZP];
     DISCH_THEN SUBST1_TAC THEN BETA_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum f (0..poly_deg f (p:(1->num)->A))
       (\i. if i = q - 1 then ring_mul f (ring_pow f a (q - 1)) (coeff (q - 1)
           p)
            else ring_0 f)` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
     ASM_SIMP_TAC[LMUL; LCO; LZP; POLY_CONST; POLY_VAR_UNIV; RING_POW; RING_MUL;
         RING_ADD; uc_LCZ] THEN
     ASM_CASES_TAC `i = q - 1` THEN ASM_REWRITE_TAC[] THENL
     [ASM_REWRITE_TAC[LE_REFL; BINOM_REFL; SUB_REFL; RING_POW_0; RING_OF_NUM_1]
         THEN
      (RINGW2 ORELSE
       (ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_POW; LCO] THEN
        MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW; LCO]));
      COND_CASES_TAC THENL
      [SUBGOAL_THEN `ring_of_num f (binom(i,q - 1)):A = ring_0 f` SUBST1_TAC
          THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN MATCH_MP_TAC uc_LBIN THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL; RING_POW; LCO]];
       ASM_SIMP_TAC[RING_MUL_RZERO; LCO]]];
     REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0] THEN
     ASM_SIMP_TAC[RING_MUL; RING_POW; LCO] THEN
     COND_CASES_TAC THEN REWRITE_TAC[] THEN
     SUBGOAL_THEN `coeff (q - 1) (p:(1->num)->A) = ring_0 f` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `p:(1->num)->A`; `poly_deg f (p:(1->num)->A)`]
        POLY_DEG_LE_COEFF_EQ) THEN
      ASM_SIMP_TAC[LPOLY; LE_REFL] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW]]]) in
  let uc_LT =
    let RINGW = W(fun (_,w) -> let th = RING_RULE w in if is_imp(concl th) then
        MATCH_MP_TAC th THEN
        ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_POW; RING_OF_NUM;
            RING_0; RING_1; RING_NEG]
      else MATCH_ACCEPT_TAC th) in
    let MEMB_TAC = REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_SUB
        ORELSE
        MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_POW ORELSE MATCH_MP_TAC
            RING_NEG) THEN
        REPEAT CONJ_TAC) THEN
      ASM_SIMP_TAC[RING_OF_NUM; RING_0; RING_1; POLY_CONST; POLY_VAR_UNIV] in
    let ADDM_TAC ring ty = W(fun (_,w) ->
      let ts = setify Term.(<=) (find_terms (fun t -> type_of t = ty &&
        (match strip_comb t with (Const(c,_),fr::_::_) ->
           mem c ["ring_add";"ring_sub";"ring_mul";"ring_pow";"ring_neg"] && fr
               = ring | _ -> false)) w) in
      MAP_EVERY (fun t -> TRY(SUBGOAL_THEN (vsubst [t,mk_var("x",ty)]
          (mk_comb(mk_comb(mk_const("IN",[ty,aty]),mk_var("x",ty)),
              mk_icomb(`ring_carrier:(B)ring->B->bool`,ring))))
        ASSUME_TAC THENL [MEMB_TAC THEN NO_TAC; ALL_TAC])) ts) in
    let ADDMF = ADDM_TAC `f:A ring` `:A` and ADDMP = ADDM_TAC `poly_ring (f:A
        ring) (:1)` `:(1->num)->A` in
    let GENRING_TAC atoms = W(fun (_,w) ->
      let pr = `poly_ring (f:A ring) (:1)` in
      let vs = map (fun (i,a) -> mk_var("uc_z"^string_of_int i, type_of a))
          (zip (0--(length atoms - 1)) atoms) in
      let rv = mk_var("uc_rr", type_of pr) in
      let w' = subst [rv,pr] (subst (zip vs atoms) w) in
      let th = REWRITE_RULE[IMP_IMP] (INST ((pr,rv)::zip atoms vs) (RING_RULE
          w')) in
      REPEAT DISCH_TAC THEN (MATCH_MP_TAC th ORELSE MATCH_ACCEPT_TAC th) THEN
      ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV]) in
    let ATOMS = [`poly_const (f:A ring) u:(1->num)->A`; `poly_const (f:A ring)
        (ring_inv f u):(1->num)->A`;
      `poly_const (f:A ring) r:(1->num)->A`; `poly_const (f:A ring) (ec_b2(f,a1,
          a2,a3,a4,a6)):(1->num)->A`;
      `poly_const (f:A ring) (ec_b4(f,a1,a2,a3,a4,a6)):(1->num)->A`;
      `poly_const (f:A ring) (ec_b6(f,a1,a2,a3,a4,a6)):(1->num)->A`; `poly_var
          (f:A ring) one`] in
    prove
    (`!(f:A ring) a1 a2 a3 a4 a6 u r s t.
       ring_unit f u /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN
           ring_carrier f /\
       a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ r IN ring_carrier f /\
       s IN ring_carrier f /\ t IN ring_carrier f
       ==> (ring_add (poly_ring f (:1)) (ring_mul (poly_ring f (:1))
           (poly_const f (ring_of_num f 4)) (ring_pow (poly_ring f (:1))
               (poly_var f one) 3))
           (ring_add (poly_ring f (:1)) (ring_mul (poly_ring f (:1))
               (poly_const f (ec_b2 (ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))))
                   (ring_pow (poly_ring f (:1)) (poly_var f one) 2))
            (ring_add (poly_ring f (:1)) (ring_mul (poly_ring f (:1))
                (poly_const f (ring_mul f (ring_of_num f 2) (ec_b4 (ec_cov(f,a1,
                    a2,a3,a4,a6) (u,r,s,t))))) (poly_var f one))
             (poly_const f (ec_b6 (ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))))))) =
         ring_mul (poly_ring f (:1)) (poly_const f (ring_pow f (ring_inv f u)
             6))
          ((poly_extend (f,(poly_ring f (:1))) (poly_const f)
            (\i:1. ring_add (poly_ring f (:1)) (ring_mul (poly_ring f (:1))
                (poly_const f (ring_pow f u 2)) (poly_var f one))
                     (poly_const f r)))
           (ring_add (poly_ring f (:1)) (ring_mul (poly_ring f (:1))
               (poly_const f (ring_of_num f 4)) (ring_pow (poly_ring f (:1))
                   (poly_var f one) 3))
           (ring_add (poly_ring f (:1)) (ring_mul (poly_ring f (:1))
               (poly_const f (ec_b2(f,a1,a2,a3,a4,a6))) (ring_pow (poly_ring f
                   (:1)) (poly_var f one) 2))
            (ring_add (poly_ring f (:1)) (ring_mul (poly_ring f (:1))
                (poly_const f (ring_mul f (ring_of_num f 2) (ec_b4(f,a1,a2,a3,
                    a4,a6)))) (poly_var f one))
             (poly_const f (ec_b6(f,a1,a2,a3,a4,a6)))))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `u IN ring_carrier (f:A ring) /\ ring_inv f u IN ring_carrier
        f /\
                  ring_mul f u (ring_inv f u) = ring_1 f` STRIP_ASSUME_TAC THENL
    [ASM_MESON_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
    SUBGOAL_THEN `ec_b2(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f /\ ec_b4(f,
        a1,a2,a3,a4,a6) IN ring_carrier f /\
                  ec_b6(f,a1,a2,a3,a4,a6) IN ring_carrier f` STRIP_ASSUME_TAC
                      THENL
    [REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN ASM_SIMP_TAC[RING_ADD; RING_MUL;
        RING_POW; RING_OF_NUM];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `(ec_b2 (ec_cov(f:A ring,a1,a2,a3,a4,a6) (u,r,s,t))) = ring_mul f
         (ring_add f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 12)
             r)) (ring_pow f (ring_inv f u) 2) /\
      (ec_b4 (ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))) = ring_mul f (ring_add f
          (ec_b4(f,a1,a2,a3,a4,a6)) (ring_add f (ring_mul f r (ec_b2(f,a1,a2,a3,
              a4,a6)))
                       (ring_mul f (ring_of_num f 6) (ring_pow f r 2))))
                           (ring_pow f (ring_inv f u) 4) /\
      (ec_b6 (ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))) = ring_mul f (ring_add f
          (ec_b6(f,a1,a2,a3,a4,a6)) (ring_add f (ring_mul f (ring_of_num f 2)
              (ring_mul f r (ec_b4(f,a1,a2,a3,a4,a6))))
                       (ring_add f (ring_mul f (ring_pow f r 2) (ec_b2(f,a1,a2,
                           a3,a4,a6)))
                         (ring_mul f (ring_of_num f 4) (ring_pow f r 3)))))
                             (ring_pow f (ring_inv f u) 6)`
    (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
    [REWRITE_TAC[ec_cov; ec_b2; ec_b4; ec_b6; ring_div] THEN
        ASM_SIMP_TAC[RING_INV_POW] THEN
     REPEAT CONJ_TAC THEN RINGW;
     ALL_TAC] THEN
    W(fun (_,w) -> let sg = rator(rand(rand w)) in
      SUBGOAL_THEN (mk_comb(`ring_homomorphism (poly_ring (f:A ring) (:1),
          poly_ring f (:1))`,sg))
      ASSUME_TAC) THENL
    [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
     ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; IN_UNIV; RING_ADD; RING_MUL;
         RING_POW; POLY_CONST;
       POLY_VAR_UNIV];
     ALL_TAC] THEN
    ADDMF THEN ADDMP THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th; MATCH_MP
          RING_HOMOMORPHISM_MUL th;
        MATCH_MP RING_HOMOMORPHISM_POW th; POLY_EXTEND_CONST; POLY_EXTEND_VAR;
        RING_HOMOMORPHISM_POLY_CONST; POLY_CONST; POLY_VAR_UNIV; RING_POW;
            RING_MUL; RING_ADD;
        RING_OF_NUM]) THEN
    ADDMF THEN
    MP_TAC(ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC(map (fun l -> MATCH_MP l th)
      [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW;
       RING_HOMOMORPHISM_RING_OF_NUM] @ [RING_ADD; RING_MUL; RING_POW;
           RING_OF_NUM])) THEN
    SUBGOAL_THEN `ring_mul (poly_ring (f:A ring) (:1)) (poly_const f u)
        (poly_const f (ring_inv f u)) =
                  ring_1 (poly_ring f (:1))` MP_TAC THENL
    [MP_TAC(ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
     DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
       MATCH_MP RING_HOMOMORPHISM_1 th]);
     GENRING_TAC ATOMS ORELSE
     (DISCH_TAC THEN TRANS_TAC EQ_TRANS
       `(ring_add (poly_ring (f:A ring) (:1)) (ring_mul (poly_ring f (:1))
           (ring_of_num (poly_ring f (:1))
        4) (ring_mul (poly_ring f (:1)) (ring_pow (poly_ring f (:1)) (ring_mul
            (poly_ring f (:1))
        (poly_const f u) (poly_const f (ring_inv f u))) 6) (ring_pow (poly_ring
            f (:1)) (poly_var f one)
        3))) (ring_add (poly_ring f (:1)) (ring_mul (poly_ring f (:1))
            (ring_mul (poly_ring f (:1))
        (ring_pow (poly_ring f (:1)) (ring_mul (poly_ring f (:1)) (poly_const f
            u) (poly_const f (ring_inv
        f u))) 4) (ring_mul (poly_ring f (:1)) (ring_pow (poly_ring f (:1))
            (poly_const f (ring_inv f u))
        2) (ring_add (poly_ring f (:1)) (poly_const f (ec_b2(f,a1,a2,a3,a4,
            a6))) (ring_mul (poly_ring f
        (:1)) (ring_of_num (poly_ring f (:1)) 12) (poly_const f r)))))
            (ring_pow (poly_ring f (:1))
        (poly_var f one) 2)) (ring_add (poly_ring f (:1)) (ring_mul (poly_ring
            f (:1)) (ring_mul
        (poly_ring f (:1)) (ring_pow (poly_ring f (:1)) (ring_mul (poly_ring f
            (:1)) (poly_const f u)
        (poly_const f (ring_inv f u))) 2) (ring_mul (poly_ring f (:1))
            (ring_pow (poly_ring f (:1))
        (poly_const f (ring_inv f u)) 4) (ring_add (poly_ring f (:1)) (ring_mul
            (poly_ring f (:1))
        (ring_of_num (poly_ring f (:1)) 2) (poly_const f (ec_b4(f,a1,a2,a3,a4,
            a6)))) (ring_add (poly_ring
        f (:1)) (ring_mul (poly_ring f (:1)) (ring_of_num (poly_ring f (:1)) 2)
            (ring_mul (poly_ring f
        (:1)) (poly_const f r) (poly_const f (ec_b2(f,a1,a2,a3,a4,a6)))))
            (ring_mul (poly_ring f (:1))
        (ring_of_num (poly_ring f (:1)) 12) (ring_pow (poly_ring f (:1))
            (poly_const f r) 2))))))
        (poly_var f one)) (ring_mul (poly_ring f (:1)) (ring_pow (poly_ring f
            (:1)) (poly_const f
        (ring_inv f u)) 6) (ring_add (poly_ring f (:1)) (poly_const f (ec_b6(f,
            a1,a2,a3,a4,a6))) (ring_add
        (poly_ring f (:1)) (ring_mul (poly_ring f (:1)) (ring_of_num (poly_ring
            f (:1)) 2) (ring_mul
        (poly_ring f (:1)) (poly_const f r) (poly_const f (ec_b4(f,a1,a2,a3,a4,
            a6))))) (ring_add
        (poly_ring f (:1)) (ring_mul (poly_ring f (:1)) (ring_pow (poly_ring f
            (:1)) (poly_const f r) 2)
        (poly_const f (ec_b2(f,a1,a2,a3,a4,a6)))) (ring_mul (poly_ring f (:1))
            (ring_of_num (poly_ring f
        (:1)) 4) (ring_pow (poly_ring f (:1)) (poly_const f r) 3)))))))))`
      THEN CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN GENRING_TAC ATOMS;
          GENRING_TAC ATOMS])]) in
  let MEMB_TAC = REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_SUB
      ORELSE
      MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_POW ORELSE MATCH_MP_TAC
          RING_NEG) THEN
      REPEAT CONJ_TAC) THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_0; RING_1; RING_ADD; RING_SUB; RING_MUL;
        RING_POW; RING_NEG;
      POLY_CONST; POLY_VAR_UNIV] in
  let ADDM_TAC ring ty = W(fun (_,w) ->
    let ts = setify Term.(<=) (find_terms (fun t -> type_of t = ty &&
      (match strip_comb t with (Const(c,_),fr::_::_) ->
         mem c ["ring_add";"ring_sub";"ring_mul";"ring_pow";"ring_neg"] && fr =
             ring | _ -> false)) w) in
    MAP_EVERY (fun t -> TRY(SUBGOAL_THEN (vsubst [t,mk_var("x",ty)]
        (mk_comb(mk_comb(mk_const("IN",[ty,aty]),mk_var("x",ty)),
            mk_icomb(`ring_carrier:(B)ring->B->bool`,ring))))
      ASSUME_TAC THENL [MEMB_TAC THEN NO_TAC; ALL_TAC])) ts) in
  let ADDMP = ADDM_TAC `poly_ring (f:A ring) (:1)` `:(1->num)->A` in
  let LPOLY = prove
   (`!(f:A ring) x. x IN ring_carrier(poly_ring f (:1)) ==> ring_polynomial f
       x`,
    REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN (MESON_TAC[] ORELSE
        SIMP_TAC[])) in
  let LCO = prove
   (`!(f:A ring) p i. p IN ring_carrier(poly_ring f (:1)) ==> coeff i p IN
       ring_carrier f`,
    MESON_TAC[LPOLY; COEFF_IN_CARRIER; COEFF_IN_CARRIER_ALT;
        RING_POLYNOMIAL_IMP_POWERSERIES]) in
  let LMUL = prove
   (`!(f:A ring) c p d.
        c IN ring_carrier f /\ p IN ring_carrier(poly_ring f (:1))
        ==> coeff d (ring_mul (poly_ring f (:1)) (poly_const f c) p) =
            ring_mul f c (coeff d p)`,
    REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN
    MESON_TAC[COEFF_POLY_LMUL; RING_POLYNOMIAL_IMP_POWERSERIES]) in
  let LPOWC = prove
   (`!(f:A ring) d m c x.
        c IN ring_carrier f /\ x IN ring_carrier(poly_ring f (:1))
        ==> coeff d (ring_pow (poly_ring f (:1))
                      (ring_mul (poly_ring f (:1)) (poly_const f c) x) m) =
            ring_mul f (ring_pow f c m) (coeff d (ring_pow (poly_ring f (:1)) x
                m))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_POW; POLY_CONST] THEN
    MP_TAC(ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)])
        THEN
    ASM_SIMP_TAC[LMUL; RING_POW]) in
  let LODD = prove
   (`!q. ODD q ==> q - 1 = (q - 1) DIV 2 + (q - 1) DIV 2`,
    REWRITE_TAC[ODD_EXISTS] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH_RULE `SUC(2 * m) - 1 = 2 * m`] THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ARITH_TAC) in
  let LDEG3 = prove
   (`!(f:A ring) c3 c2 c1 c0.
       c3 IN ring_carrier f /\ c2 IN ring_carrier f /\ c1 IN ring_carrier f /\
           c0 IN ring_carrier f
       ==> poly_deg f
            (ring_add (poly_ring f (:1))
              (ring_mul (poly_ring f (:1)) (poly_const f c3) (ring_pow
                  (poly_ring f (:1)) (poly_var f one) 3))
              (ring_add (poly_ring f (:1))
                (ring_mul (poly_ring f (:1)) (poly_const f c2) (ring_pow
                    (poly_ring f (:1)) (poly_var f one) 2))
                (ring_add (poly_ring f (:1))
                  (ring_mul (poly_ring f (:1)) (poly_const f c1) (poly_var f
                      one))
                  (poly_const f c0)))) <= 3`,
    REPEAT STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC POLY_DEG_RING_ADD_LE THEN REPEAT CONJ_TAC) THEN
    TRY(MEMB_TAC THEN NO_TAC) THEN
    REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_CONST; LE_0] THEN
    TRY(W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
        POLY_DEG_CONST_VARPOW_LE (lhand w))) THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC) THEN
    MP_TAC(ISPECL [`f:A ring`; `poly_const f c1:(1->num)->A`; `poly_var f
        one:(1->num)->A`]
      POLY_DEG_MUL_LE) THEN
    ASM_SIMP_TAC[LPOLY; POLY_CONST; POLY_VAR_UNIV; POLY_DEG_CONST;
        POLY_DEG_VAR] THEN
    COND_CASES_TAC THEN ARITH_TAC) in
  let LKEY = prove
   (`!(f:A ring) q a b c p.
       prime q /\ ring_char f = q /\ ODD q /\ a IN ring_carrier f /\ b IN
           ring_carrier f /\
       c IN ring_carrier f /\ p IN ring_carrier(poly_ring f (:1)) /\ poly_deg f
           p <= 3
       ==> coeff (q - 1)
            (ring_pow (poly_ring f (:1))
              (ring_mul (poly_ring f (:1)) (poly_const f c)
                (poly_extend (f,poly_ring f (:1)) (poly_const f)
                  (\i:1. ring_add (poly_ring f (:1))
                         (ring_mul (poly_ring f (:1)) (poly_const f a)
                             (poly_var f one))
                         (poly_const f b)) p))
              ((q - 1) DIV 2)) =
           ring_mul f (ring_pow f a (q - 1))
            (ring_mul f (ring_pow f c ((q - 1) DIV 2))
              (coeff (q - 1) (ring_pow (poly_ring f (:1)) p ((q - 1) DIV 2))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`f:A ring`; `q:num`; `a:A`; `b:A`] uc_LSIG) THEN
        ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `sg = poly_extend (f,poly_ring f (:1)) (poly_const f)
                  (\i:1. ring_add (poly_ring f (:1))
                         (ring_mul (poly_ring f (:1)) (poly_const f a)
                             (poly_var f one))
                         (poly_const (f:A ring) b))` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism (poly_ring (f:A ring) (:1),poly_ring f
        (:1)) sg` ASSUME_TAC THENL
    [EXPAND_TAC "sg" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
     ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; IN_UNIV; RING_ADD; RING_MUL;
         RING_POW; POLY_CONST;
       POLY_VAR_UNIV];
     ALL_TAC] THEN
    SUBGOAL_THEN `sg (poly_const (f:A ring) c:(1->num)->A) = poly_const f
        c:(1->num)->A` ASSUME_TAC THENL
    [EXPAND_TAC "sg" THEN
     ASM_SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_POLY_CONST; IN_UNIV;
         RING_ADD; RING_MUL; RING_POW;
       POLY_CONST; POLY_VAR_UNIV];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow (poly_ring f (:1)) (ring_mul (poly_ring f (:1)) (poly_const f c)
         (sg p)) ((q - 1) DIV 2) =
      sg (ring_pow (poly_ring f (:1)) (ring_mul (poly_ring f (:1)) (poly_const
          (f:A ring) c) p)
          ((q - 1) DIV 2))`
    SUBST1_TAC THENL
    [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
        MATCH_MP RING_HOMOMORPHISM_POW th;
       RING_MUL; RING_POW; POLY_CONST]);
     ALL_TAC] THEN
    SUBGOAL_THEN `poly_deg (f:A ring) (ring_pow (poly_ring f (:1)) (ring_mul
        (poly_ring f (:1)) (poly_const f c) p)
                   ((q - 1) DIV 2)) <= 2 * q - 2` ASSUME_TAC THENL
    [SUBGOAL_THEN `ring_polynomial f (poly_const f c:(1->num)->A) /\
        ring_polynomial f (p:(1->num)->A) /\
                   ring_polynomial f (ring_mul (poly_ring f (:1)) (poly_const f
                       c) (p:(1->num)->A))`
     MP_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC LPOLY THEN ASM_SIMP_TAC[RING_MUL;
         POLY_CONST]; ALL_TAC] THEN
     REWRITE_TAC[POLY_RING_CLAUSES] THEN STRIP_TAC THEN
     MP_TAC(ISPECL [`f:A ring`; `poly_const f c:(1->num)->A`; `p:(1->num)->A`]
         POLY_DEG_MUL_LE) THEN
     MP_TAC(ISPECL [`f:A ring`; `poly_mul f (poly_const f c) (p:(1->num)->A)`;
         `(q - 1) DIV 2`]
       POLY_DEG_POW_LE) THEN
     MP_TAC(SPEC `q:num` LODD) THEN ASM_REWRITE_TAC[POLY_DEG_CONST;
         ADD_CLAUSES] THEN
     SPEC_TAC(`(q - 1) DIV 2`,`m:num`) THEN GEN_TAC THEN
     SPEC_TAC(`poly_deg f (poly_mul f (poly_const f c) (p:(1->num)->A))`,
         `e:num`) THEN GEN_TAC THEN
     REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(m:num) *
         (e:num)` THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(m:num) * 3` THEN
         ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN
     ASM_ARITH_TAC;
     ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; POLY_CONST; LPOWC]) in
  prove
   (`!q f a1 a2 a3 a4 a6 u r s t:A.
        prime q /\ ring_char f = q /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_unit f u /\ r IN ring_carrier f /\ s IN ring_carrier f /\
        t IN ring_carrier f
        ==> ec_hasse_invariant q (ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t)) =
            ring_mul f (ring_pow f (ring_inv f u) (q - 1))
                       (ec_hasse_invariant q (f,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `u IN ring_carrier (f:A ring) /\ ring_inv f u IN ring_carrier f
      /\
                ring_mul f u (ring_inv f u) = ring_1 f` STRIP_ASSUME_TAC THENL
  [ASM_MESON_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `ec_b2(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f /\ ec_b4(f,a1,
      a2,a3,a4,a6) IN ring_carrier f /\
                ec_b6(f,a1,a2,a3,a4,a6) IN ring_carrier f` STRIP_ASSUME_TAC
                    THENL
  [REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN ASM_SIMP_TAC[RING_ADD; RING_MUL;
      RING_POW; RING_OF_NUM];
   ALL_TAC] THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `u:A`;
      `r:A`; `s:A`; `t:A`] uc_LT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_cov; ec_hasse_invariant] THEN
      DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `q = 2` THENL
  [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[RING_POW_0]
      THEN
   SUBGOAL_THEN `coeff 1 (ring_1 (poly_ring (f:A ring) (:1))) = ring_0 f`
       SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `ring_1 (poly_ring (f:A ring) (:1))`; `0`]
       POLY_DEG_LE_COEFF_EQ) THEN
    SIMP_TAC[LPOLY; RING_1] THEN REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_1;
        LE_REFL] THEN
    DISCH_THEN(MP_TAC o SPEC `1`) THEN CONV_TAC NUM_REDUCE_CONV THEN
        MESON_TAC[];
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW]];
   ALL_TAC] THEN
  SUBGOAL_THEN `ODD q` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
  ADDMP THEN
  W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand) LKEY (lhand w))) THEN
  ANTS_TAC THENL
  [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(MEMB_TAC THEN NO_TAC) THEN
   MATCH_MP_TAC LDEG3 THEN ASM_SIMP_TAC[RING_OF_NUM; RING_MUL];
   DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `ring_mul f (ring_pow f (ring_pow f u 2) (q - 1))
                  (ring_pow f (ring_pow f (ring_inv f u) 6) ((q - 1) DIV 2)) =
                ring_pow f (ring_inv f (u:A)) (q - 1)` ASSUME_TAC THENL
  [SUBGOAL_THEN `ring_mul f (ring_pow f (ring_pow f u 2) 2) (ring_pow f
      (ring_inv f u) 6) =
                 ring_pow f (ring_inv f (u:A)) 2` ASSUME_TAC THENL
   [MP_TAC(INST [`f:A ring`,`rr:A ring`; `u:A`,`x:A`; `ring_inv f (u:A)`,`y:A`]
     (RING_RULE `ring_mul rr x y = ring_1 rr
                 ==> ring_mul rr (ring_pow rr (ring_pow rr x 2) 2) (ring_pow rr
                     y 6) = ring_pow rr (y:A) 2`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
   MP_TAC(SPEC `q:num` LODD) THEN ASM_REWRITE_TAC[] THEN
   SPEC_TAC(`(q - 1) DIV 2`,`m:num`) THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC
       THEN
   REWRITE_TAC[ARITH_RULE `(m:num) + m = 2 * m`] THEN
   ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW] THEN
   ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW];
   ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; LCO]);;

(* Curves with equal j-invariants have H^12 Delta'^(q-1) = H'^12 Delta^(q-1) *)
(* (over any field of prime characteristic q).                               *)
let EC_HASSE_INVARIANT_JINV_EQ =
  let EC_JINV_HOMOMORPHISM_IMAGE = prove
   (`!k k' (h:A->B) a1 a2 a3 a4 a6.
        field k /\ ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> h(ec_jinv(k,a1,a2,a3,a4,a6)) =
            ec_jinv(k',h a1,h a2,h a3,h a4,h a6)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[ec_jinv; ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    CONV_TAC(LAND_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
      (ASSUME `field(k:A ring)`)
      (ASSUME `ring_homomorphism(k,k') (h:A->B)`))) THEN
    REWRITE_TAC[]) in
  let EC_HASSE_INVARIANT_IN_CARRIER = prove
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
   (`!q (f:A ring) a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
       field f /\ prime q /\ ring_char f = q /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
       a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
       b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
       ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
       ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f) /\
       ec_jinv(f,a1,a2,a3,a4,a6) = ec_jinv(f,b1,b2,b3,b4,b6)
       ==> ring_mul f (ring_pow f (ec_hasse_invariant q (f,a1,a2,a3,a4,a6)) 12)
            (ring_pow f (ec_disc(f,b1,b2,b3,b4,b6)) (q - 1)) =
           ring_mul f (ring_pow f (ec_hasse_invariant q (f,b1,b2,b3,b4,b6)) 12)
            (ring_pow f (ec_disc(f,a1,a2,a3,a4,a6)) (q - 1))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_hasse_invariant q (f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f /\
      ec_hasse_invariant q (f,b1,b2,b3,b4,b6) IN ring_carrier f /\
      ec_disc(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
      ec_disc(f,b1,b2,b3,b4,b6) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[EC_HASSE_INVARIANT_IN_CARRIER] THEN
      REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
      CONJ_TAC THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPEC `f:A ring`
     (INST_TYPE [`:A#num`,`:B`] ALGEBRAIC_CLOSURE_EXISTS)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INFINITE_CROSS_UNIV; num_INFINITE] THEN
      REWRITE_TAC[le_c; IN_UNIV] THEN EXISTS_TAC `\x:A. (x,0)` THEN
      SIMP_TAC[PAIR_EQ];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
    MAP_EVERY X_GEN_TAC [`l:(A#num)ring`; `h:A->A#num`] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
      MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL [RING_CARRIER_TAC; RING_CARRIER_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ring_char (l:(A#num)ring) = q` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ISPECL [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`]
                   RING_HOMOMORPHISM_MUL;
                 ISPECL [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`]
                   RING_HOMOMORPHISM_POW;
                 RING_POW] THEN
    SUBGOAL_THEN
     `(h:A->A#num) a1 IN ring_carrier l /\ h a2 IN ring_carrier l /\
      h a3 IN ring_carrier l /\ h a4 IN ring_carrier l /\
      h a6 IN ring_carrier l /\ h b1 IN ring_carrier l /\
      h b2 IN ring_carrier l /\ h b3 IN ring_carrier l /\
      h b4 IN ring_carrier l /\ h b6 IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->A#num)(ec_hasse_invariant q (f,a1,a2,a3,a4,a6)) =
      ec_hasse_invariant q (l,h a1,h a2,h a3,h a4,h a6) /\
      h(ec_hasse_invariant q (f,b1,b2,b3,b4,b6)) =
      ec_hasse_invariant q (l,h b1,h b2,h b3,h b4,h b6) /\
      h(ec_disc(f,a1,a2,a3,a4,a6)) = ec_disc(l,h a1,h a2,h a3,h a4,h a6) /\
      h(ec_disc(f,b1,b2,b3,b4,b6)) = ec_disc(l,h b1,h b2,h b3,h b4,h b6)`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[ISPECL [`q:num`; `f:A ring`; `l:(A#num)ring`; `h:A->A#num`]
                     EC_HASSE_INVARIANT_MAP;
                   ISPECL [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`]
                     EC_DISC_MAP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_isomorphic (l:(A#num)ring,(h:A->A#num) a1,h a2,h a3,h a4,h a6)
                    (l,h b1,h b2,h b3,h b4,h b6)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`l:(A#num)ring`; `(h:A->A#num) a1`; `(h:A->A#num) a2`;
                     `(h:A->A#num) a3`; `(h:A->A#num) a4`; `(h:A->A#num) a6`;
                     `(h:A->A#num) b1`; `(h:A->A#num) b2`; `(h:A->A#num) b3`;
                     `(h:A->A#num) b4`; `(h:A->A#num) b6`]
        EC_JINV_ISOMORPHIC) THEN
      ASM_SIMP_TAC[ISPECL [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`]
                   EC_DISC_MONOMORPHISM] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[GSYM(ISPECL [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`]
                    EC_JINV_HOMOMORPHISM_IMAGE)];
      ALL_TAC] THEN
    REWRITE_TAC[ec_isomorphic; IN_EC_COVS; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A#num`; `r:A#num`; `s:A#num`; `t:A#num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    SUBGOAL_THEN `ring_unit l (u:A#num)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
    ASM_SIMP_TAC[EC_HASSE_INVARIANT_COV; EC_COV_INVARIANTS] THEN
    ABBREV_TAC
     `H = ec_hasse_invariant q
       (l:(A#num)ring,(h:A->A#num) a1,h a2,h a3,h a4,h a6)` THEN
    ABBREV_TAC
     `D = ec_disc(l:(A#num)ring,(h:A->A#num) a1,h a2,h a3,h a4,h a6)` THEN
    SUBGOAL_THEN `(H:A#num) IN ring_carrier l /\ (D:A#num) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["H"; "D"] THEN CONJ_TAC THENL
       [MATCH_MP_TAC EC_HASSE_INVARIANT_IN_CARRIER THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
        RING_CARRIER_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ring_div; RING_INV_POW; RING_MUL_POW; RING_POW_POW; RING_INV;
                 RING_POW; RING_MUL] THEN
    REWRITE_TAC[ARITH_RULE `(q - 1) * 12 = 12 * (q - 1)`] THEN
    ABBREV_TAC `w = ring_pow l (ring_inv l (u:A#num)) (12 * (q - 1))` THEN
    ABBREV_TAC `e = ring_pow l (D:A#num) (q - 1)` THEN
    SUBGOAL_THEN `(w:A#num) IN ring_carrier l /\ (e:A#num) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["w"; "e"] THEN CONJ_TAC THEN
      MATCH_MP_TAC RING_POW THEN ASM_SMT_TAC[RING_INV];
      ALL_TAC] THEN
    RING_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [ASM_SIMP_TAC[EC_HASSE_INVARIANT_IN_CARRIER; RING_INV] THEN NO_TAC;
           REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
           RING_CARRIER_TAC;
           ASM_SIMP_TAC[ec_jinv; ring_div; ec_c4; ec_disc; ec_b2; ec_b4;
                        ec_b6; ec_b8; RING_MUL; RING_POW; RING_INV;
                        RING_SUB; RING_ADD; RING_NEG; RING_OF_NUM]]);;

let HASSE_POLY_SEPARABLE =
  prove
 (`!k:A ring.
        field k /\ prime(ring_char k)
        ==> poly_separable k (hasse_poly k)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` (INST_TYPE [`:A#num`,`:B`] ALGEBRAIC_CLOSURE_EXISTS))
      THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INFINITE_CARD_LE; le_c; IN_UNIV] THEN CONJ_TAC THENL
     [EXISTS_TAC `\n:num. (ring_0 k:A),n`; EXISTS_TAC `\x:A. x,(0:num)`] THEN
    SIMP_TAC[PAIR_EQ];
    REWRITE_TAC[algebraic_extension]] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(A#num)ring` (X_CHOOSE_THEN `h:A->A#num`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_monomorphism])
      THEN
  SUBGOAL_THEN `(h:A->A#num) o hasse_poly k = hasse_poly l` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `mm:1->num` THEN
    SUBGOAL_THEN `(mm:1->num) = (\v:1. mm one)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one]; ALL_TAC] THEN
    REWRITE_TAC[GSYM COEFF; SSC_COEFF_HASSE_POLY] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
        th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->A#num`; `k:A ring`; `l:(A#num)ring`; `hasse_poly(k:A
      ring)`]
    POLY_SEPARABLE_ROOT_COUNT_EQ) THEN
  ASM_REWRITE_TAC[SSC_HASSE_POLY] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `coeff 0:((1->num)->A)->A`) THEN
    REWRITE_TAC[SSC_COEFF_HASSE_POLY; COEFF_POLY_0; binom; EXP_ONE;
        RING_OF_NUM_1] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SSC_DEG_HASSE_POLY] THEN
  ASM_CASES_TAC `ring_char(l:(A#num)ring) = 2` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MATCH_MP_TAC(MESON[CARD_CLAUSES] `(s:(A#num)->bool) = {} ==> CARD s = 0`)
        THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    X_GEN_TAC `x:A#num` THEN STRIP_TAC THEN
    UNDISCH_TAC `poly_eval l (hasse_poly l) (x:A#num) = ring_0 l` THEN
    ASM_SIMP_TAC[SSC_HASSE_EVAL_SUM] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[NUMSEG_SING; RING_SUM_SING; binom; EXP_ONE; RING_OF_NUM_1;
        ring_pow;
                 RING_MUL_LID; RING_1; FIELD_NONTRIVIAL];
    MP_TAC(ISPEC `l:(A#num)ring` HASSE_POLY_ROOTS) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; MESON_TAC[]]]);;
