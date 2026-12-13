(* ========================================================================= *)
(* The simple root of the Hasse invariant of the j-family: for a prime q >=  *)
(* 5, an algebraically closed field k of characteristic q and a              *)
(* supersingular j-invariant a <> 0, 1728, the point 1 / (a - 1728) is a     *)
(* simple root of the Hasse invariant of the j-family (1, 0, 0, -36 t, -t)   *)
(* over k[t] (FLT/modcurve_hassejfam.ml): X - 1 / (a - 1728) divides it and  *)
(* its square does not (root multiplicity 1).                                *)
(* ========================================================================= *)

needs "FLT/modcurve_jfamss.ml";;
needs "FLT/modcurve_ssjlegendre.ml";;

(* ------------------------------------------------------------------------- *)
(* EC_HASSE_INVARIANT_JFAMILY_SIMPLE_ROOT: over an algebraically closed      *)
(* field k of prime characteristic q >= 5, for a supersingular j-invariant a *)
(* (a IN ec_ssjset q k) with a <> 0 and a <> 1728, t0 = 1 / (a - 1728) is a  *)
(* simple root of the Hasse invariant H of the j-family over k[X]: X - t0    *)
(* divides H (POLY_DIVIDES_X_MINUS_ROOT_EQ and                               *)
(* EC_HASSE_INVARIANT_JFAMILY_EVAL_SSJSET) and (X - t0)^2 does not.          *)
(* Route (the order-at-l0 argument on polynomials): a is the Legendre        *)
(* j-invariant of a root l0 of the Hasse polynomial with l0 <> 0, 1 (jr_l0). *)
(* Put Pd = X^2 (X - 1)^2, Pn = 256 (X^2 - X + 1)^3 and Q = Pn - 1728 Pd, so *)
(* that j(X) = Pn / Pd and Pd - t0 Q vanishes at l0. If H = (X - t0)^2 G,    *)
(* the homogenized G (jr_homog) and the fibrewise Hasse identity of the      *)
(* Legendre and j-family curves (jr_pt, jr_ptq, jr_hev) give the polynomial  *)
(* identity (Pd - t0 Q)^24 Gh^12 (16 Pd)^(q-1) (Q^3)^(q-1) = (c H_q)^12 (Pd  *)
(* Pn^2)^(q-1) Q^24 (Q^m)^12 with H_q the Hasse polynomial and c =           *)
(* (-4)^((q-1)/2) (jr_poly). The Hasse polynomial is squarefree              *)
(* (HASSE_POLY_SEPARABLE), so comparing the orders at l0 (24 on the left, 12 *)
(* on the right, jr_mult) is a contradiction.                                *)
(* ------------------------------------------------------------------------- *)

let EC_HASSE_INVARIANT_JFAMILY_SIMPLE_ROOT =
  let jr_divmul = prove
   (`!(k:A ring) u v. field k /\ u IN ring_carrier k /\ v IN ring_carrier k /\
                      ~(v = ring_0 k) ==> ring_mul k v (ring_div k u v) = u`,
    REPEAT GEN_TAC THEN FIELD_TAC) in
  let jr_one = prove(`!i:1. i = one`,
    GEN_TAC THEN MP_TAC(ISPECL [`\u:num. (i:1)`; `\u:num. one`] one_axiom) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]) in
  let jr_ev = prove
   (`!(k:A ring) z.
       z IN ring_carrier k
       ==> (!x y. x IN ring_carrier(poly_ring k (:1)) /\
                  y IN ring_carrier(poly_ring k (:1))
                  ==> poly_eval k (ring_add (poly_ring k (:1)) x y) z =
                      ring_add k (poly_eval k x z) (poly_eval k y z) /\
                      poly_eval k (ring_sub (poly_ring k (:1)) x y) z =
                      ring_sub k (poly_eval k x z) (poly_eval k y z) /\
                      poly_eval k (ring_mul (poly_ring k (:1)) x y) z =
                      ring_mul k (poly_eval k x z) (poly_eval k y z)) /\
           (!x n. x IN ring_carrier(poly_ring k (:1))
                  ==> poly_eval k (ring_pow (poly_ring k (:1)) x n) z =
                      ring_pow k (poly_eval k x z) n)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(:1)`; `z:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC(map (BETA_RULE o C MATCH_MP th)
     [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
      RING_HOMOMORPHISM_POW])) THEN
    REPEAT STRIP_TAC THEN FIRST_ASSUM(fun th ->
     ASM_SIMP_TAC(map (BETA_RULE o C MATCH_MP th)
     [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
      RING_HOMOMORPHISM_POW]))) in
  let jr_homog =
    let jr_ra1 = prove
     (`!(r:A ring) u1 u2 x1 y1.
         u1 IN ring_carrier r /\ u2 IN ring_carrier r /\
         x1 IN ring_carrier r /\ y1 IN ring_carrier r
         ==> ring_add r (ring_mul r (ring_mul r u1 x1) u2)
                        (ring_mul r (ring_mul r u2 y1) u1) =
             ring_mul r (ring_mul r u1 u2) (ring_add r x1 y1)`,
      REPEAT STRIP_TAC THEN RING_TAC) in
    let jr_ra2 = prove
     (`!(r:A ring) u1 u2 x1 y1.
         u1 IN ring_carrier r /\ u2 IN ring_carrier r /\
         x1 IN ring_carrier r /\ y1 IN ring_carrier r
         ==> ring_mul r (ring_mul r u1 x1) (ring_mul r u2 y1) =
             ring_mul r (ring_mul r u1 u2) (ring_mul r x1 y1)`,
      REPEAT STRIP_TAC THEN RING_TAC) in
    prove
   (`!(k:A ring) a b g.
       field k /\
       a IN ring_carrier(poly_ring k (:1)) /\
       b IN ring_carrier(poly_ring k (:1)) /\
       g IN ring_carrier(poly_ring k (:1))
       ==> ?m h. h IN ring_carrier(poly_ring k (:1)) /\
                 !x. x IN ring_carrier k /\ ~(poly_eval k b x = ring_0 k)
                     ==> poly_eval k h x =
                         ring_mul k (ring_pow k (poly_eval k b x) m)
                          (poly_eval k g
                            (ring_div k (poly_eval k a x) (poly_eval k b x)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `g IN ring_carrier(poly_ring (k:A ring) (:1))` THEN
    SPEC_TAC(`g:(1->num)->A`,`g:(1->num)->A`) THEN
    MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`0`; `poly_const (k:A ring) c:(1->num)->A`] THEN
      ASM_SIMP_TAC[POLY_CONST; POLY_EVAL_CONST; ring_pow; RING_MUL_LID];
      X_GEN_TAC `i:1` THEN DISCH_TAC THEN
      ONCE_REWRITE_TAC[jr_one] THEN
      MAP_EVERY EXISTS_TAC [`1`; `a:(1->num)->A`] THEN
      ASM_SIMP_TAC[POLY_EVAL_VAR; RING_POW_1; POLY_EVAL; RING_DIV;
                   jr_divmul];
      MAP_EVERY X_GEN_TAC [`x:(1->num)->A`; `y:(1->num)->A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2
         (X_CHOOSE_THEN `m1:num` (X_CHOOSE_THEN `h1:(1->num)->A`
           STRIP_ASSUME_TAC))
         (X_CHOOSE_THEN `m2:num` (X_CHOOSE_THEN `h2:(1->num)->A`
           STRIP_ASSUME_TAC))))) THEN
      MAP_EVERY EXISTS_TAC
       [`m1 + m2:num`;
        `ring_add (poly_ring k (:1))
          (ring_mul (poly_ring k (:1)) h1 (ring_pow (poly_ring k (:1)) b m2))
          (ring_mul (poly_ring k (:1)) h2
            (ring_pow (poly_ring (k:A ring) (:1)) b m1))`] THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_POW] THEN
      X_GEN_TAC `z:A` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[jr_ev; RING_ADD; RING_MUL; RING_POW; RING_DIV; POLY_EVAL;
                   RING_POW_ADD] THEN
      MATCH_MP_TAC jr_ra1 THEN
      ASM_SIMP_TAC[RING_POW; POLY_EVAL];
      MAP_EVERY X_GEN_TAC [`x:(1->num)->A`; `y:(1->num)->A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2
         (X_CHOOSE_THEN `m1:num` (X_CHOOSE_THEN `h1:(1->num)->A`
           STRIP_ASSUME_TAC))
         (X_CHOOSE_THEN `m2:num` (X_CHOOSE_THEN `h2:(1->num)->A`
           STRIP_ASSUME_TAC))))) THEN
      MAP_EVERY EXISTS_TAC
       [`m1 + m2:num`; `ring_mul (poly_ring (k:A ring) (:1)) h1 h2`] THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      X_GEN_TAC `z:A` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[jr_ev; RING_MUL; RING_DIV; POLY_EVAL; RING_POW_ADD] THEN
      MATCH_MP_TAC jr_ra2 THEN
      ASM_SIMP_TAC[RING_POW; POLY_EVAL]]) in
  let jr_pt =
    let jfe_fibre_c4disc = prove
     (`!(k:A ring) t.
         t IN ring_carrier k
         ==> ec_c4(k,ring_1 k,ring_0 k,ring_0 k,
                   ring_mul k (ring_neg k (ring_of_num k 36)) t,ring_neg k t) =
             ring_add k (ring_1 k) (ring_mul k (ring_of_num k 1728) t) /\
             ec_disc(k,ring_1 k,ring_0 k,ring_0 k,
                     ring_mul k (ring_neg k (ring_of_num k 36))
                       t,ring_neg k t) =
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
                     ring_mul k (ring_neg k (ring_of_num k 36))
                       t,ring_neg k t) =
             ring_add k (ring_of_num k 1728) (ring_inv k t)`,
      REPEAT GEN_TAC THEN SIMP_TAC[ec_jinv; jfe_fibre_c4disc] THEN FIELD_TAC) in
    let jr_leg_disc = prove
     (`!(k:A ring) l.
         l IN ring_carrier k
         ==> ec_disc(k,ring_0 k,ring_neg k (ring_add k (ring_1 k) l),ring_0 k,
                     l,ring_0 k) =
             ring_mul k (ring_of_num k 16)
              (ring_mul k (ring_pow k l 2)
                (ring_pow k (ring_sub k l (ring_1 k)) 2))`,
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC) in
    prove
   (`!q (k:A ring) l t.
       field k /\ prime q /\ ~(q = 2) /\ ring_char k = q /\
       l IN ring_carrier k /\ ~(l = ring_0 k) /\ ~(l = ring_1 k) /\
       t IN ring_carrier k /\ ~(t = ring_0 k) /\
       ~(ring_add k (ring_1 k) (ring_mul k (ring_of_num k 1728) t) =
         ring_0 k) /\
       ring_add k (ring_of_num k 1728) (ring_inv k t) = legendre_j k l
       ==> ring_mul k
            (ring_pow k
              (ec_hasse_invariant q
                (k,ring_1 k,ring_0 k,ring_0 k,
                 ring_mul k (ring_neg k (ring_of_num k 36)) t,ring_neg k t)) 12)
            (ring_pow k
              (ring_mul k (ring_of_num k 16)
                (ring_mul k (ring_pow k l 2)
                  (ring_pow k (ring_sub k l (ring_1 k)) 2))) (q - 1)) =
           ring_mul k
            (ring_pow k
              (ring_mul k
                (ring_pow k (ring_neg k (ring_of_num k 4)) ((q - 1) DIV 2))
                (poly_eval k (hasse_poly k) l)) 12)
            (ring_pow k
              (ring_mul k t
                (ring_pow k
                  (ring_add k (ring_1 k) (ring_mul k (ring_of_num k 1728) t))
                  2)) (q - 1))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ODD q` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `t:A`] jfe_fibre_jinv) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`; `ring_1 k:A`; `ring_0 k:A`;
      `ring_0 k:A`; `ring_mul k (ring_neg k (ring_of_num k 36)) t:A`;
      `ring_neg k t:A`; `ring_0 k:A`; `ring_neg k (ring_add k (ring_1 k) l):A`;
      `ring_0 k:A`; `l:A`; `ring_0 k:A`] EC_HASSE_INVARIANT_JINV_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL;
                   RING_OF_NUM] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:A`] EC_LEGENDRE_NONSINGULAR) THEN
        ASM_REWRITE_TAC[ec_legendre];
        MP_TAC(ISPECL [`k:A ring`; `l:A`] EC_LEGENDRE_CURVE_JINV) THEN
        ASM_REWRITE_TAC[ec_legendre; legendre_j]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`; `l:A`] EC_HASSE_INVARIANT_LEGENDRE) THEN
    ASM_REWRITE_TAC[ec_legendre] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[jfe_fibre_c4disc; jr_leg_disc; SSC_HASSE_EVAL_SUM]) in
  let jr_ptq =
    let jq_f1 = prove
     (`!(k:A ring) d n.
         field k /\ d IN ring_carrier k /\ n IN ring_carrier k /\
         ~(ring_sub k n (ring_mul k (ring_of_num k 1728) d) = ring_0 k)
         ==> ring_add k (ring_1 k)
              (ring_mul k (ring_of_num k 1728)
                (ring_div k d (ring_sub k n (ring_mul k (ring_of_num k
                  1728) d)))) =
             ring_div k n (ring_sub k n (ring_mul k (ring_of_num k 1728) d))`,
      REPEAT GEN_TAC THEN FIELD_TAC) in
    let jq_f2 = prove
     (`!(k:A ring) d n.
         field k /\ d IN ring_carrier k /\ n IN ring_carrier k /\
         ~(d = ring_0 k) /\
         ~(ring_sub k n (ring_mul k (ring_of_num k 1728) d) = ring_0 k)
         ==> ring_add k (ring_of_num k 1728)
              (ring_inv k (ring_div k d
                (ring_sub k n (ring_mul k (ring_of_num k 1728) d)))) =
             ring_div k n d`,
      REPEAT GEN_TAC THEN FIELD_TAC) in
    let jq_f3 = prove
     (`!(k:A ring) d qq t0.
         field k /\ d IN ring_carrier k /\ qq IN ring_carrier k /\
         t0 IN ring_carrier k /\ ~(qq = ring_0 k)
         ==> ring_mul k (ring_sub k (ring_div k d qq) t0) qq =
             ring_sub k d (ring_mul k t0 qq)`,
      REPEAT GEN_TAC THEN FIELD_TAC) in
    let jq_f4 = prove
     (`!(k:A ring) d n qq.
         field k /\ d IN ring_carrier k /\ n IN ring_carrier k /\
         qq IN ring_carrier k /\ ~(qq = ring_0 k)
         ==> ring_mul k
              (ring_mul k (ring_div k d qq) (ring_pow k (ring_div k n qq) 2))
              (ring_pow k qq 3) =
             ring_mul k d (ring_pow k n 2)`,
      REPEAT GEN_TAC THEN FIELD_TAC) in
    let jq_nz = prove
     (`!(k:A ring) u v.
         field k /\ u IN ring_carrier k /\ v IN ring_carrier k /\
         ~(u = ring_0 k) /\ ~(v = ring_0 k)
         ==> ~(ring_div k u v = ring_0 k)`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `u:A`; `v:A`] jr_divmul) THEN
      ASM_SIMP_TAC[RING_MUL_RZERO]) in
    let jq_alg = prove
     (`!(r:A ring) u qq g qm be q3e c te.
         u IN ring_carrier r /\ qq IN ring_carrier r /\ g IN ring_carrier r /\
         qm IN ring_carrier r /\ be IN ring_carrier r /\
           q3e IN ring_carrier r /\
         c IN ring_carrier r /\ te IN ring_carrier r /\
         ring_mul r (ring_pow r (ring_mul r (ring_pow r u 2) g) 12) be =
         ring_mul r (ring_pow r c 12) te
         ==> ring_mul r
              (ring_mul r (ring_mul r (ring_pow r (ring_mul r u qq) 24)
                                      (ring_pow r (ring_mul r qm g) 12)) be)
              q3e =
             ring_mul r
              (ring_mul r (ring_mul r (ring_pow r c 12) (ring_mul r te q3e))
                          (ring_pow r qq 24))
              (ring_pow r qm 12)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_mul r
         (ring_mul r (ring_mul r (ring_pow r (ring_mul r u qq) 24)
                                 (ring_pow r (ring_mul r qm g) 12)) be) q3e =
        ring_mul r (ring_mul r (ring_pow r (ring_mul r (ring_pow r u
          2) g) 12) be)
         (ring_mul r q3e (ring_mul r (ring_pow r qq 24) (ring_pow r
           (qm:A) 12)))`
      SUBST1_TAC THENL [RING_TAC; ASM_REWRITE_TAC[] THEN RING_TAC]) in
    prove
   (`!q (k:A ring) l t0 g m d n qq.
       field k /\ prime q /\ ~(q = 2) /\ ring_char k = q /\
       l IN ring_carrier k /\ ~(l = ring_0 k) /\ ~(l = ring_1 k) /\
       t0 IN ring_carrier k /\ g IN ring_carrier k /\
       ring_mul k (ring_pow k l 2) (ring_pow k (ring_sub k l (ring_1
         k)) 2) = d /\
       ring_mul k (ring_of_num k 256)
        (ring_pow k (ring_add k (ring_sub k (ring_pow k l 2) l) (ring_1 k)) 3) =
       n /\
       ring_sub k n (ring_mul k (ring_of_num k 1728) d) = qq /\
       ~(n = ring_0 k) /\ ~(qq = ring_0 k) /\
       ec_hasse_invariant q
        (k,ring_1 k,ring_0 k,ring_0 k,
         ring_mul k (ring_neg k (ring_of_num k 36)) (ring_div k d qq),
         ring_neg k (ring_div k d qq)) =
       ring_mul k (ring_pow k (ring_sub k (ring_div k d qq) t0) 2) g
       ==> ring_mul k
            (ring_mul k
              (ring_mul k (ring_pow k (ring_sub k d (ring_mul k t0 qq)) 24)
                          (ring_pow k (ring_mul k (ring_pow k qq m) g) 12))
              (ring_pow k (ring_mul k (ring_of_num k 16) d) (q - 1)))
            (ring_pow k (ring_pow k qq 3) (q - 1)) =
           ring_mul k
            (ring_mul k
              (ring_mul k
                (ring_pow k
                  (ring_mul k
                    (ring_pow k (ring_neg k (ring_of_num k 4)) ((q - 1) DIV 2))
                    (poly_eval k (hasse_poly k) l)) 12)
                (ring_pow k (ring_mul k d (ring_pow k n 2)) (q - 1)))
              (ring_pow k qq 24))
            (ring_pow k (ring_pow k qq m) 12)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k /\ (n:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:A`] (prove
       (`!(k:A ring) l. l IN ring_carrier k
           ==> ring_mul k (ring_pow k l 2) (ring_pow k (ring_sub k l
             (ring_1 k)) 2)
               IN ring_carrier k /\
               ring_mul k (ring_of_num k 256)
                (ring_pow k (ring_add k (ring_sub k (ring_pow k l 2) l)
                  (ring_1 k)) 3) IN ring_carrier k`,
        REPEAT STRIP_TAC THEN
        REPEAT(((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_SUB ORELSE
                 MATCH_MP_TAC RING_MUL) THEN CONJ_TAC) ORELSE
               MATCH_MP_TAC RING_POW) THEN
        ASM_REWRITE_TAC[RING_OF_NUM; RING_1]))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(qq:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "qq" THEN MATCH_MP_TAC RING_SUB THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(d:A = ring_0 k)` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   INTEGRAL_DOMAIN_POW_EQ_0; RING_POW; RING_SUB; RING_1;
                   RING_SUB_EQ_0] THEN
      ASM_REWRITE_TAC[ARITH];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `d:A`; `n:A`] jq_f1) THEN
    MP_TAC(ISPECL [`k:A ring`; `d:A`; `n:A`] jq_f2) THEN
    MP_TAC(ISPECL [`k:A ring`; `d:A`; `n:A`; `qq:A`] jq_f4) THEN
    MP_TAC(ISPECL [`k:A ring`; `d:A`; `qq:A`; `t0:A`] jq_f3) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`; `l:A`; `ring_div k d qq:A`] jr_pt) THEN
    ASM_REWRITE_TAC[legendre_j] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_DIV; jq_nz]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `ring_sub k d (ring_mul k t0 qq) =
      ring_mul k (ring_sub k (ring_div k d qq) t0) (qq:A) /\
      ring_mul k d (ring_pow k n 2) =
      ring_mul k (ring_mul k (ring_div k d qq) (ring_pow k (ring_div k n qq) 2))
        (ring_pow k (qq:A) 3)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    W(fun (_,w) -> let t = find_term (fun t -> can (term_match []
        `ring_pow k (ring_mul k (ring_mul k (x:A) y) z) (q - 1)`) t) w in
      MP_TAC(PART_MATCH (lhand o rand) RING_MUL_POW t)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_DIV; RING_MUL; RING_POW; RING_ADD; RING_1; RING_OF_NUM];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC jq_alg THEN
    ASM_SIMP_TAC[RING_SUB; RING_DIV; RING_MUL; RING_POW; RING_ADD; RING_1;
                 RING_OF_NUM; RING_NEG; POLY_EVAL] THEN
    REPEAT((MATCH_MP_TAC RING_MUL THEN CONJ_TAC) ORELSE MATCH_MP_TAC
      RING_POW) THEN
    ASM_SIMP_TAC[RING_DIV]) in
  let jr_carr_tac =
    REPEAT(((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_SUB ORELSE
             MATCH_MP_TAC RING_MUL) THEN CONJ_TAC) ORELSE
           MATCH_MP_TAC RING_POW ORELSE MATCH_MP_TAC RING_NEG) THEN
    ASM_REWRITE_TAC[POLY_VAR_UNIV; POLY_CONST; RING_1; RING_OF_NUM; RING_0] in
  let jr_pcarr_tac : tactic = fun (asl,w as g) ->
    let isop t = try let f,args = strip_comb t in
      mem (fst(dest_const f)) ["ring_add";"ring_sub";"ring_mul";"ring_pow"] &&
      length args = 3 &&
      fst(dest_const(fst(strip_comb(hd args)))) = "poly_ring"
      with Failure _ -> false in
    let tms = find_terms isop w in
    let mk_in t = let r = hd(snd(strip_comb t)) and ty = type_of t in
      mk_comb(mk_comb(mk_const("IN",[ty,`:A`]),t),
              mk_comb(mk_const("ring_carrier",[ty,`:A`]),r)) in
    MAP_EVERY (fun t -> SUBGOAL_THEN (mk_in t) ASSUME_TAC THENL
      [jr_carr_tac; ALL_TAC]) tms g in
  let jr_pev = prove
   (`!(k:A ring) x.
       x IN ring_carrier k
       ==> poly_eval k
            (ring_mul (poly_ring k (:1))
              (ring_pow (poly_ring k (:1)) (poly_var k one) 2)
              (ring_pow (poly_ring k (:1))
                (ring_sub (poly_ring k (:1)) (poly_var k one)
                  (poly_const k (ring_1 k))) 2)) x =
           ring_mul k (ring_pow k x 2) (ring_pow k (ring_sub k x
             (ring_1 k)) 2) /\
           poly_eval k
            (ring_mul (poly_ring k (:1)) (poly_const k (ring_of_num k 256))
              (ring_pow (poly_ring k (:1))
                (ring_add (poly_ring k (:1))
                  (ring_sub (poly_ring k (:1))
                    (ring_pow (poly_ring k (:1)) (poly_var k one) 2)
                    (poly_var k one))
                  (poly_const k (ring_1 k))) 3)) x =
           ring_mul k (ring_of_num k 256)
            (ring_pow k (ring_add k (ring_sub k (ring_pow k x 2) x)
              (ring_1 k)) 3)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN jr_pcarr_tac THEN
    ASM_SIMP_TAC[jr_ev; POLY_EVAL_VAR; POLY_EVAL_CONST; RING_1; RING_OF_NUM;
                 POLY_VAR_UNIV; POLY_CONST]) in
  let jr_hev = prove
     (`!q (k:A ring) t.
         t IN ring_carrier k
         ==> poly_eval k
               (ec_hasse_invariant q
                 (poly_ring k (:1),ring_1 (poly_ring k (:1)),
                  ring_0 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
                  ring_mul (poly_ring k (:1))
                   (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring
                     k (:1)) 36))
                   (poly_var k one),
                  ring_neg (poly_ring k (:1)) (poly_var k one))) t =
             ec_hasse_invariant q
              (k,ring_1 k,ring_0 k,ring_0 k,
               ring_mul k (ring_neg k (ring_of_num k 36)) t,ring_neg k t)`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[poly_eval] THEN
      SUBGOAL_THEN `ring_homomorphism(poly_ring k (:1),k)
                      (\p. poly_evaluate (k:A ring) p (\v:1. t))`
                        ASSUME_TAC THENL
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
  let gc_nz3 = prove
   (`!(k:A ring) a b c.
       integral_domain k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
       c IN ring_carrier k /\ ~(ring_mul k a (ring_mul k b c) = ring_0 k)
       ==> ~(a = ring_0 k) /\ ~(b = ring_0 k) /\ ~(c = ring_0 k)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
    UNDISCH_TAC `~(ring_mul k a (ring_mul k b c) = ring_0 (k:A ring))` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL; DE_MORGAN_THM]) in
  let gc_split3_tac : tactic =
    FIRST_ASSUM(fun th ->
      let e = dest_neg(concl th) in
      let f,args = strip_comb(lhs e) in
      if fst(dest_const f) <> "ring_mul" || length args <> 3 then failwith
        "gc_split3" else
      let f2,args2 = strip_comb(el 2 args) in
      if fst(dest_const f2) <> "ring_mul" || length args2 <> 3 then failwith
        "gc_split3" else
      MP_TAC(ISPECL [el 0 args; el 1 args; el 1 args2; el 2 args2] gc_nz3) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN REPEAT CONJ_TAC THEN
         jr_carr_tac;
        STRIP_TAC]) in
  let gc_carr_tac =
    REPEAT(CONJ_TAC ORELSE ((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC
      RING_SUB ORELSE
             MATCH_MP_TAC RING_MUL) THEN CONJ_TAC) ORELSE
           MATCH_MP_TAC RING_POW ORELSE MATCH_MP_TAC RING_NEG ORELSE
           CHANGED_TAC(REWRITE_TAC[POLY_CONST])) THEN
    ASM_REWRITE_TAC[POLY_VAR_UNIV; POLY_CONST; RING_1; RING_OF_NUM; RING_0;
                    SSC_HASSE_POLY] in
  let gc_pcarr_tac : tactic = fun (asl,w as g) ->
    let isop t = try let f,args = strip_comb t in
      mem (fst(dest_const f)) ["ring_add";"ring_sub";"ring_mul";"ring_pow"] &&
      length args = 3 &&
      fst(dest_const(fst(strip_comb(hd args)))) = "poly_ring"
      with Failure _ -> false in
    let tms = find_terms isop w in
    let mk_in t = let r = hd(snd(strip_comb t)) and ty = type_of t in
      mk_comb(mk_comb(mk_const("IN",[ty,`:A`]),t),
              mk_comb(mk_const("ring_carrier",[ty,`:A`]),r)) in
    MAP_EVERY (fun t -> (SUBGOAL_THEN (mk_in t) ASSUME_TAC THENL
      [gc_carr_tac THEN NO_TAC; ALL_TAC]) ORELSE ALL_TAC) tms g in
  let gc_evsub = prove
   (`!(k:A ring) z p r.
       z IN ring_carrier k /\ p IN ring_carrier(poly_ring k (:1)) /\
       r IN ring_carrier(poly_ring k (:1))
       ==> poly_eval k (ring_sub (poly_ring k (:1)) p r) z =
           ring_sub k (poly_eval k p z) (poly_eval k r z)`,
    MESON_TAC[jr_ev]) in
  let jr_poly = prove
   (`!q (k:A ring) t0 G Gh m l0 Pd Pn Q.
       algebraically_closed_field k /\ prime q /\ ~(q = 2) /\ ring_char k = q /\
       t0 IN ring_carrier k /\ l0 IN ring_carrier k /\
       G IN ring_carrier (poly_ring k (:1)) /\ Gh IN ring_carrier
         (poly_ring k (:1)) /\
       Pd = ring_mul (poly_ring k (:1))
                (ring_pow (poly_ring k (:1)) (poly_var k one) 2)
                (ring_pow (poly_ring k (:1))
                  (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k
                    (ring_1 k))) 2) /\
       Pn = ring_mul (poly_ring k (:1)) (poly_const k (ring_of_num k 256))
                (ring_pow (poly_ring k (:1))
                  (ring_add (poly_ring k (:1))
                    (ring_sub (poly_ring k (:1)) (ring_pow (poly_ring k (:1))
                      (poly_var k one) 2)
                      (poly_var k one))
                    (poly_const k (ring_1 k))) 3) /\
       Q = ring_sub (poly_ring k (:1)) Pn
            (ring_mul (poly_ring k (:1)) (poly_const k (ring_of_num k
              1728)) Pd) /\
       (!x. x IN ring_carrier k /\ ~(poly_eval k Q x = ring_0 k)
            ==> poly_eval k Gh x =
                ring_mul k (ring_pow k (poly_eval k Q x) m)
                 (poly_eval k G (ring_div k (poly_eval k Pd x) (poly_eval
                   k Q x)))) /\
       ec_hasse_invariant q
          ((poly_ring k (:1)),ring_1 (poly_ring k (:1)),ring_0 (poly_ring k
            (:1)),ring_0 (poly_ring k (:1)),
           ring_mul (poly_ring k (:1)) (ring_neg (poly_ring k (:1)) (ring_of_num
             (poly_ring k (:1)) 36)) (poly_var k one),
           ring_neg (poly_ring k (:1)) (poly_var k one)) =
       ring_mul (poly_ring k (:1))
        (ring_pow (poly_ring k (:1)) (ring_sub (poly_ring k (:1)) (poly_var k
          one) (poly_const k t0)) 2) G /\
       ~(poly_eval k (ring_mul (poly_ring k (:1)) Pd (ring_mul (poly_ring k
         (:1)) Pn Q)) l0 = ring_0 k)
       ==> ring_mul (poly_ring k (:1))
            (ring_mul (poly_ring k (:1))
              (ring_mul (poly_ring k (:1))
                (ring_pow (poly_ring k (:1))
                  (ring_sub (poly_ring k (:1)) Pd (ring_mul (poly_ring k (:1))
                    (poly_const k t0) Q)) 24)
                (ring_pow (poly_ring k (:1)) Gh 12))
              (ring_pow (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
                (poly_const k (ring_of_num k 16)) Pd)
                (q - 1)))
            (ring_pow (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) Q
              3) (q - 1)) =
           ring_mul (poly_ring k (:1))
            (ring_mul (poly_ring k (:1))
              (ring_mul (poly_ring k (:1))
                (ring_pow (poly_ring k (:1))
                  (ring_mul (poly_ring k (:1))
                    (poly_const k
                      (ring_pow k (ring_neg k (ring_of_num k 4)) ((q
                        - 1) DIV 2)))
                    (hasse_poly k)) 12)
                (ring_pow (poly_ring k (:1)) (ring_mul (poly_ring k (:1)) Pd
                  (ring_pow (poly_ring k (:1)) Pn 2)) (q - 1)))
              (ring_pow (poly_ring k (:1)) Q 24))
            (ring_pow (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) Q m) 12)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[algebraically_closed_field]; ALL_TAC] THEN
    SUBGOAL_THEN `Pd IN ring_carrier (poly_ring (k:A ring) (:1)) /\
      Pn IN ring_carrier (poly_ring (k:A ring) (:1)) /\
                  Q IN ring_carrier (poly_ring (k:A ring) (:1))`
                    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN jr_pcarr_tac THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier (k:A ring)
          ==> poly_eval k Pd x =
              ring_mul k (ring_pow k x 2) (ring_pow k (ring_sub k x
                (ring_1 k)) 2) /\
              poly_eval k Pn x =
              ring_mul k (ring_of_num k 256)
               (ring_pow k (ring_add k (ring_sub k (ring_pow k x 2) x)
                 (ring_1 k)) 3) /\
              poly_eval k Q x =
              ring_sub k (poly_eval k Pn x)
               (ring_mul k (ring_of_num k 1728) (poly_eval k Pd x))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `x:A`] jr_pev) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN jr_pcarr_tac THEN
      ASM_SIMP_TAC[jr_ev; POLY_EVAL_VAR; POLY_EVAL_CONST; RING_1; RING_OF_NUM;
                   POLY_VAR_UNIV; POLY_CONST];
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(fun th -> let c = concl th in
      if is_eq c && is_var(lhs c) && mem (fst(dest_var(lhs c))) ["Pd";"Pn";"Q"]
      then ALL_TAC else NO_TAC)) THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier (k:A ring) /\ ~(poly_eval k (ring_mul (poly_ring
       (k:A ring) (:1)) Pd (ring_mul (poly_ring (k:A ring) (:1)) Pn Q))
         x = ring_0 k)
          ==> poly_eval k (ring_mul (poly_ring (k:A ring) (:1))
            (ring_mul (poly_ring (k:A ring) (:1))
              (ring_mul (poly_ring (k:A ring) (:1))
                (ring_pow (poly_ring (k:A ring) (:1))
                  (ring_sub (poly_ring (k:A ring) (:1)) Pd (ring_mul (poly_ring
                    (k:A ring) (:1)) (poly_const k t0) Q)) 24)
                (ring_pow (poly_ring (k:A ring) (:1)) Gh 12))
              (ring_pow (poly_ring (k:A ring) (:1)) (ring_mul (poly_ring (k:A
                ring) (:1)) (poly_const k (ring_of_num k 16)) Pd)
                (q - 1)))
            (ring_pow (poly_ring (k:A ring) (:1)) (ring_pow (poly_ring (k:A
              ring) (:1)) Q 3) (q - 1))) x = poly_eval k (ring_mul (poly_ring
                (k:A ring) (:1))
            (ring_mul (poly_ring (k:A ring) (:1))
              (ring_mul (poly_ring (k:A ring) (:1))
                (ring_pow (poly_ring (k:A ring) (:1))
                  (ring_mul (poly_ring (k:A ring) (:1))
                    (poly_const k
                      (ring_pow k (ring_neg k (ring_of_num k 4)) ((q
                        - 1) DIV 2)))
                    (hasse_poly k)) 12)
                (ring_pow (poly_ring (k:A ring) (:1)) (ring_mul (poly_ring (k:A
                  ring) (:1)) Pd (ring_pow (poly_ring (k:A ring) (:1)) Pn
                    2)) (q - 1)))
              (ring_pow (poly_ring (k:A ring) (:1)) Q 24))
            (ring_pow (poly_ring (k:A ring) (:1)) (ring_pow (poly_ring (k:A
              ring) (:1)) Q m) 12)) x`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
        can (find_term ((=) `poly_eval:A ring->((1->num)->A)->A->A`))
          (concl th) && free_in `x:A` (concl th))) THEN
      ASM_SIMP_TAC[jr_ev; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN; POLY_EVAL; DE_MORGAN_THM] THEN
      STRIP_TAC THEN gc_split3_tac THEN
      SUBGOAL_THEN `~(x:A = ring_0 k) /\ ~(x = ring_1 k)` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `~(ring_mul k (ring_pow k x 2) (ring_pow k (ring_sub k x
           (ring_1 k)) 2) =
            ring_0 (k:A ring))` THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                     INTEGRAL_DOMAIN_POW_EQ_0; RING_POW; RING_SUB; RING_1;
                     RING_SUB_EQ_0; ARITH; DE_MORGAN_THM];
        ALL_TAC] THEN
      gc_pcarr_tac THEN
      ASM_SIMP_TAC[jr_ev; POLY_EVAL_CONST; RING_OF_NUM; RING_POW; RING_NEG;
                   POLY_CONST; SSC_HASSE_POLY] THEN
      gc_pcarr_tac THEN
      ASM_SIMP_TAC[jr_ev; POLY_EVAL_CONST; POLY_EVAL_VAR; POLY_VAR_UNIV; RING_1;
                   RING_OF_NUM; RING_POW; RING_NEG; POLY_CONST;
                     SSC_HASSE_POLY] THEN
      MATCH_MP_TAC jr_ptq THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[POLY_EVAL] THEN
      MP_TAC(ISPECL [`q:num`; `k:A ring`;
        `ring_div k (ring_mul k (ring_pow k x 2)
           (ring_pow k (ring_sub k x (ring_1 k)) 2))
         (ring_sub k (ring_mul k (ring_of_num k 256)
           (ring_pow k (ring_add k (ring_sub k (ring_pow k x 2) x)
             (ring_1 k)) 3))
           (ring_mul k (ring_of_num k 1728) (ring_mul k (ring_pow k x 2)
             (ring_pow k (ring_sub k x (ring_1 k)) 2)))):A`] jr_hev) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC RING_DIV THEN gc_carr_tac; DISCH_THEN(SUBST1_TAC
         o SYM)] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_div k (ring_mul k (ring_pow k x 2)
           (ring_pow k (ring_sub k x (ring_1 k)) 2))
         (ring_sub k (ring_mul k (ring_of_num k 256)
           (ring_pow k (ring_add k (ring_sub k (ring_pow k x 2) x)
             (ring_1 k)) 3))
           (ring_mul k (ring_of_num k 1728) (ring_mul k (ring_pow k x 2)
             (ring_pow k (ring_sub k x (ring_1 k)) 2)))) IN
               ring_carrier (k:A ring)`
      MP_TAC THENL [MATCH_MP_TAC RING_DIV THEN gc_carr_tac; ALL_TAC] THEN
      SPEC_TAC(`ring_div k (ring_mul k (ring_pow k x 2)
           (ring_pow k (ring_sub k x (ring_1 k)) 2))
         (ring_sub k (ring_mul k (ring_of_num k 256)
           (ring_pow k (ring_add k (ring_sub k (ring_pow k x 2) x)
             (ring_1 k)) 3))
           (ring_mul k (ring_of_num k 1728) (ring_mul k (ring_pow k x 2)
             (ring_pow k (ring_sub k x (ring_1 k)) 2)))):A`,`t:A`) THEN
      REPEAT STRIP_TAC THEN gc_pcarr_tac THEN
      ASM_SIMP_TAC[jr_ev; POLY_EVAL_VAR; POLY_EVAL_CONST; POLY_VAR_UNIV;
                   POLY_CONST];
      ALL_TAC] THEN
    gc_pcarr_tac THEN
    MATCH_MP_TAC(MESON[] `(~((a:(1->num)->A) = b) ==> F) ==> a = b`) THEN
      DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_sub (poly_ring (k:A ring) (:1)) (ring_mul
      (poly_ring (k:A ring) (:1))
            (ring_mul (poly_ring (k:A ring) (:1))
              (ring_mul (poly_ring (k:A ring) (:1))
                (ring_pow (poly_ring (k:A ring) (:1))
                  (ring_sub (poly_ring (k:A ring) (:1)) Pd (ring_mul (poly_ring
                    (k:A ring) (:1)) (poly_const k t0) Q)) 24)
                (ring_pow (poly_ring (k:A ring) (:1)) Gh 12))
              (ring_pow (poly_ring (k:A ring) (:1)) (ring_mul (poly_ring (k:A
                ring) (:1)) (poly_const k (ring_of_num k 16)) Pd)
                (q - 1)))
            (ring_pow (poly_ring (k:A ring) (:1)) (ring_pow (poly_ring (k:A
              ring) (:1)) Q 3) (q - 1))) (ring_mul (poly_ring (k:A ring) (:1))
            (ring_mul (poly_ring (k:A ring) (:1))
              (ring_mul (poly_ring (k:A ring) (:1))
                (ring_pow (poly_ring (k:A ring) (:1))
                  (ring_mul (poly_ring (k:A ring) (:1))
                    (poly_const k
                      (ring_pow k (ring_neg k (ring_of_num k 4)) ((q
                        - 1) DIV 2)))
                    (hasse_poly k)) 12)
                (ring_pow (poly_ring (k:A ring) (:1)) (ring_mul (poly_ring (k:A
                  ring) (:1)) Pd (ring_pow (poly_ring (k:A ring) (:1)) Pn
                    2)) (q - 1)))
              (ring_pow (poly_ring (k:A ring) (:1)) Q 24))
            (ring_pow (poly_ring (k:A ring) (:1)) (ring_pow (poly_ring (k:A
              ring) (:1)) Q m) 12))`] POLY_ROOT_BOUND) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB; RING_SUB_EQ_0] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_mul (poly_ring (k:A ring) (:1)) Pd
      (ring_mul (poly_ring (k:A ring) (:1)) Pn Q)`] POLY_ROOT_BOUND) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(poly_eval k (ring_mul (poly_ring (k:A ring) (:1)) Pd
        (ring_mul (poly_ring (k:A ring) (:1)) Pn Q)) l0 = ring_0 (k:A
          ring))` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[POLY_RING_CLAUSES; POLY_EVAL_0];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPEC `k:A ring` ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IMP_IMP; INFINITE] THEN
    MATCH_MP_TAC(MESON[FINITE_UNION; FINITE_SUBSET]
     `(s:A->bool) SUBSET t UNION u ==> ~FINITE s /\ FINITE t ==>
       ~FINITE u`) THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `poly_eval k (ring_mul (poly_ring (k:A ring) (:1)) Pd
      (ring_mul (poly_ring (k:A ring) (:1)) Pn Q)) x = ring_0 (k:A ring)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> let c = concl th in
      if is_forall c && is_imp(snd(dest_forall c)) &&
         is_conj(lhand(snd(dest_forall c))) &&
         free_in `Pd:(1->num)->A` (lhand(snd(dest_forall c)))
      then MP_TAC(SPEC `x:A` th) else NO_TAC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_SIMP_TAC[gc_evsub; RING_SUB_EQ_0; POLY_EVAL]) in
  let gc_evl0 = prove
   (`!(k:A ring) z l. z IN ring_carrier k /\ l IN ring_carrier k
       ==> poly_eval k (ring_sub (poly_ring k (:1)) (poly_var k one)
         (poly_const k l)) z =
           ring_sub k z l`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[gc_evsub; POLY_EVAL_VAR; POLY_EVAL_CONST; POLY_VAR_UNIV;
      POLY_CONST]) in
  let gc_re0 = prove
   (`!(r:B ring) l d. l IN ring_carrier r /\ d IN ring_carrier r
       ==> ring_mul r l (ring_mul r l d) = ring_mul r (ring_pow r l 2) d`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let gc_re1 = prove
   (`!(r:B ring) l a b1 b2 b3.
       l IN ring_carrier r /\ a IN ring_carrier r /\ b1 IN ring_carrier r /\
       b2 IN ring_carrier r /\ b3 IN ring_carrier r
       ==> ring_mul r (ring_mul r (ring_mul r (ring_pow r (ring_mul r l a) 24)
         b1) b2) b3 =
           ring_mul r (ring_pow r l 12)
            (ring_mul r (ring_mul r (ring_mul r (ring_mul r (ring_pow r l 12)
              (ring_pow r a 24)) b1) b2) b3)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let gc_re2 = prove
   (`!(r:B ring) c l d v1 v2 v3.
       c IN ring_carrier r /\ l IN ring_carrier r /\ d IN ring_carrier r /\
       v1 IN ring_carrier r /\ v2 IN ring_carrier r /\ v3 IN ring_carrier r
       ==> ring_mul r (ring_mul r (ring_mul r (ring_pow r (ring_mul r c
         (ring_mul r l d)) 12)
             v1) v2) v3 =
           ring_mul r (ring_pow r l 12)
            (ring_mul r (ring_mul r (ring_mul r (ring_pow r (ring_mul r c d) 12)
              v1) v2) v3)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let gc_nz7 = prove
   (`!(r:B ring) c d v1 v2 v3.
       integral_domain r /\ c IN ring_carrier r /\ d IN ring_carrier r /\
       v1 IN ring_carrier r /\ v2 IN ring_carrier r /\ v3 IN ring_carrier r /\
       ~(c = ring_0 r) /\ ~(d = ring_0 r) /\ ~(v1 = ring_0 r) /\
         ~(v2 = ring_0 r) /\
       ~(v3 = ring_0 r)
       ==> ~(ring_mul r (ring_mul r (ring_mul r (ring_pow r (ring_mul r c d) 12)
         v1) v2) v3 =
             ring_0 r)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul r c d IN ring_carrier (r:B ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow r (ring_mul r c d) 12 IN ring_carrier (r:B ring)`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul r (ring_pow r (ring_mul r c d) 12) v1 IN
      ring_carrier (r:B ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul r (ring_mul r (ring_pow r (ring_mul r c d)
      12) v1) v2 IN
                  ring_carrier (r:B ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    UNDISCH_TAC `ring_mul r (ring_mul r (ring_mul r (ring_pow r (ring_mul r c d)
      12) v1) v2) v3 =
                 ring_0 (r:B ring)` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0; ARITH]) in
  let jr_mult = prove
   (`!(k:A ring) l0 c Dh A B1 B2 B3 V1 V2 V3.
       field k /\ l0 IN ring_carrier k /\ c IN ring_carrier k /\
         ~(c = ring_0 k) /\
       Dh IN ring_carrier (poly_ring k (:1)) /\ A IN ring_carrier
         (poly_ring k (:1)) /\
       B1 IN ring_carrier (poly_ring k (:1)) /\ B2 IN ring_carrier
         (poly_ring k (:1)) /\
       B3 IN ring_carrier (poly_ring k (:1)) /\ V1 IN ring_carrier
         (poly_ring k (:1)) /\
       V2 IN ring_carrier (poly_ring k (:1)) /\ V3 IN ring_carrier
         (poly_ring k (:1)) /\
       ring_squarefree (poly_ring k (:1)) Dh /\
       poly_eval k Dh l0 = ring_0 k /\ poly_eval k A l0 = ring_0 k /\
       ~(poly_eval k V1 l0 = ring_0 k) /\ ~(poly_eval k V2 l0 = ring_0 k) /\
       ~(poly_eval k V3 l0 = ring_0 k) /\
       ring_mul (poly_ring k (:1))
        (ring_mul (poly_ring k (:1))
          (ring_mul (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) A 24)
            B1) B2) B3 =
       ring_mul (poly_ring k (:1))
        (ring_mul (poly_ring k (:1))
          (ring_mul (poly_ring k (:1))
            (ring_pow (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
              (poly_const k c) Dh) 12)
            V1) V2) V3
       ==> F`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `integral_domain (poly_ring (k:A ring) (:1))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN];
       ALL_TAC] THEN
    SUBGOAL_THEN `poly_const k (c:A) IN ring_carrier (poly_ring (k:A ring)
      (:1))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
    ABBREV_TAC `L = ring_sub (poly_ring (k:A ring) (:1)) (poly_var k one)
      (poly_const k l0)` THEN
    SUBGOAL_THEN `(L:(1->num)->A) IN ring_carrier (poly_ring (k:A ring) (:1)) /\
                  poly_eval k L l0 = ring_0 k`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "L" THEN CONJ_TAC THENL
       [gc_carr_tac;
        MP_TAC(ISPECL [`k:A ring`; `l0:A`; `l0:A`] gc_evl0) THEN
        ASM_SIMP_TAC[RING_SUB_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!p:(1->num)->A. p IN ring_carrier (poly_ring (k:A
      ring) (:1)) /\
         poly_eval k p l0 = ring_0 k
         ==> ?p1. p1 IN ring_carrier (poly_ring k (:1)) /\
           p = ring_mul (poly_ring k (:1)) L p1`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l0:A`; `p:(1->num)->A`]
        POLY_DIVIDES_X_MINUS_ROOT_EQ) THEN
      ASM_REWRITE_TAC[ring_divides] THEN EXPAND_TAC "L" THEN
      REWRITE_TAC[POLY_RING_CLAUSES] THEN MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `A:(1->num)->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `A1:(1->num)->A` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o SPEC `Dh:(1->num)->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `D1:(1->num)->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(poly_eval k D1 (l0:A) = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `D1:(1->num)->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `D2:(1->num)->A` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `ring_squarefree (poly_ring k (:1)) (Dh:(1->num)->A)` THEN
      REWRITE_TAC[ring_squarefree] THEN
      DISCH_THEN(MP_TAC o SPEC `L:(1->num)->A` o CONJUNCT2) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[ring_divides] THEN
        ASM_SIMP_TAC[RING_POW; RING_MUL] THEN EXISTS_TAC `D2:(1->num)->A` THEN
        ASM_SIMP_TAC[gc_re0];
        DISCH_THEN(MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_unit]) THEN
        DISCH_THEN(X_CHOOSE_THEN `u:(1->num)->A` STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM(MP_TAC o AP_TERM `poly_eval (k:A ring)` o check (fun th ->
          is_eq(concl th) && rand(concl th) = `ring_1 (poly_ring (k:A ring)
            (:1))`)) THEN
        DISCH_THEN(MP_TAC o C AP_THM `l0:A`) THEN
        ASM_SIMP_TAC[jr_ev; RING_MUL_LZERO; POLY_EVAL] THEN
        REWRITE_TAC[POLY_RING_CLAUSES; POLY_EVAL_1] THEN
        ASM_SMT_TAC[FIELD_NONTRIVIAL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_pow (poly_ring k (:1)) (L:(1->num)->A) 12 = ring_0
      (poly_ring (k:A ring) (:1)))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; ARITH] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_add k (l0:A) (ring_1 k)`;
        `l0:A`] gc_evl0) THEN
      ASM_SIMP_TAC[RING_ADD; RING_1] THEN
      ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_EVAL_0] THEN
      ASM_SIMP_TAC[RING_RULE `ring_sub (r:A ring) (ring_add r (l:A) (ring_1 r))
        l = ring_1 r`] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) L 12)
       (ring_mul (poly_ring k (:1)) (ring_mul (poly_ring k (:1)) (ring_mul
         (poly_ring k (:1))
         (ring_mul (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) L 12)
           (ring_pow (poly_ring k (:1)) A1 24)) B1) B2) B3) =
      ring_mul (poly_ring k (:1)) (ring_pow (poly_ring k (:1)) L 12)
       (ring_mul (poly_ring k (:1)) (ring_mul (poly_ring k (:1)) (ring_mul
         (poly_ring k (:1))
         (ring_pow (poly_ring k (:1)) (ring_mul (poly_ring k (:1)) (poly_const
           k c) D1) 12)
          V1) V2) (V3:(1->num)->A))`
    MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `24`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[gc_re1; gc_re2];
      ALL_TAC] THEN
    gc_pcarr_tac THEN ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_LCANCEL_EQ] THEN
    DISCH_THEN(MP_TAC o AP_TERM `poly_eval (k:A ring)`) THEN
    DISCH_THEN(MP_TAC o C AP_THM `l0:A`) THEN
    ASM_SIMP_TAC[jr_ev; POLY_EVAL_CONST; RING_POW_ZERO; ARITH;
      RING_MUL_LZERO; RING_MUL;
                 RING_POW; POLY_EVAL] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN MATCH_MP_TAC gc_nz7 THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; POLY_EVAL]) in
  let gc_re3 = prove
   (`!(r:B ring) n d i c. n IN ring_carrier r /\ d IN ring_carrier r /\
     i IN ring_carrier r /\
       c IN ring_carrier r
       ==> ring_mul r (ring_sub r (ring_mul r n i) c) d =
           ring_sub r (ring_mul r n (ring_mul r d i)) (ring_mul r c d)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let jr_l0 = prove
   (`!q (k:A ring) a.
       prime q /\ 5 <= q /\ algebraically_closed_field k /\ ring_char k = q /\
       a IN ec_ssjset q k /\ ~(a = ring_0 k) /\ ~(a = ring_of_num k 1728)
       ==> ?l0. l0 IN ring_carrier k /\ poly_eval k (hasse_poly k) l0
         = ring_0 k /\
                ~(ring_mul k (ring_pow k l0 2) (ring_pow k (ring_sub k l0
                  (ring_1 k)) 2) =
                  ring_0 k) /\
                ~(ring_mul k (ring_of_num k 256)
                   (ring_pow k (ring_add k (ring_sub k (ring_pow k l0 2) l0)
                     (ring_1 k)) 3) =
                  ring_0 k) /\
                ~(ring_sub k (ring_mul k (ring_of_num k 256)
                   (ring_pow k (ring_add k (ring_sub k (ring_pow k l0 2) l0)
                     (ring_1 k)) 3))
                   (ring_mul k (ring_of_num k 1728)
                     (ring_mul k (ring_pow k l0 2) (ring_pow k (ring_sub k l0
                       (ring_1 k)) 2))) =
                  ring_0 k) /\
                ring_mul k (ring_sub k a (ring_of_num k 1728))
                  (ring_mul k (ring_pow k l0 2) (ring_pow k (ring_sub k l0
                    (ring_1 k)) 2)) =
                ring_sub k (ring_mul k (ring_of_num k 256)
                   (ring_pow k (ring_add k (ring_sub k (ring_pow k l0 2) l0)
                     (ring_1 k)) 3))
                   (ring_mul k (ring_of_num k 1728)
                     (ring_mul k (ring_pow k l0 2) (ring_pow k (ring_sub k l0
                       (ring_1 k)) 2)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 2) /\ field (k:A ring)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[algebraically_closed_field]];
       ALL_TAC] THEN
    UNDISCH_TAC `(a:A) IN ec_ssjset q k` THEN
    ASM_SIMP_TAC[EC_SSJSET_EQ_SS_JSET_HASSE;
      SS_JSET_HASSE_EQ_IMAGE_LEGENDRE_J] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `l0:A` (CONJUNCTS_THEN2 ASSUME_TAC
      STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC `D = ring_mul k (ring_pow k (l0:A) 2) (ring_pow k (ring_sub k l0
      (ring_1 k)) 2)` THEN
    ABBREV_TAC `N = ring_mul k (ring_of_num k 256)
      (ring_pow k (ring_add k (ring_sub k (ring_pow k (l0:A) 2) l0) (ring_1
        k)) 3)` THEN
    SUBGOAL_THEN `(D:A) IN ring_carrier k /\ (N:A) IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["D"; "N"] THEN CONJ_TAC THEN gc_carr_tac;
       ALL_TAC] THEN
    SUBGOAL_THEN `(a:A) = ring_mul k N (ring_inv k D)` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        is_var(lhs(concl th)) && fst(dest_var(lhs(concl th))) = "a")) THEN
      REWRITE_TAC[legendre_j; ring_div] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      can (find_term ((=) `legendre_j:A ring->A->A`)) (concl th))) THEN
    SUBGOAL_THEN `~((D:A) = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(ring_mul k N (ring_inv k D) = ring_0 (k:A ring))` THEN
      ASM_REWRITE_TAC[RING_INV_0] THEN ASM_SIMP_TAC[RING_MUL_RZERO];
        ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k D (ring_inv k D) = ring_1 (k:A ring)`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
    SUBGOAL_THEN `~((N:A) = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(ring_mul k N (ring_inv k D) = ring_0 (k:A ring))` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k (ring_sub k (ring_mul k N (ring_inv k D))
      (ring_of_num k 1728)) D =
                  ring_sub k N (ring_mul k (ring_of_num k 1728) (D:A))`
                    ASSUME_TAC THENL
     [ASM_SIMP_TAC[gc_re3; RING_INV; RING_OF_NUM] THEN
       ASM_SIMP_TAC[RING_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_sub k N (ring_mul k (ring_of_num k 1728) D) = ring_0
      (k:A ring))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `ring_sub k (ring_mul k N (ring_inv k D))
        (ring_of_num k 1728) IN
                    ring_carrier (k:A ring)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_INV; RING_OF_NUM]; ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
        RING_SUB; RING_MUL;
                   RING_INV; RING_OF_NUM; RING_SUB_EQ_0];
      ALL_TAC] THEN
    EXISTS_TAC `l0:A` THEN ASM_REWRITE_TAC[]) in
  let jr_hin =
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
  let gc_psub = prove
   (`!(k:A ring) x y. ring_sub (poly_ring k (:1)) x y = poly_sub k x y`,
    REWRITE_TAC[POLY_RING_CLAUSES]) in
  let gc_c4 = prove
   (`!q (k:A ring) (e:num). field k /\ ring_char k = q /\ 5 <= q
       ==> ~(ring_pow k (ring_neg k (ring_of_num k 4)) e = ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_NEG;
                 RING_OF_NUM; RING_NEG_EQ_0; RING_OF_NUM_EQ_0] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE o CONJUNCT1) THEN ASM_ARITH_TAC) in
  let gc_t0 = prove
   (`!(k:A ring) u d e.
       field k /\ u IN ring_carrier k /\ d IN ring_carrier k /\
         e IN ring_carrier k /\
       ~(u = ring_0 k) /\ ring_mul k u d = e
       ==> ring_sub k d (ring_mul k (ring_inv k u) e) = ring_0 k`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; FIELD_MUL_LINV; RING_INV; RING_MUL_LID;
                 RING_SUB_REFL]) in
  let gc_nzm3 = prove
   (`!(r:B ring) a b c.
       integral_domain r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
       c IN ring_carrier r /\ ~(a = ring_0 r) /\ ~(b = ring_0 r) /\
         ~(c = ring_0 r)
       ==> ~(ring_mul r a (ring_mul r b c) = ring_0 r)`,
    SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL]) in
  let gc_nzp = prove
   (`!(r:B ring) w (n:num).
       integral_domain r /\ w IN ring_carrier r /\ ~(w = ring_0 r)
       ==> ~(ring_pow r w n = ring_0 r)`,
    SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0]) in
  let gc_nzv1 = prove
   (`!(r:B ring) d n (e:num).
       integral_domain r /\ d IN ring_carrier r /\ n IN ring_carrier r /\
       ~(d = ring_0 r) /\ ~(n = ring_0 r)
       ==> ~(ring_pow r (ring_mul r d (ring_pow r n 2)) e = ring_0 r)`,
    SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL;
             RING_POW]) in
  let pd = `ring_mul (poly_ring (k:A ring) (:1))
              (ring_pow (poly_ring k (:1)) (poly_var k one) 2)
              (ring_pow (poly_ring k (:1))
                (ring_sub (poly_ring k (:1)) (poly_var k one)
                  (poly_const k (ring_1 k))) 2)` in
  let pn = `ring_mul (poly_ring (k:A ring) (:1)) (poly_const k
    (ring_of_num k 256))
              (ring_pow (poly_ring k (:1))
                (ring_add (poly_ring k (:1))
                  (ring_sub (poly_ring k (:1))
                    (ring_pow (poly_ring k (:1)) (poly_var k one) 2)
                    (poly_var k one))
                  (poly_const k (ring_1 k))) 3)` in
  let qq = vsubst [pd,`Pd:(1->num)->A`; pn,`Pn:(1->num)->A`]
   `ring_sub (poly_ring (k:A ring) (:1)) Pn
      (ring_mul (poly_ring k (:1)) (poly_const k (ring_of_num k 1728)) Pd)` in
  let sb3 = vsubst [pd,`Pd:(1->num)->A`; pn,`Pn:(1->num)->A`;
    qq,`Q:(1->num)->A`] in
  let t0 = `ring_inv (k:A ring) (ring_sub k (a:A) (ring_of_num k 1728))` in
  let aa = sb3 `ring_sub (poly_ring (k:A ring) (:1)) Pd
      (ring_mul (poly_ring k (:1))
        (poly_const k (ring_inv k (ring_sub k (a:A) (ring_of_num k
          1728)))) Q)` in
  let b1 = `ring_pow (poly_ring (k:A ring) (:1)) (Gh:(1->num)->A) 12` in
  let b2 = sb3 `ring_pow (poly_ring (k:A ring) (:1))
      (ring_mul (poly_ring k (:1)) (poly_const k (ring_of_num k 16))
        Pd) (q - 1)` in
  let b3 = sb3 `ring_pow (poly_ring (k:A ring) (:1)) (ring_pow (poly_ring
    k (:1)) Q 3)
      (q - 1)` in
  let cc = `ring_pow (k:A ring) (ring_neg k (ring_of_num k 4)) ((q -
    1) DIV 2)` in
  let v1 = sb3 `ring_pow (poly_ring (k:A ring) (:1))
      (ring_mul (poly_ring k (:1)) Pd (ring_pow (poly_ring k (:1)) Pn
        2)) (q - 1)` in
  let v2 = sb3 `ring_pow (poly_ring (k:A ring) (:1)) Q 24` in
  let v3 = sb3 `ring_pow (poly_ring (k:A ring) (:1)) (ring_pow (poly_ring k
    (:1)) Q m) 12` in
  let ev0 p = vsubst [p,`Zz:(1->num)->A`] `poly_eval (k:A ring) Zz (l0:A) =
    ring_0 k` in
  let evtac = gc_pcarr_tac THEN
    ASM_SIMP_TAC[jr_ev; POLY_EVAL_VAR; POLY_EVAL_CONST; RING_1; RING_OF_NUM;
                 POLY_VAR_UNIV; POLY_CONST] in
  let ksimp = [FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; RING_POW;
    RING_SUB; RING_ADD;
               RING_OF_NUM; RING_1] in
  prove
   (`!q (k:A ring) a.
       prime q /\ 5 <= q /\ algebraically_closed_field k /\ ring_char k = q /\
       a IN ec_ssjset q k /\ ~(a = ring_0 k) /\ ~(a = ring_of_num k 1728)
       ==> ring_divides (poly_ring k (:1))
             (ring_sub (poly_ring k (:1)) (poly_var k one)
               (poly_const k (ring_inv k (ring_sub k a (ring_of_num k 1728)))))
             (ec_hasse_invariant q
               (poly_ring k (:1),ring_1 (poly_ring k (:1)),
                ring_0 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
                ring_mul (poly_ring k (:1))
                 (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring k (:1))
                   36))
                 (poly_var k one),
                ring_neg (poly_ring k (:1)) (poly_var k one))) /\
           ~ring_divides (poly_ring k (:1))
             (ring_pow (poly_ring k (:1))
               (ring_sub (poly_ring k (:1)) (poly_var k one)
                 (poly_const k (ring_inv k (ring_sub k a (ring_of_num k
                   1728))))) 2)
             (ec_hasse_invariant q
               (poly_ring k (:1),ring_1 (poly_ring k (:1)),
                ring_0 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
                ring_mul (poly_ring k (:1))
                 (ring_neg (poly_ring k (:1)) (ring_of_num (poly_ring k (:1))
                   36))
                 (poly_var k one),
                ring_neg (poly_ring k (:1)) (poly_var k one)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `(a:A) IN ec_ssjset q k` THEN SIMP_TAC[ec_ssjset;
       IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,t0),`ring_carrier
      (k:A ring)`))
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_SUB; RING_OF_NUM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[gc_psub] THEN
      ASM_SIMP_TAC[POLY_DIVIDES_X_MINUS_ROOT_EQ; jr_hin] THEN
      MATCH_MP_TAC EC_HASSE_INVARIANT_JFAMILY_EVAL_SSJSET THEN
        ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`; `a:A`] jr_l0) THEN
      ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l0:A` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `G:(1->num)->A` STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`k:A ring`; pd; qq; `G:(1->num)->A`] jr_homog) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN gc_carr_tac; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num`
      (X_CHOOSE_THEN `Gh:(1->num)->A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN (sb3 `~(poly_eval (k:A ring) (ring_mul (poly_ring k (:1)) Pd
       (ring_mul (poly_ring k (:1)) Pn Q)) (l0:A) = ring_0 k)`) ASSUME_TAC THENL
     [evtac THEN MATCH_MP_TAC gc_nzm3 THEN ASM_SIMP_TAC ksimp THEN gc_carr_tac;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`; t0; `G:(1->num)->A`; `Gh:(1->num)->A`;
                   `m:num`; `l0:A`; pd; pn; qq] jr_poly) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN (mk_neg(mk_eq(cc,`ring_0 (k:A ring)`))) ASSUME_TAC THENL
     [MP_TAC(ISPECL [`q:num`; `k:A ring`; `(q - 1) DIV 2`] gc_c4) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_squarefree (poly_ring (k:A ring) (:1)) (hasse_poly k)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC POLY_SEPARABLE_IMP_SQUAREFREE THEN
      MATCH_MP_TAC HASSE_POLY_SEPARABLE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN (ev0 aa) ASSUME_TAC THENL
     [evtac THEN MATCH_MP_TAC gc_t0 THEN ASM_SIMP_TAC(RING_SUB_EQ_0
       :: ksimp) THEN
      gc_carr_tac;
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_neg(ev0 v1)) ASSUME_TAC THENL
     [evtac THEN MATCH_MP_TAC gc_nzv1 THEN ASM_SIMP_TAC ksimp THEN gc_carr_tac;
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_neg(ev0 v2)) ASSUME_TAC THENL
     [evtac THEN MATCH_MP_TAC gc_nzp THEN ASM_SIMP_TAC ksimp THEN gc_carr_tac;
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_neg(ev0 v3)) ASSUME_TAC THENL
     [evtac THEN MATCH_MP_TAC gc_nzp THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC ksimp; gc_carr_tac;
        MATCH_MP_TAC gc_nzp THEN ASM_SIMP_TAC ksimp THEN gc_carr_tac];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l0:A`; cc; `hasse_poly (k:A ring)`;
      aa; b1; b2; b3;
                   v1; v2; v3] jr_mult) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN gc_carr_tac; REWRITE_TAC[]]);;
