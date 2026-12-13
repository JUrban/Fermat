(* ========================================================================= *)
(* Deuring normal form of an elliptic curve over a valuation subring.        *)
(*                                                                           *)
(* Let v be a valuation subring of a field k of characteristic not 3 with    *)
(* 1/3 in v, and E = (k,a1,a2,a3,a4,a6) a Weierstrass curve with nonzero     *)
(* discriminant and j-invariant in v. Let P = (x0,y0) be a point of E with   *)
(* 3 P = 0 and c in k with c^3 = 2 y0 + a1 x0 + a3. With the tangent slope   *)
(* s = (3 x0^2 + 2 a2 x0 + a4 - a1 y0) / (2 y0 + a1 x0 + a3) at P and        *)
(* alpha = (a1 + 2 s) / c, alpha is in v, the discriminant alpha^3 - 27 of   *)
(* the Deuring curve y^2 + alpha x y + y = x^3 is a unit of v, and the       *)
(* change of variables (c, x0, s, y0) takes E to the Deuring curve           *)
(* (EC_DEURING_FORM_VALUATION_SUBRING, with s and alpha given explicitly).   *)
(* ========================================================================= *)

needs "ANT/valuation_ring.ml";;
needs "Elliptic/ecthreefive.ml";;

(* ------------------------------------------------------------------------- *)
(* The discriminant of the Deuring curve y^2 + alpha x y + y = x^3.          *)
(* ------------------------------------------------------------------------- *)

let EC_DEURING_DISC = prove
 (`!k alpha:A.
        alpha IN ring_carrier k
        ==> ec_disc(k,alpha,ring_0 k,ring_1 k,ring_0 k,ring_0 k) =
            ring_sub k (ring_pow k alpha 3) (ring_of_num k 27)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The j-invariant of the Deuring curve.                                     *)
(* ------------------------------------------------------------------------- *)

let EC_DEURING_JINV = prove
 (`!k alpha:A.
        alpha IN ring_carrier k
        ==> ec_jinv(k,alpha,ring_0 k,ring_1 k,ring_0 k,ring_0 k) =
            ring_div k
             (ring_mul k (ring_pow k alpha 3)
               (ring_pow k (ring_sub k (ring_pow k alpha 3)
                 (ring_of_num k 24)) 3))
             (ring_sub k (ring_pow k alpha 3) (ring_of_num k 27))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ec_jinv; EC_DEURING_DISC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A point of order 3 is not a 2-torsion point: 2 y0 + a1 x0 + a3 is not 0.  *)
(* ------------------------------------------------------------------------- *)

let EC_TORSION3_NONVERTICAL = prove
 (`!k a1 a2 a3 a4 a6 x0 y0:A.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x0,y0)) 3 = NONE
        ==>
        ~(ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
          (ring_mul k a1 x0)) a3 =
               ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
  MP_TAC(RING_RULE
   `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
     (ring_mul k a1 x0)) a3 =
    ring_0 k
    ==>
    ring_neg k (ring_add k y0 (ring_add k (ring_mul k a1 x0) a3)) = y0:A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `SOME(x0:A,y0) IN group_carrier(ec_group(k,a1,a2,a3,a4,a6)) /\
    group_inv(ec_group(k,a1,a2,a3,a4,a6)) (SOME(x0,y0)) = SOME(x0,y0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[EC_GROUP] THEN REWRITE_TAC[IN] THEN
      ASM_SIMP_TAC[EC_POINTS_NONSINGULAR; ec_nonsingular];
      ASM_SIMP_TAC[EC_GROUP; ec_neg]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x0:A,y0)) 3 = NONE` THEN
  REWRITE_TAC[num_CONV `3`; group_pow] THEN ASM_SIMP_TAC[GROUP_POW_2] THEN
  SUBGOAL_THEN
   `group_mul (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x0:A,y0)) (SOME(x0,y0)) =
    group_id(ec_group(k,a1,a2,a3,a4,a6))` SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM
     th]) THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV];
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN MESON_TAC[option_DISTINCT]]);;

(* ------------------------------------------------------------------------- *)
(* The change of variables (c, x0, s, y0) at a flex (psi3(x0) = 0) with      *)
(* c^3 = 2 y0 + a1 x0 + a3 gives the Deuring form.                           *)
(* ------------------------------------------------------------------------- *)

let EC_COV_DEURING_FLEX =
  let tA3 = "ring_add k \
             (ring_add k (ring_mul k (ring_of_num k 2) (y0:A)) \
             (ring_mul k a1 x0)) a3"
  and tA4 = "ring_sub k \
             (ring_add k (ring_add k \
             (ring_mul k (ring_of_num k 3) (ring_pow k x0 2)) \
             (ring_mul k (ring_mul k (ring_of_num k 2) a2) x0)) a4) \
             (ring_mul k a1 (y0:A))"
  and tN2 = "ring_sub k (ring_add k (ring_sub k a2 (ring_mul k s a1)) \
             (ring_mul k (ring_of_num k 3) x0)) (ring_pow k (s:A) 2)"
  and tL = "ring_add k (ring_pow k y0 2) \
            (ring_add k (ring_mul k a1 (ring_mul k x0 y0)) \
            (ring_mul k a3 (y0:A)))"
  and tR = "ring_add k (ring_pow k x0 3) \
            (ring_add k (ring_mul k a2 (ring_pow k x0 2)) \
            (ring_add k (ring_mul k a4 x0) (a6:A)))"
  and tB = "ring_add k \
            (ring_add k (ring_pow k a1 2) (ring_mul k (ring_of_num k 4) a2)) \
            (ring_mul k (ring_of_num k 12) (x0:A))" in
  let pt l = parse_term(String.concat "" l) in
  let RINGW = W(fun (_,w) -> let th = RING_RULE w in
    MATCH_ACCEPT_TAC th ORELSE
    (MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC)) in
  prove
   (`!k a1 a2 a3 a4 a6 x0 y0 c s:A.
          field k /\
          a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
          a3 IN ring_carrier k /\
          a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
          ec_curve(k,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
          ec_psi3(k,a1,a2,a3,a4,a6) x0 = ring_0 k /\
          c IN ring_carrier k /\ ~(c = ring_0 k) /\
          ring_pow k c 3 = ring_add k
            (ring_add k (ring_mul k (ring_of_num k 2) y0)
              (ring_mul k a1 x0)) a3 /\
          s = ring_div k
               (ring_sub k
                 (ring_add k
                   (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x0 2))
                               (ring_mul k (ring_mul k (ring_of_num k 2) a2)
                                 x0)) a4)
                 (ring_mul k a1 y0))
               (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                 (ring_mul k a1 x0)) a3)
          ==> (c,x0,s,y0) IN ec_covs k /\
              ec_cov(k,a1,a2,a3,a4,a6) (c,x0,s,y0) =
              (k,ring_div k (ring_add k a1 (ring_mul k (ring_of_num k 2) s)) c,
               ring_0 k,ring_1 k,ring_0 k,ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
  SUBGOAL_THEN (pt ["~(";tA3;" = ring_0 k)"]) ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c:A`; `3`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN (pt ["s IN ring_carrier k /\\ ring_mul k s (";tA3;") = ";tA4])
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIV THEN CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`k:A ring`; pt [tA3]] FIELD_MUL_LINV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC]
      THEN RINGW;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN (pt [tN2;" = ring_0 k"]) ASSUME_TAC THENL
   [SUBGOAL_THEN (pt ["ring_mul k (ring_pow k (";tA3;") 2) (";tN2;") = \
                                                                   ring_0 k"])
    MP_TAC THENL
     [SUBGOAL_THEN (pt ["ring_mul k (ring_pow k (";tA3;") 2) (";tN2;") = \
                                                                     ring_add \
                                                                     k \
        (ring_add k (ec_psi3(k,a1,a2,a3,a4,a6) x0) (ring_mul k (";tB;") \
        (ring_sub k (";tL;") (";tR;")))) (ring_neg k (ring_mul k \
        (ring_sub k (ring_mul k s (";tA3;")) (";tA4;")) \
                                                     (ring_add k (ring_add k \
        (ring_mul k a1 (";tA3;")) (ring_mul k s (";tA3;"))) (";tA4;"))))"])
      SUBST1_TAC THENL
       [REWRITE_TAC[ec_psi3; ec_b2; ec_b4; ec_b6; ec_b8] THEN RINGW;
        ASM_REWRITE_TAC[] THEN RINGW];
      MP_TAC(ISPECL [`k:A ring`; pt ["ring_pow k (";tA3;") 2"]; pt [tN2]]
        INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THENL
        [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; RING_CARRIER_TAC;
          RING_CARRIER_TAC];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; pt [tA3]; `2`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
      ANTS_TAC THENL [CONJ_TAC THENL
        [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; RING_CARRIER_TAC];
          ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ARITH_EQ]];
    ALL_TAC] THEN
  UNDISCH_TAC `ec_psi3(k,a1,a2,a3,a4,a6) x0 = ring_0 (k:A ring)` THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_inv k c IN ring_carrier k /\
   ring_mul k (ring_inv k c) c = ring_1 (k:A ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_EC_COVS] THEN
  REWRITE_TAC[ec_cov; PAIR_EQ; ring_div] THEN
  SIMP_TAC[RING_INV_POW; ASSUME `(c:A) IN ring_carrier k`] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Integrality of alpha and the unit discriminant of a Deuring curve         *)
(* with j-invariant in v (3 a unit of v).                                    *)
(* ------------------------------------------------------------------------- *)

let EC_DEURING_VALUATION_UNITS =
  let tD = "ring_sub k (ring_pow k (alpha:A) 3) (ring_of_num k 27)"
  and tN = "ring_mul k (ring_pow k (alpha:A) 3) \
            (ring_pow k (ring_sub k (ring_pow k alpha 3) (ring_of_num k 24)) 3)"
  and tW = "ring_sub k (ring_1 k) (ring_mul k (ring_of_num k 24) \
            (ring_pow k (ring_inv k (alpha:A)) 3))" in
  let tP = "ring_mul k (ring_pow k (ring_inv k (alpha:A)) 2) \
            (ring_add k (ring_add k \
            (ring_add k (ring_mul k j \
            (ring_mul k (ring_pow k (ring_inv k alpha) 6) \
            (ring_sub k (ring_1 k) (ring_mul k (ring_of_num k 27) \
            (ring_pow k (ring_inv k alpha) 3))))) \
            (ring_mul k (ring_of_num k 72) (ring_pow k (" ^ tW ^ ") 2))) \
            (ring_mul k (ring_of_num k 1728) (ring_mul k (" ^ tW ^ ") \
            (ring_pow k (ring_inv k alpha) 3)))) \
            (ring_mul k (ring_of_num k 13824) \
            (ring_pow k (ring_inv k alpha) 6)))" in
  let tQ = "ring_add k (ring_add k (ring_add k (ring_pow k (" ^ tD ^ ") 3) \
            (ring_mul k (ring_of_num k 36) (ring_pow k (" ^ tD ^ ") 2))) \
            (ring_mul k (ring_of_num k 270) (" ^ tD ^ "))) \
                                                       (ring_of_num k 756)" in
  let pt l = parse_term(String.concat "" l) in
  let RINGW = W(fun (_,w) -> let th = RING_RULE w in
    MATCH_ACCEPT_TAC th ORELSE
    (MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC)) in
  let VTAC = REPEAT(FIRST [CONJ_TAC; MATCH_MP_TAC IN_SUBRING_ADD;
      MATCH_MP_TAC IN_SUBRING_MUL; MATCH_MP_TAC IN_SUBRING_SUB;
      MATCH_MP_TAC IN_SUBRING_POW; MATCH_MP_TAC IN_SUBRING_NUM;
      MATCH_MP_TAC IN_SUBRING_1; FIRST_ASSUM ACCEPT_TAC]) in
  prove
   (`!k v alpha:A.
          valuation_subring k v /\ ~(ring_char k = 3) /\
          ring_inv k (ring_of_num k 3) IN v /\
          alpha IN ring_carrier k /\
          ~(ec_disc(k,alpha,ring_0 k,ring_1 k,ring_0 k,ring_0 k) = ring_0 k) /\
          ec_jinv(k,alpha,ring_0 k,ring_1 k,ring_0 k,ring_0 k) IN v
          ==> alpha IN v /\
              ec_disc(k,alpha,ring_0 k,ring_1 k,ring_0 k,ring_0 k) IN v /\
              ~(ec_disc(k,alpha,ring_0 k,ring_1 k,ring_0 k,ring_0 k) =
                ring_0 k) /\
              ring_inv k (ec_disc(k,alpha,ring_0 k,ring_1 k,ring_0 k,ring_0
                k)) IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN (pt ["~(";tD;" = ring_0 k)"]) ASSUME_TAC THENL
   [ASM_MESON_TAC[EC_DEURING_DISC]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 3 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM_EQ_0; RING_CHAR_DIVIDES_PRIME; PRIME_3];
     ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num k 3:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; pt [tD]] FIELD_MUL_RINV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; DISCH_TAC] THEN
  ABBREV_TAC `j = ec_jinv(k,alpha,ring_0 k,ring_1 k,ring_0 k,ring_0
    (k:A ring))` THEN
  SUBGOAL_THEN (pt ["j IN ring_carrier k /\\ ring_mul k j (";tD;") = ";tN])
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    EXPAND_TAC "j" THEN
    SIMP_TAC[EC_DEURING_JINV; ASSUME `(alpha:A) IN ring_carrier k`] THEN
    REWRITE_TAC[ring_div] THEN
    UNDISCH_TAC (pt ["ring_mul k (";tD;") (ring_inv k (";tD;")) = ring_1 \
                                                             k"]) THEN
    RINGW; ALL_TAC] THEN
  SUBGOAL_THEN `(alpha:A) IN v` ASSUME_TAC THENL
   [ASM_CASES_TAC `alpha = ring_0 (k:A ring)` THENL
     [ASM_MESON_TAC[IN_SUBRING_0]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `alpha:A`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN (pt ["alpha = ";tP]) SUBST1_TAC THENL
     [UNDISCH_TAC `ring_mul k alpha (ring_inv k alpha) = ring_1 (k:A ring)` THEN
      UNDISCH_TAC (pt ["ring_mul k j (";tD;") = ";tN]) THEN RINGW;
      VTAC];
    ALL_TAC] THEN
  SUBGOAL_THEN (pt [tD;" IN v"]) ASSUME_TAC THENL [VTAC; ALL_TAC] THEN
  SUBGOAL_THEN (pt ["ring_inv k (";tD;") IN v"]) ASSUME_TAC THENL
   [SUBGOAL_THEN (pt ["ring_sub k j (";tQ;") = \
      ring_mul k (ring_of_num k 729) (ring_inv k (";tD;"))"]) ASSUME_TAC THENL
     [UNDISCH_TAC (pt ["ring_mul k (";tD;") (ring_inv k (";tD;")) = ring_1 \
                                                               k"]) THEN
      UNDISCH_TAC (pt ["ring_mul k j (";tD;") = ";tN]) THEN RINGW;
      ALL_TAC] THEN
    SUBGOAL_THEN (pt ["ring_inv k (";tD;") = ring_mul k (ring_pow k \
      (ring_inv k (ring_of_num k 3)) 6) (ring_sub k j (";tQ;"))"])
        SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN (pt ["ring_mul k \
                         (ring_pow k (ring_inv k (ring_of_num k 3)) 6) \
        (ring_mul k (ring_of_num k 729) (ring_inv k (";tD;"))) = ring_mul k \
        (ring_pow k (ring_mul k (ring_of_num k 3) \
        (ring_inv k (ring_of_num k 3))) 6) \
        (ring_inv k (";tD;"))"]) SUBST1_TAC THENL
       [RINGW; ASM_REWRITE_TAC[] THEN RINGW];
      VTAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_DEURING_DISC]);;

(* ------------------------------------------------------------------------- *)
(* The Deuring form over a valuation subring.                                *)
(* ------------------------------------------------------------------------- *)

let EC_DEURING_FORM_VALUATION_SUBRING =
  let tS = "ring_div k \
            (ring_sub k (ring_add k (ring_add k (ring_mul k (ring_of_num k 3) \
            (ring_pow k x0 2)) (ring_mul k (ring_mul k (ring_of_num k 2) a2) \
            x0)) a4) \
            (ring_mul k a1 y0)) (ring_add k \
            (ring_add k (ring_mul k (ring_of_num k 2) y0) \
            (ring_mul k a1 x0)) (a3:A))" in
  let pt l = parse_term(String.concat "" l) in
  let RINGW = W(fun (_,w) -> let th = RING_RULE w in
    MATCH_ACCEPT_TAC th ORELSE
    (MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC)) in
  prove
   (`!k v a1 a2 a3 a4 a6 x0 y0 c:A.
          valuation_subring k v /\ ~(ring_char k = 3) /\
          ring_inv k (ring_of_num k 3) IN v /\
          a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
          a3 IN ring_carrier k /\
          a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
          ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
          ec_jinv(k,a1,a2,a3,a4,a6) IN v /\
          ec_curve(k,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
          group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x0,y0)) 3 = NONE /\
          c IN ring_carrier k /\
          ring_pow k c 3 = ring_add k
            (ring_add k (ring_mul k (ring_of_num k 2) y0) (ring_mul k a1 x0)) a3
          ==> ?alpha s.
              s = ring_div k
                   (ring_sub k
                     (ring_add k
                       (ring_add k (ring_mul k (ring_of_num k 3)
                         (ring_pow k x0 2))
                                   (ring_mul k (ring_mul k (ring_of_num k 2) a2)
                                     x0)) a4)
                     (ring_mul k a1 y0))
                   (ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                     (ring_mul k a1 x0)) a3) /\
              alpha = ring_div k (ring_add k a1
                (ring_mul k (ring_of_num k 2) s)) c /\
              alpha IN v /\
              ec_disc(k,alpha,ring_0 k,ring_1 k,ring_0 k,ring_0 k) IN v /\
              ~(ec_disc(k,alpha,ring_0 k,ring_1 k,ring_0 k,ring_0 k) =
                ring_0 k) /\
              ring_inv k (ec_disc(k,alpha,ring_0 k,ring_1 k,ring_0 k,ring_0
                k)) IN v /\
              (c,x0,s,y0) IN ec_covs k /\
              ec_cov(k,a1,a2,a3,a4,a6) (c,x0,s,y0) =
                (k,alpha,ring_0 k,ring_1 k,ring_0 k,ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `x0:A`; `y0:A`]
    EC_TORSION3_NONVERTICAL) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `x0:A`; `y0:A`]
    EC_PSI3_TORSION) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(c = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(RING_RULE `ring_pow k (ring_0 k) 3 = ring_0 (k:A ring)`) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC (pt ["s0 = ";tS]) THEN
  SUBGOAL_THEN `(s0:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN MATCH_MP_TAC RING_DIV THEN CONJ_TAC THEN
     RING_CARRIER_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_div (k:A ring) (ring_add k a1 (ring_mul k (ring_of_num k 2) s0)) c`;
     `s0:A`] THEN
  ABBREV_TAC `al = ring_div (k:A ring)
    (ring_add k a1 (ring_mul k (ring_of_num k 2) s0)) c` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(al:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "al" THEN MATCH_MP_TAC RING_DIV THEN CONJ_TAC THEN
     RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `x0:A`; `y0:A`;
                 `c:A`; `s0:A`] EC_COV_DEURING_FLEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ec_disc(k,al,ring_0 k,ring_1 k,ring_0 k,ring_0 k) = ring_0
    (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `c:A`; `x0:A`; `s0:A`; `y0:A`] EC_COV_INVARIANTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ABBREV_TAC `d = ec_disc(k,a1,a2,a3,a4,a6:A)` THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
      RING_CARRIER_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_pow k c 12:A`] FIELD_MUL_RINV) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
       FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
      DISCH_TAC] THEN
    REWRITE_TAC[ring_div] THEN DISCH_TAC THEN
    SUBGOAL_THEN `d = ring_0 (k:A ring)` MP_TAC THENL
     [UNDISCH_TAC `ring_mul k (ring_pow k c 12) (ring_inv k (ring_pow k c 12)) =
                   ring_1 (k:A ring)` THEN
      UNDISCH_TAC `ring_mul k d (ring_inv k (ring_pow k c 12)) = ring_0
        (k:A ring)` THEN
      RINGW;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `c:A`; `x0:A`; `s0:A`; `y0:A`] EC_COV_JINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `al:A`]
    EC_DEURING_VALUATION_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;
