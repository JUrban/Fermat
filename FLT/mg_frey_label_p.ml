(* ========================================================================= *)
(* The labelling at p of the triple of a quotient of the Frey curve by a     *)
(* subgroup of order p.                                                      *)
(*                                                                           *)
(* Let frey_package (a,b,c,p) hold and let hm be a homomorphism of the group *)
(* of the Frey model to the group of an integral model W' with nonzero       *)
(* discriminant, with a kernel of p elements and commuting with the Galois   *)
(* group. Let ea, eb, ec be the integers 4 x(hm T) for the three points T of *)
(* order 2 (T_a = (-b^p/4,b^p/8), T_b = (a^p/4,-a^p/8), T_c = (0,0)), and    *)
(* eb - ec = gd Ya, ec - ea = gd Yb, ea - eb = gd Yc with Ya, Yb coprime.    *)
(* Then p divides at most the member of (Ya,Yb,Yc) in the slot of the one    *)
(* of a, b, c that p divides (FREY_LABEL_P; the general form for any         *)
(* labelling of the three roots of the model is FREY_LABEL_P_GEN).           *)
(*                                                                           *)
(* The proof. At a place over p the Frey model is multiplicative; two of     *)
(* its roots r1, r2 meet in the residue field, the third r3 does not. Along  *)
(* a tower of halves of the point of order 2 over r1, an inertia element f   *)
(* that fixes a square root of gd moves a point P_n                          *)
(* (FREY_HALVING_TOWER_INERTIA_GEN). The point gam = f(P_n) - P_n is not O,  *)
(* is killed by 2^n and lies in the zero component, so a multiple T of gam   *)
(* has order 2 and lies in the zero component; the points of order 2 over    *)
(* r1 and r2 reduce to the singular point, so T is the point over r3. The    *)
(* change of variables with u^2 = gd/4 that moves hm(T) to the origin        *)
(* carries W' to the model y^2 = x (x - U1) (x - U2) with integers U1, U2    *)
(* (differences of the ea, eb, ec over gd), and commutes with f. If p        *)
(* divided U1 or U2, that model would be multiplicative at p and the image   *)
(* of gam, hence of T, would lie in its zero component; but the image of T   *)
(* is the origin, which reduces to the singular point. Contradiction.        *)
(*                                                                           *)
(* Numeral priorities: real on top, num below, pinned after the needs line;  *)
(* the interface and the type invention flag of the caller are restored at   *)
(* the end.                                                                  *)
(* ========================================================================= *)

let mg_frey_label_p_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_frey_halving.ml";;

let mg_frey_label_p_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A point of an integral model with coordinates in the valuation ring v     *)
(* whose two partial derivatives 2y + A1 x + A3 and                          *)
(* A1 y - (3x^2 + 2 A2 x + A4) lie in the maximal ideal m is not in the      *)
(* zero component (its reduction is a singular point of the reduced curve).  *)
(* ------------------------------------------------------------------------- *)

let EC_ZERO_COMPONENT_SINGULAR = prove
 (`!(k:A ring) v m A1 A2 A3 A4 A6 x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ y IN v /\
        ring_add k (ring_mul k (ring_of_num k 2) y)
                   (ring_add k (ring_mul k (ring_of_int k A1) x)
                               (ring_of_int k A3)) IN m /\
        ring_sub k (ring_mul k (ring_of_int k A1) y)
          (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
            (ring_add k (ring_mul k (ring_of_num k 2)
                                    (ring_mul k (ring_of_int k A2) x))
                        (ring_of_int k A4))) IN m
        ==> ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y))`,
  let lemma = prove
   (`!r r' (h:A->B) a1 a2 a3 a4 x y.
        ring_homomorphism(r,r') h /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r
        ==> h(ring_add r (ring_mul r (ring_of_num r 2) y)
                         (ring_add r (ring_mul r a1 x) a3)) =
            ring_add r' (ring_mul r' (ring_of_num r' 2) (h y))
                        (ring_add r' (ring_mul r' (h a1) (h x)) (h a3)) /\
            h(ring_sub r (ring_mul r a1 y)
               (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x 2))
                 (ring_add r (ring_mul r (ring_of_num r 2) (ring_mul r a2 x))
                             a4))) =
            ring_sub r' (ring_mul r' (h a1) (h y))
               (ring_add r' (ring_mul r' (ring_of_num r' 3)
                                         (ring_pow r' (h x) 2))
                 (ring_add r' (ring_mul r' (ring_of_num r' 2)
                                           (ring_mul r' (h a2) (h x)))
                              (h a4)))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th [])) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN v /\ ring_of_int k A2 IN v /\
    ring_of_int k A3 IN v /\ ring_of_int (k:A ring) A4 IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k (ring_of_num k 2) y)
               (ring_add k (ring_mul k (ring_of_int k A1) x)
                           (ring_of_int k A3)) IN (v:A->bool) /\
    ring_sub k (ring_mul k (ring_of_int k A1) y)
      (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
        (ring_add k (ring_mul k (ring_of_num k 2)
                                (ring_mul k (ring_of_int k A2) x))
                    (ring_of_int k A4))) IN (v:A->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN UNDISCH_TAC `(m:A->bool) SUBSET v` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rint") (CONJUNCTS_THEN2 (LABEL_TAC "rcar")
     (CONJUNCTS_THEN2 (LABEL_TAC "rzero") (K ALL_TAC)))))) THEN
  ABBREV_TAC `rq = quotient_ring (subring_generated (k:A ring) v) m` THEN
  ABBREV_TAC `hc = ring_coset (subring_generated (k:A ring) v) m` THEN
  SUBGOAL_THEN
   `(hc:A->A->bool) x IN ring_carrier rq /\ hc y IN ring_carrier rq`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (k:A ring) v`; `rq:(A->bool)ring`; `hc:A->A->bool`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `x:A`; `y:A`] lemma) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
                  RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hy") (LABEL_TAC "hx")) THEN
  REWRITE_TAC[ZCC_ZERO_COMPONENT_SOME] THEN ASM_REWRITE_TAC[ec_points] THEN
  MATCH_MP_TAC(TAUT `p /\ q ==> ~(c /\ ~(p /\ q))`) THEN CONJ_TAC THENL
   [REMOVE_THEN "hy" (SUBST1_TAC o SYM) THEN
    USE_THEN "rzero" (fun th -> ASM_SIMP_TAC[th]);
    W(fun (asl,w) -> MP_TAC(ISPECL
      [`rq:(A->bool)ring`; lhs w; rhs w] RING_SUB_EQ_0)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN RING_CARRIER_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REMOVE_THEN "hx" (SUBST1_TAC o SYM) THEN
    USE_THEN "rzero" (fun th -> ASM_SIMP_TAC[th])]);;

(* The origin of an integral model with A3 and A4 in the maximal ideal is    *)
(* not in the zero component.                                                *)

let EC_ZERO_COMPONENT_ORIGIN = prove
 (`!(k:A ring) v m A1 A2 A3 A4 A6.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ring_of_int k A3 IN m /\ ring_of_int k A4 IN m
        ==> ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
              (SOME(ring_0 k,ring_0 k))`,
  let lemma = prove
   (`!k c1 c2 c3 c4:A.
        c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
        c3 IN ring_carrier k /\ c4 IN ring_carrier k
        ==> ring_add k (ring_mul k (ring_of_num k 2) (ring_0 k))
                       (ring_add k (ring_mul k c1 (ring_0 k)) c3) = c3 /\
            ring_sub k (ring_mul k c1 (ring_0 k))
              (ring_add k (ring_mul k (ring_of_num k 3)
                                      (ring_pow k (ring_0 k) 2))
                (ring_add k (ring_mul k (ring_of_num k 2)
                                        (ring_mul k c2 (ring_0 k))) c4)) =
            ring_neg k c4`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_ZERO_COMPONENT_SINGULAR THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`] lemma) THEN
  REWRITE_TAC[RING_OF_INT] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[IN_SUBRING_0]);;

(* ------------------------------------------------------------------------- *)
(* The points of order 2 of a Weierstrass curve whose 2-division             *)
(* polynomial is 4 (x - r1)(x - r2)(x - r3). The identity                    *)
(*                                                                           *)
(*   4 F(x,y) = (2y + a1 x + a3)^2 - 4 (x - r1)(x - r2)(x - r3),             *)
(*   F = y^2 + a1 x y + a3 y - (x^3 + a2 x^2 + a4 x + a6)                    *)
(*                                                                           *)
(* (EC_TWO_TORSION_ROOTS_IDENTITY) gives both directions: a point P of the   *)
(* curve with 2 P = O lies over one of the three roots and has               *)
(* 2y + a1 x + a3 = 0 (EC_TWO_TORSION_ROOT), and a point over a root with    *)
(* 2y + a1 x + a3 = 0 lies on the curve (EC_TWO_TORSION_ON_CURVE).           *)
(* ------------------------------------------------------------------------- *)

let EC_TWO_TORSION_ROOTS_IDENTITY = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 r1 r2 r3 x y.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ec_b2(k,a1,a2,a3,a4,a6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_add k r1 (ring_add k r2 r3))) /\
        ec_b4(k,a1,a2,a3,a4,a6) =
        ring_mul k (ring_of_num k 2)
          (ring_add k (ring_mul k r1 r2)
            (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3))) /\
        ec_b6(k,a1,a2,a3,a4,a6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_mul k r1 (ring_mul k r2 r3)))
        ==> ring_mul k (ring_of_num k 4)
              (ring_sub k
                (ring_add k (ring_pow k y 2)
                  (ring_add k (ring_mul k a1 (ring_mul k x y))
                              (ring_mul k a3 y)))
                (ring_add k (ring_pow k x 3)
                  (ring_add k (ring_mul k a2 (ring_pow k x 2))
                              (ring_add k (ring_mul k a4 x) a6)))) =
            ring_sub k
              (ring_pow k
                (ring_add k (ring_mul k (ring_of_num k 2) y)
                            (ring_add k (ring_mul k a1 x) a3)) 2)
              (ring_mul k (ring_of_num k 4)
                (ring_mul k (ring_sub k x r1)
                  (ring_mul k (ring_sub k x r2) (ring_sub k x r3))))`,
  let lemma1 = prove
   (`!k a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> ring_mul k (ring_of_num k 4)
              (ring_sub k
                (ring_add k (ring_pow k y 2)
                  (ring_add k (ring_mul k a1 (ring_mul k x y))
                              (ring_mul k a3 y)))
                (ring_add k (ring_pow k x 3)
                  (ring_add k (ring_mul k a2 (ring_pow k x 2))
                              (ring_add k (ring_mul k a4 x) a6)))) =
            ring_sub k
              (ring_pow k
                (ring_add k (ring_mul k (ring_of_num k 2) y)
                            (ring_add k (ring_mul k a1 x) a3)) 2)
              (ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k x 3))
                (ring_add k (ring_mul k (ec_b2(k,a1,a2,a3,a4,a6))
                                        (ring_pow k x 2))
                  (ring_add k
                    (ring_mul k (ring_mul k (ring_of_num k 2)
                                            (ec_b4(k,a1,a2,a3,a4,a6))) x)
                    (ec_b6(k,a1,a2,a3,a4,a6)))))`,
    REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN REPEAT STRIP_TAC THEN RING_TAC)
  and lemma2 = prove
   (`!k r1 r2 r3 x:A.
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k /\
        x IN ring_carrier k
        ==> ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k x 3))
              (ring_add k
                (ring_mul k
                  (ring_neg k (ring_mul k (ring_of_num k 4)
                                (ring_add k r1 (ring_add k r2 r3))))
                  (ring_pow k x 2))
                (ring_add k
                  (ring_mul k
                    (ring_mul k (ring_of_num k 2)
                      (ring_mul k (ring_of_num k 2)
                        (ring_add k (ring_mul k r1 r2)
                          (ring_add k (ring_mul k r1 r3)
                                      (ring_mul k r2 r3))))) x)
                  (ring_neg k (ring_mul k (ring_of_num k 4)
                                (ring_mul k r1 (ring_mul k r2 r3)))))) =
            ring_mul k (ring_of_num k 4)
              (ring_mul k (ring_sub k x r1)
                (ring_mul k (ring_sub k x r2) (ring_sub k x r3)))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] lemma1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC lemma2 THEN ASM_REWRITE_TAC[]);;

let EC_TWO_TORSION_ROOT = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 r1 r2 r3 x y.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k /\
        ec_b2(k,a1,a2,a3,a4,a6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_add k r1 (ring_add k r2 r3))) /\
        ec_b4(k,a1,a2,a3,a4,a6) =
        ring_mul k (ring_of_num k 2)
          (ring_add k (ring_mul k r1 r2)
            (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3))) /\
        ec_b6(k,a1,a2,a3,a4,a6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_mul k r1 (ring_mul k r2 r3))) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ec_add(k,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y)) = NONE
        ==> (x = r1 \/ x = r2 \/ x = r3) /\
            ring_add k (ring_mul k (ring_of_num k 2) y)
                       (ring_add k (ring_mul k a1 x) a3) = ring_0 k`,
  let lemma = prove
   (`!k a1 a3 x y:A.
        a1 IN ring_carrier k /\ a3 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> ring_add k y (ring_add k y (ring_add k (ring_mul k a1 x) a3)) =
            ring_add k (ring_mul k (ring_of_num k 2) y)
                       (ring_add k (ring_mul k a1 x) a3)`,
    RING_TAC)
  and lemmaG = prove
   (`!k r q:A.
        r IN ring_carrier k /\ q IN ring_carrier k /\
        ring_mul k (ring_of_num k 4) (ring_sub k r r) =
        ring_sub k (ring_pow k (ring_0 k) 2) q
        ==> q = ring_0 k`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `~(ring_of_num k 4:A = ring_0 k)` ASSUME_TAC THENL
   [SUBST1_TAC(ARITH_RULE `4 = 2 * 2`) THEN
    ASM_SIMP_TAC[RING_OF_NUM_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EC_ADD_EQ_NONE]) THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 ec_curve]) THEN
  ASM_SIMP_TAC[lemma] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r1:A`; `r2:A`; `r3:A`; `x:A`; `y:A`]
    EC_TWO_TORSION_ROOTS_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL [`k:A ring`; rand(rand(lhs(concl th))); rand(rhs(concl th))]
      lemmaG) THEN
    REWRITE_TAC[th]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k x r1 IN ring_carrier k /\
    ring_sub k x r2 IN ring_carrier k /\
    ring_sub k x r3 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM; RING_MUL;
               RING_SUB_EQ_0]);;

(* Conversely a point (x,y) with x one of the three roots and                *)
(* 2y + a1 x + a3 = 0 lies on the curve.                                     *)

let EC_TWO_TORSION_ON_CURVE = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 r1 r2 r3 x y.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ec_b2(k,a1,a2,a3,a4,a6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_add k r1 (ring_add k r2 r3))) /\
        ec_b4(k,a1,a2,a3,a4,a6) =
        ring_mul k (ring_of_num k 2)
          (ring_add k (ring_mul k r1 r2)
            (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3))) /\
        ec_b6(k,a1,a2,a3,a4,a6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_mul k r1 (ring_mul k r2 r3))) /\
        (x = r1 \/ x = r2 \/ x = r3) /\
        ring_add k (ring_mul k (ring_of_num k 2) y)
                   (ring_add k (ring_mul k a1 x) a3) = ring_0 k
        ==> ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y))`,
  let lemmaH = prove
   (`!k l r:A.
        l IN ring_carrier k /\ r IN ring_carrier k /\
        ring_mul k (ring_of_num k 4) (ring_sub k l r) =
        ring_sub k (ring_pow k (ring_0 k) 2)
                   (ring_mul k (ring_of_num k 4) (ring_0 k))
        ==> ring_mul k (ring_of_num k 4) l = ring_mul k (ring_of_num k 4) r`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `ring_mul k (ring_sub k x r1)
      (ring_mul k (ring_sub k x r2) (ring_sub k x r3)) = ring_0 (k:A ring)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o
      check (is_disj o concl)) THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_LZERO; RING_MUL_RZERO; RING_SUB;
                 RING_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_curve] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_num k 4:A`] THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN REPEAT CONJ_TAC THENL
   [SUBST1_TAC(ARITH_RULE `4 = 2 * 2`) THEN
    ASM_SIMP_TAC[RING_OF_NUM_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM];
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    MATCH_MP_TAC lemmaH THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `r1:A`; `r2:A`; `r3:A`; `x:A`; `y:A`]
      EC_TWO_TORSION_ROOTS_IDENTITY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    CONJ_TAC THEN RING_CARRIER_TAC]);;

(* At the point of order 2 over a root the partial derivative                *)
(* a1 y - (3x^2 + 2 a2 x + a4) is minus the product of the differences of    *)
(* that root from the other two: stated for the roots r1 and r2, with the    *)
(* common factor r2 - r1.                                                    *)

let EC_TWO_TORSION_PARTIAL = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 r1 r2 r3 y.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k /\
        y IN ring_carrier k /\
        ec_b2(k,a1,a2,a3,a4,a6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_add k r1 (ring_add k r2 r3))) /\
        ec_b4(k,a1,a2,a3,a4,a6) =
        ring_mul k (ring_of_num k 2)
          (ring_add k (ring_mul k r1 r2)
            (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3)))
        ==> (ring_add k (ring_mul k (ring_of_num k 2) y)
                        (ring_add k (ring_mul k a1 r1) a3) = ring_0 k
             ==> ring_sub k (ring_mul k a1 y)
                   (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k r1 2))
                     (ring_add k (ring_mul k (ring_of_num k 2)
                                             (ring_mul k a2 r1)) a4)) =
                 ring_mul k (ring_sub k r2 r1) (ring_sub k r1 r3)) /\
            (ring_add k (ring_mul k (ring_of_num k 2) y)
                        (ring_add k (ring_mul k a1 r2) a3) = ring_0 k
             ==> ring_sub k (ring_mul k a1 y)
                   (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k r2 2))
                     (ring_add k (ring_mul k (ring_of_num k 2)
                                             (ring_mul k a2 r2)) a4)) =
                 ring_mul k (ring_sub k r2 r1) (ring_sub k r3 r2))`,
  let lemmaP1 = prove
   (`!k a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> ring_mul k (ring_of_num k 4)
              (ring_sub k (ring_mul k a1 y)
                (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                  (ring_add k (ring_mul k (ring_of_num k 2)
                                          (ring_mul k a2 x)) a4))) =
            ring_sub k
              (ring_mul k (ring_mul k (ring_of_num k 2) a1)
                (ring_add k (ring_mul k (ring_of_num k 2) y)
                            (ring_add k (ring_mul k a1 x) a3)))
              (ring_add k (ring_mul k (ring_of_num k 12) (ring_pow k x 2))
                (ring_add k
                  (ring_mul k (ring_mul k (ring_of_num k 2)
                                          (ec_b2(k,a1,a2,a3,a4,a6))) x)
                  (ring_mul k (ring_of_num k 2)
                              (ec_b4(k,a1,a2,a3,a4,a6)))))`,
    REWRITE_TAC[ec_b2; ec_b4] THEN REPEAT STRIP_TAC THEN RING_TAC)
  and lemmaP2 = prove
   (`!k r1 r2 r3 x:A.
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k /\
        x IN ring_carrier k
        ==> ring_add k (ring_mul k (ring_of_num k 12) (ring_pow k x 2))
              (ring_add k
                (ring_mul k
                  (ring_mul k (ring_of_num k 2)
                    (ring_neg k (ring_mul k (ring_of_num k 4)
                                  (ring_add k r1 (ring_add k r2 r3))))) x)
                (ring_mul k (ring_of_num k 2)
                  (ring_mul k (ring_of_num k 2)
                    (ring_add k (ring_mul k r1 r2)
                      (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3)))))) =
            ring_mul k (ring_of_num k 4)
              (ring_add k (ring_mul k (ring_sub k x r2) (ring_sub k x r3))
                (ring_add k
                  (ring_mul k (ring_sub k x r1) (ring_sub k x r3))
                  (ring_mul k (ring_sub k x r1) (ring_sub k x r2))))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let lemma = prove
   (`!k a1 a2 a3 a4 a6 r1 r2 r3 x y z:A.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ z IN ring_carrier k /\
        ec_b2(k,a1,a2,a3,a4,a6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_add k r1 (ring_add k r2 r3))) /\
        ec_b4(k,a1,a2,a3,a4,a6) =
        ring_mul k (ring_of_num k 2)
          (ring_add k (ring_mul k r1 r2)
            (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3))) /\
        ring_add k (ring_mul k (ring_of_num k 2) y)
                   (ring_add k (ring_mul k a1 x) a3) = ring_0 k /\
        ring_add k (ring_mul k (ring_sub k x r2) (ring_sub k x r3))
          (ring_add k (ring_mul k (ring_sub k x r1) (ring_sub k x r3))
                      (ring_mul k (ring_sub k x r1) (ring_sub k x r2))) =
        ring_neg k z
        ==> ring_mul k (ring_of_num k 4)
              (ring_sub k (ring_mul k a1 y)
                (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                  (ring_add k (ring_mul k (ring_of_num k 2)
                                          (ring_mul k a2 x)) a4))) =
            ring_mul k (ring_of_num k 4) z`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`] lemmaP1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `r1:A`; `r2:A`; `r3:A`; `x:A`] lemmaP2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ZCC_PURE_RING_TAC)
  and lemma' = prove
   (`!k r1 r2 r3:A.
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k
        ==> ring_add k (ring_mul k (ring_sub k r1 r2) (ring_sub k r1 r3))
              (ring_add k (ring_mul k (ring_sub k r1 r1) (ring_sub k r1 r3))
                          (ring_mul k (ring_sub k r1 r1) (ring_sub k r1 r2))) =
            ring_neg k (ring_mul k (ring_sub k r2 r1) (ring_sub k r1 r3)) /\
            ring_add k (ring_mul k (ring_sub k r2 r2) (ring_sub k r2 r3))
              (ring_add k (ring_mul k (ring_sub k r2 r1) (ring_sub k r2 r3))
                          (ring_mul k (ring_sub k r2 r1) (ring_sub k r2 r2))) =
            ring_neg k (ring_mul k (ring_sub k r2 r1) (ring_sub k r3 r2))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `~(ring_of_num k 4:A = ring_0 k)` ASSUME_TAC THENL
   [SUBST1_TAC(ARITH_RULE `4 = 2 * 2`) THEN
    ASM_SIMP_TAC[RING_OF_NUM_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `r1:A`; `r2:A`; `r3:A`] lemma') THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_num k 4:A`] THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  (REPEAT CONJ_TAC THENL
    [RING_CARRIER_TAC; RING_CARRIER_TAC; ALL_TAC]) THEN
  MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC [`a3:A`; `a6:A`; `r1:A`; `r2:A`; `r3:A`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB]);;

(* ------------------------------------------------------------------------- *)
(* The Legendre form by a change of variables. Let                           *)
(* (x1,y1), (x2,y2), (x3,t) be points of order 2 with distinct x. The        *)
(* change of variables (u,x3,s,t) with 2s + a1 = 0 moves (x3,t) to the       *)
(* origin and gives a curve y^2 = x^3 + c2 x^2 + c4 x; the other two points  *)
(* go to (d1,0) and (d2,0), d_i = (x_i - x3) / u^2, which are distinct       *)
(* nonzero roots of x^2 + c2 x + c4: the curve is y^2 = x (x - d1) (x - d2). *)
(* ------------------------------------------------------------------------- *)

let EC_CURVE_POINT_CARRIER_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match []
          `ec_curve (c:A ring#A#A#A#A#A) (SOME(x:A,y:A))`) (concl th)))) THEN
  SIMP_TAC[ec_curve];;

let EC_COV_LEGENDRE = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 x1 y1 x2 y2 x3 t u sv d1 d2.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ sv IN ring_carrier k /\
        d1 IN ring_carrier k /\ d2 IN ring_carrier k /\
        ~(u = ring_0 k) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x3,t)) /\
        ring_add k (ring_mul k (ring_of_num k 2) y1)
                   (ring_add k (ring_mul k a1 x1) a3) = ring_0 k /\
        ring_add k (ring_mul k (ring_of_num k 2) y2)
                   (ring_add k (ring_mul k a1 x2) a3) = ring_0 k /\
        ring_add k (ring_mul k (ring_of_num k 2) t)
                   (ring_add k (ring_mul k a1 x3) a3) = ring_0 k /\
        ring_add k (ring_mul k (ring_of_num k 2) sv) a1 = ring_0 k /\
        ~(x1 = x3) /\ ~(x2 = x3) /\ ~(x1 = x2) /\
        ring_sub k x1 x3 = ring_mul k d1 (ring_pow k u 2) /\
        ring_sub k x2 x3 = ring_mul k d2 (ring_pow k u 2)
        ==> ec_cov(k,a1,a2,a3,a4,a6) (u,x3,sv,t) =
            (k,ring_0 k,ring_neg k (ring_add k d1 d2),ring_0 k,
             ring_mul k d1 d2,ring_0 k) /\
            ec_cov_point k (u,x3,sv,t) (SOME(x3,t)) =
            SOME(ring_0 k,ring_0 k)`,
  let lem1 = prove
   (`!k a s d:A.
        a IN ring_carrier k /\ s IN ring_carrier k /\ d IN ring_carrier k /\
        ring_add k (ring_mul k (ring_of_num k 2) s) a = ring_0 k
        ==> ring_mul k (ring_0 k) d =
            ring_add k a (ring_mul k (ring_of_num k 2) s)`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lem3 = prove
   (`!k a1 a3 r t d:A.
        a1 IN ring_carrier k /\ a3 IN ring_carrier k /\
        r IN ring_carrier k /\ t IN ring_carrier k /\ d IN ring_carrier k /\
        ring_add k (ring_mul k (ring_of_num k 2) t)
                   (ring_add k (ring_mul k a1 r) a3) = ring_0 k
        ==> ring_mul k (ring_0 k) d =
            ring_add k (ring_add k a3 (ring_mul k r a1))
                       (ring_mul k (ring_of_num k 2) t)`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lem6 = prove
   (`!k a1 a2 a3 a4 a6 r t d:A.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        d IN ring_carrier k /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(r,t))
        ==> ring_mul k (ring_0 k) d =
            ring_sub k
             (ring_sub k
               (ring_sub k
                 (ring_add k
                   (ring_add k (ring_add k a6 (ring_mul k r a4))
                               (ring_mul k (ring_pow k r 2) a2))
                   (ring_pow k r 3))
                 (ring_mul k t a3))
               (ring_pow k t 2))
             (ring_mul k r (ring_mul k t a1))`,
    REWRITE_TAC[ec_curve] THEN REPEAT STRIP_TAC THEN RING_TAC)
  and lemY = prove
   (`!k a1 a3 x y r t s:A.
        integral_domain k /\ ~(ring_of_num k 2 = ring_0 k) /\
        a1 IN ring_carrier k /\ a3 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        r IN ring_carrier k /\ t IN ring_carrier k /\ s IN ring_carrier k /\
        ring_add k (ring_mul k (ring_of_num k 2) y)
                   (ring_add k (ring_mul k a1 x) a3) = ring_0 k /\
        ring_add k (ring_mul k (ring_of_num k 2) t)
                   (ring_add k (ring_mul k a1 r) a3) = ring_0 k /\
        ring_add k (ring_mul k (ring_of_num k 2) s) a1 = ring_0 k
        ==> ring_sub k (ring_sub k y (ring_mul k s (ring_sub k x r))) t =
            ring_0 k`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_num k 2:A`] THEN
    ASM_REWRITE_TAC[RING_OF_NUM; RING_0] THEN
    (CONJ_TAC THENL [RING_CARRIER_TAC; RING_TAC]))
  and lemQ = prove
   (`!k c2 c4 d1 d2:A.
        integral_domain k /\
        c2 IN ring_carrier k /\ c4 IN ring_carrier k /\
        d1 IN ring_carrier k /\ d2 IN ring_carrier k
        ==> ~(d1 = ring_0 k) /\ ~(d2 = ring_0 k) /\ ~(d1 = d2) /\
            ec_curve(k,ring_0 k,c2,ring_0 k,c4,ring_0 k)
                    (SOME(d1,ring_0 k)) /\
            ec_curve(k,ring_0 k,c2,ring_0 k,c4,ring_0 k)
                    (SOME(d2,ring_0 k))
            ==> c2 = ring_neg k (ring_add k d1 d2) /\
                c4 = ring_mul k d1 d2`,
    REWRITE_TAC[ec_curve] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RING_0] THEN INTEGRAL_DOMAIN_TAC)
  and lemE = prove
   (`!k x y z w:A.
        x IN ring_carrier k /\ y IN ring_carrier k /\
        z IN ring_carrier k /\ w IN ring_carrier k /\
        ring_sub k x z = w /\ ring_sub k y z = w
        ==> x = y`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier k /\ y1 IN ring_carrier k /\
    x2 IN ring_carrier k /\ y2 IN ring_carrier k /\
    x3 IN ring_carrier k /\ t IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [EC_CURVE_POINT_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(d1:A = ring_0 k) /\ ~(d2:A = ring_0 k) /\ ~(d1:A = d2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
     [UNDISCH_TAC `~(x1:A = x3)` THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `x1:A`; `x3:A`] RING_SUB_EQ_0) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW];
      UNDISCH_TAC `~(x2:A = x3)` THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `x2:A`; `x3:A`] RING_SUB_EQ_0) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW];
      UNDISCH_TAC `~(x1:A = x2)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC lemE THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `x3:A`; `ring_mul k d2 (ring_pow k u 2):A`] THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c2 c4:A.
        c2 IN ring_carrier k /\ c4 IN ring_carrier k /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,x3,sv,t) =
        (k,ring_0 k,c2,ring_0 k,c4,ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [(let tm = rhs(concl(SPEC_ALL ec_cov)) in
     let tm' = vsubst [`k:A ring`,`f:A ring`; `x3:A`,`r:A`; `sv:A`,`s:A`]
                 tm in
     let cs = striplist dest_pair tm' in
     MAP_EVERY EXISTS_TAC [el 2 cs; el 4 cs]) THEN
    REWRITE_TAC[ec_cov; PAIR_EQ] THEN REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC;
      RING_CARRIER_TAC;
      MATCH_MP_TAC FIELD_DIV_UNIQUE THEN ASM_SIMP_TAC[RING_0] THEN
      CONJ_TAC THENL
       [RING_CARRIER_TAC; MATCH_MP_TAC lem1 THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
      ASM_SIMP_TAC[RING_0; RING_POW; FIELD_POW_EQ_0] THEN CONJ_TAC THENL
       [RING_CARRIER_TAC; MATCH_MP_TAC lem3 THEN ASM_SIMP_TAC[RING_POW]];
      MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
      ASM_SIMP_TAC[RING_0; RING_POW; FIELD_POW_EQ_0] THEN CONJ_TAC THENL
       [RING_CARRIER_TAC; MATCH_MP_TAC lem6 THEN ASM_SIMP_TAC[RING_POW]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_cov_point k (u,x3,sv,t) (SOME(x1:A,y1)) = SOME(d1,ring_0 k) /\
    ec_cov_point k (u,x3,sv,t) (SOME(x2:A,y2)) = SOME(d2,ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_cov_point; option_INJ; PAIR_EQ] THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a3:A`; `x1:A`; `y1:A`; `x3:A`;
                   `t:A`; `sv:A`] lemY) THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a3:A`; `x2:A`; `y2:A`; `x3:A`;
                   `t:A`; `sv:A`] lemY) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_0; RING_POW] THEN
    CONJ_TAC THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `u:A`; `x3:A`;
    `sv:A`; `t:A`; `SOME(x1:A,y1:A)`] EC_COV_CURVE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `u:A`; `x3:A`;
    `sv:A`; `t:A`; `SOME(x2:A,y2:A)`] EC_COV_CURVE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c2:A`; `c4:A`; `d1:A`; `d2:A`] lemQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_cov_point; option_INJ; PAIR_EQ] THEN
  CONJ_TAC THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
  ASM_SIMP_TAC[RING_0; RING_POW; FIELD_POW_EQ_0] THEN
  (CONJ_TAC THENL [RING_CARRIER_TAC; ZCC_PURE_RING_TAC]));;

(* ------------------------------------------------------------------------- *)
(* The point map of a change of variables commutes with a homomorphism of    *)
(* the field to itself that fixes u, r, s and t.                             *)
(* ------------------------------------------------------------------------- *)

let EC_COV_POINT_MAP = prove
 (`!(k:A ring) (f:A->A) u r s t a1 a2 a3 a4 a6 P.
        field k /\ ring_homomorphism(k,k) f /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\
        f u = u /\ f r = r /\ f s = s /\ f t = t /\
        ec_curve(k,a1,a2,a3,a4,a6) P
        ==> ec_cov_point k (u,r,s,t) (ec_map f P) =
            ec_map f (ec_cov_point k (u,r,s,t) P)`,
  REPLICATE_TAC 11 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve; ec_map;
              ec_cov_point] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
    (ASSUME `field(k:A ring)`)
    (ASSUME `ring_homomorphism(k,k) (f:A->A)`))) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integral model y^2 = x (x - U1) (x - U2) with U1, U2 coprime,         *)
(* nonzero and distinct has discriminant                                     *)
(* 16 (U1 U2 (U1 - U2))^2 and c4 = 16 (U1^2 - U1 U2 + U2^2): it is           *)
(* multiplicative at an odd prime that divides U1 or U2.                     *)
(* ------------------------------------------------------------------------- *)

let EC_LEGENDRE_INT_MULTIPLICATIVE = prove
 (`!p U1 U2.
        prime p /\ ~(p = 2) /\ coprime(U1:int,U2) /\
        ~(U1 = &0) /\ ~(U2 = &0) /\ ~(U1 = U2) /\
        ((&p:int) divides U1 \/ (&p:int) divides U2)
        ==> ~(ec_disc(integer_ring,&0,--(U1 + U2),&0,U1 * U2,&0) = &0) /\
            (&p:int) divides
            ec_disc(integer_ring,&0,--(U1 + U2),&0,U1 * U2,&0) /\
            ~((&p:int) divides
              ec_c4(integer_ring,&0,--(U1 + U2),&0,U1 * U2,&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ec_disc(integer_ring,&0,--(U1 + U2),&0,U1 * U2,&0) =
    &16 * ((U1 * U2 * (U1 - U2)) * (U1 * U2 * (U1 - U2))) /\
    ec_c4(integer_ring,&0,--(U1 + U2),&0,U1 * U2,&0) =
    &16 * ((U1 * U1 - U1 * U2) + U2 * U2)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[ec_disc; ec_c4; ec_b2; ec_b4; ec_b6; ec_b8; ring_sub;
                INTEGER_RING; INTEGER_RING_OF_NUM; INTEGER_RING_POW] THEN
    CONJ_TAC THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `int_prime(&p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[INT_ENTIRE; INT_SUB_0; INT_OF_NUM_EQ; ARITH_EQ];
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!a b d:int. d divides a
                    ==> d divides
                        &16 * ((a * b * (a - b)) * (a * b * (a - b)))`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(INTEGER_RULE
       `!a b d:int. d divides b
                    ==> d divides
                        &16 * ((a * b * (a - b)) * (a * b * (a - b)))`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`&p:int`; `&16:int`; `(U1 * U1 - U1 * U2) + U2 * U2:int`]
    INT_PRIME_DIVPROD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN DISJ_CASES_TAC THENL
   [SUBGOAL_THEN `(&p:int) divides &2` MP_TAC THENL
     [MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `4` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM num_divides] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&p:int) divides U1 /\ (&p:int) divides U2`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(q \/ q) ==> q`) THEN
    MATCH_MP_TAC INT_PRIME_DIVPROD THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!a b d:int. d divides a /\ d divides (a * a - a * b) + b * b
                    ==> d divides b * b`) THEN
      EXISTS_TAC `U1:int` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(INTEGER_RULE
       `!a b d:int. d divides b /\ d divides (a * a - a * b) + b * b
                    ==> d divides a * a`) THEN
      EXISTS_TAC `U2:int` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&p:int) divides &1` MP_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!x y d:int. coprime(x,y) /\ d divides x /\ d divides y
                  ==> d divides &1`) THEN
    MAP_EVERY EXISTS_TAC [`U1:int`; `U2:int`] THEN ASM_REWRITE_TAC[];
    SIMP_TAC[INT_DIVIDES_ONE_POS; INT_POS; INT_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_1]]);;

(* ------------------------------------------------------------------------- *)
(* Three facts on groups. An element of order dividing 2 in a kernel of      *)
(* odd order is trivial; so a homomorphism of an abelian group with a        *)
(* kernel of odd order is injective on the elements of order dividing 2;     *)
(* and a nontrivial element killed by a power of 2 has a multiple of         *)
(* order exactly 2.                                                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_ODD_KERNEL_ORDER_2 = prove
 (`!(G:A group) (G':B group) (f:A->B) z.
        group_homomorphism(G,G') f /\
        FINITE(group_kernel(G,G') f) /\ ODD(CARD(group_kernel(G,G') f)) /\
        z IN group_kernel(G,G') f /\ group_pow G z 2 = group_id G
        ==> z = group_id G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_GROUP_KERNEL) THEN
  SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(z:A) IN group_kernel(G,G') (f:A->B)` THEN
    SIMP_TAC[group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated G (group_kernel(G,G') (f:A->B))`; `z:A`]
   GROUP_POW_GROUP_ORDER) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED] THEN
  UNDISCH_TAC `ODD(CARD(group_kernel(G,G') (f:A->B)))` THEN
  REWRITE_TAC[ODD_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST1_TAC) THEN
  ASM_SIMP_TAC[group_pow; GROUP_POW_MUL; GROUP_POW_ID; GROUP_MUL_RID]);;

let GROUP_ODD_KERNEL_INJECTIVE_ORDER_2 = prove
 (`!(G:A group) (G':B group) (f:A->B) x y.
        abelian_group G /\ group_homomorphism(G,G') f /\
        FINITE(group_kernel(G,G') f) /\ ODD(CARD(group_kernel(G,G') f)) /\
        x IN group_carrier G /\ y IN group_carrier G /\
        group_pow G x 2 = group_id G /\ group_pow G y 2 = group_id G /\
        f x = f y
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`] GROUP_DIV_EQ_ID) THEN
  ASM_REWRITE_TAC[group_div] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_ODD_KERNEL_ORDER_2 THEN
  MAP_EVERY EXISTS_TAC [`G':B group`; `f:A->B`] THEN
  ASM_REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN `(f:A->B) y IN group_carrier G'` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_RINV; ABELIAN_GROUP_MUL_POW;
               GSYM GROUP_INV_POW; GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID]);;

let GROUP_POW_2_POWER_ORDER_2 = prove
 (`!(G:A group) x n.
        x IN group_carrier G /\ ~(x = group_id G) /\
        group_pow G x (2 EXP n) = group_id G
        ==> ?j. ~(group_pow G x (2 EXP j) = group_id G) /\
                group_pow G (group_pow G x (2 EXP j)) 2 = group_id G`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[EXP] THEN STRIP_TAC THEN
    UNDISCH_TAC `group_pow G (x:A) 1 = group_id G` THEN
    ASM_SIMP_TAC[GROUP_POW_1];
    ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `group_pow G (x:A) (2 EXP n) = group_id G` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[GROUP_POW_POW] THEN
    SUBGOAL_THEN `2 EXP n * 2 = 2 EXP SUC n` SUBST1_TAC THENL
     [REWRITE_TAC[EXP] THEN ARITH_TAC; ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Over an algebraically closed field every point P of an elliptic curve     *)
(* is the start of a tower of halves P_0 = P,                                *)
(* 2 P_(i+1) = P_i (so 2^i P_i = P), by EC_MUL_SURJECTIVE and a choice.      *)
(* ------------------------------------------------------------------------- *)

let EC_HALVING_TOWER_EXISTS = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 P.
        algebraically_closed_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_curve(k,a1,a2,a3,a4,a6) P
        ==> ?pt. pt 0 = P /\
                 (!i. ec_curve(k,a1,a2,a3,a4,a6) (pt i)) /\
                 (!i. ec_add(k,a1,a2,a3,a4,a6) (pt(SUC i)) (pt(SUC i)) =
                      pt i) /\
                 (!i. group_pow (ec_group(k,a1,a2,a3,a4,a6)) (pt i)
                                (2 EXP i) = P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?h. !Q. ec_curve(k:A ring,a1,a2,a3,a4,a6) Q
            ==> ec_curve(k,a1,a2,a3,a4,a6) (h Q) /\
                ec_add(k,a1,a2,a3,a4,a6) (h Q) (h Q) = Q`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `Q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `2`; `Q:(A#A)option`] EC_MUL_SURJECTIVE) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN MATCH_MP_TAC MONO_EXISTS THEN
    GEN_TAC THEN ASM_SIMP_TAC[FPC_EC_GROUP_POW_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`P:(A#A)option`;
    `\(R:(A#A)option) (n:num). (h:(A#A)option->(A#A)option) R`]
   num_RECURSION) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `pt:num->(A#A)option` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. ec_curve(k:A ring,a1,a2,a3,a4,a6) ((pt:num->(A#A)option) i)`
  ASSUME_TAC THENL [INDUCT_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ec_add(k:A ring,a1,a2,a3,a4,a6) (pt(SUC i)) (pt(SUC i)) = pt i`
  ASSUME_TAC THENL [GEN_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_THEN
   `!n. (pt:num->(A#A)option) (SUC n) =
        (h:(A#A)option->(A#A)option) (pt n)` (K ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[EXP; GROUP_POW_1; IN];
    REWRITE_TAC[EXP] THEN
    MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
                   `(pt:num->(A#A)option) (SUC i)`; `2`; `2 EXP i`]
      GROUP_POW_MUL) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FPC_EC_GROUP_POW_2]]);;

(* ------------------------------------------------------------------------- *)
(* On an integral model whose 2-division polynomial has the roots r1,        *)
(* r2, r3 in the valuation ring, with 2 a unit, a point of order 2 over      *)
(* a root that meets another root in the residue field                       *)
(* (r2 - r1 in m, the point over r1 or over r2) is not in the zero           *)
(* component.                                                                *)
(* ------------------------------------------------------------------------- *)

let EC_ZERO_COMPONENT_TWO_TORSION_MEET = prove
 (`!(k:A ring) v m A1 A2 A3 A4 A6 r1 r2 r3 x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ~(ring_of_num k 2 IN m) /\
        r1 IN v /\ r2 IN v /\ r3 IN v /\ ring_sub k r2 r1 IN m /\
        ec_b2(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) =
        ring_neg k (ring_mul k (ring_of_num k 4)
                     (ring_add k r1 (ring_add k r2 r3))) /\
        ec_b4(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) =
        ring_mul k (ring_of_num k 2)
          (ring_add k (ring_mul k r1 r2)
            (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3))) /\
        (x = r1 \/ x = r2) /\ y IN ring_carrier k /\
        ring_add k (ring_mul k (ring_of_num k 2) y)
                   (ring_add k (ring_mul k (ring_of_int k A1) x)
                               (ring_of_int k A3)) = ring_0 k
        ==> ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y))`,
  let lemma = prove
   (`!k c y:A.
        c IN ring_carrier k /\ y IN ring_carrier k /\
        ring_add k (ring_mul k (ring_of_num k 2) y) c = ring_0 k
        ==> ring_mul k (ring_of_num k 2) y = ring_neg k c`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num k 2:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num k 2:A IN m)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r1:A) IN ring_carrier k /\ r2 IN ring_carrier k /\
    r3 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN v /\ x IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_int k A1 IN v /\ ring_of_int (k:A ring) A3 IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC ZCC_VAL_DIV THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A->bool`; `ring_of_num k 2:A`] THEN
    ASM_SIMP_TAC[IN_SUBRING_NUM] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `ring_add k (ring_mul k (ring_of_int k A1) x) (ring_of_int k A3):A`;
      `y:A`] lemma) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_INT] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_NEG; IN_SUBRING_ADD; IN_SUBRING_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_ZERO_COMPONENT_SINGULAR THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
    `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`;
    `r1:A`; `r2:A`; `r3:A`; `y:A`] EC_TWO_TORSION_PARTIAL) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THENL
   [DISCH_THEN(SUBST1_TAC o CONJUNCT1);
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ASM_SIMP_TAC[IN_SUBRING_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Two cancellation facts. In an integral domain where 2 is not 0, 2y + c    *)
(* = 0 = 2z + c gives y = z; and a homomorphism f of the domain to itself    *)
(* that fixes c and d fixes the solution z of c z = d                        *)
(* (c not 0).                                                                *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_DOMAIN_TWICE_UNIQUE = prove
 (`!k c y z:A.
        integral_domain k /\ ~(ring_of_num k 2 = ring_0 k) /\
        c IN ring_carrier k /\ y IN ring_carrier k /\ z IN ring_carrier k /\
        ring_add k (ring_mul k (ring_of_num k 2) y) c = ring_0 k /\
        ring_add k (ring_mul k (ring_of_num k 2) z) c = ring_0 k
        ==> y = z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_num k 2:A`] THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN RING_TAC);;

let RING_HOMOMORPHISM_FIXED_LINEAR = prove
 (`!k (f:A->A) c d z.
        integral_domain k /\ ring_homomorphism(k,k) f /\
        c IN ring_carrier k /\ d IN ring_carrier k /\ z IN ring_carrier k /\
        ~(c = ring_0 k) /\ f c = c /\ f d = d /\ ring_mul k c z = d
        ==> f z = z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `c:A`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    MP_TAC(RING_HOMOMORPHISM_IMAGE_RULE
     (ASSUME `ring_homomorphism(k,k) (f:A->A)`) `ring_mul k c (z:A)`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism hm between the groups of two elliptic curves over a        *)
(* field. The image of a point of order 2, when it is not O, is a point of   *)
(* order 2; and if the kernel is finite of odd order, two points of order    *)
(* 2 whose images have the same x-coordinate have the same x-coordinate.     *)
(* ------------------------------------------------------------------------- *)

let EC_HOM_TWO_TORSION_IMAGE = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 hm x y x' y'.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        group_homomorphism
         (ec_group(k,a1,a2,a3,a4,a6),ec_group(k,b1,b2,b3,b4,b6)) hm /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ring_add k (ring_mul k (ring_of_num k 2) y)
                   (ring_add k (ring_mul k a1 x) a3) = ring_0 k /\
        hm(SOME(x,y)) = SOME(x',y')
        ==> ec_curve(k,b1,b2,b3,b4,b6) (SOME(x',y')) /\
            ring_add k (ring_mul k (ring_of_num k 2) y')
                       (ring_add k (ring_mul k b1 x') b3) = ring_0 k`,
  let lemma = prove
   (`!k a1 a3 x y:A.
        a1 IN ring_carrier k /\ a3 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> ring_add k y (ring_add k y (ring_add k (ring_mul k a1 x) a3)) =
            ring_add k (ring_mul k (ring_of_num k 2) y)
                       (ring_add k (ring_mul k a1 x) a3)`,
    RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(k:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add(k:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y)) = NONE`
  ASSUME_TAC THENL
   [REWRITE_TAC[EC_ADD_EQ_NONE] THEN ASM_SIMP_TAC[lemma]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k:A ring,b1,b2,b3,b4,b6) (hm(SOME(x:A,y:A))) /\
    ec_add(k,b1,b2,b3,b4,b6) (hm(SOME(x,y))) (hm(SOME(x,y))) = NONE`
  MP_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPECL [`SOME(x:A,y:A)`; `SOME(x:A,y:A)`]) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[EC_ADD_EQ_NONE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x':A) IN ring_carrier k /\ y' IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(k:A ring,b1,b2,b3,b4,b6) (SOME(x',y'))` THEN
    SIMP_TAC[ec_curve];
    ASM_SIMP_TAC[GSYM lemma]]);;

let EC_HOM_TWO_TORSION_INJECTIVE = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 hm x1 y1 x2 y2 x' y1' y2'.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        group_homomorphism
         (ec_group(k,a1,a2,a3,a4,a6),ec_group(k,b1,b2,b3,b4,b6)) hm /\
        FINITE(group_kernel
         (ec_group(k,a1,a2,a3,a4,a6),ec_group(k,b1,b2,b3,b4,b6)) hm) /\
        ODD(CARD(group_kernel
         (ec_group(k,a1,a2,a3,a4,a6),ec_group(k,b1,b2,b3,b4,b6)) hm)) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ring_add k (ring_mul k (ring_of_num k 2) y1)
                   (ring_add k (ring_mul k a1 x1) a3) = ring_0 k /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ring_add k (ring_mul k (ring_of_num k 2) y2)
                   (ring_add k (ring_mul k a1 x2) a3) = ring_0 k /\
        hm(SOME(x1,y1)) = SOME(x',y1') /\ hm(SOME(x2,y2)) = SOME(x',y2')
        ==> x1 = x2`,
  let lemma = prove
   (`!k a1 a3 x y:A.
        a1 IN ring_carrier k /\ a3 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> ring_add k y (ring_add k y (ring_add k (ring_mul k a1 x) a3)) =
            ring_add k (ring_mul k (ring_of_num k 2) y)
                       (ring_add k (ring_mul k a1 x) a3)`,
    RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `hm:(A#A)option->(A#A)option`;
    `x1:A`; `y1:A`; `x':A`; `y1':A`] EC_HOM_TWO_TORSION_IMAGE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `hm:(A#A)option->(A#A)option`;
    `x2:A`; `y2:A`; `x':A`; `y2':A`] EC_HOM_TWO_TORSION_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier k /\ y1 IN ring_carrier k /\
    x2 IN ring_carrier k /\ y2 IN ring_carrier k /\
    x' IN ring_carrier k /\ y1' IN ring_carrier k /\ y2' IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(k:A ring,a1,a2,a3,a4,a6) (SOME(x1,y1))` THEN
    UNDISCH_TAC `ec_curve(k:A ring,a1,a2,a3,a4,a6) (SOME(x2,y2))` THEN
    UNDISCH_TAC `ec_curve(k:A ring,b1,b2,b3,b4,b6) (SOME(x',y1'))` THEN
    UNDISCH_TAC `ec_curve(k:A ring,b1,b2,b3,b4,b6) (SOME(x',y2'))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y1':A) = y2'` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_TWICE_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `ring_add k (ring_mul k b1 x') b3:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_ADD; RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ABELIAN_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_pow (ec_group(k:A ring,a1,a2,a3,a4,a6)) (SOME(x1,y1)) 2 = NONE /\
    group_pow (ec_group(k:A ring,a1,a2,a3,a4,a6)) (SOME(x2,y2)) 2 = NONE`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FPC_EC_GROUP_POW_2; EC_ADD_EQ_NONE; lemma]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
    `ec_group(k:A ring,b1,b2,b3,b4,b6)`; `hm:(A#A)option->(A#A)option`;
    `SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`]
    GROUP_ODD_KERNEL_INJECTIVE_ORDER_2) THEN
  ASM_REWRITE_TAC[IN; option_INJ; PAIR_EQ] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Legendre form over the integers. On an integral model W' over a       *)
(* field k of characteristic 0 let (x_i,w_i), i = 1, 2, 3, be points of      *)
(* order 2 with distinct x_i, 4 x_i = n_i integers,                          *)
(* n1 - n3 = gd U1, n2 - n3 = gd U2, and s^2 = gd in k. Then the change of   *)
(* variables (s/2,x3,-B1/2,w3) is an isomorphism of the group of W' onto     *)
(* the group of y^2 = x (x - U1) (x - U2), it moves (x3,w3) to the origin,   *)
(* and it commutes with every homomorphism of k to itself that fixes s.      *)
(* ------------------------------------------------------------------------- *)

let EC_TWO_TORSION_LEGENDRE_MAP = prove
 (`!(k:A ring) B1 B2 B3 B4 B6 x1 w1 x2 w2 x3 w3 n1 n2 n3 gd U1 U2 s.
        field k /\ ring_char k = 0 /\
        ec_curve(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                 ring_of_int k B4,ring_of_int k B6) (SOME(x1,w1)) /\
        ec_curve(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                 ring_of_int k B4,ring_of_int k B6) (SOME(x2,w2)) /\
        ec_curve(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                 ring_of_int k B4,ring_of_int k B6) (SOME(x3,w3)) /\
        ring_add k (ring_mul k (ring_of_num k 2) w1)
                   (ring_add k (ring_mul k (ring_of_int k B1) x1)
                               (ring_of_int k B3)) = ring_0 k /\
        ring_add k (ring_mul k (ring_of_num k 2) w2)
                   (ring_add k (ring_mul k (ring_of_int k B1) x2)
                               (ring_of_int k B3)) = ring_0 k /\
        ring_add k (ring_mul k (ring_of_num k 2) w3)
                   (ring_add k (ring_mul k (ring_of_int k B1) x3)
                               (ring_of_int k B3)) = ring_0 k /\
        ~(x1 = x2) /\ ~(x1 = x3) /\ ~(x2 = x3) /\
        ring_of_int k n1 = ring_mul k (ring_of_num k 4) x1 /\
        ring_of_int k n2 = ring_mul k (ring_of_num k 4) x2 /\
        ring_of_int k n3 = ring_mul k (ring_of_num k 4) x3 /\
        n1 - n3 = gd * U1 /\ n2 - n3 = gd * U2 /\ ~(gd = &0) /\
        s IN ring_carrier k /\ ring_pow k s 2 = ring_of_int k gd
        ==> ?cv. group_isomorphism
                  (ec_group(k,ring_of_int k B1,ring_of_int k B2,
                            ring_of_int k B3,ring_of_int k B4,
                            ring_of_int k B6),
                   ec_group(k,ring_of_int k (&0),ring_of_int k (--(U1 + U2)),
                            ring_of_int k (&0),ring_of_int k (U1 * U2),
                            ring_of_int k (&0))) cv /\
                 cv(SOME(x3,w3)) = SOME(ring_0 k,ring_0 k) /\
                 !f R. ring_homomorphism(k,k) f /\ f s = s /\
                       ec_curve(k,ring_of_int k B1,ring_of_int k B2,
                                ring_of_int k B3,ring_of_int k B4,
                                ring_of_int k B6) R
                       ==> cv(ec_map f R) = ec_map f (cv R)`,
  let lemmaD = prove
   (`!k x1 x3 q1 q3 g d u s:A.
        integral_domain k /\ ~(ring_of_num k 4 = ring_0 k) /\
        x1 IN ring_carrier k /\ x3 IN ring_carrier k /\
        q1 IN ring_carrier k /\ q3 IN ring_carrier k /\
        g IN ring_carrier k /\ d IN ring_carrier k /\
        u IN ring_carrier k /\ s IN ring_carrier k /\
        q1 = ring_mul k (ring_of_num k 4) x1 /\
        q3 = ring_mul k (ring_of_num k 4) x3 /\
        ring_sub k q1 q3 = ring_mul k g d /\
        ring_pow k s 2 = g /\ ring_mul k (ring_of_num k 2) u = s
        ==> ring_sub k x1 x3 = ring_mul k d (ring_pow k u 2)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_num k 4:A`] THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_TAC])
  and lemmaS = prove
   (`!k b q:A.
        b IN ring_carrier k /\ q IN ring_carrier k /\
        ring_mul k (ring_of_num k 2) q = b
        ==> ring_add k (ring_mul k (ring_of_num k 2) (ring_neg k q)) b =
            ring_0 k`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemmaN = prove
   (`!k c y:A.
        c IN ring_carrier k /\ y IN ring_carrier k /\
        ring_add k (ring_mul k (ring_of_num k 2) y) c = ring_0 k
        ==> ring_mul k (ring_of_num k 2) y = ring_neg k c`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  ASSUME_TAC(ISPECL [`k:A ring`; `B1:int`] RING_OF_INT) THEN
  ASSUME_TAC(ISPECL [`k:A ring`; `B3:int`] RING_OF_INT) THEN
  SUBGOAL_THEN
   `~(ring_of_num k 2:A = ring_0 k) /\ ~(ring_of_num k 4:A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier k /\ x2 IN ring_carrier k /\
    x3 IN ring_carrier k /\ w3 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [EC_CURVE_POINT_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(s:A = ring_0 k)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s:A`; `2`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
    ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?u sv:A.
        u IN ring_carrier k /\ sv IN ring_carrier k /\
        ring_mul k (ring_of_num k 2) u = s /\
        ring_add k (ring_mul k (ring_of_num k 2) sv) (ring_of_int k B1) =
        ring_0 k /\
        (!f. ring_homomorphism(k,k) f /\ f s = s ==> f u = u /\ f sv = sv)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_div k s (ring_of_num k 2):A`;
      `ring_neg k (ring_div k (ring_of_int k B1) (ring_of_num k 2)):A`] THEN
    REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC;
      RING_CARRIER_TAC;
      MATCH_MP_TAC FIELD_DIV_LMUL THEN ASM_REWRITE_TAC[RING_OF_NUM];
      MATCH_MP_TAC lemmaS THEN
      ASM_SIMP_TAC[RING_DIV; RING_OF_NUM; FIELD_DIV_LMUL];
      X_GEN_TAC `f:A->A` THEN STRIP_TAC THEN
      CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
        (ASSUME `field(k:A ring)`)
        (ASSUME `ring_homomorphism(k,k) (f:A->A)`))) THEN
      FIRST_ASSUM(fun th ->
        ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th])];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_mul k (ring_of_num k 2) u:A = s` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_of_int k n1) (ring_of_int k n3):A =
    ring_mul k (ring_of_int k gd) (ring_of_int k U1) /\
    ring_sub k (ring_of_int k n2) (ring_of_int k n3):A =
    ring_mul k (ring_of_int k gd) (ring_of_int k U2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_SUB; GSYM RING_OF_INT_MUL] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k x1 x3:A = ring_mul k (ring_of_int k U1) (ring_pow k u 2) /\
    ring_sub k x2 x3:A = ring_mul k (ring_of_int k U2) (ring_pow k u 2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC lemmaD THENL
     [MAP_EVERY EXISTS_TAC
       [`ring_of_int k n1:A`; `ring_of_int k n3:A`; `ring_of_int k gd:A`;
        `s:A`];
      MAP_EVERY EXISTS_TAC
       [`ring_of_int k n2:A`; `ring_of_int k n3:A`; `ring_of_int k gd:A`;
        `s:A`]] THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k B1:A`; `ring_of_int k B2:A`;
    `ring_of_int k B3:A`; `ring_of_int k B4:A`; `ring_of_int k B6:A`;
    `x1:A`; `w1:A`; `x2:A`; `w2:A`; `x3:A`; `w3:A`; `u:A`; `sv:A`;
    `ring_of_int k U1:A`; `ring_of_int k U2:A`] EC_COV_LEGENDRE) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN
  EXISTS_TAC `ec_cov_point (k:A ring) (u,x3,sv,w3)` THEN
  REWRITE_TAC[RING_OF_INT_0; RING_OF_INT_NEG; RING_OF_INT_ADD;
              RING_OF_INT_MUL] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `ring_of_int k B1:A`; `ring_of_int k B2:A`;
      `ring_of_int k B3:A`; `ring_of_int k B4:A`; `ring_of_int k B6:A`;
      `u:A`; `x3:A`; `sv:A`; `w3:A`] EC_COV_GROUP_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
  UNDISCH_THEN
   `!f:A->A. ring_homomorphism(k,k) f /\ f s = s
             ==> f u = u /\ f (sv:A) = sv`
   (MP_TAC o SPEC `f:A->A`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
  SUBGOAL_THEN `(f:A->A) x3 = x3` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FIXED_LINEAR THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `ring_of_num k 4:A`; `ring_of_int k n3:A`] THEN
    ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->A) w3 = w3` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FIXED_LINEAR THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `ring_of_num k 2:A`;
      `ring_neg k (ring_add k (ring_mul k (ring_of_int k B1) x3)
                              (ring_of_int k B3)):A`] THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC;
      MP_TAC(RING_HOMOMORPHISM_IMAGE_RULE
       (ASSUME `ring_homomorphism(k,k) (f:A->A)`)
       `ring_neg k (ring_add k (ring_mul k (ring_of_int k B1) x3)
                               (ring_of_int k B3)):A`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC lemmaN THEN ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_COV_POINT_MAP THEN
  MAP_EVERY EXISTS_TAC
   [`ring_of_int k B1:A`; `ring_of_int k B2:A`; `ring_of_int k B3:A`;
    `ring_of_int k B4:A`; `ring_of_int k B6:A`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Transport of the inertia statement along a homomorphism. Let ps be a      *)
(* homomorphism from the group of an integral model E to the group of an     *)
(* integral model E'' that is multiplicative at q, commuting with an         *)
(* inertia element f at a place over q. For a point Q of E every multiple    *)
(* of f(Q) - Q is mapped by ps into the zero component of E'':               *)
(* ps(f(Q) - Q) = f(ps Q) - ps Q, to which EC_INERTIA_ZERO_COMPONENT_SUB     *)
(* and MRE_ZERO_COMPONENT_POW apply.                                         *)
(* ------------------------------------------------------------------------- *)

let EC_INERTIA_ZERO_COMPONENT_HOM = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 C1 C2 C3 C4 C6 q v m f ps Q N.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ~(ec_disc(integer_ring,C1,C2,C3,C4,C6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,C1,C2,C3,C4,C6) /\
        ~((&q:int) divides ec_c4(integer_ring,C1,C2,C3,C4,C6)) /\
        valuation_lies_over k (v,m) q /\
        f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m) /\
        group_homomorphism
         (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6),
          ec_group(k,ring_of_int k C1,ring_of_int k C2,ring_of_int k C3,
                   ring_of_int k C4,ring_of_int k C6)) ps /\
        (!R. ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) R
             ==> ps(ec_map f R) = ec_map f (ps R)) /\
        ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) Q
        ==> ec_zero_component k (v,m) (C1,C2,C3,C4,C6)
             (ps(group_pow
                  (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6))
                  (ec_add(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)
                     (ec_map f Q)
                     (ec_neg(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) Q)) N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `C1:int`; `C2:int`; `C3:int`; `C4:int`;
                 `C6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    QBAR_INERTIA_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) (ec_map (f:A->A) Q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `k:A ring`; `f:A->A`; `ring_of_int k A1:A`;
      `ring_of_int k A2:A`; `ring_of_int k A3:A`; `ring_of_int k A4:A`;
      `ring_of_int k A6:A`; `Q:(A#A)option`] EC_CURVE_MAP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6)
      (ec_neg(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (Q:(A#A)option))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6)
      (ec_add(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)
         (ec_map (f:A->A) Q)
         (ec_neg(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) Q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `gam = ec_add(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6)
            (ec_map (f:A->A) Q)
            (ec_neg(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6) Q)` THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th; IN]) THEN
  MATCH_MP_TAC MRE_ZERO_COMPONENT_POW THEN EXISTS_TAC `q:num` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rhs(concl th)) &&
      fst(dest_var(rhs(concl th))) = "gam")) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC EC_INERTIA_ZERO_COMPONENT_SUB THEN EXISTS_TAC `q:num` THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The displacement of a point by a field homomorphism f of k to itself, on  *)
(* an integral model: if the N-th multiple of a point Q is fixed by f, the   *)
(* point f(Q) - Q is killed by N (f acts on the group of the model by a      *)
(* homomorphism).                                                            *)
(* ------------------------------------------------------------------------- *)

let EC_MAP_DISPLACEMENT_POW = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 f Q N.
        field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ring_homomorphism(k,k) f /\
        ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) Q /\
        ec_map f
         (group_pow
           (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6)) Q N) =
        group_pow
         (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6)) Q N
        ==> ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) (ec_map f Q) /\
            ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6)
              (ec_add(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
                 (ec_map f Q)
                 (ec_neg(k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6) Q)) /\
            group_pow
             (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6))
             (ec_add(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6)
                (ec_map f Q)
                (ec_neg(k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) Q)) N = NONE`,
  let ga =
   `ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6)`
  and gneg =
   `ec_neg(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
           ring_of_int k A4,ring_of_int k A6) (Q:(A#A)option)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  SUBGOAL_THEN `ring_monomorphism(k,k) (f:A->A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 (MP_TAC o SPEC `ring_1 k:A`) ACCEPT_TAC) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k:A ring`; `f:A->A`; `ring_of_int k A1:A`;
    `ring_of_int k A2:A`; `ring_of_int k A3:A`; `ring_of_int k A4:A`;
    `ring_of_int k A6:A`] EC_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
    `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`]
   ABELIAN_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) (ec_map (f:A->A) Q) /\
    ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6)
      (ec_neg(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (Q:(A#A)option)) /\
    ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6)
      (group_pow
        (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)) (Q:(A#A)option) N)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `k:A ring`; `f:A->A`; `ring_of_int k A1:A`;
        `ring_of_int k A2:A`; `ring_of_int k A3:A`; `ring_of_int k A4:A`;
        `ring_of_int k A6:A`; `Q:(A#A)option`] EC_CURVE_MAP) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [ga; `Q:(A#A)option`; `N:num`] GROUP_POW) THEN
      ASM_REWRITE_TAC[IN]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [ga; `ec_map (f:A->A) Q`; gneg; `N:num`]
    ABELIAN_GROUP_MUL_POW) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [ga; ga; `ec_map (f:A->A)`] GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`Q:(A#A)option`; `N:num`]) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [ga; `Q:(A#A)option`; `N:num`] GROUP_INV_POW) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EC_ADD_NEG THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The labelling at p for any labelling r1, r2, r3 of the three roots of     *)
(* the Frey model with 4 r1 = z1, 4 (r2 - r1) = z2 divisible by p and        *)
(* 4 (r3 - r1) = z3 prime to p: with (x_i,w_i) the images under hm of the    *)
(* points of order 2 over r_i, 4 x_i = n_i integers, n1 - n3 = gd U1,        *)
(* n2 - n3 = gd U2 and U1, U2 coprime (if gd is not 0: it is not, the        *)
(* three images being distinct), the prime p divides neither U1 nor          *)
(* U2 (the image of the point over the far root r3 is the far point of the   *)
(* triple of the quotient).                                                  *)
(* ------------------------------------------------------------------------- *)

let FREY_LABEL_P_GEN = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 B1 B2 B3 B4 B6 hm
    r1 r2 r3 y1 y2 y3 z1 z2 z3 x1 w1 x2 w2 x3 w3 n1 n2 n3 gd U1 U2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        (&p:int) divides a * b * c /\
        ~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0) /\
        group_homomorphism
         (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6),
          ec_group(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                   ring_of_int k B4,ring_of_int k B6)) hm /\
        FINITE(group_kernel
         (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6),
          ec_group(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                   ring_of_int k B4,ring_of_int k B6)) hm) /\
        CARD(group_kernel
         (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6),
          ec_group(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                   ring_of_int k B4,ring_of_int k B6)) hm) = p /\
        (!f R. f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
               ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6) R
               ==> hm(ec_map f R) = ec_map f (hm R)) /\
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k /\
        ring_mul k (ring_of_num k 4) (ring_add k r1 (ring_add k r2 r3)) =
        ring_sub k (ring_of_int k (a pow p)) (ring_of_int k (b pow p)) /\
        ring_mul k (ring_of_num k 16)
          (ring_add k (ring_mul k r1 r2)
            (ring_add k (ring_mul k r1 r3) (ring_mul k r2 r3))) =
        ring_neg k (ring_mul k (ring_of_int k (a pow p))
                               (ring_of_int k (b pow p))) /\
        ring_mul k r1 (ring_mul k r2 r3) = ring_0 k /\
        ring_mul k (ring_of_num k 4) r1 = ring_of_int k z1 /\
        ring_mul k (ring_of_num k 4) (ring_sub k r2 r1) = ring_of_int k z2 /\
        ~(z2 = &0) /\ (&p:int) divides z2 /\
        ring_mul k (ring_of_num k 4) (ring_sub k r3 r1) = ring_of_int k z3 /\
        ~((&p:int) divides z3) /\
        y1 IN ring_carrier k /\ y2 IN ring_carrier k /\ y3 IN ring_carrier k /\
        ring_add k (ring_mul k (ring_of_num k 2) y1) r1 = ring_0 k /\
        ring_add k (ring_mul k (ring_of_num k 2) y2) r2 = ring_0 k /\
        ring_add k (ring_mul k (ring_of_num k 2) y3) r3 = ring_0 k /\
        hm(SOME(r1,y1)) = SOME(x1,w1) /\
        hm(SOME(r2,y2)) = SOME(x2,w2) /\
        hm(SOME(r3,y3)) = SOME(x3,w3) /\
        ring_of_int k n1 = ring_mul k (ring_of_num k 4) x1 /\
        ring_of_int k n2 = ring_mul k (ring_of_num k 4) x2 /\
        ring_of_int k n3 = ring_mul k (ring_of_num k 4) x3 /\
        n1 - n3 = gd * U1 /\ n2 - n3 = gd * U2 /\
        (~(gd = &0) ==> coprime(U1,U2))
        ==> ~((&p:int) divides U1) /\ ~((&p:int) divides U2)`,
  let lemmaNE = prove
   (`!(k:A ring) x y z.
        field k /\ ring_char k = 0 /\ y IN ring_carrier k /\
        ring_mul k (ring_of_num k 4) (ring_sub k x y) = ring_of_int k z /\
        ~(z = &0)
        ==> ~(x = y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_mul k (ring_of_num k 4) (ring_sub k y y):A = ring_of_int k z` THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_RZERO; RING_OF_NUM] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0])
  and lemma43 = prove
   (`!k r1 r2 r3 q2 q3:A.
        r1 IN ring_carrier k /\ r2 IN ring_carrier k /\ r3 IN ring_carrier k /\
        q2 IN ring_carrier k /\ q3 IN ring_carrier k /\
        ring_mul k (ring_of_num k 4) (ring_sub k r2 r1) = q2 /\
        ring_mul k (ring_of_num k 4) (ring_sub k r3 r1) = q3
        ==> ring_mul k (ring_of_num k 4) (ring_sub k r3 r2) =
            ring_sub k q3 q2`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemmaZ = prove
   (`!(k:A ring) x x' n n'.
        integral_domain k /\ ~(ring_of_num k 4 = ring_0 k) /\
        x IN ring_carrier k /\ x' IN ring_carrier k /\
        ring_of_int k n = ring_mul k (ring_of_num k 4) x /\
        ring_of_int k n' = ring_mul k (ring_of_num k 4) x' /\
        ~(x = x')
        ==> ~(n = n')`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(x:A = x')` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_num k 4:A`] THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN ASM_MESON_TAC[])
  and lemmaN = prove
   (`!k c y:A.
        c IN ring_carrier k /\ y IN ring_carrier k /\
        ring_add k (ring_mul k (ring_of_num k 2) y) c = ring_0 k
        ==> ring_mul k (ring_of_num k 2) y = ring_neg k c`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemmaA = prove
   (`!k a b:A.
        a IN ring_carrier k /\ b IN ring_carrier k
        ==> ring_add k a (ring_sub k b a) = b`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and img = ISPECL
   [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
    `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`;
    `ring_of_int k B1:A`; `ring_of_int k B2:A`; `ring_of_int k B3:A`;
    `ring_of_int k B4:A`; `ring_of_int k B6:A`;
    `hm:(A#A)option->(A#A)option`] EC_HOM_TWO_TORSION_IMAGE
  and inj = ISPECL
   [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
    `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`;
    `ring_of_int k B1:A`; `ring_of_int k B2:A`; `ring_of_int k B3:A`;
    `ring_of_int k B4:A`; `ring_of_int k B6:A`;
    `hm:(A#A)option->(A#A)option`] EC_HOM_TWO_TORSION_INJECTIVE
  and ga =
   `ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6)`
  and gb =
   `ec_group(k:A ring,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
             ring_of_int k B4,ring_of_int k B6)`
  and gc =
   `ec_group(k:A ring,ring_of_int k (&0),ring_of_int k (--(U1 + U2)),
             ring_of_int k (&0),ring_of_int k (U1 * U2),ring_of_int k (&0))`
  and ia =
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`]
  and fa =
   [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`; `A3:int`;
    `A4:int`; `A6:int`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `prime p /\ 5 <= p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [frey_package]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 2) /\ ODD p` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `x /\ (x ==> y) ==> x /\ y`) THEN CONJ_TAC THENL
     [UNDISCH_TAC `5 <= p` THEN ARITH_TAC;
      DISCH_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_ODD) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num k 2:A = ring_0 k) /\ ~(ring_of_num k 4:A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL fa FREY_CURVE_INT_DISC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL (fa @ [`p:num`]) FREY_CURVE_INT_DISC_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL (fa @ [`p:num`]) FREY_CURVE_INT_C4) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL ia MRE_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                 `B6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL (`k:A ring`::fa @ [`r1:A`; `r2:A`; `r3:A`])
    FREY_CURVE_INT_ROOTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k (ring_of_num k 2) y1)
               (ring_add k (ring_mul k (ring_of_int k A1) r1)
                           (ring_of_int k A3)) = ring_0 k /\
    ring_add k (ring_mul k (ring_of_num k 2) y2)
               (ring_add k (ring_mul k (ring_of_int k A1) r2)
                           (ring_of_int k A3)) = ring_0 k /\
    ring_add k (ring_mul k (ring_of_num k 2) y3)
               (ring_add k (ring_mul k (ring_of_int k A1) r3)
                           (ring_of_int k A3)) = ring_0 (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FPA_FREY_INT_COEFFS) THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_OF_INT_1; RING_OF_INT_0; RING_MUL_LID;
                 RING_ADD_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) (SOME(r1:A,y1)) /\
    ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) (SOME(r2:A,y2)) /\
    ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) (SOME(r3:A,y3))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC EC_TWO_TORSION_ON_CURVE THEN
    MAP_EVERY EXISTS_TAC [`r1:A`; `r2:A`; `r3:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r1:A`; `y1:A`; `x1:A`; `w1:A`] img) THEN
  MP_TAC(SPECL [`r2:A`; `y2:A`; `x2:A`; `w2:A`] img) THEN
  MP_TAC(SPECL [`r3:A`; `y3:A`; `x3:A`; `w3:A`] img) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier k /\ x2 IN ring_carrier k /\
    x3 IN ring_carrier k /\ w1 IN ring_carrier k /\
    w2 IN ring_carrier k /\ w3 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [EC_CURVE_POINT_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(r2:A = r1)` ASSUME_TAC THENL
   [MATCH_MP_TAC lemmaNE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `z2:int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(r3:A = r1)` ASSUME_TAC THENL
   [MATCH_MP_TAC lemmaNE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `z3:int`] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((&p:int) divides &0)` THEN REWRITE_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(r3:A = r2)` ASSUME_TAC THENL
   [MATCH_MP_TAC lemmaNE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `z3 - z2:int`] THEN
    ASM_REWRITE_TAC[RING_OF_INT_SUB] THEN CONJ_TAC THENL
     [MATCH_MP_TAC lemma43 THEN EXISTS_TAC `r1:A` THEN
      ASM_REWRITE_TAC[RING_OF_INT];
      REWRITE_TAC[INT_SUB_0] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((&p:int) divides z2)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x1:A = x2) /\ ~(x1:A = x3) /\ ~(x2:A = x3)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
     [MP_TAC(SPECL [`r1:A`; `y1:A`; `r2:A`; `y2:A`; `x2:A`; `w1:A`; `w2:A`]
        inj);
      MP_TAC(SPECL [`r1:A`; `y1:A`; `r3:A`; `y3:A`; `x3:A`; `w1:A`; `w3:A`]
        inj);
      MP_TAC(SPECL [`r2:A`; `y2:A`; `r3:A`; `y3:A`; `x3:A`; `w2:A`; `w3:A`]
        inj)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n1:int = n3) /\ ~(n2:int = n3) /\ ~(n1:int = n2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC lemmaZ THENL
     [MAP_EVERY EXISTS_TAC [`k:A ring`; `x1:A`; `x3:A`];
      MAP_EVERY EXISTS_TAC [`k:A ring`; `x2:A`; `x3:A`];
      MAP_EVERY EXISTS_TAC [`k:A ring`; `x1:A`; `x2:A`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(gd:int = &0) /\ ~(U1:int = &0) /\ ~(U2:int = &0) /\ ~(U1:int = U2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`~(n1:int = n2)`; `~(n2:int = n3)`; `~(n1:int = n3)`;
      `n2 - n3:int = gd * U2`; `n1 - n3:int = gd * U1`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  UNDISCH_TAC `~(gd:int = &0) ==> coprime(U1:int,U2)` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM DE_MORGAN_THM] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `U1:int`; `U2:int`]
    EC_LEGENDRE_INT_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k gd:A`; `2`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ASM_REWRITE_TAC[RING_OF_INT; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
    `x1:A`; `w1:A`; `x2:A`; `w2:A`; `x3:A`; `w3:A`;
    `n1:int`; `n2:int`; `n3:int`; `gd:int`; `U1:int`; `U2:int`; `s:A`]
   EC_TWO_TORSION_LEGENDRE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:(A#A)option->(A#A)option`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(&p:int) divides U1 * U2` ASSUME_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
    ASM_SIMP_TAC[INT_DIVIDES_RMUL; INT_DIVIDES_LMUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num k 2:A IN m) /\ ~(ring_of_num k 4:A IN m)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
    ASM_REWRITE_TAC[GSYM num_divides] THEN
    CONJ_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    UNDISCH_TAC `5 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_of_num k 4:A`;
                 `r1:A`] ZCC_VAL_DIV) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_of_num k 4:A`;
                 `ring_sub k r2 r1:A`] ZCC_VAL_DIV) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_of_num k 4:A`;
                 `ring_sub k r3 r1:A`] ZCC_VAL_DIV) THEN
  ASM_SIMP_TAC[IN_SUBRING_NUM; IN_SUBRING_INT; RING_SUB] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(r2:A) IN v /\ (r3:A) IN v` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `r1:A`; `r2:A`] lemmaA) THEN
    MP_TAC(ISPECL [`k:A ring`; `r1:A`; `r3:A`] lemmaA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[IN_SUBRING_ADD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_of_num k 4:A`;
                 `ring_sub k r2 r1:A`] ZCC_VAL_PRIME) THEN
  ASM_SIMP_TAC[IN_SUBRING_NUM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> (f:A->A) r1 = r1`
  (LABEL_TAC "fix1") THENL
   [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`]
      QBAR_INERTIA_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FIXED_LINEAR THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `ring_of_num k 4:A`; `ring_of_int k z1:A`] THEN
    FIRST_ASSUM(fun th ->
      ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_INT;
                      MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th;
                      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
    `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`;
    `SOME(r1:A,y1:A)`] EC_HALVING_TOWER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `pt:num->(A#A)option` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `nn = index 2 (index p (num_of_int(abs z2))) + 2` THEN
  MP_TAC(ISPECL
   (`k:A ring`::fa @
    [`v:A->bool`; `m:A->bool`; `s:A`; `gd:int`; `r1:A`; `r2:A`; `r3:A`;
     `y1:A`; `z2:int`; `z3:int`; `pt:num->(A#A)option`; `nn:num`])
   FREY_HALVING_TOWER_INERTIA_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "nn" THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` (X_CHOOSE_THEN `x:A`
    (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    QBAR_INERTIA_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "fix1" (MP_TAC o SPEC `f:A->A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:A->A) y1 = y1` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FIXED_LINEAR THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `ring_of_num k 2:A`; `ring_neg k r1:A`] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[RING_OF_NUM; RING_NEG;
                   MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
                   MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
    MATCH_MP_TAC lemmaN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_map (f:A->A) (SOME(r1,y1)) = SOME(r1,y1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_map]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) (SOME(x:A,y:A)) /\
    group_pow
     (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6))
     (SOME(x:A,y:A)) (2 EXP nn) = SOME(r1,y1)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_THEN `(pt:num->(A#A)option) nn = SOME(x,y)`
     (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `gam = ec_add(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6)
            (ec_map (f:A->A) (SOME(x,y)))
            (ec_neg(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6) (SOME(x,y)))` THEN
  MP_TAC(ISPECL (ia @ [`f:A->A`; `SOME(x:A,y:A)`; `2 EXP nn`])
    EC_MAP_DISPLACEMENT_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(gam:(A#A)option = NONE)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
      `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`;
      `ec_map (f:A->A) (SOME(x,y))`; `SOME(x:A,y:A)`]
      EC_ADD_NEG_EQ_NONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[ec_map; option_INJ; PAIR_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL (ia @ [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`;
                       `SOME(x:A,y:A)`]) EC_INERTIA_ZERO_COMPONENT_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [ga; `gam:(A#A)option`; `nn:num`]
    GROUP_POW_2_POWER_ORDER_2) THEN
  ASM_REWRITE_TAC[IN] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL (ia @ [`p:num`; `v:A->bool`; `m:A->bool`;
                       `gam:(A#A)option`; `2 EXP j`])
    MRE_ZERO_COMPONENT_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [ga; `gam:(A#A)option`; `2 EXP j`] GROUP_POW) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_TAC THEN
  ABBREV_TAC
   `tp = group_pow
          (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6))
          (gam:(A#A)option) (2 EXP j)` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
    `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`;
    `tp:(A#A)option`] FPC_EC_GROUP_POW_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `?xt yt:A. (tp:(A#A)option) = SOME(xt,yt)`
   (X_CHOOSE_THEN `xt:A` (X_CHOOSE_THEN `yt:A` SUBST_ALL_TAC))
  THENL
   [UNDISCH_TAC `~(tp:(A#A)option = NONE)` THEN
    SPEC_TAC(`tp:(A#A)option`,`tp:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
                option_INJ; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
    `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`;
    `r1:A`; `r2:A`; `r3:A`; `xt:A`; `yt:A`] EC_TWO_TORSION_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `(yt:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (SOME(xt:A,yt))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(xt:A = r1) /\ ~(xt:A = r2)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM DE_MORGAN_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`; `A2:int`; `A3:int`;
      `A4:int`; `A6:int`; `r1:A`; `r2:A`; `r3:A`; `xt:A`; `yt:A`]
     EC_ZERO_COMPONENT_TWO_TORSION_MEET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `xt:A = r3` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `xt:A = r1 \/ xt = r2 \/ xt = r3` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `yt:A = y3` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_TWICE_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`;
      `ring_add k (ring_mul k (ring_of_int k A1) r3) (ring_of_int k A3):A`]
    THEN ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [ga; gb; gc; `hm:(A#A)option->(A#A)option`;
    `cv:(A#A)option->(A#A)option`] GROUP_HOMOMORPHISM_COMPOSE) THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> rand(concl th) = `hm:(A#A)option->(A#A)option`)) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!R. ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) R
        ==> (cv:(A#A)option->(A#A)option)
              ((hm:(A#A)option->(A#A)option) (ec_map (f:A->A) R)) =
            ec_map f (cv (hm R))`
  ASSUME_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   (ia @ [`&0:int`; `--(U1 + U2):int`; `&0:int`; `U1 * U2:int`; `&0:int`;
          `p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`;
          `(cv:(A#A)option->(A#A)option) o (hm:(A#A)option->(A#A)option)`;
          `SOME(x:A,y:A)`; `2 EXP j`]) EC_INERTIA_ZERO_COMPONENT_HOM) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`; `&0:int`; `--(U1 + U2):int`;
    `&0:int`; `U1 * U2:int`; `&0:int`] EC_ZERO_COMPONENT_ORIGIN) THEN
  ASM_REWRITE_TAC[INT_DIVIDES_0] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The labelling at p. For the points T_a = (-b^p/4,b^p/8),                  *)
(* T_b = (a^p/4,-a^p/8), T_c = (0,0) of order 2 of the Frey model, with      *)
(* ea, eb, ec = 4 x(hm T_a), 4 x(hm T_b), 4 x(hm T_c) and                    *)
(* eb - ec = gd Ya, ec - ea = gd Yb, ea - eb = gd Yc, Ya and Yb coprime:     *)
(* if p divides a it divides neither Yb nor Yc, and likewise for b and c.    *)
(* Three instances of FREY_LABEL_P_GEN: the roots are labelled               *)
(* (0,a^p/4,-b^p/4) for p | a, (0,-b^p/4,a^p/4) for p | b and                *)
(* (a^p/4,-b^p/4,0) for p | c.                                               *)
(* ------------------------------------------------------------------------- *)

let FREY_LABEL_P = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 B1 B2 B3 B4 B6 hm xa ya xb yb xc yc
    ea eb ec gd Ya Yb Yc.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        ~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0) /\
        group_homomorphism
         (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6),
          ec_group(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                   ring_of_int k B4,ring_of_int k B6)) hm /\
        FINITE(group_kernel
         (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6),
          ec_group(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                   ring_of_int k B4,ring_of_int k B6)) hm) /\
        CARD(group_kernel
         (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6),
          ec_group(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                   ring_of_int k B4,ring_of_int k B6)) hm) = p /\
        (!f R. f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
               ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6) R
               ==> hm(ec_map f R) = ec_map f (hm R)) /\
        hm(SOME(ring_neg k (ring_div k (ring_of_int k (b pow p))
                                       (ring_of_num k 4)),
                ring_div k (ring_of_int k (b pow p)) (ring_of_num k 8))) =
        SOME(xa,ya) /\
        hm(SOME(ring_div k (ring_of_int k (a pow p)) (ring_of_num k 4),
                ring_neg k (ring_div k (ring_of_int k (a pow p))
                                       (ring_of_num k 8)))) =
        SOME(xb,yb) /\
        hm(SOME(ring_0 k,ring_0 k)) = SOME(xc,yc) /\
        ring_of_int k ea = ring_mul k (ring_of_num k 4) xa /\
        ring_of_int k eb = ring_mul k (ring_of_num k 4) xb /\
        ring_of_int k ec = ring_mul k (ring_of_num k 4) xc /\
        eb - ec = gd * Ya /\ ec - ea = gd * Yb /\ ea - eb = gd * Yc /\
        coprime(Ya,Yb)
        ==> ((&p:int) divides a ==> ~(&p divides Yb) /\ ~(&p divides Yc)) /\
            ((&p:int) divides b ==> ~(&p divides Ya) /\ ~(&p divides Yc)) /\
            ((&p:int) divides c ==> ~(&p divides Ya) /\ ~(&p divides Yb))`,
  let lemma = prove
   (`!k ak bk qa qb:A.
        ak IN ring_carrier k /\ bk IN ring_carrier k /\
        qa IN ring_carrier k /\ qb IN ring_carrier k /\
        ring_mul k (ring_of_num k 4) qa = ak /\
        ring_mul k (ring_of_num k 4) qb = bk
        ==> ring_mul k (ring_of_num k 4)
              (ring_add k (ring_0 k) (ring_add k qa (ring_neg k qb))) =
            ring_sub k ak bk /\
            ring_mul k (ring_of_num k 16)
              (ring_add k (ring_mul k (ring_0 k) qa)
                (ring_add k (ring_mul k (ring_0 k) (ring_neg k qb))
                            (ring_mul k qa (ring_neg k qb)))) =
            ring_neg k (ring_mul k ak bk) /\
            ring_mul k (ring_0 k) (ring_mul k qa (ring_neg k qb)) =
            ring_0 k /\
            ring_mul k (ring_of_num k 4)
              (ring_add k (ring_0 k) (ring_add k (ring_neg k qb) qa)) =
            ring_sub k ak bk /\
            ring_mul k (ring_of_num k 16)
              (ring_add k (ring_mul k (ring_0 k) (ring_neg k qb))
                (ring_add k (ring_mul k (ring_0 k) qa)
                            (ring_mul k (ring_neg k qb) qa))) =
            ring_neg k (ring_mul k ak bk) /\
            ring_mul k (ring_0 k) (ring_mul k (ring_neg k qb) qa) =
            ring_0 k /\
            ring_mul k (ring_of_num k 4)
              (ring_add k qa (ring_add k (ring_neg k qb) (ring_0 k))) =
            ring_sub k ak bk /\
            ring_mul k (ring_of_num k 16)
              (ring_add k (ring_mul k qa (ring_neg k qb))
                (ring_add k (ring_mul k qa (ring_0 k))
                            (ring_mul k (ring_neg k qb) (ring_0 k)))) =
            ring_neg k (ring_mul k ak bk) /\
            ring_mul k qa (ring_mul k (ring_neg k qb) (ring_0 k)) =
            ring_0 k /\
            ring_mul k (ring_of_num k 4) (ring_sub k qa (ring_0 k)) = ak /\
            ring_mul k (ring_of_num k 4)
              (ring_sub k (ring_neg k qb) (ring_0 k)) = ring_neg k bk /\
            ring_mul k (ring_of_num k 4) (ring_sub k (ring_neg k qb) qa) =
            ring_neg k (ring_add k ak bk) /\
            ring_mul k (ring_of_num k 4) (ring_sub k (ring_0 k) qa) =
            ring_neg k ak /\
            ring_mul k (ring_of_num k 4) (ring_0 k) = ring_0 k /\
            ring_add k (ring_mul k (ring_of_num k 2) (ring_0 k)) (ring_0 k) =
            ring_0 k`,
    REPEAT STRIP_TAC THEN RING_TAC_ON `:A`)
  and lemmaY = prove
   (`!k ak q h:A.
        integral_domain k /\ ~(ring_of_num k 8 = ring_0 k) /\
        ak IN ring_carrier k /\ q IN ring_carrier k /\ h IN ring_carrier k /\
        ring_mul k (ring_of_num k 4) q = ak /\
        ring_mul k (ring_of_num k 8) h = ak
        ==> ring_add k (ring_mul k (ring_of_num k 2) (ring_neg k h)) q =
            ring_0 k /\
            ring_add k (ring_mul k (ring_of_num k 2) h) (ring_neg k q) =
            ring_0 k`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_num k 8:A`] THEN
    ASM_REWRITE_TAC[RING_OF_NUM; RING_0] THEN
    (CONJ_TAC THENL [RING_CARRIER_TAC; RING_TAC]))
  and qa = `ring_div k (ring_of_int k (a pow p)) (ring_of_num k 4):A`
  and qb = `ring_div k (ring_of_int k (b pow p)) (ring_of_num k 4):A`
  and ha = `ring_div k (ring_of_int k (a pow p)) (ring_of_num k 8):A`
  and hb = `ring_div k (ring_of_int k (b pow p)) (ring_of_num k 8):A`
  and nqb =
   `ring_neg k (ring_div k (ring_of_int k (b pow p)) (ring_of_num k 4)):A`
  and nha =
   `ring_neg k (ring_div k (ring_of_int k (a pow p)) (ring_of_num k 8)):A`
  and gen0 = ISPECL
   [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
    `A3:int`; `A4:int`; `A6:int`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
    `B6:int`; `hm:(A#A)option->(A#A)option`] FREY_LABEL_P_GEN
  and simps =
   [RING_0; RING_NEG; RING_DIV; RING_OF_INT; RING_OF_NUM; RING_OF_INT_NEG;
    RING_OF_INT_0; INT_POW_EQ_0; INT_NEG_EQ_0; INT_DIVIDES_RNEG;
    INT_DIVIDES_RPOW; PRIME_IMP_NZ; FIELD_DIV_LMUL] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [frey_package]) THEN
  SUBGOAL_THEN
   `~(ring_of_num k 4:A = ring_0 k) /\ ~(ring_of_num k 8:A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k (a pow p):A`; `ring_of_int k (b pow p):A`;
    qa; qb] lemma) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; RING_OF_INT; RING_OF_NUM; FIELD_DIV_LMUL];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k (a pow p):A`; qa; ha]
    lemmaY) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k (b pow p):A`; qb; hb]
    lemmaY) THEN
  ASM_SIMP_TAC[RING_DIV; RING_OF_INT; RING_OF_NUM; FIELD_DIV_LMUL] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `(&p:int) divides a * b * c` ASSUME_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!d a b c:int. d divides a ==> d divides a * b * c`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((&p:int) divides b pow p)` ASSUME_TAC THENL
     [MATCH_MP_TAC FHV_COPRIME_NOT_DIVIDES_POW THEN
      EXISTS_TAC `a:int` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `eb - ea:int = gd * --Yc` ASSUME_TAC THENL
     [UNDISCH_TAC `ea - eb:int = gd * Yc` THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(gd:int = &0) ==> coprime(Yb:int,--Yc)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `Yc:int = --(Ya + Yb)` SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`~(gd:int = &0)`; `ea - eb:int = gd * Yc`;
          `ec - ea:int = gd * Yb`; `eb - ec:int = gd * Ya`] THEN
        CONV_TAC INT_RING;
        UNDISCH_TAC `coprime(Ya:int,Yb)` THEN CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`ring_0 k:A`; qa; nqb; `ring_0 k:A`; nha; hb;
      `&0:int`; `(a:int) pow p`; `--((b:int) pow p)`;
      `xc:A`; `yc:A`; `xb:A`; `yb:A`; `xa:A`; `ya:A`;
      `ec:int`; `eb:int`; `ea:int`; `gd:int`; `Yb:int`; `--Yc:int`]
     gen0) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC simps; REWRITE_TAC[INT_DIVIDES_RNEG]];
    SUBGOAL_THEN `(&p:int) divides a * b * c` ASSUME_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!d a b c:int. d divides b ==> d divides a * b * c`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((&p:int) divides a pow p)` ASSUME_TAC THENL
     [MATCH_MP_TAC FHV_COPRIME_NOT_DIVIDES_POW THEN
      EXISTS_TAC `b:int` THEN ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec - eb:int = gd * --Ya` ASSUME_TAC THENL
     [UNDISCH_TAC `eb - ec:int = gd * Ya` THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(gd:int = &0) ==> coprime(--Ya:int,Yc)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `Yc:int = --(Ya + Yb)` SUBST1_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`~(gd:int = &0)`; `ea - eb:int = gd * Yc`;
          `ec - ea:int = gd * Yb`; `eb - ec:int = gd * Ya`] THEN
        CONV_TAC INT_RING;
        UNDISCH_TAC `coprime(Ya:int,Yb)` THEN CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`ring_0 k:A`; nqb; qa; `ring_0 k:A`; hb; nha;
      `&0:int`; `--((b:int) pow p)`; `(a:int) pow p`;
      `xc:A`; `yc:A`; `xa:A`; `ya:A`; `xb:A`; `yb:A`;
      `ec:int`; `ea:int`; `eb:int`; `gd:int`; `--Ya:int`; `Yc:int`]
     gen0) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC simps; REWRITE_TAC[INT_DIVIDES_RNEG]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&p:int) divides a * b * c` ASSUME_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!d a b c:int. d divides c ==> d divides a * b * c`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int k (c pow p):A =
    ring_add k (ring_of_int k (a pow p)) (ring_of_int k (b pow p))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_ADD] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(a:int,c)` ASSUME_TAC THENL
   [MATCH_MP_TAC FPA_COPRIME_SUM_POW THEN
    MAP_EVERY EXISTS_TAC [`b:int`; `p:num`] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((&p:int) divides a pow p)` ASSUME_TAC THENL
   [MATCH_MP_TAC FHV_COPRIME_NOT_DIVIDES_POW THEN
    EXISTS_TAC `c:int` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ea - ec:int = gd * --Yb` ASSUME_TAC THENL
   [UNDISCH_TAC `ec - ea:int = gd * Yb` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(gd:int = &0) ==> coprime(Ya:int,--Yb)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `coprime(Ya:int,Yb)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [qa; nqb; `ring_0 k:A`; nha; hb; `ring_0 k:A`;
    `(a:int) pow p`; `--((c:int) pow p)`; `--((a:int) pow p)`;
    `xb:A`; `yb:A`; `xa:A`; `ya:A`; `xc:A`; `yc:A`;
    `eb:int`; `ea:int`; `ec:int`; `gd:int`; `Ya:int`; `--Yb:int`]
   gen0) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC simps; REWRITE_TAC[INT_DIVIDES_RNEG]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_frey_label_p_saved_interface;;
type_invention_error := mg_frey_label_p_saved_tie;;
