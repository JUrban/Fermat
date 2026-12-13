(* ========================================================================= *)
(* The 2-descent map for an elliptic curve                                   *)
(* y^2 = f(x) = x^3 + a x^2 + b x + c without points of order 2, over any    *)
(* field, and the reduction of Mordell-Weil over Q to the finiteness of its  *)
(* image modulo squares.                                                     *)
(*                                                                           *)
(* The cubic algebra K = k[t]/(f) is cubic_ring k (a,b,c), the triples       *)
(* (u0,u1,u2) standing for u0 + u1 theta + u2 theta^2 (CUBIC_RING). The      *)
(* 2-descent map ec_descent2 sends O to 1 and (x,y) to x - theta; its values *)
(* are units (EC_DESCENT2_UNIT). It is a homomorphism modulo squares:        *)
(* delta(P + Q) delta(P) delta(Q) is a square in K, because the line through *)
(* P and Q gives f(t) - (l t + n)^2 = (t - x1)(t - x2)(t - x3)               *)
(* (EC_DESCENT2_ADD). Its kernel is 2E(k): if x0 - theta is a square in K    *)
(* then a tangent line halves P (EC_DESCENT2_HALVE, EC_DESCENT2_SQUARE).     *)
(*                                                                           *)
(* Hence if the values of delta lie in finitely many classes d K^2, then     *)
(* E(k) = S + 2E(k) for a finite set S (EC_DESCENT2_WEAK), and over Q the    *)
(* group E(Q) is finitely generated (MORDELL_WEIL_DESCENT2, by the canonical *)
(* height argument of mwheight.ml).                                          *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/mwheight.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_descent2_iface = !the_interface;;
let ellport_descent2_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The cubic algebra k[t]/(t^3 + a t^2 + b t + c).                           *)
(* ------------------------------------------------------------------------- *)

(* The ring r[t]/(t^3 + a t^2 + b t + c), represented as triples (u0,u1,u2)  *)
(* standing for u0 + u1 theta + u2 theta^2, theta the class of t. With       *)
(* p3 = u1 v2 + u2 v1 and p4 = u2 v2 the product reduces by                  *)
(* theta^3 = -a theta^2 - b theta - c and                                    *)
(* theta^4 = (a^2 - b) theta^2 + (a b - c) theta + a c.                      *)

let cubic_ring = new_definition
 `cubic_ring (r:A ring) (a:A,b:A,c:A) =
        ring(ring_carrier r CROSS ring_carrier r CROSS ring_carrier r,
             (ring_0 r,ring_0 r,ring_0 r),
             (ring_1 r,ring_0 r,ring_0 r),
             (\(u0,u1,u2). ring_neg r u0,ring_neg r u1,ring_neg r u2),
             (\(u0,u1,u2) (v0,v1,v2).
                ring_add r u0 v0,ring_add r u1 v1,ring_add r u2 v2),
             (\(u0,u1,u2) (v0,v1,v2).
                ring_add r
                 (ring_sub r (ring_mul r u0 v0)
                   (ring_mul r c (ring_add r (ring_mul r u1 v2)
                                             (ring_mul r u2 v1))))
                 (ring_mul r (ring_mul r a c) (ring_mul r u2 v2)),
                ring_add r
                 (ring_sub r (ring_add r (ring_mul r u0 v1) (ring_mul r u1 v0))
                   (ring_mul r b (ring_add r (ring_mul r u1 v2)
                                             (ring_mul r u2 v1))))
                 (ring_mul r (ring_sub r (ring_mul r a b) c)
                             (ring_mul r u2 v2)),
                ring_add r
                 (ring_sub r
                   (ring_add r (ring_add r (ring_mul r u0 v2)
                                           (ring_mul r u1 v1))
                               (ring_mul r u2 v0))
                   (ring_mul r a (ring_add r (ring_mul r u1 v2)
                                             (ring_mul r u2 v1))))
                 (ring_mul r (ring_sub r (ring_pow r a 2) b)
                             (ring_mul r u2 v2))))`;;

let CUBIC_RING = prove
 (`!(r:A ring) a b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_carrier(cubic_ring r (a,b,c)) =
            ring_carrier r CROSS ring_carrier r CROSS ring_carrier r /\
            ring_0(cubic_ring r (a,b,c)) = (ring_0 r,ring_0 r,ring_0 r) /\
            ring_1(cubic_ring r (a,b,c)) = (ring_1 r,ring_0 r,ring_0 r) /\
            ring_neg(cubic_ring r (a,b,c)) =
              (\(u0,u1,u2). ring_neg r u0,ring_neg r u1,ring_neg r u2) /\
            ring_add(cubic_ring r (a,b,c)) =
              (\(u0,u1,u2) (v0,v1,v2).
                 ring_add r u0 v0,ring_add r u1 v1,ring_add r u2 v2) /\
            ring_mul(cubic_ring r (a,b,c)) =
              (\(u0,u1,u2) (v0,v1,v2).
                ring_add r
                 (ring_sub r (ring_mul r u0 v0)
                   (ring_mul r c (ring_add r (ring_mul r u1 v2)
                                             (ring_mul r u2 v1))))
                 (ring_mul r (ring_mul r a c) (ring_mul r u2 v2)),
                ring_add r
                 (ring_sub r (ring_add r (ring_mul r u0 v1) (ring_mul r u1 v0))
                   (ring_mul r b (ring_add r (ring_mul r u1 v2)
                                             (ring_mul r u2 v1))))
                 (ring_mul r (ring_sub r (ring_mul r a b) c)
                             (ring_mul r u2 v2)),
                ring_add r
                 (ring_sub r
                   (ring_add r (ring_add r (ring_mul r u0 v2)
                                           (ring_mul r u1 v1))
                               (ring_mul r u2 v0))
                   (ring_mul r a (ring_add r (ring_mul r u1 v2)
                                             (ring_mul r u2 v1))))
                 (ring_mul r (ring_sub r (ring_pow r a 2) b)
                             (ring_mul r u2 v2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl cubic_ring)))))
   (CONJUNCT2 ring_tybij)))) THEN
  REWRITE_TAC[GSYM cubic_ring] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC;
    DISCH_TAC THEN
    ASM_REWRITE_TAC[ring_carrier; ring_0; ring_1; ring_neg;
                    ring_add; ring_mul]]);;

let CUBIC_RING_CLAUSES = prove
 (`!(r:A ring) a b c.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> (!u0 u1 u2. (u0,u1,u2) IN ring_carrier(cubic_ring r (a,b,c)) <=>
                        u0 IN ring_carrier r /\ u1 IN ring_carrier r /\
                        u2 IN ring_carrier r) /\
            ring_0(cubic_ring r (a,b,c)) = (ring_0 r,ring_0 r,ring_0 r) /\
            ring_1(cubic_ring r (a,b,c)) = (ring_1 r,ring_0 r,ring_0 r) /\
            (!u0 u1 u2. ring_neg(cubic_ring r (a,b,c)) (u0,u1,u2) =
                        (ring_neg r u0,ring_neg r u1,ring_neg r u2)) /\
            (!u0 u1 u2 v0 v1 v2.
                ring_add(cubic_ring r (a,b,c)) (u0,u1,u2) (v0,v1,v2) =
                (ring_add r u0 v0,ring_add r u1 v1,ring_add r u2 v2)) /\
            (!u0 u1 u2 v0 v1 v2.
                ring_mul(cubic_ring r (a,b,c)) (u0,u1,u2) (v0,v1,v2) =
                (ring_add r
                  (ring_sub r (ring_mul r u0 v0)
                    (ring_mul r c (ring_add r (ring_mul r u1 v2)
                                              (ring_mul r u2 v1))))
                  (ring_mul r (ring_mul r a c) (ring_mul r u2 v2)),
                 ring_add r
                  (ring_sub r (ring_add r (ring_mul r u0 v1)
                                          (ring_mul r u1 v0))
                    (ring_mul r b (ring_add r (ring_mul r u1 v2)
                                              (ring_mul r u2 v1))))
                  (ring_mul r (ring_sub r (ring_mul r a b) c)
                              (ring_mul r u2 v2)),
                 ring_add r
                  (ring_sub r
                    (ring_add r (ring_add r (ring_mul r u0 v2)
                                            (ring_mul r u1 v1))
                                (ring_mul r u2 v0))
                    (ring_mul r a (ring_add r (ring_mul r u1 v2)
                                              (ring_mul r u2 v1))))
                  (ring_mul r (ring_sub r (ring_pow r a 2) b)
                              (ring_mul r u2 v2))))`,
  SIMP_TAC[CUBIC_RING; IN_CROSS]);;

(* ------------------------------------------------------------------------- *)
(* The 2-descent map and its values.                                         *)
(* ------------------------------------------------------------------------- *)

(* The 2-descent map on y^2 = x^3 + a x^2 + b x + c: O |-> 1 and             *)
(* (x,y) |-> x - theta.                                                      *)

let ec_descent2 = define
 `(ec_descent2 (f:A ring,a:A,b:A,c:A) NONE = (ring_1 f,ring_0 f,ring_0 f)) /\
  (ec_descent2 (f,a,b,c) (SOME(x:A,y:A)) =
        (x,ring_neg f (ring_1 f),ring_0 f))`;;

let EC_DESCENT2_NEG = prove
 (`!f a b c:A P.
        ec_descent2 (f,a,b,c) (ec_neg(f,ring_0 f,a,ring_0 f,b,c) P) =
        ec_descent2 (f,a,b,c) P`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg; ec_descent2]);;

let EC_DESCENT2_UNIT = prove
 (`!f a b c:A P.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        (!x. ~ec_curve(f,ring_0 f,a,ring_0 f,b,c) (SOME(x,ring_0 f))) /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,c) P
        ==> ring_unit (cubic_ring f (a,b,c)) (ec_descent2 (f,a,b,c) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ec_curve(f:A ring,ring_0 f,a,ring_0 f,b,c) P` THEN
  SPEC_TAC(`P:(A#A)option`,`P:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ec_descent2 (f:A ring,a,b,c) NONE = ring_1(cubic_ring f (a,b,c))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[ec_descent2; CUBIC_RING_CLAUSES];
      REWRITE_TAC[RING_UNIT_1]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  REWRITE_TAC[ec_curve; ec_descent2] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(y:A = ring_0 f)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_pow f y 2 = ring_0 f:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ABBREV_TAC `d = ring_inv f (ring_pow f y 2):A` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier f /\ ring_mul f d (ring_pow f y 2) =
                ring_1 f`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_INV; RING_POW; FIELD_MUL_LINV];
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th = `ring_inv f (ring_pow f y 2) = d:A`))] THEN
  ASM_SIMP_TAC[ring_unit; CUBIC_RING_CLAUSES; RING_0; RING_1; RING_NEG] THEN
  EXISTS_TAC
   `(ring_mul f d (ring_add f (ring_pow f x 2)
                              (ring_add f (ring_mul f a x) b)),
     ring_mul f d (ring_add f x a),d):A#A#A` THEN
  ASM_SIMP_TAC[CUBIC_RING_CLAUSES; RING_ADD; RING_MUL; RING_POW; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* If the line y = l x + n meets the curve in P, Q and -(P + Q), then        *)
(* f(t) - (l t + n)^2 = (t - x1)(t - x2)(t - x3), so the product of the      *)
(* x_i - theta is (n + l theta)^2. Once a4, a6 and y2 are solved for in      *)
(* terms of the slope l (EC_ADD_PARAM) this is a polynomial identity. If P   *)
(* or Q is O, or P + Q = O, the product is visibly a square (delta(O) = 1).  *)
(* ------------------------------------------------------------------------- *)

let EC_DESCENT2_ADD = prove
 (`!f a b c:A P Q.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,c) P /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,c) Q
        ==> ?z. z IN ring_carrier(cubic_ring f (a,b,c)) /\
                ring_mul (cubic_ring f (a,b,c))
                 (ring_mul (cubic_ring f (a,b,c))
                   (ec_descent2 (f,a,b,c)
                      (ec_add(f,ring_0 f,a,ring_0 f,b,c) P Q))
                   (ec_descent2 (f,a,b,c) P))
                 (ec_descent2 (f,a,b,c) Q) =
                ring_mul (cubic_ring f (a,b,c)) z z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`] CUBIC_RING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`ec_curve(f,ring_0 f,a,ring_0 f,b,c) (Q:(A#A)option)`;
    `ec_curve(f,ring_0 f,a,ring_0 f,b,c) (P:(A#A)option)`] THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`Q:(A#A)option`; `P:(A#A)option`] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; FORALL_AND_THM] THEN
  REWRITE_TAC[CONJUNCT1 ec_add; CONJUNCT1(CONJUNCT2 ec_add);
              CONJUNCT1 ec_curve; ec_descent2] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `(ring_1 f,ring_0 f,ring_0 f):A#A#A`;
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
    EXISTS_TAC `(x,ring_neg f (ring_1 f),ring_0 f):A#A#A`;
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
    EXISTS_TAC `(x,ring_neg f (ring_1 f),ring_0 f):A#A#A`;
    MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `(x1:A) IN ring_carrier f /\ (y1:A) IN ring_carrier f /\
      (x2:A) IN ring_carrier f /\ (y2:A) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ec_curve]; ALL_TAC] THEN
    ASM_CASES_TAC
     `x1 = x2 /\
      ring_add f y1
       (ring_add f y2 (ring_add f (ring_mul f (ring_0 f) x2) (ring_0 f))) =
      ring_0 (f:A ring)`
    THENL
     [MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                     `c:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
                    EC_ADD_EQ_NONE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
      REWRITE_TAC[ec_descent2] THEN
      EXISTS_TAC `(x2,ring_neg f (ring_1 f),ring_0 f):A#A#A`;
      MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                     `c:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
                    EC_ADD_PARAM) THEN
      ASM_REWRITE_TAC[RING_0] THEN
      DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 SUBST1_TAC
         (REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC)))) THEN
      REWRITE_TAC[ec_descent2] THEN
      EXISTS_TAC `(ring_sub f y1 (ring_mul f l x1),l,ring_0 f):A#A#A`]] THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN
  TRY RING_CARRIER_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Halving in the 2-descent: if x0 - theta is a square z^2 in the cubic      *)
(* algebra K = k[t]/(t^3 + a t^2 + b t + c) for a point P = (x0,y0) of y^2 = *)
(* x^3 + a x^2 + b x + c without points of order 2, then P = 2Q for a point  *)
(* Q over k (EC_DESCENT2_HALVE).                                             *)
(*                                                                           *)
(* Write z = (u0,u1,u2). The theta-coefficient -1 of z^2 forces u2 <> 0, and *)
(* with x1 = u1 / u2 - a the theta^2-coefficient of z (x1 - theta) vanishes, *)
(* so z (x1 - theta) = n + l theta (EC_DESCENT2_HALVE_LINE). Squaring, (x0 - *)
(* theta) (x1 - theta)^2 = (n + l theta)^2 in K, and comparing coefficients  *)
(* gives f(t) = (l t + n)^2 + (t - x0) (t - x1)^2 as polynomials             *)
(* (EC_DESCENT2_HALVE_COEFFS). So the line y = l t + n meets the curve at x0 *)
(* and is tangent to it at x1; with y0 = s (l x0 + n), s^2 = 1, the point Q  *)
(* = (x1,-s (l x1 + n)) has tangent slope -s l and 2Q = P                    *)
(* (EC_DESCENT2_HALVE_TANGENT, using EC_DESCENT2_HALVE_DOUBLE).              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Doubling on y^2 = x^3 + a x^2 + b x + c with a given tangent slope m.     *)
(* ------------------------------------------------------------------------- *)

let EC_DESCENT2_HALVE_DOUBLE = prove
 (`!f a b c x1 y1 m:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        m IN ring_carrier f /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,c) (SOME(x1,y1)) /\
        ~(ring_mul f (ring_of_num f 2) y1 = ring_0 f) /\
        ring_mul f m (ring_mul f (ring_of_num f 2) y1) =
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                   (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a x1))
                               b)
        ==> ec_add(f,ring_0 f,a,ring_0 f,b,c) (SOME(x1,y1)) (SOME(x1,y1)) =
            SOME(ring_sub f (ring_pow f m 2)
                   (ring_add f a (ring_mul f (ring_of_num f 2) x1)),
                 ring_neg f
                  (ring_add f
                    (ring_mul f m
                      (ring_sub f
                        (ring_sub f (ring_pow f m 2)
                          (ring_add f a (ring_mul f (ring_of_num f 2) x1)))
                        x1))
                    y1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`; `c:A`;
                 `x1:A`; `y1:A`; `x1:A`; `y1:A`] EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_curve] o
    check (fun th -> rand(concl th) = `SOME(x1:A,y1:A)`)) THEN
  STRIP_TAC THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MATCH_MP_TAC(TAUT `(q <=> p) ==> ~p ==> ~q`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN RING_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  SUBGOAL_THEN `k:A = m` SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_mul f (ring_of_num f 2) y1:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; RING_TAC];
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONJ_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* If f(t) = (l t + n)^2 + (t - x0) (t - x1)^2 and P = (x0,y0) is on the     *)
(* curve, then P = 2Q with Q = (x1,-s (l x1 + n)) where y0 = s (l x0 + n).   *)
(* ------------------------------------------------------------------------- *)

let EC_DESCENT2_HALVE_TANGENT = prove
 (`!f a b c x0 y0 x1 l n:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(ring_of_num f 2 = ring_0 f) /\
        (!x. ~ec_curve(f,ring_0 f,a,ring_0 f,b,c) (SOME(x,ring_0 f))) /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,c) (SOME(x0,y0)) /\
        x1 IN ring_carrier f /\ l IN ring_carrier f /\ n IN ring_carrier f /\
        a = ring_sub f (ring_pow f l 2)
                       (ring_add f x0 (ring_mul f (ring_of_num f 2) x1)) /\
        b = ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f l n))
              (ring_add f (ring_pow f x1 2)
                 (ring_mul f (ring_of_num f 2) (ring_mul f x0 x1))) /\
        c = ring_sub f (ring_pow f n 2) (ring_mul f x0 (ring_pow f x1 2))
        ==> ?Q. ec_curve(f,ring_0 f,a,ring_0 f,b,c) Q /\
                SOME(x0,y0) = ec_add(f,ring_0 f,a,ring_0 f,b,c) Q Q`,
  let lemma = INTEGRAL_DOMAIN_RULE
   `!y w:A. integral_domain f /\ y IN ring_carrier f /\ w IN ring_carrier f /\
            ring_pow f y 2 = ring_pow f w 2
            ==> y = w \/ y = ring_neg f w`
  and SUBST_RING_TAC =
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    RING_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_curve] o
    check (fun th -> rand(concl th) = `SOME(x0:A,y0:A)`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?s:A. s IN ring_carrier f /\ ring_pow f s 2 = ring_1 f /\
          y0 = ring_mul f s (ring_add f (ring_mul f l x0) n)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`y0:A`; `ring_add f (ring_mul f l x0) n:A`] lemma) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      CONJ_TAC THENL [RING_CARRIER_TAC; SUBST_RING_TAC];
      STRIP_TAC THENL
       [EXISTS_TAC `ring_1 f:A`; EXISTS_TAC `ring_neg f (ring_1 f):A`] THEN
      REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN SUBST_RING_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `y1 = ring_neg f (ring_mul f s (ring_add f (ring_mul f l x1) n)):A` THEN
  SUBGOAL_THEN `(y1:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "y1" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(f,ring_0 f,a,ring_0 f,b,c) (SOME(x1:A,y1))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_curve] THEN SUBST_RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(y1:A = ring_0 f)` ASSUME_TAC THENL
   [DISCH_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `SOME(x1:A,y1:A)` THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `x1:A`; `y1:A`;
                 `ring_neg f (ring_mul f s l):A`]
    EC_DESCENT2_HALVE_DOUBLE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [RING_CARRIER_TAC;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_OF_NUM];
      SUBST_RING_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONJ_TAC THEN SUBST_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The algebra: z^2 = x0 - theta gives z (x1 - theta) = n + l theta, and     *)
(* then f(t) = (l t + n)^2 + (t - x0) (t - x1)^2.                            *)
(* ------------------------------------------------------------------------- *)

let EC_DESCENT2_HALVE_LINE = prove
 (`!f a b c x0:A z.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        z IN ring_carrier(cubic_ring f (a,b,c)) /\
        ring_mul (cubic_ring f (a,b,c)) z z =
        (x0,ring_neg f (ring_1 f),ring_0 f)
        ==> ?x1 l n. x1 IN ring_carrier f /\ l IN ring_carrier f /\
                     n IN ring_carrier f /\
                     ring_mul (cubic_ring f (a,b,c)) z
                      (x1,ring_neg f (ring_1 f),ring_0 f) =
                     (n,l,ring_0 f)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:A ring`; `a:A`; `b:A`; `c:A`; `x0:A`;
                       `u0:A`; `u1:A`; `u2:A`] THEN
  REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 4 DISCH_TAC THEN
  ASM_SIMP_TAC[CUBIC_RING_CLAUSES; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(u2:A = ring_0 f)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> rand(concl th) = `x0:A`)) THEN
    SUBGOAL_THEN `ring_1 f:A = ring_0 f` MP_TAC THENL
     [RING_TAC; ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)))] THEN
  SUBGOAL_THEN `?i:A. i IN ring_carrier f /\ ring_mul f u2 i = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_inv f u2:A` THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    ALL_TAC] THEN
  EXISTS_TAC `ring_sub f (ring_mul f u1 i) a:A` THEN
  EXISTS_TAC `ring_sub f (ring_add f
     (ring_mul f u1 (ring_sub f (ring_mul f u1 i) a)) (ring_mul f b u2))
     u0:A` THEN
  EXISTS_TAC `ring_add f (ring_mul f u0 (ring_sub f (ring_mul f u1 i) a))
     (ring_mul f c u2):A` THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC);;

let EC_DESCENT2_HALVE_COEFFS = prove
 (`!r a b c x0 x1 l n:A z.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        x0 IN ring_carrier r /\ x1 IN ring_carrier r /\
        l IN ring_carrier r /\ n IN ring_carrier r /\
        z IN ring_carrier(cubic_ring r (a,b,c)) /\
        ring_mul (cubic_ring r (a,b,c)) z z =
        (x0,ring_neg r (ring_1 r),ring_0 r) /\
        ring_mul (cubic_ring r (a,b,c)) z (x1,ring_neg r (ring_1 r),ring_0 r) =
        (n,l,ring_0 r)
        ==> a = ring_sub r (ring_pow r l 2)
                           (ring_add r x0 (ring_mul r (ring_of_num r 2) x1)) /\
            b = ring_add r (ring_mul r (ring_of_num r 2) (ring_mul r l n))
                  (ring_add r (ring_pow r x1 2)
                    (ring_mul r (ring_of_num r 2) (ring_mul r x0 x1))) /\
            c = ring_sub r (ring_pow r n 2)
                           (ring_mul r x0 (ring_pow r x1 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`cubic_ring r (a,b,c):(A#A#A)ring`; `z:A#A#A`;
                 `(x1,ring_neg r (ring_1 r),ring_0 r):A#A#A`]
   (RING_RULE
     `!r z v:B. z IN ring_carrier r /\ v IN ring_carrier r
                ==> ring_mul r (ring_mul r z v) (ring_mul r z v) =
                    ring_mul r (ring_mul r z z) (ring_mul r v v)`)) THEN
  ASM_SIMP_TAC[CUBIC_RING_CLAUSES; RING_NEG; RING_1; RING_0; PAIR_EQ] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The halving theorem.                                                      *)
(* ------------------------------------------------------------------------- *)

let EC_DESCENT2_HALVE = prove
 (`!f a b c:A P z.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,a,ring_0 f,b,c) = ring_0 f) /\
        (!x. ~ec_curve(f,ring_0 f,a,ring_0 f,b,c) (SOME(x,ring_0 f))) /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,c) P /\
        z IN ring_carrier(cubic_ring f (a,b,c)) /\
        ec_descent2 (f,a,b,c) P = ring_mul (cubic_ring f (a,b,c)) z z
        ==> ?Q. ec_curve(f,ring_0 f,a,ring_0 f,b,c) Q /\
                P = ec_add(f,ring_0 f,a,ring_0 f,b,c) Q Q`,
  REPEAT GEN_TAC THEN SPEC_TAC(`P:(A#A)option`,`P:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `NONE:(A#A)option` THEN
    REWRITE_TAC[ec_curve; ec_add];
    MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN STRIP_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o REWRITE_RULE[ec_descent2] o
    check (is_eq o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve] o
    check (fun th -> rand(concl th) = `SOME(x0:A,y0:A)`)) THEN
  SUBGOAL_THEN `~(ring_of_num f 2:A = ring_0 f)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ec_disc(f,ring_0 f,a,ring_0 f,b,c) = ring_0 (f:A ring))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC EC_DISC_CHAR2_DEGENERATE THEN
    ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `x0:A`; `z:A#A#A`]
    EC_DESCENT2_HALVE_LINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `l:A`
   (X_CHOOSE_THEN `n:A` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `x0:A`; `x1:A`; `l:A`;
                 `n:A`; `z:A#A#A`] EC_DESCENT2_HALVE_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_DESCENT2_HALVE_TANGENT THEN
  MAP_EVERY EXISTS_TAC [`x1:A`; `l:A`; `n:A`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of the 2-descent map, and weak Mordell-Weil from the           *)
(* finiteness of its image.                                                  *)
(* ------------------------------------------------------------------------- *)

let RING_SQUARE_DIV = prove
 (`!K:B ring r q u v.
        r IN ring_carrier K /\ q IN ring_carrier K /\
        u IN ring_carrier K /\ v IN ring_carrier K /\
        ring_mul K (ring_mul K r q) q = ring_mul K u u /\
        ring_mul K q v = ring_1 K
        ==> ?y. y IN ring_carrier K /\ r = ring_mul K y y`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `ring_mul K u v:B` THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let RING_SQUARE_CLASS = prove
 (`!K:B ring r p q d z w u v1 v2.
        r IN ring_carrier K /\ p IN ring_carrier K /\ q IN ring_carrier K /\
        d IN ring_carrier K /\ z IN ring_carrier K /\ w IN ring_carrier K /\
        u IN ring_carrier K /\ v1 IN ring_carrier K /\ v2 IN ring_carrier K /\
        ring_mul K (ring_mul K r p) q = ring_mul K u u /\
        p = ring_mul K d (ring_mul K z z) /\
        q = ring_mul K d (ring_mul K w w) /\
        ring_mul K p v1 = ring_1 K /\ ring_mul K q v2 = ring_1 K
        ==> ?y. y IN ring_carrier K /\ r = ring_mul K y y`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `ring_mul K u (ring_mul K (ring_mul K d (ring_mul K z w))
                                       (ring_mul K v1 v2)):B` THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let EC_DESCENT2_SQUARE = prove
 (`!f a b c:A P.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,a,ring_0 f,b,c) = ring_0 f) /\
        (!x. ~ec_curve(f,ring_0 f,a,ring_0 f,b,c) (SOME(x,ring_0 f))) /\
        ec_curve(f,ring_0 f,a,ring_0 f,b,c) P
        ==> ((?z. z IN ring_carrier(cubic_ring f (a,b,c)) /\
                  ec_descent2 (f,a,b,c) P =
                  ring_mul (cubic_ring f (a,b,c)) z z) <=>
             (?Q. ec_curve(f,ring_0 f,a,ring_0 f,b,c) Q /\
                  P = ec_add(f,ring_0 f,a,ring_0 f,b,c) Q Q))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:A#A#A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC EC_DESCENT2_HALVE THEN EXISTS_TAC `z:A#A#A` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `Q:(A#A)option` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `Q:(A#A)option`;
                   `Q:(A#A)option`] EC_DESCENT2_ADD) THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `Q:(A#A)option`]
      EC_DESCENT2_UNIT) THEN
    ASM_REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `v:A#A#A` STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A#A#A` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC RING_SQUARE_DIV THEN
    MAP_EVERY EXISTS_TAC
     [`ec_descent2 (f,a,b,c) Q:A#A#A`; `u:A#A#A`; `v:A#A#A`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
    MATCH_MP_TAC EC_DESCENT2_UNIT THEN ASM_SIMP_TAC[EC_CURVE_ADD; RING_0]]);;

let EC_DESCENT2_WEAK = prove
 (`!f a b c:A D.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,a,ring_0 f,b,c) = ring_0 f) /\
        (!x. ~ec_curve(f,ring_0 f,a,ring_0 f,b,c) (SOME(x,ring_0 f))) /\
        FINITE D /\ D SUBSET ring_carrier(cubic_ring f (a,b,c)) /\
        (!P. ec_curve(f,ring_0 f,a,ring_0 f,b,c) P
             ==> ?d z. d IN D /\ z IN ring_carrier(cubic_ring f (a,b,c)) /\
                       ec_descent2 (f,a,b,c) P =
                       ring_mul (cubic_ring f (a,b,c)) d
                                (ring_mul (cubic_ring f (a,b,c)) z z))
        ==> ?s. FINITE s /\
                (!t. t IN s ==> ec_curve(f,ring_0 f,a,ring_0 f,b,c) t) /\
                (!P. ec_curve(f,ring_0 f,a,ring_0 f,b,c) P
                     ==> ?t Q. t IN s /\
                               ec_curve(f,ring_0 f,a,ring_0 f,b,c) Q /\
                               P = ec_add(f,ring_0 f,a,ring_0 f,b,c) t
                                    (group_pow
                                      (ec_group(f,ring_0 f,a,ring_0 f,b,c))
                                      Q 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `real2 = \d. ?t. ec_curve(f:A ring,ring_0 f,a,ring_0 f,b,c) t /\
                    ?w. w IN ring_carrier(cubic_ring f (a,b,c)) /\
                        ec_descent2 (f,a,b,c) t =
                        ring_mul (cubic_ring f (a,b,c)) d
                                 (ring_mul (cubic_ring f (a,b,c)) w w)` THEN
  ABBREV_TAC
   `g = \d. @t. ec_curve(f:A ring,ring_0 f,a,ring_0 f,b,c) t /\
                ?w. w IN ring_carrier(cubic_ring f (a,b,c)) /\
                    ec_descent2 (f,a,b,c) t =
                    ring_mul (cubic_ring f (a,b,c)) d
                             (ring_mul (cubic_ring f (a,b,c)) w w)` THEN
  SUBGOAL_THEN
   `!d. (real2:A#A#A->bool) d
        ==> ec_curve(f:A ring,ring_0 f,a,ring_0 f,b,c) (g d) /\
            ?w. w IN ring_carrier(cubic_ring f (a,b,c)) /\
                ec_descent2 (f,a,b,c) (g d) =
                ring_mul (cubic_ring f (a,b,c)) d
                         (ring_mul (cubic_ring f (a,b,c)) w w)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["g"; "real2"] THEN REWRITE_TAC[] THEN
    GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (g:A#A#A->(A#A)option) {d | d IN D /\ real2 d}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `D:A#A#A->bool` THEN ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `d:A#A#A` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `d:A#A#A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `g:A#A#A->(A#A)option`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:(A#A)option` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ec_descent2 (f:A ring,a,b,c) P`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A#A#A` (X_CHOOSE_THEN `z:A#A#A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(real2:A#A#A->bool) d` ASSUME_TAC THENL
   [EXPAND_TAC "real2" THEN REWRITE_TAC[] THEN
    EXISTS_TAC `P:(A#A)option` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `z:A#A#A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:A#A#A` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `g:A#A#A->(A#A)option`))
                               (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t = (g:A#A#A->(A#A)option) d` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:A#A#A` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `R = ec_add(f:A ring,ring_0 f,a,ring_0 f,b,c)
          (ec_neg(f,ring_0 f,a,ring_0 f,b,c) t) P` THEN
  SUBGOAL_THEN `ec_curve(f:A ring,ring_0 f,a,ring_0 f,b,c) R` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[EC_CURVE_ADD; EC_CURVE_NEG; RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `R:(A#A)option`]
    EC_DESCENT2_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`;
                   `ec_neg(f:A ring,ring_0 f,a,ring_0 f,b,c) t`;
                   `P:(A#A)option`]
      EC_DESCENT2_ADD) THEN
    ASM_SIMP_TAC[EC_CURVE_NEG; RING_0; EC_DESCENT2_NEG] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A#A#A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `t:(A#A)option`]
      EC_DESCENT2_UNIT) THEN
    MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `P:(A#A)option`]
      EC_DESCENT2_UNIT) THEN
    ASM_REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `v1:A#A#A` STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `v2:A#A#A` STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC RING_SQUARE_CLASS THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul (cubic_ring f (a,b,c)) d
         (ring_mul (cubic_ring f (a,b,c)) w w):A#A#A`;
      `ring_mul (cubic_ring f (a,b,c)) d
         (ring_mul (cubic_ring f (a,b,c)) z z):A#A#A`;
      `d:A#A#A`; `w:A#A#A`; `z:A#A#A`; `u:A#A#A`; `v2:A#A#A`;
      `v1:A#A#A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
      MATCH_MP_TAC EC_DESCENT2_UNIT THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `(D:A#A#A->bool) SUBSET ring_carrier(cubic_ring f (a,b,c))` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `Q:(A#A)option` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`t:(A#A)option`; `Q:(A#A)option`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `d:A#A#A` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                   `c:A`] EC_GROUP) THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                   `c:A`] EC_GROUP_NONSINGULAR) THEN
    ASM_REWRITE_TAC[ec_nonsingular; RING_0] THEN
    ABBREV_TAC `G = ec_group(f:A ring,ring_0 f,a,ring_0 f,b,c)` THEN
    DISCH_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(t:(A#A)option) IN group_carrier G /\ P IN group_carrier G /\
      Q IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_2] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `R = ec_add(f:A ring,ring_0 f,a,ring_0 f,b,c) Q Q`)) THEN
    EXPAND_TAC "R" THEN
    MP_TAC(ISPECL [`G:((A#A)option)group`; `t:(A#A)option`; `P:(A#A)option`]
     (GROUP_RULE
       `!G x y:A. group_mul G x (group_mul G (group_inv G x) y) = y`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

let MORDELL_WEIL_DESCENT2 = prove
 (`!a b c D.
        rational a /\ rational b /\ rational c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        (!x. ~ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,&0))) /\
        FINITE D /\ D SUBSET ring_carrier(cubic_ring rational_field (a,b,c)) /\
        (!P. ec_curve(rational_field,&0,a,&0,b,c) P
             ==> ?d z. d IN D /\
                       z IN ring_carrier(cubic_ring rational_field (a,b,c)) /\
                       ec_descent2 (rational_field,a,b,c) P =
                       ring_mul (cubic_ring rational_field (a,b,c)) d
                        (ring_mul (cubic_ring rational_field (a,b,c)) z z))
        ==> finitely_generated_group(ec_group(rational_field,&0,a,&0,b,c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `a:real`; `b:real`; `c:real`;
                 `D:real#real#real->bool`] EC_DESCENT2_WEAK) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(real#real)option->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC EC_CANHEIGHT_MORDELL_WEIL THEN
  MAP_EVERY EXISTS_TAC [`2`; `s:(real#real)option->bool`] THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; LE_REFL]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_descent2_iface;;
type_invention_error := ellport_descent2_tie;;
