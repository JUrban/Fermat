(* ========================================================================= *)
(* The points of order 2 of an integral Weierstrass model at a prime of      *)
(* multiplicative reduction: which of them lies in the zero component.       *)
(*                                                                           *)
(* Let (B1,...,B6) be an integral model over Q-bar (an algebraically closed  *)
(* field k of characteristic 0, Galois over its prime field) whose three     *)
(* points of order 2 have 4x = n1, n2, n3 in Z, let l be a prime with        *)
(* l | Delta and l not dividing c4 (l = 2 included), and (v,m) a place of    *)
(* k over l. Then the point with root n1 is in the zero component at (v,m)   *)
(* exactly when l divides n2 - n3: the two other roots meet modulo l         *)
(* (EC_TORS2_ZERO_COMPONENT_LABEL).                                          *)
(*                                                                           *)
(* The proof is a direct computation with the two partial derivatives        *)
(*   F_y = 2y + a1 x + a3,   F_x = a1 y - (3x^2 + 2 a2 x + a4)               *)
(* of the Weierstrass equation:                                              *)
(*                                                                           *)
(* Section 1: a v-integral point (x,y) of an integral model is in the zero   *)
(* component iff F_x and F_y are not both in m                               *)
(* (EC_ZERO_COMPONENT_INTEGRAL); a point with x in v has y in v              *)
(* (EC_CURVE_INTEGRAL_Y). So a point of order 2 (F_y = 0) is outside the     *)
(* zero component iff x is in v and F_x is in m (EC_ZERO_COMPONENT_TORS2).   *)
(*                                                                           *)
(* Section 2: at the point with root n1,                                     *)
(*   16 F_x = (n3 - n1)(n1 - n2),   Delta = (n2 - n3)^2 F_x^2                *)
(* (EC_TORS2_FX_OF_TRIPLE, EC_TORS2_DISC_SPLIT). So for an integral point    *)
(* F_x is in m as soon as l does not divide n2 - n3.                         *)
(*                                                                           *)
(* Section 3: integers. For l odd, l cannot divide n2 - n3 and               *)
(* (n3 - n1)(n1 - n2) together, since 2 c4 is the sum of the squares of      *)
(* the three differences (LABEL_ODD_LEMMA). For l = 2, c4 odd makes          *)
(* b2 = -(n1 + n2 + n3) odd: n2 - n3 is even iff n1 is odd                   *)
(* (LABEL_TWO_PARITY), and an even n1 is divisible by 4 (LABEL_TWO_FOUR),    *)
(* so the point with an odd root is not integral and the two others are.     *)
(*                                                                           *)
(* Section 4: the place: x is in v iff l is odd or 4 | n1; the theorem.      *)
(*                                                                           *)
(* Numeral priorities: real, then num, pinned after the needs line as the    *)
(* files of Elliptic/ do; every integer term carries its type. The           *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

needs "FLT/mg_frey_cofixed_tors2.ml";;

let mg_frey_cofixed_label_saved_interface = !the_interface;;
let mg_frey_cofixed_label_saved_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Section 1. A ring homomorphism carries the two partial derivatives of     *)
(* the Weierstrass equation to those of the image curve                      *)
(* (in the shape in which ec_points has them).                               *)
(* ------------------------------------------------------------------------- *)

let EC_PARTIALS_HOMOMORPHISM = prove
 (`!r r' (h:A->B) a1 a2 a3 a4 x y.
        ring_homomorphism(r,r') h /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r
        ==> h(ring_add r (ring_mul r (ring_of_num r 2) y)
                         (ring_add r (ring_mul r a1 x) a3)) =
            ring_add r' (ring_mul r' (ring_of_num r' 2) (h y))
                        (ring_add r' (ring_mul r' (h a1) (h x)) (h a3)) /\
            h(ring_mul r a1 y) = ring_mul r' (h a1) (h y) /\
            h(ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x 2))
               (ring_add r (ring_mul r (ring_of_num r 2) (ring_mul r a2 x))
                           a4)) =
            ring_add r' (ring_mul r' (ring_of_num r' 3) (ring_pow r' (h x) 2))
             (ring_add r' (ring_mul r' (ring_of_num r' 2)
                                       (ring_mul r' (h a2) (h x)))
                          (h a4))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

(* ------------------------------------------------------------------------- *)
(* The zero component of an integral point: (x,y) on an integral model with  *)
(* x, y in v is in E_0 iff F_y and F_x are not both in m (the residue map    *)
(* is a ring homomorphism with kernel m: ZCC_RES_FACTS).                     *)
(* ------------------------------------------------------------------------- *)

let EC_ZERO_COMPONENT_INTEGRAL = prove
 (`!(k:A ring) v m A1 A2 A3 A4 A6 x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ y IN v /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x,y))
        ==> (ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y)) <=>
             ~(ring_add k (ring_mul k (ring_of_num k 2) y)
                 (ring_add k (ring_mul k (ring_of_int k A1) x)
                             (ring_of_int k A3)) IN m /\
               ring_sub k (ring_mul k (ring_of_int k A1) y)
                 (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                   (ring_add k (ring_mul k (ring_of_num k 2)
                                  (ring_mul k (ring_of_int k A2) x))
                               (ring_of_int k A4))) IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN v /\ ring_of_int k A2 IN v /\
    ring_of_int k A3 IN v /\ ring_of_int k A4 IN v /\
    ring_of_int (k:A ring) A6 IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONJUNCT2 ec_curve]) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rint") (CONJUNCTS_THEN2 (LABEL_TAC "rcar")
     (CONJUNCTS_THEN2 (LABEL_TAC "rzero") (LABEL_TAC "req")))))) THEN
  ABBREV_TAC `kq = quotient_ring (subring_generated k v) (m:A->bool)` THEN
  ABBREV_TAC `rho = ring_coset (subring_generated k v) (m:A->bool)` THEN
  ASM_REWRITE_TAC[ZCC_ZERO_COMPONENT_SOME; ec_points] THEN
  SUBGOAL_THEN
   `ec_curve(kq,ring_of_int kq A1,ring_of_int kq A2,ring_of_int kq A3,
             ring_of_int kq A4,ring_of_int kq A6)
            (SOME((rho:A->A->bool) x,rho y))`
  (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(ISPECL
     [`subring_generated (k:A ring) v`; `kq:(A->bool)ring`;
      `rho:A->A->bool`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
      `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`;
      `SOME(x:A,y:A)`] EC_CURVE_MAP) THEN
    ASM_REWRITE_TAC[ec_map] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[ec_curve; CONJUNCT2 SUBRING_GENERATED;
                RING_POW_SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (k:A ring) v`; `kq:(A->bool)ring`; `rho:A->A->bool`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `x:A`; `y:A`] EC_PARTIALS_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
                  RING_POW_SUBRING_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1")
   (CONJUNCTS_THEN2 (LABEL_TAC "e2") (LABEL_TAC "e3"))) THEN
  AP_TERM_TAC THEN BINOP_TAC THENL
   [USE_THEN "e1" (SUBST1_TAC o SYM) THEN
    USE_THEN "rzero" MATCH_MP_TAC THEN ZCC_VIN_TAC;
    USE_THEN "e2" (SUBST1_TAC o SYM) THEN
    USE_THEN "e3" (SUBST1_TAC o SYM) THEN
    USE_THEN "req" MATCH_MP_TAC THEN CONJ_TAC THEN ZCC_VIN_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A point of an integral model with x in v has y in v (y is a root of a     *)
(* monic quadratic over v: ZCC_VAL_MONIC).                                   *)
(* ------------------------------------------------------------------------- *)

let EC_CURVE_INTEGRAL_Y = prove
 (`!(k:A ring) v m A1 A2 A3 A4 A6 x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x,y)) /\
        x IN v
        ==> y IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN v /\ ring_of_int k A2 IN v /\
    ring_of_int k A3 IN v /\ ring_of_int k A4 IN v /\
    ring_of_int (k:A ring) A6 IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONJUNCT2 ec_curve]) THEN
  STRIP_TAC THEN
  MATCH_MP_TAC ZCC_VAL_MONIC THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `m:A->bool`;
    `ring_add k (ring_mul k (ring_of_int k A1) x) (ring_of_int k A3):A`;
    `ring_neg k
      (ring_add k (ring_pow k x 3)
        (ring_add k (ring_mul k (ring_of_int k A2) (ring_pow k x 2))
          (ring_add k (ring_mul k (ring_of_int k A4) x)
                      (ring_of_int k A6)))):A`] THEN
  ASM_REWRITE_TAC[] THEN ZCC_SIDE_TAC THEN
  UNDISCH_TAC
   `ring_add k (ring_pow k y 2)
     (ring_add k (ring_mul k (ring_of_int k A1) (ring_mul k x y))
                 (ring_mul k (ring_of_int k A3) y)) =
    ring_add k (ring_pow k x 3)
     (ring_add k (ring_mul k (ring_of_int k A2) (ring_pow k x 2))
       (ring_add k (ring_mul k (ring_of_int k A4) x)
                   (ring_of_int k A6))):A` THEN
  ZCC_PURE_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A point of order 2 (F_y = 0) is outside the zero component iff it is      *)
(* integral and F_x is in m.                                                 *)
(* ------------------------------------------------------------------------- *)

let EC_ZERO_COMPONENT_TORS2 = prove
 (`!(k:A ring) v m A1 A2 A3 A4 A6 x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        SOME(x,y) IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) 2
        ==> (ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y)) <=>
             ~(x IN v /\
               ring_sub k (ring_mul k (ring_of_int k A1) y)
                 (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                   (ring_add k (ring_mul k (ring_of_num k 2)
                                  (ring_mul k (ring_of_int k A2) x))
                               (ring_of_int k A4))) IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
    `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`;
    `x:A`; `y:A`] EC_TORS2_POINT_EQ) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(x:A) IN v` THEN
  ASM_REWRITE_TAC[ZCC_ZERO_COMPONENT_SOME] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`; `A2:int`; `A3:int`;
    `A4:int`; `A6:int`; `x:A`; `y:A`] EC_CURVE_INTEGRAL_Y) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`; `A2:int`; `A3:int`;
    `A4:int`; `A6:int`; `x:A`; `y:A`] EC_ZERO_COMPONENT_INTEGRAL) THEN
  ASM_REWRITE_TAC[ZCC_ZERO_COMPONENT_SOME]);;

(* ------------------------------------------------------------------------- *)
(* Section 2. F_x at a point of order 2. Over any commutative ring, with     *)
(* X = 4x:  16 F_x = -(3 X^2 + 2 b2 X + 8 b4), the derivative of the         *)
(* 2-division cubic at X up to sign.                                         *)
(* ------------------------------------------------------------------------- *)

let EC_TORS2_FX_RING = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_add f (ring_mul f (ring_of_num f 2) y)
                   (ring_add f (ring_mul f a1 x) a3) = ring_0 f
        ==> ring_mul f (ring_of_num f 16)
             (ring_sub f (ring_mul f a1 y)
               (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                 (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x))
                             a4))) =
            ring_neg f
             (ring_add f
               (ring_mul f (ring_of_num f 3)
                 (ring_pow f (ring_mul f (ring_of_num f 4) x) 2))
               (ring_add f
                 (ring_mul f
                   (ring_mul f (ring_of_num f 2) (ec_b2(f,a1,a2,a3,a4,a6)))
                   (ring_mul f (ring_of_num f 4) x))
                 (ring_mul f (ring_of_num f 8) (ec_b4(f,a1,a2,a3,a4,a6)))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_b2; ec_b4] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC);;

(* For the triple of an integral model: 16 F_x = (n3 - n1)(n1 - n2) at the   *)
(* point with root n1.                                                       *)

let EC_TORS2_FX_OF_TRIPLE = prove
 (`!(k:A ring) B1 B2 B3 B4 B6 x1 y1 x2 y2 x3 y3 n1 n2 n3.
        field k /\ ring_char k = 0 /\
        SOME(x1,y1) IN
        ec_tors(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                ring_of_int k B4,ring_of_int k B6) 2 /\
        SOME(x2,y2) IN
        ec_tors(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                ring_of_int k B4,ring_of_int k B6) 2 /\
        SOME(x3,y3) IN
        ec_tors(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                ring_of_int k B4,ring_of_int k B6) 2 /\
        ~(x1 = x2) /\ ~(x1 = x3) /\ ~(x2 = x3) /\
        ring_of_int k n1 = ring_mul k (ring_of_num k 4) x1 /\
        ring_of_int k n2 = ring_mul k (ring_of_num k 4) x2 /\
        ring_of_int k n3 = ring_mul k (ring_of_num k 4) x3
        ==> ring_mul k (ring_of_num k 16)
             (ring_sub k (ring_mul k (ring_of_int k B1) y1)
               (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x1 2))
                 (ring_add k (ring_mul k (ring_of_num k 2)
                                (ring_mul k (ring_of_int k B2) x1))
                             (ring_of_int k B4)))) =
            ring_of_int k ((n3 - n1) * (n1 - n2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
    `x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`;
    `n1:int`; `n2:int`; `n3:int`] EC_TORS2_INT_TRIPLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k B1:A`; `ring_of_int k B2:A`;
    `ring_of_int k B3:A`; `ring_of_int k B4:A`; `ring_of_int k B6:A`;
    `x1:A`; `y1:A`] EC_TORS2_POINT_EQ) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONJUNCT2 ec_curve]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(n3 - n1) * (n1 - n2):int =
    --(&3 * n1 pow 2 +
       (&2 * ec_b2(integer_ring,B1,B2,B3,B4,B6)) * n1 +
       &8 * ec_b4(integer_ring,B1,B2,B3,B4,B6))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING; ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INT_NEG; RING_OF_INT_ADD; RING_OF_INT_MUL;
              RING_OF_INT_POW; RING_OF_INT_OF_NUM;
              GSYM EC_B_INVARIANTS_OF_INT] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EC_TORS2_FX_RING THEN ASM_REWRITE_TAC[RING_OF_INT]);;

(* Hence Delta = (n2 - n3)^2 F_x^2 (from 256 Delta = the square of the       *)
(* product of the three differences); w stands for F_x.                      *)

let EC_TORS2_DISC_SPLIT = prove
 (`!(k:A ring) dsc n1 n2 n3 w.
        field k /\ ring_char k = 0 /\ w IN ring_carrier k /\
        ring_mul k (ring_of_num k 16) w =
        ring_of_int k ((n3 - n1) * (n1 - n2)) /\
        &256 * dsc = ((n2 - n3) * (n3 - n1) * (n1 - n2)) pow 2
        ==> ring_of_int k dsc =
            ring_mul k (ring_pow k (ring_of_int k (n2 - n3)) 2)
                       (ring_pow k w 2)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ZCC_CANCEL_NUM_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `256`] THEN
  ASM_SIMP_TAC[ARITH_EQ; RING_OF_INT; RING_MUL; RING_POW] THEN
  TRANS_TAC EQ_TRANS `ring_of_int (k:A ring) (&256 * dsc)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_OF_NUM]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && type_of(rand(concl th)) = `:int`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && type_of(rand(concl th)) = `:A`)) THEN
  REWRITE_TAC[RING_OF_INT_POW; RING_OF_INT_MUL] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t] RING_OF_INT))
   [`n2 - n3:int`; `n3 - n1:int`; `n1 - n2:int`] THEN
  SPEC_TAC(`ring_of_int (k:A ring) (n2 - n3)`,`d1:A`) THEN
  SPEC_TAC(`ring_of_int (k:A ring) (n3 - n1)`,`d2:A`) THEN
  SPEC_TAC(`ring_of_int (k:A ring) (n1 - n2)`,`d3:A`) THEN
  REPEAT GEN_TAC THEN REPLICATE_TAC 3 DISCH_TAC THEN
  ZCC_PURE_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Section 3. Integers. An odd prime p cannot divide n2 - n3 and             *)
(* (n3 - n1)(n1 - n2) together when it does not divide c, 2c being the sum   *)
(* of the squares of the three differences.                                  *)
(* ------------------------------------------------------------------------- *)

let LABEL_SQ_LEMMA = prove
 (`!p n1 n2 n3:int.
        p divides (n2 - n3) /\ (p divides (n3 - n1) \/ p divides (n1 - n2))
        ==> p divides (n2 - n3) pow 2 + (n3 - n1) pow 2 + (n1 - n2) pow 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC DISJ_CASES_TAC) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

let LABEL_ODD_LEMMA = prove
 (`!p c n1 n2 n3:int.
        int_prime p /\ ~(p divides &2) /\ ~(p divides c) /\
        &2 * c = (n2 - n3) pow 2 + (n3 - n1) pow 2 + (n1 - n2) pow 2 /\
        p divides (n2 - n3) /\ p divides (n3 - n1) * (n1 - n2)
        ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:int) divides &2 * c` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    MATCH_MP_TAC LABEL_SQ_LEMMA THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_PRIME_DIVPROD THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[INT_PRIME_DIVPROD_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The prime 2. A square divisible by 16 is the square of a multiple of 4.   *)
(* With b2 = -(n1 + n2 + n3) and c4 = b2^2 - 24 b4 odd: n2 - n3 is even iff  *)
(* n1 is odd; and with 8 b4 = n1 n2 + n1 n3 + n2 n3, 16 b6 = -n1 n2 n3 an    *)
(* even n1 beside an odd n2 - n3 is divisible by 4 (n1^2 (n2 + n3) =         *)
(* 8 n1 b4 + 16 b6 and n2 + n3 is odd).                                      *)
(* ------------------------------------------------------------------------- *)

let INT_16_DIVIDES_SQUARE = prove
 (`!n:int. &16 divides n pow 2 ==> &4 divides n`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&2:int) divides n` MP_TAC THENL
   [MP_TAC(SPECL [`n:int`; `2`] INT_2_DIVIDES_POW) THEN
    REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `e:int`) THEN EXISTS_TAC `&8 * e:int` THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `(&2:int) divides u` MP_TAC THENL
   [MP_TAC(SPECL [`u:int`; `2`] INT_2_DIVIDES_POW) THEN
    REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_TAC `e:int`) THEN EXISTS_TAC `&2 * e:int` THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int` SUBST1_TAC) THEN
  EXISTS_TAC `w:int` THEN INT_ARITH_TAC);;

let LABEL_2_DIVIDES_24 = prove
 (`(&2:int) divides &24`,
  REWRITE_TAC[int_divides] THEN EXISTS_TAC `&12:int` THEN
  CONV_TAC INT_REDUCE_CONV);;

let LABEL_TWO_PARITY = prove
 (`!b2 b4 n1 n2 n3:int.
        ~(&2 divides (b2 pow 2 - &24 * b4)) /\ b2 = --(n1 + n2 + n3)
        ==> (&2 divides (n2 - n3) <=> ~(&2 divides n1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  REWRITE_TAC[INT_2_DIVIDES_SUB; INT_2_DIVIDES_ADD; INT_2_DIVIDES_POW;
              INT_2_DIVIDES_MUL; INT_DIVIDES_RNEG; ARITH_EQ;
              LABEL_2_DIVIDES_24] THEN
  CONV_TAC TAUT);;

let LABEL_TWO_FOUR = prove
 (`!b4 b6 n1 n2 n3:int.
        &2 divides n1 /\ ~(&2 divides (n2 - n3)) /\
        &8 * b4 = n1 * n2 + n1 * n3 + n2 * n3 /\
        &16 * b6 = --(n1 * n2 * n3)
        ==> &4 divides n1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_16_DIVIDES_SQUARE THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!d a b:int. d divides a * b /\ coprime(d,b) ==> d divides a`) THEN
  EXISTS_TAC `n2 + n3:int` THEN CONJ_TAC THENL
   [UNDISCH_TAC `&16 * b6 = --(n1 * n2 * n3):int` THEN
    UNDISCH_TAC `&8 * b4 = n1 * n2 + n1 * n3 + n2 * n3:int` THEN
    UNDISCH_TAC `(&2:int) divides n1` THEN
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:int` SUBST1_TAC) THEN
    DISCH_TAC THEN DISCH_TAC THEN EXISTS_TAC `u * b4 + b6:int` THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&2:int,n2 + n3)` MP_TAC THENL
   [SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME_2] THEN
    UNDISCH_TAC `~((&2:int) divides (n2 - n3))` THEN
    REWRITE_TAC[INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&2:int`; `n2 + n3:int`; `4`] INT_COPRIME_LPOW) THEN
  REWRITE_TAC[ARITH_EQ] THEN CONV_TAC INT_REDUCE_CONV THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Section 4. The place. At a place (v,m) over the prime l, an x with        *)
(* 4x = n in Z is in v when l is odd (4 is a unit of v) or 4 | n; over 2 an  *)
(* x in v has n even. A square in m has its root in m.                       *)
(* ------------------------------------------------------------------------- *)

let VALUATION_QUARTER_INTEGRAL = prove
 (`!(k:A ring) v m l x n.
        field k /\ ring_char k = 0 /\ prime l /\
        valuation_lies_over k (v,m) l /\
        x IN ring_carrier k /\
        ring_of_int k n = ring_mul k (ring_of_num k 4) x /\
        (~(l = 2) \/ &4 divides n)
        ==> x IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "lies"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MATCH_MP_TAC ZCC_VAL_DIV THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A->bool`; `ring_of_num k 4:A`] THEN
    ASM_SIMP_TAC[IN_SUBRING_NUM] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM num_divides] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`2`; `l:num`; `2`] PRIME_DIVEXP) THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && type_of(rand(concl th)) = `:A`)) THEN
      ASM_SIMP_TAC[IN_SUBRING_INT]];
    FIRST_X_ASSUM(X_CHOOSE_THEN `s:int` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [int_divides]) THEN
    SUBGOAL_THEN `x = ring_of_int k s:A` SUBST1_TAC THENL
     [MATCH_MP_TAC ZCC_CANCEL_NUM_EQ THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `4`] THEN
      ASM_REWRITE_TAC[ARITH_EQ; RING_OF_INT] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && type_of(rand(concl th)) = `:A`)) THEN
      REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_OF_NUM];
      ASM_SIMP_TAC[IN_SUBRING_INT]]]);;

let VALUATION_QUARTER_EVEN = prove
 (`!(k:A ring) v m x n.
        valuation_lies_over k (v,m) 2 /\ x IN v /\
        ring_of_int k n = ring_mul k (ring_of_num k 4) x
        ==> &2 divides n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `2`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "lies"))) THEN
  USE_THEN "lies" (fun th -> REWRITE_TAC[GSYM th]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && type_of(rand(concl th)) = `:A`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
  REWRITE_TAC[int_divides] THEN EXISTS_TAC `&2:int` THEN
  CONV_TAC INT_REDUCE_CONV);;

let VALUATION_SQUARE_IN_MAXIMAL_IDEAL = prove
 (`!(k:A ring) v m z.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        z IN v /\ ring_pow k z 2 IN m
        ==> z IN m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `z:A`; `z:A`]
    ZCC_VAL_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul k z z = ring_pow k z 2:A`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_POW_2 THEN ASM SET_TAC[]);;

(* c4 = b2^2 - 24 b4 for an integral model.                                  *)

let EC_INT_C4_B = prove
 (`!B1 B2 B3 B4 B6.
        ec_c4(integer_ring,B1,B2,B3,B4,B6) =
        ec_b2(integer_ring,B1,B2,B3,B4,B6) pow 2 -
        &24 * ec_b4(integer_ring,B1,B2,B3,B4,B6)`,
  REWRITE_TAC[ec_c4; INTEGER_RING_SUB; INTEGER_RING; INTEGER_RING_OF_NUM;
              INTEGER_RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The labelling: at a prime l of multiplicative reduction (l = 2 included)  *)
(* the point of order 2 with root n1 is in the zero component iff l divides  *)
(* n2 - n3.                                                                  *)
(* ------------------------------------------------------------------------- *)

let EC_TORS2_ZERO_COMPONENT_LABEL = prove
 (`!(k:A ring) B1 B2 B3 B4 B6 l v m x1 y1 x2 y2 x3 y3 n1 n2 n3.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0) /\
        prime l /\ (&l:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) /\
        ~((&l:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6)) /\
        valuation_lies_over k (v,m) l /\
        SOME(x1,y1) IN
        ec_tors (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                 ring_of_int k B4,ring_of_int k B6) 2 /\
        SOME(x2,y2) IN
        ec_tors (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                 ring_of_int k B4,ring_of_int k B6) 2 /\
        SOME(x3,y3) IN
        ec_tors (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                 ring_of_int k B4,ring_of_int k B6) 2 /\
        ~(x1 = x2) /\ ~(x1 = x3) /\ ~(x2 = x3) /\
        ring_of_int k n1 = ring_mul k (ring_of_num k 4) x1 /\
        ring_of_int k n2 = ring_mul k (ring_of_num k 4) x2 /\
        ring_of_int k n3 = ring_mul k (ring_of_num k 4) x3
        ==> (ec_zero_component k (v,m) (B1,B2,B3,B4,B6) (SOME(x1,y1)) <=>
             (&l:int) divides (n2 - n3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "lies"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k B1:A`; `ring_of_int k B2:A`;
    `ring_of_int k B3:A`; `ring_of_int k B4:A`; `ring_of_int k B6:A`;
    `2`; `x1:A`; `y1:A`] EC_TORS_SOME_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `w:A =
    ring_sub k (ring_mul k (ring_of_int k B1) y1)
     (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x1 2))
       (ring_add k (ring_mul k (ring_of_num k 2)
                      (ring_mul k (ring_of_int k B2) x1))
                   (ring_of_int k B4)))` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(x1:A) IN v ==> (w:A) IN v` (LABEL_TAC "wv") THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(y1:A) IN v` ASSUME_TAC THENL
     [MATCH_MP_TAC EC_CURVE_INTEGRAL_Y THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `m:A->bool`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
        `B6:int`; `x1:A`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_TORS_IMP_CURVE THEN
      EXISTS_TAC `2` THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "w" THEN ZCC_VIN_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
    `x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`;
    `n1:int`; `n2:int`; `n3:int`] EC_TORS2_INT_TRIPLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
    `x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`;
    `n1:int`; `n2:int`; `n3:int`] EC_TORS2_INT_TRIPLE_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
    `x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`;
    `n1:int`; `n2:int`; `n3:int`] EC_TORS2_FX_OF_TRIPLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "e16") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`; `B1:int`; `B2:int`; `B3:int`;
    `B4:int`; `B6:int`; `x1:A`; `y1:A`] EC_ZERO_COMPONENT_TORS2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(x1:A) IN v ==> (&l:int) divides (n2 - n3) \/ (w:A) IN m`
  (LABEL_TAC "Q") THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(w:A) IN v` ASSUME_TAC THENL
     [USE_THEN "wv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ec_disc(integer_ring,B1:int,B2,B3,B4,B6)`;
      `n1:int`; `n2:int`; `n3:int`; `w:A`] EC_TORS2_DISC_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun ds ->
      SUBGOAL_THEN
       `ring_mul k (ring_pow k (ring_of_int k (n2 - n3)) 2)
                   (ring_pow k w 2) IN (m:A->bool)`
      ASSUME_TAC THENL
       [SUBST1_TAC(SYM ds) THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->bool`; `m:A->bool`;
      `ring_pow k (ring_of_int k (n2 - n3)) 2:A`; `ring_pow k w 2:A`]
     ZCC_VAL_PRIME) THEN
    ASM_SIMP_TAC[IN_SUBRING_POW; IN_SUBRING_INT] THEN
    MATCH_MP_TAC MONO_OR THEN CONJ_TAC THEN DISCH_TAC THENL
     [USE_THEN "lies" (fun th -> REWRITE_TAC[GSYM th]) THEN
      MATCH_MP_TAC VALUATION_SQUARE_IN_MAXIMAL_IDEAL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`] THEN
      ASM_SIMP_TAC[IN_SUBRING_INT];
      MATCH_MP_TAC VALUATION_SQUARE_IN_MAXIMAL_IDEAL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `l = 2` THENL
   [UNDISCH_THEN `l = 2` SUBST_ALL_TAC THEN
    MP_TAC(SPECL
     [`ec_b2(integer_ring,B1:int,B2,B3,B4,B6)`;
      `ec_b4(integer_ring,B1:int,B2,B3,B4,B6)`;
      `n1:int`; `n2:int`; `n3:int`] LABEL_TWO_PARITY) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[GSYM EC_INT_C4_B] THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      DISCH_TAC] THEN
    ASM_CASES_TAC `(&2:int) divides n1` THENL
     [MP_TAC(SPECL
       [`ec_b4(integer_ring,B1:int,B2,B3,B4,B6)`;
        `ec_b6(integer_ring,B1:int,B2,B3,B4,B6)`;
        `n1:int`; `n2:int`; `n3:int`] LABEL_TWO_FOUR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x1:A) IN v` ASSUME_TAC THENL
       [MATCH_MP_TAC VALUATION_QUARTER_INTEGRAL THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A->bool`; `2`; `n1:int`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "Q" MP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~((x1:A) IN v)` ASSUME_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(ISPECL
         [`k:A ring`; `v:A->bool`; `m:A->bool`; `x1:A`; `n1:int`]
         VALUATION_QUARTER_EVEN) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    SUBGOAL_THEN `(x1:A) IN v` ASSUME_TAC THENL
     [MATCH_MP_TAC VALUATION_QUARTER_INTEGRAL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A->bool`; `l:num`; `n1:int`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "Q" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(w:A) IN m` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `~((&l:int) divides &2)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM num_divides] THEN
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&l:int) divides (n3 - n1) * (n1 - n2)` ASSUME_TAC THENL
     [USE_THEN "lies" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "e16" (SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
        ZCC_VAL_IDEAL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
      ASM_SIMP_TAC[IN_SUBRING_NUM];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`&l:int`; `ec_c4(integer_ring,B1:int,B2,B3,B4,B6)`;
      `n1:int`; `n2:int`; `n3:int`] LABEL_ODD_LEMMA) THEN
    ASM_REWRITE_TAC[INT_PRIME]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_frey_cofixed_label_saved_interface;;
type_invention_error := mg_frey_cofixed_label_saved_tie;;
