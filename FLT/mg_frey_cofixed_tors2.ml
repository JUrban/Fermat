(* ========================================================================= *)
(* The points of order 2 of an integral Weierstrass model with rational      *)
(* 2-torsion: the triple of the roots of the 2-division cubic.               *)
(*                                                                           *)
(* For an integral model (B1,...,B6) over a field k of characteristic 0 a    *)
(* point (x,y) has order 2 exactly when 2y + a1 x + a3 = 0                   *)
(* (EC_TORS2_POINT_EQ), and then X = 4x is a root of the monic cubic         *)
(*   X^3 + b2 X^2 + 8 b4 X + 16 b6                                           *)
(* with integer coefficients (EC_TORS2_DIVISION_CUBIC, EC_TORS2_INT_CUBIC).  *)
(* If the three points of order 2 have 4x = n1, n2, n3 in Z, then            *)
(*   b2 = -(n1 + n2 + n3), 8 b4 = n1 n2 + n1 n3 + n2 n3, 16 b6 = -n1 n2 n3   *)
(* (EC_TORS2_INT_TRIPLE), and so                                             *)
(*   2 c4 = (n2 - n3)^2 + (n3 - n1)^2 + (n1 - n2)^2,                         *)
(*   256 Delta = ((n2 - n3) (n3 - n1) (n1 - n2))^2                           *)
(* (EC_INT_C4_DISC_OF_ROOTS, EC_TORS2_INT_TRIPLE_INVARIANTS).                *)
(*                                                                           *)
(* Over an algebraically closed field k of characteristic 0 that is Galois   *)
(* over its prime field, the integers n_i exist as soon as the x-coordinates *)
(* of the three points are fixed by the Galois group                         *)
(* (EC_TORS2_RATIONAL_TRIPLE): a fixed element lies in the prime field       *)
(* (FIXED_FIELD_GALOIS_GROUP), and an element of the prime field that is a   *)
(* root of a monic cubic with integer coefficients is an integer             *)
(* (PRIME_SUBFIELD_INTEGRAL_MONIC_CUBIC, by the rational root argument       *)
(* INT_RATIONAL_ROOT_MONIC_CUBIC).                                           *)
(*                                                                           *)
(* Section 1: integers: rational roots and the three roots of a monic        *)
(* cubic. Section 2: the points of order 2 and the 2-division cubic over a   *)
(* ring. Section 3: integral models and the triple. Section 4: rationality.  *)
(*                                                                           *)
(* Numeral priorities: real, then num, pinned after the needs lines as the   *)
(* files of Elliptic/ do; every integer term carries its type. The           *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/eczero.ml";;
needs "Elliptic/freypkg.ml";;

let mg_frey_cofixed_tors2_saved_interface = !the_interface;;
let mg_frey_cofixed_tors2_saved_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Section 1. A rational root a/b of a monic cubic with integer              *)
(* coefficients is an integer: b divides a.                                  *)
(* ------------------------------------------------------------------------- *)

let INT_RATIONAL_ROOT_MONIC_CUBIC = prove
 (`!a b p q r:int.
        ~(b = &0) /\
        a pow 3 + p * a pow 2 * b + q * a * b pow 2 + r * b pow 3 = &0
        ==> b divides a`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `a':int` (X_CHOOSE_THEN `b':int` MP_TAC)
   (SPECL [`a:int`; `b:int`] INT_GCD_COPRIME_EXISTS) THEN
  SPEC_TAC(`gcd(a:int,b)`,`d:int`) THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `coprime((a':int) pow 3,b')` MP_TAC THENL
   [ASM_REWRITE_TAC[INT_COPRIME_LPOW]; POP_ASSUM(K ALL_TAC)] THEN
  REWRITE_TAC[INT_ENTIRE; DE_MORGAN_THM] THEN
  DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?c:int. (a':int) pow 3 = b' * c`
   (CHOOSE_THEN SUBST_ALL_TAC)
  THENL
   [EXISTS_TAC `--(p * a' pow 2 + q * a' * b' + r * b' pow 2):int` THEN
    UNDISCH_TAC `~(d:int = &0)` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  UNDISCH_TAC `coprime(b' * c:int,b')` THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Three distinct integer roots of a monic cubic give its coefficients.      *)
(* ------------------------------------------------------------------------- *)

let INT_MONIC_CUBIC_THREE_ROOTS = prove
 (`!p q r n1 n2 n3:int.
        ~(n1 = n2) /\ ~(n1 = n3) /\ ~(n2 = n3) /\
        n1 pow 3 + p * n1 pow 2 + q * n1 + r = &0 /\
        n2 pow 3 + p * n2 pow 2 + q * n2 + r = &0 /\
        n3 pow 3 + p * n3 pow 2 + q * n3 + r = &0
        ==> p = --(n1 + n2 + n3) /\
            q = n1 * n2 + n1 * n3 + n2 * n3 /\
            r = --(n1 * n2 * n3)`,
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* For an integral model whose 2-division cubic X^3 + b2 X^2 + 8 b4 X +      *)
(* 16 b6 has the roots n1, n2, n3: c4 and the discriminant by the            *)
(* differences of the roots.                                                 *)
(* ------------------------------------------------------------------------- *)

let EC_INT_C4_DISC_OF_ROOTS = prove
 (`!B1 B2 B3 B4 B6 n1 n2 n3:int.
        ec_b2(integer_ring,B1,B2,B3,B4,B6) = --(n1 + n2 + n3) /\
        &8 * ec_b4(integer_ring,B1,B2,B3,B4,B6) =
        n1 * n2 + n1 * n3 + n2 * n3 /\
        &16 * ec_b6(integer_ring,B1,B2,B3,B4,B6) = --(n1 * n2 * n3)
        ==> &2 * ec_c4(integer_ring,B1,B2,B3,B4,B6) =
            (n2 - n3) pow 2 + (n3 - n1) pow 2 + (n1 - n2) pow 2 /\
            &256 * ec_disc(integer_ring,B1,B2,B3,B4,B6) =
            ((n2 - n3) * (n3 - n1) * (n1 - n2)) pow 2`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                 `B6:int`] EC_B_RELATION) THEN
  REWRITE_TAC[ec_c4; ec_disc; ring_sub; INTEGER_RING; INTEGER_RING_OF_NUM;
              INTEGER_RING_POW; IN_UNIV] THEN
  SPEC_TAC(`ec_b8(integer_ring,B1:int,B2,B3,B4,B6)`,`b8:int`) THEN
  SPEC_TAC(`ec_b6(integer_ring,B1:int,B2,B3,B4,B6)`,`b6:int`) THEN
  SPEC_TAC(`ec_b4(integer_ring,B1:int,B2,B3,B4,B6)`,`b4:int`) THEN
  SPEC_TAC(`ec_b2(integer_ring,B1:int,B2,B3,B4,B6)`,`b2:int`) THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* Section 2. The points of order 2 of a Weierstrass                         *)
(* curve over a field: 2y + a1 x + a3 = 0 (the converse of FPC_TORS2_POINT). *)
(* ------------------------------------------------------------------------- *)

let EC_TORS_SOME_IN_CARRIER = prove
 (`!f a1 a2 a3 a4 a6 n x y:A.
        SOME(x,y) IN ec_tors(f,a1,a2,a3,a4,a6) n
        ==> x IN ring_carrier f /\ y IN ring_carrier f`,
  REWRITE_TAC[ec_tors; IN_ELIM_THM; ec_curve] THEN SIMP_TAC[]);;

let EC_TORS_IMP_CURVE = prove
 (`!f a1 a2 a3 a4 a6 n p:(A#A)option.
        p IN ec_tors(f,a1,a2,a3,a4,a6) n ==> ec_curve(f,a1,a2,a3,a4,a6) p`,
  SIMP_TAC[ec_tors; IN_ELIM_THM]);;

let EC_TORS2_POINT_EQ = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> (SOME(x,y) IN ec_tors(f,a1,a2,a3,a4,a6) 2 <=>
             ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
             ring_add f (ring_mul f (ring_of_num f 2) y)
                        (ring_add f (ring_mul f a1 x) a3) = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ec_tors; IN_ELIM_THM; FPC_EC_GROUP_POW_2] THEN
  REWRITE_TAC[EC_ADD_EQ_NONE] THEN
  ASM_CASES_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x:A,y))` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 ec_curve]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ZCC_PURE_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The 2-division cubic: for a point (x,y) of the curve with                 *)
(* 2y + a1 x + a3 = 0, X = 4x is a root of X^3 + b2 X^2 + 8 b4 X + 16 b6     *)
(* (over any commutative ring).                                              *)
(* ------------------------------------------------------------------------- *)

let EC_TORS2_DIVISION_CUBIC = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ring_add f (ring_mul f (ring_of_num f 2) y)
                   (ring_add f (ring_mul f a1 x) a3) = ring_0 f
        ==> ring_add f (ring_pow f (ring_mul f (ring_of_num f 4) x) 3)
             (ring_add f
               (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6))
                           (ring_pow f (ring_mul f (ring_of_num f 4) x) 2))
               (ring_add f
                 (ring_mul f
                   (ring_mul f (ring_of_num f 8) (ec_b4(f,a1,a2,a3,a4,a6)))
                   (ring_mul f (ring_of_num f 4) x))
                 (ring_mul f (ring_of_num f 16)
                             (ec_b6(f,a1,a2,a3,a4,a6))))) =
            ring_0 f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve; ec_b2; ec_b4; ec_b6] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Section 3. Integral models over a field k of characteristic 0: the        *)
(* images of b2, b4, b6 (ZCC_INT_INVARIANTS has b2 and c4), the 2-division   *)
(* cubic as an equation of integers, and the triple of its roots.            *)
(* ------------------------------------------------------------------------- *)

let EC_B_INVARIANTS_OF_INT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6.
        ec_b2(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) =
        ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)) /\
        ec_b4(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) =
        ring_of_int k (ec_b4(integer_ring,A1,A2,A3,A4,A6)) /\
        ec_b6(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) =
        ring_of_int k (ec_b6(integer_ring,A1,A2,A3,A4,A6))`,
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; INTEGER_RING; INTEGER_RING_OF_NUM;
              INTEGER_RING_POW; RING_OF_INT_ADD; RING_OF_INT_MUL;
              RING_OF_INT_POW; RING_OF_INT_OF_NUM]);;

let EC_TORS2_INT_CUBIC = prove
 (`!(k:A ring) B1 B2 B3 B4 B6 x y n.
        field k /\ ring_char k = 0 /\
        SOME(x,y) IN
        ec_tors(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                ring_of_int k B4,ring_of_int k B6) 2 /\
        ring_of_int k n = ring_mul k (ring_of_num k 4) x
        ==> n pow 3 + ec_b2(integer_ring,B1,B2,B3,B4,B6) * n pow 2 +
            (&8 * ec_b4(integer_ring,B1,B2,B3,B4,B6)) * n +
            &16 * ec_b6(integer_ring,B1,B2,B3,B4,B6) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k B1:A`; `ring_of_int k B2:A`;
    `ring_of_int k B3:A`; `ring_of_int k B4:A`; `ring_of_int k B6:A`;
    `x:A`; `y:A`] EC_TORS2_POINT_EQ) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k B1:A`; `ring_of_int k B2:A`;
    `ring_of_int k B3:A`; `ring_of_int k B4:A`; `ring_of_int k B6:A`;
    `x:A`; `y:A`] EC_TORS2_DIVISION_CUBIC) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  UNDISCH_THEN `ring_of_int (k:A ring) n = ring_mul k (ring_of_num k 4) x`
   (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[EC_B_INVARIANTS_OF_INT; GSYM RING_OF_INT_OF_NUM;
              RING_OF_INT_CLAUSES] THEN
  ASM_SIMP_TAC[RING_OF_INT_EQ_CHAR_0] THEN INT_ARITH_TAC);;

(* Distinct x-coordinates have distinct 4x.                                  *)

let EC_TORS2_ROOT_INJ = prove
 (`!(k:A ring) x1 x2 n1 n2.
        field k /\ ring_char k = 0 /\
        x1 IN ring_carrier k /\ x2 IN ring_carrier k /\ ~(x1 = x2) /\
        ring_of_int k n1 = ring_mul k (ring_of_num k 4) x1 /\
        ring_of_int k n2 = ring_mul k (ring_of_num k 4) x2
        ==> ~(n1 = n2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `~(x1:A = x2)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC ZCC_CANCEL_NUM_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `4`] THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The triple: three points of order 2 with distinct x and 4x = n1, n2, n3   *)
(* in Z: the 2-division cubic is (X - n1)(X - n2)(X - n3).                   *)
(* ------------------------------------------------------------------------- *)

let EC_TORS2_INT_TRIPLE = prove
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
        ==> ec_b2(integer_ring,B1,B2,B3,B4,B6) = --(n1 + n2 + n3) /\
            &8 * ec_b4(integer_ring,B1,B2,B3,B4,B6) =
            n1 * n2 + n1 * n3 + n2 * n3 /\
            &16 * ec_b6(integer_ring,B1,B2,B3,B4,B6) = --(n1 * n2 * n3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier k /\ x2 IN ring_carrier k /\ x3 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_TORS_SOME_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC INT_MONIC_CUBIC_THREE_ROOTS THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EC_TORS2_ROOT_INJ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `x1:A`; `x2:A`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EC_TORS2_ROOT_INJ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `x1:A`; `x3:A`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EC_TORS2_ROOT_INJ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `x2:A`; `x3:A`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EC_TORS2_INT_CUBIC THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `x1:A`; `y1:A`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EC_TORS2_INT_CUBIC THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `x2:A`; `y2:A`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EC_TORS2_INT_CUBIC THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `x3:A`; `y3:A`] THEN
    ASM_REWRITE_TAC[]]);;

let EC_TORS2_INT_TRIPLE_INVARIANTS = prove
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
        ==> &2 * ec_c4(integer_ring,B1,B2,B3,B4,B6) =
            (n2 - n3) pow 2 + (n3 - n1) pow 2 + (n1 - n2) pow 2 /\
            &256 * ec_disc(integer_ring,B1,B2,B3,B4,B6) =
            ((n2 - n3) * (n3 - n1) * (n1 - n2)) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_INT_C4_DISC_OF_ROOTS THEN
  MATCH_MP_TAC EC_TORS2_INT_TRIPLE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Section 4. Rationality. An element z = a/b of the prime field of a field  *)
(* of characteristic 0 that is a root of a monic cubic with integer          *)
(* coefficients is an integer (clear the denominator and use                 *)
(* INT_RATIONAL_ROOT_MONIC_CUBIC).                                           *)
(* ------------------------------------------------------------------------- *)

let RING_CUBIC_CLEAR_DENOMINATOR = prove
 (`!r (z:A) a b p q s.
        z IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        p IN ring_carrier r /\ q IN ring_carrier r /\ s IN ring_carrier r /\
        ring_mul r z b = a /\
        ring_add r (ring_pow r z 3)
         (ring_add r (ring_mul r p (ring_pow r z 2))
           (ring_add r (ring_mul r q z) s)) = ring_0 r
        ==> ring_add r (ring_pow r a 3)
             (ring_add r (ring_mul r p (ring_mul r (ring_pow r a 2) b))
               (ring_add r (ring_mul r q (ring_mul r a (ring_pow r b 2)))
                           (ring_mul r s (ring_pow r b 3)))) = ring_0 r`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let PRIME_SUBFIELD_INTEGRAL_MONIC_CUBIC = prove
 (`!(k:A ring) z p q r.
        field k /\ ring_char k = 0 /\
        z IN ring_carrier(subfield_generated k {}) /\
        ring_add k (ring_pow k z 3)
         (ring_add k (ring_mul k (ring_of_int k p) (ring_pow k z 2))
           (ring_add k (ring_mul k (ring_of_int k q) z) (ring_of_int k r))) =
        ring_0 k
        ==> ?n. z = ring_of_int k n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(z:A) IN ring_carrier(subfield_generated k {})` THEN
  ASM_SIMP_TAC[PRIME_SUBFIELD_CHAR_0] THEN
  REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    SUBGOAL_THEN
     `(z:A) IN ring_carrier k /\
      ring_mul k z (ring_of_int k b) = ring_of_int k a`
    STRIP_ASSUME_TAC THENL [SUBST1_TAC th; ALL_TAC])) THENL
   [SUBGOAL_THEN `~(ring_of_int k b:A = ring_0 k)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0]; ALL_TAC] THEN
    CONJ_TAC THENL
     [SIMP_TAC[RING_DIV; RING_OF_INT];
      REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_OF_INT; RING_INV;
                   FIELD_MUL_LINV; RING_MUL_RID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `z:A`; `ring_of_int k a:A`; `ring_of_int k b:A`;
    `ring_of_int k p:A`; `ring_of_int k q:A`; `ring_of_int k r:A`]
   RING_CUBIC_CLEAR_DENOMINATOR) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  REWRITE_TAC[RING_OF_INT_CLAUSES] THEN
  ASM_SIMP_TAC[RING_OF_INT_EQ_CHAR_0] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `p:int`; `q:int`; `r:int`]
    INT_RATIONAL_ROOT_MONIC_CUBIC) THEN
  ASM_REWRITE_TAC[int_divides] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:int` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_int k b:A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_INT;
               RING_OF_INT_EQ_0_CHAR_0] THEN
  REWRITE_TAC[GSYM RING_OF_INT_MUL] THEN AP_TERM_TAC THEN
  MATCH_ACCEPT_TAC INT_MUL_SYM);;

(* An element fixed by the Galois group over the prime field lies in the     *)
(* prime field (FIXED_FIELD_GALOIS_GROUP).                                   *)

let GALOIS_FIXED_IN_PRIME_SUBFIELD = prove
 (`!(k:A ring) x.
        galois_extension(subfield_generated k {},k) I /\
        x IN ring_carrier k /\
        (!f. f IN group_carrier(galois_group(subfield_generated k {},k) I)
             ==> f x = x)
        ==> x IN ring_carrier(subfield_generated k {})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`]
    FIXED_FIELD_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[IN_FIXED_FIELD]);;

(* A point of order 2 of an integral model whose x lies in the prime field   *)
(* has 4x in Z.                                                              *)

let EC_TORS2_RATIONAL_ROOT = prove
 (`!(k:A ring) B1 B2 B3 B4 B6 x y.
        field k /\ ring_char k = 0 /\
        SOME(x,y) IN
        ec_tors(k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
                ring_of_int k B4,ring_of_int k B6) 2 /\
        x IN ring_carrier(subfield_generated k {})
        ==> ?n. ring_of_int k n = ring_mul k (ring_of_num k 4) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k B1:A`; `ring_of_int k B2:A`;
    `ring_of_int k B3:A`; `ring_of_int k B4:A`; `ring_of_int k B6:A`;
    `x:A`; `y:A`] EC_TORS2_POINT_EQ) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k B1:A`; `ring_of_int k B2:A`;
    `ring_of_int k B3:A`; `ring_of_int k B4:A`; `ring_of_int k B6:A`;
    `x:A`; `y:A`] EC_TORS2_DIVISION_CUBIC) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  REWRITE_TAC[EC_B_INVARIANTS_OF_INT; GSYM RING_OF_INT_OF_NUM;
              GSYM RING_OF_INT_MUL] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_mul k (ring_of_int k (&4)) x:A`;
    `ec_b2(integer_ring,B1:int,B2,B3,B4,B6)`;
    `&8 * ec_b4(integer_ring,B1:int,B2,B3,B4,B6)`;
    `&16 * ec_b6(integer_ring,B1:int,B2,B3,B4,B6)`]
   PRIME_SUBFIELD_INTEGRAL_MONIC_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC IN_SUBFIELD_MUL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `&4:int`]
      RING_OF_INT) THEN
    REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED];
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The triple of a model with rational 2-torsion: 4x of the three points of  *)
(* order 2 are integers n1, n2, n3; 2 c4 is the sum of the squares of their  *)
(* differences and 256 Delta the square of the product of the differences.   *)
(* ------------------------------------------------------------------------- *)

let EC_TORS2_RATIONAL_TRIPLE = prove
 (`!(k:A ring) B1 B2 B3 B4 B6 x1 y1 x2 y2 x3 y3.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0) /\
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
        (!f. f IN group_carrier(galois_group(subfield_generated k {},k) I)
             ==> f x1 = x1 /\ f x2 = x2 /\ f x3 = x3)
        ==> ?n1 n2 n3.
              ring_of_int k n1 = ring_mul k (ring_of_num k 4) x1 /\
              ring_of_int k n2 = ring_mul k (ring_of_num k 4) x2 /\
              ring_of_int k n3 = ring_mul k (ring_of_num k 4) x3 /\
              &2 * ec_c4(integer_ring,B1,B2,B3,B4,B6) =
              (n2 - n3) pow 2 + (n3 - n1) pow 2 + (n1 - n2) pow 2 /\
              &256 * ec_disc(integer_ring,B1,B2,B3,B4,B6) =
              ((n2 - n3) * (n3 - n1) * (n1 - n2)) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier k /\ x2 IN ring_carrier k /\ x3 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_TORS_SOME_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x1:A) IN ring_carrier(subfield_generated k {}) /\
    x2 IN ring_carrier(subfield_generated k {}) /\
    x3 IN ring_carrier(subfield_generated k {})`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC GALOIS_FIXED_IN_PRIME_SUBFIELD THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
    `x1:A`; `y1:A`] EC_TORS2_RATIONAL_ROOT) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
    `x2:A`; `y2:A`] EC_TORS2_RATIONAL_ROOT) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`; `B6:int`;
    `x3:A`; `y3:A`] EC_TORS2_RATIONAL_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n3:int`) THEN
  DISCH_THEN(X_CHOOSE_TAC `n2:int`) THEN
  DISCH_THEN(X_CHOOSE_TAC `n1:int`) THEN
  MAP_EVERY EXISTS_TAC [`n1:int`; `n2:int`; `n3:int`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EC_TORS2_INT_TRIPLE_INVARIANTS THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_frey_cofixed_tors2_saved_interface;;
type_invention_error := mg_frey_cofixed_tors2_saved_tie;;
