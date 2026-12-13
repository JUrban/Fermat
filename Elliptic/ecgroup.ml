(* ========================================================================= *)
(* General Weierstrass curves over an arbitrary field and their group law.   *)
(*                                                                           *)
(*        y^2 + a1 * x * y + a3 * y = x^3 + a2 * x^2 + a4 * x + a6           *)
(*                                                                           *)
(* The points are represented as in EC/weierstrass.ml using the option type  *)
(* with NONE as the point at infinity. The group is that of the nonsingular  *)
(* points, in any characteristic and without any discriminant assumption;    *)
(* for nonsingular curves (discriminant nonzero) these are all the points.   *)
(* Associativity is proved by mapping points P = (x,y) to the class of the   *)
(* ideal <X - x,Y - y> of the coordinate ring, following the method of       *)
(* Angdinata and Xu ("An elementary formal proof of the group law on         *)
(* Weierstrass elliptic curves in any characteristic", ITP 2023).            *)
(* Formulas follow Silverman, "The Arithmetic of Elliptic Curves", III.1-2.  *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Library/ringtheory.ml";;
needs "Elliptic/algebra.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecgroup_iface = !the_interface;;
let ellport_ecgroup_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Points on the curve, nonsingular points, negation and addition.           *)
(* ------------------------------------------------------------------------- *)

let ec_curve = define
 `(ec_curve(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) NONE <=> T) /\
  (ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) <=>
        x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_add f (ring_pow f y 2)
          (ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y)) =
        ring_add f (ring_pow f x 3)
          (ring_add f (ring_mul f a2 (ring_pow f x 2))
                      (ring_add f (ring_mul f a4 x) a6)))`;;

let ec_points = define
 `(ec_points(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) NONE <=> T) /\
  (ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y)) <=>
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~(ring_add f (ring_mul f (ring_of_num f 2) y)
                     (ring_add f (ring_mul f a1 x) a3) = ring_0 f /\
          ring_mul f a1 y =
          ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                     (ring_add f (ring_mul f (ring_of_num f 2)
                                             (ring_mul f a2 x)) a4)))`;;

let ec_neg = define
 `(ec_neg(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) NONE = NONE) /\
  (ec_neg(f,a1,a2,a3,a4,a6) (SOME(x:A,y)) =
        SOME(x,ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) a3))))`;;

let ec_add = define
 `(!q. ec_add(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) NONE q = q) /\
  (!p. ec_add(f,a1,a2,a3,a4,a6) p NONE = p) /\
  (!x1 y1 x2 y2.
     ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
       if x1 = x2 /\
          ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
          ring_0 f
       then NONE
       else let l = if x1 = x2
                    then ring_div f
                          (ring_sub f
                            (ring_add f
                              (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                              (ring_add f (ring_mul f (ring_of_num f 2)
                                                      (ring_mul f a2 x1))
                                          a4))
                            (ring_mul f a1 y1))
                          (ring_add f (ring_mul f (ring_of_num f 2) y1)
                                      (ring_add f (ring_mul f a1 x1) a3))
                    else ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1) in
            let x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                                (ring_add f a2 (ring_add f x1 x2)) in
            let y3 = ring_sub f
                      (ring_neg f (ring_add f (ring_mul f (ring_add f l a1) x3)
                                              (ring_sub f y1
                                                 (ring_mul f l x1))))
                      a3 in
            SOME(x3,y3))`;;

(* ------------------------------------------------------------------------- *)
(* The standard quantities b2, b4, b6, b8, c4, c6, discriminant and j.       *)
(* ------------------------------------------------------------------------- *)

let ec_b2 = define
 `ec_b2(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        ring_add f (ring_pow f a1 2) (ring_mul f (ring_of_num f 4) a2)`;;

let ec_b4 = define
 `ec_b4(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        ring_add f (ring_mul f (ring_of_num f 2) a4) (ring_mul f a1 a3)`;;

let ec_b6 = define
 `ec_b6(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        ring_add f (ring_pow f a3 2) (ring_mul f (ring_of_num f 4) a6)`;;

let ec_b8 = define
 `ec_b8(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        ring_sub f
         (ring_add f (ring_mul f (ring_pow f a1 2) a6)
           (ring_add f (ring_mul f (ring_of_num f 4) (ring_mul f a2 a6))
             (ring_sub f (ring_mul f a2 (ring_pow f a3 2))
                         (ring_mul f a1 (ring_mul f a3 a4)))))
         (ring_pow f a4 2)`;;

let ec_c4 = define
 `ec_c4(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        ring_sub f (ring_pow f (ec_b2(f,a1,a2,a3,a4,a6)) 2)
                   (ring_mul f (ring_of_num f 24) (ec_b4(f,a1,a2,a3,a4,a6)))`;;

let ec_c6 = define
 `ec_c6(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        ring_sub f
         (ring_sub f
           (ring_mul f (ring_of_num f 36)
              (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ec_b4(f,a1,a2,a3,a4,a6))))
           (ring_pow f (ec_b2(f,a1,a2,a3,a4,a6)) 3))
         (ring_mul f (ring_of_num f 216) (ec_b6(f,a1,a2,a3,a4,a6)))`;;

let ec_disc = define
 `ec_disc(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        ring_sub f
         (ring_mul f (ring_of_num f 9)
           (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6))
             (ring_mul f (ec_b4(f,a1,a2,a3,a4,a6))
                         (ec_b6(f,a1,a2,a3,a4,a6)))))
         (ring_add f
           (ring_mul f (ring_pow f (ec_b2(f,a1,a2,a3,a4,a6)) 2)
                       (ec_b8(f,a1,a2,a3,a4,a6)))
           (ring_add f
             (ring_mul f (ring_of_num f 8)
                         (ring_pow f (ec_b4(f,a1,a2,a3,a4,a6)) 3))
             (ring_mul f (ring_of_num f 27)
                         (ring_pow f (ec_b6(f,a1,a2,a3,a4,a6)) 2))))`;;

let ec_jinv = define
 `ec_jinv(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        ring_div f (ring_pow f (ec_c4(f,a1,a2,a3,a4,a6)) 3)
                   (ec_disc(f,a1,a2,a3,a4,a6))`;;

let ec_nonsingular = define
 `ec_nonsingular(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) <=>
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)`;;

let ec_group = define
 `ec_group(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        group(ec_points(f,a1,a2,a3,a4,a6),NONE,
              ec_neg(f,a1,a2,a3,a4,a6),ec_add(f,a1,a2,a3,a4,a6))`;;

let EC_B_RELATION = prove
 (`!f a1 a2 a3 a4 a6:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_mul f (ring_of_num f 4) (ec_b8(f,a1,a2,a3,a4,a6)) =
            ring_sub f (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6))
                                   (ec_b6(f,a1,a2,a3,a4,a6)))
                       (ring_pow f (ec_b4(f,a1,a2,a3,a4,a6)) 2)`,
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

let EC_C_RELATION = prove
 (`!f a1 a2 a3 a4 a6:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_mul f (ring_of_num f 1728) (ec_disc(f,a1,a2,a3,a4,a6)) =
            ring_sub f (ring_pow f (ec_c4(f,a1,a2,a3,a4,a6)) 3)
                       (ring_pow f (ec_c6(f,a1,a2,a3,a4,a6)) 2)`,
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8; ec_c4; ec_c6; ec_disc] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Basic properties of negation and addition.                                *)
(* ------------------------------------------------------------------------- *)

let EC_POINTS_IMP_CURVE = prove
 (`!f a1 a2 a3 a4 a6 p:(A#A)option.
        ec_points(f,a1,a2,a3,a4,a6) p ==> ec_curve(f,a1,a2,a3,a4,a6) p`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_points; ec_curve] THEN
  SIMP_TAC[]);;

let EC_CURVE_NEG = prove
 (`!f a1 a2 a3 a4 a6 p:(A#A)option.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_curve(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve; ec_neg] THEN
  REPEAT STRIP_TAC THEN TRY RING_CARRIER_TAC THEN
  POP_ASSUM MP_TAC THEN RING_TAC);;

let EC_NEG_NEG = prove
 (`!f a1 a2 a3 a4 a6 p:(A#A)option.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_neg(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) = p`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve; ec_neg] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN REPEAT STRIP_TAC THEN RING_TAC);;

let EC_ADD_NEG = prove
 (`!f a1 a2 a3 a4 a6 p:(A#A)option.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_add(f,a1,a2,a3,a4,a6) p (ec_neg(f,a1,a2,a3,a4,a6) p) = NONE`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve; ec_neg;
              ec_add] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  RING_TAC);;

let EC_ADD_LNEG = prove
 (`!f a1 a2 a3 a4 a6 p:(A#A)option.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_add(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p) p = NONE`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve; ec_neg;
              ec_add] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  RING_TAC);;

let EC_ADD_EQ_NONE = prove
 (`!f a1 a2 a3 a4 a6 x1 y1 x2 y2:A.
        ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) = NONE <=>
        x1 = x2 /\
        ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
        ring_0 f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_add] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[option_DISTINCT]);;

let EC_ADD_NEG_EQ_NONE = prove
 (`!f a1 a2 a3 a4 a6 p q:(A#A)option.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q
        ==> (ec_add(f,a1,a2,a3,a4,a6) p (ec_neg(f,a1,a2,a3,a4,a6) q) = NONE <=>
             p = q)`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_curve; ec_neg;
              EC_ADD_EQ_NONE; option_DISTINCT; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[ec_add; option_DISTINCT] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `p1:A = p1'` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(p1:A) = p1'` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  RING_TAC);;

let EC_POINTS_NEG = prove
 (`!f a1 a2 a3 a4 a6 p:(A#A)option.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_points(f,a1,a2,a3,a4,a6) p
        ==> ec_points(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] EC_CURVE_NEG) THEN
  ASM_SIMP_TAC[EC_POINTS_IMP_CURVE] THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_points; ec_neg] THEN
  REWRITE_TAC[ec_curve] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN RING_TAC);;

let EC_CURVE_SAME_X = prove
 (`!f a1 a2 a3 a4 a6 x y1 y2:A.
        integral_domain f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y2))
        ==> y2 = y1 \/
            ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x) a3)) =
            ring_0 f`,
  REWRITE_TAC[ec_curve] THEN REPEAT STRIP_TAC THEN
  INTEGRAL_DOMAIN_TAC);;

let EC_ADD_SYM = prove
 (`!f a1 a2 a3 a4 a6 p q:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ec_add(f,a1,a2,a3,a4,a6) p q = ec_add(f,a1,a2,a3,a4,a6) q p`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_add] THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `x2:A = x1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x1:A`; `y1:A`; `y2:A`] EC_CURVE_SAME_X) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN
    SUBGOAL_THEN
     `ring_add f y2 (ring_add f y1 (ring_add f (ring_mul f a1 x1) a3)) =
      ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x1) (a3:A)))`
    SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
    ASM_CASES_TAC
     `ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x1) a3)) =
      ring_0 (f:A ring)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o GSYM) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN
    REPEAT STRIP_TAC THEN FIELD_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A uniform parametrization of chords and tangents: given the slope l of    *)
(* the line through P1 and P2 (P1 <> -P2), we can solve the hypotheses for   *)
(* y2, a4 and a6, which turns identities about P1 + P2 into pure polynomial  *)
(* identities valid in all characteristics.                                  *)
(* ------------------------------------------------------------------------- *)

let EC_SLOPE_PARAMETRIZE = prove
 (`!f a1 a2 a3 a4 a6 x1 y1 x2 y2 l:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        l IN ring_carrier f /\
        (if x1 = x2
         then y2 = y1 /\
              ring_mul f l (ring_add f (ring_mul f (ring_of_num f 2) y1)
                                       (ring_add f (ring_mul f a1 x1) a3)) =
              ring_sub f
               (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                 (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x1))
                             a4))
               (ring_mul f a1 y1)
         else ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 y1)
        ==> y2 = ring_add f y1 (ring_mul f l (ring_sub f x2 x1)) /\
            a4 = ring_sub f
                  (ring_add f (ring_mul f l (ring_add f y1 y2))
                    (ring_add f
                      (ring_mul f a1 (ring_add f y1 (ring_mul f l x2)))
                      (ring_mul f a3 l)))
                  (ring_add f
                    (ring_add f (ring_pow f x1 2)
                      (ring_add f (ring_mul f x1 x2) (ring_pow f x2 2)))
                    (ring_mul f a2 (ring_add f x1 x2))) /\
            a6 = ring_sub f
                  (ring_add f (ring_pow f y1 2)
                    (ring_add f (ring_mul f a1 (ring_mul f x1 y1))
                                (ring_mul f a3 y1)))
                  (ring_add f (ring_pow f x1 3)
                    (ring_add f (ring_mul f a2 (ring_pow f x1 2))
                                (ring_mul f a4 x1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(p /\ r) /\ (p /\ r ==> q) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; RING_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN RING_TAC;
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN RING_TAC;
    DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_sub f x2 x1:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB; RING_SUB_EQ_0] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; RING_TAC]]);;

let EC_ADD_EXPLICIT = prove
 (`!f a1 a2 a3 a4 a6 x1 y1 x2 y2:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ~(x1 = x2 /\
          ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
          ring_0 f)
        ==> ?l. l IN ring_carrier f /\
                (if x1 = x2
                 then y2 = y1 /\
                      ring_mul f l
                       (ring_add f (ring_mul f (ring_of_num f 2) y1)
                                   (ring_add f (ring_mul f a1 x1) a3)) =
                      ring_sub f
                       (ring_add f
                         (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                         (ring_add f
                           (ring_mul f (ring_of_num f 2) (ring_mul f a2 x1))
                           a4))
                       (ring_mul f a1 y1)
                 else ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 y1) /\
                ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
                SOME(ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                                (ring_add f a2 (ring_add f x1 x2)),
                     ring_sub f
                      (ring_neg f
                        (ring_add f
                          (ring_mul f (ring_add f l a1)
                            (ring_sub f
                              (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                              (ring_add f a2 (ring_add f x1 x2))))
                          (ring_sub f y1 (ring_mul f l x1))))
                      a3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ec_add] THEN
  ASM_CASES_TAC `x1:A = x2` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x1:A`; `y1:A`; `y2:A`] EC_CURVE_SAME_X) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
    SUBGOAL_THEN
     `~(ring_add f (ring_mul f (ring_of_num f 2) y1)
                   (ring_add f (ring_mul f a1 x1) a3) = ring_0 (f:A ring))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `~(ring_add f y1 (ring_add f y1 (ring_add f (ring_mul f a1 x1) a3)) =
          ring_0 (f:A ring))` THEN
      MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN RING_TAC;
      ALL_TAC] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    EXISTS_TAC `ring_div f
               (ring_sub f
                 (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
                   (ring_add f
                     (ring_mul f (ring_of_num f 2) (ring_mul f a2 x1))
                               a4))
                 (ring_mul f a1 y1))
               (ring_add f (ring_mul f (ring_of_num f 2) y1)
                           (ring_add f (ring_mul f a1 x1) (a3:A)))` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
      CONJ_TAC THEN RING_CARRIER_TAC;
      MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN RING_CARRIER_TAC];
    RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
    SUBGOAL_THEN `~(ring_sub f x2 x1:A = ring_0 f)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
      UNDISCH_TAC `~(x1:A = x2)` THEN
      CONV_TAC(LAND_CONV(RAND_CONV SYM_CONV)) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `ring_div f (ring_sub f y2 y1) (ring_sub f x2 (x1:A))` THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[FIELD_UNIT; RING_SUB];
      MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_SIMP_TAC[RING_SUB]]]);;

let EC_ADD_PARAM = prove
 (`!f a1 a2 a3 a4 a6 x1 y1 x2 y2:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ~(x1 = x2 /\
          ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
          ring_0 f)
        ==> ?l. l IN ring_carrier f /\
                ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
                SOME(ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                                (ring_add f a2 (ring_add f x1 x2)),
                     ring_sub f
                      (ring_neg f
                        (ring_add f
                          (ring_mul f (ring_add f l a1)
                            (ring_sub f
                              (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                              (ring_add f a2 (ring_add f x1 x2))))
                          (ring_sub f y1 (ring_mul f l x1))))
                      a3) /\
                a6 = ring_sub f
                      (ring_add f (ring_pow f y1 2)
                        (ring_add f (ring_mul f a1 (ring_mul f x1 y1))
                                    (ring_mul f a3 y1)))
                      (ring_add f (ring_pow f x1 3)
                        (ring_add f (ring_mul f a2 (ring_pow f x1 2))
                                    (ring_mul f a4 x1))) /\
                a4 = ring_sub f
                      (ring_add f (ring_mul f l (ring_add f y1 y2))
                        (ring_add f
                          (ring_mul f a1 (ring_add f y1 (ring_mul f l x2)))
                          (ring_mul f a3 l)))
                      (ring_add f
                        (ring_add f (ring_pow f x1 2)
                          (ring_add f (ring_mul f x1 x2) (ring_pow f x2 2)))
                        (ring_mul f a2 (ring_add f x1 x2))) /\
                y2 = ring_add f y1 (ring_mul f l (ring_sub f x2 x1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `l:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`; `l:A`]
    EC_SLOPE_PARAMETRIZE) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let EC_CURVE_ADD = prove
 (`!f a1 a2 a3 a4 a6 p q:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ec_curve(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q)`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_add;
              CONJUNCT1 ec_curve] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`] THEN CONJ_TAC THENL
   [SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x2:A`; `y2:A`] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ec_add] THEN
  ASM_CASES_TAC
   `x1 = x2 /\
    ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
    ring_0 (f:A ring)` THENL
   [SUBGOAL_THEN
     `ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2:A,y2)) = NONE`
     SUBST1_TAC THENL [ASM_REWRITE_TAC[EC_ADD_EQ_NONE]; REWRITE_TAC[ec_curve]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_PARAM) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `l:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC
   (CONJUNCTS_THEN2 SUBST_ALL_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC
     SUBST_ALL_TAC)))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
  REWRITE_TAC[ec_curve] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
  RING_TAC);;

let EC_POINTS_ADD = prove
 (`!f a1 a2 a3 a4 a6 p q:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_points(f,a1,a2,a3,a4,a6) p /\ ec_points(f,a1,a2,a3,a4,a6) q
        ==> ec_points(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q)`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_add;
              CONJUNCT1 ec_points] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`] THEN CONJ_TAC THENL
   [SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x2:A`; `y2:A`] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ec_add] THEN
  ASM_CASES_TAC
   `x1 = x2 /\
    ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
    ring_0 (f:A ring)` THENL
   [SUBGOAL_THEN
     `ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2:A,y2)) = NONE`
     SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EC_ADD_EQ_NONE]; REWRITE_TAC[ec_points]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`] EC_CURVE_ADD) THEN
  ASM_SIMP_TAC[EC_POINTS_IMP_CURVE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_PARAM) THEN
  ASM_SIMP_TAC[EC_POINTS_IMP_CURVE; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `l:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC
   (CONJUNCTS_THEN2 SUBST_ALL_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC
     SUBST_ALL_TAC)))) THEN
  ASM_REWRITE_TAC[ec_points] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_points; ec_curve]) THEN SPLIT_ASSUM_TAC THEN
  STRIP_TAC THEN
  ABBREV_TAC `x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                             (ring_add f a2 (ring_add f x1 (x2:A)))` THEN
  SUBGOAL_THEN `(x3:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "x3" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_sub f x3 x1) (ring_sub f x3 x2) = ring_0 (f:A ring)`
  MP_TAC THENL [RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB;
               RING_SUB_EQ_0] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(fun th -> MP_TAC th THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN RING_TAC));;

(* ------------------------------------------------------------------------- *)
(* The coordinate ring F[X,Y]/(W) as the quadratic ring over F[X] with       *)
(* Y^2 + (a1 * X + a3) * Y = X^3 + a2 * X^2 + a4 * X + a6.                   *)
(* ------------------------------------------------------------------------- *)

let ec_linear = define
 `ec_linear(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        ring_add (poly_ring f (:1))
          (ring_mul (poly_ring f (:1)) (poly_const f a1) (poly_var f one))
          (poly_const f a3)`;;

let ec_cubic = define
 `ec_cubic(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        ring_add (poly_ring f (:1))
          (ring_pow (poly_ring f (:1)) (poly_var f one) 3)
          (ring_add (poly_ring f (:1))
            (ring_mul (poly_ring f (:1)) (poly_const f a2)
                      (ring_pow (poly_ring f (:1)) (poly_var f one) 2))
            (ring_add (poly_ring f (:1))
              (ring_mul (poly_ring f (:1)) (poly_const f a4) (poly_var f one))
              (poly_const f a6)))`;;

let ec_coordinate_ring = define
 `ec_coordinate_ring(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        quadratic_ring (poly_ring f (:1))
                       (ec_linear(f,a1,a2,a3,a4,a6),
                        ec_cubic(f,a1,a2,a3,a4,a6))`;;

let EC_LINEAR_CUBIC = prove
 (`!f a1 a2 a3 a4 a6:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_linear(f,a1,a2,a3,a4,a6) IN ring_carrier(poly_ring f (:1)) /\
            ec_cubic(f,a1,a2,a3,a4,a6) IN ring_carrier(poly_ring f (:1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_linear; ec_cubic] THEN
  REPEAT(MATCH_MP_TAC RING_ADD THEN CONJ_TAC) THEN
  REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
  REPEAT(MATCH_MP_TAC RING_POW) THEN
  ASM_SIMP_TAC[POLY_CONST; POLY_VAR; IN_UNIV] THEN
  REPEAT(MATCH_MP_TAC RING_ADD THEN CONJ_TAC) THEN
  REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
  REPEAT(MATCH_MP_TAC RING_POW) THEN
  ASM_SIMP_TAC[POLY_CONST; POLY_VAR; IN_UNIV]);;

let EC_COORDINATE_RING_BASICS = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_monomorphism (f,ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                              (\c. (poly_const f c,poly_0 f)) /\
            (poly_var f one,poly_0 f) IN
            ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
            (poly_0 f,poly_1 f) IN
            ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
            (let R = ec_coordinate_ring(f,a1,a2,a3,a4,a6)
             and X = (poly_var f one,poly_0 f)
             and Y = (poly_0 f,poly_1 f)
             and c = \c. (poly_const f c,poly_0 f) in
             ring_add R (ring_pow R Y 2)
               (ring_add R (ring_mul R (c a1) (ring_mul R X Y))
                           (ring_mul R (c a3) Y)) =
             ring_add R (ring_pow R X 3)
               (ring_add R (ring_mul R (c a2) (ring_pow R X 2))
                 (ring_add R (ring_mul R (c a4) X) (c a6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_coordinate_ring] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\c:A. (poly_const f c:(1->num)->A,poly_0 f)) =
      (\x:(1->num)->A. (x,ring_0(poly_ring f (:1)))) o poly_const f`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; POLY_RING_CLAUSES]; ALL_TAC] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_QUADRATIC_RING] THEN
    REWRITE_TAC[RING_MONOMORPHISM_POLY_CONST];
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; POLY_VAR; IN_UNIV; POLY_0_1_IN_RING];
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; POLY_0_1_IN_RING];
    ALL_TAC] THEN
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; ring_pow] THEN
  ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
  REWRITE_TAC[GSYM(num_CONV `3`); GSYM(num_CONV `2`); GSYM(num_CONV `1`)] THEN
  SUBGOAL_THEN
   `poly_var f one IN ring_carrier(poly_ring f (:1)) /\
    poly_const f (a1:A) IN ring_carrier(poly_ring f (:1)) /\
    poly_const f a2 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f a3 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f a4 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f a6 IN ring_carrier(poly_ring f (:1)) /\
    poly_0 f IN ring_carrier(poly_ring f (:1)) /\
    poly_1 f IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_CONST; POLY_VAR; IN_UNIV; POLY_0_1_IN_RING];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(ISPECL [`f:A ring`; `(:1)`]
               (CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)));
              GSYM(ISPECL [`f:A ring`; `(:1)`]
               (CONJUNCT1(CONJUNCT2(CONJUNCT2 POLY_RING_CLAUSES))))] THEN
  REWRITE_TAC[ec_linear; ec_cubic] THEN CONJ_TAC THEN GEN_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The norm of a + b * Y has degree max(2 deg a,2 deg b + 3), at least in    *)
(* the sense needed here; hence the coordinate ring is an integral domain.   *)
(* ------------------------------------------------------------------------- *)

let EC_LINEAR_DEG = prove
 (`!f a1 a2 a3 a4 a6:A.
        a1 IN ring_carrier f /\ a3 IN ring_carrier f
        ==> poly_deg f (ec_linear(f,a1,a2,a3,a4,a6)) <= 1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_linear; POLY_RING_CLAUSES] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `MAX (poly_deg f (poly_mul f (poly_const f a1) (poly_var f one)))
                  (poly_deg f (poly_const f (a3:A):(1->num)->A))` THEN
  ASM_SIMP_TAC[POLY_DEG_ADD_LE; RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST;
               RING_POLYNOMIAL_VAR] THEN
  REWRITE_TAC[POLY_DEG_CONST; ARITH_RULE `MAX a 0 <= 1 <=> a <= 1`] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `poly_deg f (poly_const f (a1:A):(1->num)->A) +
              poly_deg f (poly_var f (one:1))` THEN
  ASM_SIMP_TAC[POLY_DEG_MUL_LE; RING_POLYNOMIAL_CONST;
               RING_POLYNOMIAL_VAR] THEN
  REWRITE_TAC[POLY_DEG_CONST; POLY_DEG_VAR] THEN
  COND_CASES_TAC THEN ARITH_TAC);;

let EC_CUBIC_DEG = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ a2 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f
        ==> poly_deg f (ec_cubic(f,a1,a2,a3,a4,a6)) = 3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_1 f:A = ring_0 f)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_cubic(f:A ring,a1,a2,a3,a4,a6:A) =
    ring_add (poly_ring f (:1))
     (ring_pow (poly_ring f (:1)) (poly_var f one) 3)
     (ring_add (poly_ring f (:1))
       (ring_mul (poly_ring f (:1)) (poly_const f a2)
                 (ring_pow (poly_ring f (:1)) (poly_var f one) 2))
       (ring_add (poly_ring f (:1))
         (ring_mul (poly_ring f (:1)) (poly_const f a4)
                   (ring_pow (poly_ring f (:1)) (poly_var f one) 1))
         (ring_mul (poly_ring f (:1)) (poly_const f a6)
                   (ring_pow (poly_ring f (:1)) (poly_var f one) 0))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_cubic] THEN
    SUBGOAL_THEN
     `poly_var (f:A ring) (one:1) IN ring_carrier(poly_ring f (:1)) /\
      poly_const f a2 IN ring_carrier(poly_ring f (:1)) /\
      poly_const f a4 IN ring_carrier(poly_ring f (:1)) /\
      poly_const f a6 IN ring_carrier(poly_ring f (:1))`
    MP_TAC THENL [ASM_SIMP_TAC[POLY_CONST; POLY_VAR; IN_UNIV]; ALL_TAC] THEN
    CONV_TAC GEN_RING_RULE;
    REWRITE_TAC[POLY_RING_CLAUSES]] THEN
  MP_TAC(ISPECL [`f:A ring`; `a2:A`; `2`] POLY_DEG_CMUL_VAR_POW_LE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a4:A`; `1`] POLY_DEG_CMUL_VAR_POW_LE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a6:A`; `0`] POLY_DEG_CMUL_VAR_POW_LE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`;
     `poly_mul (f:A ring) (poly_const f a4)
               (poly_pow f (poly_var f (one:1)) 1)`;
     `poly_mul (f:A ring) (poly_const f a6)
               (poly_pow f (poly_var f (one:1)) 0)`;
     `1`; `0`] POLY_DEG_ADD_LE_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`;
     `poly_mul (f:A ring) (poly_const f a2)
               (poly_pow f (poly_var f (one:1)) 2)`;
     `poly_add (f:A ring)
        (poly_mul f (poly_const f a4) (poly_pow f (poly_var f one) 1))
        (poly_mul f (poly_const f a6) (poly_pow f (poly_var f (one:1)) 0))`;
     `2`; `MAX 1 0`] POLY_DEG_ADD_LE_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_ADD o lhand o snd) THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
               POLY_DEG_VAR_POW] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC]);;

let EC_NORM_DEG = prove
 (`!f a1 a2 a3 a4 a6 (u:(1->num)->A) v.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_polynomial f u /\ ring_polynomial f v /\ ~(v = poly_0 f)
        ==> 2 * poly_deg f v + 3 <=
            poly_deg f (quadratic_norm (poly_ring f (:1))
                         (ec_linear(f,a1,a2,a3,a4,a6),
                          ec_cubic(f,a1,a2,a3,a4,a6)) (u,v))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[IN_POLY_RING_UNIV] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_LINEAR_DEG) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_CUBIC_DEG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `p = ec_linear(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `q = ec_cubic(f:A ring,a1,a2,a3,a4,a6)` THEN
  REWRITE_TAC[quadratic_norm; POLY_RING_CLAUSES] THEN
  SUBGOAL_THEN `~(q:(1->num)->A = poly_0 f)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `poly_deg f (q:(1->num)->A) = 3` THEN
    ASM_REWRITE_TAC[POLY_DEG_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg f (poly_mul f q (poly_pow f v 2)) = 2 * poly_deg f v + 3 /\
    ring_polynomial f (poly_mul f q (poly_pow f (v:(1->num)->A) 2))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_POW] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_MUL o lhand o snd) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_POW; POLY_POW_EQ_0; POLY_DEG_POW] THEN
    DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg f (poly_mul f p (poly_mul f u (v:(1->num)->A))) <=
    1 + poly_deg f u + poly_deg f v /\
    ring_polynomial f (poly_mul f p (poly_mul f u (v:(1->num)->A)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POLYNOMIAL_MUL] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `poly_deg f (p:(1->num)->A) +
                poly_deg f (poly_mul f u (v:(1->num)->A))` THEN
    ASM_SIMP_TAC[POLY_DEG_MUL_LE; RING_POLYNOMIAL_MUL] THEN
    MATCH_MP_TAC(ARITH_RULE `a <= 1 /\ b <= c ==> a + b <= 1 + c`) THEN
    ASM_SIMP_TAC[POLY_DEG_MUL_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg f (poly_pow f u 2) = 2 * poly_deg f (u:(1->num)->A) /\
    ring_polynomial f (poly_pow f u 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_DEG_POW; RING_POLYNOMIAL_POW]; ALL_TAC] THEN
  ASM_CASES_TAC
   `poly_deg f (u:(1->num)->A) <= poly_deg f (v:(1->num)->A) + 1` THENL
   [SUBGOAL_THEN
     `poly_deg f (poly_sub f (poly_pow f u 2)
                   (poly_mul f p (poly_mul f u (v:(1->num)->A)))) <=
      2 * poly_deg f (v:(1->num)->A) + 2`
    ASSUME_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `MAX (poly_deg f (poly_pow f (u:(1->num)->A) 2))
                      (poly_deg f (poly_mul f p (poly_mul f u v)))` THEN
      ASM_SIMP_TAC[POLY_DEG_SUB_LE] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_SUB o rand o snd) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_SUB] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN ARITH_TAC];
    SUBGOAL_THEN
     `poly_deg f (poly_sub f (poly_pow f u 2)
                   (poly_mul f p (poly_mul f u (v:(1->num)->A)))) =
      2 * poly_deg f (u:(1->num)->A)`
    ASSUME_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_SUB o lhand o snd) THEN
      ASM_SIMP_TAC[] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_SUB o rand o snd) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_SUB] THEN
    ANTS_TAC THENL
     [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC]]);;

let INTEGRAL_DOMAIN_EC_COORDINATE_RING = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> integral_domain(ec_coordinate_ring(f,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_coordinate_ring] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_QUADRATIC_RING THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; IN_POLY_RING_UNIV; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`u:(1->num)->A`; `v:(1->num)->A`] THEN STRIP_TAC THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  ASM_CASES_TAC `v:(1->num)->A = poly_0 f` THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `quadratic_norm (poly_ring (f:A ring) (:1))
        (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6))
        (u,v) = ring_0 (poly_ring f (:1))` THEN
    ASM_REWRITE_TAC[quadratic_norm] THEN
    SUBGOAL_THEN
     `ring_sub (poly_ring (f:A ring) (:1))
       (ring_sub (poly_ring f (:1)) (ring_pow (poly_ring f (:1)) u 2)
         (ring_mul (poly_ring f (:1)) (ec_linear(f,a1,a2,a3,a4,a6))
           (ring_mul (poly_ring f (:1)) u (poly_0 f))))
       (ring_mul (poly_ring f (:1)) (ec_cubic(f,a1,a2,a3,a4,a6))
          (ring_pow (poly_ring f (:1)) (poly_0 f) 2)) =
      ring_pow (poly_ring f (:1)) (u:(1->num)->A) 2`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM(ISPECL [`f:A ring`; `(:1)`]
                   (CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)))] THEN
      GEN_RING_TAC THEN ASM_REWRITE_TAC[IN_POLY_RING_UNIV; RING_POLYNOMIAL_0];
      ALL_TAC] THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN
    ASM_SIMP_TAC[POLY_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:(1->num)->A`; `v:(1->num)->A`] EC_NORM_DEG) THEN
    ASM_REWRITE_TAC[POLY_DEG_0] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING_CLAUSES]) THEN
    ASM_REWRITE_TAC[POLY_DEG_0; POLY_RING_CLAUSES] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Distinguished elements X, Y and constants in the coordinate ring, the     *)
(* evaluation homomorphism at a point of the curve, and the ideal            *)
(* <X - x,Y - y> attached to a point, which is never principal.              *)
(* ------------------------------------------------------------------------- *)

let ec_X = define
 `ec_X (f:A ring) = (poly_var f one,poly_0 f):((1->num)->A)#((1->num)->A)`;;

let ec_Y = define
 `ec_Y (f:A ring) = (poly_0 f,poly_1 f):((1->num)->A)#((1->num)->A)`;;

let ec_const = define
 `ec_const (f:A ring) (c:A) =
        (poly_const f c,poly_0 f):((1->num)->A)#((1->num)->A)`;;

let EC_COORDINATE_RING_ELEMENTS = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_monomorphism (f,ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                              (ec_const f) /\
            ec_X f IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
            ec_Y f IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
            (!c. c IN ring_carrier f
                 ==> ec_const f c IN
                     ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
            (let R = ec_coordinate_ring(f,a1,a2,a3,a4,a6) in
             ring_add R (ring_pow R (ec_Y f) 2)
               (ring_add R (ring_mul R (ec_const f a1)
                                       (ring_mul R (ec_X f) (ec_Y f)))
                           (ring_mul R (ec_const f a3) (ec_Y f))) =
             ring_add R (ring_pow R (ec_X f) 3)
               (ring_add R (ring_mul R (ec_const f a2) (ring_pow R (ec_X f) 2))
                 (ring_add R (ring_mul R (ec_const f a4) (ec_X f))
                             (ec_const f a6))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_COORDINATE_RING_BASICS) THEN
  SUBGOAL_THEN `ec_const (f:A ring) = \c. (poly_const f c,poly_0 f)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ec_const]; ALL_TAC] THEN
  REWRITE_TAC[ec_X; ec_Y] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `c:A` o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

let ec_eval = define
 `ec_eval (f:A ring) (x0:A,y0:A) (u:(1->num)->A,v:(1->num)->A) =
        ring_add f (poly_eval f u x0) (ring_mul f (poly_eval f v x0) y0)`;;

let POLY_EVAL_EC_LINEAR_CUBIC = prove
 (`!f a1 a2 a3 a4 a6 x:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ x IN ring_carrier f
        ==> poly_eval f (ec_linear(f,a1,a2,a3,a4,a6)) x =
            ring_add f (ring_mul f a1 x) a3 /\
            poly_eval f (ec_cubic(f,a1,a2,a3,a4,a6)) x =
            ring_add f (ring_pow f x 3)
              (ring_add f (ring_mul f a2 (ring_pow f x 2))
                          (ring_add f (ring_mul f a4 x) a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `x:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ec_linear; ec_cubic] THEN
  SUBGOAL_THEN
   `poly_var f one IN ring_carrier(poly_ring f (:1)) /\
    poly_const f (a1:A) IN ring_carrier(poly_ring f (:1)) /\
    poly_const f a2 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f a3 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f a4 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f a6 IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_CONST; POLY_VAR; IN_UNIV]; ALL_TAC] THEN
  RING_SUBTERMS_CARRIER_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th);
                 BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
                 BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW th)]) THEN
  ASM_SIMP_TAC[POLY_EVAL_CONST; POLY_EVAL_VAR]);;

let RING_HOMOMORPHISM_EC_EVAL = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ring_homomorphism (ec_coordinate_ring(f,a1,a2,a3,a4,a6),f)
                              (ec_eval f (x0,y0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_LINEAR_CUBIC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x0:A`]
        POLY_EVAL_EC_LINEAR_CUBIC) THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `x0:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_HOMOMORPHISM; ec_coordinate_ring] THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
               QUADRATIC_RING_CLAUSES;
               ec_eval; POLY_EVAL; RING_ADD; RING_MUL] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES; POLY_EVAL_1; POLY_EVAL_0] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_1];
    ALL_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`u1:(1->num)->A`; `v1:(1->num)->A`;
    `u2:(1->num)->A`; `v2:(1->num)->A`] THEN
  STRIP_TAC THEN RING_SUBTERMS_CARRIER_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th);
                 BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th);
                 BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
  MAP_EVERY (fun t -> ASSUME_TAC(ISPECL [`f:A ring`; t; `x0:A`] POLY_EVAL))
   [`u1:(1->num)->A`; `v1:(1->num)->A`;
    `u2:(1->num)->A`; `v2:(1->num)->A`] THEN
  RING_TAC);;

let ec_ideal = define
 `(ec_ideal(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) NONE =
        ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
  (ec_ideal(f,a1,a2,a3,a4,a6) (SOME(x,y)) =
        ideal_generated (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
          {ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                    (ec_X f) (ec_const f x),
           ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                    (ec_Y f) (ec_const f y)})`;;

let RING_IDEAL_EC_IDEAL = prove
 (`!f a1 a2 a3 a4 a6 p:(A#A)option.
        ring_ideal (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                   (ec_ideal(f,a1,a2,a3,a4,a6) p)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_ideal] THEN
  REWRITE_TAC[RING_IDEAL_CARRIER; RING_IDEAL_IDEAL_GENERATED]);;

let EC_IDEAL_SUBSET_KERNEL = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> ec_ideal(f,a1,a2,a3,a4,a6) (SOME(x,y)) SUBSET
            ring_kernel (ec_coordinate_ring(f,a1,a2,a3,a4,a6),f)
                        (ec_eval f (x,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_EC_EVAL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
  REWRITE_TAC[ec_ideal] THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
  REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; ring_kernel; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  REWRITE_TAC[ec_coordinate_ring; ec_X; ec_Y; ec_const] THEN
  ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; ec_eval] THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_0; POLY_EVAL_1; POLY_EVAL_CONST;
               POLY_EVAL_VAR; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
               RING_POLYNOMIAL_0; RING_POLYNOMIAL_1] THEN
  CONJ_TAC THEN RING_TAC);;

let EC_IDEAL_GENERATORS = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (ec_X f)
                     (ec_const f x) =
            (ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f x),
             ring_0(poly_ring f (:1))) /\
            ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (ec_Y f)
                     (ec_const f y) =
            (ring_neg (poly_ring f (:1)) (poly_const f y),
             ring_1(poly_ring f (:1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ec_coordinate_ring; ec_X; ec_Y; ec_const;
               QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
  REWRITE_TAC[GSYM(ISPECL [`f:A ring`; `(:1)`]
                (CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)));
              GSYM(ISPECL [`f:A ring`; `(:1)`]
                (CONJUNCT1(CONJUNCT2(CONJUNCT2 POLY_RING_CLAUSES))))] THEN
  SUBGOAL_THEN `poly_const f (y:A) IN ring_carrier(poly_ring f (:1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_CONST]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN PURE_GEN_RING_TAC);;

let EC_PRINCIPAL_CORE = prove
 (`!f a1 a2 a3 a4 a6 x y (u:(1->num)->A) v s1 t1 s2 t2.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        u IN ring_carrier(poly_ring f (:1)) /\
        v IN ring_carrier(poly_ring f (:1)) /\
        s1 IN ring_carrier(poly_ring f (:1)) /\
        t1 IN ring_carrier(poly_ring f (:1)) /\
        s2 IN ring_carrier(poly_ring f (:1)) /\
        t2 IN ring_carrier(poly_ring f (:1)) /\
        ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (u,v) (s1,t1) =
        (ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f x),
         ring_0(poly_ring f (:1))) /\
        ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (u,v) (s2,t2) =
        (ring_neg (poly_ring f (:1)) (poly_const f y),
         ring_1(poly_ring f (:1)))
        ==> v = poly_0 f /\ ~(poly_eval f u x = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (u,v) (s1,t1) =
    (ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f x),
     ring_0(poly_ring (f:A ring) (:1)))` THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `quadratic_norm (poly_ring f (:1))
      (ec_linear(f:A ring,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6))`) THEN
  REWRITE_TAC[ec_coordinate_ring] THEN
  ASM_SIMP_TAC[QUADRATIC_NORM_MUL; QUADRATIC_RING_CLAUSES] THEN
  ASM_SIMP_TAC[QUADRATIC_NORM_SCALAR; RING_SUB; POLY_VAR; POLY_CONST;
               IN_UNIV] THEN
  SUBGOAL_THEN
   `quadratic_norm (poly_ring f (:1))
      (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) (u,v) IN
    ring_carrier(poly_ring f (:1)) /\
    quadratic_norm (poly_ring f (:1))
      (ec_linear(f,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6)) (s1,t1) IN
    ring_carrier(poly_ring (f:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC QUADRATIC_NORM_IN_CARRIER THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f x) IN
    ring_carrier(poly_ring (f:A ring) (:1)) /\
    poly_deg f (ring_sub (poly_ring f (:1)) (poly_var f one)
                         (poly_const f x)) = 1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; POLY_VAR; POLY_CONST; IN_UNIV] THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN MATCH_MP_TAC POLY_DEG_X_MINUS_A THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  ABBREV_TAC `N1 = quadratic_norm (poly_ring f (:1))
      (ec_linear(f:A ring,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6))
      (u,v)` THEN
  ABBREV_TAC `N2 = quadratic_norm (poly_ring f (:1))
      (ec_linear(f:A ring,a1,a2,a3,a4,a6),ec_cubic(f,a1,a2,a3,a4,a6))
      (s1,t1)` THEN
  ABBREV_TAC `w = ring_sub (poly_ring f (:1)) (poly_var f one)
                           (poly_const f (x:A))` THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:(1->num)->A`; `v:(1->num)->A`] EC_NORM_DEG) THEN
  MP_TAC(ISPECL [`f:A ring`; `N1:(1->num)->A`; `N2:(1->num)->A`;
                 `w:(1->num)->A`]
    POLY_DEG_DIVIDES_SQUARE_LINEAR) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_POLY_RING_UNIV; POLY_RING_CLAUSES]) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC
   `ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (u,poly_0 f) (s2,t2) =
    (ring_neg (poly_ring f (:1)) (poly_const f y),
     ring_1(poly_ring (f:A ring) (:1)))` THEN
  REWRITE_TAC[ec_coordinate_ring] THEN
  ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; PAIR_EQ] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `poly_0 f = ring_0(poly_ring (f:A ring) (:1))` SUBST1_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (poly_ring f (:1))
     (ring_add (poly_ring f (:1)) (ring_mul (poly_ring f (:1)) u t2)
       (ring_mul (poly_ring f (:1)) s2 (ring_0 (poly_ring f (:1)))))
     (ring_mul (poly_ring f (:1)) (ec_linear(f,a1,a2,a3,a4,a6))
       (ring_mul (poly_ring f (:1)) (ring_0 (poly_ring f (:1))) t2)) =
    ring_mul (poly_ring (f:A ring) (:1)) u t2`
  SUBST1_TAC THENL [PURE_GEN_RING_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `(:1)`; `x:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\p:(1->num)->A. poly_eval f p x` o
    check (fun th -> is_eq(concl th) &&
                     rhs(concl th) = `ring_1(poly_ring (f:A ring) (:1))`)) THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
  DISCH_TAC THEN DISCH_TAC THEN UNDISCH_TAC
   `ring_mul f (poly_eval f u x) (poly_eval f t2 x) = ring_1 (f:A ring)` THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LZERO; POLY_EVAL] THEN
  ASM_SMT_TAC[field]]);;

let EC_IDEAL_NOT_PRINCIPAL = prove
 (`!f a1 a2 a3 a4 a6 x y:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        g IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
        ==> ~(ec_ideal(f,a1,a2,a3,a4,a6) (SOME(x,y)) =
              ideal_generated (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) {g})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`]
    EC_IDEAL_SUBSET_KERNEL) THEN
  ASM_REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `g:((1->num)->A)#((1->num)->A)`) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_INC; IN_SING; SING_SUBSET] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`]
    EC_IDEAL_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (ec_X f) (ec_const f x)
      IN ideal_generated (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) {g} /\
    ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (ec_Y f) (ec_const f y)
      IN ideal_generated (ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)) {g}`
  MP_TAC THENL
   [UNDISCH_TAC
     `ec_ideal(f,a1,a2,a3,a4,a6) (SOME(x,y)) =
      ideal_generated (ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)) {g}` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ec_ideal] THEN CONJ_TAC THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_COORDINATE_RING_ELEMENTS) THEN
    ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT; RING_SUB] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING_ALT; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `h1:((1->num)->A)#((1->num)->A)` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `h2:((1->num)->A)#((1->num)->A)` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPEC `g:((1->num)->A)#((1->num)->A)` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(1->num)->A` (X_CHOOSE_THEN `v:(1->num)->A`
    SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `h1:((1->num)->A)#((1->num)->A)` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:(1->num)->A` (X_CHOOSE_THEN `t1:(1->num)->A`
    SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `h2:((1->num)->A)#((1->num)->A)` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:(1->num)->A` (X_CHOOSE_THEN `t2:(1->num)->A`
    SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `u IN ring_carrier(poly_ring f (:1)) /\
    v IN ring_carrier(poly_ring f (:1)) /\
    s1 IN ring_carrier(poly_ring f (:1)) /\
    t1 IN ring_carrier(poly_ring f (:1)) /\
    s2 IN ring_carrier(poly_ring f (:1)) /\
    t2 IN ring_carrier(poly_ring (f:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(u,v) IN ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`;
      `(s1,t1) IN ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`;
      `(s2,t2) IN
       ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`] THEN
    ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`;
                 `u:(1->num)->A`; `v:(1->num)->A`; `s1:(1->num)->A`;
                 `t1:(1->num)->A`; `s2:(1->num)->A`; `t2:(1->num)->A`]
    EC_PRINCIPAL_CORE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  UNDISCH_TAC `ec_eval f (x,y) (u,v) = ring_0 (f:A ring)` THEN
  ASM_REWRITE_TAC[ec_eval; POLY_EVAL_0] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; POLY_EVAL]);;

(* ------------------------------------------------------------------------- *)
(* The ideal identities behind the group law.                                *)
(* ------------------------------------------------------------------------- *)

let EC_IDEAL_NEG_PRODUCT = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> ideal_prod (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
              (ec_ideal(f,a1,a2,a3,a4,a6) (SOME(x,y)))
              (ec_ideal(f,a1,a2,a3,a4,a6)
                 (ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y)))) =
            ideal_generated (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
              {ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                        (ec_X f) (ec_const f x)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_points; ec_curve; ec_neg; ec_ideal] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  ABBREV_TAC `R = ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC
   `y' = ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) (a3:A)))` THEN
  SUBGOAL_THEN `(y':A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "y'" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_const f x IN ring_carrier R /\ ec_const f y IN ring_carrier R /\
    ec_const f y' IN ring_carrier R /\ ec_const f a1 IN ring_carrier R /\
    ec_const f a2 IN ring_carrier R /\ ec_const f a3 IN ring_carrier R /\
    ec_const f a4 IN ring_carrier R /\
    ec_const (f:A ring) a6 IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANSFER_TAC `ring_monomorphism (f,R) (ec_const (f:A ring))`
   `ring_add f (ring_pow f y 2)
      (ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y)) =
    ring_add f (ring_pow f x 3)
      (ring_add f (ring_mul f a2 (ring_pow f x 2))
                  (ring_add f (ring_mul f a4 x) (a6:A)))` THEN DISCH_TAC THEN
  TRANSFER_TAC `ring_monomorphism (f,R) (ec_const (f:A ring))`
   `ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) a3)) = (y':A)` THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[IDEAL_PROD_IDEAL_GENERATED; INSERT_SUBSET; EMPTY_SUBSET;
               RING_SUB] THEN
  REWRITE_TAC[ideal_prod; RING_SETMUL_INSERT; RING_SETMUL_EMPTY;
              IMAGE_CLAUSES; UNION_EMPTY; INSERT_UNION_EQ] THEN
  MATCH_MP_TAC IDEAL_GENERATED_EQ_GENERATORS THEN
  ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_MUL; RING_SUB] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THENL
     [IDEAL_COMB_TAC [`ring_sub R (ec_X f) (ec_const (f:A ring) x)`]
        PURE_GEN_RING_TAC;
      IDEAL_COMB_TAC [`ring_sub R (ec_Y f) (ec_const (f:A ring) y')`]
        PURE_GEN_RING_TAC;
      IDEAL_COMB_TAC [`ring_sub R (ec_Y f) (ec_const (f:A ring) y)`]
        PURE_GEN_RING_TAC;
      IDEAL_COMB_TAC
   [`ring_sub R
      (ring_add R (ring_pow R (ec_X f) 2)
        (ring_add R (ring_mul R (ec_const f x) (ec_X f))
          (ring_add R (ring_pow R (ec_const f x) 2)
            (ring_add R (ring_mul R (ec_const f a2)
                           (ring_add R (ec_X f) (ec_const f x)))
              (ec_const f a4)))))
      (ring_mul R (ec_const f a1) (ec_Y (f:A ring)))`]
   (RING_TAC_ON `:((1->num)->A)#((1->num)->A)`)];
    ASM_CASES_TAC
   `ring_add f (ring_mul f (ring_of_num f 2) y)
                (ring_add f (ring_mul f a1 x) a3) = ring_0 (f:A ring)` THENL
     [SUBGOAL_THEN
   `~(ring_sub f (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                  (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x))
                              a4))
                (ring_mul f a1 y) = ring_0 (f:A ring))`
  MP_TAC THENL
   [RING_SUBTERMS_CARRIER_TAC THEN ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
    UNDISCH_TAC
     `~(ring_add f (ring_mul f (ring_of_num f 2) y)
                   (ring_add f (ring_mul f a1 x) a3) = ring_0 f /\
        ring_mul f a1 y =
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x))
                      (a4:A)))` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [EQ_SYM_EQ] THEN REWRITE_TAC[];
    ALL_TAC] THEN
      ABBREV_TAC
   `u0 = ring_sub f (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                     (ring_add f
                       (ring_mul f (ring_of_num f 2) (ring_mul f a2 x)) a4))
                   (ring_mul f a1 (y:A))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(u0:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "u0" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ABBREV_TAC `e = ring_inv f (u0:A)` THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier f /\ ring_mul f u0 e = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_SIMP_TAC[RING_INV; RING_MUL_RINV; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_const f u0 IN ring_carrier R /\
                ec_const (f:A ring) e IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANSFER_TAC `ring_monomorphism (f,R) (ec_const (f:A ring))`
   `ring_sub f (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                 (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x))
                             a4))
               (ring_mul f a1 (y:A)) = u0` THEN DISCH_TAC THEN
  TRANSFER_TAC `ring_monomorphism (f,R) (ec_const (f:A ring))`
   `ring_mul f u0 e = ring_1 (f:A ring)` THEN DISCH_TAC THEN
  TRANSFER_TAC `ring_monomorphism (f,R) (ec_const (f:A ring))`
   `ring_add f (ring_mul f (ring_of_num f 2) y)
               (ring_add f (ring_mul f a1 x) a3) = ring_0 (f:A ring)` THEN
  DISCH_TAC THEN
      IDEAL_COMB_TAC
   [`ring_neg R (ring_mul R (ec_const (f:A ring) e)
       (ring_add R (ec_X f)
          (ring_add R (ring_mul R (ring_of_num R 2) (ec_const f x))
                      (ec_const f a2))))`;
    `ring_0 R:((1->num)->A)#((1->num)->A)`;
    `ring_mul R (ec_const f e) (ec_const (f:A ring) a1)`;
    `ec_const (f:A ring) e`]
   (RING_TAC_ON `:((1->num)->A)#((1->num)->A)`);
      ABBREV_TAC `d = ring_add f (ring_mul f (ring_of_num f 2) y)
                             (ring_add f (ring_mul f a1 x) (a3:A))` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ABBREV_TAC `e = ring_inv f (d:A)` THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier f /\ ring_mul f d e = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_SIMP_TAC[RING_INV; RING_MUL_RINV; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_const f d IN ring_carrier R /\
                ec_const (f:A ring) e IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANSFER_TAC `ring_monomorphism (f,R) (ec_const (f:A ring))`
   `ring_add f (ring_mul f (ring_of_num f 2) y)
               (ring_add f (ring_mul f a1 x) (a3:A)) = d` THEN DISCH_TAC THEN
  TRANSFER_TAC `ring_monomorphism (f,R) (ec_const (f:A ring))`
   `ring_mul f d e = ring_1 (f:A ring)` THEN DISCH_TAC THEN
      IDEAL_COMB_TAC
   [`ring_0 R:((1->num)->A)#((1->num)->A)`;
    `ec_const (f:A ring) e`;
    `ring_neg R (ec_const (f:A ring) e)`;
    `ring_0 R:((1->num)->A)#((1->num)->A)`]
   (RING_TAC_ON `:((1->num)->A)#((1->num)->A)`)]]);;

let ec_defs (asl:(string*thm)list) =
  let is_ecc t = match t with
      Comb(Comb(Const("ec_const",_),_),_) -> true | _ -> false in
  mapfilter (fun (_,th) ->
    let c = concl th in
    if not (is_eq c) then failwith "" else
    if is_ecc(lhs c) && not(is_ecc(rhs c)) then th
    else if is_ecc(rhs c) && not(is_ecc(lhs c)) then SYM th
    else failwith "") asl;;

let EC_SUBST_RING_TAC : tactic =
  fun (asl,w as g) ->
    let is_ecc t = match t with
        Comb(Comb(Const("ec_const",_),_),_) -> true | _ -> false in
    let defs = mapfilter (fun (_,th) ->
      let c = concl th in
      if not (is_eq c) then failwith "" else
      if is_ecc(lhs c) && not(is_ecc(rhs c)) then th
      else if is_ecc(rhs c) && not(is_ecc(lhs c)) then SYM th
      else failwith "") asl in
    let ty = type_of(lhs w) in
    let others = mapfilter (fun (_,th) ->
      let c = concl th in
      if is_eq c && type_of(lhs c) = ty &&
         not(exists (fun d -> concl d = c || concl(SYM d) = c) defs)
      then th else failwith "") asl in
    (MAP_EVERY MP_TAC others THEN REWRITE_TAC defs THEN PURE_GEN_RING_TAC) g;;

let EC_CERT_TAC (r:term) (c1:term) (c2:term) : tactic =
  fun (asl,w as g) ->
    let z,s = dest_eq w in
    let hW = find (fun th -> let c = concl th in is_eq c &&
               (match lhs c with
                  Comb(Comb(Comb(Const("ring_add",_),r'),
                            Comb(Comb(Comb(Const("ring_pow",_),_),
                                      Comb(Const("ec_Y",_),_)),_)),_) -> r' = r
                | _ -> false)) (map snd asl) in
    let hD = find (fun th -> let c = concl th in is_eq c &&
               (match c with
                  Comb(Comb(Const("=",_),
                            Comb(Comb(Comb(Const("ring_mul",_),r'),
                       Comb(Comb(Const("ec_const",_),_),_)),
                       Comb(Comb(Const("ec_const",_),_),_))),
                       Comb(Const("ring_1",_),r'')) -> r' = r && r'' = r
                | _ -> false)) (map snd asl) in
    let a1,b1 = dest_eq(concl hW) and a2,b2 = dest_eq(concl hD) in
    let defs = ec_defs asl in
    let th0 = ISPECL [r;z;s;c1;a1;b1;c2;a2;b2] RING_CERT2 in
    (MP_TAC th0 THEN ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN
       TRY(RING_CARRIER_TAC THEN NO_TAC) THEN
       TRY(ACCEPT_TAC hW THEN NO_TAC) THEN TRY(ACCEPT_TAC hD THEN NO_TAC) THEN
       REWRITE_TAC defs THEN PURE_GEN_RING_TAC;
       DISCH_THEN ACCEPT_TAC]) g;;

(* ------------------------------------------------------------------------- *)
(* The second ideal identity. If P + Q = (x3,y3) is affine and the line      *)
(* through P and Q (tangent if P = Q) is Y - y1 = l * (X - x1), then         *)
(*                                                                           *)
(*      <Y - y1 - l * (X - x1)> * I_{P+Q} = <X - x3> * I_P * I_Q.            *)
(*                                                                           *)
(* Both sides are given by explicit generators. Membership of each generator *)
(* in the other side uses explicit coefficients (found and checked by CAS),  *)
(* reduced to ring identities modulo the curve equation using the solved     *)
(* forms of y2, a4 and a6 from EC_SLOPE_PARAMETRIZE, with an inverse e of    *)
(* x2 - x1 (chord) or of W_Y(P) (tangent).                                   *)
(* ------------------------------------------------------------------------- *)

let EC_IDEAL_ADD_PRODUCT =
  let RR = `R:(((1->num)->A)#((1->num)->A))ring` in
  let RADD a b = list_mk_icomb "ring_add" [RR;a;b]
  and RSUB a b = list_mk_icomb "ring_sub" [RR;a;b]
  and RMUL a b = list_mk_icomb "ring_mul" [RR;a;b]
  and RNEG a = list_mk_icomb "ring_neg" [RR;a]
  and R0 = list_mk_icomb "ring_0" [RR] and R1 = list_mk_icomb "ring_1" [RR]
  and EC c = mk_comb(`ec_const (f:A ring)`,mk_var(c,`:A`)) in
  let XM c = RSUB `ec_X (f:A ring)` (EC c) and EL = EC "l" and EE = EC "e" in
  let LL = RSUB (RSUB `ec_Y (f:A ring)` (EC "y1")) (RMUL EL (XM "x1"))
  and AL = RADD (EC "a1") EL in
  let QQ = RADD (RSUB (RADD (RSUB `ec_X (f:A ring)` (RMUL (EC "a1") EL))
                            (EC "a2"))
                      (list_mk_icomb "ring_pow" [RR;EL;`2`]))
                (RMUL (list_mk_icomb "ring_of_num" [RR;`2`]) (EC "x1")) in
  let HH1 = RMUL LL (XM "x3") in
  let BB = [RMUL EE (RADD (RMUL EL EL) (RADD (RMUL (EC "a1") EL) (XM "x3")));
            RNEG (RMUL EE (EC "a1")); R0; RNEG EE] in
  prove
 (`!f a1 a2 a3 a4 a6 x1 y1 x2 y2 x3 y3:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ~(x1 = x2 /\
          ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
          ring_0 f) /\
        ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3)
        ==> ?l. l IN ring_carrier f /\
                let R = ec_coordinate_ring(f,a1,a2,a3,a4,a6) in
                ideal_prod R
                 {ring_sub R (ring_sub R (ec_Y f) (ec_const f y1))
                             (ring_mul R (ec_const f l)
                                         (ring_sub R (ec_X f)
                                            (ec_const f x1)))}
                 (ec_ideal(f,a1,a2,a3,a4,a6) (SOME(x3,y3))) =
                ideal_prod R {ring_sub R (ec_X f) (ec_const f x3)}
                 (ideal_prod R (ec_ideal(f,a1,a2,a3,a4,a6) (SOME(x1,y1)))
                                  (ec_ideal(f,a1,a2,a3,a4,a6) (SOME(x2,y2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3:A,y3)` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  EXISTS_TAC `l:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`; `l:A`]
    EC_SLOPE_PARAMETRIZE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && type_of(lhs(concl th)) = `:A` &&
    can (term_match [] `ring_add f (ring_pow f y 2) (ring_add f a b):A =
                        ring_add f (ring_pow f x 3) c`) (concl th)))) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `R = ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)` THEN
  REWRITE_TAC[ec_ideal] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[check
    (fun th -> is_eq(concl th) && is_var(rhs(concl th)) &&
               name_of(rhs(concl th)) = "R") th]) THEN
  ABBREV_TAC `x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                            (ring_add f a2 (ring_add f x1 (x2:A)))` THEN
  ABBREV_TAC `y3 = ring_sub f
                    (ring_neg f (ring_add f (ring_mul f (ring_add f l a1) x3)
                                            (ring_sub f y1 (ring_mul f l x1))))
                    (a3:A)` THEN
  SUBGOAL_THEN `(x3:A) IN ring_carrier f /\ (y3:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["y3"; "x3"] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_const f x1 IN ring_carrier R /\ ec_const f y1 IN ring_carrier R /\
    ec_const f x2 IN ring_carrier R /\ ec_const f y2 IN ring_carrier R /\
    ec_const f x3 IN ring_carrier R /\ ec_const f y3 IN ring_carrier R /\
    ec_const f l IN ring_carrier R /\
    ec_const f a1 IN ring_carrier R /\
    ec_const f a2 IN ring_carrier R /\ ec_const f a3 IN ring_carrier R /\
    ec_const f a4 IN ring_carrier R /\
    ec_const (f:A ring) a6 IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun tm -> TRANSFER_TAC
       `ring_monomorphism (f,R) (ec_const (f:A ring))` tm THEN DISCH_TAC)
   [`ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                (ring_add f a2 (ring_add f x1 (x2:A))) = x3`;
    `ring_sub f
      (ring_neg f (ring_add f (ring_mul f (ring_add f l a1) x3)
                              (ring_sub f y1 (ring_mul f l x1))))
      (a3:A) = y3`;
    `(y2:A) = ring_add f y1 (ring_mul f l (ring_sub f x2 x1))`;
    `(a4:A) = ring_sub f
              (ring_add f (ring_mul f l (ring_add f y1 y2))
                (ring_add f (ring_mul f a1 (ring_add f y1 (ring_mul f l x2)))
                            (ring_mul f a3 l)))
              (ring_add f
                (ring_add f (ring_pow f x1 2)
                  (ring_add f (ring_mul f x1 x2) (ring_pow f x2 2)))
                (ring_mul f a2 (ring_add f x1 x2)))`;
    `(a6:A) = ring_sub f
              (ring_add f (ring_pow f y1 2)
                (ring_add f (ring_mul f a1 (ring_mul f x1 y1))
                            (ring_mul f a3 y1)))
              (ring_add f (ring_pow f x1 3)
                (ring_add f (ring_mul f a2 (ring_pow f x1 2))
                            (ring_mul f a4 x1)))`] THEN
  RING_SUBTERMS_CARRIER_TAC THEN
  MEMBERSHIP_SIMP_TAC[IDEAL_PROD_IDEAL_GENERATED; INSERT_SUBSET;
                      EMPTY_SUBSET; RING_SUB; RING_MUL] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ideal_prod] THEN
  MEMBERSHIP_SIMP_TAC[IDEAL_PROD_SING_GENERATED;
                      INSERT_SUBSET; EMPTY_SUBSET; RING_SUB; RING_MUL;
                      RING_SETMUL] THEN
  REWRITE_TAC[RING_SETMUL_INSERT; RING_SETMUL_EMPTY; IMAGE_CLAUSES;
              UNION_EMPTY; INSERT_UNION_EQ] THEN
  MATCH_MP_TAC IDEAL_GENERATED_EQ_GENERATORS THEN
  RING_SUBTERMS_CARRIER_TAC THEN
  MEMBERSHIP_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_MUL; RING_SUB] THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `x1:A = x2` THENL
     [(* Tangent case: invert d = W_Y(P) = 2 * y1 + a1 * x1 + a3 *)
      SUBGOAL_THEN `y2:A = y1` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `~(ring_add f (ring_mul f (ring_of_num f 2) y1)
                     (ring_add f (ring_mul f a1 x1) (a3:A)) = ring_0 f)`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `~(x1 = x2 /\
            ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
            ring_0 (f:A ring))` THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
          (fun th -> concl th = `x1:A = x2`)) THEN
        MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN PURE_GEN_RING_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
        (fun th -> concl th = `x1:A = x2`)) THEN
      ABBREV_TAC `d = ring_add f (ring_mul f (ring_of_num f 2) y1)
                                 (ring_add f (ring_mul f a1 x1) (a3:A))` THEN
      SUBGOAL_THEN `(d:A) IN ring_carrier f` ASSUME_TAC THENL
       [EXPAND_TAC "d" THEN RING_CARRIER_TAC; ALL_TAC] THEN
      ABBREV_TAC `e = ring_inv f (d:A)` THEN
      SUBGOAL_THEN `(e:A) IN ring_carrier f /\ ring_mul f d e = ring_1 f`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "e" THEN ASM_SIMP_TAC[RING_INV; RING_MUL_RINV; FIELD_UNIT];
        ALL_TAC] THEN
      SUBGOAL_THEN `ec_const f d IN ring_carrier R /\
                    ec_const (f:A ring) e IN ring_carrier R`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY (fun tm -> TRANSFER_TAC
           `ring_monomorphism (f,R) (ec_const (f:A ring))` tm THEN DISCH_TAC)
       [`ring_add f (ring_mul f (ring_of_num f 2) y1)
                    (ring_add f (ring_mul f a1 x1) (a3:A)) = d`;
        `ring_mul f d e = ring_1 (f:A ring)`] THEN
      CONJ_TAC THENL
       [IDEAL_COMB_TAC BB (EC_CERT_TAC RR (RMUL EE QQ) (RNEG HH1));
        IDEAL_COMB_TAC
         [RSUB R1 (RMUL AL (hd BB)); RNEG (RMUL AL (el 1 BB)); R0;
          RNEG (RMUL AL (el 3 BB))]
         (EC_CERT_TAC RR (RSUB R1 (RMUL AL (RMUL EE QQ))) (RMUL AL HH1))];
      (* Chord case: invert d = x2 - x1 *)
      ABBREV_TAC `d = ring_sub f x2 (x1:A)` THEN
      SUBGOAL_THEN `~(d:A = ring_0 f) /\ d IN ring_carrier f`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB_EQ_0; RING_SUB] THEN
        UNDISCH_TAC `~(x1:A = x2)` THEN MESON_TAC[];
        ALL_TAC] THEN
      ABBREV_TAC `e = ring_inv f (d:A)` THEN
      SUBGOAL_THEN `(e:A) IN ring_carrier f /\ ring_mul f d e = ring_1 f`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "e" THEN ASM_SIMP_TAC[RING_INV; RING_MUL_RINV; FIELD_UNIT];
        ALL_TAC] THEN
      SUBGOAL_THEN `ec_const f d IN ring_carrier R /\
                    ec_const (f:A ring) e IN ring_carrier R`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY (fun tm -> TRANSFER_TAC
           `ring_monomorphism (f,R) (ec_const (f:A ring))` tm THEN DISCH_TAC)
       [`ring_sub f x2 (x1:A) = d`; `ring_mul f d e = ring_1 (f:A ring)`] THEN
      CONJ_TAC THENL
       [IDEAL_COMB_TAC [R0; EE; RNEG EE; R0] (EC_CERT_TAC RR R0 (RNEG HH1));
        IDEAL_COMB_TAC [R1; RNEG (RMUL AL EE); RMUL AL EE; R0]
         (EC_CERT_TAC RR R1 (RMUL AL HH1))]];
    (* The other direction is uniform in the two cases *)
    REPEAT CONJ_TAC THENL
     [IDEAL_COMB_TAC [AL; R1] EC_SUBST_RING_TAC;
      IDEAL_COMB_TAC [RADD (XM "x1") (RMUL EL AL); EL] EC_SUBST_RING_TAC;
      IDEAL_COMB_TAC [RADD (XM "x2") (RMUL EL AL); EL] EC_SUBST_RING_TAC;
      IDEAL_COMB_TAC
       [RADD LL (RADD (RMUL EL (XM "x2"))
                  (RADD (RMUL EL (XM "x1")) (RMUL (RMUL EL EL) AL)));
        RMUL EL EL] EC_SUBST_RING_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The two kinds of generator used above are nonzero in the coordinate ring. *)
(* ------------------------------------------------------------------------- *)

let EC_COORDINATE_RING_NONZERO = prove
 (`!f a1 a2 a3 a4 a6 x y l:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\ l IN ring_carrier f
        ==> ~(ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                (ec_X f) (ec_const f x) =
              ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))) /\
            ~(ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
               (ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                  (ec_Y f) (ec_const f y))
               (ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                  (ec_const f l)
                  (ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                     (ec_X f) (ec_const f x))) =
              ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_var f one IN ring_carrier(poly_ring f (:1)) /\
    poly_const f (x:A) IN ring_carrier(poly_ring f (:1)) /\
    poly_const f y IN ring_carrier(poly_ring f (:1)) /\
    poly_const f l IN ring_carrier(poly_ring f (:1)) /\
    poly_0 f IN ring_carrier(poly_ring f (:1)) /\
    poly_1 f IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_CONST; POLY_VAR; IN_UNIV; POLY_0_1_IN_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_1(poly_ring f (:1)) = ring_0(poly_ring (f:A ring) (:1)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN;
                  integral_domain];
    ALL_TAC] THEN
  REWRITE_TAC[ec_coordinate_ring; ec_X; ec_Y; ec_const] THEN
  ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; RING_SUB; RING_MUL; PAIR_EQ] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THENL
   [DISJ1_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `poly_deg (f:A ring):((1->num)->A)->num`) THEN
    REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_X_MINUS_A o
      lhand o rand o snd) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN ARITH_TAC;
    DISJ2_TAC THEN
    REWRITE_TAC[GSYM(ISPECL [`f:A ring`; `(:1)`]
                 (CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)));
                GSYM(ISPECL [`f:A ring`; `(:1)`]
                 (CONJUNCT1(CONJUNCT2(CONJUNCT2 POLY_RING_CLAUSES))))] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN PURE_GEN_RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The ideal of an affine point is not in the class of the unit ideal, and   *)
(* no point ideal is zero.                                                   *)
(* ------------------------------------------------------------------------- *)

let EC_IDEAL_CLASS_CARRIER = prove
 (`!f a1 a2 a3 a4 a6 p:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) IN
        ideal_class (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                    (ec_ideal(f,a1,a2,a3,a4,a6) p)
        ==> p = NONE`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_ideal(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))`]
    IDEAL_CLASS_PRINCIPAL) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_EC_COORDINATE_RING; principal_ideal] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  X_GEN_TAC `g:((1->num)->A)#((1->num)->A)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `g:((1->num)->A)#((1->num)->A)`]
    EC_IDEAL_NOT_PRINCIPAL) THEN
  ASM_REWRITE_TAC[]);;

let EC_IDEAL_NONZERO = prove
 (`!f a1 a2 a3 a4 a6 p:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ~(ec_ideal(f,a1,a2,a3,a4,a6) p =
              {ring_0(ec_coordinate_ring(f,a1,a2,a3,a4,a6))})`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_ideal] THEN
  CONJ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      INTEGRAL_DOMAIN_EC_COORDINATE_RING) THEN
    ASM_REWRITE_TAC[] THEN
    MESON_TAC[INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING; trivial_ring];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[ec_curve] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`; `x:A`] EC_COORDINATE_RING_NONZERO) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_COORDINATE_RING_ELEMENTS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (ec_X f)
               (ec_const f (x:A))` o
     REWRITE_RULE[EXTENSION] o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[IN_SING] THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_SUB; IN_INSERT]]);;

(* ------------------------------------------------------------------------- *)
(* Hence the class of I_{P+Q} is the class of I_P * I_Q for all P and Q.     *)
(* ------------------------------------------------------------------------- *)

let EC_IDEAL_CLASS_ADD = prove
 (`!f a1 a2 a3 a4 a6 p q:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_points(f,a1,a2,a3,a4,a6) p /\ ec_points(f,a1,a2,a3,a4,a6) q
        ==> ideal_prod (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
              (ec_ideal(f,a1,a2,a3,a4,a6) p) (ec_ideal(f,a1,a2,a3,a4,a6) q)
            IN ideal_class (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                 (ec_ideal(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    INTEGRAL_DOMAIN_EC_COORDINATE_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `p:(A#A)option = NONE` THENL
   [ASM_REWRITE_TAC[ec_add; ec_ideal] THEN
    ASM_SIMP_TAC[IDEAL_PROD_CARRIER_LEFT; RING_IDEAL_EC_IDEAL;
                 IDEAL_CLASS_REFL; EC_IDEAL_NONZERO; EC_POINTS_IMP_CURVE];
    ALL_TAC] THEN
  ASM_CASES_TAC `q:(A#A)option = NONE` THENL
   [ASM_REWRITE_TAC[ec_add; ec_ideal] THEN
    ASM_SIMP_TAC[IDEAL_PROD_CARRIER; RING_IDEAL_EC_IDEAL;
                 IDEAL_CLASS_REFL; EC_IDEAL_NONZERO; EC_POINTS_IMP_CURVE];
    ALL_TAC] THEN
  MP_TAC(ISPEC `p:(A#A)option` (cases "option")) THEN
  MP_TAC(ISPEC `q:(A#A)option` (cases "option")) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A` SUBST_ALL_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `y1:A` SUBST_ALL_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP EC_POINTS_IMP_CURVE o
    check (fun th -> concl th =
      `ec_points(f:A ring,a1,a2,a3,a4,a6) (SOME(x1,y1))`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP EC_POINTS_IMP_CURVE o
    check (fun th -> concl th =
      `ec_points(f:A ring,a1,a2,a3,a4,a6) (SOME(x2,y2))`)) THEN
  ASM_CASES_TAC
   `x1 = x2 /\
    ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
    ring_0 (f:A ring)` THENL
   [SUBGOAL_THEN
     `ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2:A,y2)) = NONE`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[EC_ADD_EQ_NONE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `SOME(x2:A,y2) = ec_neg(f,a1,a2,a3,a4,a6) (SOME(x1,y1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
        (fun th -> concl th = `x1:A = x2`)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
         rhs(concl th) = `ring_0 (f:A ring)`)) THEN
      PURE_GEN_RING_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[EC_IDEAL_NEG_PRODUCT] THEN REWRITE_TAC[ec_ideal] THEN
    MATCH_MP_TAC IDEAL_CLASS_SYM THEN MATCH_MP_TAC PRINCIPAL_IDEAL_CLASS THEN
    REWRITE_TAC[PRINCIPAL_IDEAL_IDEAL_GENERATED_SING;
                IDEAL_GENERATED_EQ_0] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x1:A`; `y1:A`; `x1:A`] EC_COORDINATE_RING_NONZERO) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x2:A`; `y2:A`; `x2:A`] EC_COORDINATE_RING_NONZERO) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_COORDINATE_RING_ELEMENTS) THEN
    ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x3 y3:A.
      ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2:A,y2))`
      (cases "option")) THEN
    ASM_REWRITE_TAC[EC_ADD_EQ_NONE; EXISTS_PAIR_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`] EC_CURVE_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`]
    EC_IDEAL_ADD_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_IDEAL_CLASS] THEN
  ASM_SIMP_TAC[RING_IDEAL_EC_IDEAL; RING_IDEAL_IDEAL_PROD; IDEAL_PROD_EQ_ZERO;
               EC_IDEAL_NONZERO] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `l:A`] EC_COORDINATE_RING_NONZERO) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x3:A`; `y3:A`; `l:A`] EC_COORDINATE_RING_NONZERO) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_const f x1 IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    ec_const f y1 IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    ec_const f x3 IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) /\
    ec_const f l IN ring_carrier(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
      (ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
         (ec_Y f) (ec_const f y1))
      (ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
         (ec_const f l)
         (ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
            (ec_X f) (ec_const f (x1:A)))) IN
    ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
      (ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
         (ec_Y f) (ec_const f y1))
      (ring_mul (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
         (ec_const f l)
         (ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6))
            (ec_X f) (ec_const f (x1:A))))`;
    `ring_sub (ec_coordinate_ring(f,a1,a2,a3,a4,a6)) (ec_X f)
              (ec_const f (x3:A))`] THEN
  ASM_SIMP_TAC[IDEAL_PROD_IDEAL_GENERATED_LEFT; SING_SUBSET;
               IDEAL_PROD_SUBSET_CARRIER; RING_IDEAL_IMP_SUBSET;
               RING_IDEAL_EC_IDEAL; RING_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Associativity, by transfer from the ideal classes, and the group law.     *)
(* ------------------------------------------------------------------------- *)

let EC_ADD_ASSOC = prove
 (`!f a1 a2 a3 a4 a6 p q r:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_points(f,a1,a2,a3,a4,a6) p /\ ec_points(f,a1,a2,a3,a4,a6) q /\
        ec_points(f,a1,a2,a3,a4,a6) r
        ==> ec_add(f,a1,a2,a3,a4,a6) p (ec_add(f,a1,a2,a3,a4,a6) q r) =
            ec_add(f,a1,a2,a3,a4,a6) (ec_add(f,a1,a2,a3,a4,a6) p q) r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_points(f:A ring,a1,a2,a3,a4,a6)`; `NONE:(A#A)option`;
    `ec_neg(f:A ring,a1,a2,a3,a4,a6)`; `ec_add(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_ideal(f:A ring,a1,a2,a3,a4,a6)`] IDEAL_CLASS_TRANSFER) THEN
  REWRITE_TAC[ISPEC `ec_points(f:A ring,a1,a2,a3,a4,a6)` IN] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_EC_COORDINATE_RING; EC_POINTS_NEG;
                 EC_POINTS_ADD; RING_IDEAL_EC_IDEAL; EC_IDEAL_CLASS_ADD;
                 EC_IDEAL_NONZERO; EC_POINTS_IMP_CURVE; EC_ADD_NEG;
                 EC_ADD_NEG_EQ_NONE] THEN
    REWRITE_TAC[ec_points; ec_ideal] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_IDEAL_CLASS_CARRIER) THEN
      ASM_SIMP_TAC[EC_POINTS_IMP_CURVE];
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x:(A#A)option`; `y:(A#A)option`] EC_ADD_NEG_EQ_NONE) THEN
      ASM_SIMP_TAC[EC_POINTS_IMP_CURVE]];
    ASM_SIMP_TAC[]]);;

let EC_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> group_carrier(ec_group(f,a1,a2,a3,a4,a6)) =
            ec_points(f,a1,a2,a3,a4,a6) /\
            group_id(ec_group(f,a1,a2,a3,a4,a6)) = NONE /\
            group_inv(ec_group(f,a1,a2,a3,a4,a6)) = ec_neg(f,a1,a2,a3,a4,a6) /\
            group_mul(ec_group(f,a1,a2,a3,a4,a6)) = ec_add(f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_carrier; group_id; group_inv; group_mul; GSYM PAIR_EQ] THEN
  REWRITE_TAC[ec_group; GSYM(CONJUNCT2 group_tybij)] THEN
  REWRITE_TAC[IN; ec_add] THEN
  ASM_SIMP_TAC[EC_POINTS_NEG; EC_POINTS_ADD; EC_ADD_ASSOC; ec_points] THEN
  ASM_SIMP_TAC[EC_ADD_NEG; EC_ADD_LNEG; EC_POINTS_IMP_CURVE]);;

let ABELIAN_EC_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> abelian_group(ec_group(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[abelian_group; EC_GROUP; IN] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EC_ADD_SYM THEN ASM_SIMP_TAC[EC_POINTS_IMP_CURVE]);;

(* ------------------------------------------------------------------------- *)
(* A singular point forces the discriminant to vanish: substituting the      *)
(* solved forms of a3, a4 and a6 from W_Y = 0, W_X = 0 and W = 0 makes the   *)
(* discriminant identically zero. So when Delta <> 0 all points are          *)
(* nonsingular and the group is the whole curve.                             *)
(* ------------------------------------------------------------------------- *)

let EC_SINGULAR_DISC = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x:A,y))` THEN
  ASM_REWRITE_TAC[ec_points] THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[ec_curve] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `a3 = ring_neg f (ring_add f (ring_mul f (ring_of_num f 2) y)
                                (ring_mul f a1 x)) /\
    a4 = ring_sub f (ring_mul f a1 y)
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                      (ring_mul f (ring_of_num f 2) (ring_mul f a2 x))) /\
    a6 = ring_sub f
          (ring_add f (ring_pow f y 2)
            (ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y)))
          (ring_add f (ring_pow f x 3)
            (ring_add f (ring_mul f a2 (ring_pow f x 2))
                        (ring_mul f a4 (x:A))))`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(FIRST_X_ASSUM(MP_TAC o check
      (fun th -> is_eq(concl th)))) THEN PURE_GEN_RING_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
      MAP_EVERY SUBST1_TAC (rev(CONJUNCTS th))) THEN
    RING_TAC]);;

let EC_POINTS_NONSINGULAR = prove
 (`!f a1 a2 a3 a4 a6 p:(A#A)option.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_nonsingular(f,a1,a2,a3,a4,a6)
        ==> (ec_points(f,a1,a2,a3,a4,a6) p <=> ec_curve(f,a1,a2,a3,a4,a6) p)`,
  REWRITE_TAC[ec_nonsingular] THEN REPEAT STRIP_TAC THEN
  EQ_TAC THEN ASM_SIMP_TAC[EC_POINTS_IMP_CURVE] THEN
  SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_points] THEN
  ASM_SMT_TAC[EC_SINGULAR_DISC; ec_points]);;

let EC_GROUP_NONSINGULAR = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_nonsingular(f,a1,a2,a3,a4,a6)
        ==> group_carrier(ec_group(f,a1,a2,a3,a4,a6)) =
            ec_curve(f,a1,a2,a3,a4,a6)`,
  SIMP_TAC[EC_GROUP; FUN_EQ_THM; EC_POINTS_NONSINGULAR]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecgroup_iface;;
type_invention_error := ellport_ecgroup_tie;;
