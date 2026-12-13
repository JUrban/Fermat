(* ========================================================================= *)
(* Mod 3 and mod 5 reducibility and X_0(15): a semistable elliptic curve     *)
(* over Q has E[3] or E[5] irreducible.                                      *)
(*                                                                           *)
(*   psi_3 (ec_psi3): a point has order 3 iff psi_3 vanishes at x            *)
(*   (EC_PSI3_TORSION), psi_3 is separable (EC_PSI3_SEPARABLE), no rational  *)
(*   root makes E[3] irreducible (EC_GALOIS_IRREDUCIBLE_THREE_OF_PSI3), and  *)
(*   a reducible E[3] gives j = (u+27)(u+3)^3/u (EC_HAUPTMODUL_THREE)        *)
(*   the kernel quadratic of a point of order 5 (EC_FIVE_KERNEL_QUADRATIC)   *)
(*   and the hauptmodul j = (v^2+10v+5)^3/v of a reducible E[5]              *)
(*   (EC_HAUPTMODUL_FIVE_OF_KERNEL, EC_HAUPTMODUL_FIVE)                      *)
(*   the rational points of 15a1 = X_0(15) (FIFTEEN_A1_POINTS, through the   *)
(*   2-isogeny to the curve of W15_POINTS), the birational map from the      *)
(*   hauptmodul curve (FIFTEEN_BIRATIONAL) and the four 15-isogeny           *)
(*   j-invariants (FIFTEEN_ISOGENY_J, EC_FIFTEEN_ISOGENY_CLASSIFICATION)     *)
(*   semistable curves: E[3] or E[5] is irreducible                          *)
(*   (EC_MOD_THREE_OR_FIVE_IRREDUCIBLE)                                      *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecgalq2.ml";;
needs "Elliptic/mazur2.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecthreefive_iface = !the_interface;;
let ellport_ecthreefive_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions: psi_3 and its derivative.                                    *)
(* ------------------------------------------------------------------------- *)

(* The 3-division polynomial psi_3 = 3x^4 + b2 x^3 + 3 b4 x^2 + 3 b6 x + b8  *)
(* and its derivative.                                                       *)

let ec_psi3 = new_definition
 `ec_psi3 (f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x:A) =
        ring_add f
         (ring_add f
           (ring_add f
             (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 4))
                         (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6))
                                     (ring_pow f x 3)))
             (ring_mul f (ring_of_num f 3)
               (ring_mul f (ec_b4(f,a1,a2,a3,a4,a6)) (ring_pow f x 2))))
           (ring_mul f (ring_of_num f 3)
             (ring_mul f (ec_b6(f,a1,a2,a3,a4,a6)) x)))
         (ec_b8(f,a1,a2,a3,a4,a6))`;;

let ec_psi3_deriv = new_definition
 `ec_psi3_deriv (f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x:A) =
        ring_add f
         (ring_add f
           (ring_add f (ring_mul f (ring_of_num f 12) (ring_pow f x 3))
                       (ring_mul f (ring_of_num f 3)
                          (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6))
                                      (ring_pow f x 2))))
           (ring_mul f (ring_of_num f 6)
             (ring_mul f (ec_b4(f,a1,a2,a3,a4,a6)) x)))
         (ring_mul f (ring_of_num f 3) (ec_b6(f,a1,a2,a3,a4,a6)))`;;

(* ------------------------------------------------------------------------- *)
(* psi_3, 3-torsion and the hauptmodul of X_0(3).                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* On the curve, psi_3 = (a2 + 3x) W_Y^2 + a1 W_X W_Y - W_X^2 with           *)
(* W_Y = 2y + a1 x + a3 and W_X = a1 y - 3x^2 - 2 a2 x - a4, so at a point   *)
(* of order 2 (W_Y = 0) psi_3 = -W_X^2 is nonzero for a nonsingular point.   *)
(* ------------------------------------------------------------------------- *)

let HTR_PSI3_TWO_TORSION = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ring_add f (ring_mul f (ring_of_num f 2) y)
                   (ring_add f (ring_mul f a1 x) a3) = ring_0 f
        ==> ~(ec_psi3(f,a1,a2,a3,a4,a6) x = ring_0 f)`,
  REWRITE_TAC[ec_points; ec_curve] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_pow f
     (ring_sub f (ring_mul f a1 y)
       (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x))
                      a4))) 2 = ring_0 (f:A ring)`
  MP_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    REWRITE_TAC[ec_psi3; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `ring_sub f (ring_mul f a1 y)
       (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x))
                      a4)):A`;
    `2`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ARITH_EQ]] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ring_mul f a1 y:A`;
    `ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
          (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x))
                      a4):A`] RING_SUB_EQ_0) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN RING_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Away from 2-torsion, with l the tangent slope, x(2P) = x(P) iff          *)
(* psi_3 = 0: (x(2P) - x(P)) W_Y^2 = -psi_3 on the curve.                    *)
(* ------------------------------------------------------------------------- *)

let HTR_DOMAIN_CANCEL = prove
 (`!f a b c d:A.
        integral_domain f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\ ~(c = ring_0 f) /\
        ring_mul f (ring_sub f a b) (ring_pow f c 2) = ring_neg f d
        ==> (a = b <=> d = ring_0 f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `d:A`] RING_NEG_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_POW;
               INTEGRAL_DOMAIN_POW_EQ_0; RING_SUB_EQ_0; ARITH_EQ]);;

let HTR_PSI3_SLOPE = prove
 (`!f a1 a2 a3 a4 a6 x y l:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\ l IN ring_carrier f /\
        ~(ring_add f (ring_mul f (ring_of_num f 2) y)
                     (ring_add f (ring_mul f a1 x) a3) = ring_0 f) /\
        ring_mul f l (ring_add f (ring_mul f (ring_of_num f 2) y)
                                 (ring_add f (ring_mul f a1 x) a3)) =
        ring_sub f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                     (ring_add f (ring_mul f (ring_of_num f 2)
                                             (ring_mul f a2 x)) a4))
         (ring_mul f a1 y)
        ==> (ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                        (ring_add f a2 (ring_add f x x)) = x <=>
             ec_psi3(f,a1,a2,a3,a4,a6) x = ring_0 f)`,
  REWRITE_TAC[ec_curve] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HTR_DOMAIN_CANCEL THEN
  EXISTS_TAC `ring_add f (ring_mul f (ring_of_num f 2) y)
                         (ring_add f (ring_mul f a1 x) a3):A` THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[ec_psi3; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* 2P = -P iff psi_3(x(P)) = 0, for a nonsingular affine point P.            *)
(* ------------------------------------------------------------------------- *)

let HTR_PSI3_DOUBLE = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> (ec_add(f,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y)) =
             ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y)) <=>
             ec_psi3(f,a1,a2,a3,a4,a6) x = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
  ASM_CASES_TAC
   `ring_add f (ring_mul f (ring_of_num f 2) y)
               (ring_add f (ring_mul f a1 x) a3) = ring_0 (f:A ring)`
  THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`] HTR_PSI3_TWO_TORSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_add f y (ring_add f y (ring_add f (ring_mul f a1 x) a3)) =
      ring_0 (f:A ring)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_add f (ring_mul f (ring_of_num f 2) y)
                   (ring_add f (ring_mul f a1 x) a3) = ring_0 (f:A ring)` THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      ASM_REWRITE_TAC[ec_add; ec_neg; option_DISTINCT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_add f y (ring_add f y (ring_add f (ring_mul f a1 x) a3)) =
      ring_0 (f:A ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `~(ring_add f (ring_mul f (ring_of_num f 2) y)
                   (ring_add f (ring_mul f a1 x) a3) = ring_0 (f:A ring))` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_add; ec_neg] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN
   `ring_div f
     (ring_sub f
       (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                   (ring_add f (ring_mul f (ring_of_num f 2)
                                           (ring_mul f a2 x)) a4))
       (ring_mul f a1 y))
     (ring_add f (ring_mul f (ring_of_num f 2) y)
                 (ring_add f (ring_mul f a1 x) a3)) IN ring_carrier f /\
    ring_mul f
     (ring_div f
       (ring_sub f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                     (ring_add f (ring_mul f (ring_of_num f 2)
                                             (ring_mul f a2 x)) a4))
         (ring_mul f a1 y))
       (ring_add f (ring_mul f (ring_of_num f 2) y)
                   (ring_add f (ring_mul f a1 x) a3)))
     (ring_add f (ring_mul f (ring_of_num f 2) y)
                 (ring_add f (ring_mul f a1 x) a3)) =
    ring_sub f
     (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                 (ring_add f (ring_mul f (ring_of_num f 2)
                                         (ring_mul f a2 x)) a4))
     (ring_mul f a1 (y:A))`
  MP_TAC THENL
   [CONJ_TAC THENL
     [RING_CARRIER_TAC;
      MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN RING_CARRIER_TAC];
    ALL_TAC] THEN
  SPEC_TAC
   (`ring_div f
     (ring_sub f
       (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                   (ring_add f (ring_mul f (ring_of_num f 2)
                                           (ring_mul f a2 x)) a4))
       (ring_mul f a1 y))
     (ring_add f (ring_mul f (ring_of_num f 2) y)
                 (ring_add f (ring_mul f a1 x) (a3:A)))`,`l:A`) THEN
  X_GEN_TAC `l:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `l:A`] HTR_PSI3_SLOPE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ec_curve]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The target: 3P = O iff psi_3(x) = 0.                                      *)
(* ------------------------------------------------------------------------- *)

let EC_PSI3_TORSION = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) 3 = NONE <=>
             ec_psi3(f,a1,a2,a3,a4,a6) x = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_points(f,a1,a2,a3,a4,a6) (SOME(x:A,y:A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(x:A,y:A)`] EC_POINTS_NONSINGULAR) THEN
    ASM_REWRITE_TAC[ec_nonsingular];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] HTR_PSI3_DOUBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[num_CONV `3`; group_pow] THEN
  SUBGOAL_THEN
   `SOME(x:A,y:A) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_GROUP_CURVE] THEN ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_2] THEN
  MP_TAC(ISPECL [`ec_group(f,a1,a2,a3,a4,a6):((A#A)option)group`;
                 `SOME(x:A,y:A)`;
                 `group_mul (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x:A,y:A))
                            (SOME(x,y))`]
    GROUP_LINV_EQ) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN ASM_SIMP_TAC[EC_GROUP_CURVE] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* psi_3' = 3 (4x^3 + b2 x^2 + 2 b4 x + b6) = 3 W_Y^2 on the curve, so a     *)
(* common root of psi_3 and psi_3' (characteristic not 3) is the abscissa    *)
(* of a 2-torsion point, where psi_3 does not vanish.                        *)
(* ------------------------------------------------------------------------- *)

let EC_PSI3_SEPARABLE = prove
 (`!f a1 a2 a3 a4 a6 x:A.
        algebraically_closed_field f /\ ~(ring_char f = 3) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ x IN ring_carrier f /\
        ec_psi3(f,a1,a2,a3,a4,a6) x = ring_0 f
        ==> ~(ec_psi3_deriv(f,a1,a2,a3,a4,a6) x = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`]
    EC_CURVE_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y:A`) THEN
  SUBGOAL_THEN `~(ring_char(f:A ring) divides 3)` ASSUME_TAC THENL
   [DISCH_TAC THEN MP_TAC PRIME_3 THEN REWRITE_TAC[prime] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_char(f:A ring)` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[RING_CHAR_EQ_1] THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] HTR_PSI3_TWO_TORSION) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(x:A,y:A)`] EC_POINTS_NONSINGULAR) THEN
    ASM_REWRITE_TAC[ec_nonsingular];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_of_num f 3)
      (ring_pow f (ring_add f (ring_mul f (ring_of_num f 2) y)
                              (ring_add f (ring_mul f a1 x) a3)) 2) =
    ring_0 (f:A ring)`
  MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ec_psi3_deriv(f,a1,a2,a3,a4,a6) (x:A) = ring_0 f`;
      `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x:A,y:A))`] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REWRITE_TAC[ec_curve; ec_psi3_deriv; ec_b2; ec_b4; ec_b6] THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ring_of_num f 3:A`;
    `ring_pow f (ring_add f (ring_mul f (ring_of_num f 2) y)
                            (ring_add f (ring_mul f a1 x) a3)) 2:A`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
    CONJ_TAC THEN RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `ring_add f (ring_mul f (ring_of_num f 2) y)
                (ring_add f (ring_mul f a1 x) a3):A`; `2`]
    INTEGRAL_DOMAIN_POW_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* psi_3 commutes with ring homomorphisms.                                   *)
(* ------------------------------------------------------------------------- *)

let HTR_PSI3_MAP = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 x.
        ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\ x IN ring_carrier k
        ==> ec_psi3(k',h a1,h a2,h a3,h a4,h a6) (h x) =
            h(ec_psi3(k,a1,a2,a3,a4,a6) x)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[ec_psi3; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

(* ------------------------------------------------------------------------- *)
(* A subgroup of E[3] other than {O} and E[3] (E[3] of order 9) has order 3, *)
(* so it is {O, P, -P} with psi_3(x(P)) = 0.                                 *)
(* ------------------------------------------------------------------------- *)

let HTR_DIVIDES_9 = prove
 (`!d. d divides 9 ==> d = 1 \/ d = 3 \/ d = 9`,
  GEN_TAC THEN
  MP_TAC(INST [`2`,`k:num`] (SPEC `3` DIVIDES_PRIMEPOW)) THEN
  REWRITE_TAC[PRIME_3] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ARITH_RULE `i <= 2 <=> i = 0 \/ i = 1 \/ i = 2`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let HTR_CARD_3 = prove
 (`!a b c:A. ~(a = b) /\ ~(a = c) /\ ~(b = c) ==> CARD {a,b,c} = 3`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC NUM_REDUCE_CONV);;

let HTR_SUBGROUP_THREE = prove
 (`!(l:B ring) a1 a2 a3 a4 a6 s.
        algebraically_closed_field l /\ ~(ring_char l divides 3) /\
        a1 IN ring_carrier l /\ a2 IN ring_carrier l /\ a3 IN ring_carrier l /\
        a4 IN ring_carrier l /\ a6 IN ring_carrier l /\
        ~(ec_disc(l,a1,a2,a3,a4,a6) = ring_0 l) /\
        s subgroup_of ec_group(l,a1,a2,a3,a4,a6) /\
        s SUBSET ec_tors(l,a1,a2,a3,a4,a6) 3 /\
        ~(s = {NONE}) /\ ~(s = ec_tors(l,a1,a2,a3,a4,a6) 3)
        ==> ?x y. s = {NONE, SOME(x,y),
                       ec_neg(l,a1,a2,a3,a4,a6) (SOME(x,y))} /\
                  ec_curve(l,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                  ec_psi3(l,a1,a2,a3,a4,a6) x = ring_0 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`l:B ring`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`; `3`]
    EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[GSYM ec_tors] THEN CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (s:(B#B)option->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(NONE:(B#B)option) IN s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(l:B ring,a1,a2,a3,a4,a6)`;
                   `s:(B#B)option->bool`] IN_SUBGROUP_ID) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(s:(B#B)option->bool) divides 9` MP_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`; `3`]
      EC_TORS_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subgroup_generated (ec_group(l:B ring,a1,a2,a3,a4,a6))
                          (ec_tors(l,a1,a2,a3,a4,a6) 3)`;
      `s:(B#B)option->bool`] LAGRANGE_THEOREM) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 SUBGROUP_OF_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC o MATCH_MP HTR_DIVIDES_9)
  THENL
   [UNDISCH_TAC `~(s = {NONE:(B#B)option})` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_REWRITE_TAC[SING_SUBSET; CARD_SING];
    ALL_TAC;
    UNDISCH_TAC `~(s = ec_tors(l:B ring,a1,a2,a3,a4,a6) 3)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `?x y:B. SOME(x:B,y) IN (s:(B#B)option->bool)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(s = {NONE:(B#B)option})` THEN
    UNDISCH_TAC `(NONE:(B#B)option) IN s` THEN
    REWRITE_TAC[EXTENSION; IN_SING; NOT_FORALL_THM; EXISTS_OPTION_THM;
                EXISTS_PAIR_THM; option_DISTINCT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x:B`; `y:B`] THEN
  SUBGOAL_THEN
   `ec_curve(l,a1,a2,a3,a4,a6) (SOME(x:B,y:B)) /\
    group_pow (ec_group(l,a1,a2,a3,a4,a6)) (SOME(x,y)) 3 = NONE`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `s SUBSET ec_tors(l:B ring,a1,a2,a3,a4,a6) 3` THEN
    REWRITE_TAC[SUBSET; ec_tors; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_psi3(l,a1,a2,a3,a4,a6) (x:B) = ring_0 l` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`;
                   `x:B`; `y:B`] EC_PSI3_TORSION) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ec_neg(l,a1,a2,a3,a4,a6) (SOME(x:B,y:B)) IN s`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [subgroup_of]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(y = ring_neg l (ring_add l y (ring_add l (ring_mul l a1 x) a3)):B)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`;
                   `x:B`; `y:B`] HTR_PSI3_TWO_TORSION) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`;
                     `SOME(x:B,y:B)`] EC_POINTS_NONSINGULAR) THEN
      ASM_REWRITE_TAC[ec_nonsingular];
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
      UNDISCH_TAC
       `y = ring_neg l (ring_add l y (ring_add l (ring_mul l a1 x) a3)):B` THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
  MATCH_MP_TAC HTR_CARD_3 THEN
  ASM_REWRITE_TAC[ec_neg; GSYM option_DISTINCT; option_INJ; PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The target: if the stable subgroup were {O, P, -P}, x(P) would be fixed   *)
(* by the Galois group, so the image of a rational root of psi_3.            *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_IRREDUCIBLE_THREE_OF_PSI3 = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        (!x. rational x ==> ~(ec_psi3(rational_field,a1,a2,a3,a4,a6) x = &0))
        ==> ec_galois_irreducible (subfield_generated k {},k) I
             (k,h a1,h a2,h a3,h a4,h a6) 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    QGA_RATIONAL_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_char(k:A ring) divides 3)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ec_galois_irreducible] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a1`; `(h:real->A) a2`;
                   `(h:real->A) a3`; `(h:real->A) a4`; `(h:real->A) a6`;
                   `3`] EC_TORSION_CARD) THEN
    ASM_REWRITE_TAC[GSYM ec_tors] THEN STRIP_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `CARD:((A#A)option->bool)->num`) THEN
    ASM_REWRITE_TAC[CARD_SING] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  X_GEN_TAC `s:(A#A)option->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "stab"))) THEN
  MATCH_MP_TAC(TAUT `(~p /\ ~q ==> F) ==> p \/ q`) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a1`; `(h:real->A) a2`;
                 `(h:real->A) a3`; `(h:real->A) a4`; `(h:real->A) a6`;
                 `s:(A#A)option->bool`] HTR_SUBGROUP_THREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier(subfield_generated k {})`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FIXED_FIELD_GALOIS_GROUP) THEN
    REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_FIXED_FIELD] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    REMOVE_THEN "stab" (MP_TAC o SPECL [`g:A->A`; `SOME(x:A,y:A)`]) THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN
    REWRITE_TAC[ec_map; ec_neg; IN_INSERT; NOT_IN_EMPTY; option_DISTINCT;
                option_INJ; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `IMAGE (h:real->A) {x | rational x} =
    ring_carrier(subfield_generated k {})` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x0:real` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`;
                 `ec_psi3(rational_field,a1,a2,a3,a4,a6) x0`]
    RING_MONOMORPHISM_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ec_psi3; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    SUBGOAL_THEN `x0 IN ring_carrier rational_field` MP_TAC THENL
     [ASM_REWRITE_TAC[IN_RATIONAL_FIELD]; ALL_TAC] THEN
    DISCH_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`; `x0:real`]
    HTR_PSI3_MAP) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; IN_RATIONAL_FIELD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `ec_psi3(k,(h:real->A) a1,h a2,h a3,h a4,h a6) x = ring_0 k` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The hauptmodul of X_0(3) from a root x of psi_3 (b-quantities, any model  *)
(* over Q): with D = 6x^2 + b2 x + b4 and N = 18x^2 + 3 b2 x - b2^2 + 27 b4, *)
(* u = -N/D satisfies u + 27 = (12x + b2)^2/D, u + 3 = c4/D, and            *)
(* (12x + b2)^2 Delta = -N D^3 modulo psi_3 (checked with sympy).            *)
(* If D = 0 then (12x + b2) Delta = 0, so c4 = 0 and u = -3 works.           *)
(* ------------------------------------------------------------------------- *)

let HTR_HAUPT3_FRAC = prove
 (`!u D N e c d.
        ~(D = &0) /\ u * D = --N /\ e * d = --(N * D pow 3) /\
        (u + &27) * D = e /\ (u + &3) * D = c
        ==> (u + &27) * (u + &3) pow 3 * d = c pow 3 * u`,
  CONV_TAC REAL_RING);;

let HTR_HAUPT3_REAL = prove
 (`!x b2 b4 b6 b8 c4 d.
        rational x /\ rational b2 /\ rational b4 /\
        &4 * b8 = b2 * b6 - b4 pow 2 /\
        c4 = b2 pow 2 - &24 * b4 /\
        d = &9 * b2 * b4 * b6 -
            (b2 pow 2 * b8 + &8 * b4 pow 3 + &27 * b6 pow 2) /\
        ~(d = &0) /\
        &3 * x pow 4 + b2 * x pow 3 + &3 * b4 * x pow 2 + &3 * b6 * x + b8 =
        &0
        ==> ?u. rational u /\ ~(u = &0) /\
                (u + &27) * (u + &3) pow 3 * d = c4 pow 3 * u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(&6 * x pow 2 + b2 * x + b4 = &0 ==> (&12 * x + b2) * d = &0) /\
    (&18 * x pow 2 + &3 * b2 * x - b2 pow 2 + &27 * b4 = &0
     ==> (&12 * x + b2) * d = &0) /\
    (&12 * x + b2) pow 2 * d =
    --((&18 * x pow 2 + &3 * b2 * x - b2 pow 2 + &27 * b4) *
       (&6 * x pow 2 + b2 * x + b4) pow 3)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `d = &9 * b2 * b4 * b6 -
                     (b2 pow 2 * b8 + &8 * b4 pow 3 + &27 * b6 pow 2)` THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `&4 * b8 = b2 * b6 - b4 pow 2` THEN
    UNDISCH_TAC
     `&3 * x pow 4 + b2 * x pow 3 + &3 * b4 * x pow 2 + &3 * b6 * x + b8 =
      &0` THEN
    CONV_TAC REAL_RING;
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> lhs(concl th) = `d:real`))]
  THEN
  ASM_CASES_TAC `&6 * x pow 2 + b2 * x + b4 = &0` THENL
   [EXISTS_TAC `-- &3` THEN SIMP_TAC[RATIONAL_CLOSED] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `&12 * x + b2 = &0` MP_TAC THENL
     [MP_TAC(ISPECL [`&12 * x + b2`; `d:real`] REAL_ENTIRE) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `&6 * x pow 2 + b2 * x + b4 = &0` THEN
    UNDISCH_TAC `c4 = b2 pow 2 - &24 * b4` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&18 * x pow 2 + &3 * b2 * x - b2 pow 2 + &27 * b4 = &0)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `&12 * x + b2 = &0` MP_TAC THENL
     [MP_TAC(ISPECL [`&12 * x + b2`; `d:real`] REAL_ENTIRE) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `~(&6 * x pow 2 + b2 * x + b4 = &0)` THEN
    REWRITE_TAC[IMP_IMP] THEN
    UNDISCH_TAC `&18 * x pow 2 + &3 * b2 * x - b2 pow 2 + &27 * b4 = &0` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  EXISTS_TAC
   `--(&18 * x pow 2 + &3 * b2 * x - b2 pow 2 + &27 * b4) /
    (&6 * x pow 2 + b2 * x + b4)` THEN
  REPEAT CONJ_TAC THENL
   [RATIONAL_TAC;
    ASM_REWRITE_TAC[REAL_DIV_EQ_0; REAL_NEG_EQ_0];
    MATCH_MP_TAC HTR_HAUPT3_FRAC THEN
    MAP_EVERY EXISTS_TAC
     [`&6 * x pow 2 + b2 * x + b4`;
      `&18 * x pow 2 + &3 * b2 * x - b2 pow 2 + &27 * b4`;
      `(&12 * x + b2) pow 2`] THEN
    ASM_SIMP_TAC[REAL_DIV_RMUL] THEN
    UNDISCH_TAC `~(&6 * x pow 2 + b2 * x + b4 = &0)` THEN
    UNDISCH_TAC `c4 = b2 pow 2 - &24 * b4` THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The same over rational_field, c4 of an integral model, and the target.    *)
(* ------------------------------------------------------------------------- *)

let HTR_HAUPT3_RAT = prove
 (`!a1 a2 a3 a4 a6 x.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ rational x /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_psi3(rational_field,a1,a2,a3,a4,a6) x = &0
        ==> ?u. rational u /\ ~(u = &0) /\
                (u + &27) * (u + &3) pow 3 *
                ec_disc(rational_field,a1,a2,a3,a4,a6) =
                ec_c4(rational_field,a1,a2,a3,a4,a6) pow 3 * u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC HTR_HAUPT3_REAL THEN
  MAP_EVERY EXISTS_TAC
   [`x:real`; `a1 pow 2 + &4 * a2`; `&2 * a4 + a1 * a3`;
    `a3 pow 2 + &4 * a6`;
    `a1 pow 2 * a6 + &4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 pow 2 -
     a4 pow 2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [RATIONAL_TAC;
    RATIONAL_TAC;
    CONV_TAC REAL_RING;
    REWRITE_TAC[ec_c4; ec_b2; ec_b4; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS] THEN
    CONV_TAC REAL_RING;
    REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS] THEN
    CONV_TAC REAL_RING;
    UNDISCH_TAC `ec_psi3(rational_field,a1,a2,a3,a4,a6) x = &0` THEN
    REWRITE_TAC[ec_psi3; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS] THEN
    CONV_TAC REAL_RING]);;

let HTR_C4_MAP = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6.
        ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ec_c4(k',h a1,h a2,h a3,h a4,h a6) =
            h(ec_c4(k,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

let HTR_C4_INT = prove
 (`!A1 A2 A3 A4 A6.
        ec_c4(rational_field,real_of_int A1,real_of_int A2,real_of_int A3,
              real_of_int A4,real_of_int A6) =
        real_of_int(ec_c4(integer_ring,A1,A2,A3,A4,A6))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM RATIONAL_FIELD_OF_INT] THEN
  MP_TAC(ISPECL [`integer_ring`; `rational_field`;
                 `ring_of_int rational_field`;
                 `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`]
    HTR_C4_MAP) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING; IN_UNIV]);;

let EC_HAUPTMODUL_THREE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ~ec_galois_irreducible (subfield_generated k {},k)
         I
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
         3
        ==> ?u. rational u /\ ~(u = &0) /\
                (u + &27) * (u + &3)
                 pow
                 3
                 *
                 real_of_int(ec_disc(integer_ring,A1,A2,A3,A4,A6)) =
                real_of_int(ec_c4(integer_ring,A1,A2,A3,A4,A6)) pow 3 * u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RATIONAL_FIELD_EMBEDDING_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(ec_disc(rational_field,real_of_int A1,real_of_int A2,real_of_int A3,
              real_of_int A4,real_of_int A6) = &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QGF_DISC_INT; GSYM int_of_num_th; GSYM int_eq] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int A1`; `real_of_int A2`;
                 `real_of_int A3`; `real_of_int A4`; `real_of_int A6`]
    EC_GALOIS_IRREDUCIBLE_THREE_OF_PSI3) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`real_of_int A1`; `real_of_int A2`; `real_of_int A3`;
                 `real_of_int A4`; `real_of_int A6`; `x0:real`]
    HTR_HAUPT3_RAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT]; ALL_TAC] THEN
  REWRITE_TAC[QGF_DISC_INT; HTR_C4_INT]);;

(* ------------------------------------------------------------------------- *)
(* The 5-kernel quadratic and the hauptmodul of X_0(5).                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A point P = (x,y) of order 5 on a nonsingular Weierstrass curve, with     *)
(* 2P = (x2,y2): x2 <> x, the doubling relations 2P = P + P and              *)
(* 2(2P) = -P, and 3P = -2P, 4P = -P.                                        *)
(* ------------------------------------------------------------------------- *)

let HFV_GROUP_POW5 = prove
 (`!G x:A.
        x IN group_carrier G /\ group_pow G x 5 = group_id G
        ==> group_pow G x 4 = group_inv G x /\
            group_pow G x 3 = group_inv G (group_pow G x 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_LINV_UNIQUE THEN
  ASM_SIMP_TAC[GROUP_POW] THENL
   [UNDISCH_TAC `group_pow G (x:A) 5 = group_id G` THEN
    CONV_TAC(LAND_CONV(LAND_CONV(RAND_CONV num_CONV))) THEN
    REWRITE_TAC[group_pow];
    ASM_SIMP_TAC[GSYM GROUP_POW_ADD; ARITH]]);;

let HFV_ORDER5_FACTS = prove
 (`!f a1 a2 a3 a4 a6 x y x2 y2:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) = 5 /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) 2 = SOME(x2,y2)
        ==> ~(x2 = x) /\
            ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
            ec_add(f,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y)) = SOME(x2,y2) /\
            ec_add(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) (SOME(x2,y2)) =
            ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) 3 =
            ec_neg(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) 4 =
            ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `SOME(x:A,y:A) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) 5 = NONE`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `5`)) THEN
    ASM_SIMP_TAC[GROUP_POW_ELEMENT_ORDER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f,a1,a2,a3,a4,a6):((A#A)option)group`;
                 `SOME(x:A,y:A)`] HFV_GROUP_POW5) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `SOME(x2:A,y2:A) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `SOME(x2:A,y2:A)`)) THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add(f,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y)) = SOME(x2:A,y2:A) /\
    ec_add(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) (SOME(x2,y2)) =
    ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`ec_group(f,a1,a2,a3,a4,a6):((A#A)option)group`;
                     `SOME(x:A,y:A)`] GROUP_POW_2);
      MP_TAC(ISPECL [`ec_group(f,a1,a2,a3,a4,a6):((A#A)option)group`;
                     `SOME(x2:A,y2:A)`] GROUP_POW_2) THEN
      MP_TAC(ISPECL [`ec_group(f,a1,a2,a3,a4,a6):((A#A)option)group`;
                     `SOME(x:A,y:A)`; `2`; `2`] GROUP_POW_MUL)] THEN
    ASM_REWRITE_TAC[ARITH] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC
     `SOME(x2:A,y2:A) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))` THEN
    ASM_REWRITE_TAC[IN]] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x:A,y2:A))` ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y2:A) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f /\
                (y2:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `y2:A`] EC_CURVE_SAME_X) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  MP_TAC(ISPECL [`ec_group(f,a1,a2,a3,a4,a6):((A#A)option)group`;
                 `SOME(x:A,y:A)`] GROUP_POW_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`2`; `1`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`2`; `4`])] THEN
  ASM_SIMP_TAC[GROUP_POW_1] THEN REWRITE_TAC[CONG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
  UNDISCH_TAC
   `ring_add f y (ring_add f y2 (ring_add f (ring_mul f a1 x) a3)) =
    ring_0 f:A` THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Doubling on y^2 = x^3 + a x + b: if 2(x,y) = (x2,y2) then               *)
(* N(x) = x2 D(x), where D(x) = 4(x^3 + a x + b) and                         *)
(* N(x) = (3x^2 + a)^2 - 8x(x^3 + a x + b).                                  *)
(* ------------------------------------------------------------------------- *)

let HFV_DOUBLE_SHORT = prove
 (`!f a b x y x2 y2:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ec_curve(f,ring_0 f,ring_0 f,ring_0 f,a,b) (SOME(x,y)) /\
        ec_add(f,ring_0 f,ring_0 f,ring_0 f,a,b) (SOME(x,y)) (SOME(x,y)) =
        SOME(x2,y2)
        ==> ring_sub f
             (ring_pow f
              (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2)) a) 2)
             (ring_mul f (ring_of_num f 8)
              (ring_mul f x
                (ring_add f (ring_add f (ring_pow f x 3) (ring_mul f a x))
                            b))) =
            ring_mul f x2
             (ring_mul f (ring_of_num f 4)
               (ring_add f (ring_add f (ring_pow f x 3) (ring_mul f a x)) b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
                 `a:A`; `b:A`; `x:A`; `y:A`; `x:A`; `y:A`]
    EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[RING_0] THEN ANTS_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
                   `a:A`; `b:A`; `x:A`; `y:A`; `x:A`; `y:A`]
      EC_ADD_EQ_NONE) THEN
    ASM_REWRITE_TAC[option_DISTINCT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))) THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `ec_curve(f,ring_0 f,ring_0 f,ring_0 f,a,b) (SOME(x:A,y:A))` THEN
  REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && type_of(lhs(concl th)) = `:A`))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The kernel quadratic: N(x1) = x2 D(x1) and N(x2) = x1 D(x2) with          *)
(* x1 <> x2 give hg3 (their difference over x1 - x2) and hg4 (their sum).    *)
(* ------------------------------------------------------------------------- *)

let HFV_KERNEL_CORE = prove
 (`!f a b x x2 p q:A.
        integral_domain f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        x IN ring_carrier f /\ x2 IN ring_carrier f /\ ~(x2 = x) /\
        ring_sub f
         (ring_pow f
           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2)) a) 2)
         (ring_mul f (ring_of_num f 8)
           (ring_mul f x
             (ring_add f (ring_add f (ring_pow f x 3) (ring_mul f a x)) b))) =
        ring_mul f x2
         (ring_mul f (ring_of_num f 4)
           (ring_add f (ring_add f (ring_pow f x 3) (ring_mul f a x)) b)) /\
        ring_sub f
         (ring_pow f
           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x2 2)) a) 2)
         (ring_mul f (ring_of_num f 8)
           (ring_mul f x2
            (ring_add f (ring_add f (ring_pow f x2 3) (ring_mul f a x2)) b))) =
        ring_mul f x
         (ring_mul f (ring_of_num f 4)
           (ring_add f (ring_add f (ring_pow f x2 3) (ring_mul f a x2)) b)) /\
        p = ring_neg f (ring_add f x x2) /\ q = ring_mul f x x2
        ==> ~(ring_sub f (ring_pow f p 2) (ring_mul f (ring_of_num f 4) q) =
              ring_0 f) /\
            ring_add f
             (ring_sub f (ring_sub f (ring_mul f (ring_of_num f 2)
                                       (ring_mul f a p))
                                     (ring_mul f (ring_of_num f 4) b))
                         (ring_pow f p 3))
             (ring_mul f (ring_of_num f 6) (ring_mul f p q)) = ring_0 f /\
            ring_add f
             (ring_sub f
               (ring_add f (ring_sub f (ring_pow f a 2)
                                       (ring_mul f (ring_of_num f 2)
                                         (ring_mul f a q)))
                           (ring_mul f (ring_of_num f 4) (ring_mul f b p)))
               (ring_mul f (ring_pow f p 2) q))
             (ring_mul f (ring_of_num f 5) (ring_pow f q 2)) = ring_0 f`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (CONJUNCTS_THEN2
    (LABEL_TAC "e2") (CONJUNCTS_THEN SUBST1_TAC))) THEN
  SUBGOAL_THEN `~(ring_sub f x x2:A = ring_0 f)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_sub f (ring_pow f (ring_neg f (ring_add f x x2)) 2)
                 (ring_mul f (ring_of_num f 4) (ring_mul f x x2)) =
      ring_pow f (ring_sub f x x2) 2:A`
    SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; RING_SUB];
    MATCH_MP_TAC NFF_ID_CANCEL THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_sub f x x2:A`] THEN
    ASM_REWRITE_TAC[RING_0] THEN
    REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC; RING_CARRIER_TAC;
      REMOVE_THEN "e2" MP_TAC THEN REMOVE_THEN "e1" MP_TAC THEN RING_TAC];
    DISCH_TAC THEN MATCH_MP_TAC NFF_ID_CANCEL THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_of_num f 2:A`] THEN
    ASM_REWRITE_TAC[RING_OF_NUM; RING_0] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    REMOVE_THEN "e2" MP_TAC THEN REMOVE_THEN "e1" MP_TAC THEN
    POP_ASSUM MP_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The target: for P of order 5, x(2(2P)) = x(-P) = x(P).                    *)
(* ------------------------------------------------------------------------- *)

let EC_FIVE_KERNEL_QUADRATIC = prove
 (`!f a b x y x2 y2 p q:A.
        field f /\
        ~(ring_of_num f 2 = ring_0 f) /\ ~(ring_of_num f 3 = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,a,b) = ring_0 f) /\
        ec_curve(f,ring_0 f,ring_0 f,ring_0 f,a,b) (SOME(x,y)) /\
        group_element_order (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a,b))
          (SOME(x,y)) = 5 /\
        group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a,b)) (SOME(x,y)) 2 =
        SOME(x2,y2) /\
        p = ring_neg f (ring_add f x x2) /\ q = ring_mul f x x2
        ==> ~(ring_sub f (ring_pow f p 2) (ring_mul f (ring_of_num f 4) q) =
              ring_0 f) /\
            ring_add f
             (ring_sub f (ring_sub f (ring_mul f (ring_of_num f 2)
                                       (ring_mul f a p))
                                     (ring_mul f (ring_of_num f 4) b))
                         (ring_pow f p 3))
             (ring_mul f (ring_of_num f 6) (ring_mul f p q)) = ring_0 f /\
            ring_add f
             (ring_sub f
               (ring_add f (ring_sub f (ring_pow f a 2)
                                       (ring_mul f (ring_of_num f 2)
                                         (ring_mul f a q)))
                           (ring_mul f (ring_of_num f 4) (ring_mul f b p)))
               (ring_mul f (ring_pow f p 2) q))
             (ring_mul f (ring_of_num f 5) (ring_pow f q 2)) = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
                 `a:A`; `b:A`; `x:A`; `y:A`; `x2:A`; `y2:A`]
    HFV_ORDER5_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `x:A`; `x2:A`; `p:A`; `q:A`]
    HFV_KERNEL_CORE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ec_curve];
    ASM_SMT_TAC[ec_curve];
    MATCH_MP_TAC HFV_DOUBLE_SHORT THEN
    MAP_EVERY EXISTS_TAC [`y:A`; `y2:A`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HFV_DOUBLE_SHORT THEN
    MAP_EVERY EXISTS_TAC
     [`y2:A`;
      `ring_neg f (ring_add f y (ring_add f (ring_mul f (ring_0 f) x)
                                            (ring_0 f))):A`] THEN
    ASM_REWRITE_TAC[ec_neg]]);;

(* ------------------------------------------------------------------------- *)
(* The hauptmodul of X_0(5) from the kernel quadratic. With hg3 (that is,    *)
(* 4B = 2Ap - p^3 + 6pq) hg4 becomes hg4' = A^2 + 2A(p^2 - q) - p^4 +        *)
(* 5p^2 q + 5q^2, and modulo hg4' the numerator vn = 15q - 3p^2 - 11A and    *)
(* the denominator vd = A + p^2 - q satisfy vn^2 + 10 vn vd + 5 vd^2 =       *)
(* -48A(2p^2 + q) and (2p^2 + q)^3 Delta = vn vd^5, Delta = -16(4A^3+27B^2). *)
(* ------------------------------------------------------------------------- *)

let HFV_HAUPT5_ID2 = prove
 (`!A p q:real.
        (&2 * p pow 2 + q) pow 3 *
        (--(&64) * A pow 3 - &27 * (&2 * A * p - p pow 3 + &6 * p * q) pow 2) -
        (&15 * q - &3 * p pow 2 - &11 * A) * (A + p pow 2 - q) pow 5 =
        (&11 * A pow 4 + &36 * A pow 3 * p pow 2 - &48 * A pow 3 * q +
         &64 * A pow 2 * p pow 4 - &197 * A pow 2 * p pow 2 * q +
         &34 * A pow 2 * q pow 2 - &464 * A * p pow 6 -
         &1014 * A * p pow 4 * q - &126 * A * p pow 2 * q pow 2 -
         &16 * A * q pow 3 + &213 * p pow 8 - &1173 * p pow 6 * q -
         &855 * p pow 4 * q pow 2 - &213 * p pow 2 * q pow 3 +
         &3 * q pow 4) *
        (A pow 2 + &2 * A * p pow 2 - &2 * A * q - p pow 4 +
         &5 * p pow 2 * q + &5 * q pow 2)`,
  REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;

let HFV_HAUPT5_CORE = prove
 (`!A B p q:real.
        &2 * A * p - &4 * B - p pow 3 + &6 * p * q = &0 /\
        A pow 2 - &2 * A * q + &4 * B * p - p pow 2 * q + &5 * q pow 2 = &0
        ==> &4 * B = &2 * A * p - p pow 3 + &6 * p * q /\
            (&15 * q - &3 * p pow 2 - &11 * A) pow 2 +
            &10 * (&15 * q - &3 * p pow 2 - &11 * A) * (A + p pow 2 - q) +
            &5 * (A + p pow 2 - q) pow 2 =
            --(&48) * A * (&2 * p pow 2 + q) /\
            (&2 * p pow 2 + q) pow 3 *
            (--(&16) * (&4 * A pow 3 + &27 * B pow 2)) =
            (&15 * q - &3 * p pow 2 - &11 * A) * (A + p pow 2 - q) pow 5`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&4 * B = &2 * A * p - p pow 3 + &6 * p * q` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `A pow 2 + &2 * A * p pow 2 - &2 * A * q - p pow 4 +
    &5 * p pow 2 * q + &5 * q pow 2 = &0`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`A pow 2 - &2 * A * q + &4 * B * p - p pow 2 * q + &5 * q pow 2 = &0`;
      `&4 * B = &2 * A * p - p pow 3 + &6 * p * q`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  SUBGOAL_THEN
   `--(&16) * (&4 * A pow 3 + &27 * B pow 2) =
    --(&64) * A pow 3 - &27 * (&2 * A * p - p pow 3 + &6 * p * q) pow 2`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&4 * B = &2 * A * p - p pow 3 + &6 * p * q` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN REWRITE_TAC[HFV_HAUPT5_ID2] THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO]);;

let HFV_HAUPT5_DIV = prove
 (`!N M D C:real.
        ~(M = &0) /\
        (N pow 2 + &10 * N * M + &5 * M pow 2) pow 3 * D =
        C pow 3 * N * M pow 5
        ==> ((N / M) pow 2 + &10 * (N / M) + &5) pow 3 * D =
            C pow 3 * (N / M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `v = N / M` THEN
  SUBGOAL_THEN `N = v * M` SUBST_ALL_TAC THENL
   [EXPAND_TAC "v" THEN UNDISCH_TAC `~(M = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_RING
   `!m l r:real. ~(m = &0) /\ m pow 6 * l = m pow 6 * r ==> l = r`) THEN
  EXISTS_TAC `M:real` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `((v * M) pow 2 + &10 * (v * M) * M + &5 * M pow 2) pow 3 * D =
    C pow 3 * (v * M) * M pow 5` THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* The target: v = vn/vd, or v = -11 when vd = 0 (then q = -2p^2,            *)
(* A = -3p^2 and 4B = -19p^3).                                               *)
(* ------------------------------------------------------------------------- *)

let EC_HAUPTMODUL_FIVE_OF_KERNEL = prove
 (`!A B p q.
        rational A /\ rational B /\ rational p /\ rational q /\
        ~(&4 * A pow 3 + &27 * B pow 2 = &0) /\ ~(p pow 2 - &4 * q = &0) /\
        &2 * A * p - &4 * B - p pow 3 + &6 * p * q = &0 /\
        A pow 2 - &2 * A * q + &4 * B * p - p pow 2 * q + &5 * q pow 2 = &0
        ==> ?v. rational v /\ ~(v = &0) /\
                (v pow 2 + &10 * v + &5) pow 3 *
                (--(&16) * (&4 * A pow 3 + &27 * B pow 2)) =
                (--(&48) * A) pow 3 * v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`A:real`; `B:real`; `p:real`; `q:real`] HFV_HAUPT5_CORE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `~(--(&16) * (&4 * A pow 3 + &27 * B pow 2) = &0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ENTIRE] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `A + p pow 2 - q = &0` THENL
   [EXISTS_TAC `--(&11)` THEN
    REWRITE_TAC[RATIONAL_NEG_EQ; RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    SUBGOAL_THEN `&2 * p pow 2 + q = &0` ASSUME_TAC THENL
     [MATCH_MP_TAC(REAL_RING
       `!x d n m:real. x pow 3 * d = n * m pow 5 /\ m = &0 /\ ~(d = &0)
                       ==> x = &0`) THEN
      MAP_EVERY EXISTS_TAC
       [`--(&16) * (&4 * A pow 3 + &27 * B pow 2)`;
        `&15 * q - &3 * p pow 2 - &11 * A`; `A + p pow 2 - q`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`&4 * B = &2 * A * p - p pow 3 + &6 * p * q`;
      `&2 * p pow 2 + q = &0`; `A + p pow 2 - q = &0`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  EXISTS_TAC `(&15 * q - &3 * p pow 2 - &11 * A) / (A + p pow 2 - q)` THEN
  REPEAT CONJ_TAC THENL
   [RATIONAL_TAC;
    ASM_REWRITE_TAC[REAL_DIV_EQ_0] THEN
    MATCH_MP_TAC(REAL_RING
     `!n m x d c a:real.
        ~(m = &0) /\ ~(d = &0) /\
        n pow 2 + &10 * n * m + &5 * m pow 2 = c * a * x /\
        x pow 3 * d = n * m pow 5
        ==> ~(n = &0)`) THEN
    MAP_EVERY EXISTS_TAC
     [`A + p pow 2 - q`; `&2 * p pow 2 + q`;
      `--(&16) * (&4 * A pow 3 + &27 * B pow 2)`; `--(&48)`; `A:real`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HFV_HAUPT5_DIV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_RING
     `!c a x d r:real. x pow 3 * d = r
                       ==> (c * a * x) pow 3 * d = (c * a) pow 3 * r`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A subgroup h of a group t of order p^2 (p prime), h <> t, containing x    *)
(* of order p, is the cyclic group generated by x (Lagrange).                *)
(* ------------------------------------------------------------------------- *)

let HFV_SUBGROUP_PRIME_CYCLIC = prove
 (`!G (h:A->bool) t x p.
        h subgroup_of G /\ t subgroup_of G /\ h SUBSET t /\
        FINITE t /\ CARD t = p EXP 2 /\ prime p /\ ~(h = t) /\
        x IN h /\ group_element_order G x = p
        ==> h = {group_pow G x n | n < p}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(subgroup_generated G {x:A}))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`] FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC I [EQ_SYM_EQ] THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  SUBGOAL_THEN `FINITE(h:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G {x:A}) SUBSET h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN ASM SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `p <= CARD(h:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CARD_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (t:A->bool)`; `h:A->bool`]
    LAGRANGE_THEOREM) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_OF_SUBGROUP_GENERATED] THEN
  MP_TAC(SPEC `p:num` (INST [`2`,`k:num`] DIVIDES_PRIMEPOW)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ARITH_RULE `i <= 2 <=> i = 0 \/ i = 1 \/ i = 2`] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [UNDISCH_TAC `p <= CARD(h:A->bool)` THEN ASM_REWRITE_TAC[EXP] THEN
    MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ASM_REWRITE_TAC[EXP_1];
    UNDISCH_TAC `~(h:A->bool = t)` THEN
    MATCH_MP_TAC(TAUT `q ==> ~q ==> r`) THEN
    MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A subgroup s of E[5] other than {O} and E[5] (algebraically closed field, *)
(* characteristic not 5) is {O, +-P, +-2P} for a point P = (x,y) of order 5  *)
(* with 2P = (x2,y2): every point of s has abscissa x or x2.                 *)
(* ------------------------------------------------------------------------- *)

let HFV_STABLE_FIVE = prove
 (`!f a1 a2 a3 a4 a6 (s:(A#A)option->bool).
        algebraically_closed_field f /\ ~(ring_char f divides 5) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        s subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
        s SUBSET ec_tors(f,a1,a2,a3,a4,a6) 5 /\
        ~(s = {NONE}) /\ ~(s = ec_tors(f,a1,a2,a3,a4,a6) 5)
        ==> ?x y x2 y2.
              SOME(x,y) IN s /\ SOME(x2,y2) IN s /\
              ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
              group_element_order (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) =
              5 /\
              group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) 2 =
              SOME(x2,y2) /\
              !X Y. SOME(X,Y) IN s ==> X = x \/ X = x2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `5`]
    EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[GSYM ec_tors] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(NONE:(A#A)option) IN s` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `NONE:(A#A)option`)) THEN
    MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x y. SOME(x:A,y:A) IN s` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(s = {NONE:(A#A)option})` THEN
    REWRITE_TAC[EXTENSION; IN_SING; NOT_FORALL_THM] THEN
    REWRITE_TAC[EXISTS_OPTION_THM; EXISTS_PAIR_THM; option_DISTINCT] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x:A,y:A)) /\
    group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) 5 = NONE`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(s:(A#A)option->bool) SUBSET ec_tors(f,a1,a2,a3,a4,a6) 5` THEN
    REWRITE_TAC[SUBSET; ec_tors; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) = 5`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(f,a1,a2,a3,a4,a6):((A#A)option)group`;
                   `SOME(x:A,y:A)`; `5`] GROUP_ELEMENT_ORDER_UNIQUE_PRIME) THEN
    ASM_REWRITE_TAC[IN; option_DISTINCT] THEN
    ANTS_TAC THENL [CONV_TAC PRIME_CONV; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x2 y2. group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) 2 =
            SOME(x2:A,y2:A)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(f,a1,a2,a3,a4,a6):((A#A)option)group`;
                   `SOME(x:A,y:A)`; `2`] GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[IN] THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
    SPEC_TAC(`group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) 2`,
             `R:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
                option_INJ; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `SOME(x2:A,y2:A) IN s` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `SOME(x2:A,y2:A)`)) THEN
    MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `x2:A`; `y2:A`] HFV_ORDER5_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f,a1,a2,a3,a4,a6):((A#A)option)group`;
                 `s:(A#A)option->bool`; `ec_tors(f:A ring,a1,a2,a3,a4,a6) 5`;
                 `SOME(x:A,y:A)`; `5`] HFV_SUBGROUP_PRIME_CYCLIC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[EC_TORS_SUBGROUP] THEN CONV_TAC PRIME_CONV;
    DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`; `x2:A`; `y2:A`] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`X:A`; `Y:A`] THEN
  SUBGOAL_THEN
   `SOME(x:A,y:A) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `s:(A#A)option->bool`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(CHOOSE_THEN MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN
  REWRITE_TAC[ARITH_RULE
   `n < 5 <=> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4`] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[GROUP_POW_0; GROUP_POW_1; ec_neg; option_DISTINCT;
               option_INJ; PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Pushing h : Q -> k through real expressions in rational atoms: the        *)
(* expression is rewritten into rational_field operations and then           *)
(* RING_HOMOMORPHISM_IMAGE_RULE applies (asms |- h tm = tm').                *)
(* ------------------------------------------------------------------------- *)

let HFV_RAT_RING_CONV =
  let th = prove
   (`(+) = ring_add rational_field /\ ( * ) = ring_mul rational_field /\
     (--) = ring_neg rational_field /\
     (!x y. x - y = ring_sub rational_field x y) /\
     (!x n. x pow n = ring_pow rational_field x n) /\
     (!n. &n = ring_of_num rational_field n)`,
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS]) in
  TOP_DEPTH_CONV(GEN_REWRITE_CONV I (CONJUNCTS th));;

let HFV_RAT_IMAGE_RULE hth tm =
  let cth = HFV_RAT_RING_CONV tm in
  let ith = RING_HOMOMORPHISM_IMAGE_RULE hth (rand(concl cth)) in
  TRANS (AP_TERM (rand(concl hth)) cth) ith;;

(* ------------------------------------------------------------------------- *)
(* The kernel quadratic conditions and the short-model discriminant move     *)
(* from h-images in k back to Q (h a monomorphism).                          *)
(* ------------------------------------------------------------------------- *)

let HFV_RAT_TRANSFER = prove
 (`!(k:A ring) h A B p q.
        ring_monomorphism(rational_field,k) h /\
        rational A /\ rational B /\ rational p /\ rational q
        ==> (ring_sub k (ring_pow k (h p) 2)
                        (ring_mul k (ring_of_num k 4) (h q)) = ring_0 k <=>
             p pow 2 - &4 * q = &0) /\
            (ring_add k
              (ring_sub k (ring_sub k (ring_mul k (ring_of_num k 2)
                                        (ring_mul k (h A) (h p)))
                                      (ring_mul k (ring_of_num k 4) (h B)))
                          (ring_pow k (h p) 3))
              (ring_mul k (ring_of_num k 6) (ring_mul k (h p) (h q))) =
             ring_0 k <=>
             &2 * A * p - &4 * B - p pow 3 + &6 * p * q = &0) /\
            (ring_add k
              (ring_sub k
                (ring_add k (ring_sub k (ring_pow k (h A) 2)
                                        (ring_mul k (ring_of_num k 2)
                                          (ring_mul k (h A) (h q))))
                            (ring_mul k (ring_of_num k 4)
                              (ring_mul k (h B) (h p))))
                (ring_mul k (ring_pow k (h p) 2) (h q)))
              (ring_mul k (ring_of_num k 5) (ring_pow k (h q) 2)) =
             ring_0 k <=>
             A pow 2 - &2 * A * q + &4 * B * p - p pow 2 * q + &5 * q pow 2 =
             &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!z. rational z ==> ((h:real->A) z = ring_0 k <=> z = &0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `z:real`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  TRY(GEN_REWRITE_TAC (RAND_CONV o LAND_CONV)
   [REAL_ARITH `!a b c d e:real. a - b + c - d + e = (((a - b) + c) - d) + e`])
  THEN
  W(fun (asl,w) -> FIRST_ASSUM(fun hth ->
    let th = HFV_RAT_IMAGE_RULE hth (lhand(rand w)) in
    MP_TAC(itlist DISCH (hyp th) th))) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN RATIONAL_TAC);;

let HFV_SHORT_DISC_RAT = prove
 (`!(k:A ring) h A B.
        ring_monomorphism(rational_field,k) h /\ rational A /\ rational B
        ==> h A IN ring_carrier k /\ h B IN ring_carrier k /\
            (ec_disc(k,ring_0 k,ring_0 k,ring_0 k,h A,h B) = ring_0 k <=>
             &4 * A pow 3 + &27 * B pow 2 = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[EC_SHORT_INVARIANTS] THEN
  FIRST_ASSUM(fun hth ->
    let th = HFV_RAT_IMAGE_RULE hth
      `--(&16 * (&4 * A pow 3 + &27 * B pow 2))` in
    MP_TAC(itlist DISCH (hyp th) th)) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`;
                 `--(&16 * (&4 * A pow 3 + &27 * B pow 2))`]
    RING_MONOMORPHISM_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_RATIONAL_FIELD] THEN RATIONAL_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Galois-fixed elements of k are images of rationals, and an automorphism   *)
(* permuting {x1,x2} fixes -(x1 + x2) and x1 x2.                             *)
(* ------------------------------------------------------------------------- *)

let HFV_GALOIS_FIXED_RATIONAL = prove
 (`!(k:A ring) h z.
        field k /\ ring_homomorphism(rational_field,k) h /\
        galois_extension(subfield_generated k {},k) I /\
        z IN ring_carrier k /\
        (!g. g IN group_carrier(galois_group(rational_field,k) h) ==> g z = z)
        ==> ?z0. rational z0 /\ h z0 = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  SUBGOAL_THEN
   `(z:A) IN fixed_field k
     (group_carrier(galois_group(subfield_generated k {},k) I))`
  MP_TAC THENL [ASM_SIMP_TAC[IN_FIXED_FIELD]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIXED_FIELD_GALOIS_GROUP; IMAGE_I] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

let HFV_GALOIS_SWAP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) g x1 x2.
        g IN group_carrier(galois_group(k,l) h) /\
        x1 IN ring_carrier l /\ x2 IN ring_carrier l /\ ~(x1 = x2) /\
        (g x1 = x1 \/ g x1 = x2) /\ (g x2 = x1 \/ g x2 = x2)
        ==> g(ring_neg l (ring_add l x1 x2)) = ring_neg l (ring_add l x1 x2) /\
            g(ring_mul l x1 x2) = ring_mul l x1 x2`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~((g:B->B) x1 = g x2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PERMUTES_INJECTIVE; GALOIS_GROUP_PERMUTES]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let hth = MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM th in
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG hth;
                 MATCH_MP RING_HOMOMORPHISM_ADD hth;
                 MATCH_MP RING_HOMOMORPHISM_MUL hth; RING_ADD]) THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
    check (is_disj o concl))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[RING_ADD_SYM; RING_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* c4 of an integral model, and the rescaling Delta' = 6^12 Delta,           *)
(* c4' = 6^4 c4 of the short model y^2 = x^3 - 27 c4 x - 54 c6.              *)
(* ------------------------------------------------------------------------- *)

let HFV_FINAL_ALG = prove
 (`!v D c:real.
        (v pow 2 + &10 * v + &5) pow 3 * (--(&16) * (--(&136048896) * D)) =
        (--(&48) * (--(&27) * c)) pow 3 * v
        ==> (v pow 2 + &10 * v + &5) pow 3 * D = c pow 3 * v`,
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The target: a Galois-stable subgroup of order 5 of E[5] on the short      *)
(* model gives a rational kernel quadratic (p, q are Galois-fixed), hence    *)
(* the hauptmodul by EC_HAUPTMODUL_FIVE_OF_KERNEL.                           *)
(* ------------------------------------------------------------------------- *)

let EC_HAUPTMODUL_FIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ~ec_galois_irreducible (subfield_generated k {},k)
         I
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
         5
        ==> ?v. rational v /\ ~(v = &0) /\
                (v pow 2 + &10 * v + &5) pow 3 *
                 real_of_int(ec_disc(integer_ring,A1,A2,A3,A4,A6)) =
                real_of_int(ec_c4(integer_ring,A1,A2,A3,A4,A6)) pow 3 * v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RATIONAL_FIELD_EMBEDDING_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPECL [`real_of_int A1`; `real_of_int A2`; `real_of_int A3`;
                `real_of_int A4`; `real_of_int A6`] KODSHORT_RATIONAL) THEN
  REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`real_of_int A1`; `real_of_int A2`; `real_of_int A3`;
                `real_of_int A4`; `real_of_int A6`] EC_COV_SHORT) THEN
  REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN DISCH_TAC THEN
  ABBREV_TAC `b2 = ec_b2(rational_field,real_of_int A1,real_of_int A2,
                         real_of_int A3,real_of_int A4,real_of_int A6)` THEN
  ABBREV_TAC `c4 = ec_c4(rational_field,real_of_int A1,real_of_int A2,
                         real_of_int A3,real_of_int A4,real_of_int A6)` THEN
  ABBREV_TAC `c6 = ec_c6(rational_field,real_of_int A1,real_of_int A2,
                         real_of_int A3,real_of_int A4,real_of_int A6)` THEN
  (* E[5] reducible over the base (Q,k) h *)
  SUBGOAL_THEN
   `~ec_galois_irreducible (rational_field,k) h
      (k,h(real_of_int A1),h(real_of_int A2),h(real_of_int A3),
       h(real_of_int A4),(h:real->A)(real_of_int A6)) 5`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `~ec_galois_irreducible (subfield_generated k {},k) I
        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
         ring_of_int k A4,ring_of_int (k:A ring) A6) 5` THEN
    REWRITE_TAC[ec_galois_irreducible] THEN
    ASM_SIMP_TAC[GALOIS_GROUP_RATIONAL];
    ALL_TAC] THEN
  (* and for the short model y^2 = x^3 + A0 x + B0 *)
  MP_TAC(ISPECL
   [`rational_field`; `k:A ring`; `h:real->A`;
    `real_of_int A1`; `real_of_int A2`; `real_of_int A3`; `real_of_int A4`;
    `real_of_int A6`; `&0`; `&0`; `&0`; `--(&27) * c4`; `--(&54) * c6`;
    `inv(&6)`; `--b2 / &12`; `--real_of_int A1 / &2`;
    `(real_of_int A1 pow 3 + &4 * real_of_int A1 * real_of_int A2 -
      &12 * real_of_int A3) / &24`; `5`]
   EC_GALOIS_IRREDUCIBLE_COV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                    RATIONAL_REAL_OF_INT; RATIONAL_FIELD_CLAUSES] THEN
    REWRITE_TAC[REAL_INV_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    RATIONAL_TAC THEN REWRITE_TAC[RATIONAL_REAL_OF_INT];
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
  SUBGOAL_THEN `(h:real->A)(&0) = ring_0 k` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 RATIONAL_FIELD_CLAUSES))] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0);
    DISCH_TAC] THEN
  ABBREV_TAC `A0 = --(&27) * c4` THEN ABBREV_TAC `B0 = --(&54) * c6` THEN
  SUBGOAL_THEN `rational A0 /\ rational B0` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A0"; "B0"] THEN RATIONAL_TAC; ALL_TAC] THEN
  (* 4 A0^3 + 27 B0^2 = -2^2 3^9 1728 Delta *)
  SUBGOAL_THEN
   `&1728 * real_of_int(ec_disc(integer_ring,A1,A2,A3,A4,A6)) =
    c4 pow 3 - c6 pow 2`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `real_of_int A1`; `real_of_int A2`;
                   `real_of_int A3`; `real_of_int A4`; `real_of_int A6`]
      EC_C_RELATION) THEN
    REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_REAL_OF_INT] THEN
    ASM_REWRITE_TAC[QGF_DISC_INT; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&4 * A0 pow 3 + &27 * B0 pow 2 =
    --(&136048896) * real_of_int(ec_disc(integer_ring,A1,A2,A3,A4,A6))`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A0"; "B0"] THEN
    UNDISCH_TAC
     `&1728 * real_of_int(ec_disc(integer_ring,A1,A2,A3,A4,A6)) =
      c4 pow 3 - c6 pow 2` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&4 * A0 pow 3 + &27 * B0 pow 2 = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ENTIRE; int_eq; int_of_num_th] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    UNDISCH_TAC `~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0)` THEN
    REWRITE_TAC[int_eq; int_of_num_th];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `A0:real`; `B0:real`]
    HFV_SHORT_DISC_RAT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_char(k:A ring) divides 5) /\
                ~(ring_of_num k 2 = ring_0 k) /\
                ~(ring_of_num k 3 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  (* a Galois-stable subgroup s of order 5 *)
  UNDISCH_TAC `~ec_galois_irreducible (rational_field,k) h
       (k,ring_0 k,ring_0 k,ring_0 k,(h:real->A) A0,h B0) 5` THEN
  REWRITE_TAC[ec_galois_irreducible; DE_MORGAN_THM; NOT_FORALL_THM;
              NOT_IMP] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
                 `(h:real->A) A0`; `(h:real->A) B0`; `5`] EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[RING_0; GSYM ec_tors] THEN STRIP_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_THEN(MP_TAC o AP_TERM `CARD:((A#A)option->bool)->num`) THEN
    ASM_REWRITE_TAC[CARD_SING] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(X_CHOOSE_THEN `s:(A#A)option->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
                 `(h:real->A) A0`; `(h:real->A) B0`; `s:(A#A)option->bool`]
    HFV_STABLE_FIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `y1:A`
   (X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xs")))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
                 `(h:real->A) A0`; `(h:real->A) B0`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] HFV_ORDER5_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; STRIP_TAC] THEN
  SUBGOAL_THEN `(x1:A) IN ring_carrier k /\ (x2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ec_curve]; ALL_TAC] THEN
  (* p = -(x1 + x2) and q = x1 x2 are fixed by the Galois group *)
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(rational_field,k) h)
        ==> g(ring_neg k (ring_add k x1 x2)) = ring_neg k (ring_add k x1 x2) /\
            g(ring_mul k x1 x2) = ring_mul k (x1:A) x2`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`;
                         `g:A->A`; `x1:A`; `x2:A`] HFV_GALOIS_SWAP) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN REMOVE_THEN "xs" MATCH_MP_TAC THENL
     [EXISTS_TAC `(g:A->A) y1`; EXISTS_TAC `(g:A->A) y2`] THEN
    REWRITE_TAC[GSYM(CONJUNCT2 ec_map)] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* so they are rational *)
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `ring_neg k (ring_add k x1 x2):A`]
    HFV_GALOIS_FIXED_RATIONAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_ADD];
    DISCH_THEN(X_CHOOSE_THEN `p0:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `ring_mul k x1 x2:A`]
    HFV_GALOIS_FIXED_RATIONAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL];
    DISCH_THEN(X_CHOOSE_THEN `q0:real` STRIP_ASSUME_TAC)] THEN
  (* the kernel quadratic over k, and then over Q *)
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A) A0`; `(h:real->A) B0`; `x1:A`;
                 `y1:A`; `x2:A`; `y2:A`; `(h:real->A) p0`; `(h:real->A) q0`]
    EC_FIVE_KERNEL_QUADRATIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `A0:real`; `B0:real`; `p0:real`;
                 `q0:real`] HFV_RAT_TRANSFER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`A0:real`; `B0:real`; `p0:real`; `q0:real`]
    EC_HAUPTMODUL_FIVE_OF_KERNEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `v:real` STRIP_ASSUME_TAC)] THEN
  (* scaling: Delta' = 6^12 Delta and c4' = 6^4 c4 *)
  EXISTS_TAC `v:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HFV_FINAL_ALG THEN
  REWRITE_TAC[GSYM HTR_C4_INT] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `&4 * A0 pow 3 + &27 * B0 pow 2 =
    --(&136048896) * real_of_int(ec_disc(integer_ring,A1,A2,A3,A4,A6))` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The rational points of 15a1 = X_0(15).                                    *)
(* ------------------------------------------------------------------------- *)

let FTP_RATIONAL_TAC =
  REPEAT(CONJ_TAC ORELSE FIRST_ASSUM ACCEPT_TAC ORELSE
         MATCH_ACCEPT_TAC RATIONAL_NUM ORELSE
         FIRST(map MATCH_MP_TAC [RATIONAL_ADD; RATIONAL_SUB; RATIONAL_MUL;
                                 RATIONAL_DIV; RATIONAL_POW; RATIONAL_NEG]));;

(* ------------------------------------------------------------------------- *)
(* The dual 2-isogeny E' -> W15 at an affine point with X <> 0:              *)
(* (X,Y) |-> (s^2, s (225 - X^2) / (4X)) with s = Y / (2X).                  *)
(* ------------------------------------------------------------------------- *)

let FTP_DUAL_POINT = prove
 (`!X Y. rational X /\ rational Y /\ ~(X = &0) /\
         Y pow 2 = X pow 3 - &34 * X pow 2 + &225 * X
         ==> SOME((Y / (&2 * X)) pow 2,
                  Y / (&2 * X) * (&225 - X pow 2) / (&4 * X)) IN
             ec_curve(rational_field,&0,&17,&0,&16,&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IN; SRB_CURVE_SOME] THEN REPEAT CONJ_TAC THENL
   [FTP_RATIONAL_TAC; FTP_RATIONAL_TAC;
    MAP_EVERY UNDISCH_TAC
     [`Y pow 2 = X pow 3 - &34 * X pow 2 + &225 * X`; `~(X = &0)`] THEN
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The points of E' with X <> 0 and Y^2 = 4 w X^2, w = 0 or 4.               *)
(* ------------------------------------------------------------------------- *)

let FTP_CASES = prove
 (`!X Y w. ~(X = &0) /\ Y pow 2 = X pow 3 - &34 * X pow 2 + &225 * X /\
           Y pow 2 = &4 * w * X pow 2 /\ (w = &0 \/ w = &4)
           ==> X = &9 /\ Y = &0 \/ X = &25 /\ Y = &0 \/
               X = &5 /\ Y = &20 \/ X = &5 /\ Y = --(&20) \/
               X = &45 /\ Y = &180 \/ X = &45 /\ Y = --(&180)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (DISJ_CASES_THEN SUBST1_TAC)))) THEN
  MAP_EVERY UNDISCH_TAC
   [`Y pow 2 = X pow 3 - &34 * X pow 2 + &225 * X`; `~(X = &0)`] THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* The rational points of E': Y^2 = X^3 - 34X^2 + 225X.                      *)
(* ------------------------------------------------------------------------- *)

let FTP_EPRIME_POINTS = prove
 (`!X Y. rational X /\ rational Y /\
         Y pow 2 = X pow 3 - &34 * X pow 2 + &225 * X
         ==> X = &0 /\ Y = &0 \/ X = &9 /\ Y = &0 \/ X = &25 /\ Y = &0 \/
             X = &5 /\ Y = &20 \/ X = &5 /\ Y = --(&20) \/
             X = &45 /\ Y = &180 \/ X = &45 /\ Y = --(&180)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `X = &0` THENL
   [UNDISCH_TAC `Y pow 2 = X pow 3 - &34 * X pow 2 + &225 * X` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING;
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC FTP_CASES THEN EXISTS_TAC `(Y / (&2 * X)) pow 2` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `~(X = &0)` THEN CONV_TAC REAL_FIELD;
    MP_TAC(SPECL [`X:real`; `Y:real`] FTP_DUAL_POINT) THEN
    ASM_REWRITE_TAC[W15_POINTS; IN_INSERT; NOT_IN_EMPTY; option_DISTINCT;
                    option_INJ; PAIR_EQ] THEN
    MP_TAC(SPEC `Y / (&2 * X)` REAL_LE_POW_2) THEN
    SPEC_TAC(`Y / (&2 * X) * (&225 - X pow 2) / (&4 * X)`,`v:real`) THEN
    SPEC_TAC(`(Y / (&2 * X)) pow 2`,`w:real`) THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The affine rational points of 15a1.                                       *)
(* ------------------------------------------------------------------------- *)

let FIFTEEN_A1_POINTS = prove
 (`!x y.
        rational x /\ rational y /\
        y pow 2 + x * y + y = x pow 3 + x pow 2 - &10 * x - &10
        ==> x = -- &2 /\ y = &3 \/ x = &3 /\ y = -- &2 \/
            x = -- &2 /\ y = -- &2 \/ x = -- &1 /\ y = &0 \/
            x = &8 /\ y = &18 \/ x = --(&13) / &4 /\ y = &9 / &8 \/
            x = &8 /\ y = --(&27)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&4 * x + &13`; `&8 * y + &4 * x + &4`]
    FTP_EPRIME_POINTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FTP_RATIONAL_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FTP_RATIONAL_TAC; ALL_TAC] THEN
    UNDISCH_TAC `y pow 2 + x * y + y = x pow 3 + x pow 2 - &10 * x - &10` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(REAL_ARITH
   `x = ((&4 * x + &13) - &13) / &4 /\
    y = ((&8 * y + &4 * x + &4) - (&4 * x + &13) + &9) / &8`) THEN
  SPEC_TAC(`&8 * y + &4 * x + &4`,`Y:real`) THEN
  SPEC_TAC(`&4 * x + &13`,`X:real`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (CONJUNCTS_THEN SUBST1_TAC)) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The birational map and the four 15-isogeny j-invariants.                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The birational identity: after the nested rewriting FTJ_BIR_NEST and the  *)
(* substitution of Nx, Dx, Ny, Dy, the left side is G * hpsi for the         *)
(* polynomial G below.                                                       *)
(* ------------------------------------------------------------------------- *)

let FTJ_BIR_NEST = prove
 (`!Nx Dx Ny Dy:real.
        Ny pow 2 * Dx pow 3 + Nx * Ny * Dx pow 2 * Dy + Ny * Dx pow 3 * Dy
        - Nx pow 3 * Dy pow 2 - Nx pow 2 * Dx * Dy pow 2
        + &10 * Nx * Dx pow 2 * Dy pow 2 + &10 * Dx pow 3 * Dy pow 2 =
        Ny * Dx pow 2 * (Dx * Ny + (Nx + Dx) * Dy) -
        Dy pow 2 * (Nx + Dx) * (Nx pow 2 - &10 * Dx pow 2)`,
  REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;

let FIFTEEN_BIRATIONAL = prove
 (`!u v Nx Dx Ny Dy.
        (u + &27) * (u + &3) pow 3 * v - u * (v pow 2 + &10 * v + &5) pow 3 =
        &0 /\
        Nx = &135 - &1701 * v - &972 * v pow 2 - &108 * v pow 3 + &250 * u -
             &146 * u * v - &12 * u * v pow 2 - &8 * u * v pow 3 +
             &15 * u pow 2 - &13 * u pow 2 * v /\
        Dx = &1458 * v + &621 * v pow 2 + &54 * v pow 3 - &250 * u - &7 * u * v
              -
             &24 * u * v pow 2 - u * v pow 3 - &15 * u pow 2 +
             &4 * u pow 2 * v /\
        Ny = &64125 - &196047 * v - &86022 * v pow 2 - &5778 * v pow 3 +
             &10125 * u - &79605 * u * v - &10035 * u * v pow 2 +
             &225 * u * v pow 3 - &432 * u pow 2 * v + &63 * u pow 2 * v pow 2
              +
             &27 * u pow 2 * v pow 3 + &90 * u pow 3 * v /\
        Dy = &134136 * v + &43011 * v pow 2 + &2889 * v pow 3 - &23000 * u +
             &290 * u * v + &2930 * u * v pow 2 + &225 * u * v pow 3 -
             &1125 * u pow 2 - &484 * u pow 2 * v - &44 * u pow 2 * v pow 2 -
             u pow 2 * v pow 3 + &5 * u pow 3 * v
        ==> Ny pow 2 * Dx pow 3 + Nx * Ny * Dx pow 2 * Dy + Ny * Dx pow 3 * Dy
         -
            Nx pow 3 * Dy pow 2 - Nx pow 2 * Dx * Dy pow 2 +
            &10 * Nx * Dx pow 2 * Dy pow 2 + &10 * Dx pow 3 * Dy pow 2 = &0`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [FTJ_BIR_NEST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)) THEN
  MATCH_MP_TAC(MESON[REAL_MUL_RZERO]
   `!a g h:real. a = g * h ==> h = &0 ==> a = &0`) THEN
  EXISTS_TAC
   `&455625 * u pow 8 * v pow 4 - &5163750 * u pow 8 * v pow 3
    + &20503125 * u pow 8 * v pow 2 - &27337500 * u pow 8 * v
    - &50625 * u pow 7 * v pow 6 - &7269750 * u pow 7 * v pow 5
    + &41340375 * u pow 7 * v pow 4 + &7219125 * u pow 7 * v pow 3
    - &374979375 * u pow 7 * v pow 2 + &289777500 * u pow 7 * v
    - &10125 * u pow 6 * v pow 8 - &121500 * u pow 6 * v pow 7
    + &64060875 * u pow 6 * v pow 6 - &66683250 * u pow 6 * v pow 5
    - &1317029625 * u pow 6 * v pow 4 + &4345184250 * u pow 6 * v pow 3
    - &18026529750 * u pow 6 * v pow 2 + &57277347750 * u pow 6 * v
    - &29216953125 * u pow 6 + &162000 * u pow 5 * v pow 9
    + &2693250 * u pow 5 * v pow 8 - &289585125 * u pow 5 * v pow 7
    - &904972500 * u pow 5 * v pow 6 + &5415852375 * u pow 5 * v pow 5
    + &10143326250 * u pow 5 * v pow 4 + &125216816625 * u pow 5 * v pow 3
    + &89430976125 * u pow 5 * v pow 2 + &36295067250 * u pow 5 * v
    - &1355803312500 * u pow 5 - &9669375 * u pow 4 * v pow 9
    + &843382125 * u pow 4 * v pow 8 + &6600558375 * u pow 4 * v pow 7
    + &7209263250 * u pow 4 * v pow 6 + &95751335250 * u pow 4 * v pow 5
    + &161145176625 * u pow 4 * v pow 4 - &2178993129750 * u pow 4 * v pow 3
    + &2566783019250 * u pow 4 * v pow 2 - &31041632511000 * u pow 4 * v
    - &18503090718750 * u pow 4 - &1880485875 * u pow 3 * v pow 9
    - &17137058625 * u pow 3 * v pow 8 - &69982116750 * u pow 3 * v pow 7
    - &423925862625 * u pow 3 * v pow 6 - &1788424899750 * u pow 3 * v pow 5
    - &11657034799875 * u pow 3 * v pow 4 + &3123733561875 * u pow 3 * v pow 3
    + &224150850277875 * u pow 3 * v pow 2 - &342138628272375 * u pow 3 * v
    - &27884367703125 * u pow 3 - &40499777250 * u pow 2 * v pow 9
    - &714619108125 * u pow 2 * v pow 8 - &4818084109875 * u pow 2 * v pow 7
    - &5017444924500 * u pow 2 * v pow 6 + &69208184804625 * u pow 2 * v pow 5
    + &295506716285250 * u pow 2 * v pow 4
    + &1733318899185375 * u pow 2 * v pow 3
    + &4615054775249625 * u pow 2 * v pow 2 - &831262028954625 * u pow 2 * v
    + &653138710875000 * u pow 2 - &149088883500 * u * v pow 9
    - &1807047022500 * u * v pow 8 - &10350898500375 * u * v pow 7
    - &167172226407000 * u * v pow 6 - &1905090616591875 * u * v pow 5
    - &6967415655083250 * u * v pow 4 - &3252841378689375 * u * v pow 3
    + &12061409666266125 * u * v pow 2 - &7662318266934000 * u * v
    + &10412307000000 * u + &1535333049000 * v pow 9
    + &30904091311500 * v pow 8 + &61952867435250 * v pow 7
    - &2241536761096875 * v pow 6 - &17898277945397625 * v pow 5
    - &48643432658490375 * v pow 4 - &36525564931944375 * v pow 3
    + &22469025215835000 * v pow 2 - &60724574424000 * v` THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* No rational roots: q1 = v^2 + 4v - 1, q2 = v^2 + 10v + 5 and the cubic   *)
(* and septic factors of the exceptional loci (no roots modulo 7).          *)
(* ------------------------------------------------------------------------- *)

let FTJ_COPRIME_REM7 = prove
 (`!a b:int. coprime(a,b) ==> ~(a rem &7 = &0 /\ b rem &7 = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_REM_EQ_0] THEN
  MP_TAC(INTEGER_RULE
   `!m p q:int. coprime(p,q) /\ m divides p /\ m divides q
                ==> m divides &1`) THEN
  DISCH_THEN(MP_TAC o SPECL [`&7:int`; `a:int`; `b:int`]) THEN
  REWRITE_TAC[INT_DIVIDES_ONE] THEN CONV_TAC INT_REDUCE_CONV THEN
  MESON_TAC[]);;

let FTJ_REM7_CASES = prove
 (`!a:int. a rem &7 = &0 \/ a rem &7 = &1 \/ a rem &7 = &2 \/
           a rem &7 = &3 \/ a rem &7 = &4 \/ a rem &7 = &5 \/
           a rem &7 = &6`,
  GEN_TAC THEN
  MP_TAC(SPECL [`a:int`; `&7:int`] INT_REM_POS) THEN
  MP_TAC(SPECL [`a:int`; `&7:int`] INT_LT_REM) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let FTJ_NOROOT_Q1 = prove
 (`!v. rational v ==>
       ~(v pow 2 + &4 * v - &1 = &0)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RATIONAL_COPRIME_FRAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP FTJ_COPRIME_REM7)
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `~(real_of_int b = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `a pow 2 + &4 * a * b - b pow 2 = &0:int`
  MP_TAC THENL
   [REWRITE_TAC[int_eq; int_pow_th; int_mul_th; int_sub_th; int_add_th;
                int_neg_th; int_of_num_th] THEN
    MAP_EVERY UNDISCH_TAC
     [`(real_of_int a / real_of_int b) pow 2
       + &4 * (real_of_int a / real_of_int b) - &1 = &0`;
      `~(real_of_int b = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `&7:int` o AP_TERM `(rem):int->int->int`) THEN
  REWRITE_TAC[INT_REM_ZERO] THEN
  SUBGOAL_THEN
   `(a pow 2 + &4 * a * b - b pow 2) rem &7 =
    ((a rem &7) pow 2 + &4 * (a rem &7) * (b rem &7)
     - (b rem &7) pow 2) rem &7`
  SUBST1_TAC THENL
   [CONV_TAC(BINOP_CONV INT_REM_DOWN_CONV) THEN REFL_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~((a:int) rem &7 = &0 /\ (b:int) rem &7 = &0)` THEN
  MP_TAC(SPEC `b:int` FTJ_REM7_CASES) THEN
  MP_TAC(SPEC `a:int` FTJ_REM7_CASES) THEN
  SPEC_TAC(`(a:int) rem &7`,`r:int`) THEN
  SPEC_TAC(`(b:int) rem &7`,`s:int`) THEN
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC INT_REDUCE_CONV);;

let FTJ_NOROOT_Q2 = prove
 (`!v. rational v ==>
       ~(v pow 2 + &10 * v + &5 = &0)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RATIONAL_COPRIME_FRAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP FTJ_COPRIME_REM7)
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `~(real_of_int b = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `a pow 2 + &10 * a * b + &5 * b pow 2 = &0:int`
  MP_TAC THENL
   [REWRITE_TAC[int_eq; int_pow_th; int_mul_th; int_sub_th; int_add_th;
                int_neg_th; int_of_num_th] THEN
    MAP_EVERY UNDISCH_TAC
     [`(real_of_int a / real_of_int b) pow 2
       + &10 * (real_of_int a / real_of_int b) + &5 = &0`;
      `~(real_of_int b = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `&7:int` o AP_TERM `(rem):int->int->int`) THEN
  REWRITE_TAC[INT_REM_ZERO] THEN
  SUBGOAL_THEN
   `(a pow 2 + &10 * a * b + &5 * b pow 2) rem &7 =
    ((a rem &7) pow 2 + &10 * (a rem &7) * (b rem &7)
     + &5 * (b rem &7) pow 2) rem &7`
  SUBST1_TAC THENL
   [CONV_TAC(BINOP_CONV INT_REM_DOWN_CONV) THEN REFL_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~((a:int) rem &7 = &0 /\ (b:int) rem &7 = &0)` THEN
  MP_TAC(SPEC `b:int` FTJ_REM7_CASES) THEN
  MP_TAC(SPEC `a:int` FTJ_REM7_CASES) THEN
  SPEC_TAC(`(a:int) rem &7`,`r:int`) THEN
  SPEC_TAC(`(b:int) rem &7`,`s:int`) THEN
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC INT_REDUCE_CONV);;

let FTJ_NOROOT_C3 = prove
 (`!v. rational v ==>
       ~(&2 * v pow 3 + &7 * v pow 2 + &32 * v + &135 = &0)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RATIONAL_COPRIME_FRAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP FTJ_COPRIME_REM7)
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `~(real_of_int b = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&2 * a pow 3 + &7 * a pow 2 * b + &32 * a * b pow 2
    + &135 * b pow 3 = &0:int`
  MP_TAC THENL
   [REWRITE_TAC[int_eq; int_pow_th; int_mul_th; int_sub_th; int_add_th;
                int_neg_th; int_of_num_th] THEN
    MAP_EVERY UNDISCH_TAC
     [`&2 * (real_of_int a / real_of_int b) pow 3
       + &7 * (real_of_int a / real_of_int b) pow 2
       + &32 * (real_of_int a / real_of_int b) + &135 = &0`;
      `~(real_of_int b = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `&7:int` o AP_TERM `(rem):int->int->int`) THEN
  REWRITE_TAC[INT_REM_ZERO] THEN
  SUBGOAL_THEN
   `(&2 * a pow 3 + &7 * a pow 2 * b + &32 * a * b pow 2
     + &135 * b pow 3) rem &7 =
    (&2 * (a rem &7) pow 3 + &7 * (a rem &7) pow 2 * (b rem &7)
     + &32 * (a rem &7) * (b rem &7) pow 2 + &135 * (b rem &7) pow 3) rem &7`
  SUBST1_TAC THENL
   [CONV_TAC(BINOP_CONV INT_REM_DOWN_CONV) THEN REFL_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~((a:int) rem &7 = &0 /\ (b:int) rem &7 = &0)` THEN
  MP_TAC(SPEC `b:int` FTJ_REM7_CASES) THEN
  MP_TAC(SPEC `a:int` FTJ_REM7_CASES) THEN
  SPEC_TAC(`(a:int) rem &7`,`r:int`) THEN
  SPEC_TAC(`(b:int) rem &7`,`s:int`) THEN
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC INT_REDUCE_CONV);;

let FTJ_NOROOT_C7 = prove
 (`!v. rational v ==>
       ~(&107 * v pow 7 + &3840 * v pow 6 + &82505 * v pow 5
         + &1249955 * v pow 4 + &8194730 * v pow 3 - &18328530 * v pow 2
         - &319467500 * v - &216421875 = &0)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RATIONAL_COPRIME_FRAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP FTJ_COPRIME_REM7)
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `~(real_of_int b = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&107 * a pow 7 + &3840 * a pow 6 * b + &82505 * a pow 5 * b pow 2
    + &1249955 * a pow 4 * b pow 3 + &8194730 * a pow 3 * b pow 4
    - &18328530 * a pow 2 * b pow 5 - &319467500 * a * b pow 6
    - &216421875 * b pow 7 = &0:int`
  MP_TAC THENL
   [REWRITE_TAC[int_eq; int_pow_th; int_mul_th; int_sub_th; int_add_th;
                int_neg_th; int_of_num_th] THEN
    MAP_EVERY UNDISCH_TAC
     [`&107 * (real_of_int a / real_of_int b) pow 7
       + &3840 * (real_of_int a / real_of_int b) pow 6
       + &82505 * (real_of_int a / real_of_int b) pow 5
       + &1249955 * (real_of_int a / real_of_int b) pow 4
       + &8194730 * (real_of_int a / real_of_int b) pow 3
       - &18328530 * (real_of_int a / real_of_int b) pow 2
       - &319467500 * (real_of_int a / real_of_int b) - &216421875 = &0`;
      `~(real_of_int b = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `&7:int` o AP_TERM `(rem):int->int->int`) THEN
  REWRITE_TAC[INT_REM_ZERO] THEN
  SUBGOAL_THEN
   `(&107 * a pow 7 + &3840 * a pow 6 * b + &82505 * a pow 5 * b pow 2
     + &1249955 * a pow 4 * b pow 3 + &8194730 * a pow 3 * b pow 4
     - &18328530 * a pow 2 * b pow 5 - &319467500 * a * b pow 6
     - &216421875 * b pow 7) rem &7 =
    (&107 * (a rem &7) pow 7 + &3840 * (a rem &7) pow 6 * (b rem &7)
     + &82505 * (a rem &7) pow 5 * (b rem &7) pow 2
     + &1249955 * (a rem &7) pow 4 * (b rem &7) pow 3
     + &8194730 * (a rem &7) pow 3 * (b rem &7) pow 4
     - &18328530 * (a rem &7) pow 2 * (b rem &7) pow 5
     - &319467500 * (a rem &7) * (b rem &7) pow 6
     - &216421875 * (b rem &7) pow 7) rem &7`
  SUBST1_TAC THENL
   [CONV_TAC(BINOP_CONV INT_REM_DOWN_CONV) THEN REFL_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~((a:int) rem &7 = &0 /\ (b:int) rem &7 = &0)` THEN
  MP_TAC(SPEC `b:int` FTJ_REM7_CASES) THEN
  MP_TAC(SPEC `a:int` FTJ_REM7_CASES) THEN
  SPEC_TAC(`(a:int) rem &7`,`r:int`) THEN
  SPEC_TAC(`(b:int) rem &7`,`s:int`) THEN
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The exceptional loci Dx = 0 and Dy = 0 have no rational points with       *)
(* v <> 0 (elimination certificates, then the rational root lemmas).         *)
(* ------------------------------------------------------------------------- *)

let FTJ_DX_CERT = prove
 (`!u v. &27 * v pow 2 * (v pow 2 + &4 * v - &1) pow 2 *
        (v pow 2 + &10 * v + &5) pow 3 *
        (&2 * v pow 3 + &7 * v pow 2 + &32 * v + &135) =
        (--(u pow 3 * v pow 7) - &247 * u pow 3 * v pow 5
         - &5010 * u pow 3 * v pow 4 - &26525 * u pow 3 * v pow 3
         - &79750 * u pow 3 * v pow 2 - &421875 * u pow 3 * v
         - &90 * u pow 2 * v pow 7 - &2781 * u pow 2 * v pow 6
         - &45126 * u pow 2 * v pow 5 - &355860 * u pow 2 * v pow 4
         - &1538100 * u pow 2 * v pow 3 - &5331375 * u pow 2 * v pow 2
         - &15187500 * u pow 2 * v - &864 * u * v pow 8 - &27594 * u * v pow 7
         - &358830 * u * v pow 6 - &2551392 * u * v pow 5
         - &11762010 * u * v pow 4 - &42506100 * u * v pow 3
         - &110106000 * u * v pow 2 - &113906250 * u * v + v pow 12
         + &30 * v pow 11 + &346 * v pow 10 + &2110 * v pow 9 + &9020 * v pow 8
         + &31004 * v pow 7 + &64034 * v pow 6 + &45344 * v pow 5
         + &10440 * v pow 4 + &481500 * v pow 3 + &2989000 * v pow 2
         + &7437500 * v + &52734375) *
        (&1458 * v + &621 * v pow 2 + &54 * v pow 3 - &250 * u - &7 * u * v
         - &24 * u * v pow 2 - u * v pow 3 - &15 * u pow 2
         + &4 * u pow 2 * v) +
        (&4 * u * v pow 7 - &15 * u * v pow 6 + &988 * u * v pow 5
         + &16335 * u * v pow 4 + &30950 * u * v pow 3 - &78875 * u * v pow 2
         + &491250 * u * v - &6328125 * u - v pow 9 - &24 * v pow 8
         - &38 * v pow 7 - &874 * v pow 6 - &45273 * v pow 5
         - &654680 * v pow 4 - &4073750 * v pow 3 - &16221000 * v pow 2
         - &59796250 * v - &105468750) *
        ((u + &27) * (u + &3) pow 3 * v - u * (v pow 2 + &10 * v + &5) pow 3)`,
  REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;

let FTJ_DX_NZ = prove
 (`!u v. rational v /\ ~(v = &0) /\ (u + &27) * (u + &3) pow 3 * v
        - u * (v pow 2 + &10 * v + &5) pow 3 = &0
        ==> ~(&1458 * v + &621 * v pow 2 + &54 * v pow 3 - &250 * u
              - &7 * u * v - &24 * u * v pow 2 - u * v pow 3 - &15 * u pow 2
              + &4 * u pow 2 * v = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`u:real`; `v:real`] FTJ_DX_CERT) THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_ENTIRE;
                  REAL_POW_EQ_0] THEN
  ASM_SIMP_TAC[FTJ_NOROOT_Q1; FTJ_NOROOT_Q2; FTJ_NOROOT_C3] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let FTJ_DY_CERT = prove
 (`!u v. &27 * v pow 3 * (v pow 2 + &4 * v - &1) pow 2 *
        (v pow 2 + &10 * v + &5) pow 3 *
        (&107 * v pow 7 + &3840 * v pow 6 + &82505 * v pow 5
        + &1249955 * v pow 4 + &8194730 * v pow 3
        - &18328530 * v pow 2 - &319467500 * v - &216421875) =
        (--(u pow 3 * v pow 12) - &29 * u pow 3 * v pow 11
         - &594 * u pow 3 * v pow 10 - &8155 * u pow 3 * v pow 9
         - &103785 * u pow 3 * v pow 8 - &3169265 * u pow 3 * v pow 7
         - &86324325 * u pow 3 * v pow 6 - &1605088245 * u pow 3 * v pow 5
         - &18693574625 * u pow 3 * v pow 4 - &117679953125 * u pow 3 * v pow 3
         - &324019531250 * u pow 3 * v pow 2 - &177978515625 * u pow 3 * v
         - &36 * u pow 2 * v pow 12 - &1044 * u pow 2 * v pow 11
         - &35829 * u pow 2 * v pow 10 - &1462005 * u pow 2 * v pow 9
         - &43980435 * u pow 2 * v pow 8 - &1021704345 * u pow 2 * v pow 7
         - &17343858375 * u pow 2 * v pow 6 - &198677481210 * u pow 2 * v pow 5
         - &1449385033500 * u pow 2 * v pow 4
         - &6175982812500 * u pow 2 * v pow 3
         - &12702673828125 * u pow 2 * v pow 2 - &6407226562500 * u pow 2 * v
         - &3159 * u * v pow 12 - &368631 * u * v pow 11
         - &17159526 * u * v pow 10 - &498319020 * u * v pow 9
         - &10341627615 * u * v pow 8 - &153508887315 * u * v pow 7
         - &1568358684225 * u * v pow 6 - &10573044119145 * u * v pow 5
         - &44600004057375 * u * v pow 4 - &107649194484375 * u * v pow 3
         - &124852218750000 * u * v pow 2 - &48054199218750 * u * v + v pow 17
         + &59 * v pow 16 + &1779 * v pow 15 + &36410 * v pow 14
         + &502595 * v pow 13 + &4084505 * v pow 12 + &12883620 * v pow 11
         - &58668275 * v pow 10 - &636280175 * v pow 9 - &1925901050 * v pow 8
         - &2147738995 * v pow 7 - &614536200 * v pow 6 + &5765132090 * v pow 5
         + &123796862000 * v pow 4 + &1743209078125 * v pow 3
         + &12829949218750 * v pow 2 + &39434570312500 * v + &22247314453125) *
        (&134136 * v + &43011 * v pow 2 + &2889 * v pow 3 - &23000 * u
         + &290 * u * v + &2930 * u * v pow 2 + &225 * u * v pow 3
         - &1125 * u pow 2 - &484 * u pow 2 * v - &44 * u pow 2 * v pow 2
         - u pow 2 * v pow 3 + &5 * u pow 3 * v) +
        (&5 * u pow 2 * v pow 12 + &145 * u pow 2 * v pow 11
         + &2970 * u pow 2 * v pow 10 + &40775 * u pow 2 * v pow 9
         + &518925 * u pow 2 * v pow 8 + &15846325 * u pow 2 * v pow 7
         + &431621625 * u pow 2 * v pow 6 + &8025441225 * u pow 2 * v pow 5
         + &93467873125 * u pow 2 * v pow 4 + &588399765625 * u pow 2 * v pow 3
         + &1620097656250 * u pow 2 * v pow 2 + &889892578125 * u pow 2 * v
         - u * v pow 14 - &73 * u * v pow 13 - &2354 * u * v pow 12
         - &49452 * u * v pow 11 - &710501 * u * v pow 10
         - &6508950 * u * v pow 9 - &83957425 * u * v pow 8
         - &2515986905 * u * v pow 7 - &63482940455 * u * v pow 6
         - &1109703290880 * u * v pow 5 - &12473270127875 * u * v pow 4
         - &82724684156250 * u * v pow 3 - &291856601562500 * u * v pow 2
         - &450663574218750 * u * v - &200225830078125 * u + &225 * v pow 14
         + &9455 * v pow 13 + &218910 * v pow 12 + &3560705 * v pow 11
         + &30500410 * v pow 10 + &16024145 * v pow 9 - &2088187870 * v pow 8
         - &39341525435 * v pow 7 - &863293801885 * v pow 6
         - &15242816706935 * v pow 5 - &176448256813000 * v pow 4
         - &1233994691000000 * v pow 3 - &4775516589843750 * v pow 2
         - &8568552490234375 * v - &4093505859375000) *
        ((u + &27) * (u + &3) pow 3 * v - u * (v pow 2 + &10 * v + &5) pow 3)`,
  REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;

let FTJ_DY_NZ = prove
 (`!u v. rational v /\ ~(v = &0) /\ (u + &27) * (u + &3) pow 3 * v
        - u * (v pow 2 + &10 * v + &5) pow 3 = &0
        ==> ~(&134136 * v + &43011 * v pow 2 + &2889 * v pow 3 - &23000 * u
              + &290 * u * v + &2930 * u * v pow 2 + &225 * u * v pow 3
              - &1125 * u pow 2 - &484 * u pow 2 * v - &44 * u pow 2 * v pow 2
              - u pow 2 * v pow 3 + &5 * u pow 3 * v = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`u:real`; `v:real`] FTJ_DY_CERT) THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_ENTIRE;
                  REAL_POW_EQ_0] THEN
  ASM_SIMP_TAC[FTJ_NOROOT_Q1; FTJ_NOROOT_Q2; FTJ_NOROOT_C7] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The fibres over the five x-coordinates of the affine rational points of   *)
(* 15a1: q1^2 q2^3 c3 (a u + b)^m (or q1^2 q2^3 c3 at x = -1, a cusp) lies   *)
(* in the ideal generated by Nx - x0 Dx and hpsi.                            *)
(* ------------------------------------------------------------------------- *)

let FTJ_XFIBER1_CERT = prove
 (`!u v. &5 * (v pow 2 + &4 * v - &1) pow 2 * (v pow 2 + &10 * v + &5) pow 3 *
        (&2 * v pow 3 + &7 * v pow 2 + &32 * v + &135) * (&32 * u + &729) =
        (--(&27 * u pow 3 * v pow 6) - &221 * u pow 3 * v pow 5
         - &874 * u pow 3 * v pow 4 - &2950 * u pow 3 * v pow 3
         - &5819 * u pow 3 * v pow 2 - &3645 * u pow 3 * v
         - &980 * u pow 2 * v pow 6 - &8920 * u pow 2 * v pow 5
         - &38652 * u pow 2 * v pow 4 - &123460 * u pow 2 * v pow 3
         - &226752 * u pow 2 * v pow 2 - &132660 * u pow 2 * v
         + &16 * u * v pow 8 + &518 * u * v pow 7 - &1427 * u * v pow 6
         - &62431 * u * v pow 5 - &448354 * u * v pow 4
         - &1489900 * u * v pow 3 - &2234299 * u * v pow 2 - &1044795 * u * v
         + &27 * v pow 11 + &999 * v pow 10 + &14877 * v pow 9
         + &118827 * v pow 8 + &609498 * v pow 7 + &2383830 * v pow 6
         + &6961680 * v pow 5 + &11523708 * v pow 4 + &6683715 * v pow 3
         + &386883 * v pow 2 + &133515 * v + &455625) *
        ((&135 - &1701 * v - &972 * v pow 2 - &108 * v pow 3 + &250 * u
          - &146 * u * v - &12 * u * v pow 2 - &8 * u * v pow 3 + &15 * u pow 2
          - &13 * u pow 2 * v) -
         -- &2 * (&1458 * v + &621 * v pow 2 + &54 * v pow 3 - &250 * u
          - &7 * u * v - &24 * u * v pow 2 - u * v pow 3 - &15 * u pow 2
          + &4 * u pow 2 * v)) +
        (--(&135 * u * v pow 6) - &1510 * u * v pow 5 - &7685 * u * v pow 4
         - &27860 * u * v pow 3 - &73345 * u * v pow 2 - &105510 * u * v
         - &54675 * u - &270 * v pow 8 - &3830 * v pow 7 - &26360 * v pow 6
         - &128990 * v pow 5 - &480680 * v pow 4 - &1270210 * v pow 3
         - &2232480 * v pow 2 - &2304170 * v - &932850) *
        ((u + &27) * (u + &3) pow 3 * v - u * (v pow 2 + &10 * v + &5) pow 3)`,
  REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;

let FTJ_XFIBER2_CERT = prove
 (`!u v. &5 * (v pow 2 + &4 * v - &1) pow 2 * (v pow 2 + &10 * v + &5) pow 3 *
        (&2 * v pow 3 + &7 * v pow 2 + &32 * v + &135) *
        (&2 * u + &729) pow 2 =
        (--(&200 * u pow 3 * v pow 6) + &24743 * u pow 3 * v pow 5
         + &15051 * u pow 3 * v pow 4 - &162715 * u pow 3 * v pow 3
         + &599673 * u pow 3 * v pow 2 - &2657160 * u pow 3 * v
         + &40 * u pow 2 * v pow 8 - &2476 * u pow 2 * v pow 7
         - &20348 * u pow 2 * v pow 6 + &1008050 * u pow 2 * v pow 5
         + &1099811 * u pow 2 * v pow 4 - &7156945 * u pow 2 * v pow 3
         + &3666149 * u pow 2 * v pow 2 - &95625705 * u pow 2 * v
         - &8 * u * v pow 10 + &572 * u * v pow 9 + &1460 * u * v pow 8
         - &374668 * u * v pow 7 - &3995782 * u * v pow 6
         - &2897347 * u * v pow 5 + &1849041 * u * v pow 4
         - &158117765 * u * v pow 3 - &452633267 * u * v pow 2
         - &710834860 * u * v - &19683 * v pow 10 - &610173 * v pow 9
         - &7282710 * v pow 8 - &45605511 * v pow 7 - &196613487 * v pow 6
         - &685927035 * v pow 5 - &1466621154 * v pow 4 - &1104712020 * v pow 3
         - &20484171 * v pow 2 + &22930695 * v + &332150625) *
        ((&135 - &1701 * v - &972 * v pow 2 - &108 * v pow 3 + &250 * u
          - &146 * u * v - &12 * u * v pow 2 - &8 * u * v pow 3 + &15 * u pow 2
          - &13 * u pow 2 * v) -
         &3 * (&1458 * v + &621 * v pow 2 + &54 * v pow 3 - &250 * u
          - &7 * u * v - &24 * u * v pow 2 - u * v pow 3 - &15 * u pow 2
          + &4 * u pow 2 * v)) +
        (--(&5000 * u * v pow 6) + &630575 * u * v pow 5
         - &1108305 * u * v pow 4 - &4970935 * u * v pow 3
         + &24754725 * u * v pow 2 - &102409380 * u * v + &159429600 * u
         + &71415 * v pow 7 - &1614465 * v pow 6 + &5297670 * v pow 5
         - &3189105 * v pow 4 - &150615180 * v pow 3 + &27004050 * v pow 2
         + &144308115 * v + &2655236700) *
        ((u + &27) * (u + &3) pow 3 * v - u * (v pow 2 + &10 * v + &5) pow 3)`,
  REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;

let FTJ_XFIBER3_CERT = prove
 (`!u v. &27 * (v pow 2 + &4 * v - &1) pow 2 * (v pow 2 + &10 * v + &5) pow 3 *
        (&2 * v pow 3 + &7 * v pow 2 + &32 * v + &135) =
        (u pow 3 * v pow 5 + &5 * u pow 3 * v pow 4 + &27 * u pow 3 * v pow 3
         + &95 * u pow 3 * v pow 2 + &30 * u pow 2 * v pow 5
         + &141 * u pow 2 * v pow 4 + &981 * u pow 2 * v pow 3
         + &3615 * u pow 2 * v pow 2 + &225 * u pow 2 * v - &6 * u * v pow 6
         - &81 * u * v pow 5 - &1365 * u * v pow 4 + &2097 * u * v pow 3
         + &26295 * u * v pow 2 + &5700 * u * v - v pow 10 - &35 * v pow 9
         - &486 * v pow 8 - &3585 * v pow 7 - &17225 * v pow 6
         - &64689 * v pow 5 - &173674 * v pow 4 - &234364 * v pow 3
         - &75585 * v pow 2 + &125 * v + &3375) *
        ((&135 - &1701 * v - &972 * v pow 2 - &108 * v pow 3 + &250 * u
          - &146 * u * v - &12 * u * v pow 2 - &8 * u * v pow 3 + &15 * u pow 2
          - &13 * u pow 2 * v) -
         -- &1 * (&1458 * v + &621 * v pow 2 + &54 * v pow 3 - &250 * u
          - &7 * u * v - &24 * u * v pow 2 - u * v pow 3 - &15 * u pow 2
          + &4 * u pow 2 * v)) +
        (&9 * u * v pow 5 + &45 * u * v pow 4 + &243 * u * v pow 3
         + &855 * u * v pow 2 + &9 * v pow 7 + &81 * v pow 6 + &522 * v pow 5
         + &2241 * v pow 4 + &7632 * v pow 3 + &16290 * v pow 2 + &2025 * v) *
        ((u + &27) * (u + &3) pow 3 * v - u * (v pow 2 + &10 * v + &5) pow 3)`,
  REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;

let FTJ_XFIBER4_CERT = prove
 (`!u v. &135 * (v pow 2 + &4 * v - &1) pow 2 *
        (v pow 2 + &10 * v + &5) pow 3 *
        (&2 * v pow 3 + &7 * v pow 2 + &32 * v + &135) * (u + &32) =
        (&16 * u pow 3 * v pow 5 - &16 * u pow 3 * v pow 4
         - &288 * u pow 3 * v pow 3 - &544 * u pow 3 * v pow 2
         - &4320 * u pow 3 * v - &6 * u pow 2 * v pow 7
         - &87 * u pow 2 * v pow 6 + &159 * u pow 2 * v pow 5
         - &1806 * u pow 2 * v pow 4 - &16944 * u pow 2 * v pow 3
         - &45867 * u pow 2 * v pow 2 - &155385 * u pow 2 * v
         - &24 * u * v pow 8 - &816 * u * v pow 7 - &8646 * u * v pow 6
         - &34854 * u * v pow 5 - &116436 * u * v pow 4 - &462348 * u * v pow 3
         - &1081374 * u * v pow 2 - &1159470 * u * v - &16 * v pow 10
         - &488 * v pow 9 - &5724 * v pow 8 - &35346 * v pow 7
         - &151679 * v pow 6 - &525561 * v pow 5 - &1102426 * v pow 4
         - &800524 * v pow 3 - &4107 * v pow 2 + &118415 * v + &540000) *
        ((&135 - &1701 * v - &972 * v pow 2 - &108 * v pow 3 + &250 * u
          - &146 * u * v - &12 * u * v pow 2 - &8 * u * v pow 3 + &15 * u pow 2
          - &13 * u pow 2 * v) -
         &8 * (&1458 * v + &621 * v pow 2 + &54 * v pow 3 - &250 * u
          - &7 * u * v - &24 * u * v pow 2 - u * v pow 3 - &15 * u pow 2
          + &4 * u pow 2 * v)) +
        (&720 * u * v pow 5 - &2880 * u * v pow 4 - &10800 * u * v pow 3
         + &14400 * u * v pow 2 - &120960 * u * v + &583200 * u
         - &270 * v pow 7 - &5985 * v pow 6 - &2700 * v pow 5
         + &15345 * v pow 4 - &21870 * v pow 3 + &1081665 * v pow 2
         + &4389480 * v + &9701775) *
        ((u + &27) * (u + &3) pow 3 * v - u * (v pow 2 + &10 * v + &5) pow 3)`,
  REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;

let FTJ_XFIBER5_CERT = prove
 (`!u v. &135 * (v pow 2 + &4 * v - &1) pow 2 *
        (v pow 2 + &10 * v + &5) pow 3 *
        (&2 * v pow 3 + &7 * v pow 2 + &32 * v + &135) * (u + &2) pow 2 =
        (--(&256 * u pow 3 * v pow 5) - &2072 * u pow 3 * v pow 4
         - &8040 * u pow 3 * v pow 3 - &5576 * u pow 3 * v pow 2
         - &1080 * u pow 3 * v + &72 * u pow 2 * v pow 7
         + &1836 * u pow 2 * v pow 6 + &4800 * u pow 2 * v pow 5
         - &43392 * u pow 2 * v pow 4 - &234720 * u pow 2 * v pow 3
         - &166188 * u pow 2 * v pow 2 - &32040 * u pow 2 * v
         - &24 * u * v pow 10 - &804 * u * v pow 9 - &10440 * u * v pow 8
         - &67644 * u * v pow 7 - &239376 * u * v pow 6 - &559476 * u * v pow 5
         - &1231152 * u * v pow 4 - &1871340 * u * v pow 3
         - &991296 * u * v pow 2 - &163680 * u * v + &16 * v pow 10
         + &416 * v pow 9 + &4320 * v pow 8 + &24672 * v pow 7
         + &104384 * v pow 6 + &361320 * v pow 5 + &747988 * v pow 4
         + &619480 * v pow 3 + &715152 * v pow 2 + &396160 * v + &67500) *
        ((&135 - &1701 * v - &972 * v pow 2 - &108 * v pow 3 + &250 * u
          - &146 * u * v - &12 * u * v pow 2 - &8 * u * v pow 3 + &15 * u pow 2
          - &13 * u pow 2 * v) -
         --(&13) / &4 * (&1458 * v + &621 * v pow 2 + &54 * v pow 3 - &250 * u
          - &7 * u * v - &24 * u * v pow 2 - u * v pow 3 - &15 * u pow 2
          + &4 * u pow 2 * v)) +
        (--(&8640 * u * v pow 4) - &69930 * u * v pow 3 - &271350 * u * v pow 2
         - &188190 * u * v - &36450 * u - &2880 * v pow 7 - &43920 * v pow 6
         - &258165 * v pow 5 - &806940 * v pow 4 - &1983240 * v pow 3
         - &3713850 * v pow 2 - &2152755 * v - &376650) *
        ((u + &27) * (u + &3) pow 3 * v - u * (v pow 2 + &10 * v + &5) pow 3)`,
  REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;

let FTJ_FIBERS = prove
 (`!u v Nx Dx.
        rational v /\ (u + &27) * (u + &3) pow 3 * v
        - u * (v pow 2 + &10 * v + &5) pow 3 = &0 /\
        Nx = &135 - &1701 * v - &972 * v pow 2 - &108 * v pow 3 + &250 * u
             - &146 * u * v - &12 * u * v pow 2 - &8 * u * v pow 3
             + &15 * u pow 2 - &13 * u pow 2 * v /\
        Dx = &1458 * v + &621 * v pow 2 + &54 * v pow 3 - &250 * u - &7 * u * v
             - &24 * u * v pow 2 - u * v pow 3 - &15 * u pow 2
             + &4 * u pow 2 * v /\
        (Nx = -- &2 * Dx \/ Nx = &3 * Dx \/ Nx = -- &1 * Dx
         \/ Nx = &8 * Dx \/ Nx = --(&13) / &4 * Dx)
        ==> u = -- &2 \/ u = --(&729) / &2 \/ u = --(&32) \/
            u = --(&729) / &32`,
  let tac th =
    MP_TAC(SPECL [`u:real`; `v:real`] th) THEN
    ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RZERO; REAL_ADD_RID;
                    REAL_ENTIRE; REAL_POW_EQ_0; ARITH_EQ] THEN
    ASM_SIMP_TAC[FTJ_NOROOT_Q1; FTJ_NOROOT_Q2; FTJ_NOROOT_C3] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC in
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   [tac FTJ_XFIBER1_CERT; tac FTJ_XFIBER2_CERT; tac FTJ_XFIBER3_CERT;
    tac FTJ_XFIBER4_CERT; tac FTJ_XFIBER5_CERT]);;

(* ------------------------------------------------------------------------- *)
(* The points (Nx/Dx, Ny/Dy) lie on 15a1, so u is one of four values.        *)
(* ------------------------------------------------------------------------- *)

let FTJ_DIV_EQ = prove
 (`!x d c:real. ~(d = &0) ==> (x / d = c <=> x = c * d)`,
  CONV_TAC REAL_FIELD);;

let FTJ_CURVE_DIV = prove
 (`!Nx Dx Ny Dy.
        ~(Dx = &0) /\ ~(Dy = &0) /\
        Ny pow 2 * Dx pow 3 + Nx * Ny * Dx pow 2 * Dy + Ny * Dx pow 3 * Dy
        - Nx pow 3 * Dy pow 2 - Nx pow 2 * Dx * Dy pow 2
        + &10 * Nx * Dx pow 2 * Dy pow 2 + &10 * Dx pow 3 * Dy pow 2 = &0
        ==> (Ny / Dy) pow 2 + Nx / Dx * Ny / Dy + Ny / Dy =
            (Nx / Dx) pow 3 + (Nx / Dx) pow 2 - &10 * Nx / Dx - &10`,
  REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD);;

let FTJ_CORE = prove
 (`!u v. rational u /\ rational v /\ ~(v = &0) /\
        (u + &27) * (u + &3) pow 3 * v
        - u * (v pow 2 + &10 * v + &5) pow 3 = &0
        ==> u = -- &2 \/ u = --(&729) / &2 \/ u = --(&32) \/
            u = --(&729) / &32`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`u:real`; `v:real`] FTJ_DX_NZ) THEN
  MP_TAC(SPECL [`u:real`; `v:real`] FTJ_DY_NZ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `Nx = &135 - &1701 * v - &972 * v pow 2 - &108 * v pow 3
    + &250 * u - &146 * u * v - &12 * u * v pow 2 - &8 * u * v pow 3
    + &15 * u pow 2 - &13 * u pow 2 * v` THEN
  ABBREV_TAC `Dx = &1458 * v + &621 * v pow 2 + &54 * v pow 3 - &250 * u
    - &7 * u * v - &24 * u * v pow 2 - u * v pow 3 - &15 * u pow 2
    + &4 * u pow 2 * v` THEN
  ABBREV_TAC `Ny = &64125 - &196047 * v - &86022 * v pow 2 - &5778 * v pow 3
    + &10125 * u - &79605 * u * v - &10035 * u * v pow 2 + &225 * u * v pow 3
    - &432 * u pow 2 * v + &63 * u pow 2 * v pow 2 + &27 * u pow 2 * v pow 3
    + &90 * u pow 3 * v` THEN
  ABBREV_TAC `Dy = &134136 * v + &43011 * v pow 2 + &2889 * v pow 3
    - &23000 * u + &290 * u * v + &2930 * u * v pow 2 + &225 * u * v pow 3
    - &1125 * u pow 2 - &484 * u pow 2 * v - &44 * u pow 2 * v pow 2
    - u pow 2 * v pow 3 + &5 * u pow 3 * v` THEN
  MP_TAC(SPECL [`u:real`; `v:real`; `Nx:real`; `Dx:real`; `Ny:real`;
                `Dy:real`] FIFTEEN_BIRATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Nx / Dx`; `Ny / Dy`] FIFTEEN_A1_POINTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["Nx"; "Dx"] THEN RATIONAL_TAC;
      MAP_EVERY EXPAND_TAC ["Ny"; "Dy"] THEN RATIONAL_TAC;
      MATCH_MP_TAC FTJ_CURVE_DIV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (TAUT
   `a /\ b \/ c /\ d \/ a /\ e \/ f /\ g \/ h /\ i \/ j /\ k \/ h /\ l
    ==> a \/ c \/ f \/ h \/ j`)) THEN
  ASM_SIMP_TAC[FTJ_DIV_EQ] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`u:real`; `v:real`; `Nx:real`; `Dx:real`] FTJ_FIBERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

let FIFTEEN_ISOGENY_J = prove
 (`!D C u v.
        rational D /\ rational C /\ rational u /\ rational v /\ ~(D = &0) /\
        (u + &27) * (u + &3) pow 3 * D = C * u /\
        (v pow 2 + &10 * v + &5) pow 3 * D = C * v
        ==> C = --(&25) / &2 * D \/ C = --(&349938025) / &8 * D \/
            C = --(&121945) / &32 * D \/ C = &46969655 / &32768 * D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(u = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `(u + &27) * (u + &3) pow 3 * D = C * u` THEN
    UNDISCH_TAC `~(D = &0)` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(v = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `(v pow 2 + &10 * v + &5) pow 3 * D = C * v` THEN
    UNDISCH_TAC `~(D = &0)` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u + &27) * (u + &3) pow 3 * v - u * (v pow 2 + &10 * v + &5) pow 3 = &0`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `((u + &27) * (u + &3) pow 3 * v - u * (v pow 2 + &10 * v + &5) pow 3) *
      D = &0`
    MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(u + &27) * (u + &3) pow 3 * D = C * u`;
        `(v pow 2 + &10 * v + &5) pow 3 * D = C * v`] THEN
      CONV_TAC REAL_RING;
      ASM_REWRITE_TAC[REAL_ENTIRE]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`u:real`; `v:real`] FTJ_CORE) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(u + &27) * (u + &3) pow 3 * D = C * u` THEN
  UNDISCH_TAC `~(D = &0)` THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Classification, and semistable curves.                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The 5-adic arithmetic: a c^3 = 5^e m d with e = 1, 2 and 5 dividing       *)
(* neither a nor m forces 5 | c and 5 | d.                                   *)
(* ------------------------------------------------------------------------- *)

let FTC_FIVE_DIVIDES = prove
 (`!a m c d:int.
        ~(&5 divides a) /\ ~(&5 divides m) /\
        (a * c pow 3 = &5 * m * d \/ a * c pow 3 = &25 * m * d)
        ==> &5 divides c /\ &5 divides d`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `prime 5` ASSUME_TAC THENL [CONV_TAC PRIME_CONV; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(&5:int) divides c` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `3` THEN
    ASM_REWRITE_TAC[INT_PRIME] THEN
    SUBGOAL_THEN `(&5:int) divides a * c pow 3` MP_TAC THENL
     [REWRITE_TAC[int_divides] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THENL
       [EXISTS_TAC `m * d:int`; EXISTS_TAC `&5 * m * d:int`] THEN
      INT_ARITH_TAC;
      ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&5:int) divides m * d` MP_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `t:int` SUBST_ALL_TAC o
      REWRITE_RULE[int_divides]) THEN
    REWRITE_TAC[int_divides] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC) THEN
    REWRITE_TAC[INT_POW_MUL] THEN CONV_TAC(ONCE_DEPTH_CONV INT_POW_CONV) THENL
     [DISCH_TAC THEN EXISTS_TAC `(&5 * a * t pow 3):int`;
      DISCH_TAC THEN EXISTS_TAC `(a * t pow 3):int`] THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ]]);;

let FTC_FIVE_J = prove
 (`!c d:int.
        real_of_int c pow 3 = --(&25) / &2 * real_of_int d \/
        real_of_int c pow 3 = --(&349938025) / &8 * real_of_int d \/
        real_of_int c pow 3 = --(&121945) / &32 * real_of_int d \/
        real_of_int c pow 3 = &46969655 / &32768 * real_of_int d
        ==> &5 divides c /\ &5 divides d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REAL_ARITH
   `!x y. (x = --(&25) / &2 * y <=> &2 * x = &25 * --(&1) * y) /\
          (x = --(&349938025) / &8 * y <=>
           &8 * x = &25 * --(&13997521) * y) /\
          (x = --(&121945) / &32 * y <=> &32 * x = &5 * --(&24389) * y) /\
          (x = &46969655 / &32768 * y <=>
           &32768 * x = &5 * &9393931 * y)`] THEN
  REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN
  STRIP_TAC THEN MATCH_MP_TAC FTC_FIVE_DIVIDES THENL
   [EXISTS_TAC `&2:int` THEN EXISTS_TAC `--(&1):int`;
    EXISTS_TAC `&8:int` THEN EXISTS_TAC `--(&13997521):int`;
    EXISTS_TAC `&32:int` THEN EXISTS_TAC `--(&24389):int`;
    EXISTS_TAC `&32768:int` THEN EXISTS_TAC `&9393931:int`] THEN
  ASM_REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Both E[3] and E[5] reducible: j is a 15-isogeny j-invariant.              *)
(* ------------------------------------------------------------------------- *)

let EC_FIFTEEN_ISOGENY_CLASSIFICATION = prove
 (`!(k:A ring) A1 A2 A3 A4 A6.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ~ec_galois_irreducible (subfield_generated k {},k)
         I
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
         3 /\
        ~ec_galois_irreducible (subfield_generated k {},k)
         I
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
         5
        ==> real_of_int(ec_c4(integer_ring,A1,A2,A3,A4,A6)) pow 3 =
             --(&25) / &2 *
              real_of_int(ec_disc(integer_ring,A1,A2,A3,A4,A6)) \/
            real_of_int(ec_c4(integer_ring,A1,A2,A3,A4,A6)) pow 3 =
             --(&349938025) / &8 *
              real_of_int(ec_disc(integer_ring,A1,A2,A3,A4,A6)) \/
            real_of_int(ec_c4(integer_ring,A1,A2,A3,A4,A6)) pow 3 =
             --(&121945) / &32 *
              real_of_int(ec_disc(integer_ring,A1,A2,A3,A4,A6)) \/
            real_of_int(ec_c4(integer_ring,A1,A2,A3,A4,A6)) pow 3 =
             &46969655 / &32768 *
              real_of_int(ec_disc(integer_ring,A1,A2,A3,A4,A6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] EC_HAUPTMODUL_THREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] EC_HAUPTMODUL_FIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FIFTEEN_ISOGENY_J THEN
  MAP_EVERY EXISTS_TAC [`u:real`; `v:real`] THEN
  ASM_SIMP_TAC[RATIONAL_REAL_OF_INT; RATIONAL_POW] THEN
  ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* A model semistable at 5 has E[3] or E[5] irreducible.                     *)
(* ------------------------------------------------------------------------- *)

let EC_MOD_THREE_OR_FIVE_IRREDUCIBLE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (!q. prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
             ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)))
        ==> ec_galois_irreducible (subfield_generated k {},k)
         I
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
         3 \/
            ec_galois_irreducible (subfield_generated k {},k)
             I
             (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)
             5`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p /\ ~q ==> F) ==> p \/ q`) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] EC_FIFTEEN_ISOGENY_CLASSIFICATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FTC_FIVE_J) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `5`) THEN
  SUBGOAL_THEN `prime 5` (fun th -> REWRITE_TAC[th]) THENL
   [CONV_TAC PRIME_CONV; MESON_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecthreefive_iface;;
type_invention_error := ellport_ecthreefive_tie;;
