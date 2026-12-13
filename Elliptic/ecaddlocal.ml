(* ========================================================================= *)
(* The group law of a Weierstrass curve on points over local rings, in the   *)
(* vocabulary of the scheme files, with the ring-level facts it needs (part  *)
(* 1 of the relative group law):                                             *)
(*                                                                           *)
(*   the Y- and Z-coordinates of a point and of the two addition laws        *)
(*   cover: over any ring with Delta a unit they generate the unit ideal,    *)
(*   over a local ring one of them is a unit (EC_PCURVE_YZ_UNIT_IDEAL,       *)
(*   EC_PCURVE_YZ_LOCAL, EC_PADD_YZ_UNIT_IDEAL, EC_PADD_YZ_LOCAL); the       *)
(*   curve has only the charts Z = 1 and Y = 1                               *)
(*   for a1 = a3 = 0 the third law maps solutions to a solution over any     *)
(*   ring and is symmetric (EC_PADD3_PCURVE_A13, EC_PADD3_SYM_A13); for all  *)
(*   a1, ..., a6 it is a multiple of O at (P,-P), and its values at (P,Q)    *)
(*   and (Q,P) are proportional on the curve (EC_PADD3_NEG, EC_PADD3_SWAP)   *)
(*   weierstrass_form is our cubic (EC_WEIERSTRASS_FORM_EQ); for             *)
(*   a1 = a3 = 0 and Delta a unit, two points over a local ring s (c 1 or    *)
(*   c 2 a unit) have a sum, a point e with both laws at (c,d) carrier       *)
(*   multiples of e, unique up to a unit; O = (0,1,0) is neutral, -c is a    *)
(*   point with c + (-c) = O, and sums commute (EC_WEIERSTRASS_SUM_LOCAL,    *)
(*   EC_WEIERSTRASS_SUM_UNIQUE, EC_WEIERSTRASS_SUM_ZERO,                     *)
(*   EC_WEIERSTRASS_SUM_NEG, EC_WEIERSTRASS_SUM_COMM)                        *)
(*                                                                           *)
(* FLT/fibreproducts.ml is loaded with the constants V, Z, PI and FV of      *)
(* arithlib.ml hidden, if they exist, and type_invention_error off; both are *)
(* restored.                                                                 *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecindextwo.ml";;
needs "Elliptic/ecaddring.ml";;
let ecaddlocal_tie = !type_invention_error;;
let ecaddlocal_hide =
  filter (fun c -> can get_const_type c && not(is_hidden c))
         ["V"; "Z"; "PI"; "FV"];;
type_invention_error := false;;
do_list hide_constant ecaddlocal_hide;;
needs "FLT/fibreproducts.ml";;
do_list unhide_constant ecaddlocal_hide;;
type_invention_error := ecaddlocal_tie;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecaddlocal_iface = !the_interface;;
let ellport_ecaddlocal_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The third law: curve, symmetry, negation, swap.                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The projective equation for a1 = a3 = 0, in a cheaper form.               *)
(* ------------------------------------------------------------------------- *)

let BTL_PCURVE_A13_EQ = prove
 (`!(R:A ring) a2 a4 a6 X Y Z.
        a2 IN ring_carrier R /\ a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X IN ring_carrier R /\ Y IN ring_carrier R /\ Z IN ring_carrier R
        ==> (ring_add R (ring_add R (ring_mul R (ring_pow R Y 2) Z)
                (ring_mul R (ring_0 R) (ring_mul R X (ring_mul R Y Z))))
              (ring_mul R (ring_0 R) (ring_mul R Y (ring_pow R Z 2))) =
             ring_add R (ring_pow R X 3)
              (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X 2) Z))
                (ring_add R (ring_mul R a4 (ring_mul R X (ring_pow R Z 2)))
                          (ring_mul R a6 (ring_pow R Z 3)))) <=>
             ring_mul R Z (ring_mul R Y Y) =
             ring_add R
              (ring_mul R (ring_add R X (ring_mul R a2 Z)) (ring_mul R X X))
              (ring_mul R (ring_add R (ring_mul R a4 X) (ring_mul R a6 Z))
                          (ring_mul R Z Z)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* For a1 = a3 = 0 the third law stays on the curve over any ring.           *)
(* ------------------------------------------------------------------------- *)

let EC_PADD3_PCURVE_A13 = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 X4 Y4 Z4.
        a1 = ring_0 R /\ a3 = ring_0 R /\
        a2 IN ring_carrier R /\ a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y1 2) Z1)
                       (ring_mul R a1 (ring_mul R X1 (ring_mul R Y1 Z1))))
          (ring_mul R a3 (ring_mul R Y1 (ring_pow R Z1 2))) =
        ring_add R (ring_pow R X1 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X1 2) Z1))
            (ring_add R (ring_mul R a4 (ring_mul R X1 (ring_pow R Z1 2)))
                      (ring_mul R a6 (ring_pow R Z1 3)))) /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y2 2) Z2)
                       (ring_mul R a1 (ring_mul R X2 (ring_mul R Y2 Z2))))
          (ring_mul R a3 (ring_mul R Y2 (ring_pow R Z2 2))) =
        ring_add R (ring_pow R X2 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X2 2) Z2))
            (ring_add R (ring_mul R a4 (ring_mul R X2 (ring_pow R Z2 2)))
                      (ring_mul R a6 (ring_pow R Z2 3)))) /\
        ec_padd3 (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X4,Y4,Z4)
        ==> ring_add R (ring_add R (ring_mul R (ring_pow R Y4 2) Z4)
                           (ring_mul R a1 (ring_mul R X4 (ring_mul R Y4 Z4))))
              (ring_mul R a3 (ring_mul R Y4 (ring_pow R Z4 2))) =
            ring_add R (ring_pow R X4 3)
              (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X4 2) Z4))
                (ring_add R (ring_mul R a4 (ring_mul R X4 (ring_pow R Z4 2)))
                          (ring_mul R a6 (ring_pow R Z4 3))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`R:A ring`; `ring_0 R:A`; `a2:A`; `ring_0 R:A`; `a4:A`;
    `a6:A`; `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`; `X4:A`; `Y4:A`;
    `Z4:A`] PLC_PADD3_CARRIER) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BTL_PCURVE_A13_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_pair o rhs o concl)) THEN
  REWRITE_TAC[ec_padd3; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* For a1 = a3 = 0 the third law is symmetric (an identity).                 *)
(* ------------------------------------------------------------------------- *)

let EC_PADD3_SYM_A13 = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2.
        a1 = ring_0 R /\ a3 = ring_0 R /\
        a2 IN ring_carrier R /\ a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R
        ==> ec_padd3 (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) =
            ec_padd3 (R,a1,a2,a3,a4,a6) (X2,Y2,Z2) (X1,Y1,Z1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REWRITE_TAC[ec_padd3; PAIR_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The third law at P and -P is a multiple of O (an identity in Yn).         *)
(* ------------------------------------------------------------------------- *)

let EC_PADD3_NEG = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 Yn X4 Y4 Z4.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\
        a3 IN ring_carrier R /\ a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\
        Z1 IN ring_carrier R /\ Yn IN ring_carrier R /\
        ring_add R (ring_add R Y1 Yn)
          (ring_add R (ring_mul R a1 X1) (ring_mul R a3 Z1)) = ring_0 R /\
        ec_padd3 (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X1,Yn,Z1) = (X4,Y4,Z4)
        ==> X4 = ring_0 R /\ Z4 = ring_0 R`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_padd3; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* On the curve the third law at (P,Q) and at (Q,P) are proportional: the    *)
(* 2x2 minors lie in the ideal of the two curve equations (general a's).     *)
(* ------------------------------------------------------------------------- *)

let EC_PADD3_SWAP = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3 X4 Y4 Z4.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\
        a3 IN ring_carrier R /\ a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y1 2) Z1)
                       (ring_mul R a1 (ring_mul R X1 (ring_mul R Y1 Z1))))
          (ring_mul R a3 (ring_mul R Y1 (ring_pow R Z1 2))) =
        ring_add R (ring_pow R X1 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X1 2) Z1))
            (ring_add R (ring_mul R a4 (ring_mul R X1 (ring_pow R Z1 2)))
                      (ring_mul R a6 (ring_pow R Z1 3)))) /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y2 2) Z2)
                       (ring_mul R a1 (ring_mul R X2 (ring_mul R Y2 Z2))))
          (ring_mul R a3 (ring_mul R Y2 (ring_pow R Z2 2))) =
        ring_add R (ring_pow R X2 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X2 2) Z2))
            (ring_add R (ring_mul R a4 (ring_mul R X2 (ring_pow R Z2 2)))
                      (ring_mul R a6 (ring_pow R Z2 3)))) /\
        ec_padd3 (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3) /\
        ec_padd3 (R,a1,a2,a3,a4,a6) (X2,Y2,Z2) (X1,Y1,Z1) = (X4,Y4,Z4)
        ==> ring_mul R X3 Y4 = ring_mul R X4 Y3 /\
            ring_mul R X3 Z4 = ring_mul R X4 Z3 /\
            ring_mul R Y3 Z4 = ring_mul R Y4 Z3`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_padd3; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Y- and Z-coordinates cover.                                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A solution of the cubic over a field with Y = Z = 0 has X = 0.            *)
(* ------------------------------------------------------------------------- *)

let BYZ_FIELD_X_ZERO = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 X Y W.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        X IN ring_carrier f /\ Y IN ring_carrier f /\ W IN ring_carrier f /\
        ring_add f (ring_add f (ring_mul f (ring_pow f Y 2) W)
                       (ring_mul f a1 (ring_mul f X (ring_mul f Y W))))
          (ring_mul f a3 (ring_mul f Y (ring_pow f W 2))) =
        ring_add f (ring_pow f X 3)
          (ring_add f (ring_mul f a2 (ring_mul f (ring_pow f X 2) W))
            (ring_add f (ring_mul f a4 (ring_mul f X (ring_pow f W 2)))
                      (ring_mul f a6 (ring_pow f W 3))))
        ==> Y = ring_0 f /\ W = ring_0 f ==> X = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `X:A`; `3:num`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The same for the image of a solution under a homomorphism to a field.     *)
(* ------------------------------------------------------------------------- *)

let BYZ_HOM_X_ZERO = prove
 (`!(R:A ring) (k:B ring) h a1 a2 a3 a4 a6 X Y W.
        field k /\ ring_homomorphism(R,k) h /\
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X IN ring_carrier R /\ Y IN ring_carrier R /\ W IN ring_carrier R /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y 2) W)
                       (ring_mul R a1 (ring_mul R X (ring_mul R Y W))))
          (ring_mul R a3 (ring_mul R Y (ring_pow R W 2))) =
        ring_add R (ring_pow R X 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X 2) W))
            (ring_add R (ring_mul R a4 (ring_mul R X (ring_pow R W 2)))
                      (ring_mul R a6 (ring_pow R W 3))))
        ==> h Y = ring_0 k /\ h W = ring_0 k ==> h X = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:A ring`; `k:B ring`; `h:A->B`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X:A`; `Y:A`; `W:A`] PLD_PCURVE_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC BYZ_FIELD_X_ZERO THEN
  MAP_EVERY EXISTS_TAC
   [`(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`; `(h:A->B) a4`;
    `(h:A->B) a6`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `R:A ring` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* On the curve X^3 lies in the ideal of Y and Z, so a unimodular solution   *)
(* has Y and Z generating the unit ideal, and over a local ring Y or Z is a  *)
(* unit.                                                                     *)
(* ------------------------------------------------------------------------- *)

let EC_PCURVE_YZ_UNIT_IDEAL = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X Y Z.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\
        a3 IN ring_carrier R /\ a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X IN ring_carrier R /\ Y IN ring_carrier R /\ Z IN ring_carrier R /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y 2) Z)
                       (ring_mul R a1 (ring_mul R X (ring_mul R Y Z))))
          (ring_mul R a3 (ring_mul R Y (ring_pow R Z 2))) =
        ring_add R (ring_pow R X 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X 2) Z))
            (ring_add R (ring_mul R a4 (ring_mul R X (ring_pow R Z 2)))
                      (ring_mul R a6 (ring_pow R Z 3)))) /\
        ideal_generated R {X,Y,Z} = ring_carrier R
        ==> ideal_generated R {Y,Z} = ring_carrier R`,
  MAP_EVERY X_GEN_TAC
   [`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `X:A`; `Y:A`; `W:A`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC IDEAL_GENERATED_UNIT_FIELD_TEST THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`k:(A->bool)ring`; `h:A->A->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`R:A ring`; `k:(A->bool)ring`; `h:A->A->bool`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X:A`; `Y:A`; `W:A`] BYZ_HOM_X_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`R:A ring`; `k:(A->bool)ring`; `h:A->A->bool`;
                 `X:A`; `Y:A`; `W:A`] UIL_UNIMODULAR_IMAGE) THEN
  ASM_SIMP_TAC[RING_UNIT_0; FIELD_IMP_NONTRIVIAL_RING]);;

let EC_PCURVE_YZ_LOCAL = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X Y Z.
        local_ring R /\
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\
        a3 IN ring_carrier R /\ a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X IN ring_carrier R /\ Y IN ring_carrier R /\ Z IN ring_carrier R /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y 2) Z)
                       (ring_mul R a1 (ring_mul R X (ring_mul R Y Z))))
          (ring_mul R a3 (ring_mul R Y (ring_pow R Z 2))) =
        ring_add R (ring_pow R X 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X 2) Z))
            (ring_add R (ring_mul R a4 (ring_mul R X (ring_pow R Z 2)))
                      (ring_mul R a6 (ring_pow R Z 3)))) /\
        (ring_unit R X \/ ring_unit R Y \/ ring_unit R Z)
        ==> ring_unit R Y \/ ring_unit R Z`,
  MAP_EVERY X_GEN_TAC
   [`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `X:A`; `Y:A`; `W:A`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPEC `R:A ring` PLD_LOCAL_RESIDUE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(A->bool)ring` (X_CHOOSE_THEN `h:A->A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "ker"))))) THEN
  MP_TAC(ISPECL [`R:A ring`; `k:(A->bool)ring`; `h:A->A->bool`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X:A`; `Y:A`; `W:A`] BYZ_HOM_X_ZERO) THEN
  UNDISCH_TAC `ring_unit R (X:A) \/ ring_unit R Y \/ ring_unit R W` THEN
  USE_THEN "ker" (fun th -> ASM_SIMP_TAC[th]) THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism to a nontrivial ring kills no generating set of the unit   *)
(* ideal.                                                                    *)
(* ------------------------------------------------------------------------- *)

let BYZ_UNIT_IDEAL_KILL = prove
 (`!(R:A ring) (k:B ring) h s.
        ring_homomorphism(R,k) h /\ ~trivial_ring k /\
        s SUBSET ring_carrier R /\ ideal_generated R s = ring_carrier R
        ==> ~(!x. x IN s ==> h x = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ideal_generated R (s:A->bool) SUBSET ring_kernel(R,k) (h:A->B)`
  MP_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN ASM SET_TAC[];
    ASM_REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 R:A`) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_REWRITE_TAC[RING_1; GSYM TRIVIAL_RING_10]]);;

(* ------------------------------------------------------------------------- *)
(* Under a homomorphism h to a field with h(Delta) <> 0, if h kills the Y-   *)
(* and Z-coordinates of both laws it kills their X-coordinates: the chord    *)
(* law lies on the curve over any ring, the third law over the field.        *)
(* ------------------------------------------------------------------------- *)

let BYZ_HOM_PADD_X = prove
 (`!(R:A ring) (k:B ring) h a1 a2 a3 a4 a6
    X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3 X4 Y4 Z4.
        field k /\ ring_homomorphism(R,k) h /\
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R /\
        ~(h(ec_disc(R,a1,a2,a3,a4,a6)) = ring_0 k) /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y1 2) Z1)
                       (ring_mul R a1 (ring_mul R X1 (ring_mul R Y1 Z1))))
          (ring_mul R a3 (ring_mul R Y1 (ring_pow R Z1 2))) =
        ring_add R (ring_pow R X1 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X1 2) Z1))
            (ring_add R (ring_mul R a4 (ring_mul R X1 (ring_pow R Z1 2)))
                      (ring_mul R a6 (ring_pow R Z1 3)))) /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y2 2) Z2)
                       (ring_mul R a1 (ring_mul R X2 (ring_mul R Y2 Z2))))
          (ring_mul R a3 (ring_mul R Y2 (ring_pow R Z2 2))) =
        ring_add R (ring_pow R X2 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X2 2) Z2))
            (ring_add R (ring_mul R a4 (ring_mul R X2 (ring_pow R Z2 2)))
                      (ring_mul R a6 (ring_pow R Z2 3)))) /\
        ec_padd (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3) /\
        ec_padd3 (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X4,Y4,Z4)
        ==> h Y3 = ring_0 k /\ h Z3 = ring_0 k /\
            h Y4 = ring_0 k /\ h Z4 = ring_0 k
            ==> h X3 = ring_0 k /\ h X4 = ring_0 k`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`] PLC_PADD_CARRIER) THEN
  MP_TAC(ISPECL [`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X4:A`; `Y4:A`; `Z4:A`] PLC_PADD3_CARRIER) THEN
  MP_TAC(ISPECL [`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`] EC_PADD_PCURVE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`R:A ring`; `k:B ring`; `h:A->B`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `X3:A`; `Y3:A`; `Z3:A`] BYZ_HOM_X_ZERO) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier R ==> (h:A->B) x IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:A ring`; `k:B ring`; `h:A->B`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] EC_DISC_MAP) THEN
  MP_TAC(ISPECL [`R:A ring`; `k:B ring`; `h:A->B`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`] PLD_PCURVE_HOM) THEN
  MP_TAC(ISPECL [`R:A ring`; `k:B ring`; `h:A->B`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X2:A`; `Y2:A`; `Z2:A`] PLD_PCURVE_HOM) THEN
  MP_TAC(ISPECL [`R:A ring`; `k:B ring`; `h:A->B`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X4:A`; `Y4:A`; `Z4:A`] EC_PADD3_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
    `(h:A->B) a4`; `(h:A->B) a6`;
    `(h:A->B) X1`; `(h:A->B) Y1`; `(h:A->B) Z1`;
    `(h:A->B) X2`; `(h:A->B) Y2`; `(h:A->B) Z2`;
    `(h:A->B) X4`; `(h:A->B) Y4`; `(h:A->B) Z4`] EC_PADD3_PCURVE_FIELD) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
    `(h:A->B) a4`; `(h:A->B) a6`;
    `(h:A->B) X4`; `(h:A->B) Y4`; `(h:A->B) Z4`] BYZ_FIELD_X_ZERO) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Y- and Z-coordinates of the two laws cover.                           *)
(* ------------------------------------------------------------------------- *)

let EC_PADD_YZ_UNIT_IDEAL = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3 X4 Y4 Z4.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\
        a3 IN ring_carrier R /\ a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R /\
        ring_unit R (ec_disc(R,a1,a2,a3,a4,a6)) /\
        ideal_generated R {X1,Y1,Z1} = ring_carrier R /\
        ideal_generated R {X2,Y2,Z2} = ring_carrier R /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y1 2) Z1)
                       (ring_mul R a1 (ring_mul R X1 (ring_mul R Y1 Z1))))
          (ring_mul R a3 (ring_mul R Y1 (ring_pow R Z1 2))) =
        ring_add R (ring_pow R X1 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X1 2) Z1))
            (ring_add R (ring_mul R a4 (ring_mul R X1 (ring_pow R Z1 2)))
                      (ring_mul R a6 (ring_pow R Z1 3)))) /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y2 2) Z2)
                       (ring_mul R a1 (ring_mul R X2 (ring_mul R Y2 Z2))))
          (ring_mul R a3 (ring_mul R Y2 (ring_pow R Z2 2))) =
        ring_add R (ring_pow R X2 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X2 2) Z2))
            (ring_add R (ring_mul R a4 (ring_mul R X2 (ring_pow R Z2 2)))
                      (ring_mul R a6 (ring_pow R Z2 3)))) /\
        ec_padd (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3) /\
        ec_padd3 (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X4,Y4,Z4)
        ==> ideal_generated R {Y3,Z3,Y4,Z4} = ring_carrier R`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`] PLC_PADD_CARRIER) THEN
  MP_TAC(ISPECL [`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X4:A`; `Y4:A`; `Z4:A`] PLC_PADD3_CARRIER) THEN
  MP_TAC(ISPECL [`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`; `X4:A`; `Y4:A`; `Z4:A`]
    EC_PADD_UNIT_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC IDEAL_GENERATED_UNIT_FIELD_TEST THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`k:(A->bool)ring`; `h:A->A->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`R:A ring`; `k:(A->bool)ring`; `h:A->A->bool`;
                 `ec_disc(R:A ring,a1,a2,a3,a4,a6)`]
    RING_UNIT_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:A ring`; `k:(A->bool)ring`; `h:A->A->bool`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`; `X4:A`; `Y4:A`; `Z4:A`]
    BYZ_HOM_PADD_X) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:A ring`; `k:(A->bool)ring`; `h:A->A->bool`;
                 `{X3:A,Y3,Z3,X4,Y4,Z4}`] BYZ_UNIT_IDEAL_KILL) THEN
  ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY;
               FIELD_IMP_NONTRIVIAL_RING]);;

let EC_PADD_YZ_LOCAL = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3 X4 Y4 Z4.
        local_ring R /\
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\
        a3 IN ring_carrier R /\ a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R /\
        ring_unit R (ec_disc(R,a1,a2,a3,a4,a6)) /\
        (ring_unit R X1 \/ ring_unit R Y1 \/ ring_unit R Z1) /\
        (ring_unit R X2 \/ ring_unit R Y2 \/ ring_unit R Z2) /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y1 2) Z1)
                       (ring_mul R a1 (ring_mul R X1 (ring_mul R Y1 Z1))))
          (ring_mul R a3 (ring_mul R Y1 (ring_pow R Z1 2))) =
        ring_add R (ring_pow R X1 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X1 2) Z1))
            (ring_add R (ring_mul R a4 (ring_mul R X1 (ring_pow R Z1 2)))
                      (ring_mul R a6 (ring_pow R Z1 3)))) /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y2 2) Z2)
                       (ring_mul R a1 (ring_mul R X2 (ring_mul R Y2 Z2))))
          (ring_mul R a3 (ring_mul R Y2 (ring_pow R Z2 2))) =
        ring_add R (ring_pow R X2 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X2 2) Z2))
            (ring_add R (ring_mul R a4 (ring_mul R X2 (ring_pow R Z2 2)))
                      (ring_mul R a6 (ring_pow R Z2 3)))) /\
        ec_padd (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3) /\
        ec_padd3 (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X4,Y4,Z4)
        ==> ring_unit R Y3 \/ ring_unit R Z3 \/
            ring_unit R Y4 \/ ring_unit R Z4`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`] PLC_PADD_CARRIER) THEN
  MP_TAC(ISPECL [`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X4:A`; `Y4:A`; `Z4:A`] PLC_PADD3_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPEC `R:A ring` PLD_LOCAL_RESIDUE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(A->bool)ring` (X_CHOOSE_THEN `h:A->A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "ker"))))) THEN
  SUBGOAL_THEN
   `~((h:A->A->bool)(ec_disc(R,a1,a2,a3,a4,a6)) = ring_0 k)`
  ASSUME_TAC THENL
   [USE_THEN "ker" (MP_TAC o SPEC `ec_disc(R:A ring,a1,a2,a3,a4,a6)`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`; `X4:A`; `Y4:A`; `Z4:A`]
    EC_PADD_LOCAL) THEN
  MP_TAC(ISPECL [`R:A ring`; `k:(A->bool)ring`; `h:A->A->bool`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`; `X4:A`; `Y4:A`; `Z4:A`]
    BYZ_HOM_PADD_X) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ker" (fun th -> ASM_SIMP_TAC[th]) THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Points over local rings in the vocabulary of the scheme files.            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The cubic form of the scheme files and ours; small general lemmas.       *)
(* ------------------------------------------------------------------------- *)

let EC_WEIERSTRASS_FORM_EQ = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X Y Z.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\
        a3 IN ring_carrier R /\ a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X IN ring_carrier R /\ Y IN ring_carrier R /\ Z IN ring_carrier R
        ==> (weierstrass_form R (a1,a2,a3,a4,a6) (X,Y,Z) = ring_0 R <=>
             ring_add R (ring_add R (ring_mul R (ring_pow R Y 2) Z)
                            (ring_mul R a1 (ring_mul R X (ring_mul R Y Z))))
               (ring_mul R a3 (ring_mul R Y (ring_pow R Z 2))) =
             ring_add R (ring_pow R X 3)
               (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X 2) Z))
                 (ring_add R (ring_mul R a4 (ring_mul R X (ring_pow R Z 2)))
                           (ring_mul R a6 (ring_pow R Z 3)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[weierstrass_form] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUB_EQ_0 o lhand o snd) THEN
  ANTS_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN RING_TAC);;

(* The coordinates of the points.                                          *)

let BPT_LE_2 = prove
 (`!P:num->bool. (!m. m <= 2 ==> P m) <=> P 0 /\ P 1 /\ P 2`,
  GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `(m:num) <= 2 <=> m = 0 \/ m = 1 \/ m = 2`] THEN
  MESON_TAC[]);;

(* Moving a1 = a3 = 0, the coefficients and the unit Delta along h.        *)

let BPT_SETUP = prove
 (`!(r:A ring) (s:B ring) h a1 a2 a3 a4 a6.
        a1 = ring_0 r /\ a3 = ring_0 r /\
        a2 IN ring_carrier r /\ a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        ring_unit r (ec_disc(r,a1,a2,a3,a4,a6)) /\
        ring_homomorphism(r,s) h
        ==> h a1 = ring_0 s /\ h a3 = ring_0 s /\
            h a1 IN ring_carrier s /\ h a2 IN ring_carrier s /\
            h a3 IN ring_carrier s /\ h a4 IN ring_carrier s /\
            h a6 IN ring_carrier s /\
            ring_unit s (ec_disc(s,h a1,h a2,h a3,h a4,h a6))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_DISC_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  ASM_REWRITE_TAC[RING_0] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]]);;

(* Vanishing 2x2 minors and a unit coordinate: proportional triples.       *)

let BPT_MINORS_SCALE = prove
 (`!(R:A ring) x y z x' y' z'.
        x IN ring_carrier R /\ y IN ring_carrier R /\ z IN ring_carrier R /\
        x' IN ring_carrier R /\ y' IN ring_carrier R /\ z' IN ring_carrier R /\
        ring_mul R x y' = ring_mul R x' y /\
        ring_mul R x z' = ring_mul R x' z /\
        ring_mul R y z' = ring_mul R y' z /\
        (ring_unit R x \/ ring_unit R y \/ ring_unit R z)
        ==> ?v. v IN ring_carrier R /\
                x' = ring_mul R x v /\ y' = ring_mul R y v /\
                z' = ring_mul R z v`,
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THENL
   [EXISTS_TAC `ring_mul R x' (ring_inv R x):A` THEN
    MP_TAC(ISPECL [`R:A ring`; `x:A`] RING_MUL_RINV) THEN
    MP_TAC(ISPECL [`R:A ring`; `x:A`] RING_INV) THEN
    ASM_REWRITE_TAC[] THEN SPEC_TAC(`ring_inv R x:A`,`i:A`);
    EXISTS_TAC `ring_mul R y' (ring_inv R y):A` THEN
    MP_TAC(ISPECL [`R:A ring`; `y:A`] RING_MUL_RINV) THEN
    MP_TAC(ISPECL [`R:A ring`; `y:A`] RING_INV) THEN
    ASM_REWRITE_TAC[] THEN SPEC_TAC(`ring_inv R y:A`,`i:A`);
    EXISTS_TAC `ring_mul R z' (ring_inv R z):A` THEN
    MP_TAC(ISPECL [`R:A ring`; `z:A`] RING_MUL_RINV) THEN
    MP_TAC(ISPECL [`R:A ring`; `z:A`] RING_INV) THEN
    ASM_REWRITE_TAC[] THEN SPEC_TAC(`ring_inv R z:A`,`i:A`)] THEN
  REPEAT STRIP_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC);;

(* Two scalings of the same triple, one of the products a unit.           *)

let BPT_SCALE_UNIQUE = prove
 (`!(R:A ring) x y z x' y' z' u u'.
        x IN ring_carrier R /\ y IN ring_carrier R /\ z IN ring_carrier R /\
        x' IN ring_carrier R /\ y' IN ring_carrier R /\ z' IN ring_carrier R /\
        u IN ring_carrier R /\ u' IN ring_carrier R /\
        ring_mul R x u = ring_mul R x' u' /\
        ring_mul R y u = ring_mul R y' u' /\
        ring_mul R z u = ring_mul R z' u' /\
        (ring_unit R (ring_mul R x u) \/ ring_unit R (ring_mul R y u) \/
         ring_unit R (ring_mul R z u))
        ==> ?w. ring_unit R w /\
                x' = ring_mul R x w /\ y' = ring_mul R y w /\
                z' = ring_mul R z w`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit R (u:A) /\ ring_unit R (u':A)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_MUL_EQ]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul R u (ring_inv R u'):A` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:A ring`; `u':A`] RING_MUL_RINV) THEN
  MP_TAC(ISPECL [`R:A ring`; `u':A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN SPEC_TAC(`ring_inv R u':A`,`i:A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Sums exist over a local ring S with b1 = b3 = 0 and Delta a unit: the    *)
(* law with a unit Y- or Z-coordinate is the sum, the other a multiple.     *)
(* ------------------------------------------------------------------------- *)

let BPT_LOCAL_SUM = prove
 (`!(S:B ring) b1 b2 b3 b4 b6 X1 Y1 Z1 X2 Y2 Z2.
        local_ring S /\
        b1 = ring_0 S /\ b3 = ring_0 S /\
        b2 IN ring_carrier S /\ b4 IN ring_carrier S /\ b6 IN ring_carrier S /\
        ring_unit S (ec_disc(S,b1,b2,b3,b4,b6)) /\
        X1 IN ring_carrier S /\ Y1 IN ring_carrier S /\ Z1 IN ring_carrier S /\
        (ring_unit S Y1 \/ ring_unit S Z1) /\
        weierstrass_form S (b1,b2,b3,b4,b6) (X1,Y1,Z1) = ring_0 S /\
        X2 IN ring_carrier S /\ Y2 IN ring_carrier S /\ Z2 IN ring_carrier S /\
        (ring_unit S Y2 \/ ring_unit S Z2) /\
        weierstrass_form S (b1,b2,b3,b4,b6) (X2,Y2,Z2) = ring_0 S
        ==> ?X0 Y0 Z0.
              X0 IN ring_carrier S /\ Y0 IN ring_carrier S /\
              Z0 IN ring_carrier S /\ (ring_unit S Y0 \/ ring_unit S Z0) /\
              weierstrass_form S (b1,b2,b3,b4,b6) (X0,Y0,Z0) = ring_0 S /\
              (?u. u IN ring_carrier S /\
                   ec_padd (S,b1,b2,b3,b4,b6) (X1,Y1,Z1) (X2,Y2,Z2) =
                   (ring_mul S X0 u,ring_mul S Y0 u,ring_mul S Z0 u)) /\
              (?v. v IN ring_carrier S /\
                   ec_padd3 (S,b1,b2,b3,b4,b6) (X1,Y1,Z1) (X2,Y2,Z2) =
                   (ring_mul S X0 v,ring_mul S Y0 v,ring_mul S Z0 v))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                 `b6:B`; `X1:B`; `Y1:B`; `Z1:B`] EC_WEIERSTRASS_FORM_EQ) THEN
  MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                 `b6:B`; `X2:B`; `Y2:B`; `Z2:B`] EC_WEIERSTRASS_FORM_EQ) THEN
  ASM_REWRITE_TAC[RING_0] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPEC `ec_padd (S:B ring,ring_0 S,b2,ring_0 S,b4,b6)
                  (X1,Y1,Z1) (X2,Y2,Z2)` PLC_TRIPLE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X3:B`; `Y3:B`; `Z3:B`] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ec_padd3 (S:B ring,ring_0 S,b2,ring_0 S,b4,b6)
                  (X1,Y1,Z1) (X2,Y2,Z2)` PLC_TRIPLE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X4:B`; `Y4:B`; `Z4:B`] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                 `b6:B`; `X1:B`; `Y1:B`; `Z1:B`; `X2:B`; `Y2:B`; `Z2:B`;
                 `X3:B`; `Y3:B`; `Z3:B`] PLC_PADD_CARRIER) THEN
  MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                 `b6:B`; `X1:B`; `Y1:B`; `Z1:B`; `X2:B`; `Y2:B`; `Z2:B`;
                 `X4:B`; `Y4:B`; `Z4:B`] PLC_PADD3_CARRIER) THEN
  MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                 `b6:B`; `X1:B`; `Y1:B`; `Z1:B`; `X2:B`; `Y2:B`; `Z2:B`;
                 `X3:B`; `Y3:B`; `Z3:B`] EC_PADD_PCURVE) THEN
  MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                 `b6:B`; `X1:B`; `Y1:B`; `Z1:B`; `X2:B`; `Y2:B`; `Z2:B`;
                 `X4:B`; `Y4:B`; `Z4:B`] EC_PADD3_PCURVE_A13) THEN
  MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                 `b6:B`; `X1:B`; `Y1:B`; `Z1:B`; `X2:B`; `Y2:B`; `Z2:B`;
                 `X3:B`; `Y3:B`; `Z3:B`; `X4:B`; `Y4:B`; `Z4:B`]
    EC_PADD_MINORS) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                 `b6:B`; `X1:B`; `Y1:B`; `Z1:B`; `X2:B`; `Y2:B`; `Z2:B`;
                 `X3:B`; `Y3:B`; `Z3:B`; `X4:B`; `Y4:B`; `Z4:B`]
    EC_PADD_YZ_LOCAL) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  MATCH_MP_TAC(TAUT `!p q r s t. ((p \/ q) ==> t) /\ ((r \/ s) ==> t)
                                 ==> (p \/ q \/ r \/ s ==> t)`) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MAP_EVERY EXISTS_TAC [`X3:B`; `Y3:B`; `Z3:B`] THEN
    ASM_SIMP_TAC[EC_WEIERSTRASS_FORM_EQ; RING_0] THEN CONJ_TAC THENL
     [EXISTS_TAC `ring_1 S:B` THEN ASM_SIMP_TAC[RING_1; RING_MUL_RID];
      MATCH_MP_TAC BPT_MINORS_SCALE THEN ASM_REWRITE_TAC[]];
    MAP_EVERY EXISTS_TAC [`X4:B`; `Y4:B`; `Z4:B`] THEN
    ASM_SIMP_TAC[EC_WEIERSTRASS_FORM_EQ; RING_0] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BPT_MINORS_SCALE THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `ring_1 S:B` THEN ASM_SIMP_TAC[RING_1; RING_MUL_RID]]]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness up to a unit (any a1, ..., a6): some coordinate of one law is *)
(* a unit (EC_PADD_LOCAL), so both of its scalars are units.                *)
(* ------------------------------------------------------------------------- *)

let BPT_LOCAL_UNIQUE = prove
 (`!(S:B ring) b1 b2 b3 b4 b6 X1 Y1 Z1 X2 Y2 Z2 X0 Y0 Z0 X0' Y0' Z0'.
        local_ring S /\
        b1 IN ring_carrier S /\ b2 IN ring_carrier S /\ b3 IN ring_carrier S /\
        b4 IN ring_carrier S /\ b6 IN ring_carrier S /\
        ring_unit S (ec_disc(S,b1,b2,b3,b4,b6)) /\
        X1 IN ring_carrier S /\ Y1 IN ring_carrier S /\ Z1 IN ring_carrier S /\
        (ring_unit S X1 \/ ring_unit S Y1 \/ ring_unit S Z1) /\
        weierstrass_form S (b1,b2,b3,b4,b6) (X1,Y1,Z1) = ring_0 S /\
        X2 IN ring_carrier S /\ Y2 IN ring_carrier S /\ Z2 IN ring_carrier S /\
        (ring_unit S X2 \/ ring_unit S Y2 \/ ring_unit S Z2) /\
        weierstrass_form S (b1,b2,b3,b4,b6) (X2,Y2,Z2) = ring_0 S /\
        X0 IN ring_carrier S /\ Y0 IN ring_carrier S /\ Z0 IN ring_carrier S /\
        X0' IN ring_carrier S /\ Y0' IN ring_carrier S /\
        Z0' IN ring_carrier S /\
        (?u. u IN ring_carrier S /\
             ec_padd (S,b1,b2,b3,b4,b6) (X1,Y1,Z1) (X2,Y2,Z2) =
             (ring_mul S X0 u,ring_mul S Y0 u,ring_mul S Z0 u)) /\
        (?v. v IN ring_carrier S /\
             ec_padd3 (S,b1,b2,b3,b4,b6) (X1,Y1,Z1) (X2,Y2,Z2) =
             (ring_mul S X0 v,ring_mul S Y0 v,ring_mul S Z0 v)) /\
        (?u. u IN ring_carrier S /\
             ec_padd (S,b1,b2,b3,b4,b6) (X1,Y1,Z1) (X2,Y2,Z2) =
             (ring_mul S X0' u,ring_mul S Y0' u,ring_mul S Z0' u)) /\
        (?v. v IN ring_carrier S /\
             ec_padd3 (S,b1,b2,b3,b4,b6) (X1,Y1,Z1) (X2,Y2,Z2) =
             (ring_mul S X0' v,ring_mul S Y0' v,ring_mul S Z0' v))
        ==> ?w. ring_unit S w /\
                X0' = ring_mul S X0 w /\ Y0' = ring_mul S Y0 w /\
                Z0' = ring_mul S Z0 w`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`S:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `X1:B`; `Y1:B`; `Z1:B`] EC_WEIERSTRASS_FORM_EQ) THEN
  MP_TAC(ISPECL [`S:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `X2:B`; `Y2:B`; `Z2:B`] EC_WEIERSTRASS_FORM_EQ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `v':B` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "D")) o check (is_exists o concl)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `u':B` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "C")) o check (is_exists o concl)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `v:B` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "B")) o check (is_exists o concl)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `u:B` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "A")) o check (is_exists o concl)) THEN
  USE_THEN "A" (fun tha -> USE_THEN "C" (fun thc ->
    MP_TAC(REWRITE_RULE[PAIR_EQ] (TRANS (SYM tha) thc)))) THEN
  USE_THEN "B" (fun thb -> USE_THEN "D" (fun thd ->
    MP_TAC(REWRITE_RULE[PAIR_EQ] (TRANS (SYM thb) thd)))) THEN
  REPEAT(DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`S:B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `X1:B`; `Y1:B`; `Z1:B`; `X2:B`; `Y2:B`; `Z2:B`;
                 `ring_mul S X0 (u:B)`; `ring_mul S Y0 (u:B)`;
                 `ring_mul S Z0 (u:B)`; `ring_mul S X0 (v:B)`;
                 `ring_mul S Y0 (v:B)`; `ring_mul S Z0 (v:B)`]
    EC_PADD_LOCAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN MATCH_MP_TAC BPT_SCALE_UNIQUE THENL
   [MAP_EVERY EXISTS_TAC [`u:B`; `u':B`];
    MAP_EVERY EXISTS_TAC [`u:B`; `u':B`];
    MAP_EVERY EXISTS_TAC [`u:B`; `u':B`];
    MAP_EVERY EXISTS_TAC [`v:B`; `v':B`];
    MAP_EVERY EXISTS_TAC [`v:B`; `v':B`];
    MAP_EVERY EXISTS_TAC [`v:B`; `v':B`]] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* O = (0,1,0), the negative and the swap, over any ring with b1 = b3 = 0.  *)
(* ------------------------------------------------------------------------- *)

let BPT_ZERO_LAWS = prove
 (`!(S:B ring) b1 b2 b3 b4 b6 X0 Y0 Z0.
        b1 = ring_0 S /\ b3 = ring_0 S /\
        b2 IN ring_carrier S /\ b4 IN ring_carrier S /\ b6 IN ring_carrier S /\
        X0 IN ring_carrier S /\ Y0 IN ring_carrier S /\ Z0 IN ring_carrier S
        ==> weierstrass_form S (b1,b2,b3,b4,b6)
              (ring_0 S,ring_1 S,ring_0 S) = ring_0 S /\
            (?u. u IN ring_carrier S /\
                 ec_padd (S,b1,b2,b3,b4,b6) (X0,Y0,Z0)
                   (ring_0 S,ring_1 S,ring_0 S) =
                 (ring_mul S X0 u,ring_mul S Y0 u,ring_mul S Z0 u)) /\
            (?v. v IN ring_carrier S /\
                 ec_padd3 (S,b1,b2,b3,b4,b6) (X0,Y0,Z0)
                   (ring_0 S,ring_1 S,ring_0 S) =
                 (ring_mul S X0 v,ring_mul S Y0 v,ring_mul S Z0 v)) /\
            (?u. u IN ring_carrier S /\
                 ec_padd (S,b1,b2,b3,b4,b6) (ring_0 S,ring_1 S,ring_0 S)
                   (X0,Y0,Z0) =
                 (ring_mul S X0 u,ring_mul S Y0 u,ring_mul S Z0 u)) /\
            (?v. v IN ring_carrier S /\
                 ec_padd3 (S,b1,b2,b3,b4,b6) (ring_0 S,ring_1 S,ring_0 S)
                   (X0,Y0,Z0) =
                 (ring_mul S X0 v,ring_mul S Y0 v,ring_mul S Z0 v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                 `b6:B`; `X0:B`; `Y0:B`; `Z0:B`; `X0:B`; `Y0:B`; `Z0:B`]
    EC_PADD_ZERO_LAWS) THEN
  MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                 `b6:B`; `X0:B`; `Y0:B`; `Z0:B`; `X0:B`; `Y0:B`; `Z0:B`]
    EC_PADD3_ZERO_LAWS) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[weierstrass_form] THEN RING_TAC;
    EXISTS_TAC `Z0:B` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; REPEAT CONJ_TAC THEN RING_TAC];
    EXISTS_TAC `Y0:B` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; REPEAT CONJ_TAC THEN RING_TAC];
    EXISTS_TAC `ring_neg S Z0:B` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_NEG]; REPEAT CONJ_TAC THEN RING_TAC];
    EXISTS_TAC `Y0:B` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; REPEAT CONJ_TAC THEN RING_TAC]]);;

let BPT_NEG_LAWS = prove
 (`!(S:B ring) b1 b2 b3 b4 b6 X0 Y0 Z0.
        b1 = ring_0 S /\ b3 = ring_0 S /\
        b2 IN ring_carrier S /\ b4 IN ring_carrier S /\ b6 IN ring_carrier S /\
        X0 IN ring_carrier S /\ Y0 IN ring_carrier S /\ Z0 IN ring_carrier S /\
        (ring_unit S Y0 \/ ring_unit S Z0) /\
        weierstrass_form S (b1,b2,b3,b4,b6) (X0,Y0,Z0) = ring_0 S
        ==> ring_sub S (ring_neg S Y0)
              (ring_add S (ring_mul S b1 X0) (ring_mul S b3 Z0))
            IN ring_carrier S /\
            (ring_unit S (ring_sub S (ring_neg S Y0)
                (ring_add S (ring_mul S b1 X0) (ring_mul S b3 Z0))) \/
             ring_unit S Z0) /\
            weierstrass_form S (b1,b2,b3,b4,b6)
              (X0,ring_sub S (ring_neg S Y0)
                   (ring_add S (ring_mul S b1 X0) (ring_mul S b3 Z0)),Z0) =
            ring_0 S /\
            (?u. u IN ring_carrier S /\
                 ec_padd (S,b1,b2,b3,b4,b6) (X0,Y0,Z0)
                   (X0,ring_sub S (ring_neg S Y0)
                         (ring_add S (ring_mul S b1 X0) (ring_mul S b3 Z0)),
                    Z0) =
                 (ring_mul S (ring_0 S) u,ring_mul S (ring_1 S) u,
                  ring_mul S (ring_0 S) u)) /\
            (?v. v IN ring_carrier S /\
                 ec_padd3 (S,b1,b2,b3,b4,b6) (X0,Y0,Z0)
                   (X0,ring_sub S (ring_neg S Y0)
                         (ring_add S (ring_mul S b1 X0) (ring_mul S b3 Z0)),
                    Z0) =
                 (ring_mul S (ring_0 S) v,ring_mul S (ring_1 S) v,
                  ring_mul S (ring_0 S) v))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN
   `ring_sub S (ring_neg S Y0)
      (ring_add S (ring_mul S (ring_0 S) X0) (ring_mul S (ring_0 S) Z0)) =
    ring_neg (S:B ring) Y0`
  SUBST1_TAC THENL
   [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add S (ring_add S Y0 (ring_neg S Y0))
      (ring_add S (ring_mul S (ring_0 S) X0) (ring_mul S (ring_0 S) Z0)) =
    ring_0 (S:B ring)`
  ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                 `b6:B`; `X0:B`; `Y0:B`; `Z0:B`] EC_WEIERSTRASS_FORM_EQ) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ec_padd (S:B ring,ring_0 S,b2,ring_0 S,b4,b6)
                  (X0,Y0,Z0) (X0,ring_neg S Y0,Z0)` PLC_TRIPLE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X3:B`; `Y3:B`; `Z3:B`] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ec_padd3 (S:B ring,ring_0 S,b2,ring_0 S,b4,b6)
                  (X0,Y0,Z0) (X0,ring_neg S Y0,Z0)` PLC_TRIPLE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X4:B`; `Y4:B`; `Z4:B`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                 `b6:B`; `X0:B`; `Y0:B`; `Z0:B`; `ring_neg S Y0:B`]
    EC_PNEG_PCURVE) THEN
  MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                 `b6:B`; `X0:B`; `Y0:B`; `Z0:B`; `X0:B`; `ring_neg S Y0:B`;
                 `Z0:B`; `X3:B`; `Y3:B`; `Z3:B`] PLC_PADD_CARRIER) THEN
  MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                 `b6:B`; `X0:B`; `Y0:B`; `Z0:B`; `X0:B`; `ring_neg S Y0:B`;
                 `Z0:B`; `X4:B`; `Y4:B`; `Z4:B`] PLC_PADD3_CARRIER) THEN
  MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                 `b6:B`; `X0:B`; `Y0:B`; `Z0:B`; `ring_neg S Y0:B`;
                 `X3:B`; `Y3:B`; `Z3:B`] EC_PADD_NEG) THEN
  MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                 `b6:B`; `X0:B`; `Y0:B`; `Z0:B`; `ring_neg S Y0:B`;
                 `X4:B`; `Y4:B`; `Z4:B`] EC_PADD3_NEG) THEN
  ASM_SIMP_TAC[RING_0; RING_NEG] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_SIMP_TAC[RING_NEG; RING_UNIT_NEG_EQ; EC_WEIERSTRASS_FORM_EQ; RING_0;
               PAIR_EQ] THEN
  CONJ_TAC THENL [EXISTS_TAC `Y3:B`; EXISTS_TAC `Y4:B`] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_LID]);;

let BPT_COMM_LAWS = prove
 (`!(S:B ring) b1 b2 b3 b4 b6 X1 Y1 Z1 X2 Y2 Z2 X0 Y0 Z0.
        b1 = ring_0 S /\ b3 = ring_0 S /\
        b2 IN ring_carrier S /\ b4 IN ring_carrier S /\ b6 IN ring_carrier S /\
        X1 IN ring_carrier S /\ Y1 IN ring_carrier S /\ Z1 IN ring_carrier S /\
        X2 IN ring_carrier S /\ Y2 IN ring_carrier S /\ Z2 IN ring_carrier S /\
        X0 IN ring_carrier S /\ Y0 IN ring_carrier S /\ Z0 IN ring_carrier S /\
        (?u. u IN ring_carrier S /\
             ec_padd (S,b1,b2,b3,b4,b6) (X1,Y1,Z1) (X2,Y2,Z2) =
             (ring_mul S X0 u,ring_mul S Y0 u,ring_mul S Z0 u)) /\
        (?v. v IN ring_carrier S /\
             ec_padd3 (S,b1,b2,b3,b4,b6) (X1,Y1,Z1) (X2,Y2,Z2) =
             (ring_mul S X0 v,ring_mul S Y0 v,ring_mul S Z0 v))
        ==> (?u. u IN ring_carrier S /\
                 ec_padd (S,b1,b2,b3,b4,b6) (X2,Y2,Z2) (X1,Y1,Z1) =
                 (ring_mul S X0 u,ring_mul S Y0 u,ring_mul S Z0 u)) /\
            (?v. v IN ring_carrier S /\
                 ec_padd3 (S,b1,b2,b3,b4,b6) (X2,Y2,Z2) (X1,Y1,Z1) =
                 (ring_mul S X0 v,ring_mul S Y0 v,ring_mul S Z0 v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `ring_neg S u:B` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
    MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                   `b6:B`; `X1:B`; `Y1:B`; `Z1:B`; `X2:B`; `Y2:B`; `Z2:B`;
                   `ring_mul S X0 (u:B)`; `ring_mul S Y0 (u:B)`;
                   `ring_mul S Z0 (u:B)`] EC_PADD_ANTISYM) THEN
    ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC;
    EXISTS_TAC `v:B` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`S:B ring`; `ring_0 S:B`; `b2:B`; `ring_0 S:B`; `b4:B`;
                   `b6:B`; `X1:B`; `Y1:B`; `Z1:B`; `X2:B`; `Y2:B`; `Z2:B`]
      EC_PADD3_SYM_A13) THEN
    ASM_REWRITE_TAC[RING_0] THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[SYM th])]);;

(* ------------------------------------------------------------------------- *)
(* The targets: move the data along h (BPT_SETUP), then the S-level lemmas. *)
(* ------------------------------------------------------------------------- *)

let BPT_PREP_TAC =
  REPEAT GEN_TAC THEN REWRITE_TAC[BPT_LE_2] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] BPT_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (free_in `r:A ring` o concl)));;

(* Sums exist over local rings.                                            *)

let EC_WEIERSTRASS_SUM_LOCAL = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (s:B ring) h c d.
        a1 = ring_0 r /\ a3 = ring_0 r /\
        a2 IN ring_carrier r /\ a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        ring_unit r (ec_disc(r,a1,a2,a3,a4,a6)) /\
        ring_homomorphism(r,s) h /\ local_ring s /\
        (!m. m <= 2 ==> c m IN ring_carrier s) /\
        (ring_unit s (c 1) \/ ring_unit s (c 2)) /\
        weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
          (c 0,c 1,c 2) = ring_0 s /\
        (!m. m <= 2 ==> d m IN ring_carrier s) /\
        (ring_unit s (d 1) \/ ring_unit s (d 2)) /\
        weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
          (d 0,d 1,d 2) = ring_0 s
        ==> ?e.
            (!m. m <= 2 ==> e m IN ring_carrier s) /\
            (ring_unit s (e 1) \/ ring_unit s (e 2)) /\
            weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
              (e 0,e 1,e 2) = ring_0 s /\
            (?u. u IN ring_carrier s /\
                 ec_padd (s,h a1,h a2,h a3,h a4,h a6) (c 0,c 1,c 2)
                   (d 0,d 1,d 2) =
                 (ring_mul s (e 0) u,ring_mul s (e 1) u,
                  ring_mul s (e 2) u)) /\
            (?v. v IN ring_carrier s /\
                 ec_padd3 (s,h a1,h a2,h a3,h a4,h a6) (c 0,c 1,c 2)
                   (d 0,d 1,d 2) =
                 (ring_mul s (e 0) v,ring_mul s (e 1) v,
                  ring_mul s (e 2) v))`,
  BPT_PREP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`;
                 `(c:num->B) 0`; `(c:num->B) 1`; `(c:num->B) 2`;
                 `(d:num->B) 0`; `(d:num->B) 1`; `(d:num->B) 2`]
    BPT_LOCAL_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `X0:B` (X_CHOOSE_THEN `Y0:B`
    (X_CHOOSE_THEN `Z0:B` ASSUME_TAC))) THEN
  EXISTS_TAC `\m:num. if m = 0 then X0 else if m = 1 then Y0 else Z0:B` THEN
  REWRITE_TAC[ARITH_EQ; GSYM CONJ_ASSOC] THEN FIRST_ASSUM ACCEPT_TAC);;

(* Sums are unique up to a unit.                                           *)

let EC_WEIERSTRASS_SUM_UNIQUE = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (s:B ring) h c d e e'.
        a1 = ring_0 r /\ a3 = ring_0 r /\
        a2 IN ring_carrier r /\ a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        ring_unit r (ec_disc(r,a1,a2,a3,a4,a6)) /\
        ring_homomorphism(r,s) h /\ local_ring s /\
        (!m. m <= 2 ==> c m IN ring_carrier s) /\
        (ring_unit s (c 1) \/ ring_unit s (c 2)) /\
        weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
          (c 0,c 1,c 2) = ring_0 s /\
        (!m. m <= 2 ==> d m IN ring_carrier s) /\
        (ring_unit s (d 1) \/ ring_unit s (d 2)) /\
        weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
          (d 0,d 1,d 2) = ring_0 s /\
        (!m. m <= 2 ==> e m IN ring_carrier s) /\
        (ring_unit s (e 1) \/ ring_unit s (e 2)) /\
        weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
          (e 0,e 1,e 2) = ring_0 s /\
        (?u. u IN ring_carrier s /\
             ec_padd (s,h a1,h a2,h a3,h a4,h a6) (c 0,c 1,c 2)
               (d 0,d 1,d 2) =
             (ring_mul s (e 0) u,ring_mul s (e 1) u,
              ring_mul s (e 2) u)) /\
        (?v. v IN ring_carrier s /\
             ec_padd3 (s,h a1,h a2,h a3,h a4,h a6) (c 0,c 1,c 2)
               (d 0,d 1,d 2) =
             (ring_mul s (e 0) v,ring_mul s (e 1) v,
              ring_mul s (e 2) v)) /\
        (!m. m <= 2 ==> e' m IN ring_carrier s) /\
        (ring_unit s (e' 1) \/ ring_unit s (e' 2)) /\
        weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
          (e' 0,e' 1,e' 2) = ring_0 s /\
        (?u. u IN ring_carrier s /\
             ec_padd (s,h a1,h a2,h a3,h a4,h a6) (c 0,c 1,c 2)
               (d 0,d 1,d 2) =
             (ring_mul s (e' 0) u,ring_mul s (e' 1) u,
              ring_mul s (e' 2) u)) /\
        (?v. v IN ring_carrier s /\
             ec_padd3 (s,h a1,h a2,h a3,h a4,h a6) (c 0,c 1,c 2)
               (d 0,d 1,d 2) =
             (ring_mul s (e' 0) v,ring_mul s (e' 1) v,
              ring_mul s (e' 2) v))
        ==> ?w. ring_unit s w /\ !m. m <= 2 ==> e' m = ring_mul s (e m) w`,
  BPT_PREP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`;
                 `(c:num->B) 0`; `(c:num->B) 1`; `(c:num->B) 2`;
                 `(d:num->B) 0`; `(d:num->B) 1`; `(d:num->B) 2`;
                 `(e:num->B) 0`; `(e:num->B) 1`; `(e:num->B) 2`;
                 `(e':num->B) 0`; `(e':num->B) 1`; `(e':num->B) 2`]
    BPT_LOCAL_UNIQUE) THEN
  ASM_REWRITE_TAC[]);;

(* O = (0,1,0) is a neutral element on both sides.                         *)

let EC_WEIERSTRASS_SUM_ZERO = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (s:B ring) h c oz.
        a1 = ring_0 r /\ a3 = ring_0 r /\
        a2 IN ring_carrier r /\ a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        ring_unit r (ec_disc(r,a1,a2,a3,a4,a6)) /\
        ring_homomorphism(r,s) h /\ local_ring s /\
        (!m. m <= 2 ==> c m IN ring_carrier s) /\
        (ring_unit s (c 1) \/ ring_unit s (c 2)) /\
        weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
          (c 0,c 1,c 2) = ring_0 s /\
        oz 0 = ring_0 s /\ oz 1 = ring_1 s /\ oz 2 = ring_0 s
        ==> weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
              (oz 0,oz 1,oz 2) = ring_0 s /\
            (!m. m <= 2 ==> c m IN ring_carrier s) /\
            (ring_unit s (c 1) \/ ring_unit s (c 2)) /\
            weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
              (c 0,c 1,c 2) = ring_0 s /\
            (?u. u IN ring_carrier s /\
                 ec_padd (s,h a1,h a2,h a3,h a4,h a6) (c 0,c 1,c 2)
                   (oz 0,oz 1,oz 2) =
                 (ring_mul s (c 0) u,ring_mul s (c 1) u,
                  ring_mul s (c 2) u)) /\
            (?v. v IN ring_carrier s /\
                 ec_padd3 (s,h a1,h a2,h a3,h a4,h a6) (c 0,c 1,c 2)
                   (oz 0,oz 1,oz 2) =
                 (ring_mul s (c 0) v,ring_mul s (c 1) v,
                  ring_mul s (c 2) v)) /\
            (!m. m <= 2 ==> c m IN ring_carrier s) /\
            (ring_unit s (c 1) \/ ring_unit s (c 2)) /\
            weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
              (c 0,c 1,c 2) = ring_0 s /\
            (?u. u IN ring_carrier s /\
                 ec_padd (s,h a1,h a2,h a3,h a4,h a6) (oz 0,oz 1,oz 2)
                   (c 0,c 1,c 2) =
                 (ring_mul s (c 0) u,ring_mul s (c 1) u,
                  ring_mul s (c 2) u)) /\
            (?v. v IN ring_carrier s /\
                 ec_padd3 (s,h a1,h a2,h a3,h a4,h a6) (oz 0,oz 1,oz 2)
                   (c 0,c 1,c 2) =
                 (ring_mul s (c 0) v,ring_mul s (c 1) v,
                  ring_mul s (c 2) v))`,
  BPT_PREP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`;
                 `(c:num->B) 0`; `(c:num->B) 1`; `(c:num->B) 2`]
    BPT_ZERO_LAWS) THEN
  ASM_REWRITE_TAC[]);;

(* -c = (c 0,-c 1 - a1 c 0 - a3 c 2,c 2) is a point, and c + (-c) = O.    *)

let EC_WEIERSTRASS_SUM_NEG = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (s:B ring) h c n oz.
        a1 = ring_0 r /\ a3 = ring_0 r /\
        a2 IN ring_carrier r /\ a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        ring_unit r (ec_disc(r,a1,a2,a3,a4,a6)) /\
        ring_homomorphism(r,s) h /\ local_ring s /\
        (!m. m <= 2 ==> c m IN ring_carrier s) /\
        (ring_unit s (c 1) \/ ring_unit s (c 2)) /\
        weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
          (c 0,c 1,c 2) = ring_0 s /\
        n 0 = c 0 /\ n 2 = c 2 /\
        n 1 = ring_sub s (ring_neg s (c 1))
                (ring_add s (ring_mul s (h a1) (c 0))
                            (ring_mul s (h a3) (c 2))) /\
        oz 0 = ring_0 s /\ oz 1 = ring_1 s /\ oz 2 = ring_0 s
        ==> (!m. m <= 2 ==> n m IN ring_carrier s) /\
            (ring_unit s (n 1) \/ ring_unit s (n 2)) /\
            weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
              (n 0,n 1,n 2) = ring_0 s /\
            (!m. m <= 2 ==> oz m IN ring_carrier s) /\
            (ring_unit s (oz 1) \/ ring_unit s (oz 2)) /\
            weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
              (oz 0,oz 1,oz 2) = ring_0 s /\
            (?u. u IN ring_carrier s /\
                 ec_padd (s,h a1,h a2,h a3,h a4,h a6) (c 0,c 1,c 2)
                   (n 0,n 1,n 2) =
                 (ring_mul s (oz 0) u,ring_mul s (oz 1) u,
                  ring_mul s (oz 2) u)) /\
            (?v. v IN ring_carrier s /\
                 ec_padd3 (s,h a1,h a2,h a3,h a4,h a6) (c 0,c 1,c 2)
                   (n 0,n 1,n 2) =
                 (ring_mul s (oz 0) v,ring_mul s (oz 1) v,
                  ring_mul s (oz 2) v))`,
  BPT_PREP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`;
                 `(c:num->B) 0`; `(c:num->B) 1`; `(c:num->B) 2`]
    BPT_NEG_LAWS) THEN
  MP_TAC(ISPECL [`s:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`;
                 `(c:num->B) 0`; `(c:num->B) 1`; `(c:num->B) 2`]
    BPT_ZERO_LAWS) THEN
  ASM_REWRITE_TAC[RING_0; RING_1; RING_UNIT_1] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* Sums commute.                                                           *)

let EC_WEIERSTRASS_SUM_COMM = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 (s:B ring) h c d e.
        a1 = ring_0 r /\ a3 = ring_0 r /\
        a2 IN ring_carrier r /\ a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        ring_unit r (ec_disc(r,a1,a2,a3,a4,a6)) /\
        ring_homomorphism(r,s) h /\ local_ring s /\
        (!m. m <= 2 ==> c m IN ring_carrier s) /\
        (ring_unit s (c 1) \/ ring_unit s (c 2)) /\
        weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
          (c 0,c 1,c 2) = ring_0 s /\
        (!m. m <= 2 ==> d m IN ring_carrier s) /\
        (ring_unit s (d 1) \/ ring_unit s (d 2)) /\
        weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
          (d 0,d 1,d 2) = ring_0 s /\
        (!m. m <= 2 ==> e m IN ring_carrier s) /\
        (ring_unit s (e 1) \/ ring_unit s (e 2)) /\
        weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
          (e 0,e 1,e 2) = ring_0 s /\
        (?u. u IN ring_carrier s /\
             ec_padd (s,h a1,h a2,h a3,h a4,h a6) (c 0,c 1,c 2)
               (d 0,d 1,d 2) =
             (ring_mul s (e 0) u,ring_mul s (e 1) u,
              ring_mul s (e 2) u)) /\
        (?v. v IN ring_carrier s /\
             ec_padd3 (s,h a1,h a2,h a3,h a4,h a6) (c 0,c 1,c 2)
               (d 0,d 1,d 2) =
             (ring_mul s (e 0) v,ring_mul s (e 1) v,
              ring_mul s (e 2) v))
        ==> (!m. m <= 2 ==> e m IN ring_carrier s) /\
            (ring_unit s (e 1) \/ ring_unit s (e 2)) /\
            weierstrass_form s (h a1,h a2,h a3,h a4,h a6)
              (e 0,e 1,e 2) = ring_0 s /\
            (?u. u IN ring_carrier s /\
                 ec_padd (s,h a1,h a2,h a3,h a4,h a6) (d 0,d 1,d 2)
                   (c 0,c 1,c 2) =
                 (ring_mul s (e 0) u,ring_mul s (e 1) u,
                  ring_mul s (e 2) u)) /\
            (?v. v IN ring_carrier s /\
                 ec_padd3 (s,h a1,h a2,h a3,h a4,h a6) (d 0,d 1,d 2)
                   (c 0,c 1,c 2) =
                 (ring_mul s (e 0) v,ring_mul s (e 1) v,
                  ring_mul s (e 2) v))`,
  BPT_PREP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`;
                 `(c:num->B) 0`; `(c:num->B) 1`; `(c:num->B) 2`;
                 `(d:num->B) 0`; `(d:num->B) 1`; `(d:num->B) 2`;
                 `(e:num->B) 0`; `(e:num->B) 1`; `(e:num->B) 2`]
    BPT_COMM_LAWS) THEN
  ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecaddlocal_iface;;
type_invention_error := ellport_ecaddlocal_tie;;
