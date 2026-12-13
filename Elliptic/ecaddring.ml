(* ========================================================================= *)
(* Ring-level identities of the two projective addition laws of              *)
(* ecaddlaws.ml (the chord law ec_padd and the third law ec_padd3): the      *)
(* curve-side inputs for gluing them into the relative group law             *)
(* E x E -> E over a base ring:                                              *)
(*                                                                           *)
(*   the chord law maps pairs of solutions of the projective equation to a   *)
(*   solution, over any ring (EC_PADD_PCURVE, from the Taylor expansion of   *)
(*   the cubic along the chord)                                              *)
(*   the third law does so over a field with Delta <> 0                      *)
(*   (EC_PADD3_PCURVE_FIELD), and over any ring after multiplying by the     *)
(*   cube of any coordinate of the chord law (EC_PADD3_PCURVE_SCALED)        *)
(*   the negation keeps the curve, the chord law is antisymmetric, the       *)
(*   unit laws at O = (0:1:0) for both laws, and P + (-P) is a multiple      *)
(*   of O (EC_PNEG_PCURVE, EC_PADD_ANTISYM, EC_PADD_ZERO_LAWS,               *)
(*   EC_PADD3_ZERO_LAWS, EC_PADD_NEG)                                        *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecaddlaws.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecaddring_iface = !the_interface;;
let ellport_ecaddring_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Ring-level identities over any ring.                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The cubic along the chord. For G = lhs - rhs of the projective curve      *)
(* equation, G(uP - wQ) = u^3 G(P) - u^2 w D_Q G(P) + u w^2 D_P G(Q) - w^3   *)
(* G(Q) (the polars D are ec_ppolar), and the negation (X,-Y-a1 X-a3 Z,Z)    *)
(* keeps G. With u = D_P G(Q) and w = D_Q G(P) the middle terms cancel, so   *)
(* the chord law ec_padd = -(uP - wQ) stays on the curve over any ring.      *)
(* ------------------------------------------------------------------------- *)

let RLW_CHORD_CUBIC = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 u w X3 Y3 Z3.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R /\
        u IN ring_carrier R /\ w IN ring_carrier R /\
        ring_sub R (ring_mul R u X1) (ring_mul R w X2) = X3 /\
        ring_sub R
         (ring_sub R
           (ring_neg R (ring_sub R (ring_mul R u Y1) (ring_mul R w Y2)))
           (ring_mul R a1 (ring_sub R (ring_mul R u X1) (ring_mul R w X2))))
         (ring_mul R a3 (ring_sub R (ring_mul R u Z1) (ring_mul R w Z2))) =
        Y3 /\
        ring_sub R (ring_mul R u Z1) (ring_mul R w Z2) = Z3
        ==> ring_sub R
             (ring_add R (ring_add R (ring_mul R (ring_pow R Y3 2) Z3)
                           (ring_mul R a1 (ring_mul R X3 (ring_mul R Y3 Z3))))
               (ring_mul R a3 (ring_mul R Y3 (ring_pow R Z3 2))))
             (ring_add R (ring_pow R X3 3)
               (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X3 2) Z3))
                 (ring_add R (ring_mul R a4 (ring_mul R X3 (ring_pow R Z3 2)))
                           (ring_mul R a6 (ring_pow R Z3 3))))) =
            ring_add R
             (ring_sub R
               (ring_mul R (ring_pow R u 3)
         (ring_sub R
          (ring_add R (ring_add R (ring_mul R (ring_pow R Y1 2) Z1)
                        (ring_mul R a1 (ring_mul R X1 (ring_mul R Y1 Z1))))
            (ring_mul R a3 (ring_mul R Y1 (ring_pow R Z1 2))))
          (ring_add R (ring_pow R X1 3)
            (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X1 2) Z1))
              (ring_add R (ring_mul R a4 (ring_mul R X1 (ring_pow R Z1 2)))
                        (ring_mul R a6 (ring_pow R Z1 3)))))))
               (ring_mul R (ring_pow R w 3)
         (ring_sub R
          (ring_add R (ring_add R (ring_mul R (ring_pow R Y2 2) Z2)
                        (ring_mul R a1 (ring_mul R X2 (ring_mul R Y2 Z2))))
            (ring_mul R a3 (ring_mul R Y2 (ring_pow R Z2 2))))
          (ring_add R (ring_pow R X2 3)
            (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X2 2) Z2))
              (ring_add R (ring_mul R a4 (ring_mul R X2 (ring_pow R Z2 2)))
                        (ring_mul R a6 (ring_pow R Z2 3))))))))
             (ring_sub R
               (ring_mul R (ring_mul R u (ring_pow R w 2))
                 (ec_ppolar (R,a1,a2,a3,a4,a6) (X2,Y2,Z2) (X1,Y1,Z1)))
               (ring_mul R (ring_mul R (ring_pow R u 2) w)
                 (ec_ppolar (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  REWRITE_TAC[ec_ppolar] THEN RING_TAC);;

let EC_PADD_PCURVE = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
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
        ec_padd (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3)
        ==> ring_add R (ring_add R (ring_mul R (ring_pow R Y3 2) Z3)
                       (ring_mul R a1 (ring_mul R X3 (ring_mul R Y3 Z3))))
          (ring_mul R a3 (ring_mul R Y3 (ring_pow R Z3 2))) =
        ring_add R (ring_pow R X3 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X3 2) Z3))
            (ring_add R (ring_mul R a4 (ring_mul R X3 (ring_pow R Z3 2)))
                      (ring_mul R a6 (ring_pow R Z3 3))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_padd; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `ec_ppolar (R:A ring,a1,a2,a3,a4,a6) (X2,Y2,Z2) (X1,Y1,Z1)`;
                 `ec_ppolar (R:A ring,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2)`;
                 `X3:A`; `Y3:A`; `Z3:A`] RLW_CHORD_CUBIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_ppolar] THEN
    CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `X3 IN ring_carrier R /\ Y3 IN ring_carrier R /\ Z3 IN ring_carrier R /\
    ec_ppolar (R:A ring,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2)
      IN ring_carrier R /\
    ec_ppolar (R:A ring,a1,a2,a3,a4,a6) (X2,Y2,Z2) (X1,Y1,Z1)
      IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X3"; "Y3"; "Z3"] THEN REWRITE_TAC[ec_ppolar] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (fun th -> is_eq(concl th) && is_var(rhs(concl th))))) THEN
  DISCH_TAC THEN RING_TAC);;

let EC_PADD3_PCURVE_SCALED = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3 X4 Y4 Z4.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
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
        ec_padd (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3) /\
        ec_padd3 (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X4,Y4,Z4)
        ==> ring_mul R (ring_pow R X3 3)
             (ring_sub R
               (ring_add R (ring_add R (ring_mul R (ring_pow R Y4 2) Z4)
                  (ring_mul R a1 (ring_mul R X4 (ring_mul R Y4 Z4))))
                (ring_mul R a3 (ring_mul R Y4 (ring_pow R Z4 2))))
               (ring_add R (ring_pow R X4 3)
                (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X4 2) Z4))
                  (ring_add R (ring_mul R a4 (ring_mul R X4 (ring_pow R Z4 2)))
                    (ring_mul R a6 (ring_pow R Z4 3)))))) = ring_0 R /\
            ring_mul R (ring_pow R Y3 3)
             (ring_sub R
               (ring_add R (ring_add R (ring_mul R (ring_pow R Y4 2) Z4)
                  (ring_mul R a1 (ring_mul R X4 (ring_mul R Y4 Z4))))
                (ring_mul R a3 (ring_mul R Y4 (ring_pow R Z4 2))))
               (ring_add R (ring_pow R X4 3)
                (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X4 2) Z4))
                  (ring_add R (ring_mul R a4 (ring_mul R X4 (ring_pow R Z4 2)))
                    (ring_mul R a6 (ring_pow R Z4 3)))))) = ring_0 R /\
            ring_mul R (ring_pow R Z3 3)
             (ring_sub R
               (ring_add R (ring_add R (ring_mul R (ring_pow R Y4 2) Z4)
                  (ring_mul R a1 (ring_mul R X4 (ring_mul R Y4 Z4))))
                (ring_mul R a3 (ring_mul R Y4 (ring_pow R Z4 2))))
               (ring_add R (ring_pow R X4 3)
                (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X4 2) Z4))
                  (ring_add R (ring_mul R a4 (ring_mul R X4 (ring_pow R Z4 2)))
                    (ring_mul R a6 (ring_pow R Z4 3)))))) = ring_0 R`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL ([`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`; `X4:A`; `Y4:A`; `Z4:A`])
    EC_PADD_MINORS) THEN
  MP_TAC(ISPECL ([`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`]) EC_PADD_PCURVE) THEN
  MP_TAC(ISPECL ([`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`]) PLC_PADD_CARRIER) THEN
  MP_TAC(ISPECL ([`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X4:A`; `Y4:A`; `Z4:A`]) PLC_PADD3_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (fun th -> is_eq(concl th) && is_pair(rhs(concl th))))) THEN
  REPEAT(DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let EC_PNEG_PCURVE = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 Yn.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        Yn IN ring_carrier R /\
        ring_add R (ring_add R Y1 Yn)
          (ring_add R (ring_mul R a1 X1) (ring_mul R a3 Z1)) = ring_0 R /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y1 2) Z1)
                       (ring_mul R a1 (ring_mul R X1 (ring_mul R Y1 Z1))))
          (ring_mul R a3 (ring_mul R Y1 (ring_pow R Z1 2))) =
        ring_add R (ring_pow R X1 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X1 2) Z1))
            (ring_add R (ring_mul R a4 (ring_mul R X1 (ring_pow R Z1 2)))
                      (ring_mul R a6 (ring_pow R Z1 3))))
        ==> ring_add R (ring_add R (ring_mul R (ring_pow R Yn 2) Z1)
                           (ring_mul R a1 (ring_mul R X1 (ring_mul R Yn Z1))))
              (ring_mul R a3 (ring_mul R Yn (ring_pow R Z1 2))) =
            ring_add R (ring_pow R X1 3)
              (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X1 2) Z1))
                (ring_add R (ring_mul R a4 (ring_mul R X1 (ring_pow R Z1 2)))
                          (ring_mul R a6 (ring_pow R Z1 3))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN RING_TAC);;

let EC_PADD_ANTISYM = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R /\
        ec_padd (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3)
        ==> ec_padd (R,a1,a2,a3,a4,a6) (X2,Y2,Z2) (X1,Y1,Z1) =
            (ring_neg R X3,ring_neg R Y3,ring_neg R Z3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_padd; ec_ppolar; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let EC_PADD_ZERO_LAWS = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R
        ==> ec_padd (R,a1,a2,a3,a4,a6) (X1,Y1,Z1)
              (ring_0 R,ring_1 R,ring_0 R) =
            (ring_mul R Z1 X1,ring_mul R Z1 Y1,ring_mul R Z1 Z1) /\
            ec_padd (R,a1,a2,a3,a4,a6) (ring_0 R,ring_1 R,ring_0 R)
              (X2,Y2,Z2) =
            (ring_neg R (ring_mul R Z2 X2),ring_neg R (ring_mul R Z2 Y2),
             ring_neg R (ring_mul R Z2 Z2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_padd; ec_ppolar; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let EC_PADD3_ZERO_LAWS = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R
        ==> ec_padd3 (R,a1,a2,a3,a4,a6) (X1,Y1,Z1)
              (ring_0 R,ring_1 R,ring_0 R) =
            (ring_mul R Y1 X1,ring_mul R Y1 Y1,ring_mul R Y1 Z1) /\
            ec_padd3 (R,a1,a2,a3,a4,a6) (ring_0 R,ring_1 R,ring_0 R)
              (X2,Y2,Z2) =
            (ring_mul R (ring_add R (ring_add R (ring_mul R a1 X2) Y2)
                                    (ring_mul R a3 Z2)) X2,
             ring_mul R (ring_add R (ring_add R (ring_mul R a1 X2) Y2)
                                    (ring_mul R a3 Z2)) Y2,
             ring_mul R (ring_add R (ring_add R (ring_mul R a1 X2) Y2)
                                    (ring_mul R a3 Z2)) Z2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_padd3; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let EC_PADD_NEG = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 Yn X3 Y3 Z3.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        Yn IN ring_carrier R /\
        ring_add R (ring_add R Y1 Yn)
          (ring_add R (ring_mul R a1 X1) (ring_mul R a3 Z1)) = ring_0 R /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y1 2) Z1)
                       (ring_mul R a1 (ring_mul R X1 (ring_mul R Y1 Z1))))
          (ring_mul R a3 (ring_mul R Y1 (ring_pow R Z1 2))) =
        ring_add R (ring_pow R X1 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X1 2) Z1))
            (ring_add R (ring_mul R a4 (ring_mul R X1 (ring_pow R Z1 2)))
                      (ring_mul R a6 (ring_pow R Z1 3)))) /\
        ec_padd (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X1,Yn,Z1) = (X3,Y3,Z3)
        ==> X3 = ring_0 R /\ Z3 = ring_0 R`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_padd; ec_ppolar; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The third law over a field.                                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The projective equation under scaling, and at (0,Y,0).                    *)
(* ------------------------------------------------------------------------- *)

let PFD_PCURVE_MUL = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 c X0 Y0 Z0 X1 Y1 Z1.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\ c IN ring_carrier R /\
        X0 IN ring_carrier R /\ Y0 IN ring_carrier R /\ Z0 IN ring_carrier R /\
        ring_mul R c X0 = X1 /\ ring_mul R c Y0 = Y1 /\ ring_mul R c Z0 = Z1 /\
        ring_add R (ring_add R (ring_mul R (ring_pow R Y0 2) Z0)
                       (ring_mul R a1 (ring_mul R X0 (ring_mul R Y0 Z0))))
          (ring_mul R a3 (ring_mul R Y0 (ring_pow R Z0 2))) =
        ring_add R (ring_pow R X0 3)
          (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X0 2) Z0))
            (ring_add R (ring_mul R a4 (ring_mul R X0 (ring_pow R Z0 2)))
                      (ring_mul R a6 (ring_pow R Z0 3))))
        ==> ring_add R (ring_add R (ring_mul R (ring_pow R Y1 2) Z1)
                           (ring_mul R a1 (ring_mul R X1 (ring_mul R Y1 Z1))))
              (ring_mul R a3 (ring_mul R Y1 (ring_pow R Z1 2))) =
            ring_add R (ring_pow R X1 3)
              (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X1 2) Z1))
                (ring_add R (ring_mul R a4 (ring_mul R X1 (ring_pow R Z1 2)))
                          (ring_mul R a6 (ring_pow R Z1 3))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  RING_TAC);;

let PFD_PCURVE_SCALE_EQ = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 c X0 Y0 Z0.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ c IN ring_carrier f /\
        ~(c = ring_0 f) /\
        X0 IN ring_carrier f /\ Y0 IN ring_carrier f /\ Z0 IN ring_carrier f
        ==> (ring_add f
              (ring_add f
                (ring_mul f (ring_pow f (ring_mul f c Y0) 2)
                            (ring_mul f c Z0))
                (ring_mul f a1 (ring_mul f (ring_mul f c X0)
                  (ring_mul f (ring_mul f c Y0) (ring_mul f c Z0)))))
              (ring_mul f a3 (ring_mul f (ring_mul f c Y0)
                (ring_pow f (ring_mul f c Z0) 2))) =
             ring_add f (ring_pow f (ring_mul f c X0) 3)
              (ring_add f
                (ring_mul f a2 (ring_mul f (ring_pow f (ring_mul f c X0) 2)
                                           (ring_mul f c Z0)))
                (ring_add f
                  (ring_mul f a4 (ring_mul f (ring_mul f c X0)
                                   (ring_pow f (ring_mul f c Z0) 2)))
                  (ring_mul f a6 (ring_pow f (ring_mul f c Z0) 3)))) <=>
             ring_add f (ring_add f (ring_mul f (ring_pow f Y0 2) Z0)
                           (ring_mul f a1 (ring_mul f X0 (ring_mul f Y0 Z0))))
              (ring_mul f a3 (ring_mul f Y0 (ring_pow f Z0 2))) =
             ring_add f (ring_pow f X0 3)
              (ring_add f (ring_mul f a2 (ring_mul f (ring_pow f X0 2) Z0))
                (ring_add f (ring_mul f a4 (ring_mul f X0 (ring_pow f Z0 2)))
                          (ring_mul f a6 (ring_pow f Z0 3)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul f (ring_inv f c) c = ring_1 f /\
    ring_inv f c IN ring_carrier (f:A ring)`
  MP_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_LINV; RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f c:A`,`d:A`) THEN REPEAT STRIP_TAC THEN
  EQ_TAC THEN DISCH_TAC THEN RING_TAC);;

let PFD_PCURVE_ZERO = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X0 Y0 Z0.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\ Y0 IN ring_carrier R /\
        X0 = ring_0 R /\ Z0 = ring_0 R
        ==> ring_add R (ring_add R (ring_mul R (ring_pow R Y0 2) Z0)
                           (ring_mul R a1 (ring_mul R X0 (ring_mul R Y0 Z0))))
              (ring_mul R a3 (ring_mul R Y0 (ring_pow R Z0 2))) =
            ring_add R (ring_pow R X0 3)
              (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X0 2) Z0))
                (ring_add R (ring_mul R a4 (ring_mul R X0 (ring_pow R Z0 2)))
                          (ring_mul R a6 (ring_pow R Z0 3))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Cancelling a cube of a nonzero coordinate in a field.                     *)
(* ------------------------------------------------------------------------- *)

let PFD_EQ_OF_CUBES = prove
 (`!(f:A ring) x y z a b.
        field f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\ z IN ring_carrier f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(x = ring_0 f /\ y = ring_0 f /\ z = ring_0 f)
        ==> ring_mul f (ring_pow f x 3) (ring_sub f a b) = ring_0 f /\
            ring_mul f (ring_pow f y 3) (ring_sub f a b) = ring_0 f /\
            ring_mul f (ring_pow f z 3) (ring_sub f a b) = ring_0 f
            ==> a = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`] RING_SUB_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_SUB; ARITH_EQ] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The third law at the zero vector, and ec_proj never vanishes.             *)
(* ------------------------------------------------------------------------- *)

let PFD_PADD3_ZERO = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R
        ==> ec_padd3 (R,a1,a2,a3,a4,a6) (ring_0 R,ring_0 R,ring_0 R)
              (X2,Y2,Z2) =
            (ring_0 R,ring_0 R,ring_0 R) /\
            ec_padd3 (R,a1,a2,a3,a4,a6) (X1,Y1,Z1)
              (ring_0 R,ring_0 R,ring_0 R) =
            (ring_0 R,ring_0 R,ring_0 R)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_padd3; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let PFD_PROJ_NONZERO = prove
 (`!(f:A ring) P.
        field f ==> ~(ec_proj f P = (ring_0 f,ring_0 f,ring_0 f))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  SIMP_TAC[ec_proj; PAIR_EQ; FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* On the diagonal of the curve: O gives O; the point SOME(x,y) gives        *)
(* (u A,B,u^3) (PLC_PADD3_DIAG_EQ), which is (0,B,0) for u = 0 and else Z    *)
(* times the affine point 2P (PLC_PADD3_SUM_DIAG, EC_POINTS_ADD).            *)
(* ------------------------------------------------------------------------- *)

let PFD_DIAG_CURVE = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 P X0 Y0 Z0.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        P IN ec_points(f,a1,a2,a3,a4,a6) /\
        ec_padd3 (f,a1,a2,a3,a4,a6) (ec_proj f P) (ec_proj f P) = (X0,Y0,Z0)
        ==> ring_add f (ring_add f (ring_mul f (ring_pow f Y0 2) Z0)
                           (ring_mul f a1 (ring_mul f X0 (ring_mul f Y0 Z0))))
              (ring_mul f a3 (ring_mul f Y0 (ring_pow f Z0 2))) =
            ring_add f (ring_pow f X0 3)
              (ring_add f (ring_mul f a2 (ring_mul f (ring_pow f X0 2) Z0))
                (ring_add f (ring_mul f a4 (ring_mul f X0 (ring_pow f Z0 2)))
                          (ring_mul f a6 (ring_pow f Z0 3))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `P:(A#A)option` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC))) THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[ec_proj; PLC_PADD3_O; PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (ASSUME_TAC o SYM)) THEN
    MATCH_MP_TAC PFD_PCURVE_ZERO THEN ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve] o
    MATCH_MP EC_POINTS_IMP_CURVE o REWRITE_RULE[IN]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_proj]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `ring_1 f:A`; `x:A`; `y:A`; `ring_1 f:A`;
                 `X0:A`; `Y0:A`; `Z0:A`] PLC_PADD3_CARRIER) THEN
  ASM_REWRITE_TAC[RING_1] THEN STRIP_TAC THEN
  ASM_CASES_TAC `Z0 = ring_0 (f:A ring)` THENL
   [ABBREV_TAC `u = ring_add f (ring_mul f (ring_of_num f 2) y)
                               (ring_add f (ring_mul f a1 x) (a3:A))` THEN
    ABBREV_TAC
     `v = ring_sub f (ring_mul f a1 y)
           (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
             (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x))
                         (a4:A)))` THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier f /\ (v:A) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["u"; "v"] THEN CONJ_TAC THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`; `u:A`; `v:A`; `X0:A`; `Y0:A`; `Z0:A`]
           PLC_PADD3_DIAG_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (MP_TAC o SYM))) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 ARITH_EQ] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC PFD_PCURVE_ZERO THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x:A,y:A)`; `X0:A`; `Y0:A`; `Z0:A`]
         PLC_PADD3_SUM_DIAG) THEN
  ASM_REWRITE_TAC[ec_proj] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `SOME(ring_div f X0 Z0,ring_div f Y0 Z0) IN
    ec_points(f:A ring,a1,a2,a3,a4,a6)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN] THEN
    MATCH_MP_TAC EC_POINTS_ADD THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM IN] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(ring_div f X0 Z0,ring_div (f:A ring) Y0 Z0)`;
                 `ring_div f X0 Z0:A`; `ring_div f Y0 Z0:A`; `ring_1 f:A`]
         PLC_PROJ_CURVE) THEN
  ASM_REWRITE_TAC[ec_proj] THEN STRIP_TAC THEN
  MATCH_MP_TAC PFD_PCURVE_MUL THEN
  MAP_EVERY EXISTS_TAC
   [`Z0:A`; `ring_div f X0 Z0:A`; `ring_div f Y0 Z0:A`; `ring_1 f:A`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_SIMP_TAC[FIELD_DIV_LMUL; RING_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Where the chord law vanishes on two points, they agree (EC_PADD_EQ_ZERO). *)
(* ------------------------------------------------------------------------- *)

let PFD_PADD_ZERO_CURVE = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 P Q X0 Y0 Z0.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        P IN ec_points(f,a1,a2,a3,a4,a6) /\ Q IN ec_points(f,a1,a2,a3,a4,a6) /\
        ec_padd (f,a1,a2,a3,a4,a6) (ec_proj f P) (ec_proj f Q) =
        (ring_0 f,ring_0 f,ring_0 f) /\
        ec_padd3 (f,a1,a2,a3,a4,a6) (ec_proj f P) (ec_proj f Q) = (X0,Y0,Z0)
        ==> ring_add f (ring_add f (ring_mul f (ring_pow f Y0 2) Z0)
                           (ring_mul f a1 (ring_mul f X0 (ring_mul f Y0 Z0))))
              (ring_mul f a3 (ring_mul f Y0 (ring_pow f Z0 2))) =
            ring_add f (ring_pow f X0 3)
              (ring_add f (ring_mul f a2 (ring_mul f (ring_pow f X0 2) Z0))
                (ring_add f (ring_mul f a4 (ring_mul f X0 (ring_pow f Z0 2)))
                          (ring_mul f a6 (ring_pow f Z0 3))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `P:(A#A)option`; `Q:(A#A)option`] EC_PADD_EQ_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MATCH_MP_TAC PFD_DIAG_CURVE THEN EXISTS_TAC `Q:(A#A)option` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The target.                                                               *)
(* ------------------------------------------------------------------------- *)

let EC_PADD3_PCURVE_FIELD = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 X4 Y4 Z4.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        X1 IN ring_carrier f /\ Y1 IN ring_carrier f /\ Z1 IN ring_carrier f /\
        X2 IN ring_carrier f /\ Y2 IN ring_carrier f /\ Z2 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ring_add f (ring_add f (ring_mul f (ring_pow f Y1 2) Z1)
                       (ring_mul f a1 (ring_mul f X1 (ring_mul f Y1 Z1))))
          (ring_mul f a3 (ring_mul f Y1 (ring_pow f Z1 2))) =
        ring_add f (ring_pow f X1 3)
          (ring_add f (ring_mul f a2 (ring_mul f (ring_pow f X1 2) Z1))
            (ring_add f (ring_mul f a4 (ring_mul f X1 (ring_pow f Z1 2)))
                      (ring_mul f a6 (ring_pow f Z1 3)))) /\
        ring_add f (ring_add f (ring_mul f (ring_pow f Y2 2) Z2)
                       (ring_mul f a1 (ring_mul f X2 (ring_mul f Y2 Z2))))
          (ring_mul f a3 (ring_mul f Y2 (ring_pow f Z2 2))) =
        ring_add f (ring_pow f X2 3)
          (ring_add f (ring_mul f a2 (ring_mul f (ring_pow f X2 2) Z2))
            (ring_add f (ring_mul f a4 (ring_mul f X2 (ring_pow f Z2 2)))
                      (ring_mul f a6 (ring_pow f Z2 3)))) /\
        ec_padd3 (f,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X4,Y4,Z4)
        ==> ring_add f (ring_add f (ring_mul f (ring_pow f Y4 2) Z4)
                           (ring_mul f a1 (ring_mul f X4 (ring_mul f Y4 Z4))))
              (ring_mul f a3 (ring_mul f Y4 (ring_pow f Z4 2))) =
            ring_add f (ring_pow f X4 3)
              (ring_add f (ring_mul f a2 (ring_mul f (ring_pow f X4 2) Z4))
                (ring_add f (ring_mul f a4 (ring_mul f X4 (ring_pow f Z4 2)))
                          (ring_mul f a6 (ring_pow f Z4 3))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X4:A`; `Y4:A`; `Z4:A`] PLC_PADD3_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_CHOOSE_THEN `X3:A` (X_CHOOSE_THEN `Y3:A` (X_CHOOSE_TAC `Z3:A`))
   (ISPEC `ec_padd (f:A ring,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2)`
     PLC_TRIPLE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`] PLC_PADD_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `X3 = ring_0 f /\ Y3 = ring_0 f /\ Z3 = ring_0 (f:A ring)`
  THENL
   [FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC);
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                   `X3:A`; `Y3:A`; `Z3:A`; `X4:A`; `Y4:A`; `Z4:A`]
      EC_PADD3_PCURVE_SCALED) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PFD_EQ_OF_CUBES THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC] THEN
  ASM_CASES_TAC `X1 = ring_0 f /\ Y1 = ring_0 f /\ Z1 = ring_0 (f:A ring)`
  THENL
   [FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
                   `X2:A`; `Y2:A`; `Z2:A`] PFD_PADD3_ZERO) THEN
    ASM_REWRITE_TAC[RING_0; PAIR_EQ] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC PFD_PCURVE_ZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `X2 = ring_0 f /\ Y2 = ring_0 f /\ Z2 = ring_0 (f:A ring)`
  THENL
   [FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `X1:A`; `Y1:A`; `Z1:A`;
                   `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`]
      PFD_PADD3_ZERO) THEN
    ASM_REWRITE_TAC[RING_0; PAIR_EQ] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC PFD_PCURVE_ZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`] PLD_PCURVE_PROJ_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option`
   (X_CHOOSE_THEN `l:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X2:A`; `Y2:A`; `Z2:A`] PLD_PCURVE_PROJ_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(A#A)option`
   (X_CHOOSE_THEN `m:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(l = ring_0 (f:A ring)) /\ ~(m = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `P:(A#A)option`] PFD_PROJ_NONZERO) THEN
    MP_TAC(ISPECL [`f:A ring`; `Q:(A#A)option`] PFD_PROJ_NONZERO) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_SMT_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_pow f (ring_mul f l m) 2:A`; `X4:A`; `Y4:A`; `Z4:A`]
         PFD_PCURVE_SCALE_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_MUL; INTEGRAL_DOMAIN_POW_EQ_0;
                 INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 ARITH_EQ];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC PFD_PADD_ZERO_CURVE THEN
  MAP_EVERY EXISTS_TAC [`P:(A#A)option`; `Q:(A#A)option`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                   `l:A`; `m:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`]
      EC_PADD_HOMOGENEOUS) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; RING_MUL];
    MATCH_MP_TAC EC_PADD3_HOMOGENEOUS THEN ASM_REWRITE_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecaddring_iface;;
type_invention_error := ellport_ecaddring_tie;;
