(* ========================================================================= *)
(* Projective addition laws for Weierstrass cubics: a complete system of     *)
(* two laws of bidegree (2,2), the curve side of the relative group law      *)
(* (Lange-Ruppert and Bosma-Lenstra).                                        *)
(*                                                                           *)
(*   the chord law ec_padd: minus the third point c12 P - c21 Q of the       *)
(*   line PQ (c21, c12 the polars ec_ppolar); the third law ec_padd3 (the    *)
(*   doubling formula on the diagonal); ec_proj, projective coordinates      *)
(*   both laws are homogeneous of bidegree (2,2), commute with ring          *)
(*   homomorphisms, and have 2x2 minors in the ideal of the two curve        *)
(*   equations, over any ring (EC_PADD_MINORS)                               *)
(*   over a field each nonzero value is P + Q (EC_PADD_SUM, EC_PADD3_SUM);   *)
(*   the chord law vanishes exactly on the diagonal, the third law nowhere   *)
(*   on it (EC_PADD_EQ_ZERO, EC_PADD3_DIAG), so one of the two is nonzero    *)
(*   (EC_PADD_COMPLETE)                                                      *)
(*   over a local ring with Delta a unit, some coordinate of one of the      *)
(*   two laws is a unit (EC_PADD_LOCAL)                                      *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecmorph.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecaddlaws_iface = !the_interface;;
let ellport_ecaddlaws_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions: polars, the two laws, projective coordinates.                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The polar of the cubic at P = (X1,Y1,Z1) in the direction Q: the sum of   *)
(* the partial derivatives of F at P weighted by the coordinates of Q.       *)

let ec_ppolar = new_definition
 `ec_ppolar (R:A ring,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) =
        ring_add R
         (ring_mul R X2
           (ring_sub R (ring_mul R a1 (ring_mul R Y1 Z1))
             (ring_add R (ring_mul R (ring_of_num R 3) (ring_pow R X1 2))
               (ring_add R (ring_mul R (ring_of_num R 2)
                                        (ring_mul R a2 (ring_mul R X1 Z1)))
                           (ring_mul R a4 (ring_pow R Z1 2))))))
         (ring_add R
           (ring_mul R Y2
             (ring_add R (ring_mul R (ring_of_num R 2) (ring_mul R Y1 Z1))
               (ring_add R (ring_mul R a1 (ring_mul R X1 Z1))
                           (ring_mul R a3 (ring_pow R Z1 2)))))
           (ring_mul R Z2
             (ring_sub R
               (ring_add R (ring_pow R Y1 2)
                 (ring_add R (ring_mul R a1 (ring_mul R X1 Y1))
                   (ring_mul R (ring_of_num R 2)
                     (ring_mul R a3 (ring_mul R Y1 Z1)))))
               (ring_add R (ring_mul R a2 (ring_pow R X1 2))
                 (ring_add R (ring_mul R (ring_of_num R 2)
                                         (ring_mul R a4 (ring_mul R X1 Z1)))
                   (ring_mul R (ring_of_num R 3)
                     (ring_mul R a6 (ring_pow R Z1 2))))))))`;;

(* The chord law: minus the third point c12 P - c21 Q of the line PQ.        *)

let ec_padd = new_definition
 `ec_padd (R:A ring,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) =
        (ring_sub R
          (ring_mul R (ec_ppolar (R,a1,a2,a3,a4,a6) (X2,Y2,Z2) (X1,Y1,Z1)) X1)
          (ring_mul R (ec_ppolar (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2)) X2),
         ring_sub R
          (ring_sub R
            (ring_neg R
              (ring_sub R
                (ring_mul R (ec_ppolar (R,a1,a2,a3,a4,a6) (X2,Y2,Z2)
                                       (X1,Y1,Z1)) Y1)
                (ring_mul R (ec_ppolar (R,a1,a2,a3,a4,a6) (X1,Y1,Z1)
                                       (X2,Y2,Z2)) Y2)))
            (ring_mul R a1
              (ring_sub R
                (ring_mul R (ec_ppolar (R,a1,a2,a3,a4,a6) (X2,Y2,Z2)
                                       (X1,Y1,Z1)) X1)
                (ring_mul R (ec_ppolar (R,a1,a2,a3,a4,a6) (X1,Y1,Z1)
                                       (X2,Y2,Z2)) X2))))
          (ring_mul R a3
            (ring_sub R
              (ring_mul R (ec_ppolar (R,a1,a2,a3,a4,a6) (X2,Y2,Z2)
                                     (X1,Y1,Z1)) Z1)
              (ring_mul R (ec_ppolar (R,a1,a2,a3,a4,a6) (X1,Y1,Z1)
                                     (X2,Y2,Z2)) Z2))),
         ring_sub R
          (ring_mul R (ec_ppolar (R,a1,a2,a3,a4,a6) (X2,Y2,Z2) (X1,Y1,Z1)) Z1)
          (ring_mul R (ec_ppolar (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2))
                      Z2))`;;

(* The third law: an addition law of bidegree (2,2) whose value on the       *)
(* diagonal is the doubling formula.                                         *)

let ec_padd3 = new_definition
 `ec_padd3 (R:A ring,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) =
       (ring_add R (ring_mul R (ring_neg R (ring_mul R a1 a2)) (ring_mul R
        (ring_pow R X1 2) (ring_pow R X2 2))) (ring_add R (ring_mul R (ring_neg
        R a2) (ring_mul R (ring_pow R X1 2) (ring_mul R X2 Y2))) (ring_add R
        (ring_mul R (ring_add R (ring_neg R (ring_mul R (ring_pow R a1 2) a3))
        (ring_mul R (ring_of_int R (-- &2)) (ring_mul R a1 a4))) (ring_mul R
        (ring_pow R X1 2) (ring_mul R X2 Z2))) (ring_add R (ring_mul R
        (ring_add R (ring_neg R (ring_mul R a1 a3)) (ring_neg R a4)) (ring_mul
        R (ring_pow R X1 2) (ring_mul R Y2 Z2))) (ring_add R (ring_mul R
        (ring_add R (ring_neg R (ring_mul R a1 (ring_pow R a3 2))) (ring_mul R
        (ring_of_int R (-- &3)) (ring_mul R a1 a6))) (ring_mul R (ring_pow R X1
        2) (ring_pow R Z2 2))) (ring_add R (ring_mul R (ring_add R (ring_pow R
        a1 2) (ring_neg R a2)) (ring_mul R X1 (ring_mul R Y1 (ring_pow R X2
        2)))) (ring_add R (ring_mul R (ring_mul R (ring_of_int R (&2)) a1)
        (ring_mul R X1 (ring_mul R Y1 (ring_mul R X2 Y2)))) (ring_add R
        (ring_mul R (ring_mul R (ring_of_int R (-- &2)) a4) (ring_mul R X1
        (ring_mul R Y1 (ring_mul R X2 Z2)))) (ring_add R (ring_mul R X1
        (ring_mul R Y1 (ring_pow R Y2 2))) (ring_add R (ring_mul R (ring_add R
        (ring_neg R (ring_pow R a3 2)) (ring_mul R (ring_of_int R (-- &3)) a6))
        (ring_mul R X1 (ring_mul R Y1 (ring_pow R Z2 2)))) (ring_add R
        (ring_mul R (ring_add R (ring_neg R (ring_mul R a1 a4)) (ring_neg R
        (ring_mul R a2 a3))) (ring_mul R X1 (ring_mul R Z1 (ring_pow R X2 2))))
        (ring_add R (ring_mul R (ring_mul R (ring_of_int R (-- &2)) a4)
        (ring_mul R X1 (ring_mul R Z1 (ring_mul R X2 Y2)))) (ring_add R
        (ring_mul R (ring_add R (ring_mul R (ring_of_int R (-- &2)) (ring_mul R
        a1 (ring_pow R a3 2))) (ring_add R (ring_mul R (ring_of_int R (-- &6))
        (ring_mul R a1 a6)) (ring_mul R (ring_of_int R (-- &2)) (ring_mul R a3
        a4)))) (ring_mul R X1 (ring_mul R Z1 (ring_mul R X2 Z2)))) (ring_add R
        (ring_mul R (ring_add R (ring_mul R (ring_of_int R (-- &2)) (ring_pow R
        a3 2)) (ring_mul R (ring_of_int R (-- &6)) a6)) (ring_mul R X1
        (ring_mul R Z1 (ring_mul R Y2 Z2)))) (ring_add R (ring_mul R (ring_add
        R (ring_neg R (ring_mul R (ring_pow R a1 3) a6)) (ring_add R (ring_mul
        R (ring_pow R a1 2) (ring_mul R a3 a4)) (ring_add R (ring_neg R
        (ring_mul R a1 (ring_mul R a2 (ring_pow R a3 2)))) (ring_add R
        (ring_mul R (ring_of_int R (-- &4)) (ring_mul R a1 (ring_mul R a2 a6)))
        (ring_add R (ring_mul R a1 (ring_pow R a4 2)) (ring_add R (ring_neg R
        (ring_pow R a3 3)) (ring_mul R (ring_of_int R (-- &3)) (ring_mul R a3
        a6)))))))) (ring_mul R X1 (ring_mul R Z1 (ring_pow R Z2 2)))) (ring_add
        R (ring_mul R a1 (ring_mul R (ring_pow R Y1 2) (ring_pow R X2 2)))
        (ring_add R (ring_mul R (ring_pow R Y1 2) (ring_mul R X2 Y2)) (ring_add
        R (ring_mul R a3 (ring_mul R (ring_pow R Y1 2) (ring_mul R X2 Z2)))
        (ring_add R (ring_mul R (ring_add R (ring_mul R a1 a3) (ring_neg R a4))
        (ring_mul R Y1 (ring_mul R Z1 (ring_pow R X2 2)))) (ring_add R
        (ring_mul R (ring_mul R (ring_of_int R (&2)) a3) (ring_mul R Y1
        (ring_mul R Z1 (ring_mul R X2 Y2)))) (ring_add R (ring_mul R (ring_mul
        R (ring_of_int R (-- &6)) a6) (ring_mul R Y1 (ring_mul R Z1 (ring_mul R
        X2 Z2)))) (ring_add R (ring_mul R (ring_add R (ring_neg R (ring_mul R
        (ring_pow R a1 2) a6)) (ring_add R (ring_mul R a1 (ring_mul R a3 a4))
        (ring_add R (ring_neg R (ring_mul R a2 (ring_pow R a3 2))) (ring_add R
        (ring_mul R (ring_of_int R (-- &4)) (ring_mul R a2 a6)) (ring_pow R a4
        2))))) (ring_mul R Y1 (ring_mul R Z1 (ring_pow R Z2 2)))) (ring_add R
        (ring_mul R (ring_neg R (ring_mul R a3 a4)) (ring_mul R (ring_pow R Z1
        2) (ring_pow R X2 2))) (ring_add R (ring_mul R (ring_mul R (ring_of_int
        R (-- &3)) a6) (ring_mul R (ring_pow R Z1 2) (ring_mul R X2 Y2)))
        (ring_add R (ring_mul R (ring_add R (ring_neg R (ring_pow R a3 3))
        (ring_mul R (ring_of_int R (-- &6)) (ring_mul R a3 a6))) (ring_mul R
        (ring_pow R Z1 2) (ring_mul R X2 Z2))) (ring_add R (ring_mul R
        (ring_add R (ring_neg R (ring_mul R (ring_pow R a1 2) a6)) (ring_add R
        (ring_mul R a1 (ring_mul R a3 a4)) (ring_add R (ring_neg R (ring_mul R
        a2 (ring_pow R a3 2))) (ring_add R (ring_mul R (ring_of_int R (-- &4))
        (ring_mul R a2 a6)) (ring_pow R a4 2))))) (ring_mul R (ring_pow R Z1 2)
        (ring_mul R Y2 Z2))) (ring_mul R (ring_add R (ring_neg R (ring_mul R
        (ring_pow R a1 2) (ring_mul R a3 a6))) (ring_add R (ring_mul R a1
        (ring_mul R (ring_pow R a3 2) a4)) (ring_add R (ring_neg R (ring_mul R
        a2 (ring_pow R a3 3))) (ring_add R (ring_mul R (ring_of_int R (-- &4))
        (ring_mul R a2 (ring_mul R a3 a6))) (ring_mul R a3 (ring_pow R a4
        2)))))) (ring_mul R (ring_pow R Z1 2) (ring_pow R Z2
        2)))))))))))))))))))))))))))),
        ring_add R (ring_mul R (ring_add R (ring_neg R (ring_pow R a2 2))
        (ring_mul R (ring_of_int R (&3)) a4)) (ring_mul R (ring_pow R X1 2)
        (ring_pow R X2 2))) (ring_add R (ring_mul R (ring_add R (ring_mul R
        (ring_pow R a1 2) a4) (ring_add R (ring_mul R (ring_of_int R (-- &2))
        (ring_mul R a1 (ring_mul R a2 a3))) (ring_add R (ring_neg R (ring_mul R
        a2 a4)) (ring_add R (ring_mul R (ring_of_int R (&3)) (ring_pow R a3 2))
        (ring_mul R (ring_of_int R (&9)) a6))))) (ring_mul R (ring_pow R X1 2)
        (ring_mul R X2 Z2))) (ring_add R (ring_mul R (ring_add R (ring_mul R
        (ring_of_int R (&3)) (ring_mul R (ring_pow R a1 2) a6)) (ring_add R
        (ring_mul R (ring_of_int R (-- &2)) (ring_mul R a1 (ring_mul R a3 a4)))
        (ring_add R (ring_mul R a2 (ring_pow R a3 2)) (ring_add R (ring_mul R
        (ring_of_int R (&3)) (ring_mul R a2 a6)) (ring_neg R (ring_pow R a4
        2)))))) (ring_mul R (ring_pow R X1 2) (ring_pow R Z2 2))) (ring_add R
        (ring_mul R (ring_add R (ring_mul R a1 a2) (ring_mul R (ring_of_int R
        (-- &3)) a3)) (ring_mul R X1 (ring_mul R Y1 (ring_pow R X2 2))))
        (ring_add R (ring_mul R (ring_add R (ring_mul R (ring_of_int R (&2))
        (ring_mul R a1 a4)) (ring_mul R (ring_of_int R (-- &2)) (ring_mul R a2
        a3))) (ring_mul R X1 (ring_mul R Y1 (ring_mul R X2 Z2)))) (ring_add R
        (ring_mul R (ring_add R (ring_mul R (ring_of_int R (&3)) (ring_mul R a1
        a6)) (ring_neg R (ring_mul R a3 a4))) (ring_mul R X1 (ring_mul R Y1
        (ring_pow R Z2 2)))) (ring_add R (ring_mul R (ring_add R (ring_neg R
        (ring_mul R a2 a4)) (ring_mul R (ring_of_int R (&9)) a6)) (ring_mul R
        X1 (ring_mul R Z1 (ring_pow R X2 2)))) (ring_add R (ring_mul R
        (ring_add R (ring_mul R (ring_of_int R (&6)) (ring_mul R (ring_pow R a1
        2) a6)) (ring_add R (ring_mul R (ring_of_int R (-- &4)) (ring_mul R a1
        (ring_mul R a3 a4))) (ring_add R (ring_mul R (ring_of_int R (&2))
        (ring_mul R a2 (ring_pow R a3 2))) (ring_add R (ring_mul R (ring_of_int
        R (&12)) (ring_mul R a2 a6)) (ring_mul R (ring_of_int R (-- &4))
        (ring_pow R a4 2)))))) (ring_mul R X1 (ring_mul R Z1 (ring_mul R X2
        Z2)))) (ring_add R (ring_mul R (ring_add R (ring_mul R (ring_pow R a1
        4) a6) (ring_add R (ring_neg R (ring_mul R (ring_pow R a1 3) (ring_mul
        R a3 a4))) (ring_add R (ring_mul R (ring_pow R a1 2) (ring_mul R a2
        (ring_pow R a3 2))) (ring_add R (ring_mul R (ring_of_int R (&5))
        (ring_mul R (ring_pow R a1 2) (ring_mul R a2 a6))) (ring_add R
        (ring_neg R (ring_mul R (ring_pow R a1 2) (ring_pow R a4 2))) (ring_add
        R (ring_neg R (ring_mul R a1 (ring_mul R a2 (ring_mul R a3 a4))))
        (ring_add R (ring_neg R (ring_mul R a1 (ring_pow R a3 3))) (ring_add R
        (ring_mul R (ring_of_int R (-- &3)) (ring_mul R a1 (ring_mul R a3 a6)))
        (ring_add R (ring_mul R (ring_pow R a2 2) (ring_pow R a3 2)) (ring_add
        R (ring_mul R (ring_of_int R (&4)) (ring_mul R (ring_pow R a2 2) a6))
        (ring_add R (ring_neg R (ring_mul R a2 (ring_pow R a4 2))) (ring_add R
        (ring_neg R (ring_mul R (ring_pow R a3 2) a4)) (ring_mul R (ring_of_int
        R (-- &3)) (ring_mul R a4 a6)))))))))))))) (ring_mul R X1 (ring_mul R
        Z1 (ring_pow R Z2 2)))) (ring_add R (ring_mul R a1 (ring_mul R
        (ring_pow R Y1 2) (ring_mul R X2 Y2))) (ring_add R (ring_mul R
        (ring_pow R Y1 2) (ring_pow R Y2 2)) (ring_add R (ring_mul R a3
        (ring_mul R (ring_pow R Y1 2) (ring_mul R Y2 Z2))) (ring_add R
        (ring_mul R (ring_add R (ring_mul R a1 a4) (ring_neg R (ring_mul R a2
        a3))) (ring_mul R Y1 (ring_mul R Z1 (ring_pow R X2 2)))) (ring_add R
        (ring_mul R (ring_add R (ring_mul R (ring_of_int R (&6)) (ring_mul R a1
        a6)) (ring_mul R (ring_of_int R (-- &2)) (ring_mul R a3 a4))) (ring_mul
        R Y1 (ring_mul R Z1 (ring_mul R X2 Z2)))) (ring_add R (ring_mul R
        (ring_add R (ring_mul R (ring_pow R a1 3) a6) (ring_add R (ring_neg R
        (ring_mul R (ring_pow R a1 2) (ring_mul R a3 a4))) (ring_add R
        (ring_mul R a1 (ring_mul R a2 (ring_pow R a3 2))) (ring_add R (ring_mul
        R (ring_of_int R (&4)) (ring_mul R a1 (ring_mul R a2 a6))) (ring_add R
        (ring_neg R (ring_mul R a1 (ring_pow R a4 2))) (ring_add R (ring_neg R
        (ring_pow R a3 3)) (ring_mul R (ring_of_int R (-- &3)) (ring_mul R a3
        a6)))))))) (ring_mul R Y1 (ring_mul R Z1 (ring_pow R Z2 2)))) (ring_add
        R (ring_mul R (ring_add R (ring_mul R (ring_of_int R (&3)) (ring_mul R
        a2 a6)) (ring_neg R (ring_pow R a4 2))) (ring_mul R (ring_pow R Z1 2)
        (ring_pow R X2 2))) (ring_add R (ring_mul R (ring_add R (ring_mul R
        (ring_pow R a1 2) (ring_mul R a2 a6)) (ring_add R (ring_neg R (ring_mul
        R a1 (ring_mul R a2 (ring_mul R a3 a4)))) (ring_add R (ring_mul R
        (ring_of_int R (&3)) (ring_mul R a1 (ring_mul R a3 a6))) (ring_add R
        (ring_mul R (ring_pow R a2 2) (ring_pow R a3 2)) (ring_add R (ring_mul
        R (ring_of_int R (&4)) (ring_mul R (ring_pow R a2 2) a6)) (ring_add R
        (ring_neg R (ring_mul R a2 (ring_pow R a4 2))) (ring_add R (ring_mul R
        (ring_of_int R (-- &2)) (ring_mul R (ring_pow R a3 2) a4)) (ring_mul R
        (ring_of_int R (-- &3)) (ring_mul R a4 a6))))))))) (ring_mul R
        (ring_pow R Z1 2) (ring_mul R X2 Z2))) (ring_mul R (ring_add R
        (ring_mul R (ring_pow R a1 3) (ring_mul R a3 a6)) (ring_add R (ring_neg
        R (ring_mul R (ring_pow R a1 2) (ring_mul R (ring_pow R a3 2) a4)))
        (ring_add R (ring_mul R (ring_pow R a1 2) (ring_mul R a4 a6)) (ring_add
        R (ring_mul R a1 (ring_mul R a2 (ring_pow R a3 3))) (ring_add R
        (ring_mul R (ring_of_int R (&4)) (ring_mul R a1 (ring_mul R a2
        (ring_mul R a3 a6)))) (ring_add R (ring_mul R (ring_of_int R (-- &2))
        (ring_mul R a1 (ring_mul R a3 (ring_pow R a4 2)))) (ring_add R
        (ring_mul R a2 (ring_mul R (ring_pow R a3 2) a4)) (ring_add R (ring_mul
        R (ring_of_int R (&4)) (ring_mul R a2 (ring_mul R a4 a6))) (ring_add R
        (ring_neg R (ring_pow R a3 4)) (ring_add R (ring_mul R (ring_of_int R
        (-- &6)) (ring_mul R (ring_pow R a3 2) a6)) (ring_add R (ring_neg R
        (ring_pow R a4 3)) (ring_mul R (ring_of_int R (-- &9)) (ring_pow R a6
        2))))))))))))) (ring_mul R (ring_pow R Z1 2) (ring_pow R Z2
        2))))))))))))))))))),
        ring_add R (ring_mul R (ring_mul R (ring_of_int R (&3)) a1) (ring_mul R
        (ring_pow R X1 2) (ring_pow R X2 2))) (ring_add R (ring_mul R
        (ring_of_int R (&3)) (ring_mul R (ring_pow R X1 2) (ring_mul R X2 Y2)))
        (ring_add R (ring_mul R (ring_add R (ring_pow R a1 3) (ring_mul R
        (ring_of_int R (&2)) (ring_mul R a1 a2))) (ring_mul R (ring_pow R X1 2)
        (ring_mul R X2 Z2))) (ring_add R (ring_mul R (ring_add R (ring_pow R a1
        2) a2) (ring_mul R (ring_pow R X1 2) (ring_mul R Y2 Z2))) (ring_add R
        (ring_mul R (ring_add R (ring_mul R (ring_pow R a1 2) a3) (ring_mul R
        a1 a4)) (ring_mul R (ring_pow R X1 2) (ring_pow R Z2 2))) (ring_add R
        (ring_mul R (ring_of_int R (&3)) (ring_mul R X1 (ring_mul R Y1
        (ring_pow R X2 2)))) (ring_add R (ring_mul R (ring_add R (ring_mul R
        (ring_of_int R (&2)) (ring_pow R a1 2)) (ring_mul R (ring_of_int R
        (&2)) a2)) (ring_mul R X1 (ring_mul R Y1 (ring_mul R X2 Z2))))
        (ring_add R (ring_mul R (ring_mul R (ring_of_int R (&2)) a1) (ring_mul
        R X1 (ring_mul R Y1 (ring_mul R Y2 Z2)))) (ring_add R (ring_mul R
        (ring_add R (ring_mul R (ring_of_int R (&2)) (ring_mul R a1 a3)) a4)
        (ring_mul R X1 (ring_mul R Y1 (ring_pow R Z2 2)))) (ring_add R
        (ring_mul R (ring_add R (ring_mul R a1 a2) (ring_mul R (ring_of_int R
        (&3)) a3)) (ring_mul R X1 (ring_mul R Z1 (ring_pow R X2 2)))) (ring_add
        R (ring_mul R (ring_mul R (ring_of_int R (&2)) a2) (ring_mul R X1
        (ring_mul R Z1 (ring_mul R X2 Y2)))) (ring_add R (ring_mul R (ring_add
        R (ring_mul R (ring_of_int R (&2)) (ring_mul R (ring_pow R a1 2) a3))
        (ring_add R (ring_mul R (ring_of_int R (&2)) (ring_mul R a1 a4))
        (ring_mul R (ring_of_int R (&2)) (ring_mul R a2 a3)))) (ring_mul R X1
        (ring_mul R Z1 (ring_mul R X2 Z2)))) (ring_add R (ring_mul R (ring_add
        R (ring_mul R (ring_of_int R (&2)) (ring_mul R a1 a3)) (ring_mul R
        (ring_of_int R (&2)) a4)) (ring_mul R X1 (ring_mul R Z1 (ring_mul R Y2
        Z2)))) (ring_add R (ring_mul R (ring_add R (ring_mul R (ring_of_int R
        (&2)) (ring_mul R a1 (ring_pow R a3 2))) (ring_add R (ring_mul R
        (ring_of_int R (&3)) (ring_mul R a1 a6)) (ring_mul R a3 a4))) (ring_mul
        R X1 (ring_mul R Z1 (ring_pow R Z2 2)))) (ring_add R (ring_mul R a1
        (ring_mul R (ring_pow R Y1 2) (ring_mul R X2 Z2))) (ring_add R
        (ring_mul R (ring_pow R Y1 2) (ring_mul R Y2 Z2)) (ring_add R (ring_mul
        R a3 (ring_mul R (ring_pow R Y1 2) (ring_pow R Z2 2))) (ring_add R
        (ring_mul R a2 (ring_mul R Y1 (ring_mul R Z1 (ring_pow R X2 2))))
        (ring_add R (ring_mul R (ring_add R (ring_mul R (ring_of_int R (&2))
        (ring_mul R a1 a3)) (ring_mul R (ring_of_int R (&2)) a4)) (ring_mul R
        Y1 (ring_mul R Z1 (ring_mul R X2 Z2)))) (ring_add R (ring_mul R Y1
        (ring_mul R Z1 (ring_pow R Y2 2))) (ring_add R (ring_mul R (ring_mul R
        (ring_of_int R (&2)) a3) (ring_mul R Y1 (ring_mul R Z1 (ring_mul R Y2
        Z2)))) (ring_add R (ring_mul R (ring_add R (ring_mul R (ring_of_int R
        (&2)) (ring_pow R a3 2)) (ring_mul R (ring_of_int R (&3)) a6))
        (ring_mul R Y1 (ring_mul R Z1 (ring_pow R Z2 2)))) (ring_add R
        (ring_mul R (ring_mul R a2 a3) (ring_mul R (ring_pow R Z1 2) (ring_pow
        R X2 2))) (ring_add R (ring_mul R a4 (ring_mul R (ring_pow R Z1 2)
        (ring_mul R X2 Y2))) (ring_add R (ring_mul R (ring_add R (ring_mul R a1
        (ring_pow R a3 2)) (ring_mul R (ring_of_int R (&2)) (ring_mul R a3
        a4))) (ring_mul R (ring_pow R Z1 2) (ring_mul R X2 Z2))) (ring_add R
        (ring_mul R (ring_add R (ring_pow R a3 2) (ring_mul R (ring_of_int R
        (&3)) a6)) (ring_mul R (ring_pow R Z1 2) (ring_mul R Y2 Z2))) (ring_mul
        R (ring_add R (ring_pow R a3 3) (ring_mul R (ring_of_int R (&3))
        (ring_mul R a3 a6))) (ring_mul R (ring_pow R Z1 2) (ring_pow R Z2
        2)))))))))))))))))))))))))))))`;;

(* Projective coordinates of a point: (x,y,1) for SOME(x,y), (0,1,0) for O. *)

let ec_proj = define
 `ec_proj (R:A ring) NONE = (ring_0 R,ring_1 R,ring_0 R) /\
  ec_proj R (SOME(x,y)) = (x,y,ring_1 R)`;;

(* ------------------------------------------------------------------------- *)
(* Bidegree, base change and the minors.                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Bidegree (2,2): scaling P by l and Q by m scales both laws by (l m)^2.    *)
(* ------------------------------------------------------------------------- *)

let EC_PADD_HOMOGENEOUS = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 l m X3 Y3 Z3.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R /\
        l IN ring_carrier R /\ m IN ring_carrier R /\
        ec_padd (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3)
        ==> ec_padd (R,a1,a2,a3,a4,a6)
             (ring_mul R l X1,ring_mul R l Y1,ring_mul R l Z1)
             (ring_mul R m X2,ring_mul R m Y2,ring_mul R m Z2) =
            (ring_mul R (ring_pow R (ring_mul R l m) 2) X3,
             ring_mul R (ring_pow R (ring_mul R l m) 2) Y3,
             ring_mul R (ring_pow R (ring_mul R l m) 2) Z3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_padd; ec_ppolar; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let EC_PADD3_HOMOGENEOUS = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 l m X3 Y3 Z3.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R /\
        l IN ring_carrier R /\ m IN ring_carrier R /\
        ec_padd3 (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3)
        ==> ec_padd3 (R,a1,a2,a3,a4,a6)
             (ring_mul R l X1,ring_mul R l Y1,ring_mul R l Z1)
             (ring_mul R m X2,ring_mul R m Y2,ring_mul R m Z2) =
            (ring_mul R (ring_pow R (ring_mul R l m) 2) X3,
             ring_mul R (ring_pow R (ring_mul R l m) 2) Y3,
             ring_mul R (ring_pow R (ring_mul R l m) 2) Z3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_padd3; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Base change along a ring homomorphism h. PLA_HOM_TAC hth proves a goal    *)
(* e' = h e, where hth is |- ring_homomorphism(R,S) h, e is a ring           *)
(* expression in R and e' is e with h applied to its atoms (ring_of_int      *)
(* constants included); the atoms must be in ring_carrier R by assumption.   *)
(* ------------------------------------------------------------------------- *)

let PLA_HOM_TAC (hth:thm) : tactic =
  let ith = MATCH_MP RING_HOMOMORPHISM_RING_OF_INT hth in
  fun (asl,w as g) ->
    let th = RING_HOMOMORPHISM_IMAGE_RULE hth (rand(rand w)) in
    (MP_TAC(itlist DISCH (hyp th) th) THEN
     REPEAT(ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INT]; ALL_TAC]) THEN
     DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ith]) g;;

let EC_PADD_HOMOMORPHISM = prove
 (`!(R:A ring) (S:B ring) h a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3.
        ring_homomorphism(R,S) h /\
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R /\
        ec_padd (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3)
        ==> ec_padd (S,h a1,h a2,h a3,h a4,h a6) (h X1,h Y1,h Z1)
                    (h X2,h Y2,h Z2) =
            (h X3,h Y3,h Z3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_padd; ec_ppolar; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom")
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  REPEAT CONJ_TAC THEN USE_THEN "hom" PLA_HOM_TAC);;

let EC_PADD3_HOMOMORPHISM = prove
 (`!(R:A ring) (S:B ring) h a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3.
        ring_homomorphism(R,S) h /\
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R /\
        ec_padd3 (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3)
        ==> ec_padd3 (S,h a1,h a2,h a3,h a4,h a6) (h X1,h Y1,h Z1)
                     (h X2,h Y2,h Z2) =
            (h X3,h Y3,h Z3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_padd3; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom")
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  REPEAT CONJ_TAC THEN USE_THEN "hom" PLA_HOM_TAC);;

(* ------------------------------------------------------------------------- *)
(* The 2x2 minors of (ec_padd; ec_padd3) vanish on the curve: each minor is  *)
(* in the ideal of F(P) and F(Q), and RING_TAC finds the cofactors itself    *)
(* (about 1.6s per minor).                                                   *)
(* ------------------------------------------------------------------------- *)

let EC_PADD_MINORS = prove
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
        ==> ring_mul R X3 Y4 = ring_mul R X4 Y3 /\
            ring_mul R X3 Z4 = ring_mul R X4 Z3 /\
            ring_mul R Y3 Z4 = ring_mul R Y4 Z3`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_padd; ec_ppolar; ec_padd3; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The chord law over a field.                                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The law at O and on the diagonal: ring identities.                        *)
(* ------------------------------------------------------------------------- *)

let PLB_PADD_DIAG = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 x0 y0 z0.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        x0 IN ring_carrier R /\ y0 IN ring_carrier R /\ z0 IN ring_carrier R
        ==> ec_padd (R,a1,a2,a3,a4,a6) (x0,y0,z0) (x0,y0,z0) =
            (ring_0 R,ring_0 R,ring_0 R)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_padd; ec_ppolar; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let PLB_PADD_NONE_LEFT = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 x y.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        x IN ring_carrier R /\ y IN ring_carrier R
        ==> ec_padd (R,a1,a2,a3,a4,a6) (ring_0 R,ring_1 R,ring_0 R)
                    (x,y,ring_1 R) =
            (ring_neg R x,ring_neg R y,ring_neg R (ring_1 R))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_padd; ec_ppolar; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let PLB_PADD_NONE_RIGHT = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 x y.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        x IN ring_carrier R /\ y IN ring_carrier R
        ==> ec_padd (R,a1,a2,a3,a4,a6) (x,y,ring_1 R)
                    (ring_0 R,ring_1 R,ring_0 R) =
            (x,y,ring_1 R)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_padd; ec_ppolar; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Affine points: the chord and tangent case through the slope               *)
(* parametrization of EC_ADD_PARAM, and the case Q = -P.                     *)
(* ------------------------------------------------------------------------- *)

let PLB_PADD_CHORD = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 x1 y1 x2 y2 l.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        x1 IN ring_carrier R /\ y1 IN ring_carrier R /\ x2 IN ring_carrier R /\
        l IN ring_carrier R /\
        a6 = ring_sub R
              (ring_add R (ring_pow R y1 2)
                (ring_add R (ring_mul R a1 (ring_mul R x1 y1))
                            (ring_mul R a3 y1)))
              (ring_add R (ring_pow R x1 3)
                (ring_add R (ring_mul R a2 (ring_pow R x1 2))
                            (ring_mul R a4 x1))) /\
        a4 = ring_sub R
              (ring_add R (ring_mul R l (ring_add R y1 y2))
                (ring_add R
                  (ring_mul R a1 (ring_add R y1 (ring_mul R l x2)))
                  (ring_mul R a3 l)))
              (ring_add R
                (ring_add R (ring_pow R x1 2)
                  (ring_add R (ring_mul R x1 x2) (ring_pow R x2 2)))
                (ring_mul R a2 (ring_add R x1 x2))) /\
        y2 = ring_add R y1 (ring_mul R l (ring_sub R x2 x1))
        ==> ec_padd (R,a1,a2,a3,a4,a6) (x1,y1,ring_1 R) (x2,y2,ring_1 R) =
            (ring_mul R (ring_pow R (ring_sub R x2 x1) 3)
               (ring_sub R (ring_add R (ring_pow R l 2) (ring_mul R a1 l))
                           (ring_add R a2 (ring_add R x1 x2))),
             ring_mul R (ring_pow R (ring_sub R x2 x1) 3)
               (ring_sub R
                 (ring_neg R
                   (ring_add R
                     (ring_mul R (ring_add R l a1)
                       (ring_sub R
                         (ring_add R (ring_pow R l 2) (ring_mul R a1 l))
                         (ring_add R a2 (ring_add R x1 x2))))
                     (ring_sub R y1 (ring_mul R l x1))))
                 a3),
             ring_pow R (ring_sub R x2 x1) 3)`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REWRITE_TAC[ec_padd; ec_ppolar; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let PLB_PADD_OPP = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 x1 y1 y2.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        x1 IN ring_carrier R /\ y1 IN ring_carrier R /\ y2 IN ring_carrier R /\
        ring_add R (ring_pow R y1 2)
          (ring_add R (ring_mul R a1 (ring_mul R x1 y1)) (ring_mul R a3 y1)) =
        ring_add R (ring_pow R x1 3)
          (ring_add R (ring_mul R a2 (ring_pow R x1 2))
                      (ring_add R (ring_mul R a4 x1) a6)) /\
        ring_add R y1 (ring_add R y2 (ring_add R (ring_mul R a1 x1) a3)) =
        ring_0 R
        ==> ec_padd (R,a1,a2,a3,a4,a6) (x1,y1,ring_1 R) (x1,y2,ring_1 R) =
            (ring_0 R,ring_pow R (ring_sub R y1 y2) 3,ring_0 R)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `a6 = ring_sub (R:A ring)
          (ring_add R (ring_pow R y1 2)
            (ring_add R (ring_mul R a1 (ring_mul R x1 y1))
                        (ring_mul R a3 y1)))
          (ring_add R (ring_pow R x1 3)
            (ring_add R (ring_mul R a2 (ring_pow R x1 2))
                        (ring_mul R a4 x1))) /\
    y2 = ring_neg R (ring_add R y1 (ring_add R (ring_mul R a1 x1) a3))`
  MP_TAC THENL [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[ec_padd; ec_ppolar; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let PLB_AFFINE_OPP = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 x1 y1 x2 y2.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) = NONE
        ==> ec_padd (f,a1,a2,a3,a4,a6) (x1,y1,ring_1 f) (x2,y2,ring_1 f) =
            (ring_0 f,ring_pow f (ring_sub f y1 y2) 3,ring_0 f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EC_ADD_EQ_NONE; ec_curve] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> concl th = `x1:A = x2`)) THEN
  MATCH_MP_TAC PLB_PADD_OPP THEN ASM_REWRITE_TAC[]);;

let PLB_AFFINE_CHORD = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 x1 y1 x2 y2 x3 y3.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3)
        ==> x3 IN ring_carrier f /\ y3 IN ring_carrier f /\
            ec_padd (f,a1,a2,a3,a4,a6) (x1,y1,ring_1 f) (x2,y2,ring_1 f) =
            (ring_mul f (ring_pow f (ring_sub f x2 x1) 3) x3,
             ring_mul f (ring_pow f (ring_sub f x2 x1) 3) y3,
             ring_pow f (ring_sub f x2 x1) 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
    x2 IN ring_carrier f /\ y2 IN ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_PARAM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[GSYM EC_ADD_EQ_NONE]) THEN
    ASM_REWRITE_TAC[option_DISTINCT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC MP_TAC))) THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  MATCH_MP_TAC PLB_PADD_CHORD THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The case analyses for points on the curve.                                *)
(* ------------------------------------------------------------------------- *)

let PLB_PADD_SUM_CURVE = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 P Q X3 Y3 Z3.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) P /\ ec_curve(f,a1,a2,a3,a4,a6) Q /\
        ec_padd (f,a1,a2,a3,a4,a6) (ec_proj f P) (ec_proj f Q) = (X3,Y3,Z3) /\
        ~(X3 = ring_0 f /\ Y3 = ring_0 f /\ Z3 = ring_0 f)
        ==> ec_add(f,a1,a2,a3,a4,a6) P Q =
            (if Z3 = ring_0 f then NONE
             else SOME(ring_div f X3 Z3,ring_div f Y3 Z3))`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; FORALL_AND_THM] THEN
  REWRITE_TAC[ec_proj; CONJUNCT1 ec_curve; CONJUNCT1 ec_add;
              CONJUNCT1(CONJUNCT2 ec_add)] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`X3:A`; `Y3:A`; `Z3:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ring_0 f:A`; `ring_1 f:A`; `ring_0 f:A`]
      PLB_PADD_DIAG) THEN
    ASM_REWRITE_TAC[RING_0; RING_1] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `X3:A`; `Y3:A`; `Z3:A`] THEN
    REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`] PLB_PADD_NONE_LEFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0; RING_1; FIELD_NONTRIVIAL] THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    CONJ_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
    ASM_SIMP_TAC[RING_NEG; RING_1; RING_NEG_EQ_0; FIELD_NONTRIVIAL;
                 RING_MUL_RNEG; RING_MUL_RID];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `X3:A`; `Y3:A`; `Z3:A`] THEN
    REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`] PLB_PADD_NONE_RIGHT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_DIV_1];
    MAP_EVERY X_GEN_TAC
     [`x1:A`; `y1:A`; `x2:A`; `y2:A`; `X3:A`; `Y3:A`; `Z3:A`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    MP_TAC(ISPEC `ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2:A,y2))`
      (cases "option")) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x3:A` (X_CHOOSE_THEN `y3:A` ASSUME_TAC))) THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x1:A`; `y1:A`; `x2:A`; `y2:A`] PLB_AFFINE_OPP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[PAIR_EQ] THEN
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
      REWRITE_TAC[];
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`]
        PLB_AFFINE_CHORD) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      REWRITE_TAC[PAIR_EQ] THEN
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
      SUBGOAL_THEN `ring_sub f x2 x1 IN ring_carrier (f:A ring)`
      ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN ASM_SIMP_TAC[RING_SUB];
        ALL_TAC] THEN
      ASM_CASES_TAC `ring_pow f (ring_sub f x2 x1) 3 = ring_0 (f:A ring)` THEN
      ASM_REWRITE_TAC[] THENL
       [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
        ASM_SIMP_TAC[RING_MUL_LZERO];
        REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONJ_TAC THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
        ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
        MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW]]]]);;

let PLB_PADD_EQ_ZERO_CURVE = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 P Q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) P /\ ec_curve(f,a1,a2,a3,a4,a6) Q
        ==> (ec_padd (f,a1,a2,a3,a4,a6) (ec_proj f P) (ec_proj f Q) =
             (ring_0 f,ring_0 f,ring_0 f) <=>
             P = Q)`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; FORALL_AND_THM] THEN
  REWRITE_TAC[ec_proj; CONJUNCT1 ec_curve; option_DISTINCT; option_INJ;
              PAIR_EQ] THEN
  REPEAT CONJ_TAC THENL
   [STRIP_TAC THEN MATCH_MP_TAC PLB_PADD_DIAG THEN
    ASM_REWRITE_TAC[RING_0; RING_1];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[ec_curve] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[PLB_PADD_NONE_LEFT; PAIR_EQ; RING_NEG_EQ_0; RING_1;
                 FIELD_NONTRIVIAL];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[ec_curve] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[PLB_PADD_NONE_RIGHT; PAIR_EQ; FIELD_NONTRIVIAL];
    MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
      x2 IN ring_carrier f /\ y2 IN ring_carrier (f:A ring)`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EQ_TAC THENL
     [ALL_TAC;
      DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
      MATCH_MP_TAC PLB_PADD_DIAG THEN ASM_REWRITE_TAC[RING_1]] THEN
    MP_TAC(ISPEC `ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2:A,y2))`
      (cases "option")) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x3:A` (X_CHOOSE_THEN `y3:A` ASSUME_TAC))) THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x1:A`; `y1:A`; `x2:A`; `y2:A`] PLB_AFFINE_OPP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[PAIR_EQ] THEN
      UNDISCH_TAC
       `ec_add(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2:A,y2)) = NONE` THEN
      REWRITE_TAC[EC_ADD_EQ_NONE] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_SUB; RING_SUB_EQ_0; ARITH_EQ];
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`; `y3:A`]
        PLB_AFFINE_CHORD) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      REWRITE_TAC[PAIR_EQ] THEN
      DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_SUB; RING_SUB_EQ_0; ARITH_EQ] THEN
      DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x1:A`; `y1:A`; `y2:A`] EC_CURVE_SAME_X) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x1:A`; `y1:A`; `x1:A`; `y2:A`] EC_ADD_EQ_NONE) THEN
      ASM_REWRITE_TAC[option_DISTINCT]]]);;

(* ------------------------------------------------------------------------- *)
(* The targets.                                                              *)
(* ------------------------------------------------------------------------- *)

let EC_PADD_SUM = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 P Q X3 Y3 Z3.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        P IN ec_points(f,a1,a2,a3,a4,a6) /\ Q IN ec_points(f,a1,a2,a3,a4,a6) /\
        ec_padd (f,a1,a2,a3,a4,a6) (ec_proj f P) (ec_proj f Q) = (X3,Y3,Z3) /\
        ~(X3 = ring_0 f /\ Y3 = ring_0 f /\ Z3 = ring_0 f)
        ==> ec_add(f,a1,a2,a3,a4,a6) P Q =
            (if Z3 = ring_0 f then NONE
             else SOME(ring_div f X3 Z3,ring_div f Y3 Z3))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PLB_PADD_SUM_CURVE THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
  ONCE_REWRITE_TAC[GSYM IN] THEN ASM_REWRITE_TAC[]);;

let EC_PADD_EQ_ZERO = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 P Q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        P IN ec_points(f,a1,a2,a3,a4,a6) /\ Q IN ec_points(f,a1,a2,a3,a4,a6)
        ==> (ec_padd (f,a1,a2,a3,a4,a6) (ec_proj f P) (ec_proj f Q) =
             (ring_0 f,ring_0 f,ring_0 f) <=>
             P = Q)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PLB_PADD_EQ_ZERO_CURVE THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
  ONCE_REWRITE_TAC[GSYM IN] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The third law over a field.                                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The third law on the diagonal: the doubling formula.                      *)
(* ------------------------------------------------------------------------- *)

let PLC_PADD3_DIAG_POLY = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 x y u v w X3 Y3 Z3.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        x IN ring_carrier R /\ y IN ring_carrier R /\
        u = ring_add R (ring_mul R (ring_of_num R 2) y)
                       (ring_add R (ring_mul R a1 x) a3) /\
        v = ring_sub R (ring_mul R a1 y)
             (ring_add R (ring_mul R (ring_of_num R 3) (ring_pow R x 2))
               (ring_add R (ring_mul R (ring_of_num R 2) (ring_mul R a2 x))
                           a4)) /\
        w = ring_sub R
             (ring_add R (ring_pow R y 2)
               (ring_add R (ring_mul R a1 (ring_mul R x y))
                           (ring_mul R a3 y)))
             (ring_add R (ring_pow R x 3)
               (ring_add R (ring_mul R a2 (ring_pow R x 2))
                           (ring_add R (ring_mul R a4 x) a6))) /\
        ec_padd3 (R,a1,a2,a3,a4,a6) (x,y,ring_1 R) (x,y,ring_1 R) =
        (X3,Y3,Z3)
        ==> X3 = ring_mul R u
                  (ring_add R
                    (ring_sub R
                      (ring_sub R (ring_pow R v 2)
                                  (ring_mul R a1 (ring_mul R u v)))
                      (ring_mul R (ring_add R a2
                                     (ring_mul R (ring_of_num R 2) x))
                                  (ring_pow R u 2)))
                    (ring_mul R
                      (ring_add R
                        (ring_add R (ring_pow R a1 2)
                                    (ring_mul R (ring_of_num R 4) a2))
                        (ring_mul R (ring_of_num R 9) x))
                      w)) /\
            Y3 = ring_add R
                  (ring_sub R
                    (ring_mul R (ring_sub R v (ring_mul R a1 u))
                      (ring_sub R
                        (ring_sub R (ring_pow R v 2)
                                    (ring_mul R a1 (ring_mul R u v)))
                        (ring_mul R (ring_add R a2
                                       (ring_mul R (ring_of_num R 2) x))
                                    (ring_pow R u 2))))
                    (ring_mul R (ring_pow R u 2)
                      (ring_add R (ring_mul R (ring_add R y a3) u)
                                  (ring_mul R x v))))
                  (ring_mul R
                    (ring_sub R
                      (ring_add R
                        (ring_mul R (ring_of_num R 9)
                                    (ring_add R (ring_pow R y 2) a6))
                        (ring_mul R (ring_of_num R 6)
                          (ring_add R
                            (ring_mul R (ring_of_num R 2) (ring_mul R a3 y))
                            (ring_pow R a3 2))))
                      (ring_add R
                        (ring_mul R (ring_of_num R 3)
                          (ring_mul R x
                            (ring_add R
                              (ring_mul R (ring_of_num R 9) (ring_pow R x 2))
                              (ring_add R
                                (ring_mul R (ring_of_num R 3)
                                  (ring_mul R
                                    (ring_add R (ring_pow R a1 2)
                                      (ring_mul R (ring_of_num R 3) a2))
                                    x))
                                a4))))
                        (ring_mul R
                          (ring_add R (ring_pow R a1 2)
                                      (ring_mul R (ring_of_num R 4) a2))
                          (ring_add R
                            (ring_mul R
                              (ring_add R (ring_pow R a1 2)
                                          (ring_mul R (ring_of_num R 2) a2))
                              x)
                            (ring_add R (ring_mul R a1 (ring_add R y a3))
                                        a4)))))
                    w) /\
            Z3 = ring_mul R u
                  (ring_sub R (ring_pow R u 2)
                              (ring_mul R (ring_of_num R 3) w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_padd3; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl))) THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let PLC_PADD3_DIAG_EQ = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 x y u v X3 Y3 Z3.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        x IN ring_carrier R /\ y IN ring_carrier R /\
        ring_add R (ring_pow R y 2)
          (ring_add R (ring_mul R a1 (ring_mul R x y)) (ring_mul R a3 y)) =
        ring_add R (ring_pow R x 3)
          (ring_add R (ring_mul R a2 (ring_pow R x 2))
                      (ring_add R (ring_mul R a4 x) a6)) /\
        ring_add R (ring_mul R (ring_of_num R 2) y)
                   (ring_add R (ring_mul R a1 x) a3) = u /\
        ring_sub R (ring_mul R a1 y)
         (ring_add R (ring_mul R (ring_of_num R 3) (ring_pow R x 2))
           (ring_add R (ring_mul R (ring_of_num R 2) (ring_mul R a2 x))
                       a4)) = v /\
        ec_padd3 (R,a1,a2,a3,a4,a6) (x,y,ring_1 R) (x,y,ring_1 R) =
        (X3,Y3,Z3)
        ==> X3 = ring_mul R u
                  (ring_sub R
                    (ring_sub R (ring_pow R v 2)
                                (ring_mul R a1 (ring_mul R u v)))
                    (ring_mul R
                      (ring_add R a2 (ring_mul R (ring_of_num R 2) x))
                      (ring_pow R u 2))) /\
            Y3 = ring_sub R
                  (ring_mul R (ring_sub R v (ring_mul R a1 u))
                    (ring_sub R
                      (ring_sub R (ring_pow R v 2)
                                  (ring_mul R a1 (ring_mul R u v)))
                      (ring_mul R
                        (ring_add R a2 (ring_mul R (ring_of_num R 2) x))
                        (ring_pow R u 2))))
                  (ring_mul R (ring_pow R u 2)
                    (ring_add R (ring_mul R (ring_add R y a3) u)
                                (ring_mul R x v))) /\
            Z3 = ring_pow R u 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `u:A`; `v:A`; `ring_0 R:A`;
                 `X3:A`; `Y3:A`; `Z3:A`] PLC_PADD3_DIAG_POLY) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
                       check (is_var o rhs o concl))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let PLC_YN_ZERO = prove
 (`!(R:A ring) a1 a2 a3 x y v.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        x IN ring_carrier R /\ y IN ring_carrier R /\ v IN ring_carrier R
        ==> ring_sub R
             (ring_mul R (ring_sub R v (ring_mul R a1 (ring_0 R)))
               (ring_sub R
                 (ring_sub R (ring_pow R v 2)
                             (ring_mul R a1 (ring_mul R (ring_0 R) v)))
                 (ring_mul R
                   (ring_add R a2 (ring_mul R (ring_of_num R 2) x))
                   (ring_pow R (ring_0 R) 2))))
             (ring_mul R (ring_pow R (ring_0 R) 2)
               (ring_add R (ring_mul R (ring_add R y a3) (ring_0 R))
                           (ring_mul R x v))) =
            ring_pow R v 3`,
  RING_TAC);;

let PLC_DBL_ZERO = prove
 (`!(R:A ring) a1 a2 a3 a4 x y u v.
        integral_domain R /\
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ x IN ring_carrier R /\ y IN ring_carrier R /\
        u IN ring_carrier R /\
        ring_sub R (ring_mul R a1 y)
         (ring_add R (ring_mul R (ring_of_num R 3) (ring_pow R x 2))
           (ring_add R (ring_mul R (ring_of_num R 2) (ring_mul R a2 x))
                       a4)) = v /\
        ring_pow R u 3 = ring_0 R /\
        ring_sub R
         (ring_mul R (ring_sub R v (ring_mul R a1 u))
           (ring_sub R
             (ring_sub R (ring_pow R v 2) (ring_mul R a1 (ring_mul R u v)))
             (ring_mul R (ring_add R a2 (ring_mul R (ring_of_num R 2) x))
                         (ring_pow R u 2))))
         (ring_mul R (ring_pow R u 2)
           (ring_add R (ring_mul R (ring_add R y a3) u) (ring_mul R x v))) =
        ring_0 R
        ==> u = ring_0 R /\
            ring_mul R a1 y =
            ring_add R (ring_mul R (ring_of_num R 3) (ring_pow R x 2))
              (ring_add R (ring_mul R (ring_of_num R 2) (ring_mul R a2 x))
                          a4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 9 DISCH_TAC THEN
  SUBGOAL_THEN `(v:A) IN ring_carrier R` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `u = ring_0 (R:A ring)` SUBST_ALL_TAC THENL
     [MP_TAC th THEN ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; ARITH_EQ];
      ALL_TAC]) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `x:A`; `y:A`; `v:A`]
         PLC_YN_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; ARITH_EQ] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
  MATCH_MP_TAC RING_SUB_EQ_0 THEN CONJ_TAC THEN RING_CARRIER_TAC);;

let PLC_DBL_SLOPE = prove
 (`!(f:A ring) a1 a2 a3 x y l u v.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\ l IN ring_carrier f /\
        u IN ring_carrier f /\ v IN ring_carrier f /\
        ~(u = ring_0 f) /\ ring_mul f l u = ring_neg f v
        ==> ring_div f
             (ring_mul f u
               (ring_sub f
                 (ring_sub f (ring_pow f v 2)
                             (ring_mul f a1 (ring_mul f u v)))
                 (ring_mul f
                   (ring_add f a2 (ring_mul f (ring_of_num f 2) x))
                   (ring_pow f u 2))))
             (ring_pow f u 3) =
            ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                       (ring_add f a2 (ring_add f x x)) /\
            ring_div f
             (ring_sub f
               (ring_mul f (ring_sub f v (ring_mul f a1 u))
                 (ring_sub f
                   (ring_sub f (ring_pow f v 2)
                               (ring_mul f a1 (ring_mul f u v)))
                   (ring_mul f
                     (ring_add f a2 (ring_mul f (ring_of_num f 2) x))
                     (ring_pow f u 2))))
               (ring_mul f (ring_pow f u 2)
                 (ring_add f (ring_mul f (ring_add f y a3) u)
                             (ring_mul f x v))))
             (ring_pow f u 3) =
            ring_sub f
             (ring_neg f
               (ring_add f
                 (ring_mul f (ring_add f l a1)
                   (ring_sub f
                     (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                     (ring_add f a2 (ring_add f x x))))
                 (ring_sub f y (ring_mul f l x))))
             a3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_pow f u 3 = ring_0 (f:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 ARITH_EQ];
    ALL_TAC] THEN
  CONJ_TAC THEN
  W(fun (asl,w) ->
    MP_TAC(ISPECL [`f:A ring`; lhand(lhand w); rand(lhand w); rand w]
           FIELD_DIV_EQ_RMUL)) THEN
  ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC]) THEN
  DISCH_THEN SUBST1_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Values at O, carriers, coordinates of points, proportional triples.       *)
(* ------------------------------------------------------------------------- *)

let PLC_PADD3_O = prove
 (`!(R:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R
        ==> ec_padd3 (R,a1,a2,a3,a4,a6) (ring_0 R,ring_1 R,ring_0 R)
                     (ring_0 R,ring_1 R,ring_0 R) =
            (ring_0 R,ring_1 R,ring_0 R)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_padd3; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let PLC_PADD_CARRIER = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R /\
        ec_padd (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3)
        ==> X3 IN ring_carrier R /\ Y3 IN ring_carrier R /\
            Z3 IN ring_carrier R`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_padd; ec_ppolar; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let PLC_PADD3_CARRIER = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        X1 IN ring_carrier R /\ Y1 IN ring_carrier R /\ Z1 IN ring_carrier R /\
        X2 IN ring_carrier R /\ Y2 IN ring_carrier R /\ Z2 IN ring_carrier R /\
        ec_padd3 (R,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3)
        ==> X3 IN ring_carrier R /\ Y3 IN ring_carrier R /\
            Z3 IN ring_carrier R`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_padd3; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl))) THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let PLC_PROJ_CURVE = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 P X0 Y0 Z0.
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
        P IN ec_points(R,a1,a2,a3,a4,a6) /\ ec_proj R P = (X0,Y0,Z0)
        ==> X0 IN ring_carrier R /\ Y0 IN ring_carrier R /\
            Z0 IN ring_carrier R /\
            ring_add R (ring_add R (ring_mul R (ring_pow R Y0 2) Z0)
                           (ring_mul R a1 (ring_mul R X0 (ring_mul R Y0 Z0))))
              (ring_mul R a3 (ring_mul R Y0 (ring_pow R Z0 2))) =
            ring_add R (ring_pow R X0 3)
              (ring_add R (ring_mul R a2 (ring_mul R (ring_pow R X0 2) Z0))
                (ring_add R (ring_mul R a4 (ring_mul R X0 (ring_pow R Z0 2)))
                          (ring_mul R a6 (ring_pow R Z0 3))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 5 DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [IN] THEN
  SPEC_TAC(`P:(A#A)option`,`P:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_points; ec_curve; ec_proj; PAIR_EQ] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
                       check (is_var o rhs o concl))) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN RING_TAC);;

let PLC_TRIPLE = prove
 (`!t:A#B#C. ?x y z. t = (x,y,z)`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN MESON_TAC[]);;

let PLC_PROPORTIONAL = prove
 (`!(f:A ring) X3 Y3 Z3 X4 Y4 Z4.
        field f /\
        X3 IN ring_carrier f /\ Y3 IN ring_carrier f /\ Z3 IN ring_carrier f /\
        X4 IN ring_carrier f /\ Y4 IN ring_carrier f /\ Z4 IN ring_carrier f /\
        ~(X3 = ring_0 f /\ Y3 = ring_0 f /\ Z3 = ring_0 f) /\
        ~(X4 = ring_0 f /\ Y4 = ring_0 f /\ Z4 = ring_0 f) /\
        ring_mul f X3 Y4 = ring_mul f X4 Y3 /\
        ring_mul f X3 Z4 = ring_mul f X4 Z3 /\
        ring_mul f Y3 Z4 = ring_mul f Y4 Z3
        ==> (if Z3 = ring_0 f then NONE
             else SOME(ring_div f X3 Z3,ring_div f Y3 Z3)) =
            (if Z4 = ring_0 f then NONE
             else SOME(ring_div f X4 Z4,ring_div f Y4 Z4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `Z3 = ring_0 (f:A ring)` THEN
  ASM_CASES_TAC `Z4 = ring_0 (f:A ring)` THEN
  ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THENL
   [UNDISCH_TAC `~(X3 = ring_0 f /\ Y3 = ring_0 f /\ Z3 = ring_0 (f:A ring))`;
    UNDISCH_TAC `~(X4 = ring_0 f /\ Y4 = ring_0 f /\ Z4 = ring_0 (f:A ring))`;
    ASM_SIMP_TAC[FIELD_DIV_EQ_DIV]] THEN
  MP_TAC(ISPECL [`f:A ring`; `X3:A`; `Z4:A`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  MP_TAC(ISPECL [`f:A ring`; `Y3:A`; `Z4:A`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  MP_TAC(ISPECL [`f:A ring`; `X4:A`; `Z3:A`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  MP_TAC(ISPECL [`f:A ring`; `Y4:A`; `Z3:A`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL_RZERO; RING_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* The third law gives P + Q where it is nonzero; nonzero on diagonal.       *)
(* ------------------------------------------------------------------------- *)

let PLC_PADD3_SUM_DIAG = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 P X3 Y3 Z3.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        P IN ec_points(f,a1,a2,a3,a4,a6) /\
        ec_padd3 (f,a1,a2,a3,a4,a6) (ec_proj f P) (ec_proj f P) = (X3,Y3,Z3)
        ==> ec_add(f,a1,a2,a3,a4,a6) P P =
            (if Z3 = ring_0 f then NONE
             else SOME(ring_div f X3 Z3,ring_div f Y3 Z3))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 6 DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [IN] THEN
  SPEC_TAC(`P:(A#A)option`,`P:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_proj; ec_points; ec_curve] THEN CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[PLC_PADD3_O; PAIR_EQ; ec_add];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (K ALL_TAC)) THEN DISCH_TAC THEN
  ABBREV_TAC `u = ring_add f (ring_mul f (ring_of_num f 2) y)
                             (ring_add f (ring_mul f a1 x) (a3:A))` THEN
  ABBREV_TAC `v = ring_sub f (ring_mul f a1 y)
                   (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                     (ring_add f (ring_mul f (ring_of_num f 2)
                                             (ring_mul f a2 x)) (a4:A)))` THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier f /\ (v:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "v"] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add f y (ring_add f y (ring_add f (ring_mul f a1 x) a3)) = (u:A)`
  ASSUME_TAC THENL [EXPAND_TAC "u" THEN RING_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `u:A`; `v:A`; `X3:A`; `Y3:A`; `Z3:A`]
         PLC_PADD3_DIAG_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               ARITH_EQ] THEN
  ASM_CASES_TAC `u = ring_0 (f:A ring)` THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[EC_ADD_EQ_NONE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `x:A`; `y:A`] EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[ec_curve] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONV_TAC(BINOP_CONV SYM_CONV) THEN
  MATCH_MP_TAC PLC_DBL_SLOPE THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "v" THEN RING_TAC);;

let EC_PADD3_SUM = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 P Q X3 Y3 Z3.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        P IN ec_points(f,a1,a2,a3,a4,a6) /\ Q IN ec_points(f,a1,a2,a3,a4,a6) /\
        ec_padd3 (f,a1,a2,a3,a4,a6) (ec_proj f P) (ec_proj f Q) = (X3,Y3,Z3) /\
        ~(X3 = ring_0 f /\ Y3 = ring_0 f /\ Z3 = ring_0 f)
        ==> ec_add(f,a1,a2,a3,a4,a6) P Q =
            (if Z3 = ring_0 f then NONE
             else SOME(ring_div f X3 Z3,ring_div f Y3 Z3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `P:(A#A)option = Q` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MATCH_MP_TAC PLC_PADD3_SUM_DIAG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_CHOOSE_THEN `X0:A` (X_CHOOSE_THEN `Y0:A` (X_CHOOSE_TAC `Z0:A`))
   (ISPEC `ec_padd (f,a1,a2,a3,a4,a6) (ec_proj f P)
                   (ec_proj f (Q:(A#A)option))` PLC_TRIPLE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `P:(A#A)option`; `Q:(A#A)option`] EC_PADD_EQ_ZERO) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `P:(A#A)option`; `Q:(A#A)option`; `X0:A`; `Y0:A`; `Z0:A`]
         EC_PADD_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  X_CHOOSE_THEN `X1:A` (X_CHOOSE_THEN `Y1:A` (X_CHOOSE_THEN `Z1:A`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)))
   (ISPEC `ec_proj f (P:(A#A)option)` PLC_TRIPLE) THEN
  X_CHOOSE_THEN `X2:A` (X_CHOOSE_THEN `Y2:A` (X_CHOOSE_THEN `Z2:A`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)))
   (ISPEC `ec_proj f (Q:(A#A)option)` PLC_TRIPLE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `P:(A#A)option`; `X1:A`; `Y1:A`; `Z1:A`] PLC_PROJ_CURVE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `Q:(A#A)option`; `X2:A`; `Y2:A`; `Z2:A`] PLC_PROJ_CURVE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X0:A`; `Y0:A`; `Z0:A`] PLC_PADD_CARRIER) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`] PLC_PADD3_CARRIER) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X0:A`; `Y0:A`; `Z0:A`; `X3:A`; `Y3:A`; `Z3:A`]
         EC_PADD_MINORS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC PLC_PROPORTIONAL THEN ASM_REWRITE_TAC[]);;

let EC_PADD3_DIAG = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 P.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        P IN ec_points(f,a1,a2,a3,a4,a6)
        ==> ~(ec_padd3 (f,a1,a2,a3,a4,a6) (ec_proj f P) (ec_proj f P) =
              (ring_0 f,ring_0 f,ring_0 f))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 7 DISCH_TAC THEN GEN_REWRITE_TAC LAND_CONV [IN] THEN
  SPEC_TAC(`P:(A#A)option`,`P:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_proj; ec_points; ec_curve] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[PLC_PADD3_O; PAIR_EQ; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN DISCH_TAC THEN
  ABBREV_TAC `u = ring_add f (ring_mul f (ring_of_num f 2) y)
                             (ring_add f (ring_mul f a1 x) (a3:A))` THEN
  ABBREV_TAC `v = ring_sub f (ring_mul f a1 y)
                   (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                     (ring_add f (ring_mul f (ring_of_num f 2)
                                             (ring_mul f a2 x)) (a4:A)))` THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `u:A`; `v:A`;
                 `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`]
         PLC_PADD3_DIAG_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `x:A`; `y:A`; `u:A`; `v:A`] PLC_DBL_ZERO) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* Completeness over fields and local rings.                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The residue field of a local ring: units are the elements with nonzero    *)
(* image (the maximal ideal is the set of nonunits).                         *)
(* ------------------------------------------------------------------------- *)

let PLD_LOCAL_RESIDUE = prove
 (`!R:A ring.
        local_ring R
        ==> ?(k:(A->bool)ring) h.
                field k /\ ring_homomorphism(R,k) h /\
                !x. x IN ring_carrier R
                    ==> (ring_unit R x <=> ~(h x = ring_0 k))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `m = {x:A | x IN ring_carrier R /\ ~ring_unit R x}` THEN
  SUBGOAL_THEN `maximal_ideal R (m:A->bool) /\ ring_ideal R m`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[MAXIMAL_IDEAL_NONUNITS] THEN
    REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`quotient_ring R (m:A->bool)`; `ring_coset R (m:A->bool)`] THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING; RING_HOMOMORPHISM_RING_COSET;
               QUOTIENT_RING_0; RING_COSET_EQ_IDEAL] THEN
  EXPAND_TAC "m" THEN SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The projective cubic under ring homomorphisms, and carrier facts for the  *)
(* coordinates of the two laws.                                              *)
(* ------------------------------------------------------------------------- *)

let PLD_PCURVE_HOM = prove
 (`!(R:A ring) (S:B ring) h a1 a2 a3 a4 a6 X Y W.
        ring_homomorphism(R,S) h /\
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
        ==> ring_add S
             (ring_add S (ring_mul S (ring_pow S (h Y) 2) (h W))
               (ring_mul S (h a1) (ring_mul S (h X) (ring_mul S (h Y) (h W)))))
             (ring_mul S (h a3) (ring_mul S (h Y) (ring_pow S (h W) 2))) =
            ring_add S (ring_pow S (h X) 3)
             (ring_add S (ring_mul S (h a2) (ring_mul S (ring_pow S (h X) 2)
                                                         (h W)))
               (ring_add S (ring_mul S (h a4) (ring_mul S (h X)
                                                 (ring_pow S (h W) 2)))
                           (ring_mul S (h a6) (ring_pow S (h W) 3))))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `h:A->B`) THEN
  MATCH_MP_TAC(MESON[] `a:B = a' /\ b = b' ==> a = b ==> a' = b'`) THEN
  CONJ_TAC THEN FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

(* ------------------------------------------------------------------------- *)
(* Nonzero solutions of the cubic over a field: Z <> 0 gives the affine      *)
(* point (X/Z,Y/Z); Z = 0 forces X = 0, the point O and the scale Y.         *)
(* ------------------------------------------------------------------------- *)

let EC_PCURVE_PROJ = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 X0 Y0 Z0.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        X0 IN ring_carrier f /\ Y0 IN ring_carrier f /\ Z0 IN ring_carrier f /\
        ~(X0 = ring_0 f /\ Y0 = ring_0 f /\ Z0 = ring_0 f) /\
        ring_add f (ring_add f (ring_mul f (ring_pow f Y0 2) Z0)
                       (ring_mul f a1 (ring_mul f X0 (ring_mul f Y0 Z0))))
          (ring_mul f a3 (ring_mul f Y0 (ring_pow f Z0 2))) =
        ring_add f (ring_pow f X0 3)
          (ring_add f (ring_mul f a2 (ring_mul f (ring_pow f X0 2) Z0))
            (ring_add f (ring_mul f a4 (ring_mul f X0 (ring_pow f Z0 2)))
                      (ring_mul f a6 (ring_pow f Z0 3))))
        ==> ?P c. P IN ec_points(f,a1,a2,a3,a4,a6) /\
                  c IN ring_carrier f /\ ~(c = ring_0 f) /\
                  ec_proj f P =
                  (ring_div f X0 c,ring_div f Y0 c,ring_div f Z0 c)`,
  MAP_EVERY X_GEN_TAC
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `X:A`; `Y:A`; `Z0:A`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `Z0:A = ring_0 f` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `X:A = ring_0 f` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `X:A`; `3:num`]
        INTEGRAL_DOMAIN_POW_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC;
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    MAP_EVERY EXISTS_TAC [`NONE:(A#A)option`; `Y:A`] THEN
    ASM_SIMP_TAC[ec_proj; PAIR_EQ; ring_div; FIELD_MUL_RINV;
                 RING_MUL_LZERO; RING_INV] THEN
    REWRITE_TAC[IN; ec_points];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`SOME(ring_div f X Z0,ring_div f Y Z0):(A#A)option`; `Z0:A`] THEN
  ASM_SIMP_TAC[ec_proj; PAIR_EQ; ring_div; FIELD_MUL_RINV] THEN
  REWRITE_TAC[IN] THEN
  ASM_SIMP_TAC[EC_POINTS_NONSINGULAR; ec_nonsingular] THEN
  REWRITE_TAC[ec_curve] THEN
  SUBGOAL_THEN
   `ring_mul f (Z0:A) (ring_inv f Z0) = ring_1 f /\
    ring_inv f Z0 IN ring_carrier f`
  MP_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f Z0:A`,`v:A`) THEN REPEAT STRIP_TAC THENL
   [RING_CARRIER_TAC; RING_CARRIER_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let PLD_PCURVE_PROJ_MUL = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 X Y W.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        X IN ring_carrier f /\ Y IN ring_carrier f /\ W IN ring_carrier f /\
        ~(X = ring_0 f /\ Y = ring_0 f /\ W = ring_0 f) /\
        ring_add f (ring_add f (ring_mul f (ring_pow f Y 2) W)
                       (ring_mul f a1 (ring_mul f X (ring_mul f Y W))))
          (ring_mul f a3 (ring_mul f Y (ring_pow f W 2))) =
        ring_add f (ring_pow f X 3)
          (ring_add f (ring_mul f a2 (ring_mul f (ring_pow f X 2) W))
            (ring_add f (ring_mul f a4 (ring_mul f X (ring_pow f W 2)))
                      (ring_mul f a6 (ring_pow f W 3))))
        ==> ?P l. P IN ec_points(f,a1,a2,a3,a4,a6) /\
                  l IN ring_carrier f /\
                  ec_proj f P =
                  (ring_mul f l X,ring_mul f l Y,ring_mul f l W)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    MP_TAC(MATCH_MP EC_PCURVE_PROJ th)) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `P:(A#A)option` THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_inv f (c:A)` THEN ASM_SIMP_TAC[RING_INV] THEN
  REWRITE_TAC[ring_div; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_SIMP_TAC[RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* Completeness over a field: off the diagonal the chord law is nonzero, on  *)
(* it the third law is.                                                      *)
(* ------------------------------------------------------------------------- *)

let EC_PADD_COMPLETE = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 P Q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        P IN ec_points(f,a1,a2,a3,a4,a6) /\ Q IN ec_points(f,a1,a2,a3,a4,a6)
        ==> ~(ec_padd (f,a1,a2,a3,a4,a6) (ec_proj f P) (ec_proj f Q) =
              (ring_0 f,ring_0 f,ring_0 f)) \/
            ~(ec_padd3 (f,a1,a2,a3,a4,a6) (ec_proj f P) (ec_proj f Q) =
              (ring_0 f,ring_0 f,ring_0 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `P:(A#A)option = Q` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `P:(A#A)option`] EC_PADD3_DIAG) THEN
    ASM_REWRITE_TAC[];
    DISJ1_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `P:(A#A)option`; `Q:(A#A)option`] EC_PADD_EQ_ZERO) THEN
    ASM_REWRITE_TAC[]]);;

let PLD_PADD_FIELD = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3 X4 Y4 Z4.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        X1 IN ring_carrier f /\ Y1 IN ring_carrier f /\ Z1 IN ring_carrier f /\
        X2 IN ring_carrier f /\ Y2 IN ring_carrier f /\ Z2 IN ring_carrier f /\
        ~(X1 = ring_0 f /\ Y1 = ring_0 f /\ Z1 = ring_0 f) /\
        ~(X2 = ring_0 f /\ Y2 = ring_0 f /\ Z2 = ring_0 f) /\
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
        ec_padd (f,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X3,Y3,Z3) /\
        ec_padd3 (f,a1,a2,a3,a4,a6) (X1,Y1,Z1) (X2,Y2,Z2) = (X4,Y4,Z4)
        ==> ~(X3 = ring_0 f /\ Y3 = ring_0 f /\ Z3 = ring_0 f) \/
            ~(X4 = ring_0 f /\ Y4 = ring_0 f /\ Z4 = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `l:A`; `m:A`; `X3:A`; `Y3:A`; `Z3:A`]
    EC_PADD_HOMOGENEOUS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `l:A`; `m:A`; `X4:A`; `Y4:A`; `Z4:A`]
    EC_PADD3_HOMOGENEOUS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `P:(A#A)option`; `Q:(A#A)option`] EC_PADD_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  MATCH_MP_TAC(TAUT `(a ==> c) /\ (b ==> d) ==> ~c \/ ~d ==> ~a \/ ~b`) THEN
  CONJ_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Over a local ring with Delta a unit: reduce to the residue field.         *)
(* ------------------------------------------------------------------------- *)

let EC_PADD_LOCAL = prove
 (`!(R:A ring) a1 a2 a3 a4 a6 X1 Y1 Z1 X2 Y2 Z2 X3 Y3 Z3 X4 Y4 Z4.
        local_ring R /\
        a1 IN ring_carrier R /\ a2 IN ring_carrier R /\ a3 IN ring_carrier R /\
        a4 IN ring_carrier R /\ a6 IN ring_carrier R /\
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
        ==> ring_unit R X3 \/ ring_unit R Y3 \/ ring_unit R Z3 \/
            ring_unit R X4 \/ ring_unit R Y4 \/ ring_unit R Z4`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPEC `R:A ring` PLD_LOCAL_RESIDUE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(A->bool)ring` (X_CHOOSE_THEN `h:A->A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "ker"))))) THEN
  MP_TAC(ISPECL [`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`] PLC_PADD_CARRIER) THEN
  MP_TAC(ISPECL [`R:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X4:A`; `Y4:A`; `Z4:A`] PLC_PADD3_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier R ==> (h:A->A->bool) x IN ring_carrier k`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R:A ring`; `k:(A->bool)ring`; `h:A->A->bool`; `x:A`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(k,(h:A->A->bool) a1,h a2,h a3,h a4,h a6) = ring_0 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:A ring`; `k:(A->bool)ring`; `h:A->A->bool`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] EC_DISC_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "ker" (MP_TAC o SPEC `ec_disc(R:A ring,a1,a2,a3,a4,a6)`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((h:A->A->bool) X1 = ring_0 k /\ h Y1 = ring_0 k /\ h Z1 = ring_0 k) /\
    ~((h:A->A->bool) X2 = ring_0 k /\ h Y2 = ring_0 k /\ h Z2 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit R (X1:A) \/ ring_unit R Y1 \/ ring_unit R Z1` THEN
    UNDISCH_TAC `ring_unit R (X2:A) \/ ring_unit R Y2 \/ ring_unit R Z2` THEN
    ASM_SIMP_TAC[] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:A ring`; `k:(A->bool)ring`; `h:A->A->bool`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`] PLD_PCURVE_HOM) THEN
  MP_TAC(ISPECL [`R:A ring`; `k:(A->bool)ring`; `h:A->A->bool`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X2:A`; `Y2:A`; `Z2:A`] PLD_PCURVE_HOM) THEN
  MP_TAC(ISPECL [`R:A ring`; `k:(A->bool)ring`; `h:A->A->bool`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X3:A`; `Y3:A`; `Z3:A`] EC_PADD_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`R:A ring`; `k:(A->bool)ring`; `h:A->A->bool`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X1:A`; `Y1:A`; `Z1:A`; `X2:A`; `Y2:A`; `Z2:A`;
                 `X4:A`; `Y4:A`; `Z4:A`] EC_PADD3_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:(A->bool)ring`; `(h:A->A->bool) a1`; `(h:A->A->bool) a2`;
    `(h:A->A->bool) a3`; `(h:A->A->bool) a4`; `(h:A->A->bool) a6`;
    `(h:A->A->bool) X1`; `(h:A->A->bool) Y1`; `(h:A->A->bool) Z1`;
    `(h:A->A->bool) X2`; `(h:A->A->bool) Y2`; `(h:A->A->bool) Z2`;
    `(h:A->A->bool) X3`; `(h:A->A->bool) Y3`; `(h:A->A->bool) Z3`;
    `(h:A->A->bool) X4`; `(h:A->A->bool) Y4`; `(h:A->A->bool) Z4`]
   PLD_PADD_FIELD) THEN
  ASM_SIMP_TAC[] THEN CONV_TAC TAUT);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecaddlaws_iface;;
type_invention_error := ellport_ecaddlaws_tie;;
