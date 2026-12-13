(* ========================================================================= *)
(* Heights on a Weierstrass curve over a rational function field F(t).      *)
(*                                                                           *)
(* For points of E over a field l containing F[t], whose x-coordinates are  *)
(* rational functions, the degree height d(P) = height(x(P)) satisfies the  *)
(* exact parallelogram law d(P+Q) + d(P-Q) = 2 d(P) + 2 d(Q). The proof is  *)
(* via the quadratic whose roots are x(P+Q) and x(P-Q), the Gauss lemma in  *)
(* ratheight.ml, and the nondegeneracy of the forms involved, which comes   *)
(* from the resultant identity Res(phi_2,psi_2) = Delta^2.                  *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecgroup.ml";;
needs "Elliptic/ratheight.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_echeight_iface = !the_interface;;
let ellport_echeight_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The duplication forms phi_2, psi_2 and the "Kummer" forms W0, W1, W2,     *)
(* homogeneous in (A,B) and in (C,D), over an arbitrary ring.                *)
(* ------------------------------------------------------------------------- *)

let ec_phi2 = define
 `ec_phi2 (r:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x,z) =
        ring_sub r
         (ring_sub r
           (ring_sub r (ring_pow r x 4)
             (ring_mul r (ec_b4(r,a1,a2,a3,a4,a6))
                         (ring_mul r (ring_pow r x 2) (ring_pow r z 2))))
           (ring_mul r (ring_of_num r 2)
             (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6))
                         (ring_mul r x (ring_pow r z 3)))))
         (ring_mul r (ec_b8(r,a1,a2,a3,a4,a6)) (ring_pow r z 4))`;;

let ec_psi2 = define
 `ec_psi2 (r:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x,z) =
        ring_add r
         (ring_add r
           (ring_add r
             (ring_mul r (ring_of_num r 4) (ring_mul r (ring_pow r x 3) z))
             (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6))
                         (ring_mul r (ring_pow r x 2) (ring_pow r z 2))))
           (ring_mul r (ring_of_num r 2)
             (ring_mul r (ec_b4(r,a1,a2,a3,a4,a6))
                         (ring_mul r x (ring_pow r z 3)))))
         (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6)) (ring_pow r z 4))`;;

let ec_kummer0 = define
 `ec_kummer0 (r:A ring) (x1,z1,x2,z2) =
        ring_pow r (ring_sub r (ring_mul r x1 z2) (ring_mul r z1 x2)) 2`;;

let ec_kummer1 = define
 `ec_kummer1 (r:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x1,z1,x2,z2) =
        ring_neg r
         (ring_add r
           (ring_add r
             (ring_add r
               (ring_mul r (ring_of_num r 2)
                 (ring_mul r (ring_mul r x1 x2)
                   (ring_add r (ring_mul r x1 z2) (ring_mul r z1 x2))))
               (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6))
                 (ring_mul r (ring_mul r x1 z1) (ring_mul r x2 z2))))
             (ring_mul r (ec_b4(r,a1,a2,a3,a4,a6))
               (ring_mul r (ring_add r (ring_mul r x1 z2) (ring_mul r z1 x2))
                           (ring_mul r z1 z2))))
           (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6))
             (ring_mul r (ring_pow r z1 2) (ring_pow r z2 2))))`;;

let ec_kummer2 = define
 `ec_kummer2 (r:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x1,z1,x2,z2) =
        ring_sub r
         (ring_sub r
           (ring_sub r
             (ring_mul r (ring_pow r x1 2) (ring_pow r x2 2))
             (ring_mul r (ec_b4(r,a1,a2,a3,a4,a6))
               (ring_mul r (ring_mul r x1 z1) (ring_mul r x2 z2))))
           (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6))
             (ring_mul r (ring_add r (ring_mul r x1 z2) (ring_mul r z1 x2))
                         (ring_mul r z1 z2))))
         (ring_mul r (ec_b8(r,a1,a2,a3,a4,a6))
           (ring_mul r (ring_pow r z1 2) (ring_pow r z2 2)))`;;

(* ------------------------------------------------------------------------- *)
(* The resultant certificate F1 phi_2 + G1 psi_2 = Delta^2 z^7, homogenized  *)
(* from a CAS computation, first with the b_i as indeterminates subject to   *)
(* 4 b8 = b2 b6 - b4^2, then for the curve.                                  *)
(* ------------------------------------------------------------------------- *)

let EC_RESULTANT_CERT_B = prove
 (`!r b2 b4 b6 b8 x z:A.
        b2 IN ring_carrier r /\ b4 IN ring_carrier r /\
        b6 IN ring_carrier r /\ b8 IN ring_carrier r /\
        x IN ring_carrier r /\ z IN ring_carrier r /\
        ring_mul r (ring_of_num r 4) b8 =
        ring_sub r (ring_mul r b2 b6) (ring_pow r b4 2)
        ==> ring_add r
             (ring_mul r
              (ring_add r (ring_sub r (ring_add r (ring_sub r (ring_add r
               (ring_sub r (ring_sub r (ring_add r (ring_add r (ring_sub r
               (ring_add r (ring_add r (ring_sub r (ring_sub r (ring_add r
               (ring_add r (ring_add r (ring_add r (ring_sub r (ring_sub r
               (ring_sub r (ring_add r (ring_add r (ring_sub r (ring_sub r
               (ring_mul r (ring_of_num r 2) (ring_mul r (ring_pow r b2 4)
               (ring_mul r b6 (ring_mul r x (ring_pow r z 2))))) (ring_mul r
               (ring_pow r b2 4) (ring_mul r b8 (ring_pow r z 3)))) (ring_mul
               r (ring_of_num r 2) (ring_mul r (ring_pow r b2 3) (ring_mul r
               (ring_pow r b4 2) (ring_mul r x (ring_pow r z 2)))))) (ring_mul
               r (ring_of_num r 5) (ring_mul r (ring_pow r b2 3) (ring_mul r
               b4 (ring_mul r b6 (ring_pow r z 3)))))) (ring_mul r
               (ring_of_num r 8) (ring_mul r (ring_pow r b2 3) (ring_mul r b6
               (ring_mul r (ring_pow r x 2) z))))) (ring_mul r (ring_of_num r
               4) (ring_mul r (ring_pow r b2 2) (ring_mul r (ring_pow r b4 3)
               (ring_pow r z 3))))) (ring_mul r (ring_of_num r 8) (ring_mul r
               (ring_pow r b2 2) (ring_mul r (ring_pow r b4 2) (ring_mul r
               (ring_pow r x 2) z))))) (ring_mul r (ring_of_num r 80)
               (ring_mul r (ring_pow r b2 2) (ring_mul r b4 (ring_mul r b6
               (ring_mul r x (ring_pow r z 2))))))) (ring_mul r (ring_of_num r
               48) (ring_mul r (ring_pow r b2 2) (ring_mul r b4 (ring_mul r b8
               (ring_pow r z 3)))))) (ring_mul r (ring_pow r b2 2) (ring_mul r
               (ring_pow r b6 2) (ring_pow r z 3)))) (ring_mul r (ring_of_num
               r 16) (ring_mul r (ring_pow r b2 2) (ring_mul r b8 (ring_mul r
               (ring_pow r x 2) z))))) (ring_mul r (ring_of_num r 72)
               (ring_mul r b2 (ring_mul r (ring_pow r b4 3) (ring_mul r x
               (ring_pow r z 2)))))) (ring_mul r (ring_of_num r 204) (ring_mul
               r b2 (ring_mul r (ring_pow r b4 2) (ring_mul r b6 (ring_pow r z
               3)))))) (ring_mul r (ring_of_num r 336) (ring_mul r b2
               (ring_mul r b4 (ring_mul r b6 (ring_mul r (ring_pow r x 2)
               z)))))) (ring_mul r (ring_of_num r 32) (ring_mul r b2 (ring_mul
               r b4 (ring_mul r b8 (ring_mul r x (ring_pow r z 2)))))))
               (ring_mul r (ring_of_num r 360) (ring_mul r b2 (ring_mul r
               (ring_pow r b6 2) (ring_mul r x (ring_pow r z 2)))))) (ring_mul
               r (ring_of_num r 176) (ring_mul r b2 (ring_mul r b6 (ring_mul r
               b8 (ring_pow r z 3)))))) (ring_mul r (ring_of_num r 144)
               (ring_mul r (ring_pow r b4 4) (ring_pow r z 3)))) (ring_mul r
               (ring_of_num r 288) (ring_mul r (ring_pow r b4 3) (ring_mul r
               (ring_pow r x 2) z)))) (ring_mul r (ring_of_num r 144)
               (ring_mul r (ring_pow r b4 2) (ring_mul r b6 (ring_mul r x
               (ring_pow r z 2)))))) (ring_mul r (ring_of_num r 384) (ring_mul
               r (ring_pow r b4 2) (ring_mul r b8 (ring_pow r z 3)))))
               (ring_mul r (ring_of_num r 864) (ring_mul r b4 (ring_mul r
               (ring_pow r b6 2) (ring_pow r z 3))))) (ring_mul r (ring_of_num
               r 384) (ring_mul r b4 (ring_mul r b8 (ring_mul r (ring_pow r x
               2) z))))) (ring_mul r (ring_of_num r 1296) (ring_mul r
               (ring_pow r b6 2) (ring_mul r (ring_pow r x 2) z)))) (ring_mul
               r (ring_of_num r 576) (ring_mul r b6 (ring_mul r b8 (ring_mul r
               x (ring_pow r z 2)))))) (ring_mul r (ring_of_num r 256)
               (ring_mul r (ring_pow r b8 2) (ring_pow r z 3))))
              (ring_sub r (ring_sub r (ring_sub r (ring_pow r x 4)
                 (ring_mul r b4
                   (ring_mul r (ring_pow r x 2) (ring_pow r z 2))))
                 (ring_mul r (ring_of_num r 2)
                   (ring_mul r b6 (ring_mul r x (ring_pow r z 3)))))
                 (ring_mul r b8 (ring_pow r z 4))))
             (ring_mul r
              (ring_sub r (ring_add r (ring_sub r (ring_add r (ring_add r
               (ring_sub r (ring_add r (ring_sub r (ring_add r (ring_sub r
               (ring_add r (ring_add r (ring_add r (ring_add r (ring_sub r
               (ring_sub r (ring_add r (ring_sub r (ring_add r (ring_sub r
               (ring_sub r (ring_add r (ring_add r (ring_add r (ring_sub r
               (ring_add r (ring_sub r (ring_sub r (ring_add r (ring_sub r
               (ring_add r (ring_sub r (ring_mul r (ring_of_num r 2) (ring_mul
               r (ring_pow r b2 3) (ring_mul r b4 (ring_mul r b6 (ring_mul r x
               (ring_pow r z 2)))))) (ring_mul r (ring_pow r b2 3) (ring_mul r
               b4 (ring_mul r b8 (ring_pow r z 3))))) (ring_mul r (ring_of_num
               r 4) (ring_mul r (ring_pow r b2 3) (ring_mul r (ring_pow r b6
               2) (ring_pow r z 3))))) (ring_mul r (ring_of_num r 2) (ring_mul
               r (ring_pow r b2 3) (ring_mul r b6 (ring_pow r x 3)))))
               (ring_mul r (ring_pow r b2 3) (ring_mul r b8 (ring_mul r
               (ring_pow r x 2) z)))) (ring_mul r (ring_of_num r 2) (ring_mul
               r (ring_pow r b2 2) (ring_mul r (ring_pow r b4 3) (ring_mul r x
               (ring_pow r z 2)))))) (ring_mul r (ring_of_num r 3) (ring_mul r
               (ring_pow r b2 2) (ring_mul r (ring_pow r b4 2) (ring_mul r b6
               (ring_pow r z 3)))))) (ring_mul r (ring_of_num r 2) (ring_mul r
               (ring_pow r b2 2) (ring_mul r (ring_pow r b4 2) (ring_pow r x
               3))))) (ring_mul r (ring_pow r b2 2) (ring_mul r b4 (ring_mul r
               b6 (ring_mul r (ring_pow r x 2) z))))) (ring_mul r (ring_of_num
               r 2) (ring_mul r (ring_pow r b2 2) (ring_mul r b4 (ring_mul r
               b8 (ring_mul r x (ring_pow r z 2))))))) (ring_mul r
               (ring_of_num r 2) (ring_mul r (ring_pow r b2 2) (ring_mul r
               (ring_pow r b6 2) (ring_mul r x (ring_pow r z 2)))))) (ring_mul
               r (ring_of_num r 7) (ring_mul r (ring_pow r b2 2) (ring_mul r
               b6 (ring_mul r b8 (ring_pow r z 3)))))) (ring_mul r
               (ring_of_num r 4) (ring_mul r (ring_pow r b2 2) (ring_mul r b8
               (ring_pow r x 3))))) (ring_mul r (ring_of_num r 84) (ring_mul r
               b2 (ring_mul r (ring_pow r b4 2) (ring_mul r b6 (ring_mul r x
               (ring_pow r z 2))))))) (ring_mul r (ring_of_num r 36) (ring_mul
               r b2 (ring_mul r (ring_pow r b4 2) (ring_mul r b8 (ring_pow r z
               3)))))) (ring_mul r (ring_of_num r 162) (ring_mul r b2
               (ring_mul r b4 (ring_mul r (ring_pow r b6 2) (ring_pow r z
               3)))))) (ring_mul r (ring_of_num r 84) (ring_mul r b2 (ring_mul
               r b4 (ring_mul r b6 (ring_pow r x 3)))))) (ring_mul r
               (ring_of_num r 32) (ring_mul r b2 (ring_mul r b4 (ring_mul r b8
               (ring_mul r (ring_pow r x 2) z)))))) (ring_mul r (ring_of_num r
               9) (ring_mul r b2 (ring_mul r (ring_pow r b6 2) (ring_mul r
               (ring_pow r x 2) z))))) (ring_mul r (ring_of_num r 8) (ring_mul
               r b2 (ring_mul r b6 (ring_mul r b8 (ring_mul r x (ring_pow r z
               2))))))) (ring_mul r (ring_of_num r 16) (ring_mul r b2
               (ring_mul r (ring_pow r b8 2) (ring_pow r z 3))))) (ring_mul r
               (ring_of_num r 72) (ring_mul r (ring_pow r b4 4) (ring_mul r x
               (ring_pow r z 2))))) (ring_mul r (ring_of_num r 108) (ring_mul
               r (ring_pow r b4 3) (ring_mul r b6 (ring_pow r z 3)))))
               (ring_mul r (ring_of_num r 72) (ring_mul r (ring_pow r b4 3)
               (ring_pow r x 3)))) (ring_mul r (ring_of_num r 36) (ring_mul r
               (ring_pow r b4 2) (ring_mul r b6 (ring_mul r (ring_pow r x 2)
               z))))) (ring_mul r (ring_of_num r 48) (ring_mul r (ring_pow r
               b4 2) (ring_mul r b8 (ring_mul r x (ring_pow r z 2))))))
               (ring_mul r (ring_of_num r 270) (ring_mul r b4 (ring_mul r
               (ring_pow r b6 2) (ring_mul r x (ring_pow r z 2)))))) (ring_mul
               r (ring_of_num r 432) (ring_mul r b4 (ring_mul r b6 (ring_mul r
               b8 (ring_pow r z 3)))))) (ring_mul r (ring_of_num r 96)
               (ring_mul r b4 (ring_mul r b8 (ring_pow r x 3))))) (ring_mul r
               (ring_of_num r 729) (ring_mul r (ring_pow r b6 3) (ring_pow r z
               3)))) (ring_mul r (ring_of_num r 324) (ring_mul r (ring_pow r
               b6 2) (ring_pow r x 3)))) (ring_mul r (ring_of_num r 144)
               (ring_mul r b6 (ring_mul r b8 (ring_mul r (ring_pow r x 2)
               z))))) (ring_mul r (ring_of_num r 64) (ring_mul r (ring_pow r
               b8 2) (ring_mul r x (ring_pow r z 2)))))
              (ring_add r (ring_add r (ring_add r
                 (ring_mul r (ring_of_num r 4) (ring_mul r (ring_pow r x 3) z))
                 (ring_mul r b2
                   (ring_mul r (ring_pow r x 2) (ring_pow r z 2))))
                 (ring_mul r (ring_of_num r 2)
                   (ring_mul r b4 (ring_mul r x (ring_pow r z 3)))))
                 (ring_mul r b6 (ring_pow r z 4)))) =
            ring_mul r
             (ring_pow r
               (ring_sub r
                 (ring_mul r (ring_of_num r 9)
                   (ring_mul r b2 (ring_mul r b4 b6)))
                 (ring_add r (ring_mul r (ring_pow r b2 2) b8)
                   (ring_add r (ring_mul r (ring_of_num r 8) (ring_pow r b4 3))
                     (ring_mul r (ring_of_num r 27) (ring_pow r b6 2))))) 2)
             (ring_pow r z 7)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN RING_TAC);;

let EC_INVARIANTS_IN_CARRIER = prove
 (`!r a1 a2 a3 a4 a6:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r
        ==> ec_b2(r,a1,a2,a3,a4,a6) IN ring_carrier r /\
            ec_b4(r,a1,a2,a3,a4,a6) IN ring_carrier r /\
            ec_b6(r,a1,a2,a3,a4,a6) IN ring_carrier r /\
            ec_b8(r,a1,a2,a3,a4,a6) IN ring_carrier r /\
            ec_disc(r,a1,a2,a3,a4,a6) IN ring_carrier r`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC);;

let EC_RESULTANT = prove
 (`!r a1 a2 a3 a4 a6 x z:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x IN ring_carrier r /\ z IN ring_carrier r
        ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                  ring_add r
                   (ring_mul r p (ec_phi2(r,a1,a2,a3,a4,a6) (x,z)))
                   (ring_mul r q (ec_psi2(r,a1,a2,a3,a4,a6) (x,z))) =
                  ring_mul r (ring_pow r (ec_disc(r,a1,a2,a3,a4,a6)) 2)
                             (ring_pow r z 7)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_INVARIANTS_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_B_RELATION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ec_b2(r:A ring,a1,a2,a3,a4,a6)`;
                 `ec_b4(r:A ring,a1,a2,a3,a4,a6)`;
                 `ec_b6(r:A ring,a1,a2,a3,a4,a6)`;
                 `ec_b8(r:A ring,a1,a2,a3,a4,a6)`; `x:A`; `z:A`]
    EC_RESULTANT_CERT_B) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_disc] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MAP_EVERY EXISTS_TAC
   [`(ring_add r (ring_sub r (ring_add r (ring_sub r (ring_add r (ring_sub r
     (ring_sub r (ring_add r (ring_add r (ring_sub r (ring_add r (ring_add r
     (ring_sub r (ring_sub r (ring_add r (ring_add r (ring_add r (ring_add r
     (ring_sub r (ring_sub r (ring_sub r (ring_add r (ring_add r (ring_sub r
     (ring_sub r (ring_mul r (ring_of_num r 2) (ring_mul r (ring_pow r
     (ec_b2(r,a1,a2,a3,a4,a6)) 4) (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6))
     (ring_mul r x (ring_pow r z 2))))) (ring_mul r (ring_pow r
     (ec_b2(r,a1,a2,a3,a4,a6)) 4) (ring_mul r (ec_b8(r,a1,a2,a3,a4,a6))
     (ring_pow r z 3)))) (ring_mul r (ring_of_num r 2) (ring_mul r (ring_pow r
     (ec_b2(r,a1,a2,a3,a4,a6)) 3) (ring_mul r (ring_pow r
     (ec_b4(r,a1,a2,a3,a4,a6)) 2) (ring_mul r x (ring_pow r z 2))))))
     (ring_mul r (ring_of_num r 5) (ring_mul r (ring_pow r
     (ec_b2(r,a1,a2,a3,a4,a6)) 3) (ring_mul r (ec_b4(r,a1,a2,a3,a4,a6))
     (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6)) (ring_pow r z 3)))))) (ring_mul r
     (ring_of_num r 8) (ring_mul r (ring_pow r (ec_b2(r,a1,a2,a3,a4,a6)) 3)
     (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6)) (ring_mul r (ring_pow r x 2) z)))))
     (ring_mul r (ring_of_num r 4) (ring_mul r (ring_pow r
     (ec_b2(r,a1,a2,a3,a4,a6)) 2) (ring_mul r (ring_pow r
     (ec_b4(r,a1,a2,a3,a4,a6)) 3) (ring_pow r z 3))))) (ring_mul r
     (ring_of_num r 8) (ring_mul r (ring_pow r (ec_b2(r,a1,a2,a3,a4,a6)) 2)
     (ring_mul r (ring_pow r (ec_b4(r,a1,a2,a3,a4,a6)) 2) (ring_mul r
     (ring_pow r x 2) z))))) (ring_mul r (ring_of_num r 80) (ring_mul r
     (ring_pow r (ec_b2(r,a1,a2,a3,a4,a6)) 2) (ring_mul r
     (ec_b4(r,a1,a2,a3,a4,a6)) (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6)) (ring_mul
     r x (ring_pow r z 2))))))) (ring_mul r (ring_of_num r 48) (ring_mul r
     (ring_pow r (ec_b2(r,a1,a2,a3,a4,a6)) 2) (ring_mul r
     (ec_b4(r,a1,a2,a3,a4,a6)) (ring_mul r (ec_b8(r,a1,a2,a3,a4,a6)) (ring_pow
     r z 3)))))) (ring_mul r (ring_pow r (ec_b2(r,a1,a2,a3,a4,a6)) 2)
     (ring_mul r (ring_pow r (ec_b6(r,a1,a2,a3,a4,a6)) 2) (ring_pow r z 3))))
     (ring_mul r (ring_of_num r 16) (ring_mul r (ring_pow r
     (ec_b2(r,a1,a2,a3,a4,a6)) 2) (ring_mul r (ec_b8(r,a1,a2,a3,a4,a6))
     (ring_mul r (ring_pow r x 2) z))))) (ring_mul r (ring_of_num r 72)
     (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6)) (ring_mul r (ring_pow r
     (ec_b4(r,a1,a2,a3,a4,a6)) 3) (ring_mul r x (ring_pow r z 2))))))
     (ring_mul r (ring_of_num r 204) (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6))
     (ring_mul r (ring_pow r (ec_b4(r,a1,a2,a3,a4,a6)) 2) (ring_mul r
     (ec_b6(r,a1,a2,a3,a4,a6)) (ring_pow r z 3)))))) (ring_mul r (ring_of_num
     r 336) (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6)) (ring_mul r
     (ec_b4(r,a1,a2,a3,a4,a6)) (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6)) (ring_mul
     r (ring_pow r x 2) z)))))) (ring_mul r (ring_of_num r 32) (ring_mul r
     (ec_b2(r,a1,a2,a3,a4,a6)) (ring_mul r (ec_b4(r,a1,a2,a3,a4,a6)) (ring_mul
     r (ec_b8(r,a1,a2,a3,a4,a6)) (ring_mul r x (ring_pow r z 2)))))))
     (ring_mul r (ring_of_num r 360) (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6))
     (ring_mul r (ring_pow r (ec_b6(r,a1,a2,a3,a4,a6)) 2) (ring_mul r x
     (ring_pow r z 2)))))) (ring_mul r (ring_of_num r 176) (ring_mul r
     (ec_b2(r,a1,a2,a3,a4,a6)) (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6)) (ring_mul
     r (ec_b8(r,a1,a2,a3,a4,a6)) (ring_pow r z 3)))))) (ring_mul r
     (ring_of_num r 144) (ring_mul r (ring_pow r (ec_b4(r,a1,a2,a3,a4,a6)) 4)
     (ring_pow r z 3)))) (ring_mul r (ring_of_num r 288) (ring_mul r (ring_pow
     r (ec_b4(r,a1,a2,a3,a4,a6)) 3) (ring_mul r (ring_pow r x 2) z))))
     (ring_mul r (ring_of_num r 144) (ring_mul r (ring_pow r
     (ec_b4(r,a1,a2,a3,a4,a6)) 2) (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6))
     (ring_mul r x (ring_pow r z 2)))))) (ring_mul r (ring_of_num r 384)
     (ring_mul r (ring_pow r (ec_b4(r,a1,a2,a3,a4,a6)) 2) (ring_mul r
     (ec_b8(r,a1,a2,a3,a4,a6)) (ring_pow r z 3))))) (ring_mul r (ring_of_num r
     864) (ring_mul r (ec_b4(r,a1,a2,a3,a4,a6)) (ring_mul r (ring_pow r
     (ec_b6(r,a1,a2,a3,a4,a6)) 2) (ring_pow r z 3))))) (ring_mul r
     (ring_of_num r 384) (ring_mul r (ec_b4(r,a1,a2,a3,a4,a6)) (ring_mul r
     (ec_b8(r,a1,a2,a3,a4,a6)) (ring_mul r (ring_pow r x 2) z))))) (ring_mul r
     (ring_of_num r 1296) (ring_mul r (ring_pow r (ec_b6(r,a1,a2,a3,a4,a6)) 2)
     (ring_mul r (ring_pow r x 2) z)))) (ring_mul r (ring_of_num r 576)
     (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6)) (ring_mul r
     (ec_b8(r,a1,a2,a3,a4,a6)) (ring_mul r x (ring_pow r z 2)))))) (ring_mul r
     (ring_of_num r 256) (ring_mul r (ring_pow r (ec_b8(r,a1,a2,a3,a4,a6)) 2)
     (ring_pow r z 3)))):A`;
    `(ring_sub r (ring_add r (ring_sub r (ring_add r (ring_add r (ring_sub r
     (ring_add r (ring_sub r (ring_add r (ring_sub r (ring_add r (ring_add r
     (ring_add r (ring_add r (ring_sub r (ring_sub r (ring_add r (ring_sub r
     (ring_add r (ring_sub r (ring_sub r (ring_add r (ring_add r (ring_add r
     (ring_sub r (ring_add r (ring_sub r (ring_sub r (ring_add r (ring_sub r
     (ring_add r (ring_sub r (ring_mul r (ring_of_num r 2) (ring_mul r
     (ring_pow r (ec_b2(r,a1,a2,a3,a4,a6)) 3) (ring_mul r
     (ec_b4(r,a1,a2,a3,a4,a6)) (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6)) (ring_mul
     r x (ring_pow r z 2)))))) (ring_mul r (ring_pow r
     (ec_b2(r,a1,a2,a3,a4,a6)) 3) (ring_mul r (ec_b4(r,a1,a2,a3,a4,a6))
     (ring_mul r (ec_b8(r,a1,a2,a3,a4,a6)) (ring_pow r z 3))))) (ring_mul r
     (ring_of_num r 4) (ring_mul r (ring_pow r (ec_b2(r,a1,a2,a3,a4,a6)) 3)
     (ring_mul r (ring_pow r (ec_b6(r,a1,a2,a3,a4,a6)) 2) (ring_pow r z 3)))))
     (ring_mul r (ring_of_num r 2) (ring_mul r (ring_pow r
     (ec_b2(r,a1,a2,a3,a4,a6)) 3) (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6))
     (ring_pow r x 3))))) (ring_mul r (ring_pow r (ec_b2(r,a1,a2,a3,a4,a6)) 3)
     (ring_mul r (ec_b8(r,a1,a2,a3,a4,a6)) (ring_mul r (ring_pow r x 2) z))))
     (ring_mul r (ring_of_num r 2) (ring_mul r (ring_pow r
     (ec_b2(r,a1,a2,a3,a4,a6)) 2) (ring_mul r (ring_pow r
     (ec_b4(r,a1,a2,a3,a4,a6)) 3) (ring_mul r x (ring_pow r z 2))))))
     (ring_mul r (ring_of_num r 3) (ring_mul r (ring_pow r
     (ec_b2(r,a1,a2,a3,a4,a6)) 2) (ring_mul r (ring_pow r
     (ec_b4(r,a1,a2,a3,a4,a6)) 2) (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6))
     (ring_pow r z 3)))))) (ring_mul r (ring_of_num r 2) (ring_mul r (ring_pow
     r (ec_b2(r,a1,a2,a3,a4,a6)) 2) (ring_mul r (ring_pow r
     (ec_b4(r,a1,a2,a3,a4,a6)) 2) (ring_pow r x 3))))) (ring_mul r (ring_pow r
     (ec_b2(r,a1,a2,a3,a4,a6)) 2) (ring_mul r (ec_b4(r,a1,a2,a3,a4,a6))
     (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6)) (ring_mul r (ring_pow r x 2) z)))))
     (ring_mul r (ring_of_num r 2) (ring_mul r (ring_pow r
     (ec_b2(r,a1,a2,a3,a4,a6)) 2) (ring_mul r (ec_b4(r,a1,a2,a3,a4,a6))
     (ring_mul r (ec_b8(r,a1,a2,a3,a4,a6)) (ring_mul r x (ring_pow r z
     2))))))) (ring_mul r (ring_of_num r 2) (ring_mul r (ring_pow r
     (ec_b2(r,a1,a2,a3,a4,a6)) 2) (ring_mul r (ring_pow r
     (ec_b6(r,a1,a2,a3,a4,a6)) 2) (ring_mul r x (ring_pow r z 2))))))
     (ring_mul r (ring_of_num r 7) (ring_mul r (ring_pow r
     (ec_b2(r,a1,a2,a3,a4,a6)) 2) (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6))
     (ring_mul r (ec_b8(r,a1,a2,a3,a4,a6)) (ring_pow r z 3)))))) (ring_mul r
     (ring_of_num r 4) (ring_mul r (ring_pow r (ec_b2(r,a1,a2,a3,a4,a6)) 2)
     (ring_mul r (ec_b8(r,a1,a2,a3,a4,a6)) (ring_pow r x 3))))) (ring_mul r
     (ring_of_num r 84) (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6)) (ring_mul r
     (ring_pow r (ec_b4(r,a1,a2,a3,a4,a6)) 2) (ring_mul r
     (ec_b6(r,a1,a2,a3,a4,a6)) (ring_mul r x (ring_pow r z 2))))))) (ring_mul
     r (ring_of_num r 36) (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6)) (ring_mul r
     (ring_pow r (ec_b4(r,a1,a2,a3,a4,a6)) 2) (ring_mul r
     (ec_b8(r,a1,a2,a3,a4,a6)) (ring_pow r z 3)))))) (ring_mul r (ring_of_num
     r 162) (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6)) (ring_mul r
     (ec_b4(r,a1,a2,a3,a4,a6)) (ring_mul r (ring_pow r
     (ec_b6(r,a1,a2,a3,a4,a6)) 2) (ring_pow r z 3)))))) (ring_mul r
     (ring_of_num r 84) (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6)) (ring_mul r
     (ec_b4(r,a1,a2,a3,a4,a6)) (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6)) (ring_pow
     r x 3)))))) (ring_mul r (ring_of_num r 32) (ring_mul r
     (ec_b2(r,a1,a2,a3,a4,a6)) (ring_mul r (ec_b4(r,a1,a2,a3,a4,a6)) (ring_mul
     r (ec_b8(r,a1,a2,a3,a4,a6)) (ring_mul r (ring_pow r x 2) z))))))
     (ring_mul r (ring_of_num r 9) (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6))
     (ring_mul r (ring_pow r (ec_b6(r,a1,a2,a3,a4,a6)) 2) (ring_mul r
     (ring_pow r x 2) z))))) (ring_mul r (ring_of_num r 8) (ring_mul r
     (ec_b2(r,a1,a2,a3,a4,a6)) (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6)) (ring_mul
     r (ec_b8(r,a1,a2,a3,a4,a6)) (ring_mul r x (ring_pow r z 2)))))))
     (ring_mul r (ring_of_num r 16) (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6))
     (ring_mul r (ring_pow r (ec_b8(r,a1,a2,a3,a4,a6)) 2) (ring_pow r z 3)))))
     (ring_mul r (ring_of_num r 72) (ring_mul r (ring_pow r
     (ec_b4(r,a1,a2,a3,a4,a6)) 4) (ring_mul r x (ring_pow r z 2))))) (ring_mul
     r (ring_of_num r 108) (ring_mul r (ring_pow r (ec_b4(r,a1,a2,a3,a4,a6))
     3) (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6)) (ring_pow r z 3))))) (ring_mul r
     (ring_of_num r 72) (ring_mul r (ring_pow r (ec_b4(r,a1,a2,a3,a4,a6)) 3)
     (ring_pow r x 3)))) (ring_mul r (ring_of_num r 36) (ring_mul r (ring_pow
     r (ec_b4(r,a1,a2,a3,a4,a6)) 2) (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6))
     (ring_mul r (ring_pow r x 2) z))))) (ring_mul r (ring_of_num r 48)
     (ring_mul r (ring_pow r (ec_b4(r,a1,a2,a3,a4,a6)) 2) (ring_mul r
     (ec_b8(r,a1,a2,a3,a4,a6)) (ring_mul r x (ring_pow r z 2)))))) (ring_mul r
     (ring_of_num r 270) (ring_mul r (ec_b4(r,a1,a2,a3,a4,a6)) (ring_mul r
     (ring_pow r (ec_b6(r,a1,a2,a3,a4,a6)) 2) (ring_mul r x (ring_pow r z
     2)))))) (ring_mul r (ring_of_num r 432) (ring_mul r
     (ec_b4(r,a1,a2,a3,a4,a6)) (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6)) (ring_mul
     r (ec_b8(r,a1,a2,a3,a4,a6)) (ring_pow r z 3)))))) (ring_mul r
     (ring_of_num r 96) (ring_mul r (ec_b4(r,a1,a2,a3,a4,a6)) (ring_mul r
     (ec_b8(r,a1,a2,a3,a4,a6)) (ring_pow r x 3))))) (ring_mul r (ring_of_num r
     729) (ring_mul r (ring_pow r (ec_b6(r,a1,a2,a3,a4,a6)) 3) (ring_pow r z
     3)))) (ring_mul r (ring_of_num r 324) (ring_mul r (ring_pow r
     (ec_b6(r,a1,a2,a3,a4,a6)) 2) (ring_pow r x 3)))) (ring_mul r (ring_of_num
     r 144) (ring_mul r (ec_b6(r,a1,a2,a3,a4,a6)) (ring_mul r
     (ec_b8(r,a1,a2,a3,a4,a6)) (ring_mul r (ring_pow r x 2) z))))) (ring_mul r
     (ring_of_num r 64) (ring_mul r (ring_pow r (ec_b8(r,a1,a2,a3,a4,a6)) 2)
     (ring_mul r x (ring_pow r z 2))))):A`] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  REWRITE_TAC[ec_phi2; ec_psi2]);;

(* ------------------------------------------------------------------------- *)
(* Nondegeneracy over a field: phi_2 and psi_2 have no common projective     *)
(* zero, and nor do the three Kummer forms.                                  *)
(* ------------------------------------------------------------------------- *)

let EC_DUPLICATION_NONDEGENERATE = prove
 (`!k a1 a2 a3 a4 a6 x z:A.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        x IN ring_carrier k /\ z IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_phi2(k,a1,a2,a3,a4,a6) (x,z) = ring_0 k /\
        ec_psi2(k,a1,a2,a3,a4,a6) (x,z) = ring_0 k
        ==> x = ring_0 k /\ z = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_INVARIANTS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `z:A = ring_0 k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `z:A`] EC_RESULTANT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A` (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SYM o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_0] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 ARITH];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ec_phi2(k,a1,a2,a3,a4,a6) (x,z) = ring_0 (k:A ring)` THEN
  ASM_REWRITE_TAC[ec_phi2] THEN
  ASM_SIMP_TAC[RING_POW_ZERO; ARITH; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_SUB_RZERO; RING_POW; RING_0; RING_MUL; RING_OF_NUM] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; ARITH]);;

let EC_KUMMER_PROPORTIONAL = prove
 (`!r a1 a2 a3 a4 a6 x1 z1 x2 z2:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x1 IN ring_carrier r /\ z1 IN ring_carrier r /\
        x2 IN ring_carrier r /\ z2 IN ring_carrier r /\
        ring_mul r x1 z2 = ring_mul r z1 x2
        ==> ring_mul r (ring_pow r z1 2)
                       (ec_kummer1(r,a1,a2,a3,a4,a6) (x1,z1,x2,z2)) =
            ring_neg r (ring_mul r (ring_pow r z2 2)
                                   (ec_psi2(r,a1,a2,a3,a4,a6) (x1,z1))) /\
            ring_mul r (ring_pow r z1 2)
                       (ec_kummer2(r,a1,a2,a3,a4,a6) (x1,z1,x2,z2)) =
            ring_mul r (ring_pow r z2 2) (ec_phi2(r,a1,a2,a3,a4,a6) (x1,z1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_INVARIANTS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_kummer1; ec_kummer2; ec_phi2; ec_psi2] THEN
  CONJ_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN PURE_GEN_RING_TAC);;

let EC_KUMMER_NONDEGENERATE = prove
 (`!k a1 a2 a3 a4 a6 x1 z1 x2 z2:A.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        x1 IN ring_carrier k /\ z1 IN ring_carrier k /\
        x2 IN ring_carrier k /\ z2 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_kummer0 k (x1,z1,x2,z2) = ring_0 k /\
        ec_kummer1(k,a1,a2,a3,a4,a6) (x1,z1,x2,z2) = ring_0 k /\
        ec_kummer2(k,a1,a2,a3,a4,a6) (x1,z1,x2,z2) = ring_0 k
        ==> (x1 = ring_0 k /\ z1 = ring_0 k) \/
            (x2 = ring_0 k /\ z2 = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_INVARIANTS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul k x1 z2 = ring_mul k z1 (x2:A)` ASSUME_TAC THENL
   [UNDISCH_TAC `ec_kummer0 k (x1,z1,x2,z2) = ring_0 (k:A ring)` THEN
    ASM_SIMP_TAC[ec_kummer0; INTEGRAL_DOMAIN_POW_EQ_0; RING_SUB; RING_MUL;
                 RING_SUB_EQ_0; ARITH];
    ALL_TAC] THEN
  ASM_CASES_TAC `z1:A = ring_0 k` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul k x1 z2 = ring_mul k (ring_0 k) (x2:A)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ec_kummer2(k,a1,a2,a3,a4,a6) (x1,ring_0 k,x2,z2) =
                 ring_0 (k:A ring)` THEN
    ASM_REWRITE_TAC[ec_kummer2] THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH; RING_MUL_LZERO; RING_MUL_RZERO;
                 RING_SUB_RZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_POW;
                 RING_0; RING_MUL; RING_OF_NUM; RING_ADD] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0; RING_POW;
                 ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `z1:A`; `x2:A`; `z2:A`] EC_KUMMER_PROPORTIONAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM((fun th ->
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) o
      check (fun th -> concl th = t)))
   [`ec_kummer1(k,a1,a2,a3,a4,a6) (x1,z1,x2,z2) = ring_0 (k:A ring)`;
    `ec_kummer2(k,a1,a2,a3,a4,a6) (x1,z1,x2,z2) = ring_0 (k:A ring)`] THEN
  SUBGOAL_THEN `ring_mul k (ring_pow k z1 2) (ring_0 k) = ring_0 (k:A ring)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN (ASSUME_TAC o SYM)) THEN
  ASM_CASES_TAC `z2:A = ring_0 k` THENL
   [DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_mul k z1 (x2:A) = ring_0 k` MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_mul k x1 z2 = ring_mul k z1 (x2:A)`)) THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0]];
    ALL_TAC] THEN
  DISJ1_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_DUPLICATION_NONDEGENERATE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_psi2(k:A ring,a1,a2,a3,a4,a6) (x1,z1) IN ring_carrier k /\
    ec_phi2(k:A ring,a1,a2,a3,a4,a6) (x1,z1) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_phi2; ec_psi2] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    rhs(concl th) = `ring_0(k:A ring)` &&
    can (find_term ((=) `ring_pow k (z2:A) 2`)) (lhs(concl th))))) THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0; RING_MUL; RING_POW;
               INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0; ARITH] THEN
  CONV_TAC TAUT);;

let EC_FORMS_IN_CARRIER = prove
 (`!r a1 a2 a3 a4 a6 x1 z1 x2 z2:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x1 IN ring_carrier r /\ z1 IN ring_carrier r /\
        x2 IN ring_carrier r /\ z2 IN ring_carrier r
        ==> ec_kummer0 r (x1,z1,x2,z2) IN ring_carrier r /\
            ec_kummer1(r,a1,a2,a3,a4,a6) (x1,z1,x2,z2) IN ring_carrier r /\
            ec_kummer2(r,a1,a2,a3,a4,a6) (x1,z1,x2,z2) IN ring_carrier r /\
            ec_phi2(r,a1,a2,a3,a4,a6) (x1,z1) IN ring_carrier r /\
            ec_psi2(r,a1,a2,a3,a4,a6) (x1,z1) IN ring_carrier r`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_kummer0; ec_kummer1; ec_kummer2; ec_phi2; ec_psi2;
              ec_b2; ec_b4; ec_b6; ec_b8] THEN
  RING_CARRIER_TAC);;

let EC_KUMMER0_IN_CARRIER = prove
 (`!r x1 z1 x2 z2:A.
        x1 IN ring_carrier r /\ z1 IN ring_carrier r /\
        x2 IN ring_carrier r /\ z2 IN ring_carrier r
        ==> ec_kummer0 r (x1,z1,x2,z2) IN ring_carrier r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_kummer0] THEN RING_CARRIER_TAC);;

let EC_KUMMER_HOMOMORPHISM = prove
 (`!r r' (h:A->B) a1 a2 a3 a4 a6 x1 z1 x2 z2.
        ring_homomorphism(r,r') h /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x1 IN ring_carrier r /\ z1 IN ring_carrier r /\
        x2 IN ring_carrier r /\ z2 IN ring_carrier r
        ==> h(ec_kummer0 r (x1,z1,x2,z2)) =
            ec_kummer0 r' (h x1,h z1,h x2,h z2) /\
            h(ec_kummer1(r,a1,a2,a3,a4,a6) (x1,z1,x2,z2)) =
            ec_kummer1(r',h a1,h a2,h a3,h a4,h a6) (h x1,h z1,h x2,h z2) /\
            h(ec_kummer2(r,a1,a2,a3,a4,a6) (x1,z1,x2,z2)) =
            ec_kummer2(r',h a1,h a2,h a3,h a4,h a6) (h x1,h z1,h x2,h z2) /\
            h(ec_phi2(r,a1,a2,a3,a4,a6) (x1,z1)) =
            ec_phi2(r',h a1,h a2,h a3,h a4,h a6) (h x1,h z1) /\
            h(ec_psi2(r,a1,a2,a3,a4,a6) (x1,z1)) =
            ec_psi2(r',h a1,h a2,h a3,h a4,h a6) (h x1,h z1) /\
            h(ec_disc(r,a1,a2,a3,a4,a6)) =
            ec_disc(r',h a1,h a2,h a3,h a4,h a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_kummer0; ec_kummer1; ec_kummer2; ec_phi2; ec_psi2; ec_disc;
              ec_b2; ec_b4; ec_b6; ec_b8] THEN
  REPEAT CONJ_TAC THEN
  FIRST_ASSUM((fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []) o
    check (fun th -> can (term_match [] `ring_homomorphism(r,r') (h:A->B)`)
                         (concl th))));;

(* ------------------------------------------------------------------------- *)
(* Coprimality over F[t]: reduce modulo a maximal ideal, where the quotient  *)
(* is a field and the nondegeneracy results apply.                           *)
(* ------------------------------------------------------------------------- *)

let RING_COPRIME3_MAXIMAL = prove
 (`!r w0 w1 w2:A.
        w0 IN ring_carrier r /\ w1 IN ring_carrier r /\ w2 IN ring_carrier r /\
        (!j. maximal_ideal r j ==> ~(w0 IN j /\ w1 IN j /\ w2 IN j))
        ==> ring_coprime3 r (w0,w1,w2)`,
  REWRITE_TAC[ring_coprime3] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `d:A` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `d:A`] MAXIMAL_CONTAINING_IDEAL_EXISTS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ring_divides]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[RING_MULTIPLE_IN_IDEAL; MAXIMAL_IMP_RING_IDEAL]);;

let RING_COPRIME_MAXIMAL = prove
 (`!r w0 w1:A.
        w0 IN ring_carrier r /\ w1 IN ring_carrier r /\
        (!j. maximal_ideal r j ==> ~(w0 IN j /\ w1 IN j))
        ==> ring_coprime r (w0,w1)`,
  REWRITE_TAC[ring_coprime] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `d:A` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `d:A`] MAXIMAL_CONTAINING_IDEAL_EXISTS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ring_divides]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[RING_MULTIPLE_IN_IDEAL; MAXIMAL_IMP_RING_IDEAL]);;

let PID_COPRIME_NOT_IN_PROPER_IDEAL = prove
 (`!r a b:A j.
        PID r /\ ring_coprime r (a,b) /\ proper_ideal r j
        ==> ~(a IN j /\ b IN j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?x y:A. x IN ring_carrier r /\ y IN ring_carrier r /\
            ring_add r (ring_mul r a x) (ring_mul r b y) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEZOUT_RING_COPRIME; PID_IMP_BEZOUT_RING]; ALL_TAC] THEN
  UNDISCH_TAC `proper_ideal r (j:A->bool)` THEN REWRITE_TAC[PROPER_IDEAL] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
  ASM_SIMP_TAC[IN_RING_IDEAL_RMUL]);;

let EC_DISC_POLY_CONST = prove
 (`!f a1 a2 a3 a4 a6:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_disc(poly_ring f (:1),poly_const f a1,poly_const f a2,
                    poly_const f a3,poly_const f a4,poly_const f a6) =
            poly_const f (ec_disc(f,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `poly_ring (f:A ring) (:1)`;
                 `poly_const (f:A ring):A->(1->num)->A`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `a1:A`; `a1:A`; `a1:A`; `a1:A`] EC_KUMMER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN MESON_TAC[]);;

let RING_UNIT_HOMOMORPHIC_FIELD_NONZERO = prove
 (`!r k (h:A->B) u.
        ring_homomorphism(r,k) h /\ field k /\ ring_unit r u
        ==> ~(h u = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `u:A`]
    RING_UNIT_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[RING_UNIT_0] THEN ASM_MESON_TAC[FIELD_IMP_NONTRIVIAL_RING]);;

let EC_KUMMER_COPRIME = prove
 (`!f a1 a2 a3 a4 a6 (x1:(1->num)->A) z1 x2 z2.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ring_coprime (poly_ring f (:1)) (x1,z1) /\
        ring_coprime (poly_ring f (:1)) (x2,z2)
        ==> ring_coprime3 (poly_ring f (:1))
             (ec_kummer0 (poly_ring f (:1)) (x1,z1,x2,z2),
              ec_kummer1 (poly_ring f (:1),poly_const f a1,poly_const f a2,
                          poly_const f a3,poly_const f a4,poly_const f a6)
                         (x1,z1,x2,z2),
              ec_kummer2 (poly_ring f (:1),poly_const f a1,poly_const f a2,
                          poly_const f a3,poly_const f a4,poly_const f a6)
                         (x1,z1,x2,z2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = poly_ring (f:A ring) (:1)` THEN
  SUBGOAL_THEN
   `(x1:(1->num)->A) IN ring_carrier P /\ z1 IN ring_carrier P /\
    x2 IN ring_carrier P /\ z2 IN ring_carrier P /\
    poly_const f a1 IN ring_carrier P /\ poly_const f a2 IN ring_carrier P /\
    poly_const f a3 IN ring_carrier P /\ poly_const f a4 IN ring_carrier P /\
    poly_const f (a6:A) IN ring_carrier P /\ PID P`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    ASM_SIMP_TAC[POLY_CONST; IN_UNIV; PID_POLY_RING] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_coprime]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_COPRIME3_MAXIMAL THEN
  ASM_SIMP_TAC[EC_FORMS_IN_CARRIER; EC_KUMMER0_IN_CARRIER] THEN
  X_GEN_TAC `j:((1->num)->A)->bool` THEN DISCH_TAC THEN
  ABBREV_TAC `k = quotient_ring P (j:((1->num)->A)->bool)` THEN
  SUBGOAL_THEN `field(k:(((1->num)->A)->bool)ring) /\
                ring_homomorphism(P,k)
                  (ring_coset P (j:((1->num)->A)->bool)) /\
                ring_ideal P j /\ proper_ideal P j`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL;
                 RING_HOMOMORPHISM_RING_COSET; MAXIMAL_IMP_PROPER_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier P
        ==> (w IN j <=>
             ring_coset P j w = ring_0(k:(((1->num)->A)->bool)ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_FORMS_IN_CARRIER; EC_KUMMER0_IN_CARRIER] THEN
  MP_TAC(ISPECL [`P:((1->num)->A)ring`; `k:(((1->num)->A)->bool)ring`;
                 `ring_coset P (j:((1->num)->A)->bool)`;
                 `poly_const f (a1:A):(1->num)->A`;
                 `poly_const f (a2:A):(1->num)->A`;
                 `poly_const f (a3:A):(1->num)->A`;
                 `poly_const f (a4:A):(1->num)->A`;
                 `poly_const f (a6:A):(1->num)->A`;
                 `x1:(1->num)->A`; `z1:(1->num)->A`; `x2:(1->num)->A`;
                 `z2:(1->num)->A`] EC_KUMMER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `~(ec_disc(k,ring_coset P j (poly_const f a1),
              ring_coset P j (poly_const f a2),
              ring_coset P j (poly_const f a3),
              ring_coset P j (poly_const f a4),
              ring_coset P (j:((1->num)->A)->bool) (poly_const f (a6:A))) =
      ring_0 k)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      (match rhs(concl th) with
         Comb(Const("ec_disc",_),_) -> true | _ -> false))) THEN
    UNDISCH_TAC `poly_ring (f:A ring) (:1) = P` THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    ASM_SIMP_TAC[EC_DISC_POLY_CONST] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_FIELD_NONZERO THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
    ASM_REWRITE_TAC[RING_UNIT_POLY_CONST] THEN
    ASM_SIMP_TAC[FIELD_UNIT; EC_INVARIANTS_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:(((1->num)->A)->bool)ring`;
                 `ring_coset P (j:((1->num)->A)->bool) (poly_const f (a1:A))`;
                 `ring_coset P (j:((1->num)->A)->bool) (poly_const f (a2:A))`;
                 `ring_coset P (j:((1->num)->A)->bool) (poly_const f (a3:A))`;
                 `ring_coset P (j:((1->num)->A)->bool) (poly_const f (a4:A))`;
                 `ring_coset P (j:((1->num)->A)->bool) (poly_const f (a6:A))`;
                 `ring_coset P (j:((1->num)->A)->bool) x1`;
                 `ring_coset P (j:((1->num)->A)->bool) z1`;
                 `ring_coset P (j:((1->num)->A)->bool) x2`;
                 `ring_coset P (j:((1->num)->A)->bool) z2`]
    EC_KUMMER_NONDEGENERATE) THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier P
        ==> ring_coset P (j:((1->num)->A)->bool) w IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM((fun th -> ASM_SIMP_TAC[GSYM th]) o check (fun th ->
    can (term_match [] `!w:(1->num)->A. w IN ring_carrier P
                            ==> (w IN j <=> ring_coset P j w = y)`)
        (concl th))) THEN
  MP_TAC(ISPECL [`P:((1->num)->A)ring`; `x1:(1->num)->A`; `z1:(1->num)->A`;
                 `j:((1->num)->A)->bool`] PID_COPRIME_NOT_IN_PROPER_IDEAL) THEN
  MP_TAC(ISPECL [`P:((1->num)->A)ring`; `x2:(1->num)->A`; `z2:(1->num)->A`;
                 `j:((1->num)->A)->bool`] PID_COPRIME_NOT_IN_PROPER_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Degrees: the leading coefficients at 2 H1 + 2 H2 (resp. 4 H) are the      *)
(* forms evaluated at the leading coefficients, not all zero by the          *)
(* nondegeneracy over the base field.                                        *)
(* ------------------------------------------------------------------------- *)

let EC_KUMMER_DEGREE = prove
 (`!f a1 a2 a3 a4 a6 (x1:(1->num)->A) z1 x2 z2.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        x1 IN ring_carrier(poly_ring f (:1)) /\
        z1 IN ring_carrier(poly_ring f (:1)) /\
        x2 IN ring_carrier(poly_ring f (:1)) /\
        z2 IN ring_carrier(poly_ring f (:1)) /\
        ~(x1 = ring_0(poly_ring f (:1)) /\ z1 = ring_0(poly_ring f (:1))) /\
        ~(x2 = ring_0(poly_ring f (:1)) /\ z2 = ring_0(poly_ring f (:1)))
        ==> MAX (poly_deg f (ec_kummer0 (poly_ring f (:1)) (x1,z1,x2,z2)))
             (MAX (poly_deg f
                    (ec_kummer1 (poly_ring f (:1),poly_const f a1,
                                 poly_const f a2,poly_const f a3,
                                 poly_const f a4,poly_const f a6)
                                (x1,z1,x2,z2)))
                  (poly_deg f
                    (ec_kummer2 (poly_ring f (:1),poly_const f a1,
                                 poly_const f a2,poly_const f a3,
                                 poly_const f a4,poly_const f a6)
                                (x1,z1,x2,z2)))) =
            2 * MAX (poly_deg f x1) (poly_deg f z1) +
            2 * MAX (poly_deg f x2) (poly_deg f z2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `h1 = MAX (poly_deg f (x1:(1->num)->A))
                       (poly_deg f (z1:(1->num)->A))` THEN
  ABBREV_TAC `h2 = MAX (poly_deg f (x2:(1->num)->A))
                       (poly_deg f (z2:(1->num)->A))` THEN
  MAP_EVERY (fun (p,h) ->
    MP_TAC(ISPECL [`f:A ring`; h; p] POLY_LEAD_EXISTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC])
   [`x1:(1->num)->A`,`h1:num`; `z1:(1->num)->A`,`h1:num`;
    `x2:(1->num)->A`,`h2:num`; `z2:(1->num)->A`,`h2:num`] THEN
  MAP_EVERY (fun a ->
    MP_TAC(ISPECL [`f:A ring`; a] POLY_LEAD_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  SUBGOAL_THEN
   `poly_lead f (2 * h1 + 2 * h2)
     (ec_kummer0 (poly_ring f (:1)) (x1,z1,x2,z2))
     (ec_kummer0 f (coeff h1 x1,coeff h1 z1,coeff h2 x2,coeff h2 z2)) /\
    poly_lead f (2 * h1 + 2 * h2)
     (ec_kummer1 (poly_ring f (:1),poly_const f a1,poly_const f a2,
                  poly_const f a3,poly_const f a4,poly_const f a6)
                 (x1,z1,x2,z2))
     (ec_kummer1 (f,a1,a2,a3,a4,a6)
                 (coeff h1 x1,coeff h1 z1,coeff h2 x2,coeff h2 z2)) /\
    poly_lead f (2 * h1 + 2 * h2)
     (ec_kummer2 (poly_ring f (:1),poly_const f a1,poly_const f a2,
                  poly_const f a3,poly_const f a4,poly_const f a6)
                 (x1,z1,x2,z2))
     (ec_kummer2 (f,a1,a2,a3,a4,a6)
                 (coeff h1 x1,coeff h1 z1,coeff h2 x2,
                  coeff h2 (z2:(1->num)->A)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_kummer0; ec_kummer1; ec_kummer2;
                ec_b2; ec_b4; ec_b6; ec_b8] THEN
    REPEAT CONJ_TAC THEN POLY_LEAD_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff h1 (x1:(1->num)->A) IN ring_carrier f /\
    coeff h1 (z1:(1->num)->A) IN ring_carrier f /\
    coeff h2 (x2:(1->num)->A) IN ring_carrier f /\
    coeff h2 (z2:(1->num)->A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[POLY_LEAD_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `coeff h1 (x1:(1->num)->A)`; `coeff h1 (z1:(1->num)->A)`;
                 `coeff h2 (x2:(1->num)->A)`; `coeff h2 (z2:(1->num)->A)`]
    EC_KUMMER_NONDEGENERATE) THEN
  MP_TAC(ISPECL [`f:A ring`; `x1:(1->num)->A`; `z1:(1->num)->A`]
    POLY_LEAD_PAIR_NONZERO) THEN
  MP_TAC(ISPECL [`f:A ring`; `x2:(1->num)->A`; `z2:(1->num)->A`]
    POLY_LEAD_PAIR_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (can (term_match [] `poly_lead f (2 * h1 + 2 * h2) p (a:A)`) o
     concl))) THEN
  REWRITE_TAC[poly_lead] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM LE_ANTISYM;
     ARITH_RULE `MAX a (MAX b c) <= n <=> a <= n /\ b <= n /\ c <= n:num`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE
   `n <= MAX a (MAX b c) <=> n <= a \/ n <= b \/ n <= c:num`] THEN
  ASM_SMT_TAC[COEFF_NONZERO_LE_DEG; IN_POLY_RING_UNIV]);;

let EC_DUPLICATION_FORMS_IN_CARRIER = prove
 (`!r a1 a2 a3 a4 a6 x z:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x IN ring_carrier r /\ z IN ring_carrier r
        ==> ec_phi2(r,a1,a2,a3,a4,a6) (x,z) IN ring_carrier r /\
            ec_psi2(r,a1,a2,a3,a4,a6) (x,z) IN ring_carrier r`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_phi2; ec_psi2; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  RING_CARRIER_TAC);;

let EC_DUPLICATION_COPRIME = prove
 (`!f a1 a2 a3 a4 a6 (x:(1->num)->A) z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ring_coprime (poly_ring f (:1)) (x,z)
        ==> ring_coprime (poly_ring f (:1))
             (ec_phi2 (poly_ring f (:1),poly_const f a1,poly_const f a2,
                       poly_const f a3,poly_const f a4,poly_const f a6) (x,z),
              ec_psi2 (poly_ring f (:1),poly_const f a1,poly_const f a2,
                       poly_const f a3,poly_const f a4,
                       poly_const f a6) (x,z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = poly_ring (f:A ring) (:1)` THEN
  SUBGOAL_THEN
   `(x:(1->num)->A) IN ring_carrier P /\ z IN ring_carrier P /\
    poly_const f a1 IN ring_carrier P /\ poly_const f a2 IN ring_carrier P /\
    poly_const f a3 IN ring_carrier P /\ poly_const f a4 IN ring_carrier P /\
    poly_const f (a6:A) IN ring_carrier P /\ PID P`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    ASM_SIMP_TAC[POLY_CONST; IN_UNIV; PID_POLY_RING] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_coprime]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_COPRIME_MAXIMAL THEN
  ASM_SIMP_TAC[EC_DUPLICATION_FORMS_IN_CARRIER] THEN
  X_GEN_TAC `j:((1->num)->A)->bool` THEN DISCH_TAC THEN
  ABBREV_TAC `k = quotient_ring P (j:((1->num)->A)->bool)` THEN
  SUBGOAL_THEN `field(k:(((1->num)->A)->bool)ring) /\
                ring_homomorphism(P,k)
                  (ring_coset P (j:((1->num)->A)->bool)) /\
                ring_ideal P j /\ proper_ideal P j`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL;
                 RING_HOMOMORPHISM_RING_COSET; MAXIMAL_IMP_PROPER_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier P
        ==> (w IN j <=>
             ring_coset P j w = ring_0(k:(((1->num)->A)->bool)ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_DUPLICATION_FORMS_IN_CARRIER] THEN
  MP_TAC(ISPECL [`P:((1->num)->A)ring`; `k:(((1->num)->A)->bool)ring`;
                 `ring_coset P (j:((1->num)->A)->bool)`;
                 `poly_const f (a1:A):(1->num)->A`;
                 `poly_const f (a2:A):(1->num)->A`;
                 `poly_const f (a3:A):(1->num)->A`;
                 `poly_const f (a4:A):(1->num)->A`;
                 `poly_const f (a6:A):(1->num)->A`;
                 `x:(1->num)->A`; `z:(1->num)->A`; `x:(1->num)->A`;
                 `z:(1->num)->A`] EC_KUMMER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `~(ec_disc(k,ring_coset P j (poly_const f a1),
              ring_coset P j (poly_const f a2),
              ring_coset P j (poly_const f a3),
              ring_coset P j (poly_const f a4),
              ring_coset P (j:((1->num)->A)->bool) (poly_const f (a6:A))) =
      ring_0 k)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      (match rhs(concl th) with
         Comb(Const("ec_disc",_),_) -> true | _ -> false))) THEN
    UNDISCH_TAC `poly_ring (f:A ring) (:1) = P` THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    ASM_SIMP_TAC[EC_DISC_POLY_CONST] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_FIELD_NONZERO THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
    ASM_REWRITE_TAC[RING_UNIT_POLY_CONST] THEN
    ASM_SIMP_TAC[FIELD_UNIT; EC_INVARIANTS_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:(((1->num)->A)->bool)ring`;
                 `ring_coset P (j:((1->num)->A)->bool) (poly_const f (a1:A))`;
                 `ring_coset P (j:((1->num)->A)->bool) (poly_const f (a2:A))`;
                 `ring_coset P (j:((1->num)->A)->bool) (poly_const f (a3:A))`;
                 `ring_coset P (j:((1->num)->A)->bool) (poly_const f (a4:A))`;
                 `ring_coset P (j:((1->num)->A)->bool) (poly_const f (a6:A))`;
                 `ring_coset P (j:((1->num)->A)->bool) x`;
                 `ring_coset P (j:((1->num)->A)->bool) z`]
    EC_DUPLICATION_NONDEGENERATE) THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier P
        ==> ring_coset P (j:((1->num)->A)->bool) w IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM((fun th -> ASM_SIMP_TAC[GSYM th]) o check (fun th ->
    can (term_match [] `!w:(1->num)->A. w IN ring_carrier P
                            ==> (w IN j <=> ring_coset P j w = y)`)
        (concl th))) THEN
  MP_TAC(ISPECL [`P:((1->num)->A)ring`; `x:(1->num)->A`; `z:(1->num)->A`;
                 `j:((1->num)->A)->bool`] PID_COPRIME_NOT_IN_PROPER_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

let EC_DUPLICATION_DEGREE = prove
 (`!f a1 a2 a3 a4 a6 (x:(1->num)->A) z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        x IN ring_carrier(poly_ring f (:1)) /\
        z IN ring_carrier(poly_ring f (:1)) /\
        ~(x = ring_0(poly_ring f (:1)) /\ z = ring_0(poly_ring f (:1)))
        ==> MAX (poly_deg f
                  (ec_phi2 (poly_ring f (:1),poly_const f a1,poly_const f a2,
                            poly_const f a3,poly_const f a4,poly_const f a6)
                           (x,z)))
                (poly_deg f
                  (ec_psi2 (poly_ring f (:1),poly_const f a1,poly_const f a2,
                            poly_const f a3,poly_const f a4,poly_const f a6)
                           (x,z))) =
            4 * MAX (poly_deg f x) (poly_deg f z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `h = MAX (poly_deg f (x:(1->num)->A))
                      (poly_deg f (z:(1->num)->A))` THEN
  MAP_EVERY (fun p ->
    MP_TAC(ISPECL [`f:A ring`; `h:num`; p] POLY_LEAD_EXISTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC])
   [`x:(1->num)->A`; `z:(1->num)->A`] THEN
  MAP_EVERY (fun a ->
    MP_TAC(ISPECL [`f:A ring`; a] POLY_LEAD_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  SUBGOAL_THEN
   `poly_lead f (4 * h)
     (ec_phi2 (poly_ring f (:1),poly_const f a1,poly_const f a2,
               poly_const f a3,poly_const f a4,poly_const f a6) (x,z))
     (ec_phi2 (f,a1,a2,a3,a4,a6) (coeff h x,coeff h z)) /\
    poly_lead f (4 * h)
     (ec_psi2 (poly_ring f (:1),poly_const f a1,poly_const f a2,
               poly_const f a3,poly_const f a4,poly_const f a6) (x,z))
     (ec_psi2 (f,a1,a2,a3,a4,a6) (coeff h x,coeff h (z:(1->num)->A)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_phi2; ec_psi2; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    REPEAT CONJ_TAC THEN POLY_LEAD_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff h (x:(1->num)->A) IN ring_carrier f /\
    coeff h (z:(1->num)->A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[POLY_LEAD_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `coeff h (x:(1->num)->A)`; `coeff h (z:(1->num)->A)`]
    EC_DUPLICATION_NONDEGENERATE) THEN
  MP_TAC(ISPECL [`f:A ring`; `x:(1->num)->A`; `z:(1->num)->A`]
    POLY_LEAD_PAIR_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (can (term_match [] `poly_lead f (4 * h) p (a:A)`) o concl))) THEN
  REWRITE_TAC[poly_lead] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM LE_ANTISYM;
     ARITH_RULE `MAX a b <= n <=> a <= n /\ b <= n:num`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `n <= MAX a b <=> n <= a \/ n <= b:num`] THEN
  ASM_SMT_TAC[COEFF_NONZERO_LE_DEG; IN_POLY_RING_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer and duplication identities for points over a field: x(P+Q)     *)
(* and x(P-Q) are the roots of W0 Z^2 + W1 Z + W2 at (x(P),1,x(Q),1), and    *)
(* x(2P) psi_2(x,1) = phi_2(x,1) with psi_2(x,1) = (2y + a1 x + a3)^2.       *)
(* ------------------------------------------------------------------------- *)

let EC_KUMMER_POLY_IDENTITIES = prove
 (`!k a1 a2 a3 a4 a6 x1 y1 x2 y2:A.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        x1 IN ring_carrier k /\ y1 IN ring_carrier k /\
        x2 IN ring_carrier k /\ y2 IN ring_carrier k /\
        ring_add k (ring_pow k y1 2)
          (ring_add k (ring_mul k a1 (ring_mul k x1 y1)) (ring_mul k a3 y1)) =
        ring_add k (ring_pow k x1 3)
          (ring_add k (ring_mul k a2 (ring_pow k x1 2))
                      (ring_add k (ring_mul k a4 x1) a6)) /\
        ring_add k (ring_pow k y2 2)
          (ring_add k (ring_mul k a1 (ring_mul k x2 y2)) (ring_mul k a3 y2)) =
        ring_add k (ring_pow k x2 3)
          (ring_add k (ring_mul k a2 (ring_pow k x2 2))
                      (ring_add k (ring_mul k a4 x2) a6))
        ==> let d = ring_sub k x2 x1
            and y2' = ring_neg k
                       (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3))
            and s = ring_add k a2 (ring_add k x1 x2) in
            let n3 = ring_sub k
                      (ring_add k (ring_pow k (ring_sub k y2 y1) 2)
                         (ring_mul k a1 (ring_mul k d (ring_sub k y2 y1))))
                      (ring_mul k (ring_pow k d 2) s)
            and n4 = ring_sub k
                      (ring_add k (ring_pow k (ring_sub k y2' y1) 2)
                         (ring_mul k a1 (ring_mul k d (ring_sub k y2' y1))))
                      (ring_mul k (ring_pow k d 2) s) in
            ring_add k n3 n4 =
            ring_neg k (ec_kummer1(k,a1,a2,a3,a4,a6)
                          (x1,ring_1 k,x2,ring_1 k)) /\
            ring_mul k n3 n4 =
            ring_mul k (ring_pow k d 2)
                       (ec_kummer2(k,a1,a2,a3,a4,a6)
                          (x1,ring_1 k,x2,ring_1 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ec_kummer1; ec_kummer2; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  PURE_GEN_RING_TAC);;

let FIELD_SQUARE_DIV_LEMMA = prove
 (`!k d y a s:A.
        field k /\ d IN ring_carrier k /\ y IN ring_carrier k /\
        a IN ring_carrier k /\ s IN ring_carrier k /\ ~(d = ring_0 k)
        ==> ring_mul k (ring_pow k d 2)
              (ring_sub k (ring_add k (ring_pow k (ring_div k y d) 2)
                                      (ring_mul k a (ring_div k y d))) s) =
            ring_sub k (ring_add k (ring_pow k y 2)
                                   (ring_mul k a (ring_mul k d y)))
                       (ring_mul k (ring_pow k d 2) s)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let KUMMER_FINISH_LEMMA = prove
 (`!k d x3 x4 n3 n4 w1 w2:A.
        field k /\ d IN ring_carrier k /\ x3 IN ring_carrier k /\
        x4 IN ring_carrier k /\ n3 IN ring_carrier k /\ n4 IN ring_carrier k /\
        w1 IN ring_carrier k /\ w2 IN ring_carrier k /\ ~(d = ring_0 k) /\
        ring_add k n3 n4 = ring_neg k w1 /\
        ring_mul k n3 n4 = ring_mul k (ring_pow k d 2) w2
        ==> ring_mul k (ring_pow k d 2) x3 = n3
            ==> ring_mul k (ring_pow k d 2) x4 = n4
                ==> ring_mul k (ring_pow k d 2) (ring_mul k x3 x4) = w2 /\
                    ring_mul k (ring_pow k d 2) (ring_add k x3 x4) =
                    ring_neg k w1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    (rhs(concl th) = `n3:A` || rhs(concl th) = `n4:A`)))) THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN RING_TAC] THEN
  MATCH_MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
  EXISTS_TAC `ring_pow k d 2:A` THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_MUL;
               INTEGRAL_DOMAIN_POW_EQ_0; ARITH] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN RING_TAC);;

let EC_KUMMER_IDENTITY = prove
 (`!k a1 a2 a3 a4 a6 x1 y1 x2 y2 x3 y3 x4 y4:A.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ~(x1 = x2) /\
        ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3) /\
        ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1))
              (ec_neg(k,a1,a2,a3,a4,a6) (SOME(x2,y2))) = SOME(x4,y4)
        ==> ring_mul k (ec_kummer0 k (x1,ring_1 k,x2,ring_1 k))
                       (ring_mul k x3 x4) =
            ec_kummer2(k,a1,a2,a3,a4,a6) (x1,ring_1 k,x2,ring_1 k) /\
            ring_mul k (ec_kummer0 k (x1,ring_1 k,x2,ring_1 k))
                       (ring_add k x3 x4) =
            ring_neg k (ec_kummer1(k,a1,a2,a3,a4,a6)
                          (x1,ring_1 k,x2,ring_1 k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve; ec_neg; ec_add] THEN
  ASM_CASES_TAC `x1:A = x2` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_sub k x2 x1 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`]
    EC_KUMMER_POLY_IDENTITIES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(MP_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = t)))
   [`x3:A`; `x4:A`] THEN
  DISCH_THEN(fun th -> SUBST1_TAC th THEN ASSUME_TAC th) THEN
  DISCH_THEN(fun th -> SUBST1_TAC th THEN ASSUME_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k x2 (x1:A)`; `ring_sub k y2 (y1:A)`;
                 `a1:A`; `ring_add k a2 (ring_add k x1 (x2:A))`]
    FIELD_SQUARE_DIV_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k x2 (x1:A)`;
                 `ring_sub k (ring_neg k (ring_add k y2
                    (ring_add k (ring_mul k a1 x2) a3))) (y1:A)`;
                 `a1:A`; `ring_add k a2 (ring_add k x1 (x2:A))`]
    FIELD_SQUARE_DIV_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    DISCH_TAC] THEN
  REWRITE_TAC[ec_kummer0] THEN
  SUBGOAL_THEN
   `ring_pow k (ring_sub k (ring_mul k x1 (ring_1 k))
                           (ring_mul k (ring_1 k) x2)) 2 =
    ring_pow k (ring_sub k x2 x1) 2:A`
  SUBST1_TAC THENL [PURE_GEN_RING_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (term_match []
          `ring_mul k (ring_pow k (ring_sub k x2 x1) 2) (x:A) = y`)
        (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (term_match []
          `ring_mul k (ring_pow k (ring_sub k x2 x1) 2) (x:A) = y`)
        (concl th))) THEN
  MATCH_MP_TAC KUMMER_FINISH_LEMMA THEN
  ASM_SIMP_TAC[EC_FORMS_IN_CARRIER; RING_1] THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let EC_PSI2_SQUARE = prove
 (`!k a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> ec_psi2(k,a1,a2,a3,a4,a6) (x,ring_1 k) =
            ring_pow k (ring_add k (ring_mul k (ring_of_num k 2) y)
                                   (ring_add k (ring_mul k a1 x) a3)) 2`,
  REWRITE_TAC[ec_curve; ec_psi2; ec_b2; ec_b4; ec_b6] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN PURE_GEN_RING_TAC);;

let EC_DUPLICATION_IDENTITY = prove
 (`!k a1 a2 a3 a4 a6 x y x3 y3:A.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~(ring_add k (ring_mul k (ring_of_num k 2) y)
                     (ring_add k (ring_mul k a1 x) a3) = ring_0 k) /\
        ec_add(k,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y)) = SOME(x3,y3)
        ==> ring_mul k x3 (ec_psi2(k,a1,a2,a3,a4,a6) (x,ring_1 k)) =
            ec_phi2(k,a1,a2,a3,a4,a6) (x,ring_1 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] EC_PSI2_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC
   `ec_add(k,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x,y)) = SOME(x3:A,y3)` THEN
  REWRITE_TAC[ec_add] THEN
  SUBGOAL_THEN
   `~(ring_add k y (ring_add k y (ring_add k (ring_mul k a1 x) a3)) =
      ring_0 (k:A ring))`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `~(ring_add k (ring_mul k (ring_of_num k 2) y)
                    (ring_add k (ring_mul k a1 x) a3) =
                   ring_0 (k:A ring))` THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
    PURE_GEN_RING_TAC;
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_add k (ring_mul k (ring_of_num k 2) y)
                (ring_add k (ring_mul k a1 x) (a3:A))`;
    `ring_sub k
      (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
        (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a2 x)) a4))
      (ring_mul k a1 (y:A))`;
    `a1:A`; `ring_add k a2 (ring_add k x (x:A))`] FIELD_SQUARE_DIV_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `a = b /\ c = d ==> b = c ==> a = (d:A)`) THEN
  CONJ_TAC THENL [MATCH_MP_TAC RING_MUL_SYM THEN CONJ_TAC THEN
                  RING_CARRIER_TAC; ALL_TAC] THEN
  REWRITE_TAC[ec_phi2; ec_b4; ec_b6; ec_b8] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    type_of(lhs(concl th)) = `:A`)) THEN
  PURE_GEN_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Points over a field l containing F[t]: rationality and height, the        *)
(* lifting of the forms, and the duplication law d(2P) = 4 d(P).             *)
(* ------------------------------------------------------------------------- *)

let ec_rational = define
 `(ec_rational (f:A ring) (l:B ring) (iota:((1->num)->A)->B) NONE <=> T) /\
  (ec_rational f l iota (SOME(x,y:B)) <=> ratfun f l iota x)`;;

let ec_height = define
 `(ec_height (f:A ring) (l:B ring) (iota:((1->num)->A)->B) NONE = 0) /\
  (ec_height f l iota (SOME(x,y:B)) = ratfun_height f l iota x)`;;

let EC_FORMS_HOMOGENEOUS = prove
 (`!r a1 a2 a3 a4 a6 x z x1 z1 x2 z2 c d:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x IN ring_carrier r /\ z IN ring_carrier r /\
        x1 IN ring_carrier r /\ z1 IN ring_carrier r /\
        x2 IN ring_carrier r /\ z2 IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ec_phi2(r,a1,a2,a3,a4,a6) (ring_mul r c x,ring_mul r c z) =
            ring_mul r (ring_pow r c 4) (ec_phi2(r,a1,a2,a3,a4,a6) (x,z)) /\
            ec_psi2(r,a1,a2,a3,a4,a6) (ring_mul r c x,ring_mul r c z) =
            ring_mul r (ring_pow r c 4) (ec_psi2(r,a1,a2,a3,a4,a6) (x,z)) /\
            ec_kummer0 r (ring_mul r c x1,ring_mul r c z1,
                          ring_mul r d x2,ring_mul r d z2) =
            ring_mul r (ring_mul r (ring_pow r c 2) (ring_pow r d 2))
                       (ec_kummer0 r (x1,z1,x2,z2)) /\
            ec_kummer1(r,a1,a2,a3,a4,a6)
              (ring_mul r c x1,ring_mul r c z1,
               ring_mul r d x2,ring_mul r d z2) =
            ring_mul r (ring_mul r (ring_pow r c 2) (ring_pow r d 2))
                       (ec_kummer1(r,a1,a2,a3,a4,a6) (x1,z1,x2,z2)) /\
            ec_kummer2(r,a1,a2,a3,a4,a6)
              (ring_mul r c x1,ring_mul r c z1,
               ring_mul r d x2,ring_mul r d z2) =
            ring_mul r (ring_mul r (ring_pow r c 2) (ring_pow r d 2))
                       (ec_kummer2(r,a1,a2,a3,a4,a6) (x1,z1,x2,z2)) /\
            ec_kummer1(r,a1,a2,a3,a4,a6) (x,z,x,z) =
            ring_neg r (ec_psi2(r,a1,a2,a3,a4,a6) (x,z)) /\
            ec_kummer2(r,a1,a2,a3,a4,a6) (x,z,x,z) =
            ec_phi2(r,a1,a2,a3,a4,a6) (x,z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_INVARIANTS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_phi2; ec_psi2; ec_kummer0; ec_kummer1; ec_kummer2] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let EC_FORMS_LIFT = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (l:B ring) iota e1 e2 e3 e4 e6 x1 x2 a b c d.
        ring_homomorphism(poly_ring f (:1),l) iota /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        iota(poly_const f a1) = e1 /\ iota(poly_const f a2) = e2 /\
        iota(poly_const f a3) = e3 /\ iota(poly_const f a4) = e4 /\
        iota(poly_const f a6) = e6 /\
        a IN ring_carrier(poly_ring f (:1)) /\
        b IN ring_carrier(poly_ring f (:1)) /\
        c IN ring_carrier(poly_ring f (:1)) /\
        d IN ring_carrier(poly_ring f (:1)) /\
        x1 IN ring_carrier l /\ x2 IN ring_carrier l /\
        ring_mul l x1 (iota b) = iota a /\ ring_mul l x2 (iota d) = iota c
        ==> iota(ec_phi2(poly_ring f (:1),poly_const f a1,poly_const f a2,
                         poly_const f a3,poly_const f a4,poly_const f a6)
                        (a,b)) =
            ring_mul l (ring_pow l (iota b) 4)
                       (ec_phi2(l,e1,e2,e3,e4,e6) (x1,ring_1 l)) /\
            iota(ec_psi2(poly_ring f (:1),poly_const f a1,poly_const f a2,
                         poly_const f a3,poly_const f a4,poly_const f a6)
                        (a,b)) =
            ring_mul l (ring_pow l (iota b) 4)
                       (ec_psi2(l,e1,e2,e3,e4,e6) (x1,ring_1 l)) /\
            iota(ec_kummer0 (poly_ring f (:1)) (a,b,c,d)) =
            ring_mul l (ring_mul l (ring_pow l (iota b) 2)
                                   (ring_pow l (iota d) 2))
                       (ec_kummer0 l (x1,ring_1 l,x2,ring_1 l)) /\
            iota(ec_kummer1(poly_ring f (:1),poly_const f a1,poly_const f a2,
                            poly_const f a3,poly_const f a4,poly_const f a6)
                           (a,b,c,d)) =
            ring_mul l (ring_mul l (ring_pow l (iota b) 2)
                                   (ring_pow l (iota d) 2))
                       (ec_kummer1(l,e1,e2,e3,e4,e6)
                          (x1,ring_1 l,x2,ring_1 l)) /\
            iota(ec_kummer2(poly_ring f (:1),poly_const f a1,poly_const f a2,
                            poly_const f a3,poly_const f a4,poly_const f a6)
                           (a,b,c,d)) =
            ring_mul l (ring_mul l (ring_pow l (iota b) 2)
                                   (ring_pow l (iota d) 2))
                       (ec_kummer2(l,e1,e2,e3,e4,e6)
                          (x1,ring_1 l,x2,ring_1 l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring f (:1))
        ==> (iota:((1->num)->A)->B) p IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(poly_const f a1:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    poly_const f a2 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f a3 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f a4 IN ring_carrier(poly_ring f (:1)) /\
    poly_const f (a6:A) IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[POLY_CONST; IN_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `l:B ring`;
                 `iota:((1->num)->A)->B`;
                 `poly_const f (a1:A):(1->num)->A`;
                 `poly_const f (a2:A):(1->num)->A`;
                 `poly_const f (a3:A):(1->num)->A`;
                 `poly_const f (a4:A):(1->num)->A`;
                 `poly_const f (a6:A):(1->num)->A`;
                 `a:(1->num)->A`; `b:(1->num)->A`; `c:(1->num)->A`;
                 `d:(1->num)->A`] EC_KUMMER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(iota:((1->num)->A)->B) a = ring_mul l (iota b) x1 /\
    iota b = ring_mul l (iota b) (ring_1 l) /\
    iota c = ring_mul l (iota d) x2 /\
    iota d = ring_mul l (iota d) (ring_1 l)`
  (fun th -> ONCE_REWRITE_TAC[th]) THENL
   [REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      (rhs(concl th) = `(iota:((1->num)->A)->B) a` ||
       rhs(concl th) = `(iota:((1->num)->A)->B) c`)))) THEN
    ASM_SIMP_TAC[RING_MUL_RID] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `e1:B`; `e2:B`; `e3:B`; `e4:B`; `e6:B`;
                 `x1:B`; `ring_1 l:B`; `x1:B`; `ring_1 l:B`; `x2:B`;
                 `ring_1 l:B`; `(iota:((1->num)->A)->B) b`;
                 `(iota:((1->num)->A)->B) d`] EC_FORMS_HOMOGENEOUS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1] THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rhs(concl th)) &&
      mem (rhs(concl th)) [`e1:B`; `e2:B`; `e3:B`; `e4:B`; `e6:B`]))) THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[] THEN ASM_SIMP_TAC[RING_MUL_RID]]);;

let EC_HEIGHT_DOUBLE = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (l:B ring) (iota:((1->num)->A)->B)
    e1 e2 e3 e4 e6 x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        field l /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        iota(poly_const f a1) = e1 /\ iota(poly_const f a2) = e2 /\
        iota(poly_const f a3) = e3 /\ iota(poly_const f a4) = e4 /\
        iota(poly_const f a6) = e6 /\
        ec_curve(l,e1,e2,e3,e4,e6) (SOME(x,y)) /\
        ratfun f l iota x
        ==> ec_height f l iota
              (ec_add(l,e1,e2,e3,e4,e6) (SOME(x,y)) (SOME(x,y))) =
            4 * ratfun_height f l iota x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring f (:1))
        ==> (iota:((1->num)->A)->B) p IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e1:B) IN ring_carrier l /\ e2 IN ring_carrier l /\ e3 IN ring_carrier l /\
    e4 IN ring_carrier l /\ e6 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t -> FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = t)))
     [`e1:B`; `e2:B`; `e3:B`; `e4:B`; `e6:B`] THEN
    REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[POLY_CONST; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `x:B`]
    RATFUN_COPRIME_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->A` (X_CHOOSE_THEN `b:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(a:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    b IN ring_carrier(poly_ring f (:1)) /\
    (x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_COPRIME_IN_CARRIER; ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `x:B`;
                 `a:(1->num)->A`; `b:(1->num)->A`] RATFUN_HEIGHT_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `l:B ring`; `iota:((1->num)->A)->B`;
                 `e1:B`; `e2:B`; `e3:B`; `e4:B`; `e6:B`; `x:B`; `x:B`;
                 `a:(1->num)->A`; `b:(1->num)->A`; `a:(1->num)->A`;
                 `b:(1->num)->A`] EC_FORMS_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `a:(1->num)->A`; `b:(1->num)->A`] EC_DUPLICATION_COPRIME) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `a:(1->num)->A`; `b:(1->num)->A`] EC_DUPLICATION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Phi = ec_phi2 (poly_ring f (:1),poly_const f a1,poly_const f a2,
                   poly_const f a3,poly_const f a4,poly_const f a6)
                  (a:(1->num)->A,b)` THEN
  ABBREV_TAC
   `Psi = ec_psi2 (poly_ring f (:1),poly_const f a1,poly_const f a2,
                   poly_const f a3,poly_const f a4,poly_const f a6)
                  (a:(1->num)->A,b)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(iota:((1->num)->A)->B) Phi =
    ring_mul l (ring_pow l (iota b) 4)
               (ec_phi2(l,e1,e2,e3,e4,e6) (x,ring_1 l)) /\
    iota Psi =
    ring_mul l (ring_pow l (iota b) 4)
               (ec_psi2(l,e1,e2,e3,e4,e6) (x,ring_1 l))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Phi"; "Psi"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `e1:B`; `e2:B`; `e3:B`; `e4:B`; `e6:B`;
                 `x:B`; `y:B`] EC_PSI2_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Phi IN ring_carrier(poly_ring f (:1)) /\
                Psi IN ring_carrier(poly_ring (f:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Phi"; "Psi"] THEN
    MATCH_MP_TAC EC_DUPLICATION_FORMS_IN_CARRIER THEN
    ASM_SIMP_TAC[POLY_CONST; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((iota:((1->num)->A)->B) b = ring_0 l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_add l (ring_mul l (ring_of_num l 2) y)
               (ring_add l (ring_mul l e1 x) e3) = ring_0 (l:B ring)` THENL
  [(SUBGOAL_THEN
   `ec_add(l,e1,e2,e3,e4,e6) (SOME(x,y)) (SOME(x,y)) = NONE:(B#B)option`
  SUBST1_TAC THENL
   [REWRITE_TAC[EC_ADD_EQ_NONE] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
      check (fun th -> concl th = `ring_add l (ring_mul l (ring_of_num l 2) y)
               (ring_add l (ring_mul l e1 x) e3) = ring_0 (l:B ring)`)) THEN
    PURE_GEN_RING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ec_height] THEN
  SUBGOAL_THEN `Psi = ring_0(poly_ring (f:A ring) (:1))` SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `l:B ring`;
                   `iota:((1->num)->A)->B`; `Psi:(1->num)->A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH; RING_MUL_RZERO; RING_POW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `ring_coprime r (p:(1->num)->A,q)`) (concl th))) THEN
  REWRITE_TAC[RING_COPRIME_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `Phi:(1->num)->A`] POLY_DEG_UNIT) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `MAX a b = 4 * c`) (concl th))) THEN
  ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0] THEN ARITH_TAC);
   (SUBGOAL_THEN
   `?x3 y3. ec_add(l,e1,e2,e3,e4,e6) (SOME(x,y)) (SOME(x,y)) =
            SOME(x3,y3:B)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `ec_add(l,e1,e2,e3,e4,e6) (SOME(x,y)) (SOME(x:B,y))`
      (cases "option")) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    REWRITE_TAC[EC_ADD_EQ_NONE] THEN
    UNDISCH_TAC `~(ring_add l (ring_mul l (ring_of_num l 2) y)
                   (ring_add l (ring_mul l e1 x) e3) = ring_0 (l:B ring))` THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN PURE_GEN_RING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_height] THEN
  MP_TAC(ISPECL [`l:B ring`; `e1:B`; `e2:B`; `e3:B`; `e4:B`; `e6:B`;
                 `x:B`; `y:B`; `x3:B`; `y3:B`] EC_DUPLICATION_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x3:B) IN ring_carrier l` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `e1:B`; `e2:B`; `e3:B`; `e4:B`; `e6:B`;
                   `SOME(x:B,y:B)`; `SOME(x:B,y:B)`] EC_CURVE_ADD) THEN
    ASM_REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(iota:((1->num)->A)->B) b IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `x3:B`;
                 `Phi:(1->num)->A`; `Psi:(1->num)->A`]
    RATFUN_HEIGHT_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ec_psi2 (l,e1,e2,e3,e4,e6) (x,ring_1 l) IN ring_carrier l /\
                ec_phi2 (l,e1,e2,e3,e4,e6) (x:B,ring_1 l) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_DUPLICATION_FORMS_IN_CARRIER; RING_1]; ALL_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `l:B ring`;
                     `iota:((1->num)->A)->B`; `Psi:(1->num)->A`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_add l (ring_mul l (ring_of_num l 2) y)
                   (ring_add l (ring_mul l e1 x) e3) IN
        ring_carrier (l:B ring) /\
        (iota:((1->num)->A)->B) b IN ring_carrier l`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_POW; INTEGRAL_DOMAIN_POW_EQ_0; ARITH];
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM((fun th ->
          GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) o
        check (fun th -> is_eq(concl th) &&
               rhs(concl th) =
               `ec_phi2 (l,e1,e2,e3,e4,e6) (x:B,ring_1 l)`)) THEN
      PURE_GEN_RING_TAC];
    ASM_REWRITE_TAC[]])]);;

let RING_SCALE_QUADRATIC_LEMMA = prove
 (`!r c w0 w1 w2 s p:A.
        c IN ring_carrier r /\ w0 IN ring_carrier r /\
        w1 IN ring_carrier r /\ w2 IN ring_carrier r /\
        s IN ring_carrier r /\ p IN ring_carrier r /\
        ring_mul r w0 p = w2 /\ ring_mul r w0 s = ring_neg r w1
        ==> ring_mul r (ring_mul r c w0) p = ring_mul r c w2 /\
            ring_mul r (ring_mul r c w0) s = ring_neg r (ring_mul r c w1)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let EC_HEIGHT_KUMMER = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (l:B ring) (iota:((1->num)->A)->B)
    e1 e2 e3 e4 e6 x1 y1 x2 y2 x3 y3 x4 y4.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        field l /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        iota(poly_const f a1) = e1 /\ iota(poly_const f a2) = e2 /\
        iota(poly_const f a3) = e3 /\ iota(poly_const f a4) = e4 /\
        iota(poly_const f a6) = e6 /\
        ec_curve(l,e1,e2,e3,e4,e6) (SOME(x1,y1)) /\
        ec_curve(l,e1,e2,e3,e4,e6) (SOME(x2,y2)) /\
        ~(x1 = x2) /\
        ratfun f l iota x1 /\ ratfun f l iota x2 /\
        ec_add(l,e1,e2,e3,e4,e6) (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3) /\
        ec_add(l,e1,e2,e3,e4,e6) (SOME(x1,y1))
              (ec_neg(l,e1,e2,e3,e4,e6) (SOME(x2,y2))) = SOME(x4,y4) /\
        ratfun f l iota x3 /\ ratfun f l iota x4
        ==> ratfun_height f l iota x3 + ratfun_height f l iota x4 =
            2 * ratfun_height f l iota x1 + 2 * ratfun_height f l iota x2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring f (:1))
        ==> (iota:((1->num)->A)->B) p IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e1:B) IN ring_carrier l /\ e2 IN ring_carrier l /\ e3 IN ring_carrier l /\
    e4 IN ring_carrier l /\ e6 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t -> FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = t)))
     [`e1:B`; `e2:B`; `e3:B`; `e4:B`; `e6:B`] THEN
    REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[POLY_CONST; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `x1:B`]
    RATFUN_COPRIME_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->A` (X_CHOOSE_THEN `b:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `x2:B`]
    RATFUN_COPRIME_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(1->num)->A` (X_CHOOSE_THEN `d:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(a:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    b IN ring_carrier(poly_ring f (:1)) /\
    c IN ring_carrier(poly_ring f (:1)) /\
    d IN ring_carrier(poly_ring f (:1)) /\
    (x1:B) IN ring_carrier l /\ (y1:B) IN ring_carrier l /\
    (x2:B) IN ring_carrier l /\ (y2:B) IN ring_carrier l /\
    (x3:B) IN ring_carrier l /\ (x4:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_COPRIME_IN_CARRIER; ec_curve; ratfun]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `x1:B`;
                 `a:(1->num)->A`; `b:(1->num)->A`] RATFUN_HEIGHT_COPRIME) THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `x2:B`;
                 `c:(1->num)->A`; `d:(1->num)->A`] RATFUN_HEIGHT_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `a:(1->num)->A`; `b:(1->num)->A`; `c:(1->num)->A`;
                 `d:(1->num)->A`] EC_KUMMER_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RATFUN_GAUSS_HEIGHT THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EC_KUMMER_COPRIME THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `l:B ring`; `iota:((1->num)->A)->B`;
                 `e1:B`; `e2:B`; `e3:B`; `e4:B`; `e6:B`; `x1:B`; `x2:B`;
                 `a:(1->num)->A`; `b:(1->num)->A`; `c:(1->num)->A`;
                 `d:(1->num)->A`] EC_FORMS_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `e1:B`; `e2:B`; `e3:B`; `e4:B`; `e6:B`;
                 `x1:B`; `y1:B`; `x2:B`; `y2:B`;
                 `x3:B`; `y3:B`; `x4:B`; `y4:B`]
    EC_KUMMER_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_SCALE_QUADRATIC_LEMMA THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[EC_FORMS_IN_CARRIER; EC_KUMMER0_IN_CARRIER; RING_1;
               RING_MUL; RING_ADD; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The exact parallelogram law d(P+Q) + d(P-Q) = 2 d(P) + 2 d(Q) for points  *)
(* of a constant curve over l whose relevant x-coordinates are rational.     *)
(* ------------------------------------------------------------------------- *)

let EC_HEIGHT_NEG = prove
 (`!(f:A ring) (l:B ring) iota e1 e2 e3 e4 e6 q.
        ec_height f l iota (ec_neg(l,e1,e2,e3,e4,e6) q) =
        ec_height f l iota q`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg; ec_height]);;

let EC_RATIONAL_NEG = prove
 (`!(f:A ring) (l:B ring) iota e1 e2 e3 e4 e6 q.
        ec_rational f l iota (ec_neg(l,e1,e2,e3,e4,e6) q) <=>
        ec_rational f l iota q`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg; ec_rational]);;

let EC_PARALLELOGRAM = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (l:B ring) (iota:((1->num)->A)->B)
    e1 e2 e3 e4 e6 p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        field l /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        iota(poly_const f a1) = e1 /\ iota(poly_const f a2) = e2 /\
        iota(poly_const f a3) = e3 /\ iota(poly_const f a4) = e4 /\
        iota(poly_const f a6) = e6 /\
        ec_curve(l,e1,e2,e3,e4,e6) p /\ ec_curve(l,e1,e2,e3,e4,e6) q /\
        ec_rational f l iota p /\ ec_rational f l iota q /\
        ec_rational f l iota (ec_add(l,e1,e2,e3,e4,e6) p q) /\
        ec_rational f l iota
          (ec_add(l,e1,e2,e3,e4,e6) p (ec_neg(l,e1,e2,e3,e4,e6) q))
        ==> ec_height f l iota (ec_add(l,e1,e2,e3,e4,e6) p q) +
            ec_height f l iota
              (ec_add(l,e1,e2,e3,e4,e6) p (ec_neg(l,e1,e2,e3,e4,e6) q)) =
            2 * ec_height f l iota p + 2 * ec_height f l iota q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `p:(B#B)option = NONE` THENL
   [ASM_REWRITE_TAC[ec_add; EC_HEIGHT_NEG; ec_height] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `q:(B#B)option = NONE` THENL
   [ASM_REWRITE_TAC[ec_add; ec_neg; ec_height] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `p:(B#B)option` (cases "option")) THEN
  MP_TAC(ISPEC `q:(B#B)option` (cases "option")) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:B` (X_CHOOSE_THEN `y2:B` SUBST_ALL_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:B` (X_CHOOSE_THEN `y1:B` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_rational]) THEN
  REWRITE_TAC[ec_height] THEN
  ASM_CASES_TAC `x1:B = x2` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(ISPECL [`l:B ring`; `e1:B`; `e2:B`; `e3:B`; `e4:B`; `e6:B`;
                   `x1:B`; `y1:B`; `y2:B`] EC_CURVE_SAME_X) THEN
    SUBGOAL_THEN
     `(e1:B) IN ring_carrier l /\ e2 IN ring_carrier l /\
      e3 IN ring_carrier l /\ e4 IN ring_carrier l /\ e6 IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY (fun t -> FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = t)))
       [`e1:B`; `e2:B`; `e3:B`; `e4:B`; `e6:B`] THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
                  GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
      ASM_SIMP_TAC[POLY_CONST; IN_UNIV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `e1:B`; `e2:B`; `e3:B`; `e4:B`; `e6:B`;
                     `SOME(x1:B,y1:B)`] EC_ADD_NEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[ec_height] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `l:B ring`; `iota:((1->num)->A)->B`;
                     `e1:B`; `e2:B`; `e3:B`; `e4:B`; `e6:B`; `x1:B`; `y1:B`]
        EC_HEIGHT_DOUBLE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
      SUBGOAL_THEN `ec_add(l,e1,e2,e3,e4,e6) (SOME(x1,y1)) (SOME(x1,y2)) =
                    NONE:(B#B)option`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[EC_ADD_EQ_NONE]; ALL_TAC] THEN
      SUBGOAL_THEN `ec_neg(l,e1,e2,e3,e4,e6) (SOME(x1,y2)) = SOME(x1,y1:B)`
      SUBST1_TAC THENL
       [REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN SPLIT_ASSUM_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
          rhs(concl th) = `ring_0(l:B ring)`)) THEN
        PURE_GEN_RING_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[ec_height] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `l:B ring`; `iota:((1->num)->A)->B`;
                     `e1:B`; `e2:B`; `e3:B`; `e4:B`; `e6:B`; `x1:B`; `y1:B`]
        EC_HEIGHT_DOUBLE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x3 y3. ec_add(l,e1,e2,e3,e4,e6) (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME(x3,y3:B)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `ec_add(l,e1,e2,e3,e4,e6) (SOME(x1,y1)) (SOME(x2:B,y2))`
      (cases "option")) THEN
    ASM_REWRITE_TAC[EXISTS_PAIR_THM; EC_ADD_EQ_NONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x4 y4. ec_add(l,e1,e2,e3,e4,e6) (SOME(x1,y1))
              (ec_neg(l,e1,e2,e3,e4,e6) (SOME(x2,y2))) = SOME(x4,y4:B)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `ec_add(l,e1,e2,e3,e4,e6) (SOME(x1,y1))
                   (ec_neg(l,e1,e2,e3,e4,e6) (SOME(x2:B,y2)))`
      (cases "option")) THEN
    ASM_REWRITE_TAC[EXISTS_PAIR_THM; ec_neg; EC_ADD_EQ_NONE];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_rational]) THEN
  ASM_REWRITE_TAC[ec_height] THEN
  MATCH_MP_TAC EC_HEIGHT_KUMMER THEN
  MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                        `e1:B`; `e2:B`; `e3:B`; `e4:B`; `e6:B`;
                        `y1:B`; `y2:B`; `y3:B`; `y4:B`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ec_rational f l (iota:((1->num)->A)->B)
                 (ec_add(l,e1,e2,e3,e4,e6) (SOME(x1,y1)) (SOME(x2,y2)))` THEN
  UNDISCH_TAC `ec_rational f l (iota:((1->num)->A)->B)
                 (ec_add(l,e1,e2,e3,e4,e6) (SOME(x1,y1))
                   (ec_neg(l,e1,e2,e3,e4,e6) (SOME(x2,y2))))` THEN
  ASM_REWRITE_TAC[ec_rational] THEN SIMP_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_echeight_iface;;
type_invention_error := ellport_echeight_tie;;
