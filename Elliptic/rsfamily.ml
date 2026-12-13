(* ========================================================================= *)
(* The Rubin-Silverberg family, part 1: the algebra of the icosahedron       *)
(* behind the 3-5 switch.                                                    *)
(*                                                                           *)
(*   the Klein forms V, H, T and their homogeneous versions, Klein's         *)
(*   identity T^2 - H^3 = 1728 V^5 (RS_KLEIN_IDENTITY) and the Klein curve   *)
(*   y^2 = x^3 - (H(u)/48) x + T(u)/864 with discriminant -V(u)^5            *)
(*   (RS_KLEIN_CURVE_DISC) and the point (rs_klein_x u, rs_klein_y u)        *)
(*   (RS_KLEIN_Y_SQ)                                                         *)
(*   Klein data u0 for y^2 = x^3 + a x + b (rs_klein_datum): existence over  *)
(*   an algebraically closed field (RS_KLEIN_DATUM_EXISTS), H(u0), T(u0)     *)
(*   nonzero, and an integer l with VHom(beta + l u0, gamma + l) nonzero     *)
(*   (RS_INT_KLEIN_VHOM_NZ)                                                  *)
(*   the icosahedral symmetries icoS, icoT, icoU and their products          *)
(*   (RS_ICO_SYMMETRY_S/_T/_U/_MUL), with the atoms identities of icoU       *)
(*   the 5-torsion sections: (rs_klein_x w, rs_klein_y w) has order 5 when   *)
(*   w^5 = u^5 (RS_KLEIN_POINT_ORDER_FIVE), and the sections at u and z u    *)
(*   are independent (RS_KLEIN_SECTIONS_INDEPENDENT)                         *)
(*   the family rs_member a b u0 l t: isomorphic to the Klein curve at       *)
(*   rs_num/rs_den (RS_KLEIN_CURVE_COV), with the transported sections of    *)
(*   order 5, independent (RS_MEMBER_POINT_ORDER_FIVE,                       *)
(*   RS_MEMBER_SECTIONS_INDEPENDENT); the member at t = 0 is y^2 = x^3 + a x *)
(*   + b (RS_MEMBER_ZERO)                                                    *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecmorph.ml";;
needs "Elliptic/hasse.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_rsfamily_iface = !the_interface;;
let ellport_rsfamily_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Definitions. Matrices are 4-tuples (g00,g01,g10,g11); curves are         *)
(* coefficient tuples, so ec_curve, ec_group and ec_disc apply to           *)
(* rs_klein_curve k u and to rs_member k a b u0 l t directly.               *)
(* ------------------------------------------------------------------------- *)

let rs_klein_v = new_definition
 `rs_klein_v (k:A ring) (u:A) =
        ring_mul k u
         (ring_sub k (ring_add k (ring_pow k u 10)
                       (ring_mul k (ring_of_num k 11) (ring_pow k u 5)))
           (ring_1 k))`;;

let rs_klein_h = new_definition
 `rs_klein_h (k:A ring) (u:A) =
        ring_add k
         (ring_add k
           (ring_add k (ring_sub k (ring_pow k u 20)
                         (ring_mul k (ring_of_num k 228) (ring_pow k u 15)))
             (ring_mul k (ring_of_num k 494) (ring_pow k u 10)))
           (ring_mul k (ring_of_num k 228) (ring_pow k u 5)))
         (ring_1 k)`;;

let rs_klein_t = new_definition
 `rs_klein_t (k:A ring) (u:A) =
        ring_add k
         (ring_sub k
           (ring_sub k
             (ring_sub k (ring_add k (ring_pow k u 30)
                           (ring_mul k (ring_of_num k 522) (ring_pow k u 25)))
               (ring_mul k (ring_of_num k 10005) (ring_pow k u 20)))
             (ring_mul k (ring_of_num k 10005) (ring_pow k u 10)))
           (ring_mul k (ring_of_num k 522) (ring_pow k u 5)))
         (ring_1 k)`;;

let rs_klein_vhom = new_definition
 `rs_klein_vhom (k:A ring) (n:A) (d:A) =
        ring_mul k (ring_mul k n d)
         (ring_sub k (ring_add k (ring_pow k n 10)
                       (ring_mul k (ring_of_num k 11)
                         (ring_mul k (ring_pow k n 5) (ring_pow k d 5))))
           (ring_pow k d 10))`;;

let rs_klein_hhom = new_definition
 `rs_klein_hhom (k:A ring) (n:A) (d:A) =
        ring_add k
         (ring_add k
           (ring_add k (ring_sub k (ring_pow k n 20)
                         (ring_mul k (ring_of_num k 228)
                           (ring_mul k (ring_pow k n 15) (ring_pow k d 5))))
             (ring_mul k (ring_of_num k 494)
               (ring_mul k (ring_pow k n 10) (ring_pow k d 10))))
           (ring_mul k (ring_of_num k 228)
             (ring_mul k (ring_pow k n 5) (ring_pow k d 15))))
         (ring_pow k d 20)`;;

let rs_klein_thom = new_definition
 `rs_klein_thom (k:A ring) (n:A) (d:A) =
        ring_add k
         (ring_sub k
           (ring_sub k
             (ring_sub k (ring_add k (ring_pow k n 30)
                           (ring_mul k (ring_of_num k 522)
                             (ring_mul k (ring_pow k n 25) (ring_pow k d 5))))
               (ring_mul k (ring_of_num k 10005)
                 (ring_mul k (ring_pow k n 20) (ring_pow k d 10))))
             (ring_mul k (ring_of_num k 10005)
               (ring_mul k (ring_pow k n 10) (ring_pow k d 20))))
           (ring_mul k (ring_of_num k 522)
             (ring_mul k (ring_pow k n 5) (ring_pow k d 25))))
         (ring_pow k d 30)`;;

(* rs_klein_curve k u: y^2 = x^3 - (H(u)/48) x + T(u)/864, as a coefficient  *)
(* tuple (k,a1,a2,a3,a4,a6).                                                 *)
let rs_klein_curve = new_definition
 `rs_klein_curve (k:A ring) (u:A) =
        (k,ring_0 k,ring_0 k,ring_0 k,
         ring_div k (ring_neg k (rs_klein_h k u)) (ring_of_num k 48),
         ring_div k (rs_klein_t k u) (ring_of_num k 864))`;;

let rs_klein_x = new_definition
 `rs_klein_x (k:A ring) (u:A) =
        ring_div k
         (ring_add k
           (ring_add k
             (ring_add k
               (ring_add k
                 (ring_add k
                   (ring_add k
                     (ring_add k
                       (ring_sub k (ring_add k (ring_pow k u 10)
                                     (ring_mul k (ring_of_num k 12)
                                       (ring_pow k u 8)))
                         (ring_mul k (ring_of_num k 12) (ring_pow k u 7)))
                       (ring_mul k (ring_of_num k 24) (ring_pow k u 6)))
                     (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                   (ring_mul k (ring_of_num k 60) (ring_pow k u 4)))
                 (ring_mul k (ring_of_num k 36) (ring_pow k u 3)))
               (ring_mul k (ring_of_num k 24) (ring_pow k u 2)))
             (ring_mul k (ring_of_num k 12) u))
           (ring_1 k))
         (ring_of_num k 12)`;;

let rs_klein_y = new_definition
 `rs_klein_y (k:A ring) (u:A) =
        ring_div k
         (ring_add k
           (ring_add k
             (ring_add k
               (ring_add k
                 (ring_add k
                   (ring_add k
                     (ring_add k
                       (ring_add k
                         (ring_add k
                           (ring_add k (ring_add k (ring_pow k u 13)
                                         (ring_pow k u 12))
                             (ring_mul k (ring_of_num k 4) (ring_pow k u 11)))
                           (ring_mul k (ring_of_num k 5) (ring_pow k u 9)))
                         (ring_mul k (ring_of_num k 6) (ring_pow k u 8)))
                       (ring_mul k (ring_of_num k 21) (ring_pow k u 7)))
                     (ring_mul k (ring_of_num k 29) (ring_pow k u 6)))
                   (ring_mul k (ring_of_num k 25) (ring_pow k u 5)))
                 (ring_mul k (ring_of_num k 15) (ring_pow k u 4)))
               (ring_mul k (ring_of_num k 9) (ring_pow k u 3)))
             (ring_mul k (ring_of_num k 4) (ring_pow k u 2)))
           u)
         (ring_of_num k 2)`;;

let rs_beta = new_definition
 `rs_beta (k:A ring) (u:A) =
        ring_div k
         (ring_mul k (rs_klein_t k u)
           (ring_sub k
             (ring_sub k (ring_sub k (ring_mul k (ring_of_num k 57)
                                       (ring_pow k u 15))
                           (ring_mul k (ring_of_num k 247) (ring_pow k u 10)))
               (ring_mul k (ring_of_num k 171) (ring_pow k u 5)))
             (ring_1 k)))
         (ring_mul k (ring_mul k (ring_of_num k 144) (ring_pow k u 4))
           (ring_pow k
             (ring_sub k (ring_add k (ring_pow k u 10)
                           (ring_mul k (ring_of_num k 11) (ring_pow k u 5)))
               (ring_1 k))
             4))`;;

let rs_gamma = new_definition
 `rs_gamma (k:A ring) (u:A) =
        ring_div k
         (ring_mul k (rs_klein_t k u)
           (ring_add k
             (ring_add k (ring_sub k (ring_pow k u 15)
                           (ring_mul k (ring_of_num k 171) (ring_pow k u 10)))
               (ring_mul k (ring_of_num k 247) (ring_pow k u 5)))
             (ring_of_num k 57)))
         (ring_mul k (ring_of_num k 144)
           (ring_pow k
             (ring_sub k (ring_add k (ring_pow k u 10)
                           (ring_mul k (ring_of_num k 11) (ring_pow k u 5)))
               (ring_1 k))
             4))`;;

let rs_num = new_definition
 `rs_num (k:A ring) (u0:A) (l:A) (t:A) =
        ring_add k (ring_mul k (ring_add k (rs_beta k u0) (ring_mul k l u0)) t)
         u0`;;

let rs_den = new_definition
 `rs_den (k:A ring) (u0:A) (l:A) (t:A) =
        ring_add k (ring_mul k (ring_add k (rs_gamma k u0) l) t) (ring_1 k)`;;

(* rs_family_a k a u0 l t = a HHom(rs_num, rs_den) / H(u0).                  *)
let rs_family_a = new_definition
 `rs_family_a (k:A ring) (a:A) (u0:A) (l:A) (t:A) =
        ring_div k (ring_mul k a (rs_klein_hhom k (rs_num k u0 l t)
                                   (rs_den k u0 l t)))
         (rs_klein_h k u0)`;;

let rs_family_b = new_definition
 `rs_family_b (k:A ring) (b:A) (u0:A) (l:A) (t:A) =
        ring_div k (ring_mul k b (rs_klein_thom k (rs_num k u0 l t)
                                   (rs_den k u0 l t)))
         (rs_klein_t k u0)`;;

(* rs_member k a b u0 l t: y^2 = x^3 + rs_family_a x + rs_family_b.          *)
let rs_member = new_definition
 `rs_member (k:A ring) (a:A) (b:A) (u0:A) (l:A) (t:A) =
        (k,ring_0 k,ring_0 k,ring_0 k,rs_family_a k a u0 l t,
         rs_family_b k b u0 l t)`;;

(* rs_klein_datum k a b u0: H(u0)^3 (4 a^3 + 27 b^2) + 6912 a^3 V(u0)^5 = 0  *)
(* and V(u0) <> 0.                                                           *)
let rs_klein_datum = new_definition
 `rs_klein_datum (k:A ring) (a:A) (b:A) (u0:A) <=>
        ring_add k
         (ring_mul k (ring_pow k (rs_klein_h k u0) 3)
           (ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
             (ring_mul k (ring_of_num k 27) (ring_pow k b 2))))
         (ring_mul k (ring_mul k (ring_of_num k 6912) (ring_pow k a 3))
           (ring_pow k (rs_klein_v k u0) 5)) = ring_0 k /\
        ~(rs_klein_v k u0 = ring_0 k)`;;

(* rs_moeb k g u = (g00 u + g01) / (g10 u + g11), for the matrix             *)
(* [[g00, g01], [g10, g11]] written as the tuple (g00,g01,g10,g11).          *)
let rs_moeb = new_definition
 `rs_moeb (k:A ring) (g00:A,g01:A,g10:A,g11:A) (u:A) =
        ring_div k (ring_add k (ring_mul k g00 u) g01)
         (ring_add k (ring_mul k g10 u) g11)`;;

(* The product of 2 x 2 matrices written as tuples.                          *)
let rs_mat_mul = new_definition
 `rs_mat_mul (k:A ring)
         (g00:A,g01:A,g10:A,g11:A)
         (h00:A,h01:A,h10:A,h11:A) =
        (ring_add k (ring_mul k g00 h00) (ring_mul k g01 h10),
         ring_add k (ring_mul k g00 h01) (ring_mul k g01 h11),
         ring_add k (ring_mul k g10 h00) (ring_mul k g11 h10),
         ring_add k (ring_mul k g10 h01) (ring_mul k g11 h11))`;;

let rs_sqrt_five = new_definition
 `rs_sqrt_five (k:A ring) (z:A) =
        ring_sub k (ring_sub k (ring_add k z (ring_pow k z 4))
                     (ring_pow k z 2))
         (ring_pow k z 3)`;;

let rs_ico_s = new_definition
 `rs_ico_s (k:A ring) (z:A) =
        (ring_pow k z 3,ring_0 k,ring_0 k,ring_pow k z 2)`;;

let rs_ico_t = new_definition
 `rs_ico_t (k:A ring) =
        (ring_0 k,ring_1 k,ring_neg k (ring_1 k),ring_0 k)`;;

let rs_ico_u = new_definition
 `rs_ico_u (k:A ring) (z:A) =
        (ring_mul k (ring_inv k (rs_sqrt_five k z))
          (ring_neg k (ring_sub k z (ring_pow k z 4))),
         ring_mul k (ring_inv k (rs_sqrt_five k z))
          (ring_sub k (ring_pow k z 2) (ring_pow k z 3)),
         ring_mul k (ring_inv k (rs_sqrt_five k z))
          (ring_sub k (ring_pow k z 2) (ring_pow k z 3)),
         ring_mul k (ring_inv k (rs_sqrt_five k z))
          (ring_sub k z (ring_pow k z 4)))`;;

(* rs_ico_symmetry k g: determinant 1, the three Klein forms invariant, and  *)
(* transformed by g under the Moebius action of g.                           *)
let rs_ico_symmetry = new_definition
 `rs_ico_symmetry (k:A ring) (g00:A,g01:A,g10:A,g11:A) <=>
        g00 IN ring_carrier k /\
        g01 IN ring_carrier k /\
        g10 IN ring_carrier k /\
        g11 IN ring_carrier k /\
        ring_sub k (ring_mul k g00 g11) (ring_mul k g01 g10) = ring_1 k /\
        (!n d. n IN ring_carrier k /\ d IN ring_carrier k ==>
         rs_klein_vhom k (ring_add k (ring_mul k g00 n) (ring_mul k g01 d))
          (ring_add k (ring_mul k g10 n)
            (ring_mul k g11 d)) = rs_klein_vhom k n d) /\
        (!n d. n IN ring_carrier k /\ d IN ring_carrier k ==>
         rs_klein_hhom k (ring_add k (ring_mul k g00 n) (ring_mul k g01 d))
          (ring_add k (ring_mul k g10 n)
            (ring_mul k g11 d)) = rs_klein_hhom k n d) /\
        (!n d. n IN ring_carrier k /\ d IN ring_carrier k ==>
         rs_klein_thom k (ring_add k (ring_mul k g00 n) (ring_mul k g01 d))
          (ring_add k (ring_mul k g10 n)
            (ring_mul k g11 d)) = rs_klein_thom k n d) /\
        (!u. u IN ring_carrier k /\
         ~(rs_klein_v k u = ring_0 k) /\
         ~(ring_add k (ring_mul k g10 u) g11 = ring_0 k) ==>
         ring_mul k (ring_add k (ring_mul k g10 u) g11)
          (rs_beta k (rs_moeb k (g00,g01,g10,g11) u)) =
         ring_add k (ring_mul k g00 (rs_beta k u))
          (ring_mul k g01 (rs_gamma k u)) /\
         ring_mul k (ring_add k (ring_mul k g10 u) g11)
          (rs_gamma k (rs_moeb k (g00,g01,g10,g11) u)) =
         ring_add k (ring_mul k g10 (rs_beta k u))
          (ring_mul k g11 (rs_gamma k u)))`;;

(* ------------------------------------------------------------------------- *)
(* Klein forms and the Klein curve.                                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The forms at d = 1 and Klein's identity (pure ring identities).           *)
(* ------------------------------------------------------------------------- *)

let RS_KLEIN_VHOM_ONE = prove
 (`!(k:A ring) n.
        n IN ring_carrier k
        ==> rs_klein_vhom k n (ring_1 k) = rs_klein_v k n`,
  REWRITE_TAC[rs_klein_vhom; rs_klein_v] THEN RING_TAC);;

let RS_KLEIN_HHOM_ONE = prove
 (`!(k:A ring) n.
        n IN ring_carrier k
        ==> rs_klein_hhom k n (ring_1 k) = rs_klein_h k n`,
  REWRITE_TAC[rs_klein_hhom; rs_klein_h] THEN RING_TAC);;

let RS_KLEIN_THOM_ONE = prove
 (`!(k:A ring) n.
        n IN ring_carrier k
        ==> rs_klein_thom k n (ring_1 k) = rs_klein_t k n`,
  REWRITE_TAC[rs_klein_thom; rs_klein_t] THEN RING_TAC);;

let RS_KLEIN_IDENTITY = prove
 (`!(k:A ring) u.
        u IN ring_carrier k
        ==> ring_sub k (ring_pow k (rs_klein_t k u) 2)
             (ring_pow k (rs_klein_h k u) 3) =
            ring_mul k (ring_of_num k 1728) (ring_pow k (rs_klein_v k u) 5)`,
  REWRITE_TAC[rs_klein_t; rs_klein_h; rs_klein_v] THEN RING_TAC);;

let KLF_FORMS_CARRIER = prove
 (`!(k:A ring) u.
        u IN ring_carrier k
        ==> rs_klein_v k u IN ring_carrier k /\
            rs_klein_h k u IN ring_carrier k /\
            rs_klein_t k u IN ring_carrier k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rs_klein_v; rs_klein_h; rs_klein_t] THEN RING_CARRIER_TAC);;

let KLF_BETA_GAMMA_CARRIER = prove
 (`!(k:A ring) u.
        u IN ring_carrier k
        ==> rs_beta k u IN ring_carrier k /\ rs_gamma k u IN ring_carrier k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `u:A`] KLF_FORMS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[rs_beta; rs_gamma] THEN CONJ_TAC THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Homogeneity: the forms at n/d, with an inverse e of d.                    *)
(* ------------------------------------------------------------------------- *)

let KLF_FORMS_INV = prove
 (`!(k:A ring) n d e.
        n IN ring_carrier k /\ d IN ring_carrier k /\ e IN ring_carrier k /\
        ring_mul k d e = ring_1 k
        ==> ring_mul k (ring_pow k d 12)
             (rs_klein_v k (ring_mul k n e)) = rs_klein_vhom k n d /\
            ring_mul k (ring_pow k d 20)
             (rs_klein_h k (ring_mul k n e)) = rs_klein_hhom k n d /\
            ring_mul k (ring_pow k d 30)
             (rs_klein_t k (ring_mul k n e)) = rs_klein_thom k n d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  REWRITE_TAC[rs_klein_v; rs_klein_vhom; rs_klein_h; rs_klein_hhom;
              rs_klein_t; rs_klein_thom] THEN
  RING_TAC);;

let RS_KLEIN_FORMS_DIV = prove
 (`!(k:A ring) n d.
        field k /\ n IN ring_carrier k /\ d IN ring_carrier k /\
        ~(d = ring_0 k)
        ==> ring_mul k (ring_pow k d 12)
             (rs_klein_v k (ring_div k n d)) = rs_klein_vhom k n d /\
            ring_mul k (ring_pow k d 20)
             (rs_klein_h k (ring_div k n d)) = rs_klein_hhom k n d /\
            ring_mul k (ring_pow k d 30)
             (rs_klein_t k (ring_div k n d)) = rs_klein_thom k n d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  MATCH_MP_TAC KLF_FORMS_INV THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]);;

(* ------------------------------------------------------------------------- *)
(* H, T and the Klein curve depend only on u^5.                              *)
(* ------------------------------------------------------------------------- *)

let KLF_HT_FIFTH = prove
 (`!(k:A ring) u w.
        u IN ring_carrier k /\ w IN ring_carrier k /\
        ring_pow k w 5 = ring_pow k u 5
        ==> rs_klein_h k w = rs_klein_h k u /\
            rs_klein_t k w = rs_klein_t k u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  REWRITE_TAC[rs_klein_h; rs_klein_t] THEN RING_TAC);;

let RS_KLEIN_FIFTH_POWER = prove
 (`!(k:A ring) u w.
        u IN ring_carrier k /\ w IN ring_carrier k /\
        ring_pow k w 5 = ring_pow k u 5
        ==> rs_klein_h k w = rs_klein_h k u /\
            rs_klein_t k w = rs_klein_t k u /\
            rs_klein_curve k w = rs_klein_curve k u`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP KLF_HT_FIFTH) THEN
  ASM_REWRITE_TAC[rs_klein_curve]);;

(* ------------------------------------------------------------------------- *)
(* Numerals 2^m 3^n are nonzero when 2 and 3 are.                            *)
(* ------------------------------------------------------------------------- *)

let KLF_NUM_NZ = prove
 (`!(k:A ring) m n.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k)
        ==> ~(ring_of_num k (2 EXP m * 3 EXP n) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  ASM_SIMP_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP; INTEGRAL_DOMAIN_MUL_EQ_0;
               INTEGRAL_DOMAIN_POW_EQ_0; RING_POW; RING_OF_NUM]);;

let KLF_NUMS_NZ = prove
 (`!(k:A ring).
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k)
        ==> ~(ring_of_num k 12 = ring_0 k) /\
            ~(ring_of_num k 48 = ring_0 k) /\
            ~(ring_of_num k 864 = ring_0 k) /\
            ~(ring_of_num k 1728 = ring_0 k) /\
            ~(ring_of_num k 6912 = ring_0 k) /\
            ~(ring_of_num k 46656 = ring_0 k)`,
  GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY (fun (m,n) ->
    MP_TAC(SPECL [`k:A ring`; mk_small_numeral m; mk_small_numeral n]
      KLF_NUM_NZ))
   [2,1; 4,1; 5,3; 6,3; 8,3; 6,6] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The discriminant of the Klein curve.                                      *)
(* ------------------------------------------------------------------------- *)

let KLF_DISC_SCALED = prove
 (`!(k:A ring) a4 a6.
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ring_mul k (ring_of_num k 1728)
             (ec_disc(k,ring_0 k,ring_0 k,ring_0 k,a4,a6)) =
            ring_neg k
             (ring_add k (ring_pow k (ring_mul k (ring_of_num k 48) a4) 3)
               (ring_pow k (ring_mul k (ring_of_num k 864) a6) 2))`,
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

let RS_KLEIN_CURVE_DISC = prove
 (`!(k:A ring) u.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k
        ==> ec_disc(rs_klein_curve k u) =
            ring_neg k (ring_pow k (rs_klein_v k u) 5)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` KLF_NUMS_NZ) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `u:A`] KLF_FORMS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `u:A`] RS_KLEIN_IDENTITY) THEN
  ASM_REWRITE_TAC[rs_klein_curve] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_neg k (rs_klein_h k u):A`;
                 `ring_of_num k 48:A`] FIELD_DIV_LMUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `rs_klein_t k u:A`;
                 `ring_of_num k 864:A`] FIELD_DIV_LMUL) THEN
  ASM_SIMP_TAC[RING_NEG; RING_OF_NUM] THEN
  SUBGOAL_THEN
   `ring_div (k:A ring) (ring_neg k (rs_klein_h k u)) (ring_of_num k 48) IN
    ring_carrier k /\
    ring_div k (rs_klein_t k u) (ring_of_num k 864) IN ring_carrier k`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_DIV THEN
    ASM_SIMP_TAC[RING_NEG; RING_OF_NUM];
    ALL_TAC] THEN
  SPEC_TAC(`ring_div (k:A ring) (ring_neg k (rs_klein_h k u))
             (ring_of_num k 48)`,`a4:A`) THEN
  SPEC_TAC(`ring_div (k:A ring) (rs_klein_t k u) (ring_of_num k 864)`,
           `a6:A`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_num k 1728:A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; KLF_DISC_SCALED;
               RING_NEG; RING_POW] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
    RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The point (X(u),Y(u)): with X = Xn/12, Y = Yn/2 the curve equation is     *)
(* 432 Yn^2 = Xn^3 - 3 H Xn + 2 T.                                           *)
(* ------------------------------------------------------------------------- *)

let KLF_CURVE_DIV_CORE = prove
 (`!(k:A ring) x y a4 a6 xn yn h t.
        x IN ring_carrier k /\ y IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        xn IN ring_carrier k /\ yn IN ring_carrier k /\
        h IN ring_carrier k /\ t IN ring_carrier k /\
        ring_mul k (ring_of_num k 12) x = xn /\
        ring_mul k (ring_of_num k 2) y = yn /\
        ring_mul k (ring_of_num k 48) a4 = ring_neg k h /\
        ring_mul k (ring_of_num k 864) a6 = t /\
        ring_mul k (ring_of_num k 432) (ring_pow k yn 2) =
        ring_sub k
         (ring_add k (ring_pow k xn 3) (ring_mul k (ring_of_num k 2) t))
         (ring_mul k (ring_mul k (ring_of_num k 3) h) xn)
        ==> ring_mul k (ring_of_num k 1728)
             (ring_add k (ring_pow k y 2)
               (ring_add k (ring_mul k (ring_0 k) (ring_mul k x y))
                 (ring_mul k (ring_0 k) y))) =
            ring_mul k (ring_of_num k 1728)
             (ring_add k (ring_pow k x 3)
               (ring_add k (ring_mul k (ring_0 k) (ring_pow k x 2))
                 (ring_add k (ring_mul k a4 x) a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN RING_TAC);;

let KLF_CURVE_DIV = prove
 (`!(k:A ring) xn yn h t.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\
        xn IN ring_carrier k /\ yn IN ring_carrier k /\
        h IN ring_carrier k /\ t IN ring_carrier k /\
        ring_mul k (ring_of_num k 432) (ring_pow k yn 2) =
        ring_sub k
         (ring_add k (ring_pow k xn 3) (ring_mul k (ring_of_num k 2) t))
         (ring_mul k (ring_mul k (ring_of_num k 3) h) xn)
        ==> ec_curve(k,ring_0 k,ring_0 k,ring_0 k,
                     ring_div k (ring_neg k h) (ring_of_num k 48),
                     ring_div k t (ring_of_num k 864))
                    (SOME(ring_div k xn (ring_of_num k 12),
                          ring_div k yn (ring_of_num k 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` KLF_NUMS_NZ) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  REWRITE_TAC[ec_curve] THEN
  ASM_SIMP_TAC[RING_DIV; RING_NEG; RING_OF_NUM] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_of_num k 1728:A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM] THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC; RING_CARRIER_TAC;
    MATCH_MP_TAC KLF_CURVE_DIV_CORE THEN
    MAP_EVERY EXISTS_TAC [`xn:A`; `yn:A`; `h:A`; `t:A`] THEN
    ASM_SIMP_TAC[RING_DIV; RING_NEG; RING_OF_NUM; FIELD_DIV_LMUL]]);;

let RS_KLEIN_Y_SQ = prove
 (`!(k:A ring) u.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k
        ==> ec_curve(rs_klein_curve k u) (SOME(rs_klein_x k u,
                                               rs_klein_y k u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rs_klein_curve; rs_klein_x; rs_klein_y] THEN
  MATCH_MP_TAC KLF_CURVE_DIV THEN
  ASM_SIMP_TAC[KLF_FORMS_CARRIER] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  REWRITE_TAC[rs_klein_h; rs_klein_t] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* rs_beta - u rs_gamma = -T H / (144 u^4 f^4), in every characteristic      *)
(* (both sides are 0 when 144 = 0). The core lemma has 144 as a variable c.  *)
(* ------------------------------------------------------------------------- *)

let KLF_BG_CORE = prove
 (`!(k:A ring) c u f t h b g.
        field k /\ c IN ring_carrier k /\ u IN ring_carrier k /\
        f IN ring_carrier k /\ t IN ring_carrier k /\ h IN ring_carrier k /\
        b IN ring_carrier k /\ g IN ring_carrier k /\
        ~(u = ring_0 k) /\ ~(f = ring_0 k) /\
        ring_sub k b (ring_mul k (ring_pow k u 5) g) = ring_neg k h
        ==> ring_sub k
             (ring_div k (ring_mul k t b)
               (ring_mul k (ring_mul k c (ring_pow k u 4)) (ring_pow k f 4)))
             (ring_mul k u
               (ring_div k (ring_mul k t g)
                 (ring_mul k c (ring_pow k f 4)))) =
            ring_div k (ring_neg k (ring_mul k t h))
             (ring_mul k (ring_mul k c (ring_pow k u 4)) (ring_pow k f 4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `c:A = ring_0 k` THENL
   [ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV_0; RING_MUL_RZERO;
                 RING_POW; RING_MUL; RING_NEG; RING_SUB_REFL; RING_0];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  ABBREV_TAC
   `dd = ring_mul k (ring_mul k c (ring_pow k u 4)) (ring_pow k f 4):A` THEN
  ABBREV_TAC `ee = ring_mul k c (ring_pow k f 4):A` THEN
  SUBGOAL_THEN
   `dd IN ring_carrier k /\ ee IN ring_carrier (k:A ring) /\
    ~(dd = ring_0 k) /\ ~(ee = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["dd"; "ee"] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                 RING_MUL; RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k t b:A`; `dd:A`] FIELD_DIV_LMUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k t g:A`; `ee:A`] FIELD_DIV_LMUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_neg k (ring_mul k t h):A`; `dd:A`]
    FIELD_DIV_LMUL) THEN
  ASM_SIMP_TAC[RING_MUL; RING_NEG] THEN
  SUBGOAL_THEN
   `ring_div k (ring_mul k t b) dd IN ring_carrier (k:A ring) /\
    ring_div k (ring_mul k t g) ee IN ring_carrier k /\
    ring_div k (ring_neg k (ring_mul k t h)) dd IN ring_carrier k`
  MP_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SPEC_TAC(`ring_div k (ring_mul k t b) dd:A`,`p:A`) THEN
  SPEC_TAC(`ring_div k (ring_mul k t g) ee:A`,`q:A`) THEN
  SPEC_TAC(`ring_div k (ring_neg k (ring_mul k t h)) dd:A`,`r:A`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `dd:A`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  MAP_EVERY EXPAND_TAC ["dd"; "ee"] THEN
  RING_TAC);;

let RS_BETA_SUB_GAMMA = prove
 (`!(k:A ring) u.
        field k /\ u IN ring_carrier k /\ ~(u = ring_0 k) /\
        ~(ring_sub k (ring_add k (ring_pow k u 10)
                       (ring_mul k (ring_of_num k 11) (ring_pow k u 5)))
           (ring_1 k) = ring_0 k)
        ==> ring_sub k (rs_beta k u) (ring_mul k u (rs_gamma k u)) =
            ring_div k (ring_neg k (ring_mul k (rs_klein_t k u)
                                     (rs_klein_h k u)))
             (ring_mul k (ring_mul k (ring_of_num k 144) (ring_pow k u 4))
               (ring_pow k
                 (ring_sub k (ring_add k (ring_pow k u 10)
                               (ring_mul k (ring_of_num k 11)
                                 (ring_pow k u 5)))
                   (ring_1 k))
                 4))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rs_beta; rs_gamma] THEN
  MATCH_MP_TAC KLF_BG_CORE THEN
  ASM_SIMP_TAC[KLF_FORMS_CARRIER; RING_OF_NUM] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
  REWRITE_TAC[rs_klein_h] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The member at t = 0 (rs_num = u0, rs_den = 1).                            *)
(* ------------------------------------------------------------------------- *)

let RS_MEMBER_ZERO = prove
 (`!(k:A ring) a b u0 l.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        u0 IN ring_carrier k /\ l IN ring_carrier k /\
        ~(rs_klein_h k u0 = ring_0 k) /\ ~(rs_klein_t k u0 = ring_0 k)
        ==> rs_member k a b u0 l (ring_0 k) =
            (k,ring_0 k,ring_0 k,ring_0 k,a,b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `u0:A`] KLF_FORMS_CARRIER) THEN
  MP_TAC(SPECL [`k:A ring`; `u0:A`] KLF_BETA_GAMMA_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[rs_member; rs_family_a; rs_family_b; PAIR_EQ] THEN
  SUBGOAL_THEN
   `rs_num (k:A ring) u0 l (ring_0 k) = u0 /\
    rs_den k u0 l (ring_0 k) = ring_1 k`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[rs_num; rs_den] THEN CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RS_KLEIN_HHOM_ONE; RS_KLEIN_THOM_ONE] THEN
  CONJ_TAC THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
  ASM_SIMP_TAC[RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* H(u0) and T(u0) are nonzero at a Klein datum with a <> 0, b <> 0.         *)
(* ------------------------------------------------------------------------- *)

let RS_KLEIN_DATUM_H_NZ = prove
 (`!(k:A ring) a b u0.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\
        rs_klein_datum k a b u0 /\ ~(a = ring_0 k)
        ==> ~(rs_klein_h k u0 = ring_0 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rs_klein_datum] THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` KLF_NUMS_NZ) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `u0:A`] KLF_FORMS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k 6912)
     (ring_mul k (ring_pow k a 3) (ring_pow k (rs_klein_v k u0) 5)) =
    ring_0 (k:A ring)`
  MP_TAC THENL [RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; RING_POW; RING_MUL]);;

let RS_KLEIN_DATUM_T_NZ = prove
 (`!(k:A ring) a b u0.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\
        rs_klein_datum k a b u0 /\ ~(b = ring_0 k)
        ==> ~(rs_klein_t k u0 = ring_0 k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rs_klein_datum] THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` KLF_NUMS_NZ) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `u0:A`] KLF_FORMS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `u0:A`] RS_KLEIN_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k 46656)
     (ring_mul k (ring_pow k b 2) (ring_pow k (rs_klein_v k u0) 5)) =
    ring_0 (k:A ring)`
  MP_TAC THENL [RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; RING_POW; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Existence of Klein data and of the integer l.                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* V and H have no common zero in characteristic 0. With w = u^5,            *)
(* h1 = w^3 - 228 w^2 + 494 w + 228, A = 11 w^3 - 2507 w^2 + 5206 w + 3003   *)
(* and B = 11 w + 122: (u^4 h1 A) V(u) + (3125 - w h1 B) H(u) = 3125.        *)
(* ------------------------------------------------------------------------- *)

let KLX_V_H_COPRIME = prove
 (`!(k:A ring) u.
        ring_char k = 0 /\ u IN ring_carrier k /\ rs_klein_v k u = ring_0 k
        ==> ~(rs_klein_h k u = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?a b:A. a IN ring_carrier k /\ b IN ring_carrier k /\
            ring_add k (ring_mul k a (rs_klein_v k u))
                       (ring_mul k b (rs_klein_h k u)) =
            ring_of_num k 3125`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul k (ring_pow k u 4)
        (ring_mul k
          (ring_add k (ring_add k (ring_sub k (ring_pow k u 15)
                        (ring_mul k (ring_of_num k 228) (ring_pow k u 10)))
                        (ring_mul k (ring_of_num k 494) (ring_pow k u 5)))
            (ring_of_num k 228))
          (ring_add k (ring_add k (ring_sub k
             (ring_mul k (ring_of_num k 11) (ring_pow k u 15))
             (ring_mul k (ring_of_num k 2507) (ring_pow k u 10)))
             (ring_mul k (ring_of_num k 5206) (ring_pow k u 5)))
            (ring_of_num k 3003))):A`;
      `ring_sub k (ring_of_num k 3125)
        (ring_mul k (ring_pow k u 5)
          (ring_mul k
            (ring_add k (ring_add k (ring_sub k (ring_pow k u 15)
                          (ring_mul k (ring_of_num k 228) (ring_pow k u 10)))
                          (ring_mul k (ring_of_num k 494) (ring_pow k u 5)))
              (ring_of_num k 228))
            (ring_add k (ring_mul k (ring_of_num k 11) (ring_pow k u 5))
              (ring_of_num k 122)))):A`] THEN
    REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC; RING_CARRIER_TAC;
      REWRITE_TAC[rs_klein_v; rs_klein_h] THEN RING_TAC];
    UNDISCH_TAC
     `ring_add k (ring_mul k a (rs_klein_v k u))
                 (ring_mul k b (rs_klein_h k u)) =
      ring_of_num k 3125:A` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_0] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism maps H(x)^3 c + d V(x)^5 to the same expression       *)
(* in the images of x, c and d.                                              *)
(* ------------------------------------------------------------------------- *)

let KLX_KLEIN_HOM = prove
 (`!(r:A ring) (r':B ring) h x c d.
        ring_homomorphism(r,r') h /\
        x IN ring_carrier r /\ c IN ring_carrier r /\ d IN ring_carrier r
        ==> h(ring_add r (ring_mul r (ring_pow r (rs_klein_h r x) 3) c)
                         (ring_mul r d (ring_pow r (rs_klein_v r x) 5))) =
            ring_add r'
             (ring_mul r' (ring_pow r' (rs_klein_h r' (h x)) 3) (h c))
             (ring_mul r' (h d) (ring_pow r' (rs_klein_v r' (h x)) 5))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_klein_h; rs_klein_v] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

(* ------------------------------------------------------------------------- *)
(* For c <> 0, H(x)^3 c + d V(x)^5 is the evaluation of a polynomial of      *)
(* degree 60 (leading coefficient c).                                        *)
(* ------------------------------------------------------------------------- *)

let KLX_POLY_EXISTS = prove
 (`!(k:A ring) c d.
        c IN ring_carrier k /\ d IN ring_carrier k /\ ~(c = ring_0 k)
        ==> ?p. p IN ring_carrier(poly_ring k (:1)) /\ poly_deg k p = 60 /\
                !x. x IN ring_carrier k
                    ==> poly_eval k p x =
                        ring_add k
                         (ring_mul k (ring_pow k (rs_klein_h k x) 3) c)
                         (ring_mul k d (ring_pow k (rs_klein_v k x) 5))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_lead k 60
     (ring_add (poly_ring k (:1))
       (ring_mul (poly_ring k (:1))
         (ring_pow (poly_ring k (:1))
           (rs_klein_h (poly_ring k (:1)) (poly_var k one)) 3)
         (poly_const k c))
       (ring_mul (poly_ring k (:1)) (poly_const k d)
         (ring_pow (poly_ring k (:1))
           (rs_klein_v (poly_ring k (:1)) (poly_var k one)) 5))) (c:A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[rs_klein_h; rs_klein_v] THEN POLY_LEAD_LIFT_TAC `T`;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[poly_lead]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[POLY_LEAD_DEG]; ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `k:A ring`;
    `\p. poly_eval (k:A ring) p (x:A)`; `poly_var (k:A ring) one`;
    `poly_const (k:A ring) c:(1->num)->A`;
    `poly_const (k:A ring) d:(1->num)->A`] KLX_KLEIN_HOM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EVAL; POLY_VAR; POLY_CONST; IN_UNIV;
               POLY_EVAL_VAR; POLY_EVAL_CONST]);;

(* ------------------------------------------------------------------------- *)
(* Over an algebraically closed field of characteristic 0, every             *)
(* nonsingular y^2 = x^3 + a x + b has a Klein datum u0.                     *)
(* ------------------------------------------------------------------------- *)

let RS_KLEIN_DATUM_EXISTS = prove
 (`!(k:A ring) a b.
        algebraically_closed_field k /\ ring_char k = 0 /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
           (ring_mul k (ring_of_num k 27) (ring_pow k b 2)) = ring_0 k)
        ==> ?u0. u0 IN ring_carrier k /\ rs_klein_datum k a b u0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
      (ring_mul k (ring_of_num k 27) (ring_pow k b 2)):A`;
    `ring_mul k (ring_of_num k 6912) (ring_pow k a 3):A`]
   KLX_POLY_EXISTS) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM; RING_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:(1->num)->A` o CONJUNCT2 o
    GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[rs_klein_datum] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] KLX_V_H_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_add k
     (ring_mul k (ring_pow k (rs_klein_h k u) 3)
       (ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
         (ring_mul k (ring_of_num k 27) (ring_pow k b 2))))
     (ring_mul k (ring_mul k (ring_of_num k 6912) (ring_pow k a 3))
       (ring_pow k (rs_klein_v k u) 5)) = ring_0 (k:A ring)` THEN
  ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
  SUBGOAL_THEN `rs_klein_h k u IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[rs_klein_h] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
      (ring_mul k (ring_of_num k 27) (ring_pow k b 2)) IN
    ring_carrier (k:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_MUL; RING_POW;
               RING_OF_NUM; RING_ADD; INTEGRAL_DOMAIN_MUL_EQ_0;
               INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The 12th finite difference of i |-> VHom(be + i u0, ga + i), a            *)
(* polynomial of degree 12 in i with leading coefficient V(u0), is           *)
(* 12! V(u0). Here w i stands for VHom(be + i u0, ga + i).                   *)
(* ------------------------------------------------------------------------- *)

let KLX_VHOM_DIFF12 = prove
 (`!(k:A ring) be ga u0 (w:num->A).
        be IN ring_carrier k /\ ga IN ring_carrier k /\
        u0 IN ring_carrier k /\
        (!i. w i = rs_klein_vhom k
                    (ring_add k be (ring_mul k (ring_of_num k i) u0))
                    (ring_add k ga (ring_of_num k i)))
        ==> ring_mul k (ring_of_num k 479001600) (rs_klein_v k u0) =
            ring_sub k
             (ring_add k (w 0)
              (ring_add k (ring_mul k (ring_of_num k 66) (w 2))
               (ring_add k (ring_mul k (ring_of_num k 495) (w 4))
                (ring_add k (ring_mul k (ring_of_num k 924) (w 6))
                 (ring_add k (ring_mul k (ring_of_num k 495) (w 8))
                  (ring_add k (ring_mul k (ring_of_num k 66) (w 10))
                   (w 12)))))))
             (ring_add k (ring_mul k (ring_of_num k 12) (w 1))
              (ring_add k (ring_mul k (ring_of_num k 220) (w 3))
               (ring_add k (ring_mul k (ring_of_num k 792) (w 5))
                (ring_add k (ring_mul k (ring_of_num k 792) (w 7))
                 (ring_add k (ring_mul k (ring_of_num k 220) (w 9))
                  (ring_mul k (ring_of_num k 12) (w 11)))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])))) THEN
  REWRITE_TAC[rs_klein_vhom; rs_klein_v] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Some integer l makes VHom(be + l u0, ga + l) nonzero.                     *)
(* ------------------------------------------------------------------------- *)

let RS_INT_KLEIN_VHOM_NZ = prove
 (`!(k:A ring) be ga u0.
        field k /\ ring_char k = 0 /\ be IN ring_carrier k /\
        ga IN ring_carrier k /\ u0 IN ring_carrier k /\
        ~(rs_klein_v k u0 = ring_0 k)
        ==> ?l:int.
             ~(rs_klein_vhom k (ring_add k be (ring_mul k (ring_of_int k l)
                                                u0))
                (ring_add k ga (ring_of_int k l)) = ring_0 k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k 479001600) (rs_klein_v k u0) = ring_0 (k:A ring)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `be:A`; `ga:A`; `u0:A`;
                   `\i:num. ring_0 (k:A ring)`] KLX_VHOM_DIFF12) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `&i:int`) THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      DISCH_THEN SUBST1_TAC THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC];
    SUBGOAL_THEN `rs_klein_v k u0 IN ring_carrier (k:A ring)` ASSUME_TAC THENL
     [REWRITE_TAC[rs_klein_v] THEN RING_CARRIER_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_OF_NUM] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The icosahedral symmetries icoS, icoT and products.                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Generic facts: inverses in a field, and moving a factor between two       *)
(* quotients.                                                                *)
(* ------------------------------------------------------------------------- *)

let ICS_FIELD_INV = prove
 (`!(k:A ring) x.
        field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> ring_inv k x IN ring_carrier k /\
            ring_mul k x (ring_inv k x) = ring_1 k`,
  SIMP_TAC[RING_INV; FIELD_MUL_RINV]);;

let ICS_COV_TRANSFER = prove
 (`!(k:A ring) x y dx dy e1 e2 c.
        field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        dx IN ring_carrier k /\ e1 IN ring_carrier k /\
        e2 IN ring_carrier k /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
        ring_mul k c (ring_mul k e1 x) = ring_mul k e2 y /\
        dy = ring_mul k c dx
        ==> ring_mul k e1 (ring_div k x dx) =
            ring_mul k e2 (ring_div k y dy)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  ASM_SIMP_TAC[ring_div; RING_INV_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`] ICS_FIELD_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv k dx IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  RING_TAC);;

let ICS_KLEIN_CARRIER = prove
 (`!(k:A ring) u.
        u IN ring_carrier k
        ==> rs_klein_t k u IN ring_carrier k /\
            rs_beta k u IN ring_carrier k /\
            rs_gamma k u IN ring_carrier k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_klein_t; rs_beta; rs_gamma] THEN
  RING_CARRIER_TAC);;

let ICS_MOEB_CARRIER = prove
 (`!(k:A ring) g00 g01 g10 g11 u.
        g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
        g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
        u IN ring_carrier k
        ==> rs_moeb k (g00,g01,g10,g11) u IN ring_carrier k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_moeb] THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* icoT: the Moebius map is u -> -1/u.                                       *)
(* ------------------------------------------------------------------------- *)

let ICS_T_KLEIN_T = prove
 (`!(k:A ring) u w.
        u IN ring_carrier k /\ w IN ring_carrier k /\
        ring_mul k u w = ring_neg k (ring_1 k)
        ==> ring_mul k (ring_pow k u 30) (rs_klein_t k w) = rs_klein_t k u`,
  REWRITE_TAC[rs_klein_t] THEN RING_TAC);;

let ICS_T_NUM_BETA = prove
 (`!(k:A ring) u tw tu bw gu.
        u IN ring_carrier k /\ tw IN ring_carrier k /\
        tu IN ring_carrier k /\ bw IN ring_carrier k /\
        gu IN ring_carrier k /\
        ring_mul k (ring_pow k u 30) tw = tu /\
        ring_mul k (ring_pow k u 15) bw = ring_neg k gu
        ==> ring_mul k (ring_pow k u 44)
             (ring_mul k (ring_neg k u) (ring_mul k tw bw)) =
            ring_mul k (ring_1 k) (ring_mul k tu gu)`,
  RING_TAC);;

let ICS_T_NUM_GAMMA = prove
 (`!(k:A ring) u tw tu gw bu.
        u IN ring_carrier k /\ tw IN ring_carrier k /\
        tu IN ring_carrier k /\ gw IN ring_carrier k /\
        bu IN ring_carrier k /\
        ring_mul k (ring_pow k u 30) tw = tu /\
        ring_mul k (ring_pow k u 15) gw = bu
        ==> ring_mul k (ring_pow k u 44)
             (ring_mul k (ring_neg k u) (ring_mul k tw gw)) =
            ring_mul k (ring_neg k (ring_1 k)) (ring_mul k tu bu)`,
  RING_TAC);;

let ICS_T_MOEB = prove
 (`!(k:A ring) u.
        field k /\ u IN ring_carrier k /\
        ~(ring_add k (ring_mul k (ring_neg k (ring_1 k)) u) (ring_0 k) =
          ring_0 k)
        ==> rs_moeb k (ring_0 k,ring_1 k,ring_neg k (ring_1 k),ring_0 k) u
            IN ring_carrier k /\
            ring_mul k u
             (rs_moeb k (ring_0 k,ring_1 k,ring_neg k (ring_1 k),ring_0 k)
               u) =
            ring_neg k (ring_1 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rs_moeb; ring_div] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_add k (ring_mul k (ring_neg k (ring_1 k)) u) (ring_0 k):A`]
   ICS_FIELD_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; STRIP_TAC] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; RING_TAC]);;

let ICS_T_BETA_GAMMA = prove
 (`!(k:A ring) u w.
        field k /\ u IN ring_carrier k /\ w IN ring_carrier k /\
        ring_mul k u w = ring_neg k (ring_1 k)
        ==> ring_mul k (ring_neg k u) (rs_beta k w) = rs_gamma k u /\
            ring_mul k (ring_neg k u) (rs_gamma k w) =
            ring_neg k (rs_beta k u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_pow k u 44 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_EQ_0; ARITH_EQ] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
    REWRITE_TAC[] THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] ICS_KLEIN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`] ICS_KLEIN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [TRANS_TAC EQ_TRANS `ring_mul k (ring_1 k) (rs_gamma k (u:A))` THEN
    CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC RING_MUL_LID THEN ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[rs_beta; rs_gamma] THEN MATCH_MP_TAC ICS_COV_TRANSFER THEN
    EXISTS_TAC `ring_pow k u 44:A` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY RING_CARRIER_TAC THENL
     [MATCH_MP_TAC ICS_T_NUM_BETA THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY RING_CARRIER_TAC THENL
       [MATCH_MP_TAC ICS_T_KLEIN_T THEN ASM_REWRITE_TAC[]; RING_TAC];
      RING_TAC];
    TRANS_TAC EQ_TRANS
     `ring_mul k (ring_neg k (ring_1 k)) (rs_beta k (u:A))` THEN
    CONJ_TAC THENL [ALL_TAC; RING_TAC] THEN
    REWRITE_TAC[rs_beta; rs_gamma] THEN MATCH_MP_TAC ICS_COV_TRANSFER THEN
    EXISTS_TAC `ring_pow k u 44:A` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY RING_CARRIER_TAC THENL
     [MATCH_MP_TAC ICS_T_NUM_GAMMA THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY RING_CARRIER_TAC THENL
       [MATCH_MP_TAC ICS_T_KLEIN_T THEN ASM_REWRITE_TAC[]; RING_TAC];
      RING_TAC]]);;

let RS_ICO_SYMMETRY_T = prove
 (`!(k:A ring).
        field k
        ==> rs_ico_symmetry k (rs_ico_t k)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rs_ico_t; rs_ico_symmetry] THEN
  SIMP_TAC[RING_0; RING_1; RING_NEG] THEN REPEAT CONJ_TAC THENL
   [RING_TAC;
    REWRITE_TAC[rs_klein_vhom] THEN RING_TAC;
    REWRITE_TAC[rs_klein_hhom] THEN RING_TAC;
    REWRITE_TAC[rs_klein_thom] THEN RING_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `u:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] ICS_T_MOEB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A`;
    `rs_moeb k (ring_0 k,ring_1 k,ring_neg k (ring_1 k),ring_0 k) (u:A)`]
   ICS_T_BETA_GAMMA) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] ICS_KLEIN_CARRIER) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `rs_moeb k (ring_0 k,ring_1 k,ring_neg k (ring_1 k),ring_0 k) (u:A)`]
   ICS_KLEIN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* icoS: the Moebius map is u -> z u, where z^5 = 1.                         *)
(* ------------------------------------------------------------------------- *)

let ICS_S_KLEIN_T = prove
 (`!(k:A ring) z u.
        z IN ring_carrier k /\ u IN ring_carrier k /\
        ring_pow k z 5 = ring_1 k
        ==> rs_klein_t k (ring_mul k z u) = rs_klein_t k u`,
  REWRITE_TAC[rs_klein_t] THEN RING_TAC);;

let ICS_S_MOEB = prove
 (`!(k:A ring) z u.
        z IN ring_carrier k /\ u IN ring_carrier k /\
        ring_pow k z 5 = ring_1 k
        ==> rs_moeb k (ring_pow k z 3,ring_0 k,ring_0 k,ring_pow k z 2) u =
            ring_mul k z u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rs_moeb; ring_div] THEN
  SUBGOAL_THEN
   `ring_inv k (ring_add k (ring_mul k (ring_0 k) u) (ring_pow k z 2)) =
    ring_pow k z 3:A`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_TAC];
    RING_TAC]);;

let ICS_S_BETA_GAMMA = prove
 (`!(k:A ring) z u.
        field k /\ z IN ring_carrier k /\ u IN ring_carrier k /\
        ring_pow k z 5 = ring_1 k
        ==> ring_mul k (ring_pow k z 2) (rs_beta k (ring_mul k z u)) =
            ring_mul k (ring_pow k z 3) (rs_beta k u) /\
            ring_mul k (ring_pow k z 2) (rs_gamma k (ring_mul k z u)) =
            ring_mul k (ring_pow k z 2) (rs_gamma k u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  SUBGOAL_THEN `~(z = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k = ring_0 (k:A ring))` THEN
    REWRITE_TAC[] THEN RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[rs_beta; rs_gamma; ICS_S_KLEIN_T] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] ICS_KLEIN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC ICS_COV_TRANSFER THENL
   [EXISTS_TAC `z:A`; EXISTS_TAC `ring_1 k:A`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY RING_CARRIER_TAC THEN RING_TAC);;

let RS_ICO_SYMMETRY_S = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier k /\ ring_pow k z 5 = ring_1 k
        ==> rs_ico_symmetry k (rs_ico_s k z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rs_ico_s; rs_ico_symmetry] THEN
  ASM_SIMP_TAC[RING_POW; RING_0] THEN REPEAT CONJ_TAC THENL
   [RING_TAC;
    REWRITE_TAC[rs_klein_vhom] THEN RING_TAC;
    REWRITE_TAC[rs_klein_hhom] THEN RING_TAC;
    REWRITE_TAC[rs_klein_thom] THEN RING_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `u:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[ICS_S_MOEB] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `u:A`] ICS_S_BETA_GAMMA) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] ICS_KLEIN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k z u:A`] ICS_KLEIN_CARRIER) THEN
  ASM_SIMP_TAC[RING_MUL] THEN REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Products: the forms.                                                      *)
(* ------------------------------------------------------------------------- *)

let ICS_ROW = prove
 (`!(k:A ring) a b h00 h01 h10 h11 n d.
        a IN ring_carrier k /\ b IN ring_carrier k /\
        h00 IN ring_carrier k /\ h01 IN ring_carrier k /\
        h10 IN ring_carrier k /\ h11 IN ring_carrier k /\
        n IN ring_carrier k /\ d IN ring_carrier k
        ==> ring_add k
             (ring_mul k
               (ring_add k (ring_mul k a h00) (ring_mul k b h10)) n)
             (ring_mul k
               (ring_add k (ring_mul k a h01) (ring_mul k b h11)) d) =
            ring_add k
             (ring_mul k a
               (ring_add k (ring_mul k h00 n) (ring_mul k h01 d)))
             (ring_mul k b
               (ring_add k (ring_mul k h10 n) (ring_mul k h11 d)))`,
  RING_TAC);;

let ICS_FORM_MUL = prove
 (`!(k:A ring) (q:A->A->A) g00 g01 g10 g11 h00 h01 h10 h11.
        g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
        g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
        h00 IN ring_carrier k /\ h01 IN ring_carrier k /\
        h10 IN ring_carrier k /\ h11 IN ring_carrier k /\
        (!n d. n IN ring_carrier k /\ d IN ring_carrier k
               ==> q (ring_add k (ring_mul k g00 n) (ring_mul k g01 d))
                     (ring_add k (ring_mul k g10 n) (ring_mul k g11 d)) =
                   q n d) /\
        (!n d. n IN ring_carrier k /\ d IN ring_carrier k
               ==> q (ring_add k (ring_mul k h00 n) (ring_mul k h01 d))
                     (ring_add k (ring_mul k h10 n) (ring_mul k h11 d)) =
                   q n d)
        ==> !n d. n IN ring_carrier k /\ d IN ring_carrier k
                  ==> q (ring_add k
                          (ring_mul k
                            (ring_add k (ring_mul k g00 h00)
                              (ring_mul k g01 h10)) n)
                          (ring_mul k
                            (ring_add k (ring_mul k g00 h01)
                              (ring_mul k g01 h11)) d))
                        (ring_add k
                          (ring_mul k
                            (ring_add k (ring_mul k g10 h00)
                              (ring_mul k g11 h10)) n)
                          (ring_mul k
                            (ring_add k (ring_mul k g10 h01)
                              (ring_mul k g11 h11)) d)) =
                      q n d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ICS_ROW; RING_ADD; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Products: the Moebius maps.                                               *)
(* ------------------------------------------------------------------------- *)

let ICS_VHOM_ZERO = prove
 (`!(k:A ring) x.
        x IN ring_carrier k ==> rs_klein_vhom k x (ring_0 k) = ring_0 k`,
  REWRITE_TAC[rs_klein_vhom] THEN RING_TAC);;

let ICS_DEN_NZ = prove
 (`!(k:A ring) g00 g01 g10 g11 u.
        field k /\
        g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
        g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
        u IN ring_carrier k /\
        (!n d. n IN ring_carrier k /\ d IN ring_carrier k
               ==> rs_klein_vhom k
                    (ring_add k (ring_mul k g00 n) (ring_mul k g01 d))
                    (ring_add k (ring_mul k g10 n) (ring_mul k g11 d)) =
                   rs_klein_vhom k n d) /\
        ~(rs_klein_v k u = ring_0 k)
        ==> ~(ring_add k (ring_mul k g10 u) g11 = ring_0 k) /\
            ~(rs_klein_v k (rs_moeb k (g00,g01,g10,g11) u) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:A`; `ring_1 k:A`]) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID; RS_KLEIN_VHOM_ONE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_add k (ring_mul k g10 u) g11 = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `rs_klein_vhom k (ring_add k (ring_mul k g00 u) g01)
       (ring_add k (ring_mul k g10 u) g11) = rs_klein_v k (u:A)` THEN
    ASM_SIMP_TAC[ICS_VHOM_ZERO; RING_ADD; RING_MUL];
    ASM_REWRITE_TAC[rs_moeb] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_add k (ring_mul k g00 u) g01:A`;
                 `ring_add k (ring_mul k g10 u) g11:A`]
    RS_KLEIN_FORMS_DIV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow k (ring_add k (ring_mul k g10 u) g11) 12 IN
    ring_carrier (k:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ASM_SIMP_TAC[RING_MUL_RZERO]]);;

let ICS_MOEB_DEN = prove
 (`!(k:A ring) g10 g11 h00 h01 h10 h11 u.
        field k /\ g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
        h00 IN ring_carrier k /\ h01 IN ring_carrier k /\
        h10 IN ring_carrier k /\ h11 IN ring_carrier k /\
        u IN ring_carrier k /\
        ~(ring_add k (ring_mul k h10 u) h11 = ring_0 k)
        ==> ring_add k
             (ring_mul k
               (ring_add k (ring_mul k g10 h00) (ring_mul k g11 h10)) u)
             (ring_add k (ring_mul k g10 h01) (ring_mul k g11 h11)) =
            ring_mul k (ring_add k (ring_mul k h10 u) h11)
             (ring_add k (ring_mul k g10 (rs_moeb k (h00,h01,h10,h11) u))
               g11)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rs_moeb; ring_div] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_add k (ring_mul k h10 u) h11:A`]
    ICS_FIELD_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; STRIP_TAC] THEN
  RING_TAC);;

let ICS_MOEB_MUL = prove
 (`!(k:A ring) g00 g01 g10 g11 h00 h01 h10 h11 u.
        field k /\ g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
        g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
        h00 IN ring_carrier k /\ h01 IN ring_carrier k /\
        h10 IN ring_carrier k /\ h11 IN ring_carrier k /\
        u IN ring_carrier k /\
        ~(ring_add k (ring_mul k h10 u) h11 = ring_0 k) /\
        ~(ring_add k (ring_mul k g10 (rs_moeb k (h00,h01,h10,h11) u)) g11 =
          ring_0 k) /\
        ~(ring_add k
           (ring_mul k (ring_add k (ring_mul k g10 h00) (ring_mul k g11 h10))
             u)
           (ring_add k (ring_mul k g10 h01) (ring_mul k g11 h11)) = ring_0 k)
        ==> rs_moeb k
             (ring_add k (ring_mul k g00 h00) (ring_mul k g01 h10),
              ring_add k (ring_mul k g00 h01) (ring_mul k g01 h11),
              ring_add k (ring_mul k g10 h00) (ring_mul k g11 h10),
              ring_add k (ring_mul k g10 h01) (ring_mul k g11 h11)) u =
            rs_moeb k (g00,g01,g10,g11) (rs_moeb k (h00,h01,h10,h11) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rs_moeb k (h00,h01,h10,h11) u IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ICS_MOEB_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_add k (ring_mul k g10 (rs_moeb k (h00,h01,h10,h11) u)) g11:A`]
   ICS_FIELD_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_add k
      (ring_mul k (ring_add k (ring_mul k g10 h00) (ring_mul k g11 h10)) u)
      (ring_add k (ring_mul k g10 h01) (ring_mul k g11 h11)):A`]
   ICS_FIELD_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_add k (ring_mul k h10 u) h11:A`]
    ICS_FIELD_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rs_moeb; ring_div]) THEN
  REWRITE_TAC[rs_moeb; ring_div] THEN RING_TAC);;

let ICS_MOEB_COMP = prove
 (`!(k:A ring) g00 g01 g10 g11 h00 h01 h10 h11 u.
        field k /\ g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
        g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
        h00 IN ring_carrier k /\ h01 IN ring_carrier k /\
        h10 IN ring_carrier k /\ h11 IN ring_carrier k /\
        u IN ring_carrier k /\
        ~(ring_add k (ring_mul k h10 u) h11 = ring_0 k) /\
        ~(ring_add k
           (ring_mul k (ring_add k (ring_mul k g10 h00) (ring_mul k g11 h10))
             u)
           (ring_add k (ring_mul k g10 h01) (ring_mul k g11 h11)) = ring_0 k)
        ==> ~(ring_add k (ring_mul k g10 (rs_moeb k (h00,h01,h10,h11) u))
               g11 = ring_0 k) /\
            ring_add k
             (ring_mul k
               (ring_add k (ring_mul k g10 h00) (ring_mul k g11 h10)) u)
             (ring_add k (ring_mul k g10 h01) (ring_mul k g11 h11)) =
            ring_mul k (ring_add k (ring_mul k h10 u) h11)
             (ring_add k (ring_mul k g10 (rs_moeb k (h00,h01,h10,h11) u))
               g11) /\
            rs_moeb k
             (ring_add k (ring_mul k g00 h00) (ring_mul k g01 h10),
              ring_add k (ring_mul k g00 h01) (ring_mul k g01 h11),
              ring_add k (ring_mul k g10 h00) (ring_mul k g11 h10),
              ring_add k (ring_mul k g10 h01) (ring_mul k g11 h11)) u =
            rs_moeb k (g00,g01,g10,g11) (rs_moeb k (h00,h01,h10,h11) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g10:A`; `g11:A`; `h00:A`; `h01:A`; `h10:A`;
                 `h11:A`; `u:A`] ICS_MOEB_DEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(ring_add k (ring_mul k g10 (rs_moeb k (h00,h01,h10,h11) u)) g11 =
      ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_add k
         (ring_mul k (ring_add k (ring_mul k g10 h00) (ring_mul k g11 h10))
           u)
         (ring_add k (ring_mul k g10 h01) (ring_mul k g11 h11)) =
        ring_0 (k:A ring))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_RZERO THEN
    RING_CARRIER_TAC;
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ICS_MOEB_MUL THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Products: combining the two covariance laws.                              *)
(* ------------------------------------------------------------------------- *)

let ICS_COV_COMBINE = prove
 (`!(k:A ring) g00 g01 g10 g11 h00 h01 h10 h11 e dh x y bw gw bu gu.
        g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
        g10 IN ring_carrier k /\ g11 IN ring_carrier k /\
        h00 IN ring_carrier k /\ h01 IN ring_carrier k /\
        h10 IN ring_carrier k /\ h11 IN ring_carrier k /\
        e IN ring_carrier k /\ dh IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        bw IN ring_carrier k /\ gw IN ring_carrier k /\
        bu IN ring_carrier k /\ gu IN ring_carrier k /\
        ring_mul k e x =
        ring_add k (ring_mul k g00 bw) (ring_mul k g01 gw) /\
        ring_mul k e y =
        ring_add k (ring_mul k g10 bw) (ring_mul k g11 gw) /\
        ring_mul k dh bw =
        ring_add k (ring_mul k h00 bu) (ring_mul k h01 gu) /\
        ring_mul k dh gw =
        ring_add k (ring_mul k h10 bu) (ring_mul k h11 gu)
        ==> ring_mul k (ring_mul k dh e) x =
            ring_add k
             (ring_mul k
               (ring_add k (ring_mul k g00 h00) (ring_mul k g01 h10)) bu)
             (ring_mul k
               (ring_add k (ring_mul k g00 h01) (ring_mul k g01 h11)) gu) /\
            ring_mul k (ring_mul k dh e) y =
            ring_add k
             (ring_mul k
               (ring_add k (ring_mul k g10 h00) (ring_mul k g11 h10)) bu)
             (ring_mul k
               (ring_add k (ring_mul k g10 h01) (ring_mul k g11 h11)) gu)`,
  RING_TAC);;

let RS_ICO_SYMMETRY_MUL = prove
 (`!(k:A ring) g00 g01 g10 g11 h00 h01 h10 h11.
        field k /\ rs_ico_symmetry k (g00,g01,g10,g11) /\
        rs_ico_symmetry k (h00,h01,h10,h11)
        ==> rs_ico_symmetry k (rs_mat_mul k (g00,g01,g10,g11)
                                (h00,h01,h10,h11))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rs_mat_mul; rs_ico_symmetry] THEN
  INTRO_TAC
   "fld (g0 g1 g2 g3 gd gv gh gt gc) (h0 h1 h2 h3 hd hv hh ht hc)" THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC;
    RING_TAC;
    MATCH_MP_TAC ICS_FORM_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ICS_FORM_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ICS_FORM_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:A` THEN INTRO_TAC "u vu dgh" THEN
  MP_TAC(ISPECL [`k:A ring`; `h00:A`; `h01:A`; `h10:A`; `h11:A`; `u:A`]
    ICS_DEN_NZ) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "dh vw" THEN
  MP_TAC(ISPECL [`k:A ring`; `h00:A`; `h01:A`; `h10:A`; `h11:A`; `u:A`]
    ICS_MOEB_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g00:A`; `g01:A`; `g10:A`; `g11:A`; `h00:A`;
                 `h01:A`; `h10:A`; `h11:A`; `u:A`] ICS_MOEB_COMP) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "e deq meq" THEN
  REMOVE_THEN "deq" SUBST1_TAC THEN REMOVE_THEN "meq" SUBST1_TAC THEN
  REMOVE_THEN "gc" (MP_TAC o SPEC `rs_moeb k (h00,h01,h10,h11) (u:A)`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "hc" (MP_TAC o SPEC `u:A`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC ICS_COV_COMBINE THEN
  MAP_EVERY EXISTS_TAC
   [`rs_beta k (rs_moeb k (h00,h01,h10,h11) (u:A))`;
    `rs_gamma k (rs_moeb k (h00,h01,h10,h11) (u:A))`] THEN
  ASM_SIMP_TAC[ICS_KLEIN_CARRIER; ICS_MOEB_CARRIER; RING_ADD; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The icosahedral symmetry icoU.                                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The Klein forms and the datum numerators under [[-a, c a], [c a, a]]      *)
(* with c^2 + c = 1 (the golden ratio form of icoU): they pick up powers of  *)
(* a^2 (c - 2), the datum numerators with one more factor a.                 *)
(* ------------------------------------------------------------------------- *)

let ICU_VHOM_C = prove
 (`!k:A ring a c n d.
        a IN ring_carrier k /\ c IN ring_carrier k /\
        n IN ring_carrier k /\ d IN ring_carrier k /\
        ring_add k (ring_pow k c 2) c = ring_1 k
        ==> rs_klein_vhom k
             (ring_add k (ring_mul k (ring_neg k a) n)
               (ring_mul k (ring_mul k c a) d))
             (ring_add k (ring_mul k (ring_mul k c a) n) (ring_mul k a d)) =
            ring_mul k
             (ring_pow k (ring_mul k (ring_pow k a 2)
                           (ring_sub k c (ring_of_num k 2))) 6)
             (rs_klein_vhom k n d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rs_klein_vhom] THEN RING_TAC);;

let ICU_HHOM_C = prove
 (`!k:A ring a c n d.
        a IN ring_carrier k /\ c IN ring_carrier k /\
        n IN ring_carrier k /\ d IN ring_carrier k /\
        ring_add k (ring_pow k c 2) c = ring_1 k
        ==> rs_klein_hhom k
             (ring_add k (ring_mul k (ring_neg k a) n)
               (ring_mul k (ring_mul k c a) d))
             (ring_add k (ring_mul k (ring_mul k c a) n) (ring_mul k a d)) =
            ring_mul k
             (ring_pow k (ring_mul k (ring_pow k a 2)
                           (ring_sub k c (ring_of_num k 2))) 10)
             (rs_klein_hhom k n d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rs_klein_hhom] THEN RING_TAC);;

let ICU_THOM_C = prove
 (`!k:A ring a c n d.
        a IN ring_carrier k /\ c IN ring_carrier k /\
        n IN ring_carrier k /\ d IN ring_carrier k /\
        ring_add k (ring_pow k c 2) c = ring_1 k
        ==> rs_klein_thom k
             (ring_add k (ring_mul k (ring_neg k a) n)
               (ring_mul k (ring_mul k c a) d))
             (ring_add k (ring_mul k (ring_mul k c a) n) (ring_mul k a d)) =
            ring_mul k
             (ring_pow k (ring_mul k (ring_pow k a 2)
                           (ring_sub k c (ring_of_num k 2))) 15)
             (rs_klein_thom k n d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rs_klein_thom] THEN RING_TAC);;

let ICU_DATUM_G_C = prove
 (`!k:A ring a c u.
        a IN ring_carrier k /\ c IN ring_carrier k /\ u IN ring_carrier k /\
        ring_add k (ring_pow k c 2) c = ring_1 k
        ==> ring_mul k
             (ring_sub k
               (ring_sub k
                 (ring_sub k
                   (ring_mul k (ring_of_num k 57)
                     (ring_pow k (ring_add k (ring_mul k (ring_neg k a) u)
                                   (ring_mul k c a))
                       15))
                   (ring_mul k (ring_of_num k 247)
                     (ring_mul k
                       (ring_pow k (ring_add k (ring_mul k (ring_neg k a) u)
                                     (ring_mul k c a))
                         10)
                       (ring_pow k (ring_add k (ring_mul k (ring_mul k c a) u)
                                     a)
                         5))))
                 (ring_mul k (ring_of_num k 171)
                   (ring_mul k
                     (ring_pow k (ring_add k (ring_mul k (ring_neg k a) u)
                                   (ring_mul k c a))
                       5)
                     (ring_pow k (ring_add k (ring_mul k (ring_mul k c a) u)
                                   a)
                       10))))
               (ring_pow k (ring_add k (ring_mul k (ring_mul k c a) u) a) 15))
             (ring_pow k (ring_add k (ring_mul k (ring_mul k c a) u) a) 4) =
            ring_mul k
             (ring_pow k (ring_mul k (ring_pow k a 2)
                           (ring_sub k c (ring_of_num k 2))) 9)
             (ring_add k
               (ring_mul k (ring_neg k a)
                 (ring_sub k
                   (ring_sub k
                     (ring_sub k (ring_mul k (ring_of_num k 57)
                                   (ring_pow k u 15))
                       (ring_mul k (ring_of_num k 247) (ring_pow k u 10)))
                     (ring_mul k (ring_of_num k 171) (ring_pow k u 5)))
                   (ring_1 k)))
               (ring_mul k (ring_mul k c a)
                 (ring_mul k (ring_pow k u 4)
                   (ring_add k
                     (ring_add k (ring_sub k (ring_pow k u 15)
                                   (ring_mul k (ring_of_num k 171)
                                     (ring_pow k u 10)))
                       (ring_mul k (ring_of_num k 247) (ring_pow k u 5)))
                     (ring_of_num k 57)))))`,
  REPEAT GEN_TAC THEN RING_TAC);;

let ICU_DATUM_GAM_C = prove
 (`!k:A ring a c u.
        a IN ring_carrier k /\ c IN ring_carrier k /\ u IN ring_carrier k /\
        ring_add k (ring_pow k c 2) c = ring_1 k
        ==> ring_mul k
             (ring_add k
               (ring_add k
                 (ring_sub k
                   (ring_pow k (ring_add k (ring_mul k (ring_neg k a) u)
                                 (ring_mul k c a))
                     15)
                   (ring_mul k (ring_of_num k 171)
                     (ring_mul k
                       (ring_pow k (ring_add k (ring_mul k (ring_neg k a) u)
                                     (ring_mul k c a))
                         10)
                       (ring_pow k (ring_add k (ring_mul k (ring_mul k c a) u)
                                     a)
                         5))))
                 (ring_mul k (ring_of_num k 247)
                   (ring_mul k
                     (ring_pow k (ring_add k (ring_mul k (ring_neg k a) u)
                                   (ring_mul k c a))
                       5)
                     (ring_pow k (ring_add k (ring_mul k (ring_mul k c a) u)
                                   a)
                       10))))
               (ring_mul k (ring_of_num k 57)
                 (ring_pow k (ring_add k (ring_mul k (ring_mul k c a) u) a)
                   15)))
             (ring_pow k (ring_add k (ring_mul k (ring_neg k a) u)
                           (ring_mul k c a))
               4) =
            ring_mul k
             (ring_pow k (ring_mul k (ring_pow k a 2)
                           (ring_sub k c (ring_of_num k 2))) 9)
             (ring_add k
               (ring_mul k (ring_mul k c a)
                 (ring_sub k
                   (ring_sub k
                     (ring_sub k (ring_mul k (ring_of_num k 57)
                                   (ring_pow k u 15))
                       (ring_mul k (ring_of_num k 247) (ring_pow k u 10)))
                     (ring_mul k (ring_of_num k 171) (ring_pow k u 5)))
                   (ring_1 k)))
               (ring_mul k a
                 (ring_mul k (ring_pow k u 4)
                   (ring_add k
                     (ring_add k (ring_sub k (ring_pow k u 15)
                                   (ring_mul k (ring_of_num k 171)
                                     (ring_pow k u 10)))
                       (ring_mul k (ring_of_num k 247) (ring_pow k u 5)))
                     (ring_of_num k 57)))))`,
  REPEAT GEN_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The golden ratio of the atoms: c = be^2 + 2 = (s - 1) / 2 satisfies       *)
(* c^2 + c = 1, be = c al and al^2 (c - 2) = (al be)^2 = 5.                  *)
(* ------------------------------------------------------------------------- *)

let ICU_GOLDEN_SQ = prove
 (`!k:A ring be s.
        be IN ring_carrier k /\ s IN ring_carrier k /\
        ring_mul k (ring_of_num k 2) (ring_pow k be 2) =
        ring_sub k s (ring_of_num k 5) /\
        ring_pow k s 2 = ring_of_num k 5
        ==> ring_mul k (ring_of_num k 4)
             (ring_add k
               (ring_pow k (ring_add k (ring_pow k be 2) (ring_of_num k 2)) 2)
               (ring_add k (ring_pow k be 2) (ring_of_num k 2))) =
            ring_mul k (ring_of_num k 4) (ring_1 k)`,
  REPEAT GEN_TAC THEN RING_TAC);;

let ICU_GOLDEN_BE = prove
 (`!k:A ring be s.
        be IN ring_carrier k /\ s IN ring_carrier k /\
        ring_mul k (ring_of_num k 2) (ring_pow k be 2) =
        ring_sub k s (ring_of_num k 5) /\
        ring_pow k s 2 = ring_of_num k 5
        ==> ring_mul k (ring_mul k (ring_of_num k 2) be) be =
            ring_mul k (ring_mul k (ring_of_num k 2)
                         (ring_add k (ring_pow k be 2) (ring_of_num k 2)))
             (ring_neg k s)`,
  REPEAT GEN_TAC THEN RING_TAC);;

let ICU_GOLDEN_AL = prove
 (`!k:A ring al be s.
        al IN ring_carrier k /\ be IN ring_carrier k /\ s IN ring_carrier k /\
        ring_mul k al be = ring_neg k s /\
        ring_pow k s 2 = ring_of_num k 5
        ==> ring_mul k (ring_pow k al 2)
             (ring_sub k (ring_add k (ring_pow k be 2) (ring_of_num k 2))
               (ring_of_num k 2)) =
            ring_of_num k 5`,
  REPEAT GEN_TAC THEN RING_TAC);;

let ICU_GOLDEN = prove
 (`!k:A ring al be s.
        field k /\ ring_char k = 0 /\
        al IN ring_carrier k /\ be IN ring_carrier k /\ s IN ring_carrier k /\
        ring_mul k al be = ring_neg k s /\
        ring_mul k (ring_of_num k 2) (ring_pow k be 2) =
        ring_sub k s (ring_of_num k 5) /\
        ring_pow k s 2 = ring_of_num k 5
        ==> ?c. c IN ring_carrier k /\
                ring_add k (ring_pow k c 2) c = ring_1 k /\
                be = ring_mul k c al /\
                ring_mul k (ring_pow k al 2) (ring_sub k c (ring_of_num k 2)) =
                ring_of_num k 5`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num k 2:A = ring_0 k) /\
                ~(ring_of_num k 4:A = ring_0 k) /\
                ~(ring_of_num k 5:A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(s:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A`; `2`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(be:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_mul k al be = ring_neg k s:A` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    DISCH_THEN(MP_TAC o AP_TERM `ring_neg (k:A ring)`) THEN
    ASM_SIMP_TAC[RING_NEG_NEG; RING_NEG_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `be:A`; `s:A`] ICU_GOLDEN_AL) THEN
  MP_TAC(ISPECL [`k:A ring`; `be:A`; `s:A`] ICU_GOLDEN_BE) THEN
  MP_TAC(ISPECL [`k:A ring`; `be:A`; `s:A`] ICU_GOLDEN_SQ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  EXISTS_TAC `ring_add k (ring_pow k be 2) (ring_of_num k 2):A` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC;
    MATCH_MP_TAC(ISPECL [`k:A ring`; `ring_of_num k 4:A`]
      INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; RING_1] THEN
    RING_CARRIER_TAC;
    MATCH_MP_TAC(ISPECL [`k:A ring`; `ring_mul k (ring_of_num k 2) be:A`]
      INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0;
                 RING_OF_NUM; RING_MUL] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    UNDISCH_TAC `ring_mul k al be = ring_neg k s:A` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The atoms identities: substitute be = c al.                               *)
(* ------------------------------------------------------------------------- *)

let RS_KLEIN_VHOM_ATOMS_U = prove
 (`!(k:A ring) al be s n d.
        field k /\ ring_char k = 0 /\ al IN ring_carrier k /\
        be IN ring_carrier k /\ s IN ring_carrier k /\ n IN ring_carrier k /\
        d IN ring_carrier k /\ ring_mul k al be = ring_neg k s /\
        ring_mul k (ring_of_num k 2) (ring_pow k al 2) =
        ring_sub k (ring_neg k (ring_of_num k 5)) s /\
        ring_mul k (ring_of_num k 2) (ring_pow k be 2) =
        ring_sub k s (ring_of_num k 5) /\
        ring_pow k s 2 = ring_of_num k 5
        ==> rs_klein_vhom k (ring_add k (ring_mul k (ring_neg k al) n)
                              (ring_mul k be d))
             (ring_add k (ring_mul k be n) (ring_mul k al d)) =
            ring_mul k (ring_pow k s 12) (rs_klein_vhom k n d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `be:A`; `s:A`] ICU_GOLDEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `c:A`; `n:A`; `d:A`] ICU_VHOM_C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `ring_pow k s 2 = ring_of_num k 5:A` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV);;

let RS_KLEIN_HHOM_ATOMS_U = prove
 (`!(k:A ring) al be s n d.
        field k /\ ring_char k = 0 /\ al IN ring_carrier k /\
        be IN ring_carrier k /\ s IN ring_carrier k /\ n IN ring_carrier k /\
        d IN ring_carrier k /\ ring_mul k al be = ring_neg k s /\
        ring_mul k (ring_of_num k 2) (ring_pow k al 2) =
        ring_sub k (ring_neg k (ring_of_num k 5)) s /\
        ring_mul k (ring_of_num k 2) (ring_pow k be 2) =
        ring_sub k s (ring_of_num k 5) /\
        ring_pow k s 2 = ring_of_num k 5
        ==> rs_klein_hhom k (ring_add k (ring_mul k (ring_neg k al) n)
                              (ring_mul k be d))
             (ring_add k (ring_mul k be n) (ring_mul k al d)) =
            ring_mul k (ring_pow k s 20) (rs_klein_hhom k n d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `be:A`; `s:A`] ICU_GOLDEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `c:A`; `n:A`; `d:A`] ICU_HHOM_C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `ring_pow k s 2 = ring_of_num k 5:A` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV);;

let RS_KLEIN_THOM_ATOMS_U = prove
 (`!(k:A ring) al be s n d.
        field k /\ ring_char k = 0 /\ al IN ring_carrier k /\
        be IN ring_carrier k /\ s IN ring_carrier k /\ n IN ring_carrier k /\
        d IN ring_carrier k /\ ring_mul k al be = ring_neg k s /\
        ring_mul k (ring_of_num k 2) (ring_pow k al 2) =
        ring_sub k (ring_neg k (ring_of_num k 5)) s /\
        ring_mul k (ring_of_num k 2) (ring_pow k be 2) =
        ring_sub k s (ring_of_num k 5) /\
        ring_pow k s 2 = ring_of_num k 5
        ==> rs_klein_thom k (ring_add k (ring_mul k (ring_neg k al) n)
                              (ring_mul k be d))
             (ring_add k (ring_mul k be n) (ring_mul k al d)) =
            ring_mul k (ring_pow k s 30) (rs_klein_thom k n d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `be:A`; `s:A`] ICU_GOLDEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `c:A`; `n:A`; `d:A`] ICU_THOM_C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `ring_pow k s 2 = ring_of_num k 5:A` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV);;

let RS_ICO_DATUM_G = prove
 (`!(k:A ring) al be s u.
        field k /\ ring_char k = 0 /\ al IN ring_carrier k /\
        be IN ring_carrier k /\ s IN ring_carrier k /\ u IN ring_carrier k /\
        ring_mul k al be = ring_neg k s /\
        ring_mul k (ring_of_num k 2) (ring_pow k al 2) =
        ring_sub k (ring_neg k (ring_of_num k 5)) s /\
        ring_mul k (ring_of_num k 2) (ring_pow k be 2) =
        ring_sub k s (ring_of_num k 5) /\
        ring_pow k s 2 = ring_of_num k 5
        ==> ring_mul k
             (ring_sub k
               (ring_sub k
                 (ring_sub k
                   (ring_mul k (ring_of_num k 57)
                     (ring_pow k (ring_add k (ring_mul k (ring_neg k al) u) be)
                       15))
                   (ring_mul k (ring_of_num k 247)
                     (ring_mul k
                       (ring_pow k (ring_add k (ring_mul k (ring_neg k al) u)
                                     be)
                         10)
                       (ring_pow k (ring_add k (ring_mul k be u) al) 5))))
                 (ring_mul k (ring_of_num k 171)
                   (ring_mul k (ring_pow k
                                 (ring_add k (ring_mul k (ring_neg k al) u) be)
                                 5)
                     (ring_pow k (ring_add k (ring_mul k be u) al) 10))))
               (ring_pow k (ring_add k (ring_mul k be u) al) 15))
             (ring_pow k (ring_add k (ring_mul k be u) al) 4) =
            ring_mul k (ring_pow k s 18)
             (ring_add k
               (ring_mul k (ring_neg k al)
                 (ring_sub k
                   (ring_sub k
                     (ring_sub k (ring_mul k (ring_of_num k 57)
                                   (ring_pow k u 15))
                       (ring_mul k (ring_of_num k 247) (ring_pow k u 10)))
                     (ring_mul k (ring_of_num k 171) (ring_pow k u 5)))
                   (ring_1 k)))
               (ring_mul k be
                 (ring_mul k (ring_pow k u 4)
                   (ring_add k
                     (ring_add k (ring_sub k (ring_pow k u 15)
                                   (ring_mul k (ring_of_num k 171)
                                     (ring_pow k u 10)))
                       (ring_mul k (ring_of_num k 247) (ring_pow k u 5)))
                     (ring_of_num k 57)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `be:A`; `s:A`] ICU_GOLDEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `c:A`; `u:A`] ICU_DATUM_G_C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `ring_pow k s 2 = ring_of_num k 5:A` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV);;

let RS_ICO_DATUM_GAM = prove
 (`!(k:A ring) al be s u.
        field k /\ ring_char k = 0 /\ al IN ring_carrier k /\
        be IN ring_carrier k /\ s IN ring_carrier k /\ u IN ring_carrier k /\
        ring_mul k al be = ring_neg k s /\
        ring_mul k (ring_of_num k 2) (ring_pow k al 2) =
        ring_sub k (ring_neg k (ring_of_num k 5)) s /\
        ring_mul k (ring_of_num k 2) (ring_pow k be 2) =
        ring_sub k s (ring_of_num k 5) /\
        ring_pow k s 2 = ring_of_num k 5
        ==> ring_mul k
             (ring_add k
               (ring_add k
                 (ring_sub k (ring_pow k
                               (ring_add k (ring_mul k (ring_neg k al) u) be)
                               15)
                   (ring_mul k (ring_of_num k 171)
                     (ring_mul k
                       (ring_pow k (ring_add k (ring_mul k (ring_neg k al) u)
                                     be)
                         10)
                       (ring_pow k (ring_add k (ring_mul k be u) al) 5))))
                 (ring_mul k (ring_of_num k 247)
                   (ring_mul k (ring_pow k
                                 (ring_add k (ring_mul k (ring_neg k al) u) be)
                                 5)
                     (ring_pow k (ring_add k (ring_mul k be u) al) 10))))
               (ring_mul k (ring_of_num k 57)
                 (ring_pow k (ring_add k (ring_mul k be u) al) 15)))
             (ring_pow k (ring_add k (ring_mul k (ring_neg k al) u) be) 4) =
            ring_mul k (ring_pow k s 18)
             (ring_add k
               (ring_mul k be
                 (ring_sub k
                   (ring_sub k
                     (ring_sub k (ring_mul k (ring_of_num k 57)
                                   (ring_pow k u 15))
                       (ring_mul k (ring_of_num k 247) (ring_pow k u 10)))
                     (ring_mul k (ring_of_num k 171) (ring_pow k u 5)))
                   (ring_1 k)))
               (ring_mul k al
                 (ring_mul k (ring_pow k u 4)
                   (ring_add k
                     (ring_add k (ring_sub k (ring_pow k u 15)
                                   (ring_mul k (ring_of_num k 171)
                                     (ring_pow k u 10)))
                       (ring_mul k (ring_of_num k 247) (ring_pow k u 5)))
                     (ring_of_num k 57)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `be:A`; `s:A`] ICU_GOLDEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `c:A`; `u:A`] ICU_DATUM_GAM_C) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `ring_pow k s 2 = ring_of_num k 5:A` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Carrier facts and homogeneity of the Klein forms.                         *)
(* ------------------------------------------------------------------------- *)

let ICU_KLEIN_HOM_CARRIER = prove
 (`!k:A ring n d.
        n IN ring_carrier k /\ d IN ring_carrier k
        ==> rs_klein_vhom k n d IN ring_carrier k /\
            rs_klein_hhom k n d IN ring_carrier k /\
            rs_klein_thom k n d IN ring_carrier k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rs_klein_vhom; rs_klein_hhom; rs_klein_thom] THEN
  RING_CARRIER_TAC);;

let ICU_VHOM_SCALE = prove
 (`!k:A ring a x y.
        a IN ring_carrier k /\ x IN ring_carrier k /\ y IN ring_carrier k
        ==> rs_klein_vhom k (ring_mul k a x) (ring_mul k a y) =
            ring_mul k (ring_pow k a 12) (rs_klein_vhom k x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rs_klein_vhom] THEN RING_TAC);;

let ICU_HHOM_SCALE = prove
 (`!k:A ring a x y.
        a IN ring_carrier k /\ x IN ring_carrier k /\ y IN ring_carrier k
        ==> rs_klein_hhom k (ring_mul k a x) (ring_mul k a y) =
            ring_mul k (ring_pow k a 20) (rs_klein_hhom k x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rs_klein_hhom] THEN RING_TAC);;

let ICU_THOM_SCALE = prove
 (`!k:A ring a x y.
        a IN ring_carrier k /\ x IN ring_carrier k /\ y IN ring_carrier k
        ==> rs_klein_thom k (ring_mul k a x) (ring_mul k a y) =
            ring_mul k (ring_pow k a 30) (rs_klein_thom k x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rs_klein_thom] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The atoms al = z - z^4, be = z^2 - z^3, s = rs_sqrt_five z of a fifth     *)
(* root of unity z <> 1 satisfy the four relations.                          *)
(* ------------------------------------------------------------------------- *)

let ICU_ROOT5 = prove
 (`!k:A ring z.
        field k /\ z IN ring_carrier k /\
        ring_pow k z 5 = ring_1 k /\ ~(z = ring_1 k)
        ==> ring_mul k (ring_sub k z (ring_pow k z 4))
             (ring_sub k (ring_pow k z 2) (ring_pow k z 3)) =
            ring_neg k (rs_sqrt_five k z) /\
            ring_mul k (ring_of_num k 2)
             (ring_pow k (ring_sub k z (ring_pow k z 4)) 2) =
            ring_sub k (ring_neg k (ring_of_num k 5)) (rs_sqrt_five k z) /\
            ring_mul k (ring_of_num k 2)
             (ring_pow k (ring_sub k (ring_pow k z 2) (ring_pow k z 3)) 2) =
            ring_sub k (rs_sqrt_five k z) (ring_of_num k 5) /\
            ring_pow k (rs_sqrt_five k z) 2 = ring_of_num k 5`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add k (ring_add k (ring_add k (ring_add k (ring_1 k) z)
      (ring_pow k z 2)) (ring_pow k z 3)) (ring_pow k z 4) = ring_0 k:A`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_sub k z (ring_1 k):A`;
     `ring_add k (ring_add k (ring_add k (ring_add k (ring_1 k) z)
        (ring_pow k z 2)) (ring_pow k z 3)) (ring_pow k z 4):A`]
     INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN CONJ_TAC THEN
      RING_CARRIER_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN RING_TAC;
    REWRITE_TAC[rs_sqrt_five] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Division lemmas: a common factor of a quotient, and the numerators of     *)
(* rs_beta and rs_gamma at n / d.                                            *)
(* ------------------------------------------------------------------------- *)

let ICU_DIV_CANCEL = prove
 (`!k:A ring a x y.
        field k /\ a IN ring_carrier k /\ x IN ring_carrier k /\
        y IN ring_carrier k /\ ~(a = ring_0 k)
        ==> ring_div k (ring_mul k a x) (ring_mul k a y) = ring_div k x y`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ring_div; RING_INV_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] RING_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `y:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN RING_TAC);;

let ICU_BH_DIV = prove
 (`!k:A ring m e.
        field k /\ m IN ring_carrier k /\ e IN ring_carrier k /\
        ~(e = ring_0 k)
        ==> ring_mul k (ring_pow k e 15)
             (ring_sub k
               (ring_sub k
                 (ring_sub k (ring_mul k (ring_of_num k 57)
                               (ring_pow k (ring_div k m e) 15))
                   (ring_mul k (ring_of_num k 247)
                     (ring_pow k (ring_div k m e) 10)))
                 (ring_mul k (ring_of_num k 171)
                   (ring_pow k (ring_div k m e) 5)))
               (ring_1 k)) =
            ring_sub k
             (ring_sub k
               (ring_sub k (ring_mul k (ring_of_num k 57) (ring_pow k m 15))
                 (ring_mul k (ring_of_num k 247)
                   (ring_mul k (ring_pow k m 10) (ring_pow k e 5))))
               (ring_mul k (ring_of_num k 171)
                 (ring_mul k (ring_pow k m 5) (ring_pow k e 10))))
             (ring_pow k e 15)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN RING_TAC);;

let ICU_GH_DIV = prove
 (`!k:A ring m e.
        field k /\ m IN ring_carrier k /\ e IN ring_carrier k /\
        ~(e = ring_0 k)
        ==> ring_mul k (ring_pow k e 15)
             (ring_add k
               (ring_add k
                 (ring_sub k (ring_pow k (ring_div k m e) 15)
                   (ring_mul k (ring_of_num k 171)
                     (ring_pow k (ring_div k m e) 10)))
                 (ring_mul k (ring_of_num k 247)
                   (ring_pow k (ring_div k m e) 5)))
               (ring_of_num k 57)) =
            ring_add k
             (ring_add k
               (ring_sub k (ring_pow k m 15)
                 (ring_mul k (ring_of_num k 171)
                   (ring_mul k (ring_pow k m 10) (ring_pow k e 5))))
               (ring_mul k (ring_of_num k 247)
                 (ring_mul k (ring_pow k m 5) (ring_pow k e 10))))
             (ring_mul k (ring_of_num k 57) (ring_pow k e 15))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Ring identities behind the values of rs_beta and rs_gamma at n / d and u. *)
(* ------------------------------------------------------------------------- *)

let ICU_QUOT_CORE_B = prove
 (`!k:A ring x t b w f e q.
        x IN ring_carrier k /\ t IN ring_carrier k /\ b IN ring_carrier k /\
        w IN ring_carrier k /\ f IN ring_carrier k /\ e IN ring_carrier k /\
        q IN ring_carrier k /\
        ring_mul k x (ring_mul k (ring_mul k q (ring_pow k w 4))
                       (ring_pow k f 4)) = ring_mul k t b
        ==> ring_mul k x
             (ring_mul k (ring_mul k q e)
               (ring_pow k (ring_mul k (ring_pow k e 12) (ring_mul k w f))
                 4)) =
            ring_mul k (ring_mul k (ring_pow k e 30) t)
             (ring_mul k (ring_mul k (ring_pow k e 15) b) (ring_pow k e 4))`,
  REPEAT GEN_TAC THEN RING_TAC);;

let ICU_QUOT_CORE_G = prove
 (`!k:A ring x t g w f e q m.
        x IN ring_carrier k /\ t IN ring_carrier k /\ g IN ring_carrier k /\
        w IN ring_carrier k /\ f IN ring_carrier k /\ e IN ring_carrier k /\
        q IN ring_carrier k /\ m IN ring_carrier k /\
        ring_mul k x (ring_mul k q (ring_pow k f 4)) = ring_mul k t g /\
        ring_mul k w e = m
        ==> ring_mul k x
             (ring_mul k (ring_mul k q e)
               (ring_pow k (ring_mul k (ring_pow k e 12) (ring_mul k w f))
                 4)) =
            ring_mul k (ring_mul k (ring_pow k e 30) t)
             (ring_mul k (ring_mul k (ring_pow k e 15) g) (ring_pow k m 4))`,
  REPEAT GEN_TAC THEN RING_TAC);;

let ICU_ONE_CORE_B = prove
 (`!k:A ring x q u f n.
        x IN ring_carrier k /\ q IN ring_carrier k /\ u IN ring_carrier k /\
        f IN ring_carrier k /\ n IN ring_carrier k /\
        ring_mul k x (ring_mul k (ring_mul k q (ring_pow k u 4))
                       (ring_pow k f 4)) = n
        ==> ring_mul k x (ring_mul k q (ring_pow k (ring_mul k u f) 4)) = n`,
  REPEAT GEN_TAC THEN RING_TAC);;

let ICU_ONE_CORE_G = prove
 (`!k:A ring x q u f t g.
        x IN ring_carrier k /\ q IN ring_carrier k /\ u IN ring_carrier k /\
        f IN ring_carrier k /\ t IN ring_carrier k /\ g IN ring_carrier k /\
        ring_mul k x (ring_mul k q (ring_pow k f 4)) = ring_mul k t g
        ==> ring_mul k x (ring_mul k q (ring_pow k (ring_mul k u f) 4)) =
            ring_mul k t (ring_mul k (ring_pow k u 4) g)`,
  REPEAT GEN_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* rs_beta and rs_gamma multiplied out: at w with an extra scale e, at n /   *)
(* d, and at u itself.                                                       *)
(* ------------------------------------------------------------------------- *)

let ICU_BETA_VAL = prove
 (`!k:A ring w e.
        field k /\ ring_char k = 0 /\ w IN ring_carrier k /\
        e IN ring_carrier k /\ ~(rs_klein_v k w = ring_0 k)
        ==> ring_mul k (rs_beta k w)
             (ring_mul k (ring_mul k (ring_of_num k 144) e)
               (ring_pow k (ring_mul k (ring_pow k e 12) (rs_klein_v k w))
                 4)) =
            ring_mul k (ring_mul k (ring_pow k e 30) (rs_klein_t k w))
             (ring_mul k
               (ring_mul k (ring_pow k e 15)
                 (ring_sub k
                   (ring_sub k
                     (ring_sub k (ring_mul k (ring_of_num k 57)
                                   (ring_pow k w 15))
                       (ring_mul k (ring_of_num k 247) (ring_pow k w 10)))
                     (ring_mul k (ring_of_num k 171) (ring_pow k w 5)))
                   (ring_1 k)))
               (ring_pow k e 4))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`] KLF_FORMS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub k (ring_add k (ring_pow k w 10)
      (ring_mul k (ring_of_num k 11) (ring_pow k w 5))) (ring_1 k) IN
    ring_carrier (k:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(rs_klein_v k w = ring_0 k:A)` THEN
  REWRITE_TAC[rs_klein_v; rs_beta] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC ICU_QUOT_CORE_B THEN REPEAT CONJ_TAC THEN
  TRY(RING_CARRIER_TAC THEN NO_TAC) THEN
  MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; RING_POW; RING_MUL;
               RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let ICU_GAMMA_VAL = prove
 (`!k:A ring w e m.
        field k /\ ring_char k = 0 /\ w IN ring_carrier k /\
        e IN ring_carrier k /\ m IN ring_carrier k /\
        ~(rs_klein_v k w = ring_0 k) /\ ring_mul k w e = m
        ==> ring_mul k (rs_gamma k w)
             (ring_mul k (ring_mul k (ring_of_num k 144) e)
               (ring_pow k (ring_mul k (ring_pow k e 12) (rs_klein_v k w))
                 4)) =
            ring_mul k (ring_mul k (ring_pow k e 30) (rs_klein_t k w))
             (ring_mul k
               (ring_mul k (ring_pow k e 15)
                 (ring_add k
                   (ring_add k
                     (ring_sub k (ring_pow k w 15)
                       (ring_mul k (ring_of_num k 171) (ring_pow k w 10)))
                     (ring_mul k (ring_of_num k 247) (ring_pow k w 5)))
                   (ring_of_num k 57)))
               (ring_pow k m 4))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`] KLF_FORMS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub k (ring_add k (ring_pow k w 10)
      (ring_mul k (ring_of_num k 11) (ring_pow k w 5))) (ring_1 k) IN
    ring_carrier (k:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(rs_klein_v k w = ring_0 k:A)` THEN
  REWRITE_TAC[rs_klein_v; rs_gamma] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC ICU_QUOT_CORE_G THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THEN
  MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; RING_POW; RING_MUL;
               RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let ICU_BETA_QUOT = prove
 (`!k:A ring m e.
        field k /\ ring_char k = 0 /\ m IN ring_carrier k /\
        e IN ring_carrier k /\ ~(e = ring_0 k) /\
        ~(rs_klein_vhom k m e = ring_0 k)
        ==> ring_mul k (rs_beta k (ring_div k m e))
             (ring_mul k (ring_mul k (ring_of_num k 144) e)
               (ring_pow k (rs_klein_vhom k m e) 4)) =
            ring_mul k (rs_klein_thom k m e)
             (ring_mul k
               (ring_sub k
                 (ring_sub k
                   (ring_sub k (ring_mul k (ring_of_num k 57)
                                 (ring_pow k m 15))
                     (ring_mul k (ring_of_num k 247)
                       (ring_mul k (ring_pow k m 10) (ring_pow k e 5))))
                   (ring_mul k (ring_of_num k 171)
                     (ring_mul k (ring_pow k m 5) (ring_pow k e 10))))
                 (ring_pow k e 15))
               (ring_pow k e 4))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A`; `e:A`] ICU_BH_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A`; `e:A`] RS_KLEIN_FORMS_DIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM)
   (SUBST1_TAC o SYM o CONJUNCT2)) THEN
  MATCH_MP_TAC ICU_BETA_VAL THEN ASM_SIMP_TAC[RING_DIV] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~(ring_mul k (ring_pow k e 12)
                  (rs_klein_v k (ring_div k m e)) = ring_0 k:A)` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW]);;

let ICU_GAMMA_QUOT = prove
 (`!k:A ring m e.
        field k /\ ring_char k = 0 /\ m IN ring_carrier k /\
        e IN ring_carrier k /\ ~(e = ring_0 k) /\
        ~(rs_klein_vhom k m e = ring_0 k)
        ==> ring_mul k (rs_gamma k (ring_div k m e))
             (ring_mul k (ring_mul k (ring_of_num k 144) e)
               (ring_pow k (rs_klein_vhom k m e) 4)) =
            ring_mul k (rs_klein_thom k m e)
             (ring_mul k
               (ring_add k
                 (ring_add k
                   (ring_sub k (ring_pow k m 15)
                     (ring_mul k (ring_of_num k 171)
                       (ring_mul k (ring_pow k m 10) (ring_pow k e 5))))
                   (ring_mul k (ring_of_num k 247)
                     (ring_mul k (ring_pow k m 5) (ring_pow k e 10))))
                 (ring_mul k (ring_of_num k 57) (ring_pow k e 15)))
               (ring_pow k m 4))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A`; `e:A`] ICU_GH_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A`; `e:A`] RS_KLEIN_FORMS_DIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM)
   (SUBST1_TAC o SYM o CONJUNCT2)) THEN
  MATCH_MP_TAC ICU_GAMMA_VAL THEN ASM_SIMP_TAC[RING_DIV; FIELD_DIV_RMUL] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~(ring_mul k (ring_pow k e 12)
                  (rs_klein_v k (ring_div k m e)) = ring_0 k:A)` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW]);;

let ICU_BETA_GAMMA_ONE = prove
 (`!k:A ring u.
        field k /\ ring_char k = 0 /\ u IN ring_carrier k /\
        ~(rs_klein_v k u = ring_0 k)
        ==> ring_mul k (rs_beta k u)
             (ring_mul k (ring_of_num k 144)
               (ring_pow k (rs_klein_v k u) 4)) =
            ring_mul k (rs_klein_t k u)
             (ring_sub k
               (ring_sub k
                 (ring_sub k (ring_mul k (ring_of_num k 57)
                               (ring_pow k u 15))
                   (ring_mul k (ring_of_num k 247) (ring_pow k u 10)))
                 (ring_mul k (ring_of_num k 171) (ring_pow k u 5)))
               (ring_1 k)) /\
            ring_mul k (rs_gamma k u)
             (ring_mul k (ring_of_num k 144)
               (ring_pow k (rs_klein_v k u) 4)) =
            ring_mul k (rs_klein_t k u)
             (ring_mul k (ring_pow k u 4)
               (ring_add k
                 (ring_add k (ring_sub k (ring_pow k u 15)
                               (ring_mul k (ring_of_num k 171)
                                 (ring_pow k u 10)))
                   (ring_mul k (ring_of_num k 247) (ring_pow k u 5)))
                 (ring_of_num k 57)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] KLF_FORMS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub k (ring_add k (ring_pow k u 10)
      (ring_mul k (ring_of_num k 11) (ring_pow k u 5))) (ring_1 k) IN
    ring_carrier (k:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(rs_klein_v k u = ring_0 k:A)` THEN
  REWRITE_TAC[rs_klein_v; rs_beta; rs_gamma] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC ICU_ONE_CORE_B; MATCH_MP_TAC ICU_ONE_CORE_G] THEN
  REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THEN
  MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; RING_POW; RING_MUL;
               RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The covariance identities of icoU, after the values above.                *)
(* ------------------------------------------------------------------------- *)

let ICU_COV_MUL_B = prove
 (`!k:A ring q si s e al be rbw rbu rgu tt vv bb gg u.
        q IN ring_carrier k /\ si IN ring_carrier k /\ s IN ring_carrier k /\
        e IN ring_carrier k /\ al IN ring_carrier k /\
        be IN ring_carrier k /\ rbw IN ring_carrier k /\
        rbu IN ring_carrier k /\ rgu IN ring_carrier k /\
        tt IN ring_carrier k /\ vv IN ring_carrier k /\
        bb IN ring_carrier k /\ gg IN ring_carrier k /\ u IN ring_carrier k /\
        ring_mul k rbw
         (ring_mul k (ring_mul k q e)
           (ring_pow k (ring_mul k (ring_pow k s 12) vv) 4)) =
        ring_mul k (ring_mul k (ring_pow k s 30) tt)
         (ring_mul k (ring_pow k s 18)
           (ring_add k (ring_mul k (ring_neg k al) bb)
             (ring_mul k be (ring_mul k (ring_pow k u 4) gg)))) /\
        ring_mul k rbu (ring_mul k q (ring_pow k vv 4)) =
        ring_mul k tt bb /\
        ring_mul k rgu (ring_mul k q (ring_pow k vv 4)) =
        ring_mul k tt (ring_mul k (ring_pow k u 4) gg)
        ==> ring_mul k (ring_mul k (ring_mul k si e) rbw)
             (ring_mul k (ring_mul k q e)
               (ring_pow k (ring_mul k (ring_pow k s 12) vv) 4)) =
            ring_mul k
             (ring_add k (ring_mul k (ring_mul k si (ring_neg k al)) rbu)
               (ring_mul k (ring_mul k si be) rgu))
             (ring_mul k (ring_mul k q e)
               (ring_pow k (ring_mul k (ring_pow k s 12) vv) 4))`,
  REPEAT GEN_TAC THEN RING_TAC);;

let ICU_COV_MUL_G = prove
 (`!k:A ring q si s e al be rgw rbu rgu tt vv bb gg u.
        q IN ring_carrier k /\ si IN ring_carrier k /\ s IN ring_carrier k /\
        e IN ring_carrier k /\ al IN ring_carrier k /\
        be IN ring_carrier k /\ rgw IN ring_carrier k /\
        rbu IN ring_carrier k /\ rgu IN ring_carrier k /\
        tt IN ring_carrier k /\ vv IN ring_carrier k /\
        bb IN ring_carrier k /\ gg IN ring_carrier k /\ u IN ring_carrier k /\
        ring_mul k rgw
         (ring_mul k (ring_mul k q e)
           (ring_pow k (ring_mul k (ring_pow k s 12) vv) 4)) =
        ring_mul k (ring_mul k (ring_pow k s 30) tt)
         (ring_mul k (ring_pow k s 18)
           (ring_add k (ring_mul k be bb)
             (ring_mul k al (ring_mul k (ring_pow k u 4) gg)))) /\
        ring_mul k rbu (ring_mul k q (ring_pow k vv 4)) =
        ring_mul k tt bb /\
        ring_mul k rgu (ring_mul k q (ring_pow k vv 4)) =
        ring_mul k tt (ring_mul k (ring_pow k u 4) gg)
        ==> ring_mul k (ring_mul k (ring_mul k si e) rgw)
             (ring_mul k (ring_mul k q e)
               (ring_pow k (ring_mul k (ring_pow k s 12) vv) 4)) =
            ring_mul k
             (ring_add k (ring_mul k (ring_mul k si be) rbu)
               (ring_mul k (ring_mul k si al) rgu))
             (ring_mul k (ring_mul k q e)
               (ring_pow k (ring_mul k (ring_pow k s 12) vv) 4))`,
  REPEAT GEN_TAC THEN RING_TAC);;

let ICU_COV_CORE = prove
 (`!k:A ring q si s e al be rbw rgw rbu rgu tt vv bb gg u.
        field k /\
        q IN ring_carrier k /\ si IN ring_carrier k /\ s IN ring_carrier k /\
        e IN ring_carrier k /\ al IN ring_carrier k /\
        be IN ring_carrier k /\ rbw IN ring_carrier k /\
        rgw IN ring_carrier k /\
        rbu IN ring_carrier k /\ rgu IN ring_carrier k /\
        tt IN ring_carrier k /\ vv IN ring_carrier k /\
        bb IN ring_carrier k /\ gg IN ring_carrier k /\ u IN ring_carrier k /\
        ~(q = ring_0 k) /\ ~(e = ring_0 k) /\ ~(s = ring_0 k) /\
        ~(vv = ring_0 k) /\
        ring_mul k rbw
         (ring_mul k (ring_mul k q e)
           (ring_pow k (ring_mul k (ring_pow k s 12) vv) 4)) =
        ring_mul k (ring_mul k (ring_pow k s 30) tt)
         (ring_mul k (ring_pow k s 18)
           (ring_add k (ring_mul k (ring_neg k al) bb)
             (ring_mul k be (ring_mul k (ring_pow k u 4) gg)))) /\
        ring_mul k rgw
         (ring_mul k (ring_mul k q e)
           (ring_pow k (ring_mul k (ring_pow k s 12) vv) 4)) =
        ring_mul k (ring_mul k (ring_pow k s 30) tt)
         (ring_mul k (ring_pow k s 18)
           (ring_add k (ring_mul k be bb)
             (ring_mul k al (ring_mul k (ring_pow k u 4) gg)))) /\
        ring_mul k rbu (ring_mul k q (ring_pow k vv 4)) =
        ring_mul k tt bb /\
        ring_mul k rgu (ring_mul k q (ring_pow k vv 4)) =
        ring_mul k tt (ring_mul k (ring_pow k u 4) gg)
        ==> ring_mul k (ring_mul k si e) rbw =
            ring_add k (ring_mul k (ring_mul k si (ring_neg k al)) rbu)
             (ring_mul k (ring_mul k si be) rgu) /\
            ring_mul k (ring_mul k si e) rgw =
            ring_add k (ring_mul k (ring_mul k si be) rbu)
             (ring_mul k (ring_mul k si al) rgu)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul k (ring_pow k s 12) vv IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k q e)
     (ring_pow k (ring_mul k (ring_pow k s 12) vv) 4) IN
    ring_carrier (k:A ring) /\
    ~(ring_mul k (ring_mul k q e)
       (ring_pow k (ring_mul k (ring_pow k s 12) vv) 4) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_MUL] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`;
    `ring_mul k (ring_mul k q e)
      (ring_pow k (ring_mul k (ring_pow k s 12) vv) 4):A`]
    INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:A`; `si:A`; `s:A`; `e:A`; `al:A`; `be:A`;
                   `rbw:A`; `rbu:A`; `rgu:A`; `tt:A`; `vv:A`; `bb:A`;
                   `gg:A`; `u:A`] ICU_COV_MUL_B);
    MP_TAC(ISPECL [`k:A ring`; `q:A`; `si:A`; `s:A`; `e:A`; `al:A`; `be:A`;
                   `rgw:A`; `rbu:A`; `rgu:A`; `tt:A`; `vv:A`; `bb:A`;
                   `gg:A`; `u:A`] ICU_COV_MUL_G)] THEN
  ANTS_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The matrix (1/s) [[-al, be], [be, al]] is an icosahedral symmetry.        *)
(* ------------------------------------------------------------------------- *)

let ICU_S_FACTS = prove
 (`!k:A ring s.
        field k /\ ring_char k = 0 /\ s IN ring_carrier k /\
        ring_pow k s 2 = ring_of_num k 5
        ==> ~(s = ring_0 k) /\ ring_inv k s IN ring_carrier k /\
            ~(ring_inv k s = ring_0 k) /\
            ring_mul k s (ring_inv k s) = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(s:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A`; `2`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM_EQ_0;
                 DIVIDES_ZERO] THEN
    ARITH_TAC;
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_RINV]]);;

let ICU_SUMSQ = prove
 (`!k:A ring al be s.
        field k /\ ring_char k = 0 /\
        al IN ring_carrier k /\ be IN ring_carrier k /\ s IN ring_carrier k /\
        ring_mul k (ring_of_num k 2) (ring_pow k al 2) =
        ring_sub k (ring_neg k (ring_of_num k 5)) s /\
        ring_mul k (ring_of_num k 2) (ring_pow k be 2) =
        ring_sub k s (ring_of_num k 5) /\
        ring_pow k s 2 = ring_of_num k 5
        ==> ring_add k (ring_pow k al 2) (ring_pow k be 2) =
            ring_neg k (ring_pow k s 2)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `ring_of_num k 2:A`]
    INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; RING_OF_NUM_EQ_0;
               DIVIDES_ZERO] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THEN
  RING_TAC);;

let ICU_DET_CORE = prove
 (`!k:A ring al be s.
        al IN ring_carrier k /\ be IN ring_carrier k /\ s IN ring_carrier k /\
        ring_inv k s IN ring_carrier k /\
        ring_mul k s (ring_inv k s) = ring_1 k /\
        ring_add k (ring_pow k al 2) (ring_pow k be 2) =
        ring_neg k (ring_pow k s 2)
        ==> ring_sub k
             (ring_mul k (ring_mul k (ring_inv k s) (ring_neg k al))
               (ring_mul k (ring_inv k s) al))
             (ring_mul k (ring_mul k (ring_inv k s) be)
               (ring_mul k (ring_inv k s) be)) =
            ring_1 k`,
  REPEAT GEN_TAC THEN RING_TAC);;

let ICU_SYM_DET = prove
 (`!k:A ring al be s g00 g01 g10 g11.
        field k /\ ring_char k = 0 /\
        al IN ring_carrier k /\ be IN ring_carrier k /\ s IN ring_carrier k /\
        ring_mul k al be = ring_neg k s /\
        ring_mul k (ring_of_num k 2) (ring_pow k al 2) =
        ring_sub k (ring_neg k (ring_of_num k 5)) s /\
        ring_mul k (ring_of_num k 2) (ring_pow k be 2) =
        ring_sub k s (ring_of_num k 5) /\
        ring_pow k s 2 = ring_of_num k 5 /\
        g00 = ring_mul k (ring_inv k s) (ring_neg k al) /\
        g01 = ring_mul k (ring_inv k s) be /\
        g10 = ring_mul k (ring_inv k s) be /\
        g11 = ring_mul k (ring_inv k s) al
        ==> ring_sub k (ring_mul k g00 g11) (ring_mul k g01 g10) = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A`] ICU_S_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `be:A`; `s:A`] ICU_SUMSQ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ICU_DET_CORE THEN ASM_REWRITE_TAC[]);;

let ICU_SYM_FORM_TAC sth ath =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A`] ICU_S_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k (ring_mul k (ring_inv k s) (ring_neg k al)) n)
     (ring_mul k (ring_mul k (ring_inv k s) be) d) =
    ring_mul k (ring_inv k s)
     (ring_add k (ring_mul k (ring_neg k al) n) (ring_mul k be d)) /\
    ring_add k (ring_mul k (ring_mul k (ring_inv k s) be) n)
     (ring_mul k (ring_mul k (ring_inv k s) al) d) =
    ring_mul k (ring_inv k (s:A))
     (ring_add k (ring_mul k be n) (ring_mul k al d))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_inv k s:A`;
    `ring_add k (ring_mul k (ring_neg k al) n) (ring_mul k be d):A`;
    `ring_add k (ring_mul k be n) (ring_mul k al d):A`] sth) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `be:A`; `s:A`; `n:A`; `d:A`] ath) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:A`; `d:A`] ICU_KLEIN_HOM_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_mul k s (ring_inv k s) = ring_1 k:A` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC;;

let ICU_SYM_VHOM = prove
 (`!k:A ring al be s g00 g01 g10 g11.
        field k /\ ring_char k = 0 /\
        al IN ring_carrier k /\ be IN ring_carrier k /\ s IN ring_carrier k /\
        ring_mul k al be = ring_neg k s /\
        ring_mul k (ring_of_num k 2) (ring_pow k al 2) =
        ring_sub k (ring_neg k (ring_of_num k 5)) s /\
        ring_mul k (ring_of_num k 2) (ring_pow k be 2) =
        ring_sub k s (ring_of_num k 5) /\
        ring_pow k s 2 = ring_of_num k 5 /\
        g00 = ring_mul k (ring_inv k s) (ring_neg k al) /\
        g01 = ring_mul k (ring_inv k s) be /\
        g10 = ring_mul k (ring_inv k s) be /\
        g11 = ring_mul k (ring_inv k s) al
        ==> !n d. n IN ring_carrier k /\ d IN ring_carrier k
                  ==> rs_klein_vhom k
                       (ring_add k (ring_mul k g00 n) (ring_mul k g01 d))
                       (ring_add k (ring_mul k g10 n) (ring_mul k g11 d)) =
                      rs_klein_vhom k n d`,
  ICU_SYM_FORM_TAC ICU_VHOM_SCALE RS_KLEIN_VHOM_ATOMS_U);;

let ICU_SYM_HHOM = prove
 (`!k:A ring al be s g00 g01 g10 g11.
        field k /\ ring_char k = 0 /\
        al IN ring_carrier k /\ be IN ring_carrier k /\ s IN ring_carrier k /\
        ring_mul k al be = ring_neg k s /\
        ring_mul k (ring_of_num k 2) (ring_pow k al 2) =
        ring_sub k (ring_neg k (ring_of_num k 5)) s /\
        ring_mul k (ring_of_num k 2) (ring_pow k be 2) =
        ring_sub k s (ring_of_num k 5) /\
        ring_pow k s 2 = ring_of_num k 5 /\
        g00 = ring_mul k (ring_inv k s) (ring_neg k al) /\
        g01 = ring_mul k (ring_inv k s) be /\
        g10 = ring_mul k (ring_inv k s) be /\
        g11 = ring_mul k (ring_inv k s) al
        ==> !n d. n IN ring_carrier k /\ d IN ring_carrier k
                  ==> rs_klein_hhom k
                       (ring_add k (ring_mul k g00 n) (ring_mul k g01 d))
                       (ring_add k (ring_mul k g10 n) (ring_mul k g11 d)) =
                      rs_klein_hhom k n d`,
  ICU_SYM_FORM_TAC ICU_HHOM_SCALE RS_KLEIN_HHOM_ATOMS_U);;

let ICU_SYM_THOM = prove
 (`!k:A ring al be s g00 g01 g10 g11.
        field k /\ ring_char k = 0 /\
        al IN ring_carrier k /\ be IN ring_carrier k /\ s IN ring_carrier k /\
        ring_mul k al be = ring_neg k s /\
        ring_mul k (ring_of_num k 2) (ring_pow k al 2) =
        ring_sub k (ring_neg k (ring_of_num k 5)) s /\
        ring_mul k (ring_of_num k 2) (ring_pow k be 2) =
        ring_sub k s (ring_of_num k 5) /\
        ring_pow k s 2 = ring_of_num k 5 /\
        g00 = ring_mul k (ring_inv k s) (ring_neg k al) /\
        g01 = ring_mul k (ring_inv k s) be /\
        g10 = ring_mul k (ring_inv k s) be /\
        g11 = ring_mul k (ring_inv k s) al
        ==> !n d. n IN ring_carrier k /\ d IN ring_carrier k
                  ==> rs_klein_thom k
                       (ring_add k (ring_mul k g00 n) (ring_mul k g01 d))
                       (ring_add k (ring_mul k g10 n) (ring_mul k g11 d)) =
                      rs_klein_thom k n d`,
  ICU_SYM_FORM_TAC ICU_THOM_SCALE RS_KLEIN_THOM_ATOMS_U);;

let ICU_SYM_COV = prove
 (`!k:A ring al be s g00 g01 g10 g11.
        field k /\ ring_char k = 0 /\
        al IN ring_carrier k /\ be IN ring_carrier k /\ s IN ring_carrier k /\
        ring_mul k al be = ring_neg k s /\
        ring_mul k (ring_of_num k 2) (ring_pow k al 2) =
        ring_sub k (ring_neg k (ring_of_num k 5)) s /\
        ring_mul k (ring_of_num k 2) (ring_pow k be 2) =
        ring_sub k s (ring_of_num k 5) /\
        ring_pow k s 2 = ring_of_num k 5 /\
        g00 = ring_mul k (ring_inv k s) (ring_neg k al) /\
        g01 = ring_mul k (ring_inv k s) be /\
        g10 = ring_mul k (ring_inv k s) be /\
        g11 = ring_mul k (ring_inv k s) al
        ==> !u. u IN ring_carrier k /\
                ~(rs_klein_v k u = ring_0 k) /\
                ~(ring_add k (ring_mul k g10 u) g11 = ring_0 k)
                ==> ring_mul k (ring_add k (ring_mul k g10 u) g11)
                     (rs_beta k (rs_moeb k (g00,g01,g10,g11) u)) =
                    ring_add k (ring_mul k g00 (rs_beta k u))
                     (ring_mul k g01 (rs_gamma k u)) /\
                    ring_mul k (ring_add k (ring_mul k g10 u) g11)
                     (rs_gamma k (rs_moeb k (g00,g01,g10,g11) u)) =
                    ring_add k (ring_mul k g10 (rs_beta k u))
                     (ring_mul k g11 (rs_gamma k u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A`] ICU_S_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `u:A` THEN STRIP_TAC THEN REWRITE_TAC[rs_moeb] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k (ring_mul k (ring_inv k s) be) u)
     (ring_mul k (ring_inv k s) al) =
    ring_mul k (ring_inv k s) (ring_add k (ring_mul k be u) al) /\
    ring_add k (ring_mul k (ring_mul k (ring_inv k s) (ring_neg k al)) u)
     (ring_mul k (ring_inv k s) be) =
    ring_mul k (ring_inv k (s:A))
     (ring_add k (ring_mul k (ring_neg k al) u) be)`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k (ring_neg k al) u) be IN ring_carrier (k:A ring) /\
    ring_add k (ring_mul k be u) al IN ring_carrier k /\
    ~(ring_add k (ring_mul k be u) al = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(ring_mul k (ring_inv k s)
                    (ring_add k (ring_mul k be u) al) = ring_0 k:A)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_inv k s:A`;
    `ring_add k (ring_mul k (ring_neg k al) u) be:A`;
    `ring_add k (ring_mul k be u) al:A`] ICU_DIV_CANCEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `be:A`; `s:A`; `u:A`; `ring_1 k:A`]
    RS_KLEIN_VHOM_ATOMS_U) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID; RS_KLEIN_VHOM_ONE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `be:A`; `s:A`; `u:A`; `ring_1 k:A`]
    RS_KLEIN_THOM_ATOMS_U) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID; RS_KLEIN_THOM_ONE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] KLF_FORMS_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] KLF_BETA_GAMMA_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_div k (ring_add k (ring_mul k (ring_neg k al) u) be)
       (ring_add k (ring_mul k be u) al):A`] KLF_BETA_GAMMA_CARRIER) THEN
  ASM_SIMP_TAC[RING_DIV] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(rs_klein_vhom k (ring_add k (ring_mul k (ring_neg k al) u) be)
       (ring_add k (ring_mul k be u) al) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; RING_POW] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `be:A`; `s:A`; `u:A`]
    RS_ICO_DATUM_G) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `al:A`; `be:A`; `s:A`; `u:A`]
    RS_ICO_DATUM_GAM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_add k (ring_mul k (ring_neg k al) u) be:A`;
    `ring_add k (ring_mul k be u) al:A`] ICU_BETA_QUOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_add k (ring_mul k (ring_neg k al) u) be:A`;
    `ring_add k (ring_mul k be u) al:A`] ICU_GAMMA_QUOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] ICU_BETA_GAMMA_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num k 144:A`; `ring_inv k s:A`;
    `s:A`; `ring_add k (ring_mul k be u) al:A`; `al:A`; `be:A`;
    `rs_beta k (ring_div k (ring_add k (ring_mul k (ring_neg k al) u) be)
       (ring_add k (ring_mul k be u) al)):A`;
    `rs_gamma k (ring_div k (ring_add k (ring_mul k (ring_neg k al) u) be)
       (ring_add k (ring_mul k be u) al)):A`;
    `rs_beta k u:A`; `rs_gamma k u:A`; `rs_klein_t k u:A`; `rs_klein_v k u:A`;
    `ring_sub k
      (ring_sub k
        (ring_sub k (ring_mul k (ring_of_num k 57) (ring_pow k u 15))
          (ring_mul k (ring_of_num k 247) (ring_pow k u 10)))
        (ring_mul k (ring_of_num k 171) (ring_pow k u 5)))
      (ring_1 k):A`;
    `ring_add k
      (ring_add k (ring_sub k (ring_pow k u 15)
                    (ring_mul k (ring_of_num k 171) (ring_pow k u 10)))
        (ring_mul k (ring_of_num k 247) (ring_pow k u 5)))
      (ring_of_num k 57):A`;
    `u:A`] ICU_COV_CORE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    DISCH_THEN ACCEPT_TAC]);;

let ICU_SYMMETRY_ATOMS = prove
 (`!k:A ring al be s g00 g01 g10 g11.
        field k /\ ring_char k = 0 /\
        al IN ring_carrier k /\ be IN ring_carrier k /\ s IN ring_carrier k /\
        ring_mul k al be = ring_neg k s /\
        ring_mul k (ring_of_num k 2) (ring_pow k al 2) =
        ring_sub k (ring_neg k (ring_of_num k 5)) s /\
        ring_mul k (ring_of_num k 2) (ring_pow k be 2) =
        ring_sub k s (ring_of_num k 5) /\
        ring_pow k s 2 = ring_of_num k 5 /\
        g00 = ring_mul k (ring_inv k s) (ring_neg k al) /\
        g01 = ring_mul k (ring_inv k s) be /\
        g10 = ring_mul k (ring_inv k s) be /\
        g11 = ring_mul k (ring_inv k s) al
        ==> rs_ico_symmetry k (g00,g01,g10,g11)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[rs_ico_symmetry] THEN
  MAP_EVERY (fun th ->
    MP_TAC(ISPECL [`k:A ring`; `al:A`; `be:A`; `s:A`; `g00:A`; `g01:A`;
                   `g10:A`; `g11:A`] th))
   [ICU_SYM_DET; ICU_SYM_VHOM; ICU_SYM_HHOM; ICU_SYM_THOM; ICU_SYM_COV] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A`] ICU_S_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let RS_ICO_SYMMETRY_U = prove
 (`!(k:A ring) z.
        field k /\ ring_char k = 0 /\ z IN ring_carrier k /\
        ring_pow k z 5 = ring_1 k /\ ~(z = ring_1 k)
        ==> rs_ico_symmetry k (rs_ico_u k z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_ico_u] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`] ICU_ROOT5) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `ring_sub k z (ring_pow k z 4):A`;
                       `ring_sub k (ring_pow k z 2) (ring_pow k z 3):A`;
                       `rs_sqrt_five k z:A`] ICU_SYMMETRY_ATOMS) THEN
  ASM_REWRITE_TAC[rs_sqrt_five] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* The 5-torsion sections of the Klein curve.                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Inverses of 2, 12, 48 and 864 as multiples of powers of h = 1/6, and a    *)
(* tactic for the polynomial identities with these denominators: RING_TAC   *)
(* with the single hypothesis 6 h = 1 (its cofactor is unique and integral). *)
(* ------------------------------------------------------------------------- *)

let KLT_INV_NUMS = prove
 (`!k:A ring.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k)
        ==> ?h. h IN ring_carrier k /\
                ring_mul k (ring_of_num k 6) h = ring_1 k /\
                ring_inv k (ring_of_num k 2) =
                ring_mul k (ring_of_num k 3) h /\
                ring_inv k (ring_of_num k 12) =
                ring_mul k (ring_of_num k 3) (ring_pow k h 2) /\
                ring_inv k (ring_of_num k 48) =
                ring_mul k (ring_of_num k 27) (ring_pow k h 4) /\
                ring_inv k (ring_of_num k 864) =
                ring_mul k (ring_of_num k 9) (ring_pow k h 5)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num k 6 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_of_num k 6 =
                  ring_mul k (ring_of_num k 2) (ring_of_num (k:A ring) 3)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0;
                   RING_OF_NUM]];
    ALL_TAC] THEN
  EXISTS_TAC `ring_inv k (ring_of_num k 6):A` THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k 6) (ring_inv k (ring_of_num k 6)) =
    ring_1 (k:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (ring_of_num k 6) IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [SIMP_TAC[RING_INV; RING_OF_NUM]; ALL_TAC] THEN
  ABBREV_TAC `h = ring_inv k (ring_of_num k 6):A` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC RING_RINV_UNIQUE THEN
  REWRITE_TAC[RING_OF_NUM] THEN
  (CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC]) THEN
  UNDISCH_TAC `ring_mul k (ring_of_num k 6) h = ring_1 (k:A ring)` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let KLT_ID_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rs_klein_x; rs_klein_y; rs_klein_v; rs_klein_h; rs_klein_t;
              ring_div] THEN
  MP_TAC(ISPEC `k:A ring` KLT_INV_NUMS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h6:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> REWRITE_TAC[th])))) THEN
  RING_TAC;;

(* ------------------------------------------------------------------------- *)
(* The identities behind 2P = (X2,Y2) and P + 2P = (X2,-Y2) for the section  *)
(* P(u) = (X(u),Y(u)) of the Klein curve: X2 = x(2P), Y2 = y(2P), with the   *)
(* tangent slope L and the chord slope L'. Here X(u) - X2 = u q1 q2 and      *)
(* 2 Y(u) = u q1 q2^2 (q1 q2 (u^2 + u - 1) = u^10 + 11 u^5 - 1).             *)
(* ------------------------------------------------------------------------- *)

(* The tangent slope at P(u) = (X(u),Y(u)).                                  *)

let KLT_DOUBLE_SLOPE = prove
 (`!k:A ring u.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k
        ==> ring_mul k
             (ring_div k
               (ring_add k
                 (ring_add k
                   (ring_add k
                     (ring_add k (ring_sub k (ring_pow k u 5)
                                   (ring_mul k (ring_of_num k 2)
                                     (ring_pow k u 4)))
                       (ring_mul k (ring_of_num k 6) (ring_pow k u 3)))
                     (ring_mul k (ring_of_num k 2) (ring_pow k u 2)))
                   (ring_mul k (ring_of_num k 4) u))
                 (ring_1 k))
               (ring_of_num k 2))
             (ring_mul k (ring_of_num k 2) (rs_klein_y k u)) =
            ring_add k (ring_mul k (ring_of_num k 3)
                         (ring_pow k (rs_klein_x k u) 2))
             (ring_div k (ring_neg k (rs_klein_h k u)) (ring_of_num k 48))`,
  KLT_ID_TAC);;

(* The x-coordinate of 2P(u).                                                *)

let KLT_DOUBLE_X = prove
 (`!k:A ring u.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k
        ==> ring_sub k
             (ring_pow k
               (ring_div k
                 (ring_add k
                   (ring_add k
                     (ring_add k
                       (ring_add k (ring_sub k (ring_pow k u 5)
                                     (ring_mul k (ring_of_num k 2)
                                       (ring_pow k u 4)))
                         (ring_mul k (ring_of_num k 6) (ring_pow k u 3)))
                       (ring_mul k (ring_of_num k 2) (ring_pow k u 2)))
                     (ring_mul k (ring_of_num k 4) u))
                   (ring_1 k))
                 (ring_of_num k 2))
               2)
             (ring_mul k (ring_of_num k 2) (rs_klein_x k u)) =
            ring_div k
             (ring_add k
               (ring_add k
                 (ring_add k
                   (ring_add k
                     (ring_sub k
                       (ring_add k
                         (ring_sub k
                           (ring_add k (ring_sub k (ring_pow k u 10)
                                         (ring_mul k (ring_of_num k 12)
                                           (ring_pow k u 9)))
                             (ring_mul k (ring_of_num k 24) (ring_pow k u 8)))
                           (ring_mul k (ring_of_num k 36) (ring_pow k u 7)))
                         (ring_mul k (ring_of_num k 60) (ring_pow k u 6)))
                       (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                     (ring_mul k (ring_of_num k 24) (ring_pow k u 4)))
                   (ring_mul k (ring_of_num k 12) (ring_pow k u 3)))
                 (ring_mul k (ring_of_num k 12) (ring_pow k u 2)))
               (ring_1 k))
             (ring_of_num k 12)`,
  KLT_ID_TAC);;

(* The y-coordinate of 2P(u).                                                *)

let KLT_DOUBLE_Y = prove
 (`!k:A ring u.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k
        ==> ring_sub k
             (ring_mul k
               (ring_div k
                 (ring_add k
                   (ring_add k
                     (ring_add k
                       (ring_add k (ring_sub k (ring_pow k u 5)
                                     (ring_mul k (ring_of_num k 2)
                                       (ring_pow k u 4)))
                         (ring_mul k (ring_of_num k 6) (ring_pow k u 3)))
                       (ring_mul k (ring_of_num k 2) (ring_pow k u 2)))
                     (ring_mul k (ring_of_num k 4) u))
                   (ring_1 k))
                 (ring_of_num k 2))
               (ring_sub k (rs_klein_x k u)
                 (ring_div k
                   (ring_add k
                     (ring_add k
                       (ring_add k
                         (ring_add k
                           (ring_sub k
                             (ring_add k
                               (ring_sub k
                                 (ring_add k (ring_sub k (ring_pow k u 10)
                                               (ring_mul k (ring_of_num k 12)
                                                 (ring_pow k u 9)))
                                   (ring_mul k (ring_of_num k 24)
                                     (ring_pow k u 8)))
                                 (ring_mul k (ring_of_num k 36)
                                   (ring_pow k u 7)))
                               (ring_mul k (ring_of_num k 60)
                                 (ring_pow k u 6)))
                             (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                           (ring_mul k (ring_of_num k 24) (ring_pow k u 4)))
                         (ring_mul k (ring_of_num k 12) (ring_pow k u 3)))
                       (ring_mul k (ring_of_num k 12) (ring_pow k u 2)))
                     (ring_1 k))
                   (ring_of_num k 12))))
             (rs_klein_y k u) =
            ring_div k
             (ring_add k
               (ring_sub k
                 (ring_add k
                   (ring_add k
                     (ring_sub k
                       (ring_add k
                         (ring_sub k
                           (ring_add k
                             (ring_sub k
                               (ring_add k (ring_sub k (ring_pow k u 14)
                                             (ring_mul k (ring_of_num k 4)
                                               (ring_pow k u 13)))
                                 (ring_mul k (ring_of_num k 9)
                                   (ring_pow k u 12)))
                               (ring_mul k (ring_of_num k 15)
                                 (ring_pow k u 11)))
                             (ring_mul k (ring_of_num k 25) (ring_pow k u 10)))
                           (ring_mul k (ring_of_num k 29) (ring_pow k u 9)))
                         (ring_mul k (ring_of_num k 21) (ring_pow k u 8)))
                       (ring_mul k (ring_of_num k 6) (ring_pow k u 7)))
                     (ring_mul k (ring_of_num k 5) (ring_pow k u 6)))
                   (ring_mul k (ring_of_num k 4) (ring_pow k u 4)))
                 (ring_pow k u 3))
               (ring_pow k u 2))
             (ring_of_num k 2)`,
  KLT_ID_TAC);;

(* The slope of the chord from P(u) to 2P(u).                                *)

let KLT_CHORD_SLOPE = prove
 (`!k:A ring u.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k
        ==> ring_mul k
             (ring_div k
               (ring_add k
                 (ring_add k
                   (ring_add k
                     (ring_sub k (ring_add k (ring_neg k (ring_pow k u 5))
                                   (ring_mul k (ring_of_num k 4)
                                     (ring_pow k u 4)))
                       (ring_mul k (ring_of_num k 2) (ring_pow k u 3)))
                     (ring_mul k (ring_of_num k 6) (ring_pow k u 2)))
                   (ring_mul k (ring_of_num k 2) u))
                 (ring_1 k))
               (ring_of_num k 2))
             (ring_sub k
               (ring_div k
                 (ring_add k
                   (ring_add k
                     (ring_add k
                       (ring_add k
                         (ring_sub k
                           (ring_add k
                             (ring_sub k
                               (ring_add k (ring_sub k (ring_pow k u 10)
                                             (ring_mul k (ring_of_num k 12)
                                               (ring_pow k u 9)))
                                 (ring_mul k (ring_of_num k 24)
                                   (ring_pow k u 8)))
                               (ring_mul k (ring_of_num k 36)
                                 (ring_pow k u 7)))
                             (ring_mul k (ring_of_num k 60) (ring_pow k u 6)))
                           (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                         (ring_mul k (ring_of_num k 24) (ring_pow k u 4)))
                       (ring_mul k (ring_of_num k 12) (ring_pow k u 3)))
                     (ring_mul k (ring_of_num k 12) (ring_pow k u 2)))
                   (ring_1 k))
                 (ring_of_num k 12))
               (rs_klein_x k u)) =
            ring_sub k
             (ring_div k
               (ring_add k
                 (ring_sub k
                   (ring_add k
                     (ring_add k
                       (ring_sub k
                         (ring_add k
                           (ring_sub k
                             (ring_add k
                               (ring_sub k
                                 (ring_add k (ring_sub k (ring_pow k u 14)
                                               (ring_mul k (ring_of_num k 4)
                                                 (ring_pow k u 13)))
                                   (ring_mul k (ring_of_num k 9)
                                     (ring_pow k u 12)))
                                 (ring_mul k (ring_of_num k 15)
                                   (ring_pow k u 11)))
                               (ring_mul k (ring_of_num k 25)
                                 (ring_pow k u 10)))
                             (ring_mul k (ring_of_num k 29) (ring_pow k u 9)))
                           (ring_mul k (ring_of_num k 21) (ring_pow k u 8)))
                         (ring_mul k (ring_of_num k 6) (ring_pow k u 7)))
                       (ring_mul k (ring_of_num k 5) (ring_pow k u 6)))
                     (ring_mul k (ring_of_num k 4) (ring_pow k u 4)))
                   (ring_pow k u 3))
                 (ring_pow k u 2))
               (ring_of_num k 2))
             (rs_klein_y k u)`,
  KLT_ID_TAC);;

(* The x-coordinate of P(u) + 2P(u) is that of 2P(u).                        *)

let KLT_CHORD_X = prove
 (`!k:A ring u.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k
        ==> ring_sub k
             (ring_pow k
               (ring_div k
                 (ring_add k
                   (ring_add k
                     (ring_add k
                       (ring_sub k (ring_add k (ring_neg k (ring_pow k u 5))
                                     (ring_mul k (ring_of_num k 4)
                                       (ring_pow k u 4)))
                         (ring_mul k (ring_of_num k 2) (ring_pow k u 3)))
                       (ring_mul k (ring_of_num k 6) (ring_pow k u 2)))
                     (ring_mul k (ring_of_num k 2) u))
                   (ring_1 k))
                 (ring_of_num k 2))
               2)
             (ring_add k (rs_klein_x k u)
               (ring_div k
                 (ring_add k
                   (ring_add k
                     (ring_add k
                       (ring_add k
                         (ring_sub k
                           (ring_add k
                             (ring_sub k
                               (ring_add k (ring_sub k (ring_pow k u 10)
                                             (ring_mul k (ring_of_num k 12)
                                               (ring_pow k u 9)))
                                 (ring_mul k (ring_of_num k 24)
                                   (ring_pow k u 8)))
                               (ring_mul k (ring_of_num k 36)
                                 (ring_pow k u 7)))
                             (ring_mul k (ring_of_num k 60) (ring_pow k u 6)))
                           (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                         (ring_mul k (ring_of_num k 24) (ring_pow k u 4)))
                       (ring_mul k (ring_of_num k 12) (ring_pow k u 3)))
                     (ring_mul k (ring_of_num k 12) (ring_pow k u 2)))
                   (ring_1 k))
                 (ring_of_num k 12))) =
            ring_div k
             (ring_add k
               (ring_add k
                 (ring_add k
                   (ring_add k
                     (ring_sub k
                       (ring_add k
                         (ring_sub k
                           (ring_add k (ring_sub k (ring_pow k u 10)
                                         (ring_mul k (ring_of_num k 12)
                                           (ring_pow k u 9)))
                             (ring_mul k (ring_of_num k 24) (ring_pow k u 8)))
                           (ring_mul k (ring_of_num k 36) (ring_pow k u 7)))
                         (ring_mul k (ring_of_num k 60) (ring_pow k u 6)))
                       (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                     (ring_mul k (ring_of_num k 24) (ring_pow k u 4)))
                   (ring_mul k (ring_of_num k 12) (ring_pow k u 3)))
                 (ring_mul k (ring_of_num k 12) (ring_pow k u 2)))
               (ring_1 k))
             (ring_of_num k 12)`,
  KLT_ID_TAC);;

(* The y-coordinate of P(u) + 2P(u) is minus that of 2P(u).                  *)

let KLT_CHORD_Y = prove
 (`!k:A ring u.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k
        ==> ring_sub k
             (ring_mul k
               (ring_div k
                 (ring_add k
                   (ring_add k
                     (ring_add k
                       (ring_sub k (ring_add k (ring_neg k (ring_pow k u 5))
                                     (ring_mul k (ring_of_num k 4)
                                       (ring_pow k u 4)))
                         (ring_mul k (ring_of_num k 2) (ring_pow k u 3)))
                       (ring_mul k (ring_of_num k 6) (ring_pow k u 2)))
                     (ring_mul k (ring_of_num k 2) u))
                   (ring_1 k))
                 (ring_of_num k 2))
               (ring_sub k (rs_klein_x k u)
                 (ring_div k
                   (ring_add k
                     (ring_add k
                       (ring_add k
                         (ring_add k
                           (ring_sub k
                             (ring_add k
                               (ring_sub k
                                 (ring_add k (ring_sub k (ring_pow k u 10)
                                               (ring_mul k (ring_of_num k 12)
                                                 (ring_pow k u 9)))
                                   (ring_mul k (ring_of_num k 24)
                                     (ring_pow k u 8)))
                                 (ring_mul k (ring_of_num k 36)
                                   (ring_pow k u 7)))
                               (ring_mul k (ring_of_num k 60)
                                 (ring_pow k u 6)))
                             (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                           (ring_mul k (ring_of_num k 24) (ring_pow k u 4)))
                         (ring_mul k (ring_of_num k 12) (ring_pow k u 3)))
                       (ring_mul k (ring_of_num k 12) (ring_pow k u 2)))
                     (ring_1 k))
                   (ring_of_num k 12))))
             (rs_klein_y k u) =
            ring_neg k
             (ring_div k
               (ring_add k
                 (ring_sub k
                   (ring_add k
                     (ring_add k
                       (ring_sub k
                         (ring_add k
                           (ring_sub k
                             (ring_add k
                               (ring_sub k
                                 (ring_add k (ring_sub k (ring_pow k u 14)
                                               (ring_mul k (ring_of_num k 4)
                                                 (ring_pow k u 13)))
                                   (ring_mul k (ring_of_num k 9)
                                     (ring_pow k u 12)))
                                 (ring_mul k (ring_of_num k 15)
                                   (ring_pow k u 11)))
                               (ring_mul k (ring_of_num k 25)
                                 (ring_pow k u 10)))
                             (ring_mul k (ring_of_num k 29) (ring_pow k u 9)))
                           (ring_mul k (ring_of_num k 21) (ring_pow k u 8)))
                         (ring_mul k (ring_of_num k 6) (ring_pow k u 7)))
                       (ring_mul k (ring_of_num k 5) (ring_pow k u 6)))
                     (ring_mul k (ring_of_num k 4) (ring_pow k u 4)))
                   (ring_pow k u 3))
                 (ring_pow k u 2))
               (ring_of_num k 2))`,
  KLT_ID_TAC);;

(* V(u)^2 is a multiple of 2 Y(u).                                           *)

let KLT_TWO_Y = prove
 (`!k:A ring u.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k
        ==> ring_pow k (rs_klein_v k u) 2 =
            ring_mul k (ring_mul k (ring_of_num k 2) (rs_klein_y k u))
             (ring_add k
               (ring_sub k
                 (ring_add k
                   (ring_sub k
                     (ring_add k
                       (ring_sub k (ring_sub k (ring_pow k u 9)
                                     (ring_pow k u 8))
                         (ring_mul k (ring_of_num k 3) (ring_pow k u 7)))
                       (ring_mul k (ring_of_num k 7) (ring_pow k u 6)))
                     (ring_mul k (ring_of_num k 7) (ring_pow k u 4)))
                   (ring_mul k (ring_of_num k 7) (ring_pow k u 3)))
                 (ring_mul k (ring_of_num k 4) (ring_pow k u 2)))
               u)`,
  KLT_ID_TAC);;

(* V(u) is a multiple of X(u) - x(2P(u)).                                    *)

let KLT_X_SUB_X2 = prove
 (`!k:A ring u.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k
        ==> rs_klein_v k u =
            ring_mul k
             (ring_sub k (rs_klein_x k u)
               (ring_div k
                 (ring_add k
                   (ring_add k
                     (ring_add k
                       (ring_add k
                         (ring_sub k
                           (ring_add k
                             (ring_sub k
                               (ring_add k (ring_sub k (ring_pow k u 10)
                                             (ring_mul k (ring_of_num k 12)
                                               (ring_pow k u 9)))
                                 (ring_mul k (ring_of_num k 24)
                                   (ring_pow k u 8)))
                               (ring_mul k (ring_of_num k 36)
                                 (ring_pow k u 7)))
                             (ring_mul k (ring_of_num k 60) (ring_pow k u 6)))
                           (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                         (ring_mul k (ring_of_num k 24) (ring_pow k u 4)))
                       (ring_mul k (ring_of_num k 12) (ring_pow k u 3)))
                     (ring_mul k (ring_of_num k 12) (ring_pow k u 2)))
                   (ring_1 k))
                 (ring_of_num k 12)))
             (ring_sub k (ring_add k (ring_pow k u 2) u) (ring_1 k))`,
  KLT_ID_TAC);;

(* ------------------------------------------------------------------------- *)
(* Negation, doubling with a given tangent slope and the chord with a given  *)
(* slope on a short Weierstrass curve (k,0,0,0,a4,a6).                       *)
(* ------------------------------------------------------------------------- *)

let KLT_EC_NEG = prove
 (`!k a4 a6 x y:A.
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> ec_neg(k,ring_0 k,ring_0 k,ring_0 k,a4,a6) (SOME(x,y)) =
            SOME(x,ring_neg k y)`,
  REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN RING_TAC);;

let KLT_EC_DOUBLE = prove
 (`!k a4 a6 x y l:A.
        field k /\ a4 IN ring_carrier k /\ x IN ring_carrier k /\
        y IN ring_carrier k /\ l IN ring_carrier k /\
        ~(ring_mul k (ring_of_num k 2) y = ring_0 k) /\
        ring_mul k l (ring_mul k (ring_of_num k 2) y) =
        ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2)) a4
        ==> ec_add(k,ring_0 k,ring_0 k,ring_0 k,a4,a6)
             (SOME(x,y)) (SOME(x,y)) =
            SOME(ring_sub k (ring_pow k l 2) (ring_mul k (ring_of_num k 2) x),
                 ring_sub k
                  (ring_mul k l
                    (ring_sub k x
                      (ring_sub k (ring_pow k l 2)
                        (ring_mul k (ring_of_num k 2) x))))
                  y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add k y (ring_add k y (ring_add k (ring_mul k (ring_0 k) x)
                                 (ring_0 k))) =
    ring_mul k (ring_of_num k 2) y /\
    ring_add k (ring_mul k (ring_of_num k 2) y)
     (ring_add k (ring_mul k (ring_0 k) x) (ring_0 k)) =
    ring_mul k (ring_of_num k 2) y /\
    ring_sub k
     (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
       (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k (ring_0 k) x))
         a4))
     (ring_mul k (ring_0 k) y) =
    ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2)) (a4:A)`
  (fun th -> REWRITE_TAC[ec_add; th]) THENL
   [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `ring_div k (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2)) a4)
     (ring_mul k (ring_of_num k 2) y) = (l:A)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FIELD_DIV_UNIQUE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONJ_TAC THEN RING_TAC);;

let KLT_EC_CHORD = prove
 (`!k a4 a6 x1 y1 x2 y2 l:A.
        field k /\ x1 IN ring_carrier k /\ y1 IN ring_carrier k /\
        x2 IN ring_carrier k /\ y2 IN ring_carrier k /\ l IN ring_carrier k /\
        ~(x1 = x2) /\ ring_mul k l (ring_sub k x2 x1) = ring_sub k y2 y1
        ==> ec_add(k,ring_0 k,ring_0 k,ring_0 k,a4,a6)
             (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME(ring_sub k (ring_pow k l 2) (ring_add k x1 x2),
                 ring_sub k
                  (ring_mul k l
                    (ring_sub k x1
                      (ring_sub k (ring_pow k l 2) (ring_add k x1 x2))))
                  y1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_add] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `ring_div k (ring_sub k y2 y1) (ring_sub k x2 x1) = (l:A)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The multiples of a point P with explicit 2P and P + 2P = -2P on a short   *)
(* nonsingular curve: P has order dividing 5 and its multiples are listed.   *)
(* ------------------------------------------------------------------------- *)

let KLT_PRIME_5 = prove
 (`prime 5`,
  CONV_TAC PRIME_CONV);;

let KLT_POW_FACTS = prove
 (`!G x:A.
        x IN group_carrier G
        ==> group_pow G x 3 = group_mul G x (group_pow G x 2) /\
            group_pow G x 5 =
            group_mul G (group_pow G x 3) (group_pow G x 2) /\
            group_pow G x 5 = group_mul G (group_pow G x 4) x`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[num_CONV `3`; group_pow];
    REWRITE_TAC[ARITH_RULE `5 = 3 + 2`] THEN ASM_SIMP_TAC[GROUP_POW_ADD];
    REWRITE_TAC[ARITH_RULE `5 = 4 + 1`] THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1]]);;

let KLT_SHORT_MULTIPLES = prove
 (`!k a4 a6 x y x2 y2 l m:A.
        field k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        x2 IN ring_carrier k /\ y2 IN ring_carrier k /\
        l IN ring_carrier k /\ m IN ring_carrier k /\
        ec_nonsingular(k,ring_0 k,ring_0 k,ring_0 k,a4,a6) /\
        ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a4,a6) (SOME(x,y)) /\
        ~(ring_mul k (ring_of_num k 2) y = ring_0 k) /\
        ring_mul k l (ring_mul k (ring_of_num k 2) y) =
        ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2)) a4 /\
        ring_sub k (ring_pow k l 2) (ring_mul k (ring_of_num k 2) x) = x2 /\
        ring_sub k (ring_mul k l (ring_sub k x x2)) y = y2 /\
        ~(x = x2) /\
        ring_mul k m (ring_sub k x2 x) = ring_sub k y2 y /\
        ring_sub k (ring_pow k m 2) (ring_add k x x2) = x2 /\
        ring_sub k (ring_mul k m (ring_sub k x x2)) y = ring_neg k y2
        ==> group_carrier(ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6)) =
            ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a4,a6) /\
            group_id(ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6)) = NONE /\
            group_element_order
             (ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6)) (SOME(x,y)) = 5 /\
            SOME(x,y) IN
            group_carrier(ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6)) /\
            group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6))
             (SOME(x,y)) 2 = SOME(x2,y2) /\
            group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6))
             (SOME(x,y)) 3 = SOME(x2,ring_neg k y2) /\
            group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6))
             (SOME(x,y)) 4 = SOME(x,ring_neg k y) /\
            group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6))
             (SOME(x,y)) 5 = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6)) =
    ec_curve(k,ring_0 k,ring_0 k,ring_0 k,a4,a6:A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_GROUP_NONSINGULAR THEN ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SOME(x:A,y:A) IN
    group_carrier(ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
                 `a4:A`; `a6:A`] EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6))
     (SOME(x:A,y:A)) 2 = SOME(x2,y2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_2] THEN
    MP_TAC(ISPECL [`k:A ring`; `a4:A`; `a6:A`; `x:A`; `y:A`; `l:A`]
      KLT_EC_DOUBLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6))
     (SOME(x:A,y:A)) 3 = SOME(x2,ring_neg k y2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6:A)`;
                   `SOME(x:A,y:A)`] KLT_POW_FACTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `a4:A`; `a6:A`; `x:A`; `y:A`; `x2:A`; `y2:A`;
                   `m:A`] KLT_EC_CHORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6))
     (SOME(x:A,y:A)) 5 = NONE`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6:A)`;
                   `SOME(x:A,y:A)`] KLT_POW_FACTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[EC_ADD_EQ_NONE] THEN
    UNDISCH_TAC `(y2:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(x2:A) IN ring_carrier k` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6))
     (SOME(x:A,y:A)) 4 = SOME(x,ring_neg k y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6:A)`;
                   `SOME(x:A,y:A)`] KLT_POW_FACTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6:A)`;
                   `SOME(x:A,y:A)`;
                   `group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,a4,a6))
                     (SOME(x:A,y:A)) 4`] GROUP_RINV_EQ) THEN
    ASM_SIMP_TAC[GROUP_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC KLT_EC_NEG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME; KLT_PRIME_5] THEN
  REWRITE_TAC[option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* Two elements of order 5 with y outside <x>: i x + j y = 0 forces          *)
(* 5 | i and 5 | j.                                                          *)
(* ------------------------------------------------------------------------- *)

let KLT_GROUP_INDEP = prove
 (`!G (x:A) y i j.
        x IN group_carrier G /\ y IN group_carrier G /\
        group_element_order G x = 5 /\ group_element_order G y = 5 /\
        (!n. ~(group_pow G x n = y)) /\
        group_mul G (group_zpow G x i) (group_zpow G y j) = group_id G
        ==> (&5:int) divides i /\ (&5:int) divides j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&5:int) divides j` ASSUME_TAC THENL
   [REFUTE_THEN ASSUME_TAC THEN
    SUBGOAL_THEN `?j'. ((j:int) * j' == &1) (mod &5)` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!p j:int. coprime(p,j) ==> ?j'. (j * j' == &1) (mod p)`) THEN
      MP_TAC(SPECL [`&5:int`; `j:int`] INT_PRIME_COPRIME_EQ) THEN
      ASM_REWRITE_TAC[INT_PRIME] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONV_TAC PRIME_CONV;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int((--(i:int) * j') rem &5)`) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `&(num_of_int((--(i:int) * j') rem &5)) = (--i * j') rem &5`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM GROUP_NPOW] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`; `--(i:int) * j'`]
      GROUP_ZPOW_REM_ELEMENT_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_ZPOW_MUL; GROUP_ZPOW_NEG] THEN
    SUBGOAL_THEN
     `group_inv G (group_zpow G x i) = group_zpow G (y:A) j`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_LINV_EQ; GROUP_ZPOW]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL] THEN
    MP_TAC(ISPECL [`G:A group`; `y:A`; `(j:int) * j'`; `&1:int`]
      GROUP_ZPOW_EQ) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `group_zpow G (y:A) j = group_id G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ZPOW_EQ_ID]; ALL_TAC] THEN
  UNDISCH_TAC
   `group_mul G (group_zpow G x i) (group_zpow G y j) = group_id (G:A group)`
  THEN ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_ZPOW; GROUP_ZPOW_EQ_ID]);;

(* ------------------------------------------------------------------------- *)
(* The section P(u) of the Klein curve: 2P, 3P = -2P, 4P = -P and 5P = O.    *)
(* ------------------------------------------------------------------------- *)

let KLT_KLEIN_CARRIER = prove
 (`!k:A ring u.
        u IN ring_carrier k
        ==> rs_klein_v k u IN ring_carrier k /\
            rs_klein_h k u IN ring_carrier k /\
            rs_klein_t k u IN ring_carrier k /\
            rs_klein_x k u IN ring_carrier k /\
            rs_klein_y k u IN ring_carrier k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[rs_klein_v; rs_klein_h; rs_klein_t; rs_klein_x; rs_klein_y] THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let KLT_NZ_SQ = prove
 (`!k v t w:A.
        integral_domain k /\ v IN ring_carrier k /\ t IN ring_carrier k /\
        w IN ring_carrier k /\ ring_pow k v 2 = ring_mul k t w /\
        ~(v = ring_0 k)
        ==> ~(t = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_pow k v 2 = ring_0 (k:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO];
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0] THEN CONV_TAC NUM_REDUCE_CONV]);;

let KLT_NZ_SUB = prove
 (`!k a b v w:A.
        a IN ring_carrier k /\ b IN ring_carrier k /\ w IN ring_carrier k /\
        v = ring_mul k (ring_sub k a b) w /\ ~(v = ring_0 k)
        ==> ~(a = b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~(v = ring_0 (k:A ring))` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(b:A) IN ring_carrier k` THEN
  UNDISCH_TAC `(w:A) IN ring_carrier k` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REPEAT DISCH_TAC THEN REWRITE_TAC[] THEN RING_TAC);;

let KLT_KLEIN_MULTIPLES = prove
 (`!k:A ring u.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k /\
        ~(rs_klein_v k u = ring_0 k)
        ==> group_carrier(ec_group(rs_klein_curve k u)) =
            ec_curve(rs_klein_curve k u) /\
            group_id(ec_group(rs_klein_curve k u)) = NONE /\
            group_element_order (ec_group(rs_klein_curve k u))
             (SOME(rs_klein_x k u,rs_klein_y k u)) = 5 /\
            SOME(rs_klein_x k u,rs_klein_y k u) IN
            group_carrier(ec_group(rs_klein_curve k u)) /\
            group_pow (ec_group(rs_klein_curve k u))
             (SOME(rs_klein_x k u,rs_klein_y k u))
             2 =
            SOME(
                 ring_div k
                  (ring_add k
                    (ring_add k
                      (ring_add k
                        (ring_add k
                          (ring_sub k
                            (ring_add k
                              (ring_sub k
                                (ring_add k (ring_sub k (ring_pow k u 10)
                                              (ring_mul k (ring_of_num k 12)
                                                (ring_pow k u 9)))
                                  (ring_mul k (ring_of_num k 24)
                                    (ring_pow k u 8)))
                                (ring_mul k (ring_of_num k 36)
                                  (ring_pow k u 7)))
                              (ring_mul k (ring_of_num k 60) (ring_pow k u 6)))
                            (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                          (ring_mul k (ring_of_num k 24) (ring_pow k u 4)))
                        (ring_mul k (ring_of_num k 12) (ring_pow k u 3)))
                      (ring_mul k (ring_of_num k 12) (ring_pow k u 2)))
                    (ring_1 k))
                  (ring_of_num k 12),
                 ring_div k
                  (ring_add k
                    (ring_sub k
                      (ring_add k
                        (ring_add k
                          (ring_sub k
                            (ring_add k
                              (ring_sub k
                                (ring_add k
                                  (ring_sub k
                                    (ring_add k (ring_sub k (ring_pow k u 14)
                                                  (ring_mul k (ring_of_num k 4)
                                                    (ring_pow k u 13)))
                                      (ring_mul k (ring_of_num k 9)
                                        (ring_pow k u 12)))
                                    (ring_mul k (ring_of_num k 15)
                                      (ring_pow k u 11)))
                                  (ring_mul k (ring_of_num k 25)
                                    (ring_pow k u 10)))
                                (ring_mul k (ring_of_num k 29)
                                  (ring_pow k u 9)))
                              (ring_mul k (ring_of_num k 21) (ring_pow k u 8)))
                            (ring_mul k (ring_of_num k 6) (ring_pow k u 7)))
                          (ring_mul k (ring_of_num k 5) (ring_pow k u 6)))
                        (ring_mul k (ring_of_num k 4) (ring_pow k u 4)))
                      (ring_pow k u 3))
                    (ring_pow k u 2))
                  (ring_of_num k 2)) /\
            group_pow (ec_group(rs_klein_curve k u))
             (SOME(rs_klein_x k u,rs_klein_y k u))
             3 =
            SOME(
                 ring_div k
                  (ring_add k
                    (ring_add k
                      (ring_add k
                        (ring_add k
                          (ring_sub k
                            (ring_add k
                              (ring_sub k
                                (ring_add k (ring_sub k (ring_pow k u 10)
                                              (ring_mul k (ring_of_num k 12)
                                                (ring_pow k u 9)))
                                  (ring_mul k (ring_of_num k 24)
                                    (ring_pow k u 8)))
                                (ring_mul k (ring_of_num k 36)
                                  (ring_pow k u 7)))
                              (ring_mul k (ring_of_num k 60) (ring_pow k u 6)))
                            (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                          (ring_mul k (ring_of_num k 24) (ring_pow k u 4)))
                        (ring_mul k (ring_of_num k 12) (ring_pow k u 3)))
                      (ring_mul k (ring_of_num k 12) (ring_pow k u 2)))
                    (ring_1 k))
                  (ring_of_num k 12),
                 ring_neg k
                  (ring_div k
                    (ring_add k
                      (ring_sub k
                        (ring_add k
                          (ring_add k
                            (ring_sub k
                              (ring_add k
                                (ring_sub k
                                  (ring_add k
                                    (ring_sub k
                                      (ring_add k
                                        (ring_sub k (ring_pow k u 14)
                                          (ring_mul k (ring_of_num k 4)
                                            (ring_pow k u 13)))
                                        (ring_mul k (ring_of_num k 9)
                                          (ring_pow k u 12)))
                                      (ring_mul k (ring_of_num k 15)
                                        (ring_pow k u 11)))
                                    (ring_mul k (ring_of_num k 25)
                                      (ring_pow k u 10)))
                                  (ring_mul k (ring_of_num k 29)
                                    (ring_pow k u 9)))
                                (ring_mul k (ring_of_num k 21)
                                  (ring_pow k u 8)))
                              (ring_mul k (ring_of_num k 6) (ring_pow k u 7)))
                            (ring_mul k (ring_of_num k 5) (ring_pow k u 6)))
                          (ring_mul k (ring_of_num k 4) (ring_pow k u 4)))
                        (ring_pow k u 3))
                      (ring_pow k u 2))
                    (ring_of_num k 2))) /\
            group_pow (ec_group(rs_klein_curve k u))
             (SOME(rs_klein_x k u,rs_klein_y k u)) 4 =
            SOME(rs_klein_x k u,ring_neg k (rs_klein_y k u)) /\
            group_pow (ec_group(rs_klein_curve k u))
             (SOME(rs_klein_x k u,rs_klein_y k u)) 5 = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `u:A`] RS_KLEIN_Y_SQ) THEN
  MP_TAC(SPECL [`k:A ring`; `u:A`] RS_KLEIN_CURVE_DISC) THEN
  MP_TAC(SPECL [`k:A ring`; `u:A`] KLT_KLEIN_CARRIER) THEN
  ASM_REWRITE_TAC[rs_klein_curve] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC KLT_SHORT_MULTIPLES THEN
  MAP_EVERY EXISTS_TAC
   [`ring_div (k:A ring)
        (ring_add k
          (ring_add k
            (ring_add k
              (ring_add k (ring_sub k (ring_pow k u 5)
                            (ring_mul k (ring_of_num k 2) (ring_pow k u 4)))
                (ring_mul k (ring_of_num k 6) (ring_pow k u 3)))
              (ring_mul k (ring_of_num k 2) (ring_pow k u 2)))
            (ring_mul k (ring_of_num k 4) u))
          (ring_1 k))
        (ring_of_num k 2)`;
    `ring_div (k:A ring)
        (ring_add k
          (ring_add k
            (ring_add k
              (ring_sub k (ring_add k (ring_neg k (ring_pow k u 5))
                            (ring_mul k (ring_of_num k 4) (ring_pow k u 4)))
                (ring_mul k (ring_of_num k 2) (ring_pow k u 3)))
              (ring_mul k (ring_of_num k 6) (ring_pow k u 2)))
            (ring_mul k (ring_of_num k 2) u))
          (ring_1 k))
        (ring_of_num k 2)`] THEN
  ASM_SIMP_TAC[KLT_DOUBLE_SLOPE; KLT_DOUBLE_X; KLT_DOUBLE_Y;
               KLT_CHORD_SLOPE; KLT_CHORD_X; KLT_CHORD_Y] THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    ASM_REWRITE_TAC[ec_nonsingular] THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC KLT_NZ_SQ THEN
    MAP_EVERY EXISTS_TAC
     [`rs_klein_v (k:A ring) u`;
      `ring_add (k:A ring)
        (ring_sub k
          (ring_add k
            (ring_sub k
              (ring_add k (ring_sub k (ring_sub k (ring_pow k u 9)
                                        (ring_pow k u 8))
                            (ring_mul k (ring_of_num k 3) (ring_pow k u 7)))
                (ring_mul k (ring_of_num k 7) (ring_pow k u 6)))
              (ring_mul k (ring_of_num k 7) (ring_pow k u 4)))
            (ring_mul k (ring_of_num k 7) (ring_pow k u 3)))
          (ring_mul k (ring_of_num k 4) (ring_pow k u 2)))
        u`] THEN
    ASM_SIMP_TAC[KLT_TWO_Y; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    CONJ_TAC THEN RING_CARRIER_TAC;
    MP_TAC(ISPECL
     [`k:A ring`; `rs_klein_x (k:A ring) u`;
      `ring_div (k:A ring)
        (ring_add k
          (ring_add k
            (ring_add k
              (ring_add k
                (ring_sub k
                  (ring_add k
                    (ring_sub k
                      (ring_add k (ring_sub k (ring_pow k u 10)
                                    (ring_mul k (ring_of_num k 12)
                                      (ring_pow k u 9)))
                        (ring_mul k (ring_of_num k 24) (ring_pow k u 8)))
                      (ring_mul k (ring_of_num k 36) (ring_pow k u 7)))
                    (ring_mul k (ring_of_num k 60) (ring_pow k u 6)))
                  (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                (ring_mul k (ring_of_num k 24) (ring_pow k u 4)))
              (ring_mul k (ring_of_num k 12) (ring_pow k u 3)))
            (ring_mul k (ring_of_num k 12) (ring_pow k u 2)))
          (ring_1 k))
        (ring_of_num k 12)`;
      `rs_klein_v (k:A ring) u`;
      `ring_sub (k:A ring) (ring_add k (ring_pow k u 2) u) (ring_1 k)`]
     KLT_NZ_SUB) THEN
    ASM_SIMP_TAC[KLT_X_SUB_X2] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THEN RING_CARRIER_TAC]);;

let KLT_V_FIFTH = prove
 (`!k:A ring u w.
        u IN ring_carrier k /\ w IN ring_carrier k /\
        ring_pow k w 5 = ring_pow k u 5
        ==> ring_pow k (rs_klein_v k w) 5 = ring_pow k (rs_klein_v k u) 5`,
  REWRITE_TAC[rs_klein_v] THEN RING_TAC);;

let KLT_V_NZ_FIFTH = prove
 (`!k:A ring u w.
        integral_domain k /\ u IN ring_carrier k /\ w IN ring_carrier k /\
        ring_pow k w 5 = ring_pow k u 5 /\ ~(rs_klein_v k u = ring_0 k)
        ==> ~(rs_klein_v k w = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `u:A`; `w:A`] KLT_V_FIFTH) THEN
  MP_TAC(SPECL [`k:A ring`; `u:A`] KLT_KLEIN_CARRIER) THEN
  MP_TAC(SPECL [`k:A ring`; `w:A`] KLT_KLEIN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `~(rs_klein_v k u = ring_0 (k:A ring))` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `rs_klein_v k u:A`; `5`]
    INTEGRAL_DOMAIN_POW_EQ_0) THEN
  MP_TAC(ISPECL [`k:A ring`; `rs_klein_v k w:A`; `5`]
    INTEGRAL_DOMAIN_POW_EQ_0) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN MESON_TAC[]);;

let RS_KLEIN_POINT_ORDER_FIVE = prove
 (`!(k:A ring) u w.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k /\
        w IN ring_carrier k /\ ~(rs_klein_v k u = ring_0 k) /\
        ring_pow k w 5 = ring_pow k u 5
        ==> ec_curve(rs_klein_curve k u) (SOME(rs_klein_x k w,
                                               rs_klein_y k w)) /\
            group_element_order (ec_group(rs_klein_curve k u))
             (SOME(rs_klein_x k w,rs_klein_y k w)) = 5`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `u:A`; `w:A`] RS_KLEIN_FIFTH_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `~(rs_klein_v k w = ring_0 (k:A ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC KLT_V_NZ_FIFTH THEN EXISTS_TAC `u:A` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `w:A`] KLT_KLEIN_MULTIPLES) THEN
  MP_TAC(SPECL [`k:A ring`; `w:A`] RS_KLEIN_Y_SQ) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Independence: over Q(z), X(z u) - X(u) divides 60 u q1 q2^2 and           *)
(* X(z u) - X2(u) divides 12 u q1^2 q2 (certificates modulo the cyclotomic   *)
(* polynomial 1 + z + z^2 + z^3 + z^4), and both force V(u) = 0.             *)
(* ------------------------------------------------------------------------- *)

let KLT_X_NUM = prove
 (`!k:A ring u.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k
        ==> ring_mul k (ring_of_num k 12) (rs_klein_x k u) =
            ring_add k
             (ring_add k
               (ring_add k
                 (ring_add k
                   (ring_add k
                     (ring_add k
                       (ring_add k
                         (ring_sub k (ring_add k (ring_pow k u 10)
                                       (ring_mul k (ring_of_num k 12)
                                         (ring_pow k u 8)))
                           (ring_mul k (ring_of_num k 12) (ring_pow k u 7)))
                         (ring_mul k (ring_of_num k 24) (ring_pow k u 6)))
                       (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                     (ring_mul k (ring_of_num k 60) (ring_pow k u 4)))
                   (ring_mul k (ring_of_num k 36) (ring_pow k u 3)))
                 (ring_mul k (ring_of_num k 24) (ring_pow k u 2)))
               (ring_mul k (ring_of_num k 12) u))
             (ring_1 k)`,
  KLT_ID_TAC);;

let KLT_X2_NUM = prove
 (`!k:A ring u.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k
        ==> ring_mul k (ring_of_num k 12)
             (ring_div k
               (ring_add k
                 (ring_add k
                   (ring_add k
                     (ring_add k
                       (ring_sub k
                         (ring_add k
                           (ring_sub k
                             (ring_add k (ring_sub k (ring_pow k u 10)
                                           (ring_mul k (ring_of_num k 12)
                                             (ring_pow k u 9)))
                               (ring_mul k (ring_of_num k 24)
                                 (ring_pow k u 8)))
                             (ring_mul k (ring_of_num k 36) (ring_pow k u 7)))
                           (ring_mul k (ring_of_num k 60) (ring_pow k u 6)))
                         (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                       (ring_mul k (ring_of_num k 24) (ring_pow k u 4)))
                     (ring_mul k (ring_of_num k 12) (ring_pow k u 3)))
                   (ring_mul k (ring_of_num k 12) (ring_pow k u 2)))
                 (ring_1 k))
               (ring_of_num k 12)) =
            ring_add k
             (ring_add k
               (ring_add k
                 (ring_add k
                   (ring_sub k
                     (ring_add k
                       (ring_sub k
                         (ring_add k (ring_sub k (ring_pow k u 10)
                                       (ring_mul k (ring_of_num k 12)
                                         (ring_pow k u 9)))
                           (ring_mul k (ring_of_num k 24) (ring_pow k u 8)))
                         (ring_mul k (ring_of_num k 36) (ring_pow k u 7)))
                       (ring_mul k (ring_of_num k 60) (ring_pow k u 6)))
                     (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                   (ring_mul k (ring_of_num k 24) (ring_pow k u 4)))
                 (ring_mul k (ring_of_num k 12) (ring_pow k u 3)))
               (ring_mul k (ring_of_num k 12) (ring_pow k u 2)))
             (ring_1 k)`,
  KLT_ID_TAC);;

let KLT_V_SQ_R1 = prove
 (`!k:A ring u.
        u IN ring_carrier k
        ==> ring_pow k (rs_klein_v k u) 2 =
            ring_mul k
             (ring_add k
               (ring_add k
                 (ring_add k
                   (ring_add k
                     (ring_add k
                       (ring_add k
                         (ring_add k
                           (ring_add k
                             (ring_add k
                               (ring_add k (ring_add k (ring_pow k u 13)
                                             (ring_pow k u 12))
                                 (ring_mul k (ring_of_num k 4)
                                   (ring_pow k u 11)))
                               (ring_mul k (ring_of_num k 5) (ring_pow k u 9)))
                             (ring_mul k (ring_of_num k 6) (ring_pow k u 8)))
                           (ring_mul k (ring_of_num k 21) (ring_pow k u 7)))
                         (ring_mul k (ring_of_num k 29) (ring_pow k u 6)))
                       (ring_mul k (ring_of_num k 25) (ring_pow k u 5)))
                     (ring_mul k (ring_of_num k 15) (ring_pow k u 4)))
                   (ring_mul k (ring_of_num k 9) (ring_pow k u 3)))
                 (ring_mul k (ring_of_num k 4) (ring_pow k u 2)))
               u)
             (ring_add k
               (ring_sub k
                 (ring_add k
                   (ring_sub k
                     (ring_add k
                       (ring_sub k (ring_sub k (ring_pow k u 9)
                                     (ring_pow k u 8))
                         (ring_mul k (ring_of_num k 3) (ring_pow k u 7)))
                       (ring_mul k (ring_of_num k 7) (ring_pow k u 6)))
                     (ring_mul k (ring_of_num k 7) (ring_pow k u 4)))
                   (ring_mul k (ring_of_num k 7) (ring_pow k u 3)))
                 (ring_mul k (ring_of_num k 4) (ring_pow k u 2)))
               u)`,
  REWRITE_TAC[rs_klein_v] THEN RING_TAC);;

let KLT_V_SQ_R2 = prove
 (`!k:A ring u.
        u IN ring_carrier k
        ==> ring_pow k (rs_klein_v k u) 2 =
            ring_mul k
             (ring_add k
               (ring_sub k
                 (ring_add k
                   (ring_add k
                     (ring_sub k
                       (ring_add k
                         (ring_sub k
                           (ring_add k
                             (ring_sub k
                               (ring_add k (ring_sub k (ring_pow k u 13)
                                             (ring_mul k (ring_of_num k 4)
                                               (ring_pow k u 12)))
                                 (ring_mul k (ring_of_num k 9)
                                   (ring_pow k u 11)))
                               (ring_mul k (ring_of_num k 15)
                                 (ring_pow k u 10)))
                             (ring_mul k (ring_of_num k 25) (ring_pow k u 9)))
                           (ring_mul k (ring_of_num k 29) (ring_pow k u 8)))
                         (ring_mul k (ring_of_num k 21) (ring_pow k u 7)))
                       (ring_mul k (ring_of_num k 6) (ring_pow k u 6)))
                     (ring_mul k (ring_of_num k 5) (ring_pow k u 5)))
                   (ring_mul k (ring_of_num k 4) (ring_pow k u 3)))
                 (ring_pow k u 2))
               u)
             (ring_add k
               (ring_add k
                 (ring_sub k
                   (ring_sub k
                     (ring_add k
                       (ring_add k (ring_add k (ring_pow k u 9)
                                     (ring_mul k (ring_of_num k 4)
                                       (ring_pow k u 8)))
                         (ring_mul k (ring_of_num k 7) (ring_pow k u 7)))
                       (ring_mul k (ring_of_num k 7) (ring_pow k u 6)))
                     (ring_mul k (ring_of_num k 7) (ring_pow k u 4)))
                   (ring_mul k (ring_of_num k 3) (ring_pow k u 3)))
                 (ring_pow k u 2))
               u)`,
  REWRITE_TAC[rs_klein_v] THEN RING_TAC);;

let KLT_CERT1 = prove
 (`!k:A ring u z.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k /\
        z IN ring_carrier k /\
        ring_add k (ring_add k (ring_add k (ring_add k (ring_1 k) z)
                                 (ring_pow k z 2))
                     (ring_pow k z 3))
         (ring_pow k z 4) = ring_0 k
        ==> ring_mul k (ring_sub k (ring_mul k (ring_of_num k 12)
                                     (rs_klein_x k (ring_mul k z u)))
                         (ring_mul k (ring_of_num k 12) (rs_klein_x k u)))
             (ring_sub k
               (ring_sub k
                 (ring_sub k
                   (ring_sub k
                     (ring_sub k
                       (ring_sub k
                         (ring_add k
                           (ring_sub k
                             (ring_add k
                               (ring_add k
                                 (ring_add k
                                   (ring_add k
                                     (ring_sub k
                                       (ring_sub k
                                         (ring_add k
                                           (ring_neg k
                                             (ring_mul k (ring_of_num k 2)
                                               (ring_mul k (ring_pow k u 5)
                                                 (ring_pow k z 3))))
                                           (ring_mul k (ring_pow k u 5)
                                             (ring_pow k z 2)))
                                         (ring_mul k (ring_pow k u 5) z))
                                       (ring_mul k (ring_of_num k 3)
                                         (ring_pow k u 5)))
                                     (ring_mul k (ring_of_num k 5)
                                       (ring_mul k (ring_pow k u 4)
                                         (ring_pow k z 2))))
                                   (ring_mul k (ring_of_num k 5)
                                     (ring_mul k (ring_pow k u 3)
                                       (ring_pow k z 3))))
                                 (ring_mul k (ring_of_num k 5)
                                   (ring_mul k (ring_pow k u 3)
                                     (ring_pow k z 2))))
                               (ring_mul k (ring_of_num k 5)
                                 (ring_mul k (ring_pow k u 3) z)))
                             (ring_mul k (ring_of_num k 5) (ring_pow k u 3)))
                           (ring_mul k (ring_of_num k 5)
                             (ring_mul k (ring_pow k u 2) z)))
                         (ring_mul k (ring_of_num k 10) (ring_pow k u 2)))
                       (ring_mul k (ring_of_num k 10) u))
                     (ring_pow k z 3))
                   (ring_mul k (ring_of_num k 2) (ring_pow k z 2)))
                 (ring_mul k (ring_of_num k 3) z))
               (ring_of_num k 4)) =
            ring_mul k (ring_of_num k 60)
             (ring_add k
               (ring_add k
                 (ring_add k
                   (ring_add k
                     (ring_add k
                       (ring_add k
                         (ring_add k
                           (ring_add k
                             (ring_add k
                               (ring_add k (ring_add k (ring_pow k u 13)
                                             (ring_pow k u 12))
                                 (ring_mul k (ring_of_num k 4)
                                   (ring_pow k u 11)))
                               (ring_mul k (ring_of_num k 5) (ring_pow k u 9)))
                             (ring_mul k (ring_of_num k 6) (ring_pow k u 8)))
                           (ring_mul k (ring_of_num k 21) (ring_pow k u 7)))
                         (ring_mul k (ring_of_num k 29) (ring_pow k u 6)))
                       (ring_mul k (ring_of_num k 25) (ring_pow k u 5)))
                     (ring_mul k (ring_of_num k 15) (ring_pow k u 4)))
                   (ring_mul k (ring_of_num k 9) (ring_pow k u 3)))
                 (ring_mul k (ring_of_num k 4) (ring_pow k u 2)))
               u)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[KLT_X_NUM; RING_MUL] THEN RING_TAC);;

let KLT_CERT2 = prove
 (`!k:A ring u z.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ u IN ring_carrier k /\
        z IN ring_carrier k /\
        ring_add k (ring_add k (ring_add k (ring_add k (ring_1 k) z)
                                 (ring_pow k z 2))
                     (ring_pow k z 3))
         (ring_pow k z 4) = ring_0 k
        ==> ring_mul k
             (ring_sub k (ring_mul k (ring_of_num k 12)
                           (rs_klein_x k (ring_mul k z u)))
               (ring_mul k (ring_of_num k 12)
                 (ring_div k
                   (ring_add k
                     (ring_add k
                       (ring_add k
                         (ring_add k
                           (ring_sub k
                             (ring_add k
                               (ring_sub k
                                 (ring_add k (ring_sub k (ring_pow k u 10)
                                               (ring_mul k (ring_of_num k 12)
                                                 (ring_pow k u 9)))
                                   (ring_mul k (ring_of_num k 24)
                                     (ring_pow k u 8)))
                                 (ring_mul k (ring_of_num k 36)
                                   (ring_pow k u 7)))
                               (ring_mul k (ring_of_num k 60)
                                 (ring_pow k u 6)))
                             (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                           (ring_mul k (ring_of_num k 24) (ring_pow k u 4)))
                         (ring_mul k (ring_of_num k 12) (ring_pow k u 3)))
                       (ring_mul k (ring_of_num k 12) (ring_pow k u 2)))
                     (ring_1 k))
                   (ring_of_num k 12))))
             (ring_sub k
               (ring_sub k
                 (ring_sub k
                   (ring_sub k
                     (ring_sub k
                       (ring_add k
                         (ring_add k
                           (ring_add k
                             (ring_add k
                               (ring_add k
                                 (ring_add k
                                   (ring_sub k (ring_sub k (ring_pow k u 4)
                                                 (ring_mul k (ring_pow k u 3)
                                                   (ring_pow k z 3)))
                                     (ring_mul k (ring_of_num k 2)
                                       (ring_pow k u 3)))
                                   (ring_mul k (ring_pow k u 2)
                                     (ring_pow k z 2)))
                                 (ring_mul k (ring_pow k u 2) z))
                               (ring_mul k (ring_of_num k 2) (ring_pow k u 2)))
                             (ring_mul k (ring_of_num k 2)
                               (ring_mul k u (ring_pow k z 3))))
                           (ring_mul k u (ring_pow k z 2)))
                         (ring_mul k u z))
                       u)
                     (ring_pow k z 3))
                   (ring_pow k z 2))
                 z)
               (ring_1 k)) =
            ring_mul k (ring_of_num k 12)
             (ring_add k
               (ring_sub k
                 (ring_add k
                   (ring_add k
                     (ring_sub k
                       (ring_add k
                         (ring_sub k
                           (ring_add k
                             (ring_sub k
                               (ring_add k (ring_sub k (ring_pow k u 13)
                                             (ring_mul k (ring_of_num k 4)
                                               (ring_pow k u 12)))
                                 (ring_mul k (ring_of_num k 9)
                                   (ring_pow k u 11)))
                               (ring_mul k (ring_of_num k 15)
                                 (ring_pow k u 10)))
                             (ring_mul k (ring_of_num k 25) (ring_pow k u 9)))
                           (ring_mul k (ring_of_num k 29) (ring_pow k u 8)))
                         (ring_mul k (ring_of_num k 21) (ring_pow k u 7)))
                       (ring_mul k (ring_of_num k 6) (ring_pow k u 6)))
                     (ring_mul k (ring_of_num k 5) (ring_pow k u 5)))
                   (ring_mul k (ring_of_num k 4) (ring_pow k u 3)))
                 (ring_pow k u 2))
               u)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[KLT_X_NUM; KLT_X2_NUM; RING_MUL] THEN
  RING_TAC);;

let KLT_ZERO_FROM_CERT = prove
 (`!k v r w:A n.
        integral_domain k /\ ring_char k = 0 /\ v IN ring_carrier k /\
        r IN ring_carrier k /\ w IN ring_carrier k /\
        ring_pow k v 2 = ring_mul k r w /\
        ring_mul k (ring_of_num k n) r = ring_0 k /\ ~(n = 0)
        ==> v = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `r = ring_0 (k:A ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul k (ring_of_num k n) r = ring_0 (k:A ring)` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM; RING_OF_NUM_EQ_0;
                 DIVIDES_ZERO];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_pow k v 2 = ring_mul k r (w:A)` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; INTEGRAL_DOMAIN_POW_EQ_0; ARITH_EQ]);;

let KLT_CHAR0_23 = prove
 (`!k:A ring.
        ring_char k = 0
        ==> ~(ring_of_num k 2 = ring_0 k) /\ ~(ring_of_num k 3 = ring_0 k)`,
  SIMP_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]);;

let KLT_XZ_X = prove
 (`!k:A ring u z.
        field k /\ ring_char k = 0 /\ u IN ring_carrier k /\
        z IN ring_carrier k /\
        ring_add k (ring_add k (ring_add k (ring_add k (ring_1 k) z)
                                 (ring_pow k z 2))
                     (ring_pow k z 3))
         (ring_pow k z 4) = ring_0 k /\
        rs_klein_x k u = rs_klein_x k (ring_mul k z u)
        ==> rs_klein_v k u = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` KLT_CHAR0_23) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `u:A`] KLT_KLEIN_CARRIER) THEN
  MP_TAC(SPECL [`k:A ring`; `ring_mul k z u:A`] KLT_KLEIN_CARRIER) THEN
  ASM_SIMP_TAC[RING_MUL] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (k:A ring)
     (ring_of_num k 60)
     (ring_add k
       (ring_add k
         (ring_add k
           (ring_add k
             (ring_add k
               (ring_add k
                 (ring_add k
                   (ring_add k
                     (ring_add k
                       (ring_add k (ring_add k (ring_pow k u 13)
                                     (ring_pow k u 12))
                         (ring_mul k (ring_of_num k 4) (ring_pow k u 11)))
                       (ring_mul k (ring_of_num k 5) (ring_pow k u 9)))
                     (ring_mul k (ring_of_num k 6) (ring_pow k u 8)))
                   (ring_mul k (ring_of_num k 21) (ring_pow k u 7)))
                 (ring_mul k (ring_of_num k 29) (ring_pow k u 6)))
               (ring_mul k (ring_of_num k 25) (ring_pow k u 5)))
             (ring_mul k (ring_of_num k 15) (ring_pow k u 4)))
           (ring_mul k (ring_of_num k 9) (ring_pow k u 3)))
         (ring_mul k (ring_of_num k 4) (ring_pow k u 2)))
       u) = ring_0 k`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `u:A`; `z:A`] KLT_CERT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC KLT_ZERO_FROM_CERT THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add (k:A ring)
        (ring_add k
          (ring_add k
            (ring_add k
              (ring_add k
                (ring_add k
                  (ring_add k
                    (ring_add k
                      (ring_add k
                        (ring_add k (ring_add k (ring_pow k u 13)
                                      (ring_pow k u 12))
                          (ring_mul k (ring_of_num k 4) (ring_pow k u 11)))
                        (ring_mul k (ring_of_num k 5) (ring_pow k u 9)))
                      (ring_mul k (ring_of_num k 6) (ring_pow k u 8)))
                    (ring_mul k (ring_of_num k 21) (ring_pow k u 7)))
                  (ring_mul k (ring_of_num k 29) (ring_pow k u 6)))
                (ring_mul k (ring_of_num k 25) (ring_pow k u 5)))
              (ring_mul k (ring_of_num k 15) (ring_pow k u 4)))
            (ring_mul k (ring_of_num k 9) (ring_pow k u 3)))
          (ring_mul k (ring_of_num k 4) (ring_pow k u 2)))
        u`;
    `ring_add (k:A ring)
        (ring_sub k
          (ring_add k
            (ring_sub k
              (ring_add k (ring_sub k (ring_sub k (ring_pow k u 9)
                                        (ring_pow k u 8))
                            (ring_mul k (ring_of_num k 3) (ring_pow k u 7)))
                (ring_mul k (ring_of_num k 7) (ring_pow k u 6)))
              (ring_mul k (ring_of_num k 7) (ring_pow k u 4)))
            (ring_mul k (ring_of_num k 7) (ring_pow k u 3)))
          (ring_mul k (ring_of_num k 4) (ring_pow k u 2)))
        u`;
    `60`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; KLT_V_SQ_R1; KLT_KLEIN_CARRIER;
               ARITH_EQ] THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let KLT_XZ_X2 = prove
 (`!k:A ring u z.
        field k /\ ring_char k = 0 /\ u IN ring_carrier k /\
        z IN ring_carrier k /\
        ring_add k (ring_add k (ring_add k (ring_add k (ring_1 k) z)
                                 (ring_pow k z 2))
                     (ring_pow k z 3))
         (ring_pow k z 4) = ring_0 k /\
        ring_div k
         (ring_add k
           (ring_add k
             (ring_add k
               (ring_add k
                 (ring_sub k
                   (ring_add k
                     (ring_sub k
                       (ring_add k (ring_sub k (ring_pow k u 10)
                                     (ring_mul k (ring_of_num k 12)
                                       (ring_pow k u 9)))
                         (ring_mul k (ring_of_num k 24) (ring_pow k u 8)))
                       (ring_mul k (ring_of_num k 36) (ring_pow k u 7)))
                     (ring_mul k (ring_of_num k 60) (ring_pow k u 6)))
                   (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                 (ring_mul k (ring_of_num k 24) (ring_pow k u 4)))
               (ring_mul k (ring_of_num k 12) (ring_pow k u 3)))
             (ring_mul k (ring_of_num k 12) (ring_pow k u 2)))
           (ring_1 k))
         (ring_of_num k 12) =
        rs_klein_x k (ring_mul k z u)
        ==> rs_klein_v k u = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` KLT_CHAR0_23) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `u:A`] KLT_KLEIN_CARRIER) THEN
  MP_TAC(SPECL [`k:A ring`; `ring_mul k z u:A`] KLT_KLEIN_CARRIER) THEN
  ASM_SIMP_TAC[RING_MUL] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (k:A ring)
     (ring_of_num k 12)
     (ring_add k
       (ring_sub k
         (ring_add k
           (ring_add k
             (ring_sub k
               (ring_add k
                 (ring_sub k
                   (ring_add k
                     (ring_sub k
                       (ring_add k (ring_sub k (ring_pow k u 13)
                                     (ring_mul k (ring_of_num k 4)
                                       (ring_pow k u 12)))
                         (ring_mul k (ring_of_num k 9) (ring_pow k u 11)))
                       (ring_mul k (ring_of_num k 15) (ring_pow k u 10)))
                     (ring_mul k (ring_of_num k 25) (ring_pow k u 9)))
                   (ring_mul k (ring_of_num k 29) (ring_pow k u 8)))
                 (ring_mul k (ring_of_num k 21) (ring_pow k u 7)))
               (ring_mul k (ring_of_num k 6) (ring_pow k u 6)))
             (ring_mul k (ring_of_num k 5) (ring_pow k u 5)))
           (ring_mul k (ring_of_num k 4) (ring_pow k u 3)))
         (ring_pow k u 2))
       u) = ring_0 k`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `u:A`; `z:A`] KLT_CERT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC KLT_ZERO_FROM_CERT THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add (k:A ring)
        (ring_sub k
          (ring_add k
            (ring_add k
              (ring_sub k
                (ring_add k
                  (ring_sub k
                    (ring_add k
                      (ring_sub k
                        (ring_add k (ring_sub k (ring_pow k u 13)
                                      (ring_mul k (ring_of_num k 4)
                                        (ring_pow k u 12)))
                          (ring_mul k (ring_of_num k 9) (ring_pow k u 11)))
                        (ring_mul k (ring_of_num k 15) (ring_pow k u 10)))
                      (ring_mul k (ring_of_num k 25) (ring_pow k u 9)))
                    (ring_mul k (ring_of_num k 29) (ring_pow k u 8)))
                  (ring_mul k (ring_of_num k 21) (ring_pow k u 7)))
                (ring_mul k (ring_of_num k 6) (ring_pow k u 6)))
              (ring_mul k (ring_of_num k 5) (ring_pow k u 5)))
            (ring_mul k (ring_of_num k 4) (ring_pow k u 3)))
          (ring_pow k u 2))
        u`;
    `ring_add (k:A ring)
        (ring_add k
          (ring_sub k
            (ring_sub k
              (ring_add k
                (ring_add k (ring_add k (ring_pow k u 9)
                              (ring_mul k (ring_of_num k 4) (ring_pow k u 8)))
                  (ring_mul k (ring_of_num k 7) (ring_pow k u 7)))
                (ring_mul k (ring_of_num k 7) (ring_pow k u 6)))
              (ring_mul k (ring_of_num k 7) (ring_pow k u 4)))
            (ring_mul k (ring_of_num k 3) (ring_pow k u 3)))
          (ring_pow k u 2))
        u`;
    `12`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; KLT_V_SQ_R2; KLT_KLEIN_CARRIER;
               ARITH_EQ] THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let KLT_PHI5 = prove
 (`!k:A ring z.
        field k /\ z IN ring_carrier k /\ ring_pow k z 5 = ring_1 k /\
        ~(z = ring_1 k)
        ==> ring_add k (ring_add k (ring_add k (ring_add k (ring_1 k) z)
                                     (ring_pow k z 2))
                         (ring_pow k z 3))
             (ring_pow k z 4) = ring_0 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add (k:A ring)
     (ring_add k (ring_add k (ring_add k (ring_1 k) z) (ring_pow k z 2))
       (ring_pow k z 3))
     (ring_pow k z 4) IN ring_carrier k`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (k:A ring)
     (ring_sub k z (ring_1 k))
     (ring_add k (ring_add k (ring_add k (ring_add k (ring_1 k) z)
                               (ring_pow k z 2))
                   (ring_pow k z 3))
       (ring_pow k z 4)) = ring_0 k`
  MP_TAC THENL
   [UNDISCH_TAC `ring_pow k z 5 = ring_1 (k:A ring)` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    DISCH_TAC THEN RING_TAC;
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0;
                 RING_SUB; RING_1; RING_SUB_EQ_0]]);;

let RS_KLEIN_SECTIONS_INDEPENDENT = prove
 (`!(k:A ring) z u (i:int) (j:int).
        field k /\ ring_char k = 0 /\ z IN ring_carrier k /\
        u IN ring_carrier k /\ ring_pow k z 5 = ring_1 k /\ ~(z = ring_1 k) /\
        ~(rs_klein_v k u = ring_0 k) /\
        group_mul (ec_group(rs_klein_curve k u))
         (group_zpow (ec_group(rs_klein_curve k u))
           (SOME(rs_klein_x k u,rs_klein_y k u))
           i)
         (group_zpow (ec_group(rs_klein_curve k u))
           (SOME(rs_klein_x k (ring_mul k z u),rs_klein_y k (ring_mul k z u)))
           j) = NONE
        ==> (&5:int) divides i /\ (&5:int) divides j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` KLT_CHAR0_23) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add (k:A ring)
     (ring_add k (ring_add k (ring_add k (ring_1 k) z) (ring_pow k z 2))
       (ring_pow k z 3))
     (ring_pow k z 4) = ring_0 k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC KLT_PHI5 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k z u IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (ring_mul k z u) 5 = ring_pow k u 5:A`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_pow k z 5 = ring_1 (k:A ring)` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rs_klein_x k u = rs_klein_x k (ring_mul k z u):A)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(rs_klein_v k u = ring_0 (k:A ring))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC KLT_XZ_X THEN EXISTS_TAC `z:A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_div k
        (ring_add k
          (ring_add k
            (ring_add k
              (ring_add k
                (ring_sub k
                  (ring_add k
                    (ring_sub k
                      (ring_add k (ring_sub k (ring_pow k u 10)
                                    (ring_mul k (ring_of_num k 12)
                                      (ring_pow k u 9)))
                        (ring_mul k (ring_of_num k 24) (ring_pow k u 8)))
                      (ring_mul k (ring_of_num k 36) (ring_pow k u 7)))
                    (ring_mul k (ring_of_num k 60) (ring_pow k u 6)))
                  (ring_mul k (ring_of_num k 30) (ring_pow k u 5)))
                (ring_mul k (ring_of_num k 24) (ring_pow k u 4)))
              (ring_mul k (ring_of_num k 12) (ring_pow k u 3)))
            (ring_mul k (ring_of_num k 12) (ring_pow k u 2)))
          (ring_1 k))
        (ring_of_num k 12) =
       rs_klein_x (k:A ring) (ring_mul k z u))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(rs_klein_v k u = ring_0 (k:A ring))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC KLT_XZ_X2 THEN EXISTS_TAC `z:A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `u:A`; `ring_mul k z u:A`]
    RS_KLEIN_POINT_ORDER_FIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `u:A`] KLT_KLEIN_MULTIPLES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`ec_group(rs_klein_curve k u):((A#A)option)group`;
    `SOME(rs_klein_x k u,rs_klein_y k u):(A#A)option`;
    `SOME(rs_klein_x k (ring_mul k z u),
          rs_klein_y k (ring_mul k z u)):(A#A)option`]
   KLT_GROUP_INDEP) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL
   [`ec_group(rs_klein_curve k u):((A#A)option)group`;
    `SOME(rs_klein_x k u,rs_klein_y k u):(A#A)option`; `n:num`]
   GROUP_POW_MOD_ELEMENT_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `n MOD 5 < 5` MP_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SPEC_TAC(`n MOD 5`,`r:num`) THEN GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE
   `(r:num) < 5 <=> r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4`] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[GROUP_POW_1; CONJUNCT1 group_pow; option_DISTINCT; option_INJ;
               PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The family members and their sections.                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Algebra of the change of variables: numerals, carriers, the powers of c   *)
(* from the datum, and the scaled coefficients and points.                   *)
(* ------------------------------------------------------------------------- *)

let RSM_NUM_NZ = prove
 (`!k:A ring.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k)
        ==> ~(ring_of_num k 18 = ring_0 k) /\
            ~(ring_of_num k 48 = ring_0 k) /\
            ~(ring_of_num k 864 = ring_0 k)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num (k:A ring) 18 =
    ring_mul k (ring_of_num k 2) (ring_pow k (ring_of_num k 3) 2) /\
    ring_of_num k 48 =
    ring_mul k (ring_pow k (ring_of_num k 2) 4) (ring_of_num k 3) /\
    ring_of_num k 864 =
    ring_mul k (ring_pow k (ring_of_num k 2) 5)
     (ring_pow k (ring_of_num k 3) 3)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; RING_POW]);;

let RSM_NUM_DEN_CARRIER = prove
 (`!(k:A ring) u0 l t.
        u0 IN ring_carrier k /\ l IN ring_carrier k /\ t IN ring_carrier k
        ==> rs_num k u0 l t IN ring_carrier k /\
            rs_den k u0 l t IN ring_carrier k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rs_num; rs_den; rs_beta; rs_gamma; rs_klein_t] THEN
  CONJ_TAC THEN RING_CARRIER_TAC);;

(* The datum with Klein's identity: 27 b^2 H^3 + 4 a^3 T^2 = 0.              *)

let RSM_DATUM_SIMP = prove
 (`!(k:A ring) a b h0 t0 v0.
        a IN ring_carrier k /\ b IN ring_carrier k /\
        h0 IN ring_carrier k /\ t0 IN ring_carrier k /\
        v0 IN ring_carrier k /\
        ring_sub k (ring_pow k t0 2) (ring_pow k h0 3) =
        ring_mul k (ring_of_num k 1728) (ring_pow k v0 5) /\
        ring_add k
         (ring_mul k (ring_pow k h0 3)
           (ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
             (ring_mul k (ring_of_num k 27) (ring_pow k b 2))))
         (ring_mul k (ring_mul k (ring_of_num k 6912) (ring_pow k a 3))
           (ring_pow k v0 5)) = ring_0 k
        ==> ring_add k
             (ring_mul k (ring_of_num k 27)
               (ring_mul k (ring_pow k b 2) (ring_pow k h0 3)))
             (ring_mul k (ring_of_num k 4)
               (ring_mul k (ring_pow k a 3) (ring_pow k t0 2))) = ring_0 k`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* With inverses ia of a and it0 of t0: c^4 H = -48 a and c^6 T = 864 b.    *)

let RSM_C_POWERS_RING = prove
 (`!(k:A ring) a b c h0 t0 ia it0.
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ h0 IN ring_carrier k /\
        t0 IN ring_carrier k /\ ia IN ring_carrier k /\
        it0 IN ring_carrier k /\
        ring_mul k a ia = ring_1 k /\ ring_mul k t0 it0 = ring_1 k /\
        ring_add k
         (ring_mul k (ring_of_num k 27)
           (ring_mul k (ring_pow k b 2) (ring_pow k h0 3)))
         (ring_mul k (ring_of_num k 4)
           (ring_mul k (ring_pow k a 3) (ring_pow k t0 2))) = ring_0 k /\
        ring_pow k c 2 =
        ring_mul k (ring_mul k (ring_mul k (ring_neg k (ring_of_num k 18))
                                 (ring_mul k b ia))
                     h0)
         it0
        ==> ring_mul k (ring_pow k c 4) h0 =
            ring_neg k (ring_mul k (ring_of_num k 48) a) /\
            ring_mul k (ring_pow k c 6) t0 = ring_mul k (ring_of_num k 864) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN RING_TAC);;

let RSM_C_POWERS = prove
 (`!(k:A ring) a b c h0 t0 v0.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ h0 IN ring_carrier k /\
        t0 IN ring_carrier k /\ v0 IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(t0 = ring_0 k) /\
        ring_sub k (ring_pow k t0 2) (ring_pow k h0 3) =
        ring_mul k (ring_of_num k 1728) (ring_pow k v0 5) /\
        ring_add k
         (ring_mul k (ring_pow k h0 3)
           (ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
             (ring_mul k (ring_of_num k 27) (ring_pow k b 2))))
         (ring_mul k (ring_mul k (ring_of_num k 6912) (ring_pow k a 3))
           (ring_pow k v0 5)) = ring_0 k /\
        ring_pow k c 2 =
        ring_div k (ring_mul k (ring_mul k (ring_neg k (ring_of_num k 18))
                                 (ring_div k b a))
                     h0)
         t0
        ==> ring_mul k (ring_pow k c 4) h0 =
            ring_neg k (ring_mul k (ring_of_num k 48) a) /\
            ring_mul k (ring_pow k c 6) t0 = ring_mul k (ring_of_num k 864) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_div]) THEN
  MATCH_MP_TAC RSM_C_POWERS_RING THEN
  MAP_EVERY EXISTS_TAC [`ring_inv k a:A`; `ring_inv k t0:A`] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV] THEN
  MATCH_MP_TAC RSM_DATUM_SIMP THEN EXISTS_TAC `v0:A` THEN
  ASM_REWRITE_TAC[]);;

let RSM_C_NZ = prove
 (`!(k:A ring) a c h0.
        field k /\ a IN ring_carrier k /\ c IN ring_carrier k /\
        h0 IN ring_carrier k /\ ~(a = ring_0 k) /\
        ~(ring_of_num k 48 = ring_0 k) /\
        ring_mul k (ring_pow k c 4) h0 =
        ring_neg k (ring_mul k (ring_of_num k 48) a)
        ==> ~(c = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_mul k (ring_of_num k 48) a = ring_0 (k:A ring)`
  MP_TAC THENL
   [UNDISCH_TAC `c = ring_0 (k:A ring)` THEN
    UNDISCH_TAC
     `ring_mul k (ring_pow k c 4) h0 =
      ring_neg k (ring_mul k (ring_of_num k 48) (a:A))` THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      filter (fun th -> not(is_eq(concl th)) && not(is_neg(concl th)))) THEN
    REPEAT DISCH_TAC THEN RING_TAC;
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_OF_NUM]]);;

let RSM_INV_POW_INV = prove
 (`!(k:A ring) e n.
        field k /\ e IN ring_carrier k /\ ~(e = ring_0 k)
        ==> ring_inv k (ring_pow k (ring_inv k e) n) = ring_pow k e n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_INV] THEN
  MATCH_MP_TAC RING_INV_INV THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN]);;

let RSM_SCALE_NZ = prove
 (`!(k:A ring) c d.
        field k /\ c IN ring_carrier k /\ d IN ring_carrier k /\
        ~(c = ring_0 k) /\ ~(d = ring_0 k)
        ==> ring_mul k c (ring_pow k d 5) IN ring_carrier k /\
            ~(ring_mul k c (ring_pow k d 5) = ring_0 k) /\
            ring_inv k (ring_mul k c (ring_pow k d 5)) IN ring_carrier k /\
            ~(ring_inv k (ring_mul k c (ring_pow k d 5)) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (k:A ring) c (ring_pow k d 5) IN ring_carrier k /\
    ~(ring_mul k c (ring_pow k d 5) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
                 INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]]);;

(* The two scaled coefficients, with inverses of h0, t0, 48 and 864.        *)

let RSM_COEFF_RING = prove
 (`!(k:A ring) a b c d h0 t0 hw tw ih0 it0 i48 i864.
        a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\
        h0 IN ring_carrier k /\ t0 IN ring_carrier k /\
        hw IN ring_carrier k /\ tw IN ring_carrier k /\
        ih0 IN ring_carrier k /\ it0 IN ring_carrier k /\
        i48 IN ring_carrier k /\ i864 IN ring_carrier k /\
        ring_mul k h0 ih0 = ring_1 k /\ ring_mul k t0 it0 = ring_1 k /\
        ring_mul k (ring_of_num k 48) i48 = ring_1 k /\
        ring_mul k (ring_of_num k 864) i864 = ring_1 k /\
        ring_mul k (ring_pow k c 4) h0 =
        ring_neg k (ring_mul k (ring_of_num k 48) a) /\
        ring_mul k (ring_pow k c 6) t0 = ring_mul k (ring_of_num k 864) b
        ==> ring_mul k (ring_mul k (ring_neg k hw) i48)
             (ring_pow k (ring_mul k c (ring_pow k d 5)) 4) =
            ring_mul k (ring_mul k a (ring_mul k (ring_pow k d 20) hw)) ih0 /\
            ring_mul k (ring_mul k tw i864)
             (ring_pow k (ring_mul k c (ring_pow k d 5)) 6) =
            ring_mul k (ring_mul k b (ring_mul k (ring_pow k d 30) tw)) it0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN RING_TAC);;

let RSM_COV_COEFFS = prove
 (`!(k:A ring) a b c d h0 t0 hw tw.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ d IN ring_carrier k /\
        h0 IN ring_carrier k /\ t0 IN ring_carrier k /\
        hw IN ring_carrier k /\ tw IN ring_carrier k /\
        ~(c = ring_0 k) /\ ~(d = ring_0 k) /\ ~(h0 = ring_0 k) /\
        ~(t0 = ring_0 k) /\ ~(ring_of_num k 48 = ring_0 k) /\
        ~(ring_of_num k 864 = ring_0 k) /\
        ring_mul k (ring_pow k c 4) h0 =
        ring_neg k (ring_mul k (ring_of_num k 48) a) /\
        ring_mul k (ring_pow k c 6) t0 = ring_mul k (ring_of_num k 864) b
        ==> ec_cov (k,ring_0 k,ring_0 k,ring_0 k,
                    ring_div k (ring_neg k hw) (ring_of_num k 48),
                    ring_div k tw (ring_of_num k 864))
             (ring_inv k (ring_mul k c (ring_pow k d 5)),
              ring_0 k,ring_0 k,ring_0 k) =
            (k,ring_0 k,ring_0 k,ring_0 k,
             ring_div k (ring_mul k a (ring_mul k (ring_pow k d 20) hw)) h0,
             ring_div k (ring_mul k b (ring_mul k (ring_pow k d 30) tw)) t0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `d:A`] RSM_SCALE_NZ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) EC_COV_SCALE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_0] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k c (ring_pow k d 5):A`]
    RSM_INV_POW_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k c (ring_pow k d 5):A`]
    RING_INV_INV) THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_TAC THEN
  REWRITE_TAC[PAIR_EQ; ring_div] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW] THEN
  MATCH_MP_TAC RSM_COEFF_RING THEN
  MAP_EVERY EXISTS_TAC [`h0:A`; `t0:A`] THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_OF_NUM]);;

let RSM_COV_POINT = prove
 (`!(k:A ring) c d x y.
        field k /\ c IN ring_carrier k /\ d IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ~(c = ring_0 k) /\ ~(d = ring_0 k)
        ==> ec_cov_point k (ring_inv k (ring_mul k c (ring_pow k d 5)),
                            ring_0 k,ring_0 k,ring_0 k) (SOME(x,y)) =
            SOME(ring_mul k (ring_mul k (ring_pow k c 2) (ring_pow k d 10))
                  x,
                 ring_mul k (ring_mul k (ring_pow k c 3) (ring_pow k d 15))
                  y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `d:A`] RSM_SCALE_NZ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k c (ring_pow k d 5):A`]
    RSM_INV_POW_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ec_cov_point; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[ring_div] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Transport along a change of variables, the Klein curve at a point with    *)
(* V <> 0, and the facts a Klein datum gives.                                *)
(* ------------------------------------------------------------------------- *)

let RSM_COV_POINT_EQ_NONE = prove
 (`!p (f:A ring) u r s t.
        ec_cov_point f (u,r,s,t) p = NONE <=> p = NONE`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point;
              option_DISTINCT]);;

let RSM_COV_ORDER = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 u r s t p.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_curve(k,a1,a2,a3,a4,a6) p
        ==> ec_curve(ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t))
                    (ec_cov_point k (u,r,s,t) p) /\
            group_element_order
             (ec_group(ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t)))
             (ec_cov_point k (u,r,s,t) p) =
            group_element_order (ec_group(k,a1,a2,a3,a4,a6)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_COV_CURVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE THEN
  REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_MONOMORPHISM THEN
    MATCH_MP_TAC EC_COV_GROUP_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
    ASM_REWRITE_TAC[IN]]);;

let RSM_COV_INDEP = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 u r s t p q (i:int) (j:int).
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_curve(k,a1,a2,a3,a4,a6) p /\ ec_curve(k,a1,a2,a3,a4,a6) q
        ==> (group_mul (ec_group(ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t)))
              (group_zpow (ec_group(ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t)))
                (ec_cov_point k (u,r,s,t) p) i)
              (group_zpow (ec_group(ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t)))
                (ec_cov_point k (u,r,s,t) q) j) = NONE <=>
             group_mul (ec_group(k,a1,a2,a3,a4,a6))
              (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) p i)
              (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) q j) = NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_GROUP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `p IN group_carrier(ec_group(k:A ring,a1,a2,a3,a4,a6)) /\
    q IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_ZPOW th)]) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_MUL th); GROUP_ZPOW]) THEN
  REWRITE_TAC[RSM_COV_POINT_EQ_NONE]);;

(* The Klein curve at w0 with V(w0) <> 0: coefficients and discriminant.     *)

let RSM_KLEIN_SETUP = prove
 (`!(k:A ring) w0.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ w0 IN ring_carrier k /\
        ~(rs_klein_v k w0 = ring_0 k)
        ==> ring_div k (ring_neg k (rs_klein_h k w0)) (ring_of_num k 48)
            IN ring_carrier k /\
            ring_div k (rs_klein_t k w0) (ring_of_num k 864)
            IN ring_carrier k /\
            ~(ec_disc(rs_klein_curve k w0) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w0:A`] KLT_KLEIN_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w0:A`] RS_KLEIN_CURVE_DISC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_DIV; RING_NEG; RING_OF_NUM; RING_NEG_EQ_0; RING_POW;
               INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               ARITH_EQ]);;

let RSM_KLEIN_COV_ORDER = prove
 (`!(k:A ring) w0 u p.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ w0 IN ring_carrier k /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        ~(rs_klein_v k w0 = ring_0 k) /\ ec_curve(rs_klein_curve k w0) p
        ==> ec_curve(ec_cov (rs_klein_curve k w0)
                      (u,ring_0 k,ring_0 k,ring_0 k))
             (ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k) p) /\
            group_element_order
             (ec_group(ec_cov (rs_klein_curve k w0)
                        (u,ring_0 k,ring_0 k,ring_0 k)))
             (ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k) p) =
            group_element_order (ec_group(rs_klein_curve k w0)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w0:A`] RSM_KLEIN_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `ec_curve(rs_klein_curve k w0) (p:(A#A)option)` THEN
  REWRITE_TAC[rs_klein_curve] THEN DISCH_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RSM_COV_ORDER THEN ASM_REWRITE_TAC[RING_0]);;

let RSM_KLEIN_COV_INDEP = prove
 (`!(k:A ring) w0 u p q (i:int) (j:int).
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ w0 IN ring_carrier k /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        ~(rs_klein_v k w0 = ring_0 k) /\
        ec_curve(rs_klein_curve k w0) p /\ ec_curve(rs_klein_curve k w0) q
        ==> (group_mul
              (ec_group(ec_cov (rs_klein_curve k w0)
                         (u,ring_0 k,ring_0 k,ring_0 k)))
              (group_zpow
                (ec_group(ec_cov (rs_klein_curve k w0)
                           (u,ring_0 k,ring_0 k,ring_0 k)))
                (ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k) p) i)
              (group_zpow
                (ec_group(ec_cov (rs_klein_curve k w0)
                           (u,ring_0 k,ring_0 k,ring_0 k)))
                (ec_cov_point k (u,ring_0 k,ring_0 k,ring_0 k) q) j) =
             NONE <=>
             group_mul (ec_group(rs_klein_curve k w0))
              (group_zpow (ec_group(rs_klein_curve k w0)) p i)
              (group_zpow (ec_group(rs_klein_curve k w0)) q j) = NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w0:A`] RSM_KLEIN_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`ec_curve(rs_klein_curve k w0) (p:(A#A)option)`;
    `ec_curve(rs_klein_curve k w0) (q:(A#A)option)`] THEN
  REWRITE_TAC[rs_klein_curve] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MATCH_MP_TAC RSM_COV_INDEP THEN ASM_REWRITE_TAC[RING_0]);;

let RSM_POW5_ROOT = prove
 (`!(k:A ring) z w.
        z IN ring_carrier k /\ w IN ring_carrier k /\
        ring_pow k z 5 = ring_1 k
        ==> ring_pow k (ring_mul k z w) 5 = ring_pow k w 5`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* What a Klein datum and c^2 = -18 (b/a) H/T give.                          *)

let RSM_DATUM_FACTS = prove
 (`!(k:A ring) a b u0 c.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\ c IN ring_carrier k /\
        rs_klein_datum k a b u0 /\ ~(a = ring_0 k) /\ ~(b = ring_0 k) /\
        ring_pow k c 2 =
        ring_div k (ring_mul k (ring_mul k (ring_neg k (ring_of_num k 18))
                                 (ring_div k b a))
                     (rs_klein_h k u0))
         (rs_klein_t k u0)
        ==> ~(rs_klein_h k u0 = ring_0 k) /\
            ~(rs_klein_t k u0 = ring_0 k) /\
            ~(c = ring_0 k) /\
            ring_mul k (ring_pow k c 4) (rs_klein_h k u0) =
            ring_neg k (ring_mul k (ring_of_num k 48) a) /\
            ring_mul k (ring_pow k c 6) (rs_klein_t k u0) =
            ring_mul k (ring_of_num k 864) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`] RS_KLEIN_DATUM_H_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`] RS_KLEIN_DATUM_T_NZ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rs_klein_datum]) THEN
  MP_TAC(ISPEC `k:A ring` RSM_NUM_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u0:A`] KLT_KLEIN_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u0:A`] RS_KLEIN_IDENTITY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `rs_klein_h k u0:A`;
                 `rs_klein_t k u0:A`; `rs_klein_v k u0:A`] RSM_C_POWERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RSM_C_NZ THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `rs_klein_h k u0:A`] THEN
  ASM_REWRITE_TAC[]);;

let RS_KLEIN_CURVE_COV = prove
 (`!(k:A ring) a b u0 l t c.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\ l IN ring_carrier k /\
        t IN ring_carrier k /\ c IN ring_carrier k /\
        rs_klein_datum k a b u0 /\ ~(a = ring_0 k) /\ ~(b = ring_0 k) /\
        ~(rs_den k u0 l t = ring_0 k) /\
        ring_pow k c 2 =
        ring_div k (ring_mul k (ring_mul k (ring_neg k (ring_of_num k 18))
                                 (ring_div k b a))
                     (rs_klein_h k u0))
         (rs_klein_t k u0)
        ==> ec_cov (rs_klein_curve k (ring_div k (rs_num k u0 l t)
                                       (rs_den k u0 l t)))
             (ring_inv k (ring_mul k c (ring_pow k (rs_den k u0 l t) 5)),
              ring_0 k,ring_0 k,ring_0 k) =
            rs_member k a b u0 l t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`; `c:A`]
    RSM_DATUM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RSM_NUM_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u0:A`; `l:A`; `t:A`] RSM_NUM_DEN_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u0:A`] KLT_KLEIN_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_div k (rs_num k u0 l t) (rs_den k u0 l t):A`]
    KLT_KLEIN_CARRIER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_DIV]; STRIP_TAC] THEN
  REWRITE_TAC[rs_klein_curve; rs_member; rs_family_a; rs_family_b] THEN
  MP_TAC(ISPECL [`k:A ring`; `rs_num k u0 l t:A`; `rs_den k u0 l t:A`]
    RS_KLEIN_FORMS_DIV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC RSM_COV_COEFFS THEN ASM_REWRITE_TAC[]);;

let RS_MEMBER_POINT_ORDER_FIVE = prove
 (`!(k:A ring) a b u0 l t c w.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        ~(ring_of_num k 3 = ring_0 k) /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\ l IN ring_carrier k /\
        t IN ring_carrier k /\ c IN ring_carrier k /\ w IN ring_carrier k /\
        rs_klein_datum k a b u0 /\ ~(a = ring_0 k) /\ ~(b = ring_0 k) /\
        ~(rs_den k u0 l t = ring_0 k) /\
        ~(rs_klein_v k (ring_div k (rs_num k u0 l t)
                         (rs_den k u0 l t)) = ring_0 k) /\
        ring_pow k c 2 =
        ring_div k (ring_mul k (ring_mul k (ring_neg k (ring_of_num k 18))
                                 (ring_div k b a))
                     (rs_klein_h k u0))
         (rs_klein_t k u0) /\
        ring_pow k w 5 =
        ring_pow k (ring_div k (rs_num k u0 l t) (rs_den k u0 l t)) 5
        ==> ec_curve(rs_member k a b u0 l t)
             (SOME(
                   ring_mul k (ring_mul k (ring_pow k c 2)
                                (ring_pow k (rs_den k u0 l t) 10))
                    (rs_klein_x k w),
                   ring_mul k (ring_mul k (ring_pow k c 3)
                                (ring_pow k (rs_den k u0 l t) 15))
                    (rs_klein_y k w))) /\
            group_element_order (ec_group(rs_member k a b u0 l t))
             (SOME(
                   ring_mul k (ring_mul k (ring_pow k c 2)
                                (ring_pow k (rs_den k u0 l t) 10))
                    (rs_klein_x k w),
                   ring_mul k (ring_mul k (ring_pow k c 3)
                                (ring_pow k (rs_den k u0 l t) 15))
                    (rs_klein_y k w))) = 5`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`; `l:A`; `t:A`; `c:A`]
    RS_KLEIN_CURVE_COV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`; `c:A`]
    RSM_DATUM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `ring_pow k c 2:A`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `u0:A`; `l:A`; `t:A`] RSM_NUM_DEN_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`] KLT_KLEIN_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `rs_den k u0 l t:A`] RSM_SCALE_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `rs_den k u0 l t:A`;
                 `rs_klein_x k w:A`; `rs_klein_y k w:A`] RSM_COV_POINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_div k (rs_num k u0 l t) (rs_den k u0 l t):A`; `w:A`]
    RS_KLEIN_POINT_ORDER_FIVE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_DIV]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_div k (rs_num k u0 l t) (rs_den k u0 l t):A`;
    `ring_inv k (ring_mul k c (ring_pow k (rs_den k u0 l t) 5)):A`;
    `SOME(rs_klein_x k w,rs_klein_y k w):(A#A)option`]
    RSM_KLEIN_COV_ORDER) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]);;

let RS_MEMBER_SECTIONS_INDEPENDENT = prove
 (`!(k:A ring) z a b u0 l t c (i:int) (j:int).
        field k /\ ring_char k = 0 /\ z IN ring_carrier k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ u0 IN ring_carrier k /\
        l IN ring_carrier k /\ t IN ring_carrier k /\ c IN ring_carrier k /\
        ring_pow k z 5 = ring_1 k /\ ~(z = ring_1 k) /\
        rs_klein_datum k a b u0 /\ ~(a = ring_0 k) /\ ~(b = ring_0 k) /\
        ~(rs_den k u0 l t = ring_0 k) /\
        ~(rs_klein_v k (ring_div k (rs_num k u0 l t)
                         (rs_den k u0 l t)) = ring_0 k) /\
        ring_pow k c 2 =
        ring_div k (ring_mul k (ring_mul k (ring_neg k (ring_of_num k 18))
                                 (ring_div k b a))
                     (rs_klein_h k u0))
         (rs_klein_t k u0) /\
        group_mul (ec_group(rs_member k a b u0 l t))
         (group_zpow (ec_group(rs_member k a b u0 l t))
           (SOME(
                 ring_mul k (ring_mul k (ring_pow k c 2)
                              (ring_pow k (rs_den k u0 l t) 10))
                  (rs_klein_x k (ring_div k (rs_num k u0 l t)
                                  (rs_den k u0 l t))),
                 ring_mul k (ring_mul k (ring_pow k c 3)
                              (ring_pow k (rs_den k u0 l t) 15))
                  (rs_klein_y k (ring_div k (rs_num k u0 l t)
                                  (rs_den k u0 l t)))))
           i)
         (group_zpow (ec_group(rs_member k a b u0 l t))
           (SOME(
                 ring_mul k (ring_mul k (ring_pow k c 2)
                              (ring_pow k (rs_den k u0 l t) 10))
                  (rs_klein_x k (ring_mul k z (ring_div k (rs_num k u0 l t)
                                                (rs_den k u0 l t)))),
                 ring_mul k (ring_mul k (ring_pow k c 3)
                              (ring_pow k (rs_den k u0 l t) 15))
                  (rs_klein_y k (ring_mul k z (ring_div k (rs_num k u0 l t)
                                                (rs_den k u0 l t))))))
           j) = NONE
        ==> (&5:int) divides i /\ (&5:int) divides j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_of_num k 2 = ring_0 (k:A ring)) /\
    ~(ring_of_num k 3 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`; `l:A`; `t:A`; `c:A`]
    RS_KLEIN_CURVE_COV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cov")] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`; `c:A`]
    RSM_DATUM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `ring_pow k c 2:A`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `u0:A`; `l:A`; `t:A`] RSM_NUM_DEN_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (rs_num k u0 l t) (rs_den k u0 l t) IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k z (ring_div k (rs_num k u0 l t) (rs_den k u0 l t)) IN
    ring_carrier (k:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_div k (rs_num k u0 l t) (rs_den k u0 l t):A`]
    KLT_KLEIN_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_mul k z (ring_div k (rs_num k u0 l t) (rs_den k u0 l t)):A`]
    KLT_KLEIN_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_div k (rs_num k u0 l t) (rs_den k u0 l t):A`] RS_KLEIN_Y_SQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_div k (rs_num k u0 l t) (rs_den k u0 l t):A`;
    `ring_mul k z (ring_div k (rs_num k u0 l t) (rs_den k u0 l t)):A`]
    RS_KLEIN_POINT_ORDER_FIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RSM_POW5_ROOT THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `rs_den k u0 l t:A`] RSM_SCALE_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_div k (rs_num k u0 l t) (rs_den k u0 l t):A`;
    `ring_inv k (ring_mul k c (ring_pow k (rs_den k u0 l t) 5)):A`;
    `SOME(rs_klein_x k (ring_div k (rs_num k u0 l t) (rs_den k u0 l t)),
          rs_klein_y k (ring_div k (rs_num k u0 l t) (rs_den k u0 l t))):
     (A#A)option`;
    `SOME(rs_klein_x k (ring_mul k z (ring_div k (rs_num k u0 l t)
                                       (rs_den k u0 l t))),
          rs_klein_y k (ring_mul k z (ring_div k (rs_num k u0 l t)
                                       (rs_den k u0 l t)))):(A#A)option`;
    `i:int`; `j:int`] RSM_KLEIN_COV_INDEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "indep")] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `rs_den k u0 l t:A`;
    `rs_klein_x k (ring_div k (rs_num k u0 l t) (rs_den k u0 l t)):A`;
    `rs_klein_y k (ring_div k (rs_num k u0 l t) (rs_den k u0 l t)):A`]
    RSM_COV_POINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "p")] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `rs_den k u0 l t:A`;
    `rs_klein_x k (ring_mul k z (ring_div k (rs_num k u0 l t)
                                  (rs_den k u0 l t))):A`;
    `rs_klein_y k (ring_mul k z (ring_div k (rs_num k u0 l t)
                                  (rs_den k u0 l t))):A`]
    RSM_COV_POINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "q")] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `NONE:(A#A)option`)) THEN
  REMOVE_THEN "cov" (SUBST1_TAC o SYM) THEN
  REMOVE_THEN "p" (SUBST1_TAC o SYM) THEN
  REMOVE_THEN "q" (SUBST1_TAC o SYM) THEN
  REMOVE_THEN "indep" SUBST1_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `z:A`;
    `ring_div k (rs_num k u0 l t) (rs_den k u0 l t):A`; `i:int`; `j:int`]
    RS_KLEIN_SECTIONS_INDEPENDENT) THEN
  ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_rsfamily_iface;;
type_invention_error := ellport_rsfamily_tie;;
