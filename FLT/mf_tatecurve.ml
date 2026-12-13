(* ========================================================================= *)
(* The Tate curve over C.                                                    *)
(*                                                                           *)
(*   tate_a4 t = (1 - E4)/48, tate_a6 t = (1 - 3 E4 + 2 E6)/1728;            *)
(*   TATE_CURVE_EQ: Tate's X and Y satisfy Y^2 + X Y = X^3 + a4 X + a6;      *)
(*   EISNORM_QEXPANSION_FROM1, TATE_A4_QEXPANSION and TATE_A6_QEXPANSION:    *)
(*   a4 = -5 sum_n sigma_3(n) q^n and                                        *)
(*   a6 = -sum_n (5 sigma_3(n) + 7 sigma_5(n))/12 q^n.                       *)
(*                                                                           *)
(*   TATE_X_NE, TATE_ADDITION: the chord rule for a1 = 1 with denominators   *)
(*   cleared, for z, w, z + w, z - w off the lattice:                        *)
(*     (x3 + x1 + x2) (x2 - x1)^2 = (y2 - y1)^2 + (y2 - y1) (x2 - x1),       *)
(*     y3 (x2 - x1) = -(y2 - y1 + x2 - x1) x3 - (y1 x2 - y2 x1),             *)
(*   with (x1, y1) = P(z), (x2, y2) = P(w), (x3, y3) = P(z + w);             *)
(*   TATE_INVERSION: X(t - z) = X(z) and Y(t - z) = -X(z) - Y(z).            *)
(*                                                                           *)
(* Proofs. With c = 2 pi i, wp = c^2 (X + 1/12) and wp' = c^3 (2 Y + X), and *)
(* g2/c^4 = E4/12, g3/c^6 = -E6/216 (WG2_EISNORM, WG3_EISNORM), the          *)
(* differential equation of wp becomes the Tate equation, and the addition   *)
(* theorems for wp and wp' become the chord rule with slope                  *)
(* (y2 - y1)/(x2 - x1); the chord slope of wp is c (2 lambda + 1). The       *)
(* inversion is the evenness of wp, the oddness of wp' and periodicity under *)
(* t.                                                                        *)
(* ========================================================================= *)

needs "FLT/mf_wpdqexp.ml";;
needs "FLT/mf_ecgroup.ml";;
let mf_tatecurve_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Tate curve over C: with a4 = (1 - E4)/48 and                          *)
(* a6 = (1 - 3 E4 + 2 E6)/1728, Y^2 + X Y = X^3 + a4 X + a6 (from the        *)
(* differential equation of wp, g2 = (2 pi i)^4 E4/12 and                    *)
(* g3 = -(2 pi i)^6 E6/216), and the q-expansions a4 = -5 sum sigma_3(n) q^n *)
(* and a6 = -sum (5 sigma_3(n) + 7 sigma_5(n))/12 q^n.                       *)
(* ------------------------------------------------------------------------- *)

let tate_a4 = new_definition
 `tate_a4 t = (Cx(&1) - eisenstein_e 4 t) / Cx(&48)`;;

let tate_a6 = new_definition
 `tate_a6 t =
    (Cx(&1) - Cx(&3) * eisenstein_e 4 t + Cx(&2) * eisenstein_e 6 t) /
        Cx(&1728)`;;

let TATE_CURVE_EQ = prove
 (`!t z. t IN upper_halfplane /\ ~(z IN lattice t)
         ==> tate_y t z pow 2 + tate_x t z * tate_y t z =
             tate_x t z pow 3 + tate_a4 t * tate_x t z + tate_a6 t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`] WEIERSTRASS_ODE) THEN
  ASM_SIMP_TAC[WG2_EISNORM; WG3_EISNORM] THEN
  REWRITE_TAC[tate_x; tate_y; tate_a4; tate_a6; CX_MUL; CX_DIV; CX_POW] THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let EISNORM_QEXPANSION_FROM1 = prove
 (`!k t. 4 <= k /\ EVEN k /\ t IN upper_halfplane
         ==> ((\n. eisncoeff k n * nome (&1) t pow n) sums
              (eisenstein_e k t - Cx(&1))) (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n. eisncoeff k n * nome (&1) t pow n`; `eisenstein_e k t`;
                 `0`; `1`] SUMS_OFFSET) THEN
  ASM_SIMP_TAC[EISNORM_QEXPANSION; ARITH] THEN
  REWRITE_TAC[NUMSEG_SING; VSUM_SING; EISNCOEFF_0; complex_pow] THEN
  REWRITE_TAC[COMPLEX_MUL_LID]);;

let TATE_A4_QEXPANSION = prove
 (`!t. t IN upper_halfplane
       ==> ((\n. --Cx(&(5 * divisor_sum 3 n)) * nome (&1) t pow n) sums
            tate_a4 t) (from 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tate_a4 t = --inv(Cx(&48)) * (eisenstein_e 4 t - Cx(&1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[tate_a4] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  MP_TAC(SPECL [`4`; `t:complex`] EISNORM_QEXPANSION_FROM1) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(MP_TAC o SPEC `--inv(Cx(&48))` o
    MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EISNCOEFF_4_8; ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN CONV_TAC COMPLEX_FIELD);;

let TATE_A6_QEXPANSION = prove
 (`!t. t IN upper_halfplane
       ==> ((\n. --Cx(&(5 * divisor_sum 3 n + 7 * divisor_sum 5 n) / &12) *
                 nome (&1) t pow n) sums tate_a6 t) (from 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `tate_a6 t = --(Cx(&3) / Cx(&1728)) * (eisenstein_e 4 t - Cx(&1)) +
                Cx(&2) / Cx(&1728) * (eisenstein_e 6 t - Cx(&1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[tate_a6] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  MP_TAC(SPECL [`4`; `t:complex`] EISNORM_QEXPANSION_FROM1) THEN
  MP_TAC(SPECL [`6`; `t:complex`] EISNORM_QEXPANSION_FROM1) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&2) / Cx(&1728)` o
    MATCH_MP SERIES_COMPLEX_LMUL) THEN
  DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `--(Cx(&3) / Cx(&1728))` o
    MATCH_MP SERIES_COMPLEX_LMUL) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[IMP_IMP] THEN
  ONCE_REWRITE_TAC[CONJ_SYM] THEN DISCH_THEN(MP_TAC o MATCH_MP SERIES_ADD) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EISNCOEFF_4_8; EISNCOEFF_6;
               ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD; CX_MUL; CX_ADD;
              CX_DIV] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The chord rule for y^2 + x y = x^3 + a4 x + a6 (a1 = 1) in Tate's         *)
(* coordinates, from WP_ADDITION and WPD_ADDITION, with denominators         *)
(* cleared; and the inversion X(t - z) = X(z), Y(t - z) = -X(z) - Y(z)       *)
(* (u -> q/u).                                                               *)
(* ------------------------------------------------------------------------- *)

let TATE_X_NE = prove
 (`!t z w. t IN upper_halfplane /\ ~(z IN lattice t) /\ ~(w IN lattice t) /\
           ~(z + w IN lattice t) /\ ~(z - w IN lattice t)
           ==> ~(tate_x t z = tate_x t w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`; `w:complex`] WP_TWO_TO_ONE) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `tate_x t z = tate_x t w` THEN
  REWRITE_TAC[tate_x] THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let TATE_ADDITION = prove
 (`!t z w. t IN upper_halfplane /\ ~(z IN lattice t) /\ ~(w IN lattice t) /\
           ~(z + w IN lattice t) /\ ~(z - w IN lattice t)
           ==> (tate_x t (z + w) + tate_x t z + tate_x t w) *
               (tate_x t w - tate_x t z) pow 2 =
               (tate_y t w - tate_y t z) pow 2 +
               (tate_y t w - tate_y t z) * (tate_x t w - tate_x t z) /\
               tate_y t (z + w) * (tate_x t w - tate_x t z) =
               --(tate_y t w - tate_y t z + tate_x t w - tate_x t z) *
                 tate_x t (z + w) -
               (tate_y t z * tate_x t w - tate_y t w * tate_x t z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`; `w:complex`] TATE_X_NE) THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`; `w:complex`] WPD_ADDITION) THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`; `w:complex`] WP_ADDITION) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[tate_x; tate_y] THEN
  SPEC_TAC(`wp t (z + w)`,`P3:complex`) THEN
  SPEC_TAC(`wpd t (z + w)`,`D3:complex`) THEN
  SPEC_TAC(`wp t z`,`P1:complex`) THEN SPEC_TAC(`wpd t z`,`D1:complex`) THEN
  SPEC_TAC(`wp t w`,`P2:complex`) THEN SPEC_TAC(`wpd t w`,`D2:complex`) THEN
  REPEAT GEN_TAC THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let TATE_INVERSION = prove
 (`!t z. t IN upper_halfplane /\ ~(z IN lattice t)
         ==> tate_x t (t - z) = tate_x t z /\
             tate_y t (t - z) = --(tate_x t z) - tate_y t z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:complex) - z = --z + t` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  SUBGOAL_THEN `~(--z IN lattice t)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LATTICE_NEG; COMPLEX_NEG_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN `wp t (--z + t) = wp t z /\ wpd t (--z + t) = --(wpd t z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`t:complex`; `--z:complex`; `t:complex`] WP_PERIODIC) THEN
      ASM_REWRITE_TAC[T_IN_LATTICE; WP_EVEN];
      MP_TAC(SPECL [`t:complex`; `--z:complex`; `t:complex`] WPD_PERIODIC) THEN
      ASM_SIMP_TAC[T_IN_LATTICE; WPD_ODD]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tate_x; tate_y] THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;
the_interface := mf_tatecurve_saved_interface;;
