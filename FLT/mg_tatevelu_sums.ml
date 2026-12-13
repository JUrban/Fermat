(* ========================================================================= *)
(* Velu's maps at the toric points of the Tate curve as sums over an orbit.  *)
(*                                                                           *)
(* For a field k, an element w of odd order l = 2 n + 1 >= 3 and the Tate    *)
(* curve E = modular_tatebase k m over the Laurent series, the points        *)
(* T(w^i) = modular_toricpoint k m (w^i), i = 1..n, are a half system of     *)
(* the subgroup of order l of the toric points. For a toric point T(c)       *)
(* with c^l <> 1 Velu's coordinates ec_velu_xs, ec_velu_ys at that set are   *)
(*                                                                           *)
(*   sum over j < l of T(c w^j)  -  sum over 1 <= j < l of T(w^j)            *)
(*                                                                           *)
(* in the first and in the second coordinate, as soon as T(c) + T(w^j) =     *)
(* T(c w^j) on E (MODULAR_TATEBASE_VELU_TORIC_OF_ADD). That holds over       *)
(* every field when c and w are powers of one element                        *)
(* (MODULAR_TATEBASE_VELU_TORIC_POW, from MODULAR_TATEPT_CHORD_ADD) and in   *)
(* characteristic 0 for every c (MODULAR_TATEBASE_VELU_TORIC_CHAR_ZERO,      *)
(* from MODULAR_TATEBASE_TORICPOINT_ADD; at level 1 it is                    *)
(* MODULAR_VELU_TORICPOINT_EQ_SUM_RANGE_SUB_SUM_ICO).                        *)
(*                                                                           *)
(* Section 1: a sum over 1 <= j < 2 n + 1 as a sum of pairs j, 2 n + 1 - j   *)
(* (RING_SUM_HALF_PAIRS, RING_SUM_ORBIT_PAIRS); Velu's coordinates at a      *)
(* point off the summing set as the point plus the pair sums of its          *)
(* translates, over every field (EC_VELU_XS_YS_SUM_PAIRS, by VLA_ORBIT_XY    *)
(* termwise); two Weierstrass curves with the same a1, a2, a3 that share     *)
(* two points with different x are equal (EC_CURVE_EQ_OF_TWO_POINTS).        *)
(*                                                                           *)
(* Section 2: the Tate curve. Its normal form (MODULAR_TATEBASE_FORM), the   *)
(* first coordinates of two toric points (MODULAR_TORICPOINT_FST_EQ), the    *)
(* negative of a toric point of a root of unity, the core and its two        *)
(* instances.                                                                *)
(*                                                                           *)
(* Numeral priority: num, pinned after the needs lines; the interface is     *)
(* restored at the end.                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 14 theorems of this file are kept.   *)

needs "FLT/mg_tate_torsion.ml";;
needs "FLT/modcurve_toricorbit.ml";;
needs "Elliptic/veluq.ml";;

let mg_tatevelu_sums_saved_interface = !the_interface;;
let mg_tatevelu_sums_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Section 1. General lemmas.                                                *)
(* ------------------------------------------------------------------------- *)

(* Two Weierstrass curves with the same a1, a2, a3 that share two points     *)
(* with different first coordinates are equal.                               *)

let EC_CURVE_EQ_OF_TWO_POINTS = prove
 (`!f a1 a2 a3 a4 a6 b4 b6 x1 y1 x2 y2:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,b4,b6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ec_curve(f,a1,a2,a3,b4,b6) (SOME(x2,y2)) /\
        ~(x1 = x2)
        ==> a4 = b4 /\ a6 = b6`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul f (ring_sub f a4 b4) (ring_sub f x1 x2):A = ring_0 f`
  MP_TAC THENL [RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_SUB; RING_SUB_EQ_0] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `a4:A = b4` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Section 2: the toric points of the Tate curve.                            *)
(* ------------------------------------------------------------------------- *)

(* The Tate curve at level p has a1 = 1 and a2 = a3 = 0.                     *)

let MODULAR_TATEBASE_FORM = prove
 (`!(k:A ring) p.
     field k /\ ~(p = 0)
     ==> ?a4 a6.
           a4 IN ring_carrier(laurent_field k) /\
           a6 IN ring_carrier(laurent_field k) /\
           modular_tatebase k p =
           (laurent_field k,ring_1(laurent_field k),ring_0(laurent_field k),
            ring_0(laurent_field k),a4,a6)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_qexpand k p (laurent_ofint (k:A ring) modular_tatea4)`;
    `laurent_qexpand k p (laurent_ofint (k:A ring) modular_tatea6)`] THEN
  REWRITE_TAC[modular_tatebase; PAIR_EQ] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `laurent_field(k:A ring)` THEN
  ASM_SIMP_TAC[LAURENT_OFINT_CARRIER]);;

(* The coordinates of a toric point are Laurent series.                      *)

let MODULAR_TORICPOINT_IN_CARRIER = prove
 (`!(k:A ring) p c.
     field k /\ c IN ring_carrier k
     ==> FST(modular_toricpoint k p c) IN ring_carrier(laurent_field k) /\
         SND(modular_toricpoint k p c) IN ring_carrier(laurent_field k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `c:A`; `0`] MODULAR_TATEPS_LAURENT) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP LAURENT_FIELD) THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `powser_ring (k:A ring) (:1)` THEN
  ASM_SIMP_TAC[MODULAR_TATEPS_IN_CARRIER]);;

(* Two toric points with the same first coordinate: the parameters are       *)
(* equal or inverse to each other.                                           *)

let MODULAR_TORICPOINT_FST_EQ = prove
 (`!(k:A ring) p c d.
     field k /\ c IN ring_carrier k /\ d IN ring_carrier k /\
     ~(c = ring_1 k) /\ ~(d = ring_1 k) /\
     FST(modular_toricpoint k p c) = FST(modular_toricpoint k p d)
     ==> c = d \/ ring_mul k c d = ring_1 k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_TORIC_CONST_INJ THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (&0)`) THEN
  ASM_SIMP_TAC[MODULAR_TORICPOINT_FST_COEFF_ZERO]);;

(* If w^l = 1 and c^l <> 1, then c w^j is not 1 and c is not w^j.            *)

let RING_ORBIT_POW_NE = prove
 (`!(r:A ring) w c l j.
     w IN ring_carrier r /\ c IN ring_carrier r /\
     ring_pow r w l = ring_1 r /\ ~(ring_pow r c l = ring_1 r)
     ==> ~(ring_mul r c (ring_pow r w j) = ring_1 r) /\
         ~(c = ring_pow r w j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow r (ring_pow r w j) l:A = ring_1 r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `\x:A. ring_pow r x l`) THEN
    REWRITE_TAC[RING_POW_ONE] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_MUL_RID];
    DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_tatevelu_sums_saved_interface;;
type_invention_error := mg_tatevelu_sums_saved_tie;;
