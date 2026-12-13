(* ========================================================================= *)
(* Addition of the toric and non-toric points of the Tate base curve over    *)
(* the Laurent series k((t)) of a field k.                                   *)
(*                                                                           *)
(* The group of the Tate base curve modular_tatebase k p, its level p = 1,   *)
(* and the sums of toric and non-toric points: the points lie on the curve   *)
(* and add as their parameters c t^j multiply. All are instances of the      *)
(* theorems on the points modular_tatepoint k p c j of                       *)
(* FLT/modcurve_tatecusps.ml (MODULAR_TATEPOINT_IN_POINTS, _ADD, _NEG),      *)
(* which hold for every field k; the antecedent ring_char k = 0 of the       *)
(* statements below is not used.                                             *)
(*                                                                           *)
(* The theorems are MODULAR_TORICPOINT_ADD_TORICPOINT_CHAR_ZERO and          *)
(* MODULAR_TORICPOINT_ADD_NONTORICPOINT_CHAR_ZERO.                           *)
(*                                                                           *)
(* The unit c is an element c of the carrier with ~(c = ring_0 k); points    *)
(* are option pairs: a point (x,y) is SOME(x,y) IN ec_points E, the sum of   *)
(* two points is group_mul (ec_group E), 0 is NONE; the curves are           *)
(* modular_tatelaurent k and modular_tatebase k p.                           *)
(*                                                                           *)
(* Numeral priorities: complex, real, num, int from the top, pinned after    *)
(* the needs lines; the interface is restored at the end.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 10 theorems of this file are kept.   *)

needs "Multivariate/transcendentals.ml";;
needs "Multivariate/complex_ring.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "FLT/localfield_topology.ml";;
needs "Multivariate/realanalysis.ml";;
needs "FLT/padics_state.ml";;
needs "Elliptic/ecgroup.ml";;
needs "FLT/laurentfield.ml";;
needs "FLT/ecdivmul.ml";;
needs "FLT/ecdivdeg.ml";;
needs "FLT/modcurve_tateslots.ml";;
needs "FLT/modcurve_tateorigin.ml";;
needs "FLT/modcurve_tatecusps.ml";;
needs "FLT/modcurve_tateorigin.ml";;

let mg_tate_add0_saved_interface = !the_interface;;
let mg_tate_add0_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The group of the Tate base curve, and the curve at level 1.               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TATEBASE_GROUP = prove
 (`!(k:A ring) p.
     field k /\ ~(p = 0)
     ==> group_carrier(ec_group(modular_tatebase k p)) =
         ec_points(modular_tatebase k p) /\
         group_id(ec_group(modular_tatebase k p)) = NONE /\
         group_inv(ec_group(modular_tatebase k p)) =
         ec_neg(modular_tatebase k p) /\
         group_mul(ec_group(modular_tatebase k p)) =
         ec_add(modular_tatebase k p)`,
  MATCH_ACCEPT_TAC MODULAR_TATEBASE_EC_GROUP);;

let MODULAR_TATEBASE_1 = prove
 (`!k:A ring. field k ==> modular_tatebase k 1 = modular_tatelaurent k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[modular_tatebase; modular_tatelaurent] THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_1; RING_0; RING_1; LAURENT_OFINT_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_tate_add0_saved_interface;;
type_invention_error := mg_tate_add0_saved_tie;;
