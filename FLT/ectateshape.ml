(* ========================================================================= *)
(* TATE_TORSION_SHAPE and TATE_UNIT_KUMMER, from the series identities of    *)
(* the Tate curve (H11 below: TATE_SERIES_IDENTITIES of                      *)
(* FLT/localfield_tate.ml), for every odd prime p:                           *)
(*                                                                           *)
(*   the local setting: O, the integers of a finite Galois subextension of   *)
(*   c/Q_p, complete for J, with a primitive p-th root of unity zeta and a   *)
(*   p-th root t of q in pZ_p, t in J (TATE_TORSION_SETTING)                 *)
(*   E_q[p](c) for the Tate curve of series with (I1)-(I3) is the grid       *)
(*   Psi(i,j) = TP(zeta^i t^j), additive mod p, and g in Gal(c/Q_p) with     *)
(*   g zeta = zeta^a, g t = zeta^b t maps Psi(i,j) to Psi(a i + b j, j)      *)
(*   (TATE_CURVE_TORSION_SHAPE; for H11's series                             *)
(*   TATE_H11_CURVE_TORSION_SHAPE)                                           *)
(*   E[n](c) and E_q[n](c) at a Tate parameter q of E through the twist,     *)
(*   equivariant up to the sign of g s / s (EC_TORSION_TWIST_OF_TATE_        *)
(*   PARAMETER); inertia fixes s for p odd, so E[p](c) has the grid shape    *)
(*   with qT = Delta times a unit (EC_TORSION_SHAPE_OF_TATE)                 *)
(*   E[p](k), k an algebraic closure of Q embedded in c, with local inertia  *)
(*   acting through local_galois_to_global (TATE_TORSION_SHAPE)              *)
(*   if p does not divide v_p(Delta), some Q in E[p](k) is moved by an       *)
(*   element of the inertia group at the place of e fixing the p-th roots of *)
(*   unity and given p-th roots of inertia-fixed units (TATE_UNIT_KUMMER, by *)
(*   PADIC_ALGEBRAIC_CLOSURE_KUMMER_INERTIA)                                 *)
(* ========================================================================= *)
(* Pruned for this repository: none of the 19 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "FLT/ectateh11.ml";;
needs "Elliptic/eclocalglobal.ml";;
let ectateshape_tie = !type_invention_error;;
let ectateshape_hide =
  filter (fun c -> can get_const_type c && not(is_hidden c))
         ["V"; "Z"; "PI"; "FV"];;
type_invention_error := false;;
do_list hide_constant ectateshape_hide;;
needs "FLT/localfield_kummer.ml";;
do_list unhide_constant ectateshape_hide;;
type_invention_error := ectateshape_tie;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ectateshape_iface = !the_interface;;
let ellport_ectateshape_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* T5. TATE_UNIT_KUMMER.                                                     *)
(* ------------------------------------------------------------------------- *)

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ectateshape_iface;;
type_invention_error := ellport_ectateshape_tie;;
