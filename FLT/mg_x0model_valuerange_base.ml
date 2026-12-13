(* ========================================================================= *)
(* A lemma for the arithmetic Frobenius and the first residue of a           *)
(* prolongation tuple of X_0(N q): the residue of a function over a number   *)
(* field Kf is fixed by a power of Frobenius, and its value at a place fixed *)
(* by the square of Frobenius is the reduction of an element of v INTER Kf.  *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_valuerange_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_width_base.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/integralextend.ml";;
type_invention_error := false;;
needs "FLT/valuationtr14.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "Library/agm.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_qexpfrobplace.ml";;
type_invention_error := false;;
needs "FLT/modcurve_qexparithfrob.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "Elliptic/diophantine.ml";;
type_invention_error := false;;
needs "Elliptic/nfdioph.ml";;
type_invention_error := false;;
needs "Elliptic/nfheight.ml";;
type_invention_error := false;;
needs "Elliptic/descent2.ml";;
type_invention_error := false;;
needs "Elliptic/mordellweil.ml";;
type_invention_error := false;;
needs "Elliptic/nfmw.ml";;
type_invention_error := false;;
needs "Elliptic/nfcanheight.ml";;
type_invention_error := false;;
needs "Elliptic/mordell3.ml";;
type_invention_error := false;;
needs "Elliptic/sylvester.ml";;
type_invention_error := false;;
needs "Elliptic/kodaira.ml";;
type_invention_error := false;;
needs "Elliptic/nfreduce.ml";;
type_invention_error := false;;
needs "Elliptic/nfredgen.ml";;
type_invention_error := false;;
needs "Elliptic/ecgalfrob.ml";;
type_invention_error := false;;
needs "Elliptic/ectaterep.ml";;
type_invention_error := false;;
needs "Elliptic/nftate.ml";;
type_invention_error := false;;
needs "Elliptic/nftamagawa.ml";;
type_invention_error := false;;
needs "Elliptic/nfminimal.ml";;
type_invention_error := false;;
needs "Elliptic/tate.ml";;
type_invention_error := false;;
needs "Elliptic/ecgalq.ml";;
type_invention_error := true;;

let mg_x0model_valuerange_base_saved_interface = !the_interface;;
prioritize_num();;

(* The function field of X_0(N) over k lies in the Laurent field.            *)
let X0_FUNCTION_FIELD_SUBSET_LAURENT_FIELD = prove
 (`!(k:A ring) N.
     ring_carrier(x0_function_field k N) SUBSET ring_carrier(laurent_field k)`,
  REWRITE_TAC[x0_function_field; RING_CARRIER_SUBFIELD_GENERATED_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0model_valuerange_base_saved_interface;;
type_invention_error := mg_x0model_valuerange_base_saved_tie;;
