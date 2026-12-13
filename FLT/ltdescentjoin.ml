(* ========================================================================= *)
(* Langlands-Tunnell at 3: the two cyclic descents K6 -> K -> Q for GL2 by a *)
(* cuspidal simple trace formula with the two lines and the statement of     *)
(* Langlands-Tunnell at 3.                                                   *)
(*                                                                           *)
(* Loading: the two halves, the two cyclic descents first.                   *)
(* FLT/cbd_descent_star.ml loads FLT/cbd_defs.ml (the definitions) and       *)
(* then the files of the two cyclic descents in the order of its own needs   *)
(* lines, the dihedral form (FLT/ltdihedralform.ml) among them. Then         *)
(* FLT/ltlinesproof.ml: of its needs lines (FLT/ltstar.ml,                   *)
(* FLT/ltclassicalform.ml, Modular/hecke_mean_square.ml) the first half has  *)
(* loaded what the two share, and what is new comes in the order of that     *)
(* file. Files in the chain of FLT/ltlinesproof.ml use eta as a variable,    *)
(* and eta is a constant once FLT/cbd_defs.ml is loaded                      *)
(* (Autoformalization/fourier_transform.ml): so the second needs line is     *)
(* under a bracket that hides the constant, as FLT/cbd_tower_join.ml and     *)
(* FLT/cbd_descent_star.ml load the tower and the dihedral form.             *)
(* type_invention_error is off for the needs lines and on for the text of    *)
(* this file; the file sets the numeral priorities after its needs lines and *)
(* restores the interface and the flag at its end.                           *)
(* ========================================================================= *)

let ltdescentjoin_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_descent_star.ml";;
let ltdescentjoin_eta_hidden = is_hidden "eta";;
hide_constant "eta";;
type_invention_error := false;;
needs "FLT/ltlinesproof.ml";;
if not ltdescentjoin_eta_hidden then unhide_constant "eta";;
type_invention_error := true;;

let ltdescentjoin_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

the_interface := ltdescentjoin_saved_interface;;
type_invention_error := ltdescentjoin_saved_tie;;
