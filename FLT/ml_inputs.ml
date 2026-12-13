(* ========================================================================= *)
(* A tactic for statements that are stated as predicates of a type.          *)
(*                                                                           *)
(* A statement that asserts a ring on a type C that no argument of the       *)
(* statement carries is stated as a constant whose arguments carry its type  *)
(* variables, with a last argument that is used at (:C); the rest of the     *)
(* statement is the body of the definition.                                  *)
(*                                                                           *)
(* The tactic ML_INPUT_TAC proves, for a constant c defined in this way,     *)
(* that (!args. c args) is equivalent to the statement with its universal    *)
(* quantifiers in another order.                                             *)
(*                                                                           *)
(* Loading. The needs lines bring the files that define the constants of the *)
(* statements that other files define in this way:                           *)
(* FLT/mfnotions.ml (the notions of an elliptic curve),                      *)
(* mf_primitiveform.ml, galrepcond.ml (galois_rep_unipotent_on_inertia_at),  *)
(* qbarclosure.ml (qbar_setting), cohshapiroind.ml and cohheckedclass.ml.    *)
(* The numeral priorities are set before the third and the fifth needs line: *)
(* every file of the closure is then read under the priorities of a fresh    *)
(* load of the needs line that brings it (with the complex numbers last      *)
(* where that load has none). type_invention_error is off for the needs      *)
(* lines and on for the text of this file, which is read under               *)
(* prioritize_int, _complex, _num, _real; the interface and the flag are     *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

let ml_inputs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mfnotions.ml";;
type_invention_error := false;;
needs "FLT/mf_primitiveform.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/galrepcond.ml";;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
prioritize_real();;
type_invention_error := false;;
needs "FLT/cohshapiroind.ml";;
type_invention_error := false;;
needs "FLT/cohheckedclass.ml";;
type_invention_error := ml_inputs_saved_tie;;

let ml_inputs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_inputs_saved_interface;;
type_invention_error := ml_inputs_saved_tie;;
