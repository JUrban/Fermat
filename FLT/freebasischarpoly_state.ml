(* ========================================================================= *)
(* The load lines and the parser settings of FLT/freebasischarpoly.ml        *)
(* (numeral priorities, the flag for invented type variables, interface      *)
(* lines) without its definitions and theorems. Files that were written to   *)
(* be read after freebasischarpoly.ml and use none of its theorems load this *)
(* file in its place and are read in the same parser state.                  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/dedekind_valuation.ml";;
type_invention_error := true;;
