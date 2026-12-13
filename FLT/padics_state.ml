(* ========================================================================= *)
(* The load lines and the parser settings of Examples/padics.ml (numeral     *)
(* priorities, the flag for invented type variables, interface lines)        *)
(* without its definitions and theorems. Files that were written to be read  *)
(* after padics.ml and use none of its theorems load this file in its place  *)
(* and are read in the same parser state.                                    *)
(* ========================================================================= *)

needs "Library/prime.ml";;
needs "Multivariate/metric.ml";;
prioritize_real();;
