(* ========================================================================= *)
(* Fermat's Last Theorem in HOL Light: load the proof and print the theorem, *)
(* its hypotheses and the axioms that the session holds.                     *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "check.ml";;                                                      *)
(*                                                                           *)
(* or, without a terminal, from the same directory:                          *)
(*                                                                           *)
(*   echo 'loadt "check.ml";;' | LINE_EDITOR=env /path/to/hol-light/hol.sh   *)
(* ========================================================================= *)

loadt "make.ml";;

Printf.printf "\nFERMAT_LAST_THEOREM =\n  %s\n" (string_of_thm FERMAT_LAST_THEOREM);;
Printf.printf "hypotheses of the theorem: %d\n" (length (hyp FERMAT_LAST_THEOREM));;
Printf.printf "axioms of the session: %d\n" (length (axioms()));;
do_list (fun th -> Printf.printf "  %s\n" (string_of_thm th)) (axioms());;
