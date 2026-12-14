(* ========================================================================= *)
(* Print FERMAT_LAST_THEOREM, its hypotheses and the axioms of the session,  *)
(* as check.ml of the root directory does.                                   *)
(* ========================================================================= *)

print_string ("\nFERMAT_LAST_THEOREM =\n  " ^ string_of_thm FERMAT_LAST_THEOREM ^ "\n");;
print_string ("hypotheses of the theorem: " ^ string_of_int (length (hyp FERMAT_LAST_THEOREM)) ^ "\n");;
print_string ("axioms of the session: " ^ string_of_int (length (axioms())) ^ "\n");;
do_list (fun th -> print_string ("  " ^ string_of_thm th ^ "\n")) (axioms());;
