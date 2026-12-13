(* ========================================================================= *)
(* Langlands-Tunnell at 3: the statement of Langlands-Tunnell at 3 from the  *)
(* residual hypothesis (FLT/ltdescentjoin.ml) with the proof of that         *)
(* hypothesis from the Galois representations of the eigenforms of weight    *)
(* two (FLT/rds_ltresidual.ml).                                              *)
(*                                                                           *)
(* Loading: the two halves, FLT/ltdescentjoin.ml first, in its own order.    *)
(* Then FLT/rds_ltresidual.ml: the first half has loaded most of its files,  *)
(* and the files that only it needs (the part of the chain of                *)
(* FLT/rds_integral.ml from FLT/mf_periodpair.ml on, parts of the chains     *)
(* of FLT/rds_descent.ml, FLT/jonehyp.ml, FLT/dsreseigen.ml and              *)
(* FLT/rds_weightraise.ml, and FLT/rds_residual.ml) come in the order of     *)
(* that file. Many of them set no numeral priorities of their own. Those of  *)
(* the chain of FLT/rds_integral.ml are read, when FLT/rds_ltresidual.ml     *)
(* is the first file of a process, in the state that the files before them   *)
(* leave: complex, real, num, int (the complex numbers on top). So this file *)
(* sets that state before the second needs line (prioritize_int, _num,       *)
(* _real, _complex); it is also the state that the first half leaves. The    *)
(* later groups get their states from the calls between the needs lines of   *)
(* FLT/rds_integral.ml, FLT/rds_residual.ml, FLT/rds_weightraise.ml and      *)
(* FLT/rds_ltresidual.ml themselves, which are executed here as there. So    *)
(* every file of the second half is read in the state in which a fresh load  *)
(* of FLT/rds_ltresidual.ml reads it. FLT/rds_residual.ml and                *)
(* FLT/rds_weightraise.ml bind eta as a variable (each in one statement,     *)
(* with its type), and eta is a constant once the first half is loaded       *)
(* (Autoformalization/fourier_transform.ml). So the second needs line is     *)
(* under a bracket that hides the constant, as FLT/ltdescentjoin.ml loads    *)
(* FLT/ltlinesproof.ml: the second half is read without that constant, as    *)
(* in its own load. The two statements parse to the same terms with the      *)
(* constant visible; the bracket is a precaution, not a need of these files  *)
(* as they are.                                                              *)
(* type_invention_error is off for the needs lines and on for the text of    *)
(* this file; the file sets the numeral priorities after its needs lines and *)
(* restores the interface and the flag at its end.                           *)
(* ========================================================================= *)

let ltgaloisrepjoin_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ltdescentjoin.ml";;
let ltgaloisrepjoin_eta_hidden = is_hidden "eta";;
hide_constant "eta";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/rds_ltresidual.ml";;
if not ltgaloisrepjoin_eta_hidden then unhide_constant "eta";;
type_invention_error := true;;

let ltgaloisrepjoin_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

the_interface := ltgaloisrepjoin_saved_interface;;
type_invention_error := ltgaloisrepjoin_saved_tie;;
