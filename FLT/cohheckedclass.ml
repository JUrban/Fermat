(* ========================================================================= *)
(* Diamond-class coefficients for the Hecke operators on the cohomology of   *)
(* the congruence subgroups Gamma_H(N): the units character of Gamma_H(N),   *)
(* the conjugation map of the Hecke correspondence at l into the whole       *)
(* group, the diamond-class condition on a module and the Hecke operator on  *)
(* its invariants, with its value on an invariant (the number of right       *)
(* cosets times the invariant). Gamma_H(N) is cohcarrier_gamma_h of          *)
(* FLT/cohlevel.ml; the Hecke operator hcoh_inv on invariants is that of     *)
(* FLT/cohtransferhecke.ml. The file needs FLT/cohlevel.ml,                  *)
(* FLT/cohcarrier.ml and FLT/cohtransferhecke.ml.                            *)
(* ========================================================================= *)
(* Pruned for this repository: the one theorem of this file is not kept;     *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/cohlevel.ml";;
needs "FLT/cohcarrier.ml";;
needs "FLT/cohtransferhecke.ml";;

(* ------------------------------------------------------------------------- *)
(* Units character, conjugation map, diamond classes and their Hecke         *)
(* operator.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* The conjugation map of the Hecke correspondence at l on Gamma_H(N) INTER  *)
(* Gamma^0(l), with values in the whole of Gamma_H(N).                       *)
let hcoh_c_top = new_definition
 `hcoh_c_top (l:num) (m:int^2^2) = cohcarrier_conj_upper l m`;;

