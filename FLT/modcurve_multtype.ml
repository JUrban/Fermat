(* ========================================================================= *)
(* Multiplicative types of group actions on modules. A group G acting on a   *)
(* module J is an action map act:K->B->B; an R-module is a pair M = (group,  *)
(* scalar multiplication) as in Library/modules.ml, a subgroup I of G and a  *)
(* submodule W of J are carriers h:K->bool and W:B->bool, and a character    *)
(* chi : G -> units of R is its coercion chi:K->A. Definitions:              *)
(* multiplicative_type: every s in h acts on W as the scalar chi s;          *)
(* multiplicative_type_nat: every s in h acts on W as group_pow J x (n s),   *)
(* the n s-fold sum in the additive group J. The file needs only             *)
(* Library/grouptheory.ml.                                                   *)
(* ========================================================================= *)

needs "Library/grouptheory.ml";;

(* ------------------------------------------------------------------------- *)
(* Multiplicative types.                                                     *)
(* ------------------------------------------------------------------------- *)

(* The same with a natural number n s in place of the scalar: every s in h   *)
(* acts on the subgroup W of J as the n s-th power, the n s-fold sum of      *)
(* additive J (multiplicative_type_nat).                                     *)

let multiplicative_type_nat = new_definition
 `multiplicative_type_nat (J:B group) (act:K->B->B) (h:K->bool) (n:K->num)
                          (W:B->bool) <=>
        !s x. s IN h /\ x IN W ==> act s x = group_pow J x (n s)`;;
