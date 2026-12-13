(* ========================================================================= *)
(* Eisenstein annihilation of Hecke torsion and the main statement: a        *)
(* hecke_alg-module killed by every T_l - (l + 1), l prime outside S, has    *)
(* trivial m-torsion for every maximal ideal m that misses one of them. The  *)
(* file needs Library/modules.ml and FLT/mf_heckeproj.ml (hecke_alg).        *)
(* ========================================================================= *)
(* Pruned for this repository: none of the 2 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "Library/modules.ml";;
needs "FLT/mf_heckeproj.ml";;

(* ------------------------------------------------------------------------- *)
(* hecke_gen: the variable X_l of hecke_alg = Z[X_l : l prime]; l is a num   *)
(* and the theorems assume prime l.                                          *)
(* ------------------------------------------------------------------------- *)

let hecke_gen = new_definition
 `hecke_gen (l:num) = poly_var integer_ring l`;;

(* ------------------------------------------------------------------------- *)
(* hecke_torsion: the elements of a hecke_alg-module (G,e) killed by every t *)
(* IN m.                                                                     *)
(* ------------------------------------------------------------------------- *)

let hecke_torsion = new_definition
 `hecke_torsion (G:B group,e:((num->num)->int)->B->B) m =
        {x | x IN group_carrier G /\ !t. t IN m ==> e t x = group_id G}`;;
