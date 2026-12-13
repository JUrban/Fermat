(* ========================================================================= *)
(* Specialization of a Galois action on the p-power torsion of a Hecke       *)
(* module to a special fibre and the two theorems                            *)
(* TORSION_UNRAMIFIED_OUTSIDE_OF_SPECIALIZATION_EXISTS and                   *)
(* TORSION_FROBENIUS_QUADRATIC_OF_SPECIALIZATION_EXISTS. The fields are k    *)
(* and l with h; the action of the Galois group on G is act, with act s a    *)
(* group endomorphism for s in the Galois group; a valuation of l over q is  *)
(* the pair (v,m) of galrep.ml; there is no quantifier over types, so the    *)
(* type of G' is fixed by the marker u. The file needs FLT/galrep.ml         *)
(* (valuations, inertia and Frobenius) and FLT/modcurve_eisannihil.ml        *)
(* (hecke_alg, hecke_gen).                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: none of the 2 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/galrep.ml";;
needs "FLT/modcurve_eisannihil.ml";;

(* ------------------------------------------------------------------------- *)
(* torsion_frobenius_quadratic: a Frobenius s at such a (v,m) satisfies s^2  *)
(* - T_q s + q = 0 on the p-power torsion of the Hecke module (G,e), written *)
(* with group_mul, group_inv and group_pow.                                  *)
(* ------------------------------------------------------------------------- *)

let torsion_frobenius_quadratic = new_definition
 `torsion_frobenius_quadratic (k:A ring,l:B ring) (h:A->B) N p
   (G:C group,e:((num->num)->int)->C->C) (act:(B->B)->C->C) <=>
   !q v m s x.
      prime q /\ ~(q divides N * p) /\ valuation_lies_over l (v,m) q /\
      is_frobenius_at (k,l) h (v,m) q s /\
      x IN group_carrier G /\ (?n. group_pow G x (p EXP n) = group_id G)
      ==> group_mul G
           (group_mul G (act s (act s x))
             (group_inv G (e (hecke_gen q) (act s x))))
           (group_pow G x q) = group_id G`;;
