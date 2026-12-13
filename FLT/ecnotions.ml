(* ========================================================================= *)
(* Elliptic-curve notions. Definitions only. They are stated on integral     *)
(* Weierstrass models w = (A1,A2,A3,A4,A6) over Z, in the vocabulary of the  *)
(* Elliptic library (ec_disc, ec_c4, ec_trace, ec_tors, ec_map and           *)
(* ec_galois_irreducible) and of FLT/galrep.ml (valuation_lies_over).        *)
(*                                                                           *)
(* ec_good_prime_for w p: p does not divide the discriminant of the model w. *)
(* ec_semistable_model w: no prime q divides both the discriminant and c4    *)
(* of w, so w has multiplicative reduction wherever it is bad.               *)
(* ec_ap w p: the trace of Frobenius of the reduction of w modulo p.         *)
(* ec_mod_rep_irreducible k w n: ec_galois_irreducible for w over the field  *)
(* k (Q-bar in the uses), on the n-torsion. ec_no_inertia_fixed_torsion k w  *)
(* p: no nonzero p-torsion point of w over k is fixed by an inertia group of *)
(* a place of k over p.                                                      *)
(* frey_conductor_level (a,b,c,p) N: N is positive, squarefree and supported *)
(* on the primes dividing abc.                                               *)
(*                                                                           *)
(* Comparison with the notions of the Elliptic library. ec_good_prime_for    *)
(* and ec_semistable_model are properties of the given integral model.       *)
(* ec_good_at p a and ec_semistable_at p a (Elliptic/minimal.ml) quantify    *)
(* over the rational models b of the curve a (ec_rational_model a b), with   *)
(* ec_good_reduction and ec_multiplicative_reduction (Elliptic/frey.ml) on   *)
(* b. So for an integral model, ec_good_prime_for implies ec_good_at at the  *)
(* model itself, and the converse needs the model to be minimal at p.        *)
(* ========================================================================= *)

needs "Elliptic/ecgalq.ml";;
needs "Library/pocklington.ml";;
needs "FLT/galrep.ml";;

let ec_good_prime_for = new_definition
 `ec_good_prime_for (A1:int,A2:int,A3:int,A4:int,A6:int) p <=>
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6))`;;

let ec_semistable_model = new_definition
 `ec_semistable_model (A1:int,A2:int,A3:int,A4:int,A6:int) <=>
        !q. prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
            ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))`;;

let ec_ap = new_definition
 `ec_ap (A1:int,A2:int,A3:int,A4:int,A6:int) p =
        ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                 A4 rem &p,A6 rem &p)`;;

let ec_mod_rep_irreducible = new_definition
 `ec_mod_rep_irreducible (k:A ring) (A1:int,A2:int,A3:int,A4:int,A6:int) n <=>
        ec_galois_irreducible (subfield_generated k {},k) I
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6) n`;;

let ec_no_inertia_fixed_torsion = new_definition
 `ec_no_inertia_fixed_torsion (k:A ring)
    (A1:int,A2:int,A3:int,A4:int,A6:int) p <=>
        !v m x. valuation_lies_over k (v,m) p /\
                x IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) p /\
                (!g. g IN group_carrier
                            (inertia_group(subfield_generated k {},k) I
                               (subring_generated k v) m)
                     ==> ec_map g x = x)
                ==> x = NONE`;;

let frey_conductor_level = new_definition
 `frey_conductor_level (a:int,b:int,c:int,p:num) N <=>
        0 < N /\ squarefree N /\
        !q. prime q /\ q divides N ==> &q divides a * b * c`;;
