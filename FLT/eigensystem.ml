(* ========================================================================= *)
(* Hecke eigensystems of number fields in triple form: eigensystems, twists, *)
(* agreement away from a finite set, constancy on the                        *)
(* fibres of an extension and the formal base change. Definitions only.      *)
(* ========================================================================= *)

needs "FLT/automorphic.ml";;
needs "ANT/prime_split.ml";;

(* ------------------------------------------------------------------------- *)
(* Hecke eigensystems of a number field k with values in a ring r, in triple *)
(* form (N,a,b): N a nonzero ideal of O_k (the level), a P and b P in r for  *)
(* every nonzero prime P of O_k.                                             *)
(* ------------------------------------------------------------------------- *)

let hecke_eigensystem = new_definition
 `hecke_eigensystem (k:A ring) (r:R ring)
                    (N:A->bool,a:(A->bool)->R,b:(A->bool)->R) <=>
        ring_ideal (ring_of_integers k) N /\ ~(N = {ring_0 k}) /\
        !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
            ==> a P IN ring_carrier r /\ b P IN ring_carrier r`;;

(* ------------------------------------------------------------------------- *)
(* Two eigensystems agree away from a finite set of primes.                  *)
(* ------------------------------------------------------------------------- *)

let agrees_away_from_finite = new_definition
 `agrees_away_from_finite (k:A ring)
        (N:A->bool,a:(A->bool)->R,b:(A->bool)->R)
        (N':A->bool,a':(A->bool)->R,b':(A->bool)->R) <=>
        ?s. FINITE s /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                ~(P IN s)
                ==> a P = a' P /\ b P = b' P`;;

(* ------------------------------------------------------------------------- *)
(* The formal base change of an eigensystem from k to l: at a prime P of     *)
(* O_l with residue degree f over the prime p below it, a -> satake_pow      *)
(* (f-th Satake power sum of a p, b p; satake_pow of FLT/automorphic.ml)     *)
(* and b -> (b p)^f.                                                         *)
(* ------------------------------------------------------------------------- *)

let formal_base_change = new_definition
 `formal_base_change (k:A ring,l:B ring) (h:A->B) (r:R ring)
        (N:A->bool,a:(A->bool)->R,b:(A->bool)->R) =
        ring_carrier(ring_of_integers l),
        (\P. satake_pow r
               (residue_degree (ring_of_integers k,ring_of_integers l) h P)
               (a {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P})
               (b {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P})),
        (\P. ring_pow r
               (b {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P})
               (residue_degree (ring_of_integers k,ring_of_integers l) h P))`;;
