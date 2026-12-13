(* ========================================================================= *)
(* Shapiro's lemma for the representation of GL2(F_q) induced from the       *)
(* stabilizer of a line, restricted to Gamma_1(N) through the reduction mod  *)
(* q: the projective line P^1(F_q) as the set of lines of F_q^2 (lines as    *)
(* sets of vectors in int^2 with entries in Z/q), the diagonal element       *)
(* diag(u,1) and the action g . f = (L |-> f(g^-1 L)) of GL2(F_q) on the     *)
(* k-valued functions on P^1(F_q); for N nonzero, q a prime not dividing N   *)
(* and k a field, H^1(Gamma_1(N), k[P^1(F_q)]) is isomorphic to the module   *)
(* of homomorphisms from Gamma_H(Nq) to k (the stabilizer of the line of the *)
(* first basis vector), the class of a cocycle f going to g |-> f g x0.      *)
(* The file needs FLT/cohcarrier.ml and FLT/cohindex.ml and                  *)
(* FLT/cohheckeh1.ml.                                                        *)
(* ========================================================================= *)
(* Pruned for this repository: the one theorem of this file is not kept;     *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "FLT/cohcarrier.ml";;
needs "FLT/cohlower.ml";;
needs "FLT/cohcarrier_base.ml";;
needs "FLT/cohheckeh1.ml";;

(* ------------------------------------------------------------------------- *)
(* The projective line over F_q, the diagonal element and the induced        *)
(* action.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The projective line P^1(F_q): the lines of F_q^2, each line the set of    *)
(* the multiples c v (c in Z/q) of a nonzero vector v with entries in Z/q.   *)
let cuspidal_projline = new_definition
 `cuspidal_projline q =
        IMAGE (\v:int^2. IMAGE (\c. (lambda i. ring_mul (integer_mod_ring q) c
                                                         (v$i)):int^2)
                               (ring_carrier(integer_mod_ring q)))
              {v:int^2 | (!i. 1 <= i /\ i <= 2
                              ==> v$i IN ring_carrier(integer_mod_ring q)) /\
                         ~(v = lambda i. ring_0(integer_mod_ring q))}`;;

(* The diagonal element diag(u,1) of GL2(F_q) for u a unit of Z/q.           *)
let cuspidal_diag_elem = new_definition
 `cuspidal_diag_elem q (u:int) =
        ring_mat2 u (ring_0(integer_mod_ring q)) (ring_0(integer_mod_ring q))
                  (ring_1(integer_mod_ring q))`;;

(* The action of a matrix g of GL2(F_q) on the k-valued functions on         *)
(* P^1(F_q): (g . f)(L) = f(g^-1 L), restricted to P^1(F_q).                 *)
let cuspidal_ind = new_definition
 `cuspidal_ind q (k:A ring) (g:int^2^2) (f:(int^2->bool)->A) =
        RESTRICTION (cuspidal_projline q)
         (\L. f (IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                         (ring_matrix_inv (integer_mod_ring q) g)) L))`;;

