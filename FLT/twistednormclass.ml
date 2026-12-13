(* ========================================================================= *)
(* Twisted conjugacy and norm classes of GL_2.                               *)
(*                                                                           *)
(* For a ring l with a map sg (in the users a ring automorphism generating   *)
(* Gal(l/k)): sigma-conjugacy d2 = x^-1 d1 sg(x) in GL_2(l), its classes as  *)
(* sets, the companion matrix of (t,d), the norm representatives c in        *)
(* GL_2(k) of d (the twisted norm d sg(d) ... sg^(n-1)(d), n = [l:k], is     *)
(* conjugate in GL_2(l) to the image of c), a chosen norm representative,    *)
(* the induced map from sigma-classes to conjugacy classes of GL_2(k), and   *)
(* the norm classes.                                                         *)
(*                                                                           *)
(* The classes are sets of matrices; the hypothesis that sg generates the    *)
(* Galois group is not in the definitions (the choice is the same where a    *)
(* representative exists; users keep it); [l:k] is extension_degree (k,l) h; *)
(* the twisted norm is sigma_norm_pow of FLT/lattice_twisted_count.ml        *)
(* (argument order G s n x).                                                 *)
(* ========================================================================= *)

needs "Library/matrix_groups.ml";;
needs "FLT/lattice_twisted_count.ml";;

(* ------------------------------------------------------------------------- *)
(* Sigma-conjugacy in GL_2(l) and its classes.                               *)
(* ------------------------------------------------------------------------- *)

(* The form d2 = g d1 sg(g)^-1 for some g is the same relation (g = x^-1)    *)
(* when sg is a ring homomorphism.                                           *)
let is_sigma_conj = new_definition
 `is_sigma_conj (l:B ring) (sg:B->B) (d1:B^2^2) d2 <=>
    ?x. x IN group_carrier(general_linear_group l) /\
        d2 = ring_matrix_mul l
               (ring_matrix_mul l (group_inv (general_linear_group l) x) d1)
               (ring_matrix_map sg x)`;;

(* The class of d, as a set.                                                 *)
let sigma_conj_class = new_definition
 `sigma_conj_class (l:B ring) (sg:B->B) (d:B^2^2) =
    {d' | d' IN group_carrier(general_linear_group l) /\
          is_sigma_conj l sg d d'}`;;

(* ------------------------------------------------------------------------- *)
(* Norm representatives and norm classes.                                    *)
(* ------------------------------------------------------------------------- *)

(* p^-1 N(d) p = h(c) for some p in GL_2(l), N the twisted norm of length    *)
(* [l:k].                                                                    *)
let is_norm_rep = new_definition
 `is_norm_rep (k:A ring,l:B ring) (h:A->B) (sg:B->B) (c:A^2^2) (d:B^2^2) <=>
    ?p. p IN group_carrier(general_linear_group l) /\
        ring_matrix_mul l
          (ring_matrix_mul l (group_inv (general_linear_group l) p)
             (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
                (extension_degree (k,l) h) d)) p =
        ring_matrix_map h c`;;

(* A chosen norm representative in GL_2(k).                                  *)
let norm_rep = new_definition
 `norm_rep (k:A ring,l:B ring) (h:A->B) (sg:B->B) (d:B^2^2) =
    @c. c IN group_carrier(general_linear_group k) /\
        is_norm_rep (k,l) h sg c d`;;

(* The GL_2(k) conjugacy class of the norm representatives of the elements   *)
(* of a class.                                                               *)
let norm_class_map = new_definition
 `norm_class_map (k:A ring,l:B ring) (h:A->B) (sg:B->B) (cl:(B^2^2)->bool) =
    {c | c IN group_carrier(general_linear_group k) /\
         ?d p. d IN cl /\ p IN group_carrier(general_linear_group k) /\
               c = ring_matrix_mul k
                     (ring_matrix_mul k (group_inv (general_linear_group k) p)
                        (norm_rep (k,l) h sg d)) p}`;;
