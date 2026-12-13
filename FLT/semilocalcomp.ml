(* ========================================================================= *)
(* The semi-local vocabulary of the twisted orbital integrals.               *)
(*                                                                           *)
(* For number fields k, l with a ring homomorphism h from k to l and a       *)
(* nonzero prime p of the integers of k, the tensor product of l with the    *)
(* completion K_p over k is rendered as the fibre ring completion_fibre      *)
(* (k,l) h p of FLT/adele_basechange.ml, the product of the completions of   *)
(* l at the primes P above p (prime_fibre (k,l) h p of                       *)
(* FLT/semilocal_ideles.ml), with the product of the adic completion         *)
(* topologies. On it: the restriction of finite adeles, its integers and     *)
(* GL_2 integral units, test functions, the normalized Haar measure, the     *)
(* diagonal embedding of GL_2(K_p), the action of a k-automorphism sg of l   *)
(* by the finite adelic transport, norm conjugators and the local twisted    *)
(* orbital integral, and the semi-local factorization of a test function on  *)
(* GL_2(A_l).                                                                *)
(*                                                                           *)
(* The homeomorphism of the tensor product with the product of the           *)
(* completions is the identity in this form, as is the identification of l   *)
(* tensor the infinite adeles of k with the infinite adeles of l             *)
(* (are_matching_arch states the l side on the infinite adeles of l). Norm   *)
(* conjugators are stated for any ring map j from rk to rl with a ring map s *)
(* of rl and the string length n (the degree of l over k). Complex values    *)
(* are real^2.                                                               *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/complexes.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/semilocal_ideles.ml";;
needs "FLT/lattice_twisted_count.ml";;
needs "FLT/twistedorbital.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/archtypes.ml";;

(* ------------------------------------------------------------------------- *)
(* Integral matrices and integral units of GL_2.                             *)
(* ------------------------------------------------------------------------- *)

(* The 2x2 matrices with all entries in u.                                   *)
let integral_matrix_set = new_definition
 `integral_matrix_set (u:A->bool) =
    {m:A^2^2 | !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> m$i$j IN u}`;;

(* The elements g of GL_2(r) with g and its inverse integral over u.         *)
let integral_units_set = new_definition
 `integral_units_set (r:A ring) (u:A->bool) =
    {g:A^2^2 | g IN group_carrier(general_linear_group r) /\
               g IN integral_matrix_set u /\
               group_inv (general_linear_group r) g IN integral_matrix_set u}`;;

(* ------------------------------------------------------------------------- *)
(* The semi-local ring at p and its GL_2.                                    *)
(* ------------------------------------------------------------------------- *)

(* A finite adele of l restricted to the primes above p.                     *)
let semilocal_eval = new_definition
 `semilocal_eval (k:A ring,l:B ring) (h:A->B) (p:A->bool)
     (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) =
    RESTRICTION (prime_fibre (k,l) h p) x`;;

(* semilocal_eval entrywise on 2x2 matrices.                                 *)
let semilocal_component = new_definition
 `semilocal_component (k:A ring,l:B ring) (h:A->B) (p:A->bool)
     (g:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) =
    ring_matrix_map (semilocal_eval (k,l) h p) g`;;

(* The product of the integers of the completions at the primes above p.     *)
let semilocal_integers = new_definition
 `semilocal_integers (k:A ring,l:B ring) (h:A->B) (p:A->bool) =
    cartesian_product (prime_fibre (k,l) h p)
     (\P. ring_carrier
           (subring_generated
             (fraction_ring (adic_completion_ring (ring_of_integers l) P))
             (IMAGE (ring_fractionate
                      (adic_completion_ring (ring_of_integers l) P)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers l) P) a})
                    (ring_carrier
                      (adic_completion_ring (ring_of_integers l) P)))))`;;

(* Locally constant with compact support on GL_2 of the fibre ring.          *)
let is_semilocal_test_fn = new_definition
 `is_semilocal_test_fn (k:A ring,l:B ring) (h:A->B) (p:A->bool)
    (ph:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex) <=>
    let top = (general_linear_topology (completion_fibre (k,l) h p)
                (product_topology (prime_fibre (k,l) h p)
                  (\P. adic_completion_field_topology (ring_of_integers l) P))
               :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)
                topology) in
    (!g. g IN topspace top
         ==> ?v. open_in top v /\ g IN v /\ !g'. g' IN v ==> ph g' = ph g) /\
    (?c. compact_in top c /\
         !g. g IN topspace top /\ ~(g IN c) ==> ph g = Cx(&0))`;;

(* The integral units of GL_2 over the semi-local integers.                  *)
let semilocal_integral_set = new_definition
 `semilocal_integral_set (k:A ring,l:B ring) (h:A->B) (p:A->bool) =
    (integral_units_set (completion_fibre (k,l) h p)
      (semilocal_integers (k,l) h p)
     :(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)->bool)`;;

(* A Haar measure by choice, normalized to 1 on semilocal_integral_set.      *)
let semilocal_haar = new_definition
 `semilocal_haar (k:A ring,l:B ring) (h:A->B) (p:A->bool) =
    @m:(((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)measure_space.
      haar_measure (general_linear_group (completion_fibre (k,l) h p))
        (general_linear_topology (completion_fibre (k,l) h p)
          (product_topology (prime_fibre (k,l) h p)
            (\P. adic_completion_field_topology (ring_of_integers l) P))) m /\
      measure_finite m (semilocal_integral_set (k,l) h p) /\
      measure_value m (semilocal_integral_set (k,l) h p) = &1`;;

(* ------------------------------------------------------------------------- *)
(* The twist by sg and norm conjugators.                                     *)
(* ------------------------------------------------------------------------- *)

(* At the completion K_p: the finite adelic transport by sg restricted to    *)
(* the primes above p.                                                       *)
let sigma_tensor = new_definition
 `sigma_tensor (k:A ring,l:B ring) (h:A->B) (p:A->bool) (sg:B->B)
     (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) =
    RESTRICTION (prime_fibre (k,l) h p)
      (finite_adele_transport (ring_of_integers l,ring_of_integers l) sg x)`;;

let sigma_gl = new_definition
 `sigma_gl (k:A ring,l:B ring) (h:A->B) (p:A->bool) (sg:B->B)
     (g:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) =
    ring_matrix_map (sigma_tensor (k,l) h p sg) g`;;

(* y conjugates the norm string of d, sigma_norm_pow of                      *)
(* FLT/lattice_twisted_count.ml, to the image of c.                          *)
let is_norm_conjugator = new_definition
 `is_norm_conjugator (rk:A ring,rl:B ring) (j:A->B) (s:B->B) n (c:A^2^2)
     (d:B^2^2) (y:B^2^2) <=>
    y IN group_carrier(general_linear_group rl) /\
    ring_matrix_mul rl
      (ring_matrix_mul rl (group_inv (general_linear_group rl) y)
        (sigma_norm_pow (general_linear_group rl) (ring_matrix_map s) n d)) y =
    ring_matrix_map j c`;;

let is_norm_of = new_definition
 `is_norm_of (rk:A ring,rl:B ring) (j:A->B) (s:B->B) n (c:A^2^2)
     (d:B^2^2) <=>
    ?y. is_norm_conjugator (rk,rl) j s n c d y`;;

(* ------------------------------------------------------------------------- *)
(* The semi-local factorization above a finite set s of primes of k.         *)
(* ------------------------------------------------------------------------- *)

(* An archimedean and a finite test factor, semi-local test functions at the *)
(* p in s, the finite factor a product over s on the elements integral       *)
(* outside s and zero elsewhere; the archimedean and finite parts of g are   *)
(* its entrywise FST and SND.                                                *)
let is_semilocal_factorization = new_definition
 `is_semilocal_factorization (k:A ring,l:B ring) (h:A->B) (s:(A->bool)->bool)
     (ph:(((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)
     (pa:((B->complex)->complex)^2^2->complex)
     (pf:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex)
     (ps:(A->bool)->
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex) <=>
    is_arch_test_factor l pa /\ is_fin_test_factor l pf /\
    (!p. p IN s ==> is_semilocal_test_fn (k,l) h p (ps p)) /\
    (!g. g IN group_carrier
               (general_linear_group(finite_adele_ring(ring_of_integers l))) /\
         (!p. prime_ideal (ring_of_integers k) p /\
              ~(p = {ring_0(ring_of_integers k)}) /\ ~(p IN s)
              ==> semilocal_component (k,l) h p g IN
                  semilocal_integral_set (k,l) h p)
         ==> pf g = cproduct s (\p. ps p (semilocal_component (k,l) h p g))) /\
    (!g. g IN group_carrier
               (general_linear_group(finite_adele_ring(ring_of_integers l))) /\
         (?p. prime_ideal (ring_of_integers k) p /\
              ~(p = {ring_0(ring_of_integers k)}) /\ ~(p IN s) /\
              ~(semilocal_component (k,l) h p g IN
                semilocal_integral_set (k,l) h p))
         ==> pf g = Cx(&0)) /\
    (!g. g IN group_carrier(general_linear_group(adele_ring l))
         ==> ph g = pa(lambda i j. FST(g$i$j)) * pf(lambda i j. SND(g$i$j)))`;;
