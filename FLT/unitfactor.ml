(* ========================================================================= *)
(* Local test functions, unit factorizations and matching.                   *)
(*                                                                           *)
(* For a number field k and a nonzero prime p of its integers, K_p is the    *)
(* fraction ring of the adic completion with adic_completion_field_topology. *)
(* On GL_2(K_p): local test functions, the integral units, the Haar measure  *)
(* normalized on them, section functions and orbital integrals. On GL_2 of   *)
(* the adeles: the p-component, the finite units, bi-invariance, unit        *)
(* factorizations above a finite set s of primes, integral levels. Over an   *)
(* extension l of k with a k-automorphism sg of l, using the semi-local      *)
(* vocabulary of FLT/semilocalcomp.ml: local matching, unit factorizability  *)
(* above s and global matching.                                              *)
(*                                                                           *)
(* The centralizer subgroup of an element c of GL_2(K_p) is                  *)
(* group_centralizer of are_matching_on; the integral finite GL_2 of an      *)
(* integral level is finite_level_zero at the unit ideal; subgroups are      *)
(* their carrier sets; complex values are real^2.                            *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/complexes.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/semilocalcomp.ml";;

(* ------------------------------------------------------------------------- *)
(* Local test functions, integral units, Haar measure and orbital integrals  *)
(* on GL_2(K_p).                                                             *)
(* ------------------------------------------------------------------------- *)

(* Locally constant with compact support on GL_2(K_p).                       *)
let is_local_test_fn = new_definition
 `is_local_test_fn (k:A ring) (p:A->bool)
    (fv:((num->A->bool)#(num->A->bool)->bool)^2^2->complex) <=>
    let tg = (general_linear_topology
                (fraction_ring(adic_completion_ring (ring_of_integers k) p))
                (adic_completion_field_topology (ring_of_integers k) p)
               :(((num->A->bool)#(num->A->bool)->bool)^2^2)topology) in
    (!g. g IN topspace tg
         ==> ?v. open_in tg v /\ g IN v /\ !g'. g' IN v ==> fv g' = fv g) /\
    (?c. compact_in tg c /\
         !g. g IN topspace tg /\ ~(g IN c) ==> fv g = Cx(&0))`;;

(* The p-component of the finite part of an adelic matrix.                   *)
let local_at = new_definition
 `local_at (k:A ring) (p:A->bool)
     (g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
    (lambda i j. SND(g$i$j) p):((num->A->bool)#(num->A->bool)->bool)^2^2`;;

(* The integral units of GL_2(K_p).                                          *)
let local_integral_set = new_definition
 `local_integral_set (k:A ring) (p:A->bool) =
    (integral_units_set
      (fraction_ring(adic_completion_ring (ring_of_integers k) p))
      (ring_carrier
        (subring_generated
          (fraction_ring (adic_completion_ring (ring_of_integers k) p))
          (IMAGE (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) p)
                   {a | ring_regular
                         (adic_completion_ring (ring_of_integers k) p) a})
                 (ring_carrier
                   (adic_completion_ring (ring_of_integers k) p)))))
     :(((num->A->bool)#(num->A->bool)->bool)^2^2)->bool)`;;

(* A Haar measure by choice, normalized to 1 on local_integral_set.          *)
let local_haar = new_definition
 `local_haar (k:A ring) (p:A->bool) =
    @m:(((num->A->bool)#(num->A->bool)->bool)^2^2)measure_space.
      haar_measure
        (general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
        (general_linear_topology
          (fraction_ring(adic_completion_ring (ring_of_integers k) p))
          (adic_completion_field_topology (ring_of_integers k) p)) m /\
      measure_finite m (local_integral_set k p) /\
      measure_value m (local_integral_set k p) = &1`;;

(* Left and right invariance under the elements of u.                        *)
let is_bi_invariant_under = new_definition
 `is_bi_invariant_under (k:A ring)
     (u:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    !x g. x IN u /\ g IN group_carrier(general_linear_group(adele_ring k))
          ==> f(group_mul (general_linear_group(adele_ring k)) x g) = f g /\
              f(group_mul (general_linear_group(adele_ring k)) g x) = f g`;;

(* An archimedean and a finite test factor, local test functions at the p in *)
(* s, the finite factor a product over s on the elements integral outside s  *)
(* and zero elsewhere.                                                       *)
let is_unit_factorization = new_definition
 `is_unit_factorization (k:A ring) (s:(A->bool)->bool)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
     (fa:((A->complex)->complex)^2^2->complex)
     (ff:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex)
     (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) <=>
    is_arch_test_factor k fa /\ is_fin_test_factor k ff /\
    (!p. p IN s ==> is_local_test_fn k p (fs p)) /\
    (!g. g IN group_carrier
               (general_linear_group(finite_adele_ring(ring_of_integers k))) /\
         (!p. prime_ideal (ring_of_integers k) p /\
              ~(p = {ring_0(ring_of_integers k)}) /\ ~(p IN s)
              ==> (lambda i j. (g$i$j) p) IN local_integral_set k p)
         ==> ff g = cproduct s (\p. fs p (lambda i j. (g$i$j) p))) /\
    (!g. g IN group_carrier
               (general_linear_group(finite_adele_ring(ring_of_integers k))) /\
         (?p. prime_ideal (ring_of_integers k) p /\
              ~(p = {ring_0(ring_of_integers k)}) /\ ~(p IN s) /\
              ~((lambda i j. (g$i$j) p) IN local_integral_set k p))
         ==> ff g = Cx(&0)) /\
    (!g. g IN group_carrier(general_linear_group(adele_ring k))
         ==> f g = fa(lambda i j. FST(g$i$j)) * ff(lambda i j. SND(g$i$j)))`;;

let is_integral_level = new_definition
 `is_integral_level (k:A ring)
     (u:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool) <=>
    !x. x IN u
        ==> (lambda i j. FST(x$i$j)):((A->complex)->complex)^2^2 =
            group_id(general_linear_group(infinite_adele_ring k)) /\
            (lambda i j. SND(x$i$j)):
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2 IN
            finite_level_zero (ring_of_integers k)
              (ring_carrier(ring_of_integers k))`;;

(* ------------------------------------------------------------------------- *)
(* Local and global matching over an extension.                              *)
(* ------------------------------------------------------------------------- *)

(* are_matching_on of FLT/archadelic.ml at K_p and the fibre ring, with      *)
(* semilocal_haar and local_haar.                                            *)
let are_matching_local = new_definition
 `are_matching_local (k:A ring,l:B ring) (h:A->B) (p:A->bool) (sg:B->B)
     (ph:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex)
     (fv:((num->A->bool)#(num->A->bool)->bool)^2^2->complex) <=>
    are_matching_on
      (fraction_ring(adic_completion_ring (ring_of_integers k) p))
      (adic_completion_field_topology (ring_of_integers k) p)
      (completion_fibre (k,l) h p)
      (product_topology (prime_fibre (k,l) h p)
        (\P. adic_completion_field_topology (ring_of_integers l) P))
      (completion_fibre_hom (k,l) h p) (sigma_tensor (k,l) h p sg)
      (extension_degree(k,l) h) (semilocal_haar (k,l) h p) (local_haar k p)
      ph fv`;;

(* Factorizations of both sides matching at the archimedean places and at    *)
(* each p in s.                                                              *)
let are_matching_at = new_definition
 `are_matching_at (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (s:(A->bool)->bool) ph f <=>
    ?pa pf ps fa ff fs.
      is_semilocal_factorization (k,l) h s ph pa pf ps /\
      is_unit_factorization k s f fa ff fs /\
      are_matching_arch (k,l) h sg pa fa /\
      !p. p IN s ==> are_matching_local (k,l) h p sg (ps p) (fs p)`;;
