(* ========================================================================= *)
(* Cuspidal spectrum carrier on adelic GL2: slabs of adelic GL2 by the       *)
(* idele norm of the determinant, slab fundamental domains, idele            *)
(* characters of a given modulus, the weighted measure and its L2 carrier,   *)
(* the automorphic, continuous and cuspidal members, the cuspidal            *)
(* subcarrier and lifts of operators to the carrier.                         *)
(* A lift of right convolution by a factorizable test function that is a     *)
(* bounded linear operator on the carrier maps the cuspidal subcarrier       *)
(* into itself.                                                              *)
(*                                                                           *)
(* Eleven new definitions; no overloads, no infix or priority changes.       *)
(*                                                                           *)
(* Definitions:                                                              *)
(*   det_norm_slab                                                           *)
(*   is_slab_fundamental_domain                                              *)
(*   has_modulus                                                             *)
(*   spectrum_weight                                                         *)
(*   weighted_measure                                                        *)
(*   spectrum_carrier                                                        *)
(*   member_submodule                                                        *)
(*   cont_member_submodule                                                   *)
(*   cusp_member_submodule                                                   *)
(*   cusp_subcarrier                                                         *)
(*   is_lift                                                                 *)
(* Theorem:                                                                  *)
(*   APPLY_MEM_CUSP_SUBCARRIER_OF_IS_LIFT_RIGHT_CONV                         *)
(* ========================================================================= *)
(* Pruned for this repository: the one theorem of this file is not kept;     *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "Multivariate/measure.ml";;
needs "FLT/spectralcore.ml";;
needs "FLT/spectralsmooth.ml";;
needs "FLT/adelic_height_compact.ml";;

(* ------------------------------------------------------------------------- *)
(* The slab of adelic GL2 matrices whose determinant has idele norm          *)
(* between alpha and beta.                                                   *)
(* ------------------------------------------------------------------------- *)

let det_norm_slab = new_definition
 `det_norm_slab (k:A ring) (alpha:real) (beta:real) =
        {g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
         g IN group_carrier(general_linear_group(adele_ring k)) /\
             alpha <= idele_norm k (ring_matrix_det (adele_ring k) g) /\
             idele_norm k (ring_matrix_det (adele_ring k) g) <= beta}`;;

(* ------------------------------------------------------------------------- *)
(* A slab fundamental domain: 0 < alpha < beta and s is a fundamental        *)
(* domain inside the slab for left multiplication by GL2(k), for the         *)
(* Haar measure of adelic GL2 restricted to the slab.                        *)
(* ------------------------------------------------------------------------- *)

let is_slab_fundamental_domain = new_definition
 `is_slab_fundamental_domain (k:A ring) (alpha:real) (beta:real)
     (s:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool) <=>
        &0 < alpha /\ alpha < beta /\
        s SUBSET det_norm_slab k alpha beta /\
        fundamental_domain
          (IMAGE (ring_matrix_map (adele_map k))
                 (group_carrier(general_linear_group k:(A^2^2)group)))
          (\a g. ring_matrix_mul (adele_ring k) a g)
          (restrict_measure
            (@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k)
                                            (adele_topology k)) m)
            (det_norm_slab k alpha beta))
          s`;;

(* ------------------------------------------------------------------------- *)
(* An idele character has modulus sg: norm(xi z) = |z|^sg on the ideles.     *)
(* ------------------------------------------------------------------------- *)

let has_modulus = new_definition
 `has_modulus (k:A ring)
     (xi:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex)
     (sg:real) <=>
        !z. ring_unit (adele_ring k) z
            ==> norm(xi z) = idele_norm k z rpow sg`;;

(* ------------------------------------------------------------------------- *)
(* The weight |det x|^(-sg) on adelic GL2.                                   *)
(* ------------------------------------------------------------------------- *)

let spectrum_weight = new_definition
 `spectrum_weight (k:A ring) (sg:real)
     (x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
        idele_norm k (ring_matrix_det (adele_ring k) x) rpow (--sg)`;;

(* ------------------------------------------------------------------------- *)
(* The weighted measure: Haar measure restricted to s with density the       *)
(* weight.                                                                   *)
(* ------------------------------------------------------------------------- *)

let weighted_measure = new_definition
 `weighted_measure (k:A ring)
     (s:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)
     (sg:real) =
        density_measure
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                  (general_linear_topology (adele_ring k)
                                           (adele_topology k)) m)
           s)
         (spectrum_weight k sg)`;;

(* ------------------------------------------------------------------------- *)
(* The members: automorphic functions on s with central character xi.        *)
(* ------------------------------------------------------------------------- *)

let member_submodule = new_definition
 `member_submodule (k:A ring)
     (s:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)
     (xi:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex) =
        {f | automorphic_function k
               (@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               s {x | ring_unit (adele_ring k) x} xi f}`;;

(* ------------------------------------------------------------------------- *)
(* The continuous members.                                                   *)
(* ------------------------------------------------------------------------- *)

let cont_member_submodule = new_definition
 `cont_member_submodule (k:A ring)
     (s:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)
     (xi:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex) =
        {f | f IN member_submodule k s xi /\
             continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               (euclidean:(complex)topology)) f}`;;

(* ------------------------------------------------------------------------- *)
(* The cuspidal members: cusp forms (constant terms for the normalized       *)
(* Haar measure on the adelic box) that are K_f-smooth and continuous.       *)
(* ------------------------------------------------------------------------- *)

let cusp_member_submodule = new_definition
 `cusp_member_submodule (k:A ring)
     (s:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)
     (xi:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->complex) =
        {f | adelic_cusp_form k
               (@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               s {x | ring_unit (adele_ring k) x} xi
               (measure_scale
                 (inv(measure_value
                       (@h. haar_measure (ring_additive_group(adele_ring k))
                              (adele_topology k) h)
                       (adelic_box k
                         (@w. free_basis (integer_ring,ring_of_integers k)
                                (ring_of_int k)
                                (extension_degree
                                  (subfield_generated k {},k) I)
                                w))))
                 (restrict_measure
                   (@h. haar_measure (ring_additive_group(adele_ring k))
                          (adele_topology k) h)
                   (adelic_box k
                     (@w. free_basis (integer_ring,ring_of_integers k)
                            (ring_of_int k)
                            (extension_degree
                              (subfield_generated k {},k) I)
                            w))))
               f /\
             is_kf_smooth k f /\
             continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               (euclidean:(complex)topology)) f}`;;
