(* ========================================================================= *)
(* Smooth right convolutions on adelic GL2:                                  *)
(* K_f-smoothness (right invariance under an open neighbourhood of 1 in      *)
(* the finite adelic subgroup) and level-spherical test functions of a       *)
(* given archimedean type; right convolution with a factorizable test        *)
(* function is K_f-smooth, and right translation by an archimedean row       *)
(* isometry commutes with right convolution by a level-spherical test        *)
(* function.                                                                 *)
(*                                                                           *)
(* Two new definitions; no overloads, no infix or priority changes.          *)
(*                                                                           *)
(* Definitions:                                                              *)
(*   is_kf_smooth                                                            *)
(*   is_level_spherical_of_type                                              *)
(* Theorems:                                                                 *)
(*   IS_KF_SMOOTH_RIGHT_CONV                                                 *)
(*   RIGHT_TRANSLATE_RIGHT_CONV_OF_IS_LEVEL_SPHERICAL_OF_TYPE                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

needs "Multivariate/measure.ml";;
needs "FLT/adelicgl2.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/cuspconstituent.ml";;
needs "FLT/cuspspectral.ml";;
needs "FLT/archtypes.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/archsplitmatch.ml";;
needs "FLT/spectralconv.ml";;
needs "FLT/locconstgroup.ml";;
needs "FLT/adele_haargl2.ml";;

(* ------------------------------------------------------------------------- *)
(* A function on adelic GL2 is K_f-smooth: right invariant under an          *)
(* open neighbourhood of 1 in the finite adelic subgroup.                    *)
(* ------------------------------------------------------------------------- *)

let is_kf_smooth = new_definition
 `is_kf_smooth (k:A ring)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
     ?v. open_in
           (subtopology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (finite_adelic_gl_subgroup k)) v /\
         group_id(general_linear_group(adele_ring k)) IN v /\
         !h x. h IN group_carrier(general_linear_group(adele_ring k)) /\
               x IN v
               ==> f(ring_matrix_mul (adele_ring k) h x) = f h`;;

(* ------------------------------------------------------------------------- *)
(* A test function is spherical of type tys at level U: an archimedean       *)
(* factor of the given type, invariant under conjugation by the row          *)
(* isometries at the infinite places, times the indicator of the finite      *)
(* part of U; zero off GL2.                                                  *)
(* ------------------------------------------------------------------------- *)

let is_level_spherical_of_type = new_definition
 `is_level_spherical_of_type (k:A ring)
     (tys:((A->real)->num)#
          ((A->real)->num->num#(complex^2^2->num->num->complex)))
     (U:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
     ?fa:((A->complex)->complex)^2^2->complex.
       is_arch_test_factor k fa /\ is_arch_factor_bi_finite k tys fa /\
       (!w c x.
          w IN infinite_places k /\ c IN arch_row_isometry0 k w /\
          x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa(ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_mul (infinite_adele_ring k)
                     (arch_inf_gl_incl_at k w c) x)
                  (group_inv (general_linear_group(infinite_adele_ring k))
                     (arch_inf_gl_incl_at k w c))) =
              fa x) /\
       (!g. ~(g IN group_carrier(general_linear_group(adele_ring k)))
            ==> f g = Cx(&0)) /\
       !g. g IN group_carrier(general_linear_group(adele_ring k))
           ==> f g = fa(lambda i j. FST(g$i$j)) *
                     (if ((lambda i j. SND(g$i$j))
                          :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                         IN IMAGE (\u. (lambda i j. SND(u$i$j))
                          :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                                  U
                      then Cx(&1) else Cx(&0))`;;

(* ------------------------------------------------------------------------- *)
(* The archimedean and finite parts of adelic GL2 matrices are group         *)
(* homomorphisms to GL2 of the infinite and finite adele rings.              *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_GL_ADELE_PARTS = prove
 (`!k:A ring.
     group_homomorphism
      (general_linear_group(adele_ring k)
        :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group,
       general_linear_group(infinite_adele_ring k)) (ring_matrix_map FST) /\
     group_homomorphism
      (general_linear_group(adele_ring k)
        :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group,
       general_linear_group(finite_adele_ring(ring_of_integers k)))
      (ring_matrix_map SND)`,
  GEN_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
  REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND]);;
