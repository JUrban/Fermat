(* ========================================================================= *)
(* Langlands-Tunnell: the definition that only the annihilator and the       *)
(* regular functions need. One constant, no theorem. The definitions are in  *)
(* FLT/cbd_defs.ml (needed below), which also holds the pieces of the        *)
(* companion written out (cbd_hecke_power_sum, cbd_arch_wave, cbd_comp_wave, *)
(* cbd_comp_list, cbd_comp_card, cbd_comp_fin, cbd_comp_arch,                *)
(* cbd_comp_scalar).                                                         *)
(*                                                                           *)
(* cbd_horocycle k f x y     the horocycle kernel of a function f on GL2 of  *)
(*                           the adeles of k: the integral of                *)
(*                           f(x^-1 [[1,t],[0,1]] y) over the adeles t, for  *)
(*                           the Haar measure of the adeles chosen by @ (the *)
(*                           integral in the definition of                   *)
(*                           cbd_annihilated_by, word for word).             *)
(*                                                                           *)
(* With it cbd_annihilated_by k a f reads: a is a nonzero element of k and   *)
(* cbd_horocycle k f x y = B x (diag(a,1) y) - B x y for a kernel B that is  *)
(* left invariant under the unipotent group in y, continuous and of compact  *)
(* support modulo it. For a test function f the kernel is left invariant     *)
(* under the unipotent group in both variables; convolution on the right     *)
(* with a function of one place acts on it by left translations by diagonal  *)
(* elements of that place.                                                   *)
(*                                                                           *)
(* The file sets its own numeral priorities after the needs line and         *)
(* restores the interface at the end; type_invention_error is switched off   *)
(* before the needs line and put back.                                       *)
(* ========================================================================= *)

let cbd_ann_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := cbd_ann_defs_saved_tie;;

let cbd_ann_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The horocycle kernel.                                                     *)
(* ------------------------------------------------------------------------- *)

let cbd_horocycle = new_definition
 `cbd_horocycle (k:A ring)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
     (x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
     (y:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
    measure_integral
      (@m. haar_measure (ring_additive_group(adele_ring k))
             (adele_topology k) m)
      (\t. f(ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k)
                 (group_inv (general_linear_group(adele_ring k)) x)
                 (ring_mat2 (ring_1(adele_ring k)) t
                    (ring_0(adele_ring k))
                    (ring_1(adele_ring k))))
              y))`;;

the_interface := cbd_ann_defs_saved_interface;;
