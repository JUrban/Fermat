(* ========================================================================= *)
(* Adelic L2(xi) functions on GL2 over the adeles of a number field k:       *)
(* functions f on GL2(A_k) that are left invariant under GL2(k) and          *)
(* transform by a character xi under the central scalars of a set z of       *)
(* ideles; such an f that vanishes on a set covering GL2(A_k) modulo the     *)
(* centre vanishes everywhere, and for z all the ideles a continuous         *)
(* nonzero such f makes xi a Hecke character                                 *)
(* (1 on the principal ideles, continuous for the idele topology).           *)
(*                                                                           *)
(* Declarations:                                                             *)
(*   is_ls_xi_function                                                       *)
(*   IS_LS_XI_FUNCTION_EQ_ZERO_COVERS_MOD_CENTRE                             *)
(*   IS_LS_XI_FUNCTION_HECKE_CHARACTER                                       *)
(* ========================================================================= *)
(* Pruned for this repository: none of the 2 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Multivariate/complexes.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/adele_gltopology.ml";;
needs "FLT/siegelsets.ml";;
needs "FLT/heckechar.ml";;

(* ------------------------------------------------------------------------- *)
(* The L2(xi) condition: f is invariant under left translation by the        *)
(* global points GL2(k) and f(scalar x * g) = xi x * f g for the ideles x    *)
(* in z.                                                                     *)
(* ------------------------------------------------------------------------- *)

let is_ls_xi_function = new_definition
 `is_ls_xi_function (k:A ring)
    (z:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)
       ->bool)
    (xi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)
        ->complex)
    (f:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex) <=>
        (!(q:A^2^2) (g:((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)).
           q IN group_carrier(general_linear_group k) /\
           g IN group_carrier(general_linear_group(adele_ring k))
           ==> f(ring_matrix_mul (adele_ring k)
                    (ring_matrix_map (adele_map k) q) g) = f g) /\
        (!x (g:((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)).
           x IN z /\ g IN group_carrier(general_linear_group(adele_ring k))
           ==> f(ring_matrix_mul (adele_ring k)
                    (ring_matrix_scalar (adele_ring k) x) g) = xi x * f g)`;;
