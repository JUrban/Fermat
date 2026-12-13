(* ========================================================================= *)
(* The adelic kernel of GL_2 and its conjugacy-type parts.                   *)
(*                                                                           *)
(* The four conjugacy types of a 2 x 2 matrix over a ring k (central,        *)
(* unipotent, hyperbolic, elliptic), stated with the coefficients tr and det *)
(* of the characteristic polynomial X^2 - tr X + det, and their bridges to   *)
(* the cells of FLT/gl2conjcells.ml; the adelic kernel K_f(x,y) = sum over   *)
(* q in GL_2(k) of f(x^-1 q y) and its four parts over the cells; the local  *)
(* finiteness property of the kernel; and the twisted kernel K_f(x, sa(y))   *)
(* with its two lemmas.                                                      *)
(*                                                                           *)
(* Test functions take complex values; the sum is a vsum over the finite     *)
(* support of the summand, and 0 when the support is infinite; GL_2(k) acts  *)
(* on GL_2(A_k) through ring_matrix_map (adele_map k).                       *)
(* ========================================================================= *)
(* Pruned for this repository: none of the 6 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "Multivariate/measure.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/complexes.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/gltopology.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/gl2conjcells.ml";;

(* ------------------------------------------------------------------------- *)
(* The adelic kernel: the sum of f(x^-1 q y) over q in GL_2(k), and its      *)
(* parts over the four cells.                                                *)
(* ------------------------------------------------------------------------- *)

(* The kernel summed over the elements of a set s of matrices (a helper of   *)
(* the five kernels below): vsum over the finite support, else 0.            *)
let adelic_kernel_on = new_definition
 `adelic_kernel_on (k:A ring) (s:(A^2^2)->bool)
     (f:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex)
     x y =
    let t = \c. f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_mul (adele_ring k)
                      (group_inv (general_linear_group(adele_ring k)) x)
                      (ring_matrix_map (adele_map k) c)) y) in
    let u = {c | c IN s /\ c IN group_carrier(general_linear_group k) /\
                 ~(t c = Cx(&0))} in
    if FINITE u then vsum u t else Cx(&0)`;;

let adelic_kernel = new_definition
 `adelic_kernel (k:A ring) f x y =
    adelic_kernel_on k (group_carrier(general_linear_group k)) f x y`;;

let adelic_kernel_central_part = new_definition
 `adelic_kernel_central_part (k:A ring) f x y =
    adelic_kernel_on k (gl2_central_cell k) f x y`;;

let adelic_kernel_unipotent_part = new_definition
 `adelic_kernel_unipotent_part (k:A ring) f x y =
    adelic_kernel_on k (gl2_unipotent_cell k) f x y`;;

let adelic_kernel_hyperbolic_part = new_definition
 `adelic_kernel_hyperbolic_part (k:A ring) f x y =
    adelic_kernel_on k (gl2_hyperbolic_cell k) f x y`;;

let adelic_kernel_elliptic_part = new_definition
 `adelic_kernel_elliptic_part (k:A ring) f x y =
    adelic_kernel_on k (gl2_elliptic_cell k) f x y`;;
