(* ========================================================================= *)
(* The classical modular polynomials Phi_2 and Phi_3 over Z. Z[X][Y] is      *)
(* poly_ring (poly_ring integer_ring (:1)) (:1): the inner variable X is     *)
(* poly_var integer_ring one, the outer variable Y is poly_var (poly_ring    *)
(* integer_ring (:1)) one, and the constants of the outer ring are           *)
(* poly_const (poly_ring integer_ring (:1)); numerals are ring_of_int.       *)
(* Definitions: phi_two_c2, phi_two_c1, phi_two_c0 and phi_two,              *)
(* phi_three_c3, phi_three_c2, phi_three_c1, phi_three_c0 and phi_three.     *)
(* Statements: PHI_TWO_EQ_MUL_ADD_POW_TWELVE and                             *)
(* PHI_THREE_EQ_MUL_ADD_POW_SIX: Phi_2 = A * B + 2^12 * D and Phi_3 = A * B  *)
(* + 3^6 * D in Z[X][Y] with A = X^2 + 2608 X + 768 - Y, B = X - Y^2 + 1488  *)
(* Y + 3328 for Phi_2 and A = X^3 + 684 X^2 + 513 X + 27 - Y, B = X - Y^3 +  *)
(* 45 Y^2 + 216 Y + 702 for Phi_3, proved by pushing poly_const through the  *)
(* coefficients and RING_RULE. The file needs only Library/ringtheory.ml.    *)
(* ========================================================================= *)
(* Pruned for this repository: none of the 2 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

needs "Library/ringtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* Phi_2.                                                                    *)
(* ------------------------------------------------------------------------- *)

let PHI_TWO_C2 = new_definition
 `phi_two_c2 =
    let r = poly_ring integer_ring (:1) and x = poly_var integer_ring one in
    ring_sub r (ring_add r (ring_neg r (ring_pow r x 2)) (ring_mul r
      (ring_of_int r (&1488)) x)) (ring_of_int r (&162000))`;;

let PHI_TWO_C1 = new_definition
 `phi_two_c1 =
    let r = poly_ring integer_ring (:1) and x = poly_var integer_ring one in
    ring_add r (ring_add r (ring_mul r (ring_of_int r (&1488)) (ring_pow r x
      2)) (ring_mul r (ring_of_int r (&40773375)) x)) (ring_of_int r
      (&8748000000))`;;

let PHI_TWO_C0 = new_definition
 `phi_two_c0 =
    let r = poly_ring integer_ring (:1) and x = poly_var integer_ring one in
    ring_sub r (ring_add r (ring_sub r (ring_pow r x 3) (ring_mul r
      (ring_of_int r (&162000)) (ring_pow r x 2))) (ring_mul r (ring_of_int
      r (&8748000000)) x)) (ring_of_int r (&157464000000000))`;;

let PHI_TWO = new_definition
 `phi_two =
    let r = poly_ring (poly_ring integer_ring (:1)) (:1) and c = poly_const
      (poly_ring integer_ring (:1)) and y = poly_var (poly_ring
      integer_ring (:1)) one in
    ring_add r (ring_add r (ring_add r (ring_pow r y 3) (ring_mul r (c
      phi_two_c2) (ring_pow r y 2))) (ring_mul r (c phi_two_c1) y)) (c
      phi_two_c0)`;;
