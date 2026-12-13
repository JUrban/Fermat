(* ========================================================================= *)
(* Real matrices: the matrix groups over real_ring, and Multivariate.        *)
(*                                                                           *)
(* Over real_ring, the matrices of matrixgroups.ml are the real matrices of  *)
(* Multivariate/vectors.ml, with the same products, identity, determinant    *)
(* and (for invertible matrices) inverse. So GL_N(R) and SL_N(R) consist of  *)
(* the invertible and the determinant 1 real matrices, the orthogonal and    *)
(* rotation matrices form subgroups O(N) and SO(N), and integer matrices     *)
(* embed: GL_N(Z) -> GL_N(R) and SL_N(Z) -> SL_N(R) are monomorphisms.       *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 12 theorems of this file are kept.   *)

needs "Library/matrix_groups.ml";;
needs "Multivariate/determinants.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Matrices over real_ring are Multivariate's real matrices, with the same   *)
(* products, identity, determinant and (for invertible matrices) inverse.    *)
(* Sums and products over real_ring are Multivariate's sum and product       *)
(* (REAL_RING_SUM, REAL_RING_PRODUCT in Library/ringtheory.ml).              *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_REAL_RING = prove
 (`!m:real^N^M. ring_matrix real_ring m`,
  REWRITE_TAC[ring_matrix; REAL_RING_CLAUSES; IN_UNIV]);;

let RING_MATRIX_MUL_REAL_RING = prove
 (`!(m1:real^N^M) (m2:real^P^N).
        ring_matrix_mul real_ring m1 m2 = m1 ** m2`,
  REWRITE_TAC[ring_matrix_mul; matrix_mul; REAL_RING_SUM; REAL_RING_CLAUSES]);;

let RING_MATRIX_1_REAL_RING = prove
 (`ring_matrix_1 real_ring:real^N^N = mat 1`,
  REWRITE_TAC[ring_matrix_1; mat; REAL_RING_CLAUSES]);;

let RING_MATRIX_DET_REAL_RING = prove
 (`!m:real^N^N. ring_matrix_det real_ring m = det m`,
  REWRITE_TAC[ring_matrix_det; ring_det; det; ring_sign; sign;
              REAL_RING_SUM; REAL_RING_PRODUCT; REAL_RING_CLAUSES]);;

let RING_UNIT_REAL_RING_DET = prove
 (`!m:real^N^N. ring_unit real_ring (ring_matrix_det real_ring m) <=>
                invertible m`,
  SIMP_TAC[FIELD_UNIT; FIELD_REAL_RING; REAL_RING_CLAUSES; IN_UNIV;
           RING_MATRIX_DET_REAL_RING; INVERTIBLE_DET_NZ]);;

let RING_MATRIX_INV_REAL_RING = prove
 (`!m:real^N^N. invertible m ==> ring_matrix_inv real_ring m = matrix_inv m`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MATRIX_INV_UNIQUE THEN
  REWRITE_TAC[GSYM RING_MATRIX_MUL_REAL_RING; GSYM RING_MATRIX_1_REAL_RING] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_RINV;
               RING_MATRIX_REAL_RING; RING_UNIT_REAL_RING_DET]);;

let GENERAL_LINEAR_GROUP_REAL_RING = prove
 (`group_carrier(general_linear_group real_ring:(real^N^N)group) =
     {m | invertible m} /\
   group_id(general_linear_group real_ring:(real^N^N)group) = mat 1 /\
   (!m:real^N^N.
        invertible m
        ==> group_inv(general_linear_group real_ring) m = matrix_inv m) /\
   (!m1 m2:real^N^N.
        group_mul(general_linear_group real_ring) m1 m2 = m1 ** m2)`,
  SIMP_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_REAL_RING;
           RING_UNIT_REAL_RING_DET; RING_MATRIX_1_REAL_RING;
           RING_MATRIX_INV_REAL_RING; RING_MATRIX_MUL_REAL_RING]);;
