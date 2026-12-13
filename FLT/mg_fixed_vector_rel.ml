(* ========================================================================= *)
(* Relations between 2 x 2 matrices with a common fixed vector, over an      *)
(* integral domain.                                                          *)
(*                                                                           *)
(* Let r be an integral domain, m a 2 x 2 matrix over r and x a vector over  *)
(* r, not 0, with m x = x; put d = det m. Then                               *)
(*                                                                           *)
(*   RING_MATRIX_FIXED_VECTOR_REL1   (m - 1) (m - d) = 0;                    *)
(*   RING_MATRIX_FIXED_VECTOR_REL2   (c n - e) (m - d) = 0 for every matrix  *)
(*                                   n over r and scalars c, e of r with     *)
(*                                   c (n x) = e x;                          *)
(*   RING_MATRIX_FIXED_VECTOR_REL3   (n - e) (m - d) = 0 for every matrix n  *)
(*                                   over r with n x = e x.                  *)
(*                                                                           *)
(* The first is the theorem of Cayley and Hamilton for m, whose trace is     *)
(* 1 + d because det (m - 1) = 0. For the others: (m - 1) (m - d) = 0 puts   *)
(* the image of m - d into the kernel of m - 1, on which c n acts as e (the  *)
(* kernel is the line of x, unless m = 1, and then d = 1 and m - d = 0).     *)
(* The proofs are computations with the eight entries and the two            *)
(* coordinates of x in the integral domain. The relations are those that the *)
(* image of an inertia group at a prime that divides the level once          *)
(* satisfies in the representation of a modular form: m the image of an      *)
(* element of inertia, n that of a Frobenius element.                        *)
(*                                                                           *)
(* No new definitions. The text is read under prioritize_num with            *)
(* type_invention_error on; the interface and the flag are restored at the   *)
(* end.                                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

let mg_fixed_vector_rel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/dickson.ml";;
type_invention_error := false;;
needs "Library/mat2_algebra.ml";;

let mg_fixed_vector_rel_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The end of the three proofs: the assumptions without matrix entries       *)
(* imply the goal in every integral domain.                                  *)
(* ------------------------------------------------------------------------- *)

let FIXED_VECTOR_DOMAIN_TAC : tactic =
  let has_dollar th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = "$"))
        (concl th) in
  POP_ASSUM_LIST(fun ths ->
    MAP_EVERY MP_TAC (filter (not o has_dollar) ths)) THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
  W(fun (asl,w) -> MATCH_ACCEPT_TAC(INTEGRAL_DOMAIN_RULE w));;

(* ------------------------------------------------------------------------- *)
(* (m - 1) (m - det m) = 0 for a matrix m with a fixed vector other than 0.  *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_FIXED_VECTOR_REL1 = prove
 (`!(r:A ring) (m:A^2^2) (x:A^2) d.
     integral_domain r /\ ring_matrix r m /\ ring_vector r x /\
     ~(x = group_id(ring_vector_group r)) /\
     ring_matrix_vector_mul r m x = x /\ ring_matrix_det r m = d
     ==> ring_matrix_mul r
          (ring_matrix_add r m (ring_matrix_scalar r (ring_neg r (ring_1 r))))
          (ring_matrix_add r m (ring_matrix_scalar r (ring_neg r d))) =
         ring_matrix_scalar r (ring_0 r)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `m:A^2^2` RING_MAT2_EXPAND) THEN
  MAP_EVERY ABBREV_TAC
   [`a = (m:A^2^2)$1$1`; `b = (m:A^2^2)$1$2`;
    `c = (m:A^2^2)$2$1`; `e = (m:A^2^2)$2$2`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAT2; RING_VECTOR_GROUP; RING_VECTOR_2] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `ring_matrix_det:A ring->A^2^2->A`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `ring_matrix_vector_mul:A ring->A^2^2->A^2->A^2`))
        (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_MAT2; RING_VECTOR_2;
               RING_MATRIX_DET_MAT2; RING_VECTOR_2_EQ; LAMBDA_BETA;
               DIMINDEX_2; ARITH] THEN
  MAP_EVERY ABBREV_TAC [`x1 = (x:A^2)$1`; `x2 = (x:A^2)$2`] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2; RING_MATRIX_ADD_MAT2] THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_ADD; RING_NEG; RING_1; RING_0;
               RING_MAT2_EQ; RING_MAT2_COMPONENT] THEN
  FIXED_VECTOR_DOMAIN_TAC);;

(* ------------------------------------------------------------------------- *)
(* (n - e) (m - det m) = 0 when moreover n x = e x.                          *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_FIXED_VECTOR_REL3 = prove
 (`!(r:A ring) (m:A^2^2) (n:A^2^2) (x:A^2) d e.
     integral_domain r /\ ring_matrix r m /\ ring_matrix r n /\
     ring_vector r x /\ ~(x = group_id(ring_vector_group r)) /\
     ring_matrix_vector_mul r m x = x /\ ring_matrix_det r m = d /\
     e IN ring_carrier r /\
     ring_matrix_vector_mul r n x = (lambda i. ring_mul r e (x$i))
     ==> ring_matrix_mul r
          (ring_matrix_add r n (ring_matrix_scalar r (ring_neg r e)))
          (ring_matrix_add r m (ring_matrix_scalar r (ring_neg r d))) =
         ring_matrix_scalar r (ring_0 r)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `n:A^2^2` RING_MAT2_EXPAND) THEN
  MP_TAC(ISPEC `m:A^2^2` RING_MAT2_EXPAND) THEN
  MAP_EVERY ABBREV_TAC
   [`m11 = (m:A^2^2)$1$1`; `m12 = (m:A^2^2)$1$2`;
    `m21 = (m:A^2^2)$2$1`; `m22 = (m:A^2^2)$2$2`;
    `n11 = (n:A^2^2)$1$1`; `n12 = (n:A^2^2)$1$2`;
    `n21 = (n:A^2^2)$2$1`; `n22 = (n:A^2^2)$2$2`] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAT2; RING_VECTOR_GROUP; RING_VECTOR_2] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
           (fst(dest_const t) = "ring_matrix_det" ||
            fst(dest_const t) = "ring_matrix_vector_mul")))
        (concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_MAT2; RING_VECTOR_2;
               RING_MATRIX_DET_MAT2; RING_VECTOR_2_EQ; LAMBDA_BETA;
               DIMINDEX_2; ARITH; RING_MATRIX_SCALAR_EQ_MAT2;
               RING_MATRIX_ADD_MAT2] THEN
  MAP_EVERY ABBREV_TAC [`x1 = (x:A^2)$1`; `x2 = (x:A^2)$2`] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_ADD; RING_NEG; RING_1; RING_0;
               RING_MUL; RING_MAT2_EQ; RING_MAT2_COMPONENT] THEN
  FIXED_VECTOR_DOMAIN_TAC);;

(* ------------------------------------------------------------------------- *)
(* The interface is restored.                                                *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_fixed_vector_rel_saved_interface;;
type_invention_error := mg_fixed_vector_rel_saved_tie;;
