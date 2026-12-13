(* ========================================================================= *)
(* A lemma on real embeddings and primitive cube roots of unity that the     *)
(* proofs of this repository use beside ANT/infinite_places.ml.              *)
(* ========================================================================= *)

needs "ANT/infinite_places.ml";;

let REAL_EMBEDDINGS_EMPTY_PRIMITIVE_CUBE_ROOT_OF_UNITY = prove
 (`!(k:A ring) z.
        z IN ring_carrier k /\
        ring_add k (ring_add k (ring_mul k z z) z) (ring_1 k) = ring_0 k
        ==> real_embeddings k = {}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; real_embeddings; complex_embeddings;
              IN_ELIM_THM] THEN
  X_GEN_TAC `g:A->complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:A->complex) z pow 2 + g z + Cx(&1) = Cx(&0)`
  ASSUME_TAC THENL
   [MP_TAC(AP_TERM `g:A->complex` (ASSUME
     `ring_add k (ring_add k (ring_mul k z z) z) (ring_1 k) =
      ring_0 (k:A ring)`)) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_1 th;
                   MATCH_MP RING_HOMOMORPHISM_0 th;
                   RING_ADD; RING_MUL; RING_1]) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN CONV_TAC COMPLEX_RING;
    FIRST_ASSUM(MP_TAC o
      MATCH_MP COMPLEX_PRIMITIVE_CUBE_ROOT_OF_UNITY_NOT_REAL) THEN
    ASM_SIMP_TAC[]]);;
