(* ========================================================================= *)
(* Lemmas for Casimir operators and right translates at a real place, over   *)
(* FLT/cuspconstituent.ml.                                                   *)
(*                                                                           *)
(* No new definitions; no overloads, no infix or priority changes.           *)
(* ========================================================================= *)

needs "FLT/archadelic.ml";;
needs "FLT/archcasimir.ml";;
needs "FLT/cuspconstituent.ml";;

(* ------------------------------------------------------------------------- *)
(* The real 4-vectors whose 2x2 matrix is invertible form an open set.       *)
(* ------------------------------------------------------------------------- *)

let ARCH_SMOOTH_SET_OPEN = prove
 (`open {x:real^4 | ~(det(ring_mat2 (x$1) (x$2) (x$3) (x$4):real^2^2) = &0)}`,
  REWRITE_TAC[DET_2; RING_MAT2_COMPONENT] THEN
  MP_TAC(ISPECL [`\x:real^4. lift(x$1 * x$4 - x$2 * x$3)`;
                 `(:real^1) DIFF {vec 0}`] CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING; GSYM DROP_EQ; DROP_VEC; LIFT_DROP]
    THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING] THEN
  GEN_TAC THEN REWRITE_TAC[LIFT_SUB; LIFT_CMUL] THEN
  MATCH_MP_TAC CONTINUOUS_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MUL THEN
  SIMP_TAC[o_DEF; CONTINUOUS_AT_LIFT_COMPONENT; DIMINDEX_4; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The inclusion at a real place is multiplicative on matrices with real     *)
(* complex-cast entries.                                                     *)
(* ------------------------------------------------------------------------- *)

let ARCH_GL_INCL_AT_REAL_MAT2_MUL =
  let lc_hr = prove
 (`!(k:A ring) (w:A->real).
        w IN real_infinite_places k
        ==> infinite_place_embedding k w IN complex_embeddings k /\
            RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w) =
            infinite_place_embedding k w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
  REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
  X_GEN_TAC `x:A` THEN COND_CASES_TAC THENL [ASM_MESON_TAC[REAL_CNJ];
      ALL_TAC] THEN
  UNDISCH_TAC `infinite_place_embedding (k:A ring) (w:A->real) IN
                complex_embeddings k` THEN
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
  ASM_SIMP_TAC[]) in
  let lc_aeq = prove
 (`!(k:A ring) x y.
     x IN ring_carrier(adele_ring k) /\ y IN ring_carrier(adele_ring k) /\
     (!g. g IN complex_embeddings k ==> FST x g = FST y g) /\ SND x = SND y
     ==> x = y`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS;
              INFINITE_ADELE_RING; IN_ELIM_THM; FST; SND; PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  MAP_EVERY EXISTS_TAC [`complex_embeddings (k:A ring)`;
                        `\g:A->complex. (:complex)`] THEN
  ASM_REWRITE_TAC[]) in
  let lc_pm = prove
 (`(!(r:A ring) (r':B ring) p q.
      ring_mul (prod_ring r r') p q =
      (ring_mul r (FST p) (FST q), ring_mul r' (SND p) (SND q))) /\
   (!(r:A ring) (r':B ring) p q.
      ring_add (prod_ring r r') p q =
      (ring_add r (FST p) (FST q), ring_add r' (SND p) (SND q)))`,
  REWRITE_TAC[FORALL_PAIR_THM; PROD_RING] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND]) in
  let lc_mulc = prove
 (`!(k:A ring)
    (X:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
    (Y:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) i j.
     ring_matrix (adele_ring k) X /\ ring_matrix (adele_ring k) Y /\
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
     ==> (!g. g IN complex_embeddings k
              ==> FST((ring_matrix_mul (adele_ring k) X Y)$i$j) g =
                  FST(X$i$1) g * FST(Y$1$j) g +
                  FST(X$i$2) g * FST(Y$2$j) g) /\
         SND((ring_matrix_mul (adele_ring k) X Y)$i$j) =
         ring_add (finite_adele_ring (ring_of_integers k))
          (ring_mul (finite_adele_ring (ring_of_integers k))
             (SND(X$i$1)) (SND(Y$1$j)))
          (ring_mul (finite_adele_ring (ring_of_integers k))
             (SND(X$i$2)) (SND(Y$2$j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring k) X Y)$i$j =
    ring_add (adele_ring k)
     (ring_mul (adele_ring k) ((X:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))$i$1)
         ((Y:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))$1$j))
     (ring_mul (adele_ring k) (X$i$2) (Y$2$j))`
  SUBST1_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2]) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT; DIMINDEX_2] THEN
    ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; LE_REFL; ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[adele_ring; lc_pm; FST; SND; INFINITE_ADELE_RING] THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN SIMP_TAC[RESTRICTION]) in
  let lc_rm2 = prove
 (`!(k:A ring) (w:A->real) a b c d.
        w IN real_infinite_places k
        ==> ring_matrix (adele_ring k)
              (arch_gl_incl_at k w (ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d)))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP lc_hr) THEN
  SIMP_TAC[ring_matrix; arch_gl_incl_at; LAMBDA_BETA; adele_ring; PROD_RING;
           IN_CROSS; INFINITE_ADELE_RING; IN_ELIM_THM;
           RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier k) (cnj o (g:A->complex)) =
      infinite_place_embedding (k:A ring) (w:A->real) <=>
      g = infinite_place_embedding k w`
    SUBST1_TAC THENL
     [ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]; ALL_TAC] THEN
    SUBGOAL_THEN `real((ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d):complex^2^2)$i$j)`
    MP_TAC THENL
     [SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_2]) THEN ASM_ARITH_TAC;
        STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT; REAL_CX]];
      DISCH_TAC] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    ASM_SMT_TAC[REAL_CNJ; CNJ_CX];
    COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]]) in
  let lc_rme = prove
 (`!(r:A ring) (m:A^2^2) i j.
        ring_matrix r m /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> m$i$j IN ring_carrier r`,
  SIMP_TAC[ring_matrix; DIMINDEX_2]) in
  prove
 (`!(k:A ring) (w:A->real) a1 a2 a3 a4 b1 b2 b3 b4.
     w IN real_infinite_places k
     ==> ring_matrix_mul (adele_ring k)
           (arch_gl_incl_at k w (ring_mat2 (Cx a1) (Cx a2) (Cx a3) (Cx a4)))
           (arch_gl_incl_at k w (ring_mat2 (Cx b1) (Cx b2) (Cx b3) (Cx b4))) =
         arch_gl_incl_at k w
           (ring_mat2 (Cx(a1 * b1 + a2 * b3)) (Cx(a1 * b2 + a2 * b4))
                      (Cx(a3 * b1 + a4 * b3)) (Cx(a3 * b2 + a4 * b4)))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP lc_hr) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `k:A ring` lc_aeq) THEN
  ASM_SIMP_TAC[lc_rme; RING_MATRIX_MUL; lc_rm2; lc_mulc] THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN (DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  REWRITE_TAC[arch_gl_incl_at] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RESTRICTION] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; ARITH_EQ] THEN
  (CONJ_TAC THENL
    [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
     ASM_CASES_TAC `g = infinite_place_embedding (k:A ring) (w:A->real)` THEN
     ASM_REWRITE_TAC[CX_ADD; CX_MUL] THEN CONV_TAC COMPLEX_RING;
     SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_ADD_LZERO;
              RING_ADD_RZERO; RING_0; RING_1]]));;

(* ------------------------------------------------------------------------- *)
(* The inclusion at a real place of a real invertible 2x2 matrix lies in     *)
(* GL2 of the adeles.                                                        *)
(* ------------------------------------------------------------------------- *)

let ARCH_GL_INCL_AT_REAL_MAT2_IN_GL =
  let lc_hr = prove
 (`!(k:A ring) (w:A->real).
        w IN real_infinite_places k
        ==> infinite_place_embedding k w IN complex_embeddings k /\
            RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w) =
            infinite_place_embedding k w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
  REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
  X_GEN_TAC `x:A` THEN COND_CASES_TAC THENL [ASM_MESON_TAC[REAL_CNJ];
      ALL_TAC] THEN
  UNDISCH_TAC `infinite_place_embedding (k:A ring) (w:A->real) IN
                complex_embeddings k` THEN
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
  ASM_SIMP_TAC[]) in
  let lc_rm2 = prove
 (`!(k:A ring) (w:A->real) a b c d.
        w IN real_infinite_places k
        ==> ring_matrix (adele_ring k)
              (arch_gl_incl_at k w (ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d)))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP lc_hr) THEN
  SIMP_TAC[ring_matrix; arch_gl_incl_at; LAMBDA_BETA; adele_ring; PROD_RING;
           IN_CROSS; INFINITE_ADELE_RING; IN_ELIM_THM;
           RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier k) (cnj o (g:A->complex)) =
      infinite_place_embedding (k:A ring) (w:A->real) <=>
      g = infinite_place_embedding k w`
    SUBST1_TAC THENL
     [ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]; ALL_TAC] THEN
    SUBGOAL_THEN `real((ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d):complex^2^2)$i$j)`
    MP_TAC THENL
     [SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_2]) THEN ASM_ARITH_TAC;
        STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT; REAL_CX]];
      DISCH_TAC] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    ASM_SMT_TAC[REAL_CNJ; CNJ_CX];
    COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]]) in
  let ce_one = prove
 (`!(k:A ring) (w:A->real).
     w IN real_infinite_places k
     ==> arch_gl_incl_at k w (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) =
         ring_matrix_1 (adele_ring k)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP lc_hr) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  REWRITE_TAC[arch_gl_incl_at; ring_matrix_1] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING; COMPLEX_RING_CLAUSES;
              PAIR_EQ; RESTRICTION_EXTENSION; ARITH_EQ] THEN
  REPEAT STRIP_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[CNJ_CX]) in
  prove
 (`!(k:A ring) (w:A->real) a b c d.
     w IN real_infinite_places k /\ ~(a * d - b * c = &0)
     ==> arch_gl_incl_at k w (ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d)) IN
         group_carrier(general_linear_group(adele_ring k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[lc_rm2; ring_unit; RING_MATRIX_DET] THEN
  EXISTS_TAC `ring_matrix_det (adele_ring k)
    (arch_gl_incl_at (k:A ring) w
      (ring_mat2 (Cx(d / (a * d - b * c))) (Cx(--b / (a * d - b * c)))
                 (Cx(--c / (a * d - b * c))) (Cx(a / (a * d - b * c)))))` THEN
  ASM_SIMP_TAC[RING_MATRIX_DET; GSYM RING_MATRIX_DET_MUL; lc_rm2;
      ARCH_GL_INCL_AT_REAL_MAT2_MUL] THEN
  SUBGOAL_THEN
   `!p1 p2 p3 p4. p1 = &1 /\ p2 = &0 /\ p3 = &0 /\ p4 = &1
      ==> ring_mat2 (Cx p1) (Cx p2) (Cx p3) (Cx p4) =
          ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))`
  (fun th -> W(fun (_,gl) -> MP_TAC(PART_MATCH (lhand o rand) th
                (rand(rand(lhand gl)))))) THENL
  [SIMP_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN UNDISCH_TAC `~((a:real) * d - b * c = &0)` THEN
    CONV_TAC REAL_FIELD;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[ce_one; RING_MATRIX_DET_1]);;
