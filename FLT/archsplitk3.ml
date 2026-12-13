(* ========================================================================= *)
(* Split matching at the archimedean places, lemmas for the main statement.  *)
(*                                                                           *)
(* Local lets promoted to top level: ARCH_INF_GL_INCL_AT_IN_GL,              *)
(* ARCH_INF_GL_INCL_AT_MUL and ARCH_INF_GL_INCL_AT_ONE are the local lets    *)
(* SPM_IOTA_IN_GL, SPM_IOTA_MUL and SPM_IOTA_ONE of FLT/archbifinite.ml      *)
(* (the first also of FLT/archsplitfam.ml);                                  *)
(* COMPLEX_ROW_ISOMETRY_INFINITE_ADELE_GL_ID is the local let SPM_K3_KC_ID   *)
(* of FLT/archsplitorbit.ml.                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_field.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/cuspspectral.ml";;
needs "FLT/archtypes.ml";;
needs "FLT/casimirshift.ml";;
needs "FLT/archsplitmatch.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/adele_haarinf.ml";;
needs "FLT/glinfadeleopen.ml";;
needs "FLT/archsplittheta.ml";;
needs "FLT/archsplitcouple.ml";;
needs "FLT/archsplitfam.ml";;
needs "FLT/archsplitorbit.ml";;
needs "FLT/archsplitrealconj.ml";;
type_invention_error := true;;
let archsplitk3_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The inclusion at an infinite place w of a matrix of arch_row_isometry0    *)
(* lies in GL_2 of the infinite adeles (copy of the local let SPM_IOTA_IN_GL *)
(* of FLT/archbifinite.ml).                                                  *)
(* ------------------------------------------------------------------------- *)
let ARCH_INF_GL_INCL_AT_IN_GL = prove
 (`!(k:A ring) (w:A->real) (x:complex^2^2).
     w IN infinite_places k /\ x IN arch_row_isometry0 k w
     ==> arch_inf_gl_incl_at k w x IN
         group_carrier(general_linear_group(infinite_adele_ring k))`,
  let agl = prove
   (`!(k:A ring) (w:A->real) (c:complex^2^2).
          w IN infinite_places k /\ c IN arch_row_isometry0 k w
          ==> arch_gl_incl_at k w c IN
              group_carrier(general_linear_group(adele_ring k))`,
    let h0 = prove
     (`!(k:A ring) (w:A->real).
            w IN complex_infinite_places k
            ==> infinite_place_embedding k w IN complex_embeddings k /\
                ~(RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k
                    w) =
                  infinite_place_embedding k w)`,
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `infinite_place_embedding (k:A ring) (w:A->real) IN
                    complex_embeddings k` ASSUME_TAC THENL
       [ASM_MESON_TAC[INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS];
        ASM_REWRITE_TAC[]] THEN
      DISCH_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP
          COMPLEX_INFINITE_PLACE_EMBEDDING) THEN
      ASM_REWRITE_TAC[real_embeddings; IN_ELIM_THM; REAL_CNJ] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A`) THEN
      ASM_REWRITE_TAC[RESTRICTION; o_THM])
    and hc = prove
     (`!(k:A ring) (e:A->complex) (g:A->complex) (a:complex) (d:complex).
            e IN complex_embeddings k /\
            ~(RESTRICTION (ring_carrier k) (cnj o e) = e) /\
            g IN complex_embeddings k /\ cnj d = d
            ==> (if RESTRICTION (ring_carrier k) (cnj o g) = e then a
                 else if RESTRICTION (ring_carrier k) (cnj o g) =
                         RESTRICTION (ring_carrier k) (cnj o e)
                 then cnj a else d) =
                cnj(if g = e then a
                    else if g = RESTRICTION (ring_carrier k) (cnj o e)
                    then cnj a else d)`,
      REPEAT STRIP_TAC THEN
      ASM_CASES_TAC `g:A->complex = e` THEN ASM_REWRITE_TAC[CNJ_CNJ] THEN
      ASM_CASES_TAC `g = RESTRICTION (ring_carrier k) (cnj o (e:A->complex))`
          THEN
      ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ; CNJ_CNJ] THEN
      SUBGOAL_THEN
       `~(RESTRICTION (ring_carrier k) (cnj o g) = (e:A->complex)) /\
        ~(RESTRICTION (ring_carrier k) (cnj o g) =
          RESTRICTION (ring_carrier k) (cnj o (e:A->complex)))`
       (fun th -> REWRITE_TAC[th]) THEN
      ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ])
    and hr = prove
     (`!(k:A ring) (w:A->real).
            w IN real_infinite_places k
            ==> infinite_place_embedding k w IN complex_embeddings k /\
                RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k
                    w)
                    =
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
    let h1 = prove
     (`!(k:A ring) (w:A->real) (c:complex^2^2).
            w IN complex_infinite_places k
            ==> ring_matrix (adele_ring k) (arch_gl_incl_at k w c)`,
      REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP h0) THEN
      SIMP_TAC[ring_matrix; arch_gl_incl_at; LAMBDA_BETA; adele_ring; PROD_RING;
               IN_CROSS; INFINITE_ADELE_RING; IN_ELIM_THM;
               RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN MATCH_MP_TAC hc
           THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX];
        COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]])
    and rmr = prove
     (`!(k:A ring) (w:A->real) (c:complex^2^2).
            w IN real_infinite_places k /\ (!i j. real(c$i$j))
            ==> ring_matrix (adele_ring k) (arch_gl_incl_at k w c)`,
      REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP hr) THEN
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
        REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
        ASM_SMT_TAC[REAL_CNJ; CNJ_CX];
        COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]]) in
    REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix (adele_ring k) (arch_gl_incl_at (k:A ring) w c)`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `(w:A->real) IN real_infinite_places k` THENL
       [MATCH_MP_TAC rmr THEN ASM_MESON_TAC[];
        MATCH_MP_TAC h1 THEN ASM_REWRITE_TAC[complex_infinite_places; IN_DIFF]];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[RING_MATRIX_MAT2] o
                ONCE_REWRITE_RULE[RING_MAT2_EXPAND]) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SUBGOAL_THEN `(c:complex^2^2)$1$1 * c$2$2 - c$1$2 * c$2$1 = Cx(&1)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `(c:complex^2^2)$1$1`;
         `(c:complex^2^2)$1$2`;
                     `(c:complex^2^2)$2$1`; `(c:complex^2^2)$2$2`]
                    RING_MATRIX_DET_MAT2) THEN
      ASM_REWRITE_TAC[GSYM RING_MAT2_EXPAND; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det (adele_ring k) (arch_gl_incl_at (k:A ring)
        (w:A->real) (c:complex^2^2)) = ring_1 (adele_ring k)`
    (fun th -> REWRITE_TAC[th; RING_UNIT_1]) THEN
    MP_TAC(ISPECL [`adele_ring(k:A ring)`; `(arch_gl_incl_at (k:A ring)
        (w:A->real) (c:complex^2^2))$1$1`; `(arch_gl_incl_at (k:A ring)
        (w:A->real) (c:complex^2^2))$1$2`; `(arch_gl_incl_at (k:A ring)
        (w:A->real) (c:complex^2^2))$2$1`; `(arch_gl_incl_at (k:A ring)
        (w:A->real) (c:complex^2^2))$2$2`]
                  RING_MATRIX_DET_MAT2) THEN
    ASM_REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[arch_gl_incl_at] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]
        THEN
    REWRITE_TAC[ring_sub; adele_ring; PROD_RING; INFINITE_ADELE_RING; PAIR_EQ;
                RESTRICTION_EXTENSION] THEN
    SUBGOAL_THEN
     `cnj((c:complex^2^2)$1$1) * cnj(c$2$2) - cnj(c$1$2) * cnj(c$2$1) = Cx(&1)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_SUB; CNJ_CX]; ALL_TAC] THEN
    UNDISCH_TAC `(c:complex^2^2)$1$1 * c$2$2 - c$1$2 * c$2$1 = Cx(&1)` THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `x:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]
         THEN
      UNDISCH_TAC `(c:complex^2^2)$1$1 * c$2$2 - c$1$2 * c$2$1 = Cx(&1)` THEN
      UNDISCH_TAC
       `cnj((c:complex^2^2)$1$1) * cnj(c$2$2) - cnj(c$1$2) * cnj(c$2$1) =
           Cx(&1)`
           THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN CONV_TAC COMPLEX_RING;
      SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_0; RING_1; RING_NEG_0;
               RING_ADD_RZERO]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `x:complex^2^2`] agl) THEN
  ASM_REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING] THEN
  SIMP_TAC[arch_inf_gl_incl_at; ring_matrix_map]);;

(* ------------------------------------------------------------------------- *)
(* The inclusion at w is multiplicative on arch_row_isometry0 (copy of the   *)
(* local let SPM_IOTA_MUL of FLT/archbifinite.ml).                           *)
(* ------------------------------------------------------------------------- *)
let ARCH_INF_GL_INCL_AT_MUL = prove
 (`!(k:A ring) (w:A->real) (x:complex^2^2) (x':complex^2^2).
     w IN infinite_places k /\ x IN arch_row_isometry0 k w /\
     x' IN arch_row_isometry0 k w
     ==> ring_matrix_mul (infinite_adele_ring k) (arch_inf_gl_incl_at k w x)
           (arch_inf_gl_incl_at k w x') =
         arch_inf_gl_incl_at k w (ring_matrix_mul complex_ring x x')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring k) (arch_inf_gl_incl_at k (w:A->real) x) /\
    ring_matrix (infinite_adele_ring k) (arch_inf_gl_incl_at k (w:A->real) x')`
  STRIP_ASSUME_TAC THENL
  [MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `x:complex^2^2`]
      ARCH_INF_GL_INCL_AT_IN_GL) THEN
   MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `x':complex^2^2`]
       ARCH_INF_GL_INCL_AT_IN_GL)
       THEN
   ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN `!p:complex^2^2. ring_matrix complex_ring p` ASSUME_TAC THENL
  [REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  ASM_SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RING_MATRIX_MUL_2] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  SIMP_TAC[arch_inf_gl_incl_at; arch_gl_incl_at; LAMBDA_BETA; DIMINDEX_2;
           ARITH; FST] THEN
  REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; ARITH_EQ; RING_MATRIX_MUL_2;
               COMPLEX_RING_CLAUSES] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The inclusion at w maps the identity to the identity, which lies in       *)
(* arch_row_isometry0 (copy of the local let SPM_IOTA_ONE of                 *)
(* FLT/archbifinite.ml).                                                     *)
(* ------------------------------------------------------------------------- *)
let ARCH_INF_GL_INCL_AT_ONE = prove
 (`!(k:A ring) (w:A->real).
     arch_inf_gl_incl_at k w (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) =
     ring_matrix_1 (infinite_adele_ring k) /\
     ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)) IN arch_row_isometry0 k w`,
  let kc_ent = prove
   (`!(P:A->bool) (m:A^2^2).
       (!i j. P(m$i$j)) <=> P(m$1$1) /\ P(m$1$2) /\ P(m$2$1) /\ P(m$2$2)`,
    REPEAT GEN_TAC THEN EQ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    MP_TAC(ISPEC `i:num` (INST_TYPE [`:2`,`:N`; `:A^2`,`:A`]
      FINITE_INDEX_INRANGE)) THEN
    REWRITE_TAC[DIMINDEX_2] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])))) THEN
    MP_TAC(ISPEC `j:num` (INST_TYPE [`:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
    REWRITE_TAC[DIMINDEX_2] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])))) THEN
    SUBGOAL_THEN `(p = 1 \/ p = 2) /\ (q = 1 \/ q = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]) in
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_matrix_1; arch_inf_gl_incl_at; arch_gl_incl_at] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
             RING_MAT2_COMPONENT; FST] THEN
    REWRITE_TAC[CNJ_CX; COND_ID; ARITH_EQ] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION];
    REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM] THEN
    ONCE_REWRITE_TAC[kc_ent] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; COMPLEX_ROW_ISOMETRY_MAT2;
                COMPLEX_RING_MATRIX_DET_MAT2; REAL_CX] THEN
    REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID;
                COMPLEX_ADD_LID; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO;
                COMPLEX_NORM_CX; REAL_ABS_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* The identity of GL_2 of the infinite adeles is a row isometry at every    *)
(* complex embedding (copy of the local let SPM_K3_KC_ID of                  *)
(* FLT/archsplitorbit.ml).                                                   *)
(* ------------------------------------------------------------------------- *)
let COMPLEX_ROW_ISOMETRY_INFINITE_ADELE_GL_ID = prove
 (`!(k:A ring) (e:A->complex).
     e IN complex_embeddings k
     ==> complex_row_isometry
           ((lambda i j.
               ((group_id(general_linear_group(infinite_adele_ring k))
                 :((A->complex)->complex)^2^2)$i$j) e):complex^2^2)`,
  let det2 = prove
   (`!m:complex^2^2. ring_matrix_det complex_ring m =
                     m$1$1 * m$2$2 - m$1$2 * m$2$1`,
    GEN_TAC THEN REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
    SIMP_TAC[RING_DET_NUMSEG_2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; VECTOR_SUB]) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_row_isometry; det2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; GENERAL_LINEAR_GROUP;
           RING_MATRIX_1_COMPONENT] THEN
  ASM_REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION; ARITH] THEN
  REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID;
              COMPLEX_ADD_LID; COMPLEX_SUB_RZERO; COMPLEX_NORM_CX;
              REAL_ABS_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The adjugate of a matrix of arch_row_isometry0 (its inverse, as the       *)
(* determinant is 1) lies in arch_row_isometry0 again.                       *)
(* ------------------------------------------------------------------------- *)
let ARCH_ROW_ISOMETRY0_ADJUGATE = prove
 (`!(k:A ring) (w:A->real) (m:complex^2^2).
     m IN arch_row_isometry0 k w
     ==> ring_mat2 (m$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1) IN
         arch_row_isometry0 k w`,
  let det2 = prove
   (`!m:complex^2^2. ring_matrix_det complex_ring m =
                     m$1$1 * m$2$2 - m$1$2 * m$2$1`,
    GEN_TAC THEN REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
    SIMP_TAC[RING_DET_NUMSEG_2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; VECTOR_SUB]) in
  let ALL22 = prove
   (`!(P:complex->bool) (m:complex^2^2).
       (!i j. P(m$i$j)) <=>
       P(m$1$1) /\ P(m$1$2) /\ P(m$2$1) /\ P(m$2$2)`,
    REPEAT GEN_TAC THEN EQ_TAC THENL [SIMP_TAC[]; STRIP_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    X_CHOOSE_THEN `i':num` STRIP_ASSUME_TAC
     (ISPEC `i:num` (INST_TYPE [`:complex^2`,`:A`; `:2`,`:N`]
        FINITE_INDEX_INRANGE)) THEN
    X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC
     (ISPEC `j:num` (INST_TYPE [`:complex`,`:A`; `:2`,`:N`]
        FINITE_INDEX_INRANGE)) THEN
    ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_2]) THEN
    SUBGOAL_THEN `(i' = 1 \/ i' = 2) /\ (j' = 1 \/ j' = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[]]) in
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:complex`; `b:complex`; `c:complex`; `d:complex`] THEN
  REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM; complex_row_isometry; det2;
              ALL22; RING_MAT2_COMPONENT; real; IM_NEG; REAL_NEG_EQ_0] THEN
  SUBGOAL_THEN `(d:complex) * a - --b * --c = a * d - b * c` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (fun th -> is_imp(concl th) || rand(concl th) = `&1:real`))) THEN
  MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
  UNDISCH_TAC `a * d - b * c = Cx(&1)` THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`Cx(&1)`; `Cx(&0)`] th) THEN
    MP_TAC(SPECL [`Cx(&0)`; `Cx(&1)`] th) THEN
    MP_TAC(SPECL [`Cx(&1)`; `Cx(&1)`] th) THEN
    MP_TAC(SPECL [`Cx(&1)`; `ii`] th)) THEN
  MP_TAC COMPLEX_POW_II_2 THEN
  REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_POW; COMPLEX_NORM_POW_2; CNJ_ADD;
              CNJ_MUL; CNJ_NEG; CNJ_CX; CNJ_II] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `d = cnj a /\ c = --cnj b` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[CNJ_CNJ; CNJ_NEG] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The inverse in GL_2 of the infinite adeles of the inclusion at w of a     *)
(* matrix of arch_row_isometry0 is the inclusion of its adjugate.            *)
(* ------------------------------------------------------------------------- *)
let ARCH_INF_GL_INCL_AT_GROUP_INV = prove
 (`!(k:A ring) (w:A->real) (m:complex^2^2).
     w IN infinite_places k /\ m IN arch_row_isometry0 k w
     ==> group_inv (general_linear_group(infinite_adele_ring k))
           (arch_inf_gl_incl_at k w m) =
         arch_inf_gl_incl_at k w
           (ring_mat2 (m$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:complex`; `b:complex`; `c:complex`; `d:complex`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `ring_mat2 a b c d:complex^2^2`]
    ARCH_ROW_ISOMETRY0_ADJUGATE) THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`general_linear_group(infinite_adele_ring (k:A ring))
                   :(((A->complex)->complex)^2^2)group`;
                 `arch_inf_gl_incl_at (k:A ring) w (ring_mat2 a b c d)`;
                 `arch_inf_gl_incl_at (k:A ring) w
                    (ring_mat2 d (--b) (--c) a)`] GROUP_LINV_EQ) THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_IN_GL] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_MUL]
      THEN
  MP_TAC(CONJUNCT1(ISPECL [`k:A ring`; `w:A->real`] ARCH_INF_GL_INCL_AT_ONE))
      THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> rand(concl th) =
    `arch_row_isometry0 (k:A ring) w` &&
    lhand(concl th) = `ring_mat2 a b c d:complex^2^2`)) THEN
  REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM;
              COMPLEX_RING_MATRIX_DET_MAT2] THEN
  STRIP_TAC THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
           RING_MAT2_EQ] THEN
  UNDISCH_TAC `a * d - b * c = Cx(&1)` THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* A bi-invariant archimedean factor that vanishes off GL_2 is bi-finite     *)
(* of the trivial type family.                                               *)
(* ------------------------------------------------------------------------- *)
let IS_ARCH_FACTOR_BI_FINITE_ARCH_TYPE_TRIVIAL = prove
 (`!(k:A ring) (fa:((A->complex)->complex)^2^2->complex).
     arch_bi_invariant k fa /\
     (!g. ~(g IN group_carrier(general_linear_group(infinite_adele_ring k)))
          ==> fa g = Cx(&0))
     ==> is_arch_factor_bi_finite k (arch_type_trivial k) fa`,
  let GLID = CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)
  and GLMUL = CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)) in
  let KCID = REWRITE_RULE[GLID] COMPLEX_ROW_ISOMETRY_INFINITE_ADELE_GL_ID in
  let GLF = prove
   (`!(r:B ring).
       (ring_matrix_1 r:B^2^2) IN group_carrier(general_linear_group r) /\
       (!x y:B^2^2. x IN group_carrier(general_linear_group r) /\
                    y IN group_carrier(general_linear_group r)
                    ==> ring_matrix_mul r x y IN
                        group_carrier(general_linear_group r)) /\
       (!x:B^2^2. x IN group_carrier(general_linear_group r)
                  ==> ring_matrix_mul r (ring_matrix_1 r) x = x /\
                      ring_matrix_mul r x (ring_matrix_1 r) = x /\
                      group_inv (general_linear_group r) x IN
                      group_carrier(general_linear_group r)) /\
       (!x y:B^2^2. x IN group_carrier(general_linear_group r) /\
                    y IN group_carrier(general_linear_group r)
                    ==> group_inv (general_linear_group r)
                          (ring_matrix_mul r x y) =
                        ring_matrix_mul r (group_inv (general_linear_group r) y)
                          (group_inv (general_linear_group r) x))`,
    REWRITE_TAC[GSYM GLID; GSYM GLMUL] THEN
    SIMP_TAC[GROUP_ID; GROUP_MUL; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_INV_MUL;
             GROUP_INV]) in
  let span_inc_tt = prove
   (`!(s:(B->complex)->bool) f. f IN s ==> f IN complex_function_span s`,
    REWRITE_TAC[complex_function_span; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`1`; `(\i:num. Cx(&1))`; `(\i:num. f:B->complex)`] THEN
    ASM_REWRITE_TAC[VSUM_SING_NUMSEG; COMPLEX_MUL_LID; ETA_AX]) in
  let TYPE_INC = prove
   (`!(k:A ring) (w:A->real) (f:((A->complex)->complex)^2^2->complex).
       (!g. ~(g IN group_carrier(general_linear_group(infinite_adele_ring k)))
            ==> f g = Cx(&0)) /\
       (!m x. m IN arch_row_isometry0 k w /\
              x IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> f(ring_matrix_mul (infinite_adele_ring k) x
                      (arch_inf_gl_incl_at k w m)) = f x)
       ==> f IN arch_factor_type_submodule_at k w
                  (1,(\(m:complex^2^2) (r:num) (s:num). Cx(&1)))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[arch_factor_type_submodule_at] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN MATCH_MP_TAC span_inc_tt THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`(\j:num. f:((A->complex)->complex)^2^2->complex)`;
      `(\j:num. Cx(&1))`] THEN
    ASM_SIMP_TAC[VSUM_SING_NUMSEG; COMPLEX_MUL_LID; ETA_AX]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_bi_invariant] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!w m x. w IN infinite_places (k:A ring) /\ m IN arch_row_isometry0 k w /\
            x IN group_carrier(general_linear_group(infinite_adele_ring k))
            ==> (fa:((A->complex)->complex)^2^2->complex)
                  (ring_matrix_mul (infinite_adele_ring k) x
                     (arch_inf_gl_incl_at k w m)) = fa x /\
                fa(ring_matrix_mul (infinite_adele_ring k)
                     (arch_inf_gl_incl_at k w m) x) = fa x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL
       [`x:((A->complex)->complex)^2^2`;
        `ring_matrix_1 (infinite_adele_ring (k:A ring))
           :((A->complex)->complex)^2^2`;
        `arch_inf_gl_incl_at (k:A ring) w m`]);
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`x:((A->complex)->complex)^2^2`;
        `arch_inf_gl_incl_at (k:A ring) w m`;
        `ring_matrix_1 (infinite_adele_ring (k:A ring))
           :((A->complex)->complex)^2^2`])] THEN
    ASM_SIMP_TAC[GLF; ARCH_INF_GL_INCL_AT_IN_GL; SPM_K3_INCL_ISO; KCID];
    ALL_TAC] THEN
  REWRITE_TAC[is_arch_factor_bi_finite; arch_factor_dual_cut_submodule;
              arch_type_trivial; arch_type_of_char; arch_rep_dual;
              arch_factor_cut_submodule] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM; ARITH_RULE `i < 1 <=> i = 0`; SING_GSPEC;
              IMAGE_CLAUSES; UNIONS_1] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
  MATCH_MP_TAC span_inc_tt THEN MATCH_MP_TAC TYPE_INC THEN
  ASM_SIMP_TAC[GLF; ARCH_INF_GL_INCL_AT_IN_GL; ARCH_INF_GL_INCL_AT_GROUP_INV;
      ARCH_ROW_ISOMETRY0_ADJUGATE]);;

the_interface := archsplitk3_saved_interface;;
