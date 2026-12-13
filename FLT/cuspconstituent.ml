(* ========================================================================= *)
(* Cuspidal constituents of the cusp forms for GL2 over the adeles of a      *)
(* number field: right translates, the cusp K-finite span, cuspidal          *)
(* subrepresentations and constituents, level invariants, and the            *)
(* canonical truncation data of a Siegel domain in a window of idele         *)
(* norms, with their basic properties.                                       *)
(*                                                                           *)
(* Definitions:                                                              *)
(*   right_translate                                                         *)
(*   right_regular (the right regular action; the identity off GL2)          *)
(*   cusp_kfinite_submodule                                                  *)
(*   is_cusp_subrep                                                          *)
(*   is_cusp_constituent                                                     *)
(*   cusp_constituent_meets                                                  *)
(*   level_invariant_submodule                                               *)
(*   is_truncation_datum                                                     *)
(*   canonical_truncation_data                                               *)
(*   canonical_truncation_domain                                             *)
(*   canonical_truncation_translates                                         *)
(*   canonical_truncation_floor                                              *)
(*   canonical_truncation_window                                             *)
(*   canonical_truncation_lower_cut                                          *)
(*   canonical_truncation_upper_cut                                          *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   RIGHT_TRANSLATE_APPLY                                                   *)
(*   RIGHT_TRANSLATE_RIGHT_TRANSLATE                                         *)
(*   RIGHT_TRANSLATE_ADD                                                     *)
(*   RIGHT_TRANSLATE_SMUL                                                    *)
(*   RIGHT_TRANSLATE_ZERO                                                    *)
(*   CONTINUOUS_RIGHT_TRANSLATE                                              *)
(*   FORALL_IS_SMOOTH_CUSP_AUTOMORPHIC_FN_AT_RIGHT_TRANSLATE_RIGHT_TRANSLATE *)
(*   RIGHT_TRANSLATE_ROW_ISOMETRY_INCL_AT0_MEM_ARCH_CUT_SUBMODULE            *)
(*   RIGHT_TRANSLATE_ROW_ISOMETRY_INCL_AT0_MEM_CUSP_KFINITE_SUBMODULE        *)
(*   IS_CUSP_SUBREP_BOT                                                      *)
(*   NOT_IS_CUSP_CONSTITUENT_BOT                                             *)
(*   INF_ISOTYPIC_CUSP_SUBMODULE_NE_BOT_OF_CUSP_CONSTITUENT_MEETS            *)
(*   IS_CUSP_CONSTITUENT_PRODUCTION_PINS_MONO                                *)
(*   COMPLEX_FUNCTION_SPAN_EVENTUALLY_INJECTIVE                              *)
(*   CANONICAL_TRUNCATION_DATA_EQ_OF_EXISTS                                  *)
(*   CANONICAL_TRUNCATION_DATA_SPEC                                          *)
(*                                                                           *)
(* Helpers: ARCH_GL_INCL_AT_IN_GL (arch_gl_incl_at at an infinite place      *)
(* sends arch_row_isometry0 into GL2 of the adeles) and                      *)
(* RIGHT_TRANSLATE_COMPLEX_FUNCTION_SPAN (right translation maps the span    *)
(* of s into the span of s' when it maps s into s').                         *)
(*                                                                           *)
(* Conventions: a function on GL2 of the adeles is a function on the 2x2     *)
(* adele matrices that vanishes off GL2; a submodule is a set V of such      *)
(* functions with complex_function_span V = V, and the zero submodule is     *)
(* {(\g. Cx(&0))}.  The smooth cusp condition on the right translates is     *)
(* stated inline (adelic_cusp_form and invariance under an open subgroup     *)
(* of finite_adelic_gl_subgroup), as in isotypic_cusp_form_at; the right     *)
(* convolution of f against a test function h is conv_op k h f; the row      *)
(* isometries at an infinite place enter through arch_gl_incl_at; the Haar   *)
(* measure of GL2 is chosen by the choice operator, and the fundamental      *)
(* domain condition uses its restriction to the window of idele norms.       *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 18 theorems of this file are kept.   *)

needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/ideles.ml";;
needs "FLT/adelicgl2.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/siegelsets.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/cuspspectral.ml";;
needs "FLT/archtypes.ml";;

let right_translate = new_definition
 `right_translate (k:A ring)
     (g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) =
        \x. if x IN group_carrier(general_linear_group(adele_ring k))
            then f(ring_matrix_mul (adele_ring k) x g)
            else Cx(&0)`;;

let RIGHT_TRANSLATE_APPLY = prove
 (`!(k:A ring) g x f.
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> right_translate k g f x = f(ring_matrix_mul (adele_ring k) x g)`,
  SIMP_TAC[right_translate]);;

let CONTINUOUS_RIGHT_TRANSLATE = prove
 (`!(k:A ring) g f.
        number_field k /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           (euclidean:complex topology)) f
        ==> continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               (euclidean:complex topology)) (right_translate k g f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group (adele_ring k)
       :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       (general_linear_topology (adele_ring k) (adele_topology k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_ADELE_RING) THEN
    ASM_REWRITE_TAC[topological_ring];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC `(f:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                 ->complex) o
              (\x:(((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
                 ring_matrix_mul (adele_ring k) x g)` THEN
  CONJ_TAC THENL
   [SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; right_translate; o_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `general_linear_topology (adele_ring k) (adele_topology k)
                :((((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                 topology` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`general_linear_group (adele_ring k)
       :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
    `general_linear_topology (adele_ring k) (adele_topology k)
       :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `general_linear_topology (adele_ring k) (adele_topology k)
       :((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `\x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. x`;
    `\x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
       (g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]
   CONTINUOUS_MAP_GROUP_MUL) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;

let ARCH_GL_INCL_AT_IN_GL = prove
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
    ASM_CASES_TAC `g = RESTRICTION (ring_carrier k) (cnj o (e:A->complex))` THEN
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
              RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w)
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
   [MP_TAC(ISPECL [`complex_ring`; `(c:complex^2^2)$1$1`; `(c:complex^2^2)$1$2`;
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
   [X_GEN_TAC `x:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    UNDISCH_TAC `(c:complex^2^2)$1$1 * c$2$2 - c$1$2 * c$2$1 = Cx(&1)` THEN
    UNDISCH_TAC
     `cnj((c:complex^2^2)$1$1) * cnj(c$2$2) - cnj(c$1$2) * cnj(c$2$1) = Cx(&1)`
         THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN CONV_TAC COMPLEX_RING;
    SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_0; RING_1; RING_NEG_0;
             RING_ADD_RZERO]]);;
