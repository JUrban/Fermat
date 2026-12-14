(* ========================================================================= *)
(* Langlands-Tunnell, the annihilator: the cut-off of the left Casimir       *)
(* operator of an element of the                                             *)
(* archimedean algebra of a number field.                                    *)
(*                                                                           *)
(* ANN_ARCH_CASIMIR_CUTOFF: for a number field k, an infinite place w and fa *)
(* in cbd_arch_algebra k (cbd_ktypes k), the function that is                *)
(* arch_left_casimir k w fa on GL2 of the infinite adeles and 0 off it is in *)
(* the algebra again; it is arch_bi_invariant if fa is; and over a field     *)
(* without real places it is a factor that the companion accepts             *)
(* (cbd_arch_accepted) if fa is one.                                         *)
(* ANN_ARCH_CASIMIR_TENSOR: over a field without real places the left        *)
(* Casimir operator at v of a pure tensor of smooth, compactly supported,    *)
(* U(2) bi-invariant functions is the pure tensor with local_casimir_hol     *)
(* applied to the factor at v.                                               *)
(*                                                                           *)
(* The route. GI = GL2 of the infinite adeles, x + s u = cbd_ann_line.       *)
(* (1) cbd_ann_smooth k is the union of the classes of is_arch_test_factor   *)
(* (closed under the derivatives along lines, members continuous); a test    *)
(* factor is a member of compact support. Members are differentiable in the  *)
(* sense of Frechet on planes (continuous partial derivatives), which gives  *)
(* the chain rule along curves, the linearity of the derivative in the       *)
(* direction and the symmetry of second derivatives. The class is closed     *)
(* under sums, products, the coordinate functions and left translations.     *)
(* (2) The derivative of q along the flow t |-> incl(m(-t)) x of             *)
(* arch_left_casimir is minus the derivative in the direction U(X) x at x    *)
(* (cbd_ann_nabla; X the generator, U = cbd_ann_unit), which is a sum of     *)
(* coordinate functions times derivatives in fixed directions: the left      *)
(* Casimir operator of a member is a member, with the same support.          *)
(* (3) The fields nabla satisfy the commutation relations of gl2 (symmetry   *)
(* of second derivatives), the Casimir element is fixed by conjugation (an   *)
(* identity of polynomials), so the operator commutes with the left          *)
(* translations by GL2 at w; it commutes with right translations and with    *)
(* the left translations at the other places by its form. Hence the          *)
(* bi-finite type and the bi-invariance are kept.                            *)
(* (4) For a pure tensor the flows at v move the factor at v alone; for a    *)
(* U(2) bi-invariant function on GL2(C) the left operator is the right       *)
(* holomorphic one by transposition (the argument of                         *)
(* CR_ARCH_LEFT_CASIMIR_COMPLEX_GEN, cbd_real_adelic.ml, read on GL2(C)).    *)
(*                                                                           *)
(* Eight auxiliary constants (cbd_ann_line, cbd_ann_dd, cbd_ann_smooth,      *)
(* cbd_ann_unit, cbd_ann_ld, cbd_ann_nabla, cbd_ann_del, cbd_ann_rd), three  *)
(* general lemmas in the first section. The file uses LS_ARCH_TENSOR         *)
(* (FLT/cbd_split_tensors.ml). The file sets type_invention_error off        *)
(* before every needs line and on for its own text, pins the numeral         *)
(* priorities after the needs lines and restores the interface at the end.   *)
(* ========================================================================= *)
(* Pruned for this repository: 147 of 148 theorems of this file are kept.    *)

let cbd_ann_cutoff_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_ann_defs.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/casimirtranslate.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_adelic.ml";;
(* LS_ARCH_TENSOR.                                                           *)
type_invention_error := false;;
needs "FLT/cbd_split_tensors.ml";;
type_invention_error := true;;

let cbd_ann_cutoff_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The ring tactic after renaming the bound variables canonically: the       *)
(* atoms of the identities below contain abstractions, and atoms that are    *)
(* equal up to the names of bound variables must be one atom.                *)

let CBDANN8_RING_TAC =
  CONV_TAC CR_ADELIC_ALPHA_NORM_CONV THEN CONV_TAC COMPLEX_RING;;

(* An abbreviation, for this file only (removed at the end), of the type of  *)
(* the matrices of GL2 of the infinite adeles of a field on the type A.      *)

new_type_abbrev("ann8_gl",`:((A->complex)->complex)^2^2`);;

(* ========================================================================= *)
(* The auxiliary constants.                                                  *)
(* ========================================================================= *)

(* The matrix x + s u over the infinite adeles (the term lin of              *)
(* is_arch_test_factor).                                                     *)

let cbd_ann_line = new_definition
 `cbd_ann_line (k:A ring) (x:ann8_gl) (u:ann8_gl) (s:real) =
    ((lambda i j. RESTRICTION (complex_embeddings k)
                    (\e. (x$i$j) e + Cx s * (u$i$j) e)):ann8_gl)`;;

(* The derivative of q in the direction u, as a function of the point.       *)

let cbd_ann_dd = new_definition
 `cbd_ann_dd (k:A ring) (u:ann8_gl) (q:ann8_gl->complex) =
    \x:ann8_gl. vector_derivative
                  (\t:real^1. q(cbd_ann_line k x u (drop t)))
                  (at (lift(&0)))`;;

(* The smooth functions on GL2 of the infinite adeles in the sense of        *)
(* is_arch_test_factor: the members of a class of continuous functions that  *)
(* is closed under the derivatives in the directions of the matrices over    *)
(* the infinite adeles.                                                      *)

let cbd_ann_smooth = new_definition
 `cbd_ann_smooth (k:A ring) =
    {q:ann8_gl->complex |
     ?d. q IN d /\
         !q. q IN d
             ==> continuous_map
                  (general_linear_topology (infinite_adele_ring k)
                     (infinite_adele_topology k),euclidean) q /\
                 !u. ring_matrix (infinite_adele_ring k) u
                     ==> (!x. x IN group_carrier
                                 (general_linear_group(infinite_adele_ring k))
                              ==> (\t:real^1. q(cbd_ann_line k x u (drop t)))
                                  differentiable (at (lift(&0)))) /\
                         cbd_ann_dd k u q IN d}`;;

(* The matrix over the infinite adeles with the complex matrix c at the      *)
(* embedding of the place w, its conjugate at the conjugate embedding and 0  *)
(* at the other embeddings.                                                  *)

let cbd_ann_unit = new_definition
 `cbd_ann_unit (k:A ring) (w:A->real) (c:complex^2^2) =
    ((lambda i j.
        RESTRICTION (complex_embeddings k)
          (\s. if s = infinite_place_embedding k w then c$i$j
               else if s = RESTRICTION (ring_carrier k)
                             (cnj o infinite_place_embedding k w)
               then cnj(c$i$j)
               else Cx(&0))):ann8_gl)`;;

(* The left derivative along the flow fl at the place w (the operator ld of  *)
(* arch_left_casimir).                                                       *)

let cbd_ann_ld = new_definition
 `cbd_ann_ld (k:A ring) (w:A->real) (fl:real->complex^2^2)
     (q:ann8_gl->complex) =
    \x:ann8_gl.
       if (\t:real^1. q(ring_matrix_mul (infinite_adele_ring k)
                         (arch_inf_gl_incl_at k w (fl(--(drop t)))) x))
          differentiable (at (lift(&0)))
       then vector_derivative
              (\t:real^1. q(ring_matrix_mul (infinite_adele_ring k)
                             (arch_inf_gl_incl_at k w (fl(--(drop t)))) x))
              (at (lift(&0)))
       else Cx(&0)`;;

(* The derivative of q at x in the direction of (the matrix c at w) times x: *)
(* the vector field of the left multiplication by the one-parameter group of *)
(* c at the place w.                                                         *)

let cbd_ann_nabla = new_definition
 `cbd_ann_nabla (k:A ring) (w:A->real) (c:complex^2^2)
     (q:ann8_gl->complex) =
    \x:ann8_gl. cbd_ann_dd k
                  (ring_matrix_mul (infinite_adele_ring k)
                     (cbd_ann_unit k w c) x) q x`;;

(* Its complex linear part at a complex place.                               *)

let cbd_ann_del = new_definition
 `cbd_ann_del (k:A ring) (w:A->real) (c:complex^2^2)
     (q:ann8_gl->complex) =
    \x:ann8_gl.
       Cx(&1 / &2) *
       (cbd_ann_nabla k w c q x -
        ii * cbd_ann_nabla k w
               (ring_mat2 (ii * c$1$1) (ii * c$1$2)
                          (ii * c$2$1) (ii * c$2$2)) q x)`;;

(* The right derivative on the complex 2 x 2 matrices along a flow, 0 where  *)
(* it does not exist: the derivative used by local_casimir_hol.              *)

let cbd_ann_rd = new_definition
 `cbd_ann_rd (fl:real->complex^2^2) (q:complex^2^2->complex) =
    \x:complex^2^2.
       if (\t:real^1. q(ring_matrix_mul complex_ring x (fl(drop t))))
          differentiable (at (lift(&0)))
       then vector_derivative
              (\t:real^1. q(ring_matrix_mul complex_ring x (fl(drop t))))
              (at (lift(&0)))
       else Cx(&0)`;;

(* ========================================================================= *)
(* General lemmas (no notion of this proof).                                 *)
(* ========================================================================= *)

(* The set where finitely many continuous functions avoid a value is open.   *)

let OPEN_FORALL_FINITE_NE = prove
 (`!(t:C->bool) (f:C->real^M->real^N) (a:real^N).
     FINITE t /\ (!s. s IN t ==> (f s) continuous_on (:real^M))
     ==> open {p | !s. s IN t ==> ~(f s p = a)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{p:real^M | !s:C. s IN t ==> ~((f:C->real^M->real^N) s p = a)} =
    INTERS (IMAGE (\s. (:real^M) DIFF {p | p IN (:real^M) /\ f s p = a}) t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTERS_IMAGE] THEN SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTERS THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `s:C` THEN DISCH_TAC THEN REWRITE_TAC[GSYM closed] THEN
  MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_CONSTANT THEN
  ASM_SIMP_TAC[CLOSED_UNIV; ETA_AX]);;

(* The derivative of an affine complex function of a real variable.          *)

let HAS_VECTOR_DERIVATIVE_COMPLEX_AFFINE = prove
 (`!(a:complex) (b:complex) (z:real^1).
     ((\t:real^1. a + Cx(drop t) * b) has_vector_derivative b) (at z)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[has_vector_derivative; GSYM COMPLEX_CMUL] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o ABS_CONV)
   [GSYM VECTOR_ADD_LID] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN REWRITE_TAC[HAS_DERIVATIVE_CONST] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
  REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC);;

let COMPLEX_FUNCTION_SPAN_EQUIVARIANT = prove
 (`!(s:(X->complex)->bool) (mp:X->X) (c:complex) (d:X->bool).
     (!q. q IN s ==> !x. x IN d ==> q(mp x) = c * q x)
     ==> !f. f IN complex_function_span s
             ==> !x. x IN d ==> f(mp x) = c * f x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[complex_function_span; IN_ELIM_THM] THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `cs:num->complex`
   (X_CHOOSE_THEN `qs:num->X->complex` STRIP_ASSUME_TAC))) THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(qs:num->X->complex) i (mp x) = c * qs i x` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; CONV_TAC COMPLEX_RING]);;

(* ========================================================================= *)
(* A. Matrices over the infinite adeles by their entries at the embeddings.  *)
(* ========================================================================= *)

(* The embedding of an infinite place and its conjugate.                     *)

let CBDANN8_PLACE = prove
 (`!(k:A ring) (w:A->real).
     w IN infinite_places k
     ==> infinite_place_embedding k w IN complex_embeddings k /\
         RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w) IN
         complex_embeddings k /\
         (!s. s IN complex_embeddings k
              ==> (RESTRICTION (ring_carrier k) (cnj o s) =
                   infinite_place_embedding k w <=>
                   s = RESTRICTION (ring_carrier k)
                         (cnj o infinite_place_embedding k w)) /\
                  (RESTRICTION (ring_carrier k) (cnj o s) =
                   RESTRICTION (ring_carrier k)
                     (cnj o infinite_place_embedding k w) <=>
                   s = infinite_place_embedding k w)) /\
         (RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w) =
          infinite_place_embedding k w <=>
          w IN real_infinite_places k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
  ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->complex`]
      COMPLEX_EMBEDDINGS_CNJ_CNJ) THEN
    MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding (k:A ring) w`]
      COMPLEX_EMBEDDINGS_CNJ_CNJ) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding (k:A ring) w`]
      IN_REAL_INFINITE_PLACES_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ]]);;

(* The matrices over the infinite adeles: all entries, or those in range.    *)

let CBDANN8_MATRIX_ALL = prove
 (`!(k:A ring) (u:ann8_gl).
     (!i j. u$i$j IN ring_carrier(infinite_adele_ring k)) <=>
     ring_matrix (infinite_adele_ring k) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN EQ_TAC THENL
   [SIMP_TAC[]; DISCH_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  MP_TAC(ISPEC `i:num` (INST_TYPE
   [`:2`,`:N`; `:((A->complex)->complex)^2`,`:A`] FINITE_INDEX_INRANGE)) THEN
  MP_TAC(ISPEC `j:num` (INST_TYPE
   [`:2`,`:N`; `:(A->complex)->complex`,`:A`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `i':num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* Two matrices are equal if their entries agree at every embedding.         *)

let CBDANN8_MATRIX_EQ = prove
 (`!(k:A ring) (a:ann8_gl) (b:ann8_gl).
     ring_matrix (infinite_adele_ring k) a /\
     ring_matrix (infinite_adele_ring k) b /\
     (!i j s. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
              s IN complex_embeddings k
              ==> (a$i$j) s = (b$i$j) s)
     ==> a = b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC INFINITE_ADELE_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[]);;

(* The entries of a point of a line, of a unit matrix, of the inclusion at   *)
(* a place and of a product.                                                 *)

let CBDANN8_LINE_ENTRY = prove
 (`!(k:A ring) (x:ann8_gl) (u:ann8_gl) (t:real) i j s.
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ s IN complex_embeddings k
     ==> ((cbd_ann_line k x u t)$i$j) s = (x$i$j) s + Cx t * (u$i$j) s`,
  SIMP_TAC[cbd_ann_line; LAMBDA_BETA; DIMINDEX_2; RESTRICTION]);;

let CBDANN8_UNIT_ENTRY = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) i j s.
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ s IN complex_embeddings k
     ==> ((cbd_ann_unit k w c)$i$j) s =
         if s = infinite_place_embedding k w then c$i$j
         else if s = RESTRICTION (ring_carrier k)
                       (cnj o infinite_place_embedding k w)
         then cnj(c$i$j)
         else Cx(&0)`,
  SIMP_TAC[cbd_ann_unit; LAMBDA_BETA; DIMINDEX_2; RESTRICTION]);;

let CBDANN8_INCL_ENTRY = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) i j s.
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ s IN complex_embeddings k
     ==> ((arch_inf_gl_incl_at k w c)$i$j) s =
         if s = infinite_place_embedding k w then c$i$j
         else if s = RESTRICTION (ring_carrier k)
                       (cnj o infinite_place_embedding k w)
         then cnj(c$i$j)
         else if i = j then Cx(&1) else Cx(&0)`,
  SIMP_TAC[arch_inf_gl_incl_at; arch_gl_incl_at; LAMBDA_BETA; DIMINDEX_2;
           RESTRICTION]);;

let CBDANN8_MUL_ENTRY = prove
 (`!(k:A ring) (a:ann8_gl) (b:ann8_gl) i j s.
     ring_matrix (infinite_adele_ring k) a /\
     ring_matrix (infinite_adele_ring k) b /\
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ s IN complex_embeddings k
     ==> ((ring_matrix_mul (infinite_adele_ring k) a b)$i$j) s =
         (a$i$1) s * (b$1$j) s + (a$i$2) s * (b$2$j) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\(a:ann8_gl) (b:ann8_gl).
        ((lambda i j. RESTRICTION (complex_embeddings (k:A ring))
            (\e. (a$i$1) e * (b$1$j) e + (a$i$2) e * (b$2$j) e)):ann8_gl)`]
   INFINITE_ADELE_RING_MATRIX_MUL_EXPLICIT) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:ann8_gl`; `b:ann8_gl`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RESTRICTION]);;

(* The points of a line, the unit matrices and the inclusions are matrices   *)
(* over the infinite adeles.                                                 *)

let CBDANN8_LINE_MATRIX = prove
 (`!(k:A ring) (x:ann8_gl) (u:ann8_gl) (t:real).
     ring_matrix (infinite_adele_ring k) x /\
     ring_matrix (infinite_adele_ring k) u
     ==> ring_matrix (infinite_adele_ring k) (cbd_ann_line k x u t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[cbd_ann_line; LAMBDA_BETA; DIMINDEX_2;
               RESTRICTION_IN_INFINITE_ADELES] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(x:ann8_gl)$i$j`; `s:A->complex`]
    INFINITE_ADELE_CNJ) THEN
  MP_TAC(ISPECL [`k:A ring`; `(u:ann8_gl)$i$j`; `s:A->complex`]
    INFINITE_ADELE_CNJ) THEN
  ASM_SIMP_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX]);;

let CBDANN8_UNIT_MATRIX = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2).
     w IN infinite_places k /\
     (w IN real_infinite_places k ==> !i j. real(c$i$j))
     ==> ring_matrix (infinite_adele_ring k) (cbd_ann_unit k w c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN8_PLACE) THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[cbd_ann_unit; LAMBDA_BETA; DIMINDEX_2;
               RESTRICTION_IN_INFINITE_ADELES] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `s = infinite_place_embedding (k:A ring) w` THEN
  ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[REAL_CNJ];
    COND_CASES_TAC THEN REWRITE_TAC[CNJ_CNJ; CNJ_CX]]);;

let CBDANN8_INCL_MATRIX = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2).
     w IN infinite_places k /\
     (w IN real_infinite_places k ==> !i j. real(c$i$j))
     ==> ring_matrix (infinite_adele_ring k) (arch_inf_gl_incl_at k w c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN8_PLACE) THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[arch_inf_gl_incl_at; arch_gl_incl_at; LAMBDA_BETA;
               DIMINDEX_2; RESTRICTION_IN_INFINITE_ADELES] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `s = infinite_place_embedding (k:A ring) w` THEN
  ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[REAL_CNJ];
    REPEAT(COND_CASES_TAC THEN REWRITE_TAC[CNJ_CNJ; CNJ_CX])]);;

(* The determinant of the conjugate matrix.                                  *)

let COMPLEX_RING_MATRIX_DET_CNJ = prove
 (`!c:complex^2^2.
     ring_matrix_det complex_ring ((lambda i j. cnj(c$i$j)):complex^2^2) =
     cnj(ring_matrix_det complex_ring c)`,
  REWRITE_TAC[FORALL_RING_MAT2] THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `((lambda i j. cnj((ring_mat2 a b c d:complex^2^2)$i$j)):complex^2^2) =
    ring_mat2 (cnj a) (cnj b) (cnj c) (cnj d)`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
             RING_MAT2_COMPONENT];
    REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; CNJ_SUB; CNJ_MUL]]);;

(* The inclusion of an invertible matrix is in GL2 of the infinite adeles.   *)

let CBDANN8_INCL_GL = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2).
     w IN infinite_places k /\
     (w IN real_infinite_places k ==> !i j. real(c$i$j)) /\
     ~(ring_matrix_det complex_ring c = Cx(&0))
     ==> arch_inf_gl_incl_at k w c IN
         group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE] THEN
  ASM_SIMP_TAC[CBDANN8_INCL_MATRIX; ARCH_INF_GL_INCL_AT_COMPONENT] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_CNJ; CNJ_EQ_0; RING_MATRIX_DET_1;
                  COMPLEX_RING_CLAUSES] THEN
  CBDANN8_RING_TAC);;

(* Identities of matrices over the infinite adeles, by their entries.        *)

let CBDANN8_ONE_ENTRY = prove
 (`!(k:A ring) i j s.
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ s IN complex_embeddings k
     ==> (((ring_matrix_1 (infinite_adele_ring k)):ann8_gl)$i$j) s =
         if i = j then Cx(&1) else Cx(&0)`,
  SIMP_TAC[RING_MATRIX_1_COMPONENT; DIMINDEX_2; INFINITE_ADELE_RING] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RESTRICTION]);;

let CBDANN8_REAL_MAT2 = prove
 (`!a b c d:complex.
     real a /\ real b /\ real c /\ real d
     ==> !i j. real((ring_mat2 a b c d:complex^2^2)$i$j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `i:num` (INST_TYPE
   [`:2`,`:N`; `:complex^2`,`:A`] FINITE_INDEX_INRANGE)) THEN
  MP_TAC(ISPEC `j:num` (INST_TYPE
   [`:2`,`:N`; `:complex`,`:A`] FINITE_INDEX_INRANGE)) THEN
  REWRITE_TAC[DIMINDEX_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `i':num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(i' = 1 \/ i' = 2) /\ (j' = 1 \/ j' = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT]);;

(* The tactic: reduce an equation of matrices to their entries at an         *)
(* embedding and rewrite the entries. First the unit matrices and the       *)
(* inclusions that occur are shown to be matrices over the ring (the         *)
(* simplifier nests conditional rewrites three deep only).                   *)

let CBDANN8_GEN_MATRIX_TAC =
  let is_gen t =
    try let h,args = strip_comb t in
        length args = 3 &&
        mem (fst(dest_const h)) ["cbd_ann_unit"; "arch_inf_gl_incl_at"]
    with Failure _ -> false in
  fun (asl,w) ->
    MAP_EVERY (fun t ->
      TRY(SUBGOAL_THEN
           (vsubst [t,`m:ann8_gl`]
             `ring_matrix (infinite_adele_ring (k:A ring)) (m:ann8_gl)`)
           ASSUME_TAC THENL
           [ASM_SIMP_TAC[CBDANN8_UNIT_MATRIX; CBDANN8_INCL_MATRIX] THEN
            NO_TAC;
            ALL_TAC]))
     (setify Term.(<=) (find_terms is_gen w)) (asl,w);;

let CBDANN8_ENTRIES_TAC ths =
  let mems = [RING_MATRIX_MUL; RING_MATRIX_1; CBDANN8_LINE_MATRIX;
              CBDANN8_UNIT_MATRIX; CBDANN8_INCL_MATRIX] in
  CBDANN8_GEN_MATRIX_TAC THEN
  MATCH_MP_TAC CBDANN8_MATRIX_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC(mems @ ths) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC([CBDANN8_MUL_ENTRY; CBDANN8_LINE_ENTRY; CBDANN8_UNIT_ENTRY;
                CBDANN8_INCL_ENTRY; CBDANN8_ONE_ENTRY; ARITH] @ mems @ ths);;

(* The entries of a matrix admissible at the place are real at a real place: *)
(* the goals w IN real_infinite_places k ==> real ... (the simplifier nests  *)
(* conditional rewrites three deep only, so this is done by hand).           *)

let CBDANN8_REAL_TAC =
  TRY(MATCH_MP_TAC CBDANN8_REAL_MAT2) THEN REPEAT CONJ_TAC THEN
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC REAL_CX;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    MATCH_MP_TAC REAL_NEG;
    MATCH_MP_TAC REAL_INV;
    MATCH_MP_TAC REAL_ADD THEN CONJ_TAC;
    MATCH_MP_TAC REAL_SUB THEN CONJ_TAC;
    MATCH_MP_TAC REAL_MUL THEN CONJ_TAC]);;

let CBDANN8_ADM_TAC =
  DISCH_THEN(fun wr ->
    ASSUME_TAC wr THEN
    RULE_ASSUM_TAC(fun th -> try MP th wr with Failure _ -> th)) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC o
           check (is_conj o concl))) THEN
  CBDANN8_REAL_TAC;;

let CBDANN8_LINE_0 = prove
 (`!(k:A ring) (x:ann8_gl) (u:ann8_gl).
     ring_matrix (infinite_adele_ring k) x /\
     ring_matrix (infinite_adele_ring k) u
     ==> cbd_ann_line k x u (&0) = x`,
  REPEAT STRIP_TAC THEN CBDANN8_ENTRIES_TAC [] THEN CBDANN8_RING_TAC);;

let CBDANN8_PLANE_SHIFT = prove
 (`!(k:A ring) (x:ann8_gl) (u:ann8_gl) (v:ann8_gl) (a:real) (b:real) (t:real).
     ring_matrix (infinite_adele_ring k) x /\
     ring_matrix (infinite_adele_ring k) u /\
     ring_matrix (infinite_adele_ring k) v
     ==> cbd_ann_line k (cbd_ann_line k x u (a + t)) v b =
         cbd_ann_line k (cbd_ann_line k (cbd_ann_line k x u a) v b) u t /\
         cbd_ann_line k (cbd_ann_line k x u a) v (b + t) =
         cbd_ann_line k (cbd_ann_line k (cbd_ann_line k x u a) v b) v t`,
  REPEAT STRIP_TAC THEN CBDANN8_ENTRIES_TAC [] THEN
  REWRITE_TAC[CX_ADD] THEN CBDANN8_RING_TAC);;

let CBDANN8_MUL_LINE = prove
 (`!(k:A ring) (x:ann8_gl) (y:ann8_gl) (u:ann8_gl) (t:real).
     ring_matrix (infinite_adele_ring k) x /\
     ring_matrix (infinite_adele_ring k) y /\
     ring_matrix (infinite_adele_ring k) u
     ==> ring_matrix_mul (infinite_adele_ring k) (cbd_ann_line k y u t) x =
         cbd_ann_line k (ring_matrix_mul (infinite_adele_ring k) y x)
                        (ring_matrix_mul (infinite_adele_ring k) u x) t /\
         ring_matrix_mul (infinite_adele_ring k) x (cbd_ann_line k y u t) =
         cbd_ann_line k (ring_matrix_mul (infinite_adele_ring k) x y)
                        (ring_matrix_mul (infinite_adele_ring k) x u) t`,
  REPEAT STRIP_TAC THEN CBDANN8_ENTRIES_TAC [] THEN CBDANN8_RING_TAC);;

(* The inclusion of 1 + a c1 + b c2 is a point of the plane through 1.       *)

let CBDANN8_INCL_LINE = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (c1:complex^2^2) (c2:complex^2^2)
    (a:real) (b:real).
     w IN infinite_places k /\
     (w IN real_infinite_places k ==> !i j. real(c$i$j)) /\
     (w IN real_infinite_places k ==> !i j. real(c1$i$j)) /\
     (w IN real_infinite_places k ==> !i j. real(c2$i$j)) /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> c$i$j = (if i = j then Cx(&1) else Cx(&0)) +
                        Cx a * c1$i$j + Cx b * c2$i$j)
     ==> arch_inf_gl_incl_at k w c =
         cbd_ann_line k
           (cbd_ann_line k (ring_matrix_1 (infinite_adele_ring k))
                           (cbd_ann_unit k w c1) a)
           (cbd_ann_unit k w c2) b`,
  REPEAT STRIP_TAC THEN CBDANN8_ENTRIES_TAC [] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX]) THEN
  CBDANN8_RING_TAC);;

(* Products of unit matrices and inclusions, applied to a matrix.            *)

let CBDANN8_UNIT_MUL = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (c':complex^2^2)
    (c'':complex^2^2) (x:ann8_gl).
     w IN infinite_places k /\
     (w IN real_infinite_places k ==> !i j. real(c$i$j)) /\
     (w IN real_infinite_places k ==> !i j. real(c'$i$j)) /\
     (w IN real_infinite_places k ==> !i j. real(c''$i$j)) /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> c''$i$j = c$i$1 * c'$1$j + c$i$2 * c'$2$j) /\
     ring_matrix (infinite_adele_ring k) x
     ==> ring_matrix_mul (infinite_adele_ring k) (cbd_ann_unit k w c)
           (ring_matrix_mul (infinite_adele_ring k) (cbd_ann_unit k w c') x) =
         ring_matrix_mul (infinite_adele_ring k) (cbd_ann_unit k w c'') x`,
  REPEAT STRIP_TAC THEN CBDANN8_ENTRIES_TAC [] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[CNJ_ADD; CNJ_MUL]) THEN
  CBDANN8_RING_TAC);;

let CBDANN8_INCL_MUL = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (c':complex^2^2)
    (c'':complex^2^2) (x:ann8_gl).
     w IN infinite_places k /\
     (w IN real_infinite_places k ==> !i j. real(c$i$j)) /\
     (w IN real_infinite_places k ==> !i j. real(c'$i$j)) /\
     (w IN real_infinite_places k ==> !i j. real(c''$i$j)) /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> c''$i$j = c$i$1 * c'$1$j + c$i$2 * c'$2$j) /\
     ring_matrix (infinite_adele_ring k) x
     ==> ring_matrix_mul (infinite_adele_ring k) (arch_inf_gl_incl_at k w c)
           (ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k w c') x) =
         ring_matrix_mul (infinite_adele_ring k)
           (arch_inf_gl_incl_at k w c'') x`,
  REPEAT STRIP_TAC THEN CBDANN8_ENTRIES_TAC [] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[CNJ_ADD; CNJ_MUL; ARITH]) THEN
  CBDANN8_RING_TAC);;

(* If m c = c' m then the inclusion of m carries the direction of c at x to  *)
(* the direction of c' at its image.                                         *)

let CBDANN8_INCL_UNIT_MUL = prove
 (`!(k:A ring) (w:A->real) (m:complex^2^2) (c:complex^2^2) (c':complex^2^2)
    (x:ann8_gl).
     w IN infinite_places k /\
     (w IN real_infinite_places k ==> !i j. real(m$i$j)) /\
     (w IN real_infinite_places k ==> !i j. real(c$i$j)) /\
     (w IN real_infinite_places k ==> !i j. real(c'$i$j)) /\
     ring_matrix (infinite_adele_ring k) x /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> m$i$1 * c$1$j + m$i$2 * c$2$j =
                c'$i$1 * m$1$j + c'$i$2 * m$2$j)
     ==> ring_matrix_mul (infinite_adele_ring k) (arch_inf_gl_incl_at k w m)
           (ring_matrix_mul (infinite_adele_ring k) (cbd_ann_unit k w c) x) =
         ring_matrix_mul (infinite_adele_ring k) (cbd_ann_unit k w c')
           (ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k w m) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CBDANN8_ENTRIES_TAC [] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`i:num`; `1`] th) THEN MP_TAC(SPECL [`i:num`; `2`] th)) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(fun th2 -> DISCH_THEN(fun th1 ->
    MAP_EVERY (fun th ->
      MP_TAC th THEN
      MP_TAC(REWRITE_RULE[CNJ_ADD; CNJ_MUL] (AP_TERM `cnj` th)))
     [th1; th2])) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[CNJ_ADD; CNJ_MUL; ARITH]) THEN
  CBDANN8_RING_TAC);;

(* ========================================================================= *)
(* B. The topology of GL2 of the infinite adeles by the entries.             *)
(* ========================================================================= *)

let CBDANN8_IN_GL = prove
 (`!(k:A ring) (y:ann8_gl).
     y IN group_carrier(general_linear_group(infinite_adele_ring k)) <=>
     ring_matrix (infinite_adele_ring k) y /\
     !s. s IN complex_embeddings k
         ==> ~((y$1$1) s * (y$2$2) s - (y$1$2) s * (y$2$1) s = Cx(&0))`,
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE; CR_MATRIX_DET_2] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH]);;

(* A map into GL2 of the infinite adeles is continuous if its entries at     *)
(* the embeddings are (the entries of the inverse are quotients by the       *)
(* determinant).                                                             *)

let CBDANN8_CONTINUOUS_MAP_INTO_GL = prove
 (`!(k:A ring) (tp:B topology) (f:B->ann8_gl).
     (!y. y IN topspace tp
          ==> f y IN
              group_carrier(general_linear_group(infinite_adele_ring k))) /\
     (!i j s. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
              s IN complex_embeddings k
              ==> continuous_map (tp,euclidean) (\y. ((f y)$i$j) s))
     ==> continuous_map
          (tp,general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tp:B topology`; `infinite_adele_ring (k:A ring)`;
                 `infinite_adele_topology (k:A ring)`; `f:B->ann8_gl`]
    CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY) THEN
  REWRITE_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[DIMINDEX_2] THEN
  REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES] THEN
  SUBGOAL_THEN
   `!y:B. y IN topspace tp
          ==> ring_matrix (infinite_adele_ring (k:A ring)) ((f y):ann8_gl) /\
              !s. s IN complex_embeddings k
                  ==> ~(((f y)$1$1) s * ((f y)$2$2) s -
                        ((f y)$1$2) s * ((f y)$2$1) s = Cx(&0))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM CBDANN8_IN_GL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN complex_embeddings (k:A ring)
        ==> continuous_map (tp,euclidean)
             (\y:B. inv((((f y):ann8_gl)$1$1) s * ((f y)$2$2) s -
                        ((f y)$1$2) s * ((f y)$2$1) s))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_INV THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ARITH];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix (infinite_adele_ring (k:A ring)) ((f:B->ann8_gl) y)`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`; `(f:B->ann8_gl) y`]
      RING_MATRIX_INV) THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`1 <= i`; `i <= 2`; `1 <= j`; `j <= 2`] THEN
    ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\y:B. inv((((f y):ann8_gl)$1$1) (s:A->complex) * ((f y)$2$2) s -
              ((f y)$1$2) s * ((f y)$2$1) s) *
          (if i = 1
           then if j = 1 then ((f y)$2$2) s else --(((f y)$1$2) s)
           else if j = 1 then --(((f y)$2$1) s) else ((f y)$1$1) s)` THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  REWRITE_TAC[ARITH] THEN
  (CONJ_TAC THENL
    [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
     MP_TAC(ISPECL [`k:A ring`; `(f:B->ann8_gl) y`; `s:A->complex`]
       GL_INFINITE_ADELE_INVERSE_ENTRIES) THEN
     ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
     DISCH_THEN(fun th -> REWRITE_TAC[th]);
     MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
      [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     TRY(MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_NEG_EUCLIDEAN) THEN
     FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ARITH]]));;

(* Lines and planes through a point: the set of the parameters with the      *)
(* point in GL2 is open, and the parametrization is continuous on it.        *)

let CBDANN8_ENTRY_CONTINUOUS = prove
 (`(!a b c:complex.
      (\p:real^2. (a + Cx(p$1) * b) + Cx(p$2) * c) continuous_on (:real^2)) /\
   (!a b:complex. (\t:real^1. a + Cx(drop t) * b) continuous_on (:real^1))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  REPEAT(MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC) THEN
  TRY(MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC) THEN
  TRY(MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID])
  THEN REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_CX_LIFT] THEN
  MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT THEN
  REWRITE_TAC[DIMINDEX_2] THEN ARITH_TAC);;

let CBDANN8_PLANE_OPEN = prove
 (`!(k:A ring) (x:ann8_gl) (u:ann8_gl) (v:ann8_gl).
     number_field k /\
     ring_matrix (infinite_adele_ring k) x /\
     ring_matrix (infinite_adele_ring k) u /\
     ring_matrix (infinite_adele_ring k) v
     ==> open {p:real^2 |
               cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2) IN
               group_carrier(general_linear_group(infinite_adele_ring k))} /\
         open {t:real^1 |
               cbd_ann_line k x u (drop t) IN
               group_carrier(general_linear_group(infinite_adele_ring k))}`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CBDANN8_IN_GL; CBDANN8_LINE_MATRIX] THEN
  MATCH_MP_TAC OPEN_FORALL_FINITE_NE THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CBDANN8_LINE_ENTRY; ARITH] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
  REWRITE_TAC[CBDANN8_ENTRY_CONTINUOUS]);;

let CBDANN8_PLANE_CONTINUOUS = prove
 (`!(k:A ring) (x:ann8_gl) (u:ann8_gl) (v:ann8_gl).
     ring_matrix (infinite_adele_ring k) x /\
     ring_matrix (infinite_adele_ring k) u /\
     ring_matrix (infinite_adele_ring k) v
     ==> continuous_map
          (subtopology euclidean
            {p:real^2 |
             cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2) IN
             group_carrier(general_linear_group(infinite_adele_ring k))},
           general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k))
          (\p. cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2)) /\
         continuous_map
          (subtopology euclidean
            {t:real^1 |
             cbd_ann_line k x u (drop t) IN
             group_carrier(general_linear_group(infinite_adele_ring k))},
           general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k))
          (\t. cbd_ann_line k x u (drop t))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_CONTINUOUS_MAP_INTO_GL THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CBDANN8_LINE_ENTRY; CONTINUOUS_MAP_EUCLIDEAN] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THENL
   [EXISTS_TAC `(:real^2)`; EXISTS_TAC `(:real^1)`] THEN
  REWRITE_TAC[SUBSET_UNIV; CBDANN8_ENTRY_CONTINUOUS]);;

(* ========================================================================= *)
(* C. The class of the smooth functions.                                     *)
(* ========================================================================= *)

(* A test factor is a smooth function of compact support.                    *)

let CBDANN8_TEST_FACTOR = prove
 (`!(k:A ring) (fa:ann8_gl->complex).
     is_arch_test_factor k fa <=>
     fa IN cbd_ann_smooth k /\
     ?c. compact_in (general_linear_topology (infinite_adele_ring k)
                       (infinite_adele_topology k)) c /\
         !x. x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
             ~(x IN c)
             ==> fa x = Cx(&0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_arch_test_factor; cbd_ann_smooth; cbd_ann_dd; cbd_ann_line;
              IN_ELIM_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; CBDANN8_MATRIX_ALL]);;

(* The class itself has the properties of its definition.                    *)

let CBDANN8_SMOOTH = prove
 (`!(k:A ring) (q:ann8_gl->complex).
     q IN cbd_ann_smooth k
     ==> continuous_map
          (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k),euclidean) q /\
         !u. ring_matrix (infinite_adele_ring k) u
             ==> (!x. x IN group_carrier
                         (general_linear_group(infinite_adele_ring k))
                      ==> (\t:real^1. q(cbd_ann_line k x u (drop t)))
                          differentiable (at (lift(&0)))) /\
                 cbd_ann_dd k u q IN cbd_ann_smooth k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_ann_smooth; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(ann8_gl->complex)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `q:ann8_gl->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dir")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `u:ann8_gl` THEN DISCH_TAC THEN
  REMOVE_THEN "dir" (MP_TAC o SPEC `u:ann8_gl`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `d:(ann8_gl->complex)->bool` THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let CBDANN8_SMOOTH_HVD = prove
 (`!(k:A ring) (q:ann8_gl->complex) (u:ann8_gl) (x:ann8_gl).
     q IN cbd_ann_smooth k /\ ring_matrix (infinite_adele_ring k) u /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> ((\t:real^1. q(cbd_ann_line k x u (drop t))) has_vector_derivative
          cbd_ann_dd k u q x) (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:ann8_gl->complex`] CBDANN8_SMOOTH) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `u:ann8_gl` o CONJUNCT2) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:ann8_gl` o CONJUNCT1) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[cbd_ann_dd; VECTOR_DERIVATIVE_WORKS]);;

let CBDANN8_DD_UNIQUE = prove
 (`!(k:A ring) (q:ann8_gl->complex) (u:ann8_gl) (x:ann8_gl) (z:complex).
     ((\t:real^1. q(cbd_ann_line k x u (drop t))) has_vector_derivative z)
     (at (lift(&0)))
     ==> cbd_ann_dd k u q x = z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_ann_dd] THEN
  DISCH_THEN(ACCEPT_TAC o MATCH_MP VECTOR_DERIVATIVE_AT));;

(* A class that is closed under agreement on GL2 and has derivatives along   *)
(* lines in it consists of smooth functions.                                 *)

let CBDANN8_SMOOTH_INTRO = prove
 (`!(k:A ring) (d:(ann8_gl->complex)->bool).
     (!r. r IN d
          ==> continuous_map
               (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k),euclidean) r /\
              !u. ring_matrix (infinite_adele_ring k) u
                  ==> ?r'. r' IN d /\
                           !x. x IN group_carrier
                                 (general_linear_group(infinite_adele_ring k))
                               ==> ((\t:real^1.
                                       r(cbd_ann_line k x u (drop t)))
                                    has_vector_derivative r' x)
                                   (at (lift(&0)))) /\
     (!r r'. r IN d /\
             (!x. x IN group_carrier
                    (general_linear_group(infinite_adele_ring k))
                  ==> r' x = r x)
             ==> r' IN d)
     ==> d SUBSET cbd_ann_smooth k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mem") (LABEL_TAC "eq")) THEN
  REWRITE_TAC[SUBSET; cbd_ann_smooth; IN_ELIM_THM] THEN
  X_GEN_TAC `q:ann8_gl->complex` THEN DISCH_TAC THEN
  EXISTS_TAC `d:(ann8_gl->complex)->bool` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `r:ann8_gl->complex` THEN DISCH_TAC THEN
  USE_THEN "mem" (MP_TAC o SPEC `r:ann8_gl->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dir")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `u:ann8_gl` THEN DISCH_TAC THEN
  REMOVE_THEN "dir" (MP_TAC o SPEC `u:ann8_gl`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r':ann8_gl->complex` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE THEN
    EXISTS_TAC `(r':ann8_gl->complex) x` THEN ASM_SIMP_TAC[];
    USE_THEN "eq" MATCH_MP_TAC THEN EXISTS_TAC `r':ann8_gl->complex` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDANN8_DD_UNIQUE THEN ASM_SIMP_TAC[]]);;

(* The derivative along a line at a point of GL2 depends only on the values  *)
(* on GL2 (the line stays in GL2 near the point).                            *)

let CBDANN8_GL_MATRIX = prove
 (`!(k:A ring) (x:ann8_gl).
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> ring_matrix (infinite_adele_ring k) x`,
  SIMP_TAC[CBDANN8_IN_GL]);;

let CBDANN8_HVD_TRANSFER = prove
 (`!(k:A ring) (q:ann8_gl->complex) (r:ann8_gl->complex) (x:ann8_gl)
    (u:ann8_gl) (z:complex).
     number_field k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ring_matrix (infinite_adele_ring k) u /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> r y = q y) /\
     ((\t:real^1. q(cbd_ann_line k x u (drop t))) has_vector_derivative z)
     (at (lift(&0)))
     ==> ((\t:real^1. r(cbd_ann_line k x u (drop t))) has_vector_derivative z)
         (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  EXISTS_TAC
   `\t:real^1. (q:ann8_gl->complex)(cbd_ann_line (k:A ring) x u (drop t))` THEN
  EXISTS_TAC
   `{t:real^1 | cbd_ann_line (k:A ring) x u (drop t) IN
                group_carrier(general_linear_group(infinite_adele_ring k))}`
  THEN ASM_REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN
  ASM_SIMP_TAC[CBDANN8_PLANE_OPEN; CBDANN8_LINE_0]);;

(* The class is closed under agreement on GL2.                               *)

let CBDANN8_SMOOTH_EQ = prove
 (`!(k:A ring) (q:ann8_gl->complex) (r:ann8_gl->complex).
     number_field k /\ q IN cbd_ann_smooth k /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> r x = q x)
     ==> r IN cbd_ann_smooth k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{r:ann8_gl->complex |
      ?q. q IN cbd_ann_smooth (k:A ring) /\
          !x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> r x = q x}`] CBDANN8_SMOOTH_INTRO) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `q:ann8_gl->complex` THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `r1:ann8_gl->complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `q1:ann8_gl->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `q1:ann8_gl->complex`] CBDANN8_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `q1:ann8_gl->complex` THEN
      ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ALL_TAC] THEN
    X_GEN_TAC `u:ann8_gl` THEN DISCH_TAC THEN
    EXISTS_TAC `cbd_ann_dd (k:A ring) u q1` THEN CONJ_TAC THENL
     [EXISTS_TAC `cbd_ann_dd (k:A ring) u q1` THEN ASM_SIMP_TAC[];
      X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN
      MATCH_MP_TAC CBDANN8_HVD_TRANSFER THEN
      EXISTS_TAC `q1:ann8_gl->complex` THEN
      ASM_SIMP_TAC[CBDANN8_SMOOTH_HVD]];
    MAP_EVERY X_GEN_TAC [`r1:ann8_gl->complex`; `r2:ann8_gl->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `q1:ann8_gl->complex` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    EXISTS_TAC `q1:ann8_gl->complex` THEN ASM_SIMP_TAC[]]);;

(* A continuous function whose derivatives along lines agree on GL2 with     *)
(* smooth functions is smooth.                                               *)

let CBDANN8_SMOOTH_INTRO1 = prove
 (`!(k:A ring) (r:ann8_gl->complex).
     number_field k /\
     continuous_map
      (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k),euclidean) r /\
     (!u. ring_matrix (infinite_adele_ring k) u
          ==> ?r'. r' IN cbd_ann_smooth k /\
                   !x. x IN group_carrier
                         (general_linear_group(infinite_adele_ring k))
                       ==> ((\t:real^1. r(cbd_ann_line k x u (drop t)))
                            has_vector_derivative r' x) (at (lift(&0))))
     ==> r IN cbd_ann_smooth k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "der"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{r0:ann8_gl->complex |
      r0 IN cbd_ann_smooth (k:A ring) \/
      !x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> r0 x = (r:ann8_gl->complex) x}`] CBDANN8_SMOOTH_INTRO) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[]] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `r1:ann8_gl->complex` THEN STRIP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `r1:ann8_gl->complex`] CBDANN8_SMOOTH) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `u:ann8_gl` THEN DISCH_TAC THEN
      EXISTS_TAC `cbd_ann_dd (k:A ring) u r1` THEN
      ASM_SIMP_TAC[CBDANN8_SMOOTH_HVD];
      CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
        EXISTS_TAC `r:ann8_gl->complex` THEN
        ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
        ALL_TAC] THEN
      X_GEN_TAC `u:ann8_gl` THEN DISCH_TAC THEN
      USE_THEN "der" (MP_TAC o SPEC `u:ann8_gl`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `r':ann8_gl->complex` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `r':ann8_gl->complex` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN
      MATCH_MP_TAC CBDANN8_HVD_TRANSFER THEN
      EXISTS_TAC `r:ann8_gl->complex` THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`r1:ann8_gl->complex`; `r2:ann8_gl->complex`] THEN
    STRIP_TAC THENL
     [DISJ1_TAC THEN MATCH_MP_TAC CBDANN8_SMOOTH_EQ THEN
      EXISTS_TAC `r1:ann8_gl->complex` THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN ASM_SIMP_TAC[]]]);;

(* Constants and linear combinations.                                        *)

let CBDANN8_SMOOTH_CONST = prove
 (`!(k:A ring) (c:complex).
     number_field k ==> (\x:ann8_gl. c) IN cbd_ann_smooth k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{r:ann8_gl->complex |
      ?c:complex.
        !x. x IN group_carrier(general_linear_group
                                (infinite_adele_ring (k:A ring)))
            ==> r x = c}`] CBDANN8_SMOOTH_INTRO) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `c:complex` THEN REWRITE_TAC[]] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `r:ann8_gl->complex` THEN
    DISCH_THEN(X_CHOOSE_TAC `c1:complex`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x:ann8_gl. (c1:complex)` THEN
      ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                   CONTINUOUS_MAP_VECTOR_CONST];
      ALL_TAC] THEN
    X_GEN_TAC `u:ann8_gl` THEN DISCH_TAC THEN
    EXISTS_TAC `\x:ann8_gl. Cx(&0)` THEN CONJ_TAC THENL
     [EXISTS_TAC `Cx(&0)` THEN REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CBDANN8_HVD_TRANSFER THEN
    EXISTS_TAC `\x:ann8_gl. (c1:complex)` THEN
    ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST];
    MAP_EVERY X_GEN_TAC [`r1:ann8_gl->complex`; `r2:ann8_gl->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `c1:complex`) ASSUME_TAC) THEN
    EXISTS_TAC `c1:complex` THEN ASM_SIMP_TAC[]]);;

let CBDANN8_SMOOTH_LINCOMB = prove
 (`!(k:A ring) (a:complex) (b:complex) (q1:ann8_gl->complex)
    (q2:ann8_gl->complex).
     number_field k /\ q1 IN cbd_ann_smooth k /\ q2 IN cbd_ann_smooth k
     ==> (\x. a * q1 x + b * q2 x) IN cbd_ann_smooth k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{r:ann8_gl->complex |
      ?p1 p2. p1 IN cbd_ann_smooth (k:A ring) /\ p2 IN cbd_ann_smooth k /\
              !x. x IN group_carrier(general_linear_group
                                      (infinite_adele_ring k))
                  ==> r x = (a:complex) * p1 x + b * p2 x}`]
   CBDANN8_SMOOTH_INTRO) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`q1:ann8_gl->complex`; `q2:ann8_gl->complex`] THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `r:ann8_gl->complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `p1:ann8_gl->complex`
     (X_CHOOSE_THEN `p2:ann8_gl->complex` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `p1:ann8_gl->complex`] CBDANN8_SMOOTH) THEN
    MP_TAC(ISPECL [`k:A ring`; `p2:ann8_gl->complex`] CBDANN8_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `\x:ann8_gl. (a:complex) * (p1:ann8_gl->complex) x +
                              b * p2 x` THEN
      REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_COMPLEX_LMUL];
      ALL_TAC] THEN
    X_GEN_TAC `u:ann8_gl` THEN DISCH_TAC THEN
    EXISTS_TAC `\x:ann8_gl. (a:complex) * cbd_ann_dd (k:A ring) u p1 x +
                            b * cbd_ann_dd k u p2 x` THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`cbd_ann_dd (k:A ring) u p1`; `cbd_ann_dd (k:A ring) u p2`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CBDANN8_HVD_TRANSFER THEN
    EXISTS_TAC `\x:ann8_gl. (a:complex) * (p1:ann8_gl->complex) x +
                            b * p2 x` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC CR_ADELIC_HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
    ASM_SIMP_TAC[CBDANN8_SMOOTH_HVD];
    MAP_EVERY X_GEN_TAC [`r1:ann8_gl->complex`; `r2:ann8_gl->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `p1:ann8_gl->complex`
       (X_CHOOSE_THEN `p2:ann8_gl->complex` STRIP_ASSUME_TAC))
     ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`p1:ann8_gl->complex`; `p2:ann8_gl->complex`] THEN
    ASM_SIMP_TAC[]]);;

let CBDANN8_SMOOTH_ADD = prove
 (`!(k:A ring) (q1:ann8_gl->complex) (q2:ann8_gl->complex).
     number_field k /\ q1 IN cbd_ann_smooth k /\ q2 IN cbd_ann_smooth k
     ==> (\x. q1 x + q2 x) IN cbd_ann_smooth k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_SMOOTH_EQ THEN
  EXISTS_TAC `\x:ann8_gl. Cx(&1) * (q1:ann8_gl->complex) x +
                          Cx(&1) * q2 x` THEN
  ASM_SIMP_TAC[CBDANN8_SMOOTH_LINCOMB] THEN
  REPEAT STRIP_TAC THEN CBDANN8_RING_TAC);;

let CBDANN8_SMOOTH_CMUL = prove
 (`!(k:A ring) (c:complex) (q:ann8_gl->complex).
     number_field k /\ q IN cbd_ann_smooth k
     ==> (\x. c * q x) IN cbd_ann_smooth k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_SMOOTH_EQ THEN
  EXISTS_TAC `\x:ann8_gl. (c:complex) * (q:ann8_gl->complex) x +
                          Cx(&0) * q x` THEN
  ASM_SIMP_TAC[CBDANN8_SMOOTH_LINCOMB] THEN
  REPEAT STRIP_TAC THEN CBDANN8_RING_TAC);;

(* Products. The class is the least one that contains the products of smooth *)
(* functions and is closed under sums and under agreement on GL2.            *)

let CBDANN8_SMOOTH_MUL = prove
 (`!(k:A ring) (q1:ann8_gl->complex) (q2:ann8_gl->complex).
     number_field k /\ q1 IN cbd_ann_smooth k /\ q2 IN cbd_ann_smooth k
     ==> (\x. q1 x * q2 x) IN cbd_ann_smooth k`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `d = {r:ann8_gl->complex |
         !c. (!p1 p2. p1 IN cbd_ann_smooth (k:A ring) /\
                      p2 IN cbd_ann_smooth k
                      ==> (\x:ann8_gl. p1 x * p2 x) IN c) /\
             (!r1 r2. r1 IN c /\ r2 IN c
                      ==> (\x:ann8_gl. r1 x + r2 x) IN c) /\
             (!r1 r2. r1 IN c /\
                      (!x. x IN group_carrier
                             (general_linear_group(infinite_adele_ring k))
                           ==> r2 x = r1 x)
                      ==> r2 IN c)
             ==> r IN c}` THEN
  SUBGOAL_THEN
   `(!p1 p2. p1 IN cbd_ann_smooth (k:A ring) /\ p2 IN cbd_ann_smooth k
             ==> (\x:ann8_gl. p1 x * p2 x) IN d) /\
    (!r1 r2. r1 IN d /\ r2 IN d ==> (\x:ann8_gl. r1 x + r2 x) IN d) /\
    (!r1 r2. r1 IN d /\
             (!x. x IN group_carrier
                    (general_linear_group(infinite_adele_ring k))
                  ==> r2 x = r1 x)
             ==> r2 IN d) /\
    (!c. (!p1 p2. p1 IN cbd_ann_smooth (k:A ring) /\
                  p2 IN cbd_ann_smooth k
                  ==> (\x:ann8_gl. p1 x * p2 x) IN c) /\
         (!r1 r2. r1 IN c /\ r2 IN c
                  ==> (\x:ann8_gl. r1 x + r2 x) IN c) /\
         (!r1 r2. r1 IN c /\
                  (!x. x IN group_carrier
                         (general_linear_group(infinite_adele_ring k))
                       ==> r2 x = r1 x)
                  ==> r2 IN c)
         ==> !r. r IN d ==> r IN c)`
  (CONJUNCTS_THEN2 (LABEL_TAC "f1") (CONJUNCTS_THEN2 (LABEL_TAC "f2")
    (CONJUNCTS_THEN2 (LABEL_TAC "f3") (LABEL_TAC "f4")))) THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ETA_AX];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      X_GEN_TAC `c:(ann8_gl->complex)->bool` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      X_GEN_TAC `c:(ann8_gl->complex)->bool` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      EXISTS_TAC `r1:ann8_gl->complex` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      X_GEN_TAC `c:(ann8_gl->complex)->bool` THEN DISCH_TAC THEN
      X_GEN_TAC `r:ann8_gl->complex` THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `d SUBSET cbd_ann_smooth (k:A ring)` MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "f1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX]] THEN
  MATCH_MP_TAC CBDANN8_SMOOTH_INTRO THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "f3" ACCEPT_TAC] THEN
  X_GEN_TAC `r:ann8_gl->complex` THEN DISCH_TAC THEN
  USE_THEN "f4" (MP_TAC o SPEC
   `{r:ann8_gl->complex |
     r IN d /\
     continuous_map
      (general_linear_topology (infinite_adele_ring (k:A ring))
         (infinite_adele_topology k),euclidean) r /\
     !u. ring_matrix (infinite_adele_ring k) u
         ==> ?r'. r' IN d /\
                  !x. x IN group_carrier
                        (general_linear_group(infinite_adele_ring k))
                      ==> ((\t:real^1. r(cbd_ann_line k x u (drop t)))
                           has_vector_derivative r' x) (at (lift(&0)))}`) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `r:ann8_gl->complex`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p1:ann8_gl->complex`; `p2:ann8_gl->complex`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p1:ann8_gl->complex`] CBDANN8_SMOOTH) THEN
    MP_TAC(ISPECL [`k:A ring`; `p2:ann8_gl->complex`] CBDANN8_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "f1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    X_GEN_TAC `u:ann8_gl` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\x:ann8_gl. (p1:ann8_gl->complex) x * cbd_ann_dd (k:A ring) u p2 x +
                  cbd_ann_dd k u p1 x * p2 x` THEN
    CONJ_TAC THENL
     [USE_THEN "f2" MATCH_MP_TAC THEN CONJ_TAC THEN
      USE_THEN "f1" MATCH_MP_TAC THEN ASM_SIMP_TAC[ETA_AX];
      ALL_TAC] THEN
    X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
    MP_TAC(ISPECL
     [`( * ):complex->complex->complex`;
      `\t:real^1. (p1:ann8_gl->complex)(cbd_ann_line (k:A ring) x u (drop t))`;
      `\t:real^1. (p2:ann8_gl->complex)(cbd_ann_line (k:A ring) x u (drop t))`;
      `cbd_ann_dd (k:A ring) u p1 x`; `cbd_ann_dd (k:A ring) u p2 x`;
      `lift(&0)`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
    ASM_SIMP_TAC[CBDANN8_SMOOTH_HVD; BILINEAR_COMPLEX_MUL; LIFT_DROP;
                 CBDANN8_LINE_0];
    MAP_EVERY X_GEN_TAC [`r1:ann8_gl->complex`; `r2:ann8_gl->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1")))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d2")))) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "f2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    X_GEN_TAC `u:ann8_gl` THEN DISCH_TAC THEN
    REMOVE_THEN "d1" (MP_TAC o SPEC `u:ann8_gl`) THEN
    REMOVE_THEN "d2" (MP_TAC o SPEC `u:ann8_gl`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r4:ann8_gl->complex` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `r3:ann8_gl->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\x:ann8_gl. (r3:ann8_gl->complex) x + r4 x` THEN
    CONJ_TAC THENL
     [USE_THEN "f2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`r1:ann8_gl->complex`; `r2:ann8_gl->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1")))
     ASSUME_TAC) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "f3" MATCH_MP_TAC THEN EXISTS_TAC `r1:ann8_gl->complex` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `r1:ann8_gl->complex` THEN
      ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ALL_TAC] THEN
    X_GEN_TAC `u:ann8_gl` THEN DISCH_TAC THEN
    REMOVE_THEN "d1" (MP_TAC o SPEC `u:ann8_gl`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r3:ann8_gl->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `r3:ann8_gl->complex` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDANN8_HVD_TRANSFER THEN
    EXISTS_TAC `r1:ann8_gl->complex` THEN ASM_SIMP_TAC[]]);;

(* The coordinate functions, finite sums and left translations.              *)

let CBDANN8_COORD_CONTINUOUS = prove
 (`!(k:A ring) i j s.
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ s IN complex_embeddings k
     ==> continuous_map
          (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k),euclidean)
          (\x:ann8_gl. (x$i$j) s)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_INFINITE_ADELE_COMPONENT THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`infinite_adele_ring (k:A ring)`;
                 `infinite_adele_topology (k:A ring)`; `i:num`; `j:num`]
    (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
  ASM_REWRITE_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE; DIMINDEX_2] THEN
  SIMP_TAC[]);;

let CBDANN8_SMOOTH_COORD = prove
 (`!(k:A ring) i j s.
     number_field k /\
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\ s IN complex_embeddings k
     ==> (\x:ann8_gl. (x$i$j) s) IN cbd_ann_smooth k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_SMOOTH_INTRO1 THEN
  ASM_SIMP_TAC[CBDANN8_COORD_CONTINUOUS] THEN
  X_GEN_TAC `u:ann8_gl` THEN DISCH_TAC THEN
  EXISTS_TAC `\x:ann8_gl. ((u:ann8_gl)$i$j) (s:A->complex)` THEN
  ASM_SIMP_TAC[CBDANN8_SMOOTH_CONST] THEN
  X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CBDANN8_LINE_ENTRY] THEN
  REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPLEX_AFFINE]);;

let CBDANN8_SMOOTH_VSUM = prove
 (`!(k:A ring) (f:C->ann8_gl->complex).
     number_field k
     ==> !t. FINITE t
             ==> (!i. i IN t ==> f i IN cbd_ann_smooth k)
                 ==> (\x. vsum t (\i. f i x)) IN cbd_ann_smooth k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[CBDANN8_SMOOTH_CONST];
    MAP_EVERY X_GEN_TAC [`a:C`; `t:C->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[VSUM_CLAUSES] THEN
    MATCH_MP_TAC CBDANN8_SMOOTH_ADD THEN ASM_SIMP_TAC[ETA_AX]]);;

let CBDANN8_GL_MUL = prove
 (`!(k:A ring) (x:ann8_gl) (y:ann8_gl).
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     y IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> ring_matrix_mul (infinite_adele_ring k) x y IN
         group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
  MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]);;

let CBDANN8_LMUL_CONTINUOUS = prove
 (`!(k:A ring) (h:ann8_gl).
     h IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> continuous_map
          (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k),
           general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k))
          (\x. ring_matrix_mul (infinite_adele_ring k) h x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_CONTINUOUS_MAP_INTO_GL THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  ASM_SIMP_TAC[CBDANN8_GL_MUL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\x:ann8_gl. ((h:ann8_gl)$i$1) (s:A->complex) * (x$1$j) s +
                (h$i$2) s * (x$2$j) s` THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CBDANN8_MUL_ENTRY; CBDANN8_GL_MATRIX];
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN
    MATCH_MP_TAC CBDANN8_COORD_CONTINUOUS THEN ASM_REWRITE_TAC[ARITH]]);;

let CBDANN8_SMOOTH_CONTINUOUS = prove
 (`!(k:A ring) (q:ann8_gl->complex).
     q IN cbd_ann_smooth k
     ==> continuous_map
          (general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k),euclidean) q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:ann8_gl->complex`] CBDANN8_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let CBDANN8_SMOOTH_DD = prove
 (`!(k:A ring) (q:ann8_gl->complex) (u:ann8_gl).
     q IN cbd_ann_smooth k /\ ring_matrix (infinite_adele_ring k) u
     ==> cbd_ann_dd k u q IN cbd_ann_smooth k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:ann8_gl->complex`] CBDANN8_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `u:ann8_gl` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The class is stable under left translations.                              *)

let CBDANN8_SMOOTH_LTRANS = prove
 (`!(k:A ring) (q:ann8_gl->complex) (h:ann8_gl).
     number_field k /\ q IN cbd_ann_smooth k /\
     h IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> (\x. q(ring_matrix_mul (infinite_adele_ring k) h x)) IN
         cbd_ann_smooth k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{r:ann8_gl->complex |
      ?p. p IN cbd_ann_smooth (k:A ring) /\
          !x. x IN group_carrier(general_linear_group
                                  (infinite_adele_ring k))
              ==> r x = p(ring_matrix_mul (infinite_adele_ring k) h x)}`]
   CBDANN8_SMOOTH_INTRO) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `q:ann8_gl->complex` THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `r:ann8_gl->complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `p:ann8_gl->complex` STRIP_ASSUME_TAC) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC
       `(p:ann8_gl->complex) o
        (\x:ann8_gl. ring_matrix_mul (infinite_adele_ring (k:A ring)) h x)`
      THEN REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; o_THM] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `general_linear_topology (infinite_adele_ring (k:A ring))
          (infinite_adele_topology k):(ann8_gl)topology` THEN
      ASM_SIMP_TAC[CBDANN8_LMUL_CONTINUOUS; CBDANN8_SMOOTH_CONTINUOUS];
      ALL_TAC] THEN
    X_GEN_TAC `u:ann8_gl` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\x:ann8_gl. cbd_ann_dd (k:A ring)
                    (ring_matrix_mul (infinite_adele_ring k) h u) p
                    (ring_matrix_mul (infinite_adele_ring k) h x)` THEN
    CONJ_TAC THENL
     [EXISTS_TAC
       `cbd_ann_dd (k:A ring)
          (ring_matrix_mul (infinite_adele_ring k) (h:ann8_gl) (u:ann8_gl))
          p` THEN
      ASM_SIMP_TAC[CBDANN8_SMOOTH_DD; RING_MATRIX_MUL];
      ALL_TAC] THEN
    X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix (infinite_adele_ring (k:A ring)) (x:ann8_gl)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[CBDANN8_GL_MATRIX]; ALL_TAC] THEN
    MATCH_MP_TAC CBDANN8_HVD_TRANSFER THEN
    EXISTS_TAC
     `\x:ann8_gl. (p:ann8_gl->complex)
                  (ring_matrix_mul (infinite_adele_ring (k:A ring)) h x)` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[CBDANN8_MUL_LINE] THEN
    MATCH_MP_TAC CBDANN8_SMOOTH_HVD THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL; CBDANN8_GL_MUL];
    MAP_EVERY X_GEN_TAC [`r1:ann8_gl->complex`; `r2:ann8_gl->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `p:ann8_gl->complex` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    EXISTS_TAC `p:ann8_gl->complex` THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* D. Calculus on GL2 of the infinite adeles.                                *)
(* ========================================================================= *)

(* A smooth function is differentiable on the planes through a point (its    *)
(* partial derivatives are continuous).                                      *)

let CBDANN8_PLANE_DERIVATIVE = prove
 (`!(k:A ring) (q:ann8_gl->complex) (x:ann8_gl) (u:ann8_gl) (v:ann8_gl)
    (p:real^2).
     number_field k /\ q IN cbd_ann_smooth k /\
     ring_matrix (infinite_adele_ring k) x /\
     ring_matrix (infinite_adele_ring k) u /\
     ring_matrix (infinite_adele_ring k) v /\
     cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2) IN
     group_carrier(general_linear_group(infinite_adele_ring k))
     ==> ((\p:real^2. q(cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2)))
          has_derivative
          (\h. h$1 % cbd_ann_dd k u q
                       (cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2)) +
               h$2 % cbd_ann_dd k v q
                       (cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2))))
         (at p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\p:real^2. (q:ann8_gl->complex)
                (cbd_ann_line (k:A ring) (cbd_ann_line k x u (p$1)) v (p$2))`;
    `\(i:num) (p:real^2).
        if i = 1
        then cbd_ann_dd (k:A ring) u q
               (cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2))
        else cbd_ann_dd k v q
               (cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2))`;
    `{p:real^2 |
      cbd_ann_line (k:A ring) (cbd_ann_line k x u (p$1)) v (p$2) IN
      group_carrier(general_linear_group(infinite_adele_ring k))}`]
   CR_ADELIC_HAS_DERIVATIVE_CONTINUOUS_PARTIALS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CBDANN8_PLANE_OPEN; DIMINDEX_2] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `y:real^2`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `i = 1 \/ i = 2` (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
       [ASM_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
      REWRITE_TAC[ARITH; GSYM LIFT_NUM] THEN
      SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT;
               DIMINDEX_2; ARITH; REAL_MUL_RID; REAL_MUL_RZERO;
               REAL_ADD_RID] THEN
      ASM_SIMP_TAC[CBDANN8_PLANE_SHIFT] THEN
      MATCH_MP_TAC CBDANN8_SMOOTH_HVD THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `i = 1 \/ i = 2` (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
       [ASM_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
      REWRITE_TAC[ARITH; GSYM CONTINUOUS_MAP_EUCLIDEAN] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THENL
       [EXISTS_TAC
         `cbd_ann_dd (k:A ring) u (q:ann8_gl->complex) o
          (\p:real^2. cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2))`;
        EXISTS_TAC
         `cbd_ann_dd (k:A ring) v (q:ann8_gl->complex) o
          (\p:real^2. cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2))`]
      THEN REWRITE_TAC[o_THM] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `general_linear_topology (infinite_adele_ring (k:A ring))
          (infinite_adele_topology k):(ann8_gl)topology` THEN
      ASM_SIMP_TAC[CBDANN8_PLANE_CONTINUOUS; CBDANN8_SMOOTH_CONTINUOUS;
                   CBDANN8_SMOOTH_DD]];
    DISCH_THEN(MP_TAC o SPEC `p:real^2`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; DIMINDEX_2; VSUM_2; ARITH]]);;

(* The chain rule along a curve x + a(t) u + b(t) v.                         *)

let CBDANN8_CHAIN = prove
 (`!(k:A ring) (q:ann8_gl->complex) (x:ann8_gl) (u:ann8_gl) (v:ann8_gl)
    (a:real->real) (b:real->real) (a':real) (b':real).
     number_field k /\ q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ring_matrix (infinite_adele_ring k) u /\
     ring_matrix (infinite_adele_ring k) v /\
     a(&0) = &0 /\ b(&0) = &0 /\
     (a has_real_derivative a') (atreal(&0)) /\
     (b has_real_derivative b') (atreal(&0))
     ==> ((\t:real^1. q(cbd_ann_line k (cbd_ann_line k x u (a(drop t))) v
                                     (b(drop t))))
          has_vector_derivative
          (Cx a' * cbd_ann_dd k u q x + Cx b' * cbd_ann_dd k v q x))
         (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
  REWRITE_TAC[has_vector_derivative] THEN
  MP_TAC(ISPECL
   [`\t:real^1. (vector[(a:real->real)(drop t); b(drop t)]:real^2)`;
    `\p:real^2. (q:ann8_gl->complex)
                (cbd_ann_line (k:A ring) (cbd_ann_line k x u (p$1)) v (p$2))`;
    `\h:real^1. (vector[drop h * a'; drop h * b']:real^2)`;
    `\h:real^2. h$1 % cbd_ann_dd (k:A ring) u q x +
                h$2 % cbd_ann_dd k v q x`;
    `lift(&0)`] DIFF_CHAIN_AT) THEN
  REWRITE_TAC[o_DEF; VECTOR_2; LIFT_DROP] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC I [HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
      REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o
        GEN_REWRITE_RULE I [HAS_REAL_VECTOR_DERIVATIVE_AT])) THEN
      REWRITE_TAC[has_vector_derivative; o_DEF; GSYM LIFT_CMUL] THEN
      SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `q:ann8_gl->complex`; `x:ann8_gl`; `u:ann8_gl`;
        `v:ann8_gl`; `vector[&0; &0]:real^2`]
       CBDANN8_PLANE_DERIVATIVE) THEN
      ASM_SIMP_TAC[VECTOR_2; CBDANN8_LINE_0; CBDANN8_LINE_MATRIX]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; COMPLEX_CMUL; CX_MUL] THEN GEN_TAC THEN
    CBDANN8_RING_TAC]);;

(* The derivative is linear in the direction.                                *)

let CBDANN8_LINE_DIR = prove
 (`!(k:A ring) (x:ann8_gl) (u:ann8_gl) (v:ann8_gl) (c:real) (t:real).
     ring_matrix (infinite_adele_ring k) x /\
     ring_matrix (infinite_adele_ring k) u /\
     ring_matrix (infinite_adele_ring k) v
     ==> cbd_ann_line k x (cbd_ann_line k u v c) t =
         cbd_ann_line k (cbd_ann_line k x u t) v (c * t)`,
  REPEAT STRIP_TAC THEN CBDANN8_ENTRIES_TAC [] THEN
  REWRITE_TAC[CX_MUL] THEN CBDANN8_RING_TAC);;

let CBDANN8_DD_LINE = prove
 (`!(k:A ring) (q:ann8_gl->complex) (x:ann8_gl) (u:ann8_gl) (v:ann8_gl)
    (c:real).
     number_field k /\ q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ring_matrix (infinite_adele_ring k) u /\
     ring_matrix (infinite_adele_ring k) v
     ==> cbd_ann_dd k (cbd_ann_line k u v c) q x =
         cbd_ann_dd k u q x + Cx c * cbd_ann_dd k v q x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
  MATCH_MP_TAC CBDANN8_DD_UNIQUE THEN
  SUBGOAL_THEN
   `((\t:real. t) has_real_derivative &1) (atreal(&0)) /\
    ((\t:real. c * t) has_real_derivative c) (atreal(&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REAL_DIFF_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:ann8_gl->complex`; `x:ann8_gl`; `u:ann8_gl`; `v:ann8_gl`;
    `\t:real. t`; `\t:real. (c:real) * t`; `&1`; `c:real`]
   CBDANN8_CHAIN) THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
  ASM_SIMP_TAC[CBDANN8_LINE_DIR; COMPLEX_MUL_LID]);;

(* The partial derivatives on a plane, smoothness on the plane, and the      *)
(* symmetry of the second derivatives.                                       *)

let CBDANN8_PLANE_PARTIAL = prove
 (`!(k:A ring) (q:ann8_gl->complex) (x:ann8_gl) (u:ann8_gl) (v:ann8_gl)
    (p:real^2).
     number_field k /\ q IN cbd_ann_smooth k /\
     ring_matrix (infinite_adele_ring k) x /\
     ring_matrix (infinite_adele_ring k) u /\
     ring_matrix (infinite_adele_ring k) v /\
     cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2) IN
     group_carrier(general_linear_group(infinite_adele_ring k))
     ==> (\p:real^2. q(cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2)))
         differentiable (at p) /\
         frechet_derivative
          (\p:real^2. q(cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2)))
          (at p) (basis 1) =
         cbd_ann_dd k u q
           (cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2)) /\
         frechet_derivative
          (\p:real^2. q(cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2)))
          (at p) (basis 2) =
         cbd_ann_dd k v q
           (cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_PLANE_DERIVATIVE) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP HAS_DERIVATIVE_IMP_DIFFERENTIABLE);
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH; VECTOR_MUL_LID;
             VECTOR_MUL_LZERO; VECTOR_ADD_RID; VECTOR_ADD_LID]]);;

let CBDANN8_PLANE_SMOOTH_ON = prove
 (`!(k:A ring) (q:ann8_gl->complex) (x:ann8_gl) (u:ann8_gl) (v:ann8_gl).
     number_field k /\ q IN cbd_ann_smooth k /\
     ring_matrix (infinite_adele_ring k) x /\
     ring_matrix (infinite_adele_ring k) u /\
     ring_matrix (infinite_adele_ring k) v
     ==> smooth_on
          {p:real^2 |
           cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2) IN
           group_carrier(general_linear_group(infinite_adele_ring k))}
          (\p:real^2. q(cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY_OPEN THEN
  EXISTS_TAC
   `\f:real^2->complex.
      ?r. r IN cbd_ann_smooth (k:A ring) /\
          f = (\p:real^2. r(cbd_ann_line k (cbd_ann_line k x u (p$1)) v
                                         (p$2)))` THEN
  ASM_SIMP_TAC[CBDANN8_PLANE_OPEN] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `q:ann8_gl->complex` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `f:real^2->complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `r:ann8_gl->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MATCH_MP_TAC DIFFERENTIABLE_AT_IMP_DIFFERENTIABLE_ON THEN
    X_GEN_TAC `y:real^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `r:ann8_gl->complex`; `x:ann8_gl`; `u:ann8_gl`;
      `v:ann8_gl`; `y:real^2`] CBDANN8_PLANE_PARTIAL) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`f:real^2->complex`; `i:num`] THEN
    REWRITE_TAC[DIMINDEX_2] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `r:ann8_gl->complex`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
     STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `i = 1 \/ i = 2` (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [ASM_ARITH_TAC;
      EXISTS_TAC
       `\p:real^2. cbd_ann_dd (k:A ring) u r
                    (cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2))`;
      EXISTS_TAC
       `\p:real^2. cbd_ann_dd (k:A ring) v r
                    (cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2))`] THEN
    (CONJ_TAC THENL
      [FIRST [EXISTS_TAC `cbd_ann_dd (k:A ring) u r` THEN
              ASM_SIMP_TAC[CBDANN8_SMOOTH_DD] THEN NO_TAC;
              EXISTS_TAC `cbd_ann_dd (k:A ring) v r` THEN
              ASM_SIMP_TAC[CBDANN8_SMOOTH_DD] THEN NO_TAC];
       X_GEN_TAC `y:real^2` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
       MP_TAC(ISPECL
        [`k:A ring`; `r:ann8_gl->complex`; `x:ann8_gl`; `u:ann8_gl`;
         `v:ann8_gl`; `y:real^2`] CBDANN8_PLANE_PARTIAL) THEN
       ASM_SIMP_TAC[]])]);;

let CBDANN8_DD_SYM =
  let dom_tm =
   `{p:real^2 |
     cbd_ann_line (k:A ring) (cbd_ann_line k x u (p$1)) v (p$2) IN
     group_carrier(general_linear_group(infinite_adele_ring k))}` in
  let ex = vsubst [dom_tm,`dom:real^2->bool`] in
  prove
 (`!(k:A ring) (q:ann8_gl->complex) (x:ann8_gl) (u:ann8_gl) (v:ann8_gl).
     number_field k /\ q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ring_matrix (infinite_adele_ring k) u /\
     ring_matrix (infinite_adele_ring k) v
     ==> cbd_ann_dd k u (cbd_ann_dd k v q) x =
         cbd_ann_dd k v (cbd_ann_dd k u q) x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
  SUBGOAL_THEN (ex
   `open (dom:real^2->bool) /\ (vec 0:real^2) IN dom /\
    cbd_ann_line (k:A ring) (cbd_ann_line k x u ((vec 0:real^2)$1)) v
                 ((vec 0:real^2)$2) = x`)
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CBDANN8_PLANE_OPEN; IN_ELIM_THM; VEC_COMPONENT;
                 CBDANN8_LINE_0];
    ALL_TAC] THEN
  SUBGOAL_THEN (ex
   `!(r:ann8_gl->complex) (y:real^2).
      r IN cbd_ann_smooth (k:A ring) /\ y IN (dom:real^2->bool)
      ==> higher_partial [1]
           (\p:real^2. r(cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2)))
           y =
          cbd_ann_dd k u r
            (cbd_ann_line k (cbd_ann_line k x u (y$1)) v (y$2)) /\
          higher_partial [2]
           (\p:real^2. r(cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2)))
           y =
          cbd_ann_dd k v r
            (cbd_ann_line k (cbd_ann_line k x u (y$1)) v (y$2))`)
  (LABEL_TAC "hp") THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; higher_partial] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `r:ann8_gl->complex`; `x:ann8_gl`; `u:ann8_gl`;
      `v:ann8_gl`; `y:real^2`] CBDANN8_PLANE_PARTIAL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [dom_tm;
    `\p:real^2. (q:ann8_gl->complex)
                (cbd_ann_line (k:A ring) (cbd_ann_line k x u (p$1)) v (p$2))`;
    `vec 0:real^2`; `1`; `2`] HIGHER_PARTIAL_SWAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
    MATCH_MP_TAC CBDANN8_PLANE_SMOOTH_ON THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(a:complex) = a' /\ b = b' ==> a = b ==> a' = b'`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [dom_tm;
      `higher_partial [2]
        (\p:real^2. (q:ann8_gl->complex)
           (cbd_ann_line (k:A ring) (cbd_ann_line k x u (p$1)) v (p$2)))`;
      `\p:real^2. cbd_ann_dd (k:A ring) v q
                   (cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2))`]
     HIGHER_PARTIAL_TRANSFORM);
    MP_TAC(ISPECL
     [dom_tm;
      `higher_partial [1]
        (\p:real^2. (q:ann8_gl->complex)
           (cbd_ann_line (k:A ring) (cbd_ann_line k x u (p$1)) v (p$2)))`;
      `\p:real^2. cbd_ann_dd (k:A ring) u q
                   (cbd_ann_line k (cbd_ann_line k x u (p$1)) v (p$2))`]
     HIGHER_PARTIAL_TRANSFORM)] THEN
  (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THENL
   [DISCH_THEN(MP_TAC o SPECL [`[1]`; `vec 0:real^2`]);
    DISCH_THEN(MP_TAC o SPECL [`[2]`; `vec 0:real^2`])] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "hp" (fun th ->
    MP_TAC(SPECL [`cbd_ann_dd (k:A ring) v q`; `vec 0:real^2`] th) THEN
    MP_TAC(SPECL [`cbd_ann_dd (k:A ring) u q`; `vec 0:real^2`] th)) THEN
  ASM_SIMP_TAC[CBDANN8_SMOOTH_DD] THEN
  REWRITE_TAC[higher_partial] THEN SIMP_TAC[]);;

(* The derivative of y |-> (derivative of q at y in the direction m y), and  *)
(* the commutator of two such fields.                                        *)

let CBDANN8_HVD_CX_DROP = prove
 (`!z:real^1. ((\t:real^1. Cx(drop t)) has_vector_derivative Cx(&1)) (at z)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`Cx(&0)`; `Cx(&1)`; `z:real^1`]
    HAS_VECTOR_DERIVATIVE_COMPLEX_AFFINE) THEN
  REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_MUL_RID]);;

let CBDANN8_DD_VARIABLE = prove
 (`!(k:A ring) (q:ann8_gl->complex) (x:ann8_gl) (m:ann8_gl) (v:ann8_gl).
     number_field k /\ q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ring_matrix (infinite_adele_ring k) m /\
     ring_matrix (infinite_adele_ring k) v
     ==> cbd_ann_dd k v
           (\y. cbd_ann_dd k (ring_matrix_mul (infinite_adele_ring k) m y)
                  q y) x =
         cbd_ann_dd k v
           (cbd_ann_dd k (ring_matrix_mul (infinite_adele_ring k) m x) q) x +
         cbd_ann_dd k (ring_matrix_mul (infinite_adele_ring k) m v) q x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
  MATCH_MP_TAC CBDANN8_DD_UNIQUE THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  EXISTS_TAC
   `\t:real^1.
      cbd_ann_dd (k:A ring) (ring_matrix_mul (infinite_adele_ring k) m x) q
        (cbd_ann_line k x v (drop t)) +
      Cx(drop t) *
      cbd_ann_dd k (ring_matrix_mul (infinite_adele_ring k) m v) q
        (cbd_ann_line k x v (drop t))` THEN
  EXISTS_TAC
   `{t:real^1 | cbd_ann_line (k:A ring) x v (drop t) IN
                group_carrier(general_linear_group(infinite_adele_ring k))}`
  THEN
  ASM_SIMP_TAC[CBDANN8_PLANE_OPEN; IN_ELIM_THM; LIFT_DROP; CBDANN8_LINE_0] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CBDANN8_MUL_LINE] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CBDANN8_DD_LINE THEN ASM_SIMP_TAC[RING_MATRIX_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDANN8_SMOOTH_HVD THEN
    ASM_SIMP_TAC[CBDANN8_SMOOTH_DD; RING_MATRIX_MUL];
    MP_TAC(ISPECL
     [`( * ):complex->complex->complex`;
      `\t:real^1. Cx(drop t)`;
      `\t:real^1.
         cbd_ann_dd (k:A ring)
           (ring_matrix_mul (infinite_adele_ring k) m v) q
           (cbd_ann_line k x v (drop t))`;
      `Cx(&1)`;
      `cbd_ann_dd (k:A ring) v
         (cbd_ann_dd k (ring_matrix_mul (infinite_adele_ring k) m v) q) x`;
      `lift(&0)`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
    ASM_SIMP_TAC[CBDANN8_HVD_CX_DROP; CBDANN8_SMOOTH_HVD; CBDANN8_SMOOTH_DD;
                 RING_MATRIX_MUL; BILINEAR_COMPLEX_MUL; LIFT_DROP;
                 CBDANN8_LINE_0] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_MUL_LID]]);;

let CBDANN8_DD_COMMUTATOR = prove
 (`!(k:A ring) (q:ann8_gl->complex) (x:ann8_gl) (m1:ann8_gl) (m2:ann8_gl).
     number_field k /\ q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ring_matrix (infinite_adele_ring k) m1 /\
     ring_matrix (infinite_adele_ring k) m2
     ==> cbd_ann_dd k (ring_matrix_mul (infinite_adele_ring k) m1 x)
           (\y. cbd_ann_dd k (ring_matrix_mul (infinite_adele_ring k) m2 y)
                  q y) x -
         cbd_ann_dd k (ring_matrix_mul (infinite_adele_ring k) m2 x)
           (\y. cbd_ann_dd k (ring_matrix_mul (infinite_adele_ring k) m1 y)
                  q y) x =
         cbd_ann_dd k
           (ring_matrix_mul (infinite_adele_ring k) m2
              (ring_matrix_mul (infinite_adele_ring k) m1 x)) q x -
         cbd_ann_dd k
           (ring_matrix_mul (infinite_adele_ring k) m1
              (ring_matrix_mul (infinite_adele_ring k) m2 x)) q x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:ann8_gl->complex`; `x:ann8_gl`; `m2:ann8_gl`;
    `ring_matrix_mul (infinite_adele_ring (k:A ring)) (m1:ann8_gl)
       (x:ann8_gl)`]
   CBDANN8_DD_VARIABLE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:ann8_gl->complex`; `x:ann8_gl`; `m1:ann8_gl`;
    `ring_matrix_mul (infinite_adele_ring (k:A ring)) (m2:ann8_gl)
       (x:ann8_gl)`]
   CBDANN8_DD_VARIABLE) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:ann8_gl->complex`; `x:ann8_gl`;
    `ring_matrix_mul (infinite_adele_ring (k:A ring)) (m1:ann8_gl)
       (x:ann8_gl)`;
    `ring_matrix_mul (infinite_adele_ring (k:A ring)) (m2:ann8_gl)
       (x:ann8_gl)`]
   CBDANN8_DD_SYM) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN CBDANN8_RING_TAC);;

(* ========================================================================= *)
(* E. The fields of the matrices at the place w.                             *)
(* ========================================================================= *)

(* A line through a point of GL2 stays in GL2 near the point; the derivative *)
(* in a direction at a point of GL2 depends only on the values on GL2.       *)

let CBDANN8_LINE_NEAR = prove
 (`!(k:A ring) (x:ann8_gl) (u:ann8_gl).
     number_field k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ring_matrix (infinite_adele_ring k) u
     ==> ?e. &0 < e /\
             !t:real^1.
                dist(t,lift(&0)) < e
                ==> cbd_ann_line k x u (drop t) IN
                    group_carrier
                     (general_linear_group(infinite_adele_ring k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:ann8_gl`; `u:ann8_gl`; `u:ann8_gl`]
    CBDANN8_PLANE_OPEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `lift(&0)`) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; LIFT_DROP; CBDANN8_LINE_0; SUBSET; IN_BALL] THEN
  MESON_TAC[DIST_SYM]);;

let CBDANN8_DD_CONG = prove
 (`!(k:A ring) (q:ann8_gl->complex) (r:ann8_gl->complex) (x:ann8_gl)
    (u:ann8_gl).
     number_field k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ring_matrix (infinite_adele_ring k) u /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> q y = r y)
     ==> cbd_ann_dd k u q x = cbd_ann_dd k u r x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_dd] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:ann8_gl`; `u:ann8_gl`]
    CBDANN8_LINE_NEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_LOCAL_EQ THEN
  EXISTS_TAC `e:real` THEN ASM_SIMP_TAC[]);;

(* The unit matrix of a matrix with the entries a1 + t a2, ... is a point of *)
(* a line.                                                                   *)

let CBDANN8_MAT2_TAC =
  SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`1 <= i`; `i <= 2`; `1 <= j`; `j <= 2`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN (DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT];;

let CBDANN8_UNIT_LINE = prove
 (`!(k:A ring) (w:A->real) (a1:complex) b1 c1 d1 (a2:complex) b2 c2 d2
    (t:real).
     w IN infinite_places k /\
     (w IN real_infinite_places k
      ==> real a1 /\ real b1 /\ real c1 /\ real d1 /\
          real a2 /\ real b2 /\ real c2 /\ real d2)
     ==> cbd_ann_unit k w
           (ring_mat2 (a1 + Cx t * a2) (b1 + Cx t * b2)
                      (c1 + Cx t * c2) (d1 + Cx t * d2)) =
         cbd_ann_line k (cbd_ann_unit k w (ring_mat2 a1 b1 c1 d1))
                        (cbd_ann_unit k w (ring_mat2 a2 b2 c2 d2)) t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(w IN real_infinite_places (k:A ring)
     ==> !i j. real((ring_mat2 (a1 + Cx t * a2) (b1 + Cx t * b2)
                               (c1 + Cx t * c2) (d1 + Cx t * d2)
                     :complex^2^2)$i$j)) /\
    (w IN real_infinite_places k
     ==> !i j. real((ring_mat2 a1 b1 c1 d1:complex^2^2)$i$j)) /\
    (w IN real_infinite_places k
     ==> !i j. real((ring_mat2 a2 b2 c2 d2:complex^2^2)$i$j))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CBDANN8_REAL_MAT2 THEN
    ASM_SIMP_TAC[REAL_ADD; REAL_MUL; REAL_CX];
    ALL_TAC] THEN
  CBDANN8_ENTRIES_TAC [] THEN CBDANN8_MAT2_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX]) THEN
  CBDANN8_RING_TAC);;

(* The derivative in the direction of a unit matrix is linear in the matrix. *)

let CBDANN8_DD_UNIT_LINE = prove
 (`!(k:A ring) (w:A->real) (q:ann8_gl->complex) (x:ann8_gl)
    (a1:complex) b1 c1 d1 (a2:complex) b2 c2 d2 (t:real).
     number_field k /\ w IN infinite_places k /\ q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (w IN real_infinite_places k
      ==> real a1 /\ real b1 /\ real c1 /\ real d1 /\
          real a2 /\ real b2 /\ real c2 /\ real d2)
     ==> cbd_ann_dd k
           (cbd_ann_unit k w
             (ring_mat2 (a1 + Cx t * a2) (b1 + Cx t * b2)
                        (c1 + Cx t * c2) (d1 + Cx t * d2))) q x =
         cbd_ann_dd k (cbd_ann_unit k w (ring_mat2 a1 b1 c1 d1)) q x +
         Cx t * cbd_ann_dd k (cbd_ann_unit k w (ring_mat2 a2 b2 c2 d2)) q x /\
         cbd_ann_nabla k w
           (ring_mat2 (a1 + Cx t * a2) (b1 + Cx t * b2)
                      (c1 + Cx t * c2) (d1 + Cx t * d2)) q x =
         cbd_ann_nabla k w (ring_mat2 a1 b1 c1 d1) q x +
         Cx t * cbd_ann_nabla k w (ring_mat2 a2 b2 c2 d2) q x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring (k:A ring))
      (cbd_ann_unit k w (ring_mat2 a1 b1 c1 d1)) /\
    ring_matrix (infinite_adele_ring k)
      (cbd_ann_unit k w (ring_mat2 a2 b2 c2 d2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CBDANN8_UNIT_MATRIX THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDANN8_REAL_MAT2 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
  ASM_SIMP_TAC[cbd_ann_nabla; CBDANN8_UNIT_LINE; CBDANN8_MUL_LINE] THEN
  CONJ_TAC THEN MATCH_MP_TAC CBDANN8_DD_LINE THEN
  ASM_REWRITE_TAC[RING_MATRIX_MUL]);;

(* A complex number in terms of 1 and of the second basis element at the     *)
(* place (0 at a real place, where the number is real; ii at a complex one). *)

let CBDANN8_IOTA = prove
 (`!(k:A ring) (w:A->real) (z:complex).
     (w IN real_infinite_places k ==> real z)
     ==> Cx(Re z) +
         Cx(Im z) * (if w IN real_infinite_places k then Cx(&0) else ii) =
         z`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; REAL];
    CONV_TAC SYM_CONV THEN GEN_REWRITE_TAC LAND_CONV [COMPLEX_EXPAND] THEN
    CBDANN8_RING_TAC]);;

(* A functional of the complex 2 x 2 matrices with the line property is the  *)
(* sum over the entries of real part times its value at the matrix unit      *)
(* plus imaginary part times its value at the second basis element.          *)

let CBDANN8_LINEAR_DECOMP = prove
 (`!(k:A ring) (w:A->real) (ph:complex^2^2->complex).
     (!(a1:complex) b1 c1 d1 (a2:complex) b2 c2 d2 (t:real).
         (w IN real_infinite_places k
          ==> real a1 /\ real b1 /\ real c1 /\ real d1 /\
              real a2 /\ real b2 /\ real c2 /\ real d2)
         ==> ph(ring_mat2 (a1 + Cx t * a2) (b1 + Cx t * b2)
                          (c1 + Cx t * c2) (d1 + Cx t * d2)) =
             ph(ring_mat2 a1 b1 c1 d1) + Cx t * ph(ring_mat2 a2 b2 c2 d2))
     ==> !(z1:complex) z2 z3 z4.
           (w IN real_infinite_places k
            ==> real z1 /\ real z2 /\ real z3 /\ real z4)
           ==> ph(ring_mat2 z1 z2 z3 z4) =
               (Cx(Re z1) *
                ph(ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&0))) +
                Cx(Im z1) *
                ph(ring_mat2
                    (if w IN real_infinite_places k then Cx(&0) else ii)
                    (Cx(&0)) (Cx(&0)) (Cx(&0)))) +
               (Cx(Re z2) *
                ph(ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&0)) (Cx(&0))) +
                Cx(Im z2) *
                ph(ring_mat2 (Cx(&0))
                    (if w IN real_infinite_places k then Cx(&0) else ii)
                    (Cx(&0)) (Cx(&0)))) +
               (Cx(Re z3) *
                ph(ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&1)) (Cx(&0))) +
                Cx(Im z3) *
                ph(ring_mat2 (Cx(&0)) (Cx(&0))
                    (if w IN real_infinite_places k then Cx(&0) else ii)
                    (Cx(&0)))) +
               (Cx(Re z4) *
                ph(ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&0)) (Cx(&1))) +
                Cx(Im z4) *
                ph(ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&0))
                    (if w IN real_infinite_places k then Cx(&0) else ii)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "line") THEN
  SUBGOAL_THEN
   `!(z:complex) (p1:complex) p2 p3 p4.
       (w IN real_infinite_places (k:A ring)
        ==> real z /\ real p1 /\ real p2 /\ real p3 /\ real p4)
       ==> (ph:complex^2^2->complex)
           (ring_mat2 (z * p1) (z * p2) (z * p3) (z * p4)) =
           Cx(Re z) * ph(ring_mat2 p1 p2 p3 p4) +
           Cx(Im z) *
           ph(ring_mat2
               ((if w IN real_infinite_places k then Cx(&0) else ii) * p1)
               ((if w IN real_infinite_places k then Cx(&0) else ii) * p2)
               ((if w IN real_infinite_places k then Cx(&0) else ii) * p3)
               ((if w IN real_infinite_places k then Cx(&0) else ii) * p4))`
  (LABEL_TAC "scalar") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `z:complex`] CBDANN8_IOTA) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `w IN real_infinite_places (k:A ring)
      ==> real(if w IN real_infinite_places k then Cx(&0) else ii)`
    MP_TAC THENL [SIMP_TAC[REAL_CX]; ALL_TAC] THEN
    SPEC_TAC(`if w IN real_infinite_places (k:A ring) then Cx(&0) else ii`,
             `io:complex`) THEN
    GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
    USE_THEN "line" (MP_TAC o SPECL
     [`Cx(Re z) * p1`; `Cx(Re z) * p2`; `Cx(Re z) * p3`; `Cx(Re z) * p4`;
      `(io:complex) * p1`; `(io:complex) * p2`; `(io:complex) * p3`;
      `(io:complex) * p4`; `Im z`]) THEN
    ANTS_TAC THENL
     [DISCH_TAC THEN ASM_SIMP_TAC[REAL_MUL; REAL_CX]; ALL_TAC] THEN
    USE_THEN "line" (MP_TAC o SPECL
     [`p1:complex`; `p2:complex`; `p3:complex`; `p4:complex`;
      `p1:complex`; `p2:complex`; `p3:complex`; `p4:complex`;
      `Re z - &1`]) THEN
    ANTS_TAC THENL [DISCH_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!p:complex. p + Cx(Re z - &1) * p = Cx(Re z) * p /\
                  Cx(Re z) * p + Cx(Im z) * io * p = z * p`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      REWRITE_TAC[CX_SUB] THEN CBDANN8_RING_TAC;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CX_SUB] THEN CBDANN8_RING_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY (fun l ->
    USE_THEN "line" (MP_TAC o SPECL (l @ [`&1`])) THEN
    ANTS_TAC THENL [DISCH_TAC THEN ASM_SIMP_TAC[REAL_CX]; ALL_TAC])
   [[`Cx(&0)`; `Cx(&0)`; `z3:complex`; `Cx(&0)`;
     `Cx(&0)`; `Cx(&0)`; `Cx(&0)`; `z4:complex`];
    [`Cx(&0)`; `z2:complex`; `Cx(&0)`; `Cx(&0)`;
     `Cx(&0)`; `Cx(&0)`; `z3:complex`; `z4:complex`];
    [`z1:complex`; `Cx(&0)`; `Cx(&0)`; `Cx(&0)`;
     `Cx(&0)`; `z2:complex`; `z3:complex`; `z4:complex`]] THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; COMPLEX_MUL_LID;
              COMPLEX_ADD_LID] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MAP_EVERY (fun (z,l) ->
    USE_THEN "scalar" (MP_TAC o SPECL (z::l)) THEN
    ANTS_TAC THENL [DISCH_TAC THEN ASM_SIMP_TAC[REAL_CX]; ALL_TAC])
   [`z4:complex`,[`Cx(&0)`; `Cx(&0)`; `Cx(&0)`; `Cx(&1)`];
    `z3:complex`,[`Cx(&0)`; `Cx(&0)`; `Cx(&1)`; `Cx(&0)`];
    `z2:complex`,[`Cx(&0)`; `Cx(&1)`; `Cx(&0)`; `Cx(&0)`];
    `z1:complex`,[`Cx(&1)`; `Cx(&0)`; `Cx(&0)`; `Cx(&0)`]] THEN
  REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN CBDANN8_RING_TAC);;

(* The two instances: the derivative in the direction of a unit matrix, and  *)
(* the field of a matrix.                                                    *)

let CBDANN8_DD_UNIT_DECOMP,CBDANN8_NABLA_DECOMP =
  let hyp_tm =
   `number_field (k:A ring) /\ w IN infinite_places k /\
    q IN cbd_ann_smooth k /\
    (x:ann8_gl) IN group_carrier(general_linear_group(infinite_adele_ring k))`
  and vars = [`k:A ring`; `w:A->real`; `q:ann8_gl->complex`; `x:ann8_gl`] in
  let instance ph pick =
    let th = REWRITE_RULE[]
     (ISPECL [`k:A ring`; `w:A->real`; ph] CBDANN8_LINEAR_DECOMP) in
    let lth = prove
     (mk_imp(hyp_tm,lhand(concl th)),
      STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `w:A->real`; `q:ann8_gl->complex`; `x:ann8_gl`;
        `a1:complex`; `b1:complex`; `c1:complex`; `d1:complex`;
        `a2:complex`; `b2:complex`; `c2:complex`; `d2:complex`; `t:real`]
       CBDANN8_DD_UNIT_LINE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o pick)) in
    REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
     (GENL vars (DISCH hyp_tm (MP th (UNDISCH lth)))) in
  instance
   `\m:complex^2^2. cbd_ann_dd (k:A ring) (cbd_ann_unit k w m) q (x:ann8_gl)`
   CONJUNCT1,
  instance
   `\m:complex^2^2. cbd_ann_nabla (k:A ring) w m q (x:ann8_gl)`
   CONJUNCT2;;

(* Real and imaginary parts times a pair, in terms of the number and its     *)
(* conjugate.                                                                *)

let CBDANN8_WIRTINGER = prove
 (`!z a b:complex.
     Cx(Re z) * a + Cx(Im z) * b =
     z * (Cx(&1 / &2) * a + (--Cx(&1 / &2) * ii) * b) +
     cnj z * (Cx(&1 / &2) * a + (Cx(&1 / &2) * ii) * b)`,
  REWRITE_TAC[ii; cnj] THEN SIMPLE_COMPLEX_ARITH_TAC);;

(* The unit matrix of c times x is the unit matrix of c times the component  *)
(* of x at the embedding of the place.                                       *)

let CBDANN8_UNIT_MUL_EVAL = prove
 (`!(k:A ring) (w:A->real) (c1:complex) c2 c3 c4 (x:ann8_gl).
     w IN infinite_places k /\
     (w IN real_infinite_places k
      ==> real c1 /\ real c2 /\ real c3 /\ real c4) /\
     ring_matrix (infinite_adele_ring k) x
     ==> (w IN real_infinite_places k
          ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                    ==> real((x$i$j) (infinite_place_embedding k w))) /\
         ring_matrix_mul (infinite_adele_ring k)
           (cbd_ann_unit k w (ring_mat2 c1 c2 c3 c4)) x =
         cbd_ann_unit k w
          (ring_mat2
            (c1 * (x$1$1) (infinite_place_embedding k w) +
             c2 * (x$2$1) (infinite_place_embedding k w))
            (c1 * (x$1$2) (infinite_place_embedding k w) +
             c2 * (x$2$2) (infinite_place_embedding k w))
            (c3 * (x$1$1) (infinite_place_embedding k w) +
             c4 * (x$2$1) (infinite_place_embedding k w))
            (c3 * (x$1$2) (infinite_place_embedding k w) +
             c4 * (x$2$2) (infinite_place_embedding k w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN8_PLACE) THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> ((x:ann8_gl)$i$j) IN
              ring_carrier(infinite_adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix (infinite_adele_ring (k:A ring)) (x:ann8_gl)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [DISCH_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC INFINITE_ADELE_REAL_AT_REAL_EMBEDDING THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[REAL_INFINITE_PLACE_EMBEDDING];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `(w IN real_infinite_places (k:A ring)
     ==> !i j. real((ring_mat2 c1 c2 c3 c4:complex^2^2)$i$j)) /\
    (w IN real_infinite_places k
     ==> !i j. real((ring_mat2
            (c1 * ((x:ann8_gl)$1$1) (infinite_place_embedding k w) +
             c2 * (x$2$1) (infinite_place_embedding k w))
            (c1 * (x$1$2) (infinite_place_embedding k w) +
             c2 * (x$2$2) (infinite_place_embedding k w))
            (c3 * (x$1$1) (infinite_place_embedding k w) +
             c4 * (x$2$1) (infinite_place_embedding k w))
            (c3 * (x$1$2) (infinite_place_embedding k w) +
             c4 * (x$2$2) (infinite_place_embedding k w))
           :complex^2^2)$i$j))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CBDANN8_REAL_MAT2 THEN
    ASM_SIMP_TAC[REAL_ADD; REAL_MUL; ARITH];
    ALL_TAC] THEN
  CBDANN8_ENTRIES_TAC [] THEN CBDANN8_MAT2_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_SIMP_TAC[INFINITE_ADELE_CNJ; ARITH; CNJ_ADD; CNJ_MUL] THEN
  CBDANN8_RING_TAC);;

(* The derivative of a smooth function in the direction of a unit matrix is  *)
(* smooth; the field of a matrix at the place maps smooth functions to       *)
(* smooth functions (cut off outside GL2).                                   *)

let CBDANN8_DD_UNIT_SMOOTH = prove
 (`!(k:A ring) (w:A->real) (q:ann8_gl->complex) (a:complex) b c d.
     w IN infinite_places k /\ q IN cbd_ann_smooth k /\
     (w IN real_infinite_places k ==> real a /\ real b /\ real c /\ real d)
     ==> cbd_ann_dd k (cbd_ann_unit k w (ring_mat2 a b c d)) q IN
         cbd_ann_smooth k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_SMOOTH_DD THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDANN8_UNIT_MATRIX THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC CBDANN8_REAL_MAT2 THEN ASM_SIMP_TAC[]);;

let cbdann8_field_term =
  let tmpl =
   `(z:complex) *
    (Cx(&1 / &2) *
     cbd_ann_dd (k:A ring) (cbd_ann_unit k w em) q (x:ann8_gl) +
     (--Cx(&1 / &2) * ii) * cbd_ann_dd k (cbd_ann_unit k w im) q x) +
    (zb:complex) *
    (Cx(&1 / &2) * cbd_ann_dd k (cbd_ann_unit k w em) q x +
     (Cx(&1 / &2) * ii) * cbd_ann_dd k (cbd_ann_unit k w im) q x)`
  and zt =
   `(a:complex) *
    ((x:ann8_gl)$1$(j:num)) (infinite_place_embedding (k:A ring) w) +
    (b:complex) * (x$2$j) (infinite_place_embedding k w)`
  and zbt =
   `cnj(a:complex) *
    ((x:ann8_gl)$1$(j:num))
      (RESTRICTION (ring_carrier (k:A ring))
                   (cnj o infinite_place_embedding k w)) +
    cnj(b:complex) *
    (x$2$j) (RESTRICTION (ring_carrier k)
                         (cnj o infinite_place_embedding k w))`
  and io =
   `if (w:A->real) IN real_infinite_places (k:A ring) then Cx(&0) else ii`
  and zr = `Cx(&0)` and on = `Cx(&1)` in
  let m2 a b c d =
    list_mk_comb
     (`ring_mat2:complex->complex->complex->complex->complex^2^2`,
      [a;b;c;d]) in
  let term (a,b,j,em,im) =
    let sub = [a,`a:complex`; b,`b:complex`; j,`j:num`] in
    vsubst [vsubst sub zt,`z:complex`; vsubst sub zbt,`zb:complex`;
            em,`em:complex^2^2`; im,`im:complex^2^2`] tmpl in
  let ts = map term
   [`c1:complex`,`c2:complex`,`1`,m2 on zr zr zr,m2 io zr zr zr;
    `c1:complex`,`c2:complex`,`2`,m2 zr on zr zr,m2 zr io zr zr;
    `c3:complex`,`c4:complex`,`1`,m2 zr zr on zr,m2 zr zr io zr;
    `c3:complex`,`c4:complex`,`2`,m2 zr zr zr on,m2 zr zr zr io] in
  mk_abs(`x:ann8_gl`,
         end_itlist (mk_binop `(+):complex->complex->complex`) ts);;

let CBDANN8_SMOOTH_TAC =
  REPEAT((MATCH_MP_TAC CBDANN8_SMOOTH_ADD ORELSE
          MATCH_MP_TAC CBDANN8_SMOOTH_MUL) THEN
         ASM_REWRITE_TAC[] THEN TRY CONJ_TAC);;

let CBDANN8_NABLA_SMOOTH = prove
 (`!(k:A ring) (w:A->real) (q:ann8_gl->complex) (c1:complex) c2 c3 c4.
     number_field k /\ w IN infinite_places k /\ q IN cbd_ann_smooth k /\
     (w IN real_infinite_places k
      ==> real c1 /\ real c2 /\ real c3 /\ real c4)
     ==> (\x. if x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then cbd_ann_nabla k w (ring_mat2 c1 c2 c3 c4) q x
              else Cx(&0)) IN cbd_ann_smooth k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN8_PLACE) THEN
  MATCH_MP_TAC CBDANN8_SMOOTH_EQ THEN
  EXISTS_TAC cbdann8_field_term THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [CBDANN8_SMOOTH_TAC THEN
    ASM_SIMP_TAC[ETA_AX; CBDANN8_SMOOTH_CONST; CBDANN8_SMOOTH_COORD;
                 CBDANN8_DD_UNIT_SMOOTH; REAL_CX; ARITH];
    ALL_TAC] THEN
  X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `c1:complex`; `c2:complex`; `c3:complex`;
    `c4:complex`; `x:ann8_gl`] CBDANN8_UNIT_MUL_EVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[cbd_ann_nabla] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CBDANN8_DD_UNIT_DECOMP o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_ADD; REAL_MUL; ARITH];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> cnj(((x:ann8_gl)$i$j) (infinite_place_embedding (k:A ring) w)) =
              (x$i$j) (RESTRICTION (ring_carrier k)
                         (cnj o infinite_place_embedding k w))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INFINITE_ADELE_CNJ THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_matrix (infinite_adele_ring (k:A ring)) (x:ann8_gl)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CBDANN8_WIRTINGER; CNJ_ADD; CNJ_MUL] THEN
  ASM_SIMP_TAC[ARITH] THEN CBDANN8_RING_TAC);;

(* The fields: congruence, linearity in the function, commutators, left      *)
(* translations at the place.                                                *)

let CBDANN8_NABLA_CONG = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (q:ann8_gl->complex)
    (r:ann8_gl->complex) (x:ann8_gl).
     number_field k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> q y = r y)
     ==> cbd_ann_nabla k w c q x = cbd_ann_nabla k w c r x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_nabla] THEN
  MATCH_MP_TAC CBDANN8_DD_CONG THEN ASM_REWRITE_TAC[RING_MATRIX_MUL]);;

let CBDANN8_NABLA_LINCOMB = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (q1:ann8_gl->complex)
    (q2:ann8_gl->complex) (q3:ann8_gl->complex) (a1:complex) (a2:complex)
    (a3:complex) (x:ann8_gl).
     number_field k /\ q1 IN cbd_ann_smooth k /\ q2 IN cbd_ann_smooth k /\
     q3 IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_ann_nabla k w c (\y. a1 * q1 y + a2 * q2 y + a3 * q3 y) x =
         a1 * cbd_ann_nabla k w c q1 x + a2 * cbd_ann_nabla k w c q2 x +
         a3 * cbd_ann_nabla k w c q3 x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_nabla] THEN
  MATCH_MP_TAC CBDANN8_DD_UNIQUE THEN REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN CONJ_TAC) THEN
  MATCH_MP_TAC CR_ADELIC_HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
  MATCH_MP_TAC CBDANN8_SMOOTH_HVD THEN ASM_REWRITE_TAC[RING_MATRIX_MUL]);;

let CBDANN8_NABLA_COMMUTATOR = prove
 (`!(k:A ring) (w:A->real) (q:ann8_gl->complex) (x:ann8_gl)
    (c1:complex^2^2) (c2:complex^2^2) (c12:complex^2^2) (c21:complex^2^2).
     number_field k /\ w IN infinite_places k /\ q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (w IN real_infinite_places k ==> !i j. real(c1$i$j)) /\
     (w IN real_infinite_places k ==> !i j. real(c2$i$j)) /\
     (w IN real_infinite_places k ==> !i j. real(c12$i$j)) /\
     (w IN real_infinite_places k ==> !i j. real(c21$i$j)) /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> c12$i$j = c1$i$1 * c2$1$j + c1$i$2 * c2$2$j) /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> c21$i$j = c2$i$1 * c1$1$j + c2$i$2 * c1$2$j)
     ==> cbd_ann_nabla k w c1 (cbd_ann_nabla k w c2 q) x -
         cbd_ann_nabla k w c2 (cbd_ann_nabla k w c1 q) x =
         cbd_ann_nabla k w c21 q x - cbd_ann_nabla k w c12 q x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:ann8_gl->complex`; `x:ann8_gl`;
    `cbd_ann_unit (k:A ring) w c1`; `cbd_ann_unit (k:A ring) w c2`]
   CBDANN8_DD_COMMUTATOR) THEN
  ASM_SIMP_TAC[CBDANN8_UNIT_MATRIX] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (infinite_adele_ring (k:A ring)) (cbd_ann_unit k w c2)
      (ring_matrix_mul (infinite_adele_ring k) (cbd_ann_unit k w c1)
         (x:ann8_gl)) =
    ring_matrix_mul (infinite_adele_ring k) (cbd_ann_unit k w c21) x /\
    ring_matrix_mul (infinite_adele_ring k) (cbd_ann_unit k w c1)
      (ring_matrix_mul (infinite_adele_ring k) (cbd_ann_unit k w c2) x) =
    ring_matrix_mul (infinite_adele_ring k) (cbd_ann_unit k w c12) x`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC CBDANN8_UNIT_MUL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[cbd_ann_nabla] THEN SIMP_TAC[]]);;

let CBDANN8_NABLA_LTRANS = prove
 (`!(k:A ring) (w:A->real) (q:ann8_gl->complex) (x:ann8_gl)
    (m:complex^2^2) (c:complex^2^2) (c':complex^2^2).
     w IN infinite_places k /\
     (w IN real_infinite_places k ==> !i j. real(m$i$j)) /\
     (w IN real_infinite_places k ==> !i j. real(c$i$j)) /\
     (w IN real_infinite_places k ==> !i j. real(c'$i$j)) /\
     ring_matrix (infinite_adele_ring k) x /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> m$i$1 * c$1$j + m$i$2 * c$2$j =
                c'$i$1 * m$1$j + c'$i$2 * m$2$j)
     ==> cbd_ann_nabla k w c
           (\y. q(ring_matrix_mul (infinite_adele_ring k)
                    (arch_inf_gl_incl_at k w m) y)) x =
         cbd_ann_nabla k w c' q
           (ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k w m) x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_nabla; cbd_ann_dd] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[CBDANN8_MUL_LINE; CBDANN8_INCL_MATRIX; RING_MATRIX_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC CBDANN8_INCL_UNIT_MUL THEN ASM_REWRITE_TAC[]);;

(* The same for four functions.                                              *)

let CBDANN8_NABLA_LINCOMB4 = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (q1:ann8_gl->complex)
    (q2:ann8_gl->complex) (q3:ann8_gl->complex) (q4:ann8_gl->complex)
    (a1:complex) (a2:complex) (a3:complex) (a4:complex) (x:ann8_gl).
     number_field k /\ q1 IN cbd_ann_smooth k /\ q2 IN cbd_ann_smooth k /\
     q3 IN cbd_ann_smooth k /\ q4 IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_ann_nabla k w c
           (\y. a1 * q1 y + a2 * q2 y + a3 * q3 y + a4 * q4 y) x =
         a1 * cbd_ann_nabla k w c q1 x + a2 * cbd_ann_nabla k w c q2 x +
         a3 * cbd_ann_nabla k w c q3 x + a4 * cbd_ann_nabla k w c q4 x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_nabla] THEN
  MATCH_MP_TAC CBDANN8_DD_UNIQUE THEN REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN CONJ_TAC) THEN
  MATCH_MP_TAC CR_ADELIC_HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
  MATCH_MP_TAC CBDANN8_SMOOTH_HVD THEN ASM_REWRITE_TAC[RING_MATRIX_MUL]);;

(* ========================================================================= *)
(* F. The left derivatives along the flows and the Casimir operator.         *)
(* ========================================================================= *)

(* The left derivative along a flow 1 + a(t) c1 + b(t) c2 (after t |-> -t)   *)
(* is a' times the field of c1 plus b' times the field of c2.                *)

let CBDANN8_LD_FLOW = prove
 (`!(k:A ring) (w:A->real) (q:ann8_gl->complex) (x:ann8_gl)
    (fl:real->complex^2^2) (c1:complex^2^2) (c2:complex^2^2)
    (a:real->real) (b:real->real) (a':real) (b':real).
     number_field k /\ w IN infinite_places k /\ q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (w IN real_infinite_places k ==> !i j. real(c1$i$j)) /\
     (w IN real_infinite_places k ==> !i j. real(c2$i$j)) /\
     (!t. w IN real_infinite_places k ==> !i j. real((fl t)$i$j)) /\
     (!t i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
              ==> (fl(--t))$i$j =
                  (if i = j then Cx(&1) else Cx(&0)) +
                  Cx(a t) * c1$i$j + Cx(b t) * c2$i$j) /\
     a(&0) = &0 /\ b(&0) = &0 /\
     (a has_real_derivative a') (atreal(&0)) /\
     (b has_real_derivative b') (atreal(&0))
     ==> ((\t:real^1. q(ring_matrix_mul (infinite_adele_ring k)
                          (arch_inf_gl_incl_at k w (fl(--(drop t)))) x))
          has_vector_derivative
          (Cx a' * cbd_ann_nabla k w c1 q x +
           Cx b' * cbd_ann_nabla k w c2 q x)) (at (lift(&0))) /\
         cbd_ann_ld k w fl q x =
         Cx a' * cbd_ann_nabla k w c1 q x + Cx b' * cbd_ann_nabla k w c2 q x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[cbd_ann_ld] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP VECTOR_DERIVATIVE_AT) THEN
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!t:real.
      ring_matrix_mul (infinite_adele_ring (k:A ring))
        (arch_inf_gl_incl_at k w ((fl:real->complex^2^2)(--t))) (x:ann8_gl) =
      cbd_ann_line k
        (cbd_ann_line k x
           (ring_matrix_mul (infinite_adele_ring k) (cbd_ann_unit k w c1) x)
           (a t))
        (ring_matrix_mul (infinite_adele_ring k) (cbd_ann_unit k w c2) x)
        (b t)`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `t:real` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`; `(fl:real->complex^2^2)(--t)`;
      `c1:complex^2^2`; `c2:complex^2^2`; `(a:real->real) t`;
      `(b:real->real) t`] CBDANN8_INCL_LINE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CBDANN8_GEN_MATRIX_TAC THEN
    ASM_SIMP_TAC[CBDANN8_MUL_LINE; CBDANN8_LINE_MATRIX; CBDANN8_UNIT_MATRIX;
                 RING_MATRIX_1; RING_MATRIX_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_ann_nabla] THEN
  MATCH_MP_TAC CBDANN8_CHAIN THEN ASM_REWRITE_TAC[RING_MATRIX_MUL]);;

(* The left derivative is 0 where the function vanishes near the point of    *)
(* GL2, depends only on the values on GL2 and is homogeneous.                *)

let CBDANN8_LD_CONG = prove
 (`!(k:A ring) (w:A->real) (fl:real->complex^2^2) (q:ann8_gl->complex)
    (r:ann8_gl->complex) (x:ann8_gl).
     w IN infinite_places k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!t. (w IN real_infinite_places k ==> !i j. real((fl t)$i$j)) /\
          ~(ring_matrix_det complex_ring (fl t) = Cx(&0))) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> q y = r y)
     ==> cbd_ann_ld k w fl q x = cbd_ann_ld k w fl r x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_ld] THEN
  SUBGOAL_THEN
   `!t:real^1.
      (q:ann8_gl->complex)
       (ring_matrix_mul (infinite_adele_ring (k:A ring))
          (arch_inf_gl_incl_at k w ((fl:real->complex^2^2)(--(drop t)))) x) =
      r(ring_matrix_mul (infinite_adele_ring k)
          (arch_inf_gl_incl_at k w (fl(--(drop t)))) x)`
  (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC CBDANN8_GL_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CBDANN8_INCL_GL THEN ASM_REWRITE_TAC[]);;

(* The seven flows of arch_left_casimir: the left derivative along the flow  *)
(* of X is minus the field of X.                                             *)

let CBDANN8_EULER = prove
 (`!t:real. cexp(Cx t * ii) = Cx(cos t) + ii * Cx(sin t)`,
  GEN_TAC THEN
  SUBST1_TAC(SPECL [`Cx t`; `ii`] COMPLEX_MUL_SYM) THEN
  REWRITE_TAC[CEXP_EULER; GSYM CX_SIN; GSYM CX_COS]);;

let CBDANN8_FLOW_TAC args ent_tac =
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   ([`k:A ring`; `w:A->real`; `q:ann8_gl->complex`; `x:ann8_gl`] @ args)
   CBDANN8_LD_FLOW) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST
     [ASM_REWRITE_TAC[REAL_NEG_0; REAL_EXP_0; SIN_0; COS_0] THEN
      TRY REAL_ARITH_TAC THEN NO_TAC;
      REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC CBDANN8_REAL_MAT2 THEN
      SIMP_TAC[REAL_CX; REAL_NEG; REAL_EXP] THEN NO_TAC;
      REPEAT GEN_TAC THEN STRIP_TAC THEN CBDANN8_MAT2_TAC THEN
      REWRITE_TAC[ARITH] THEN ent_tac THEN NO_TAC;
      REAL_DIFF_TAC THEN
      REWRITE_TAC[REAL_NEG_0; REAL_EXP_0; SIN_0; COS_0] THEN
      REAL_ARITH_TAC];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[CX_NEG] THEN
    CBDANN8_RING_TAC];;

let CBDANN8_LD_H = prove
 (`!(k:A ring) (w:A->real) (q:ann8_gl->complex) (x:ann8_gl).
     number_field k /\ w IN infinite_places k /\ q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_ann_ld k w
           (\t. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t)))) q x =
         --(cbd_ann_nabla k w
              (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1))) q x) /\
         cbd_ann_ld k w
           (\t. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t))) q x =
         --(cbd_ann_nabla k w
              (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1))) q x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
  POP_ASSUM MP_TAC THENL
   [CBDANN8_FLOW_TAC
     [`\t:real. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t)))`;
      `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1))`;
      `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))`;
      `\t:real. &1 / &2 * (exp(--t) - exp t)`;
      `\t:real. &1 / &2 * (exp(--t) + exp t) - &1`; `-- &1`; `&0`]
     (REWRITE_TAC[REAL_NEG_NEG; CX_ADD; CX_SUB; CX_MUL; CX_DIV] THEN
      CONV_TAC COMPLEX_FIELD);
    CBDANN8_FLOW_TAC
     [`\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t))`;
      `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1))`;
      `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))`;
      `\t:real. &1 / &2 * (exp(--t) - exp t)`;
      `\t:real. &1 / &2 * (exp(--t) + exp t) - &1`; `-- &1`; `&0`]
     (REWRITE_TAC[GSYM CX_NEG; GSYM CX_EXP; REAL_NEG_NEG] THEN
      REWRITE_TAC[CX_ADD; CX_SUB; CX_MUL; CX_DIV; CX_NEG] THEN
      CONV_TAC COMPLEX_FIELD)]);;

let CBDANN8_LD_EF = prove
 (`!(k:A ring) (w:A->real) (q:ann8_gl->complex) (x:ann8_gl).
     number_field k /\ w IN infinite_places k /\ q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_ann_ld k w
           (\t. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))) q x =
         --(cbd_ann_nabla k w
              (ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&0)) (Cx(&0))) q x) /\
         cbd_ann_ld k w
           (\t. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) q x =
         --(cbd_ann_nabla k w
              (ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&1)) (Cx(&0))) q x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
  POP_ASSUM MP_TAC THENL
   [CBDANN8_FLOW_TAC
     [`\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))`;
      `ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&0)) (Cx(&0))`;
      `ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&0)) (Cx(&0))`;
      `\t:real. --t`; `\t:real. &0`; `-- &1`; `&0`]
     (CBDANN8_RING_TAC);
    CBDANN8_FLOW_TAC
     [`\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))`;
      `ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&1)) (Cx(&0))`;
      `ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&1)) (Cx(&0))`;
      `\t:real. --t`; `\t:real. &0`; `-- &1`; `&0`]
     (CBDANN8_RING_TAC)]);;

let CBDANN8_LD_I = prove
 (`!(k:A ring) (w:A->real) (q:ann8_gl->complex) (x:ann8_gl).
     number_field k /\ w IN infinite_places k /\ q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ~(w IN real_infinite_places k)
     ==> cbd_ann_ld k w
           (\t. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                          (cexp(--(Cx t * ii)))) q x =
         --(cbd_ann_nabla k w
              (ring_mat2 ii (Cx(&0)) (Cx(&0)) (--ii)) q x) /\
         cbd_ann_ld k w
           (\t. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1))) q x =
         --(cbd_ann_nabla k w
              (ring_mat2 (Cx(&0)) ii (Cx(&0)) (Cx(&0))) q x) /\
         cbd_ann_ld k w
           (\t. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1))) q x =
         --(cbd_ann_nabla k w
              (ring_mat2 (Cx(&0)) (Cx(&0)) ii (Cx(&0))) q x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  POP_ASSUM MP_TAC THENL
   [CBDANN8_FLOW_TAC
     [`\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                          (cexp(--(Cx t * ii)))`;
      `ring_mat2 ii (Cx(&0)) (Cx(&0)) (--ii)`;
      `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))`;
      `\t:real. --(sin t)`; `\t:real. cos t - &1`; `-- &1`; `&0`]
     (REWRITE_TAC[GSYM COMPLEX_MUL_LNEG; GSYM CX_NEG; REAL_NEG_NEG] THEN
      REWRITE_TAC[CBDANN8_EULER; SIN_NEG; COS_NEG; CX_SUB; CX_NEG] THEN
      CBDANN8_RING_TAC);
    CBDANN8_FLOW_TAC
     [`\t:real. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1))`;
      `ring_mat2 (Cx(&0)) ii (Cx(&0)) (Cx(&0))`;
      `ring_mat2 (Cx(&0)) ii (Cx(&0)) (Cx(&0))`;
      `\t:real. --t`; `\t:real. &0`; `-- &1`; `&0`]
     (CBDANN8_RING_TAC);
    CBDANN8_FLOW_TAC
     [`\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1))`;
      `ring_mat2 (Cx(&0)) (Cx(&0)) ii (Cx(&0))`;
      `ring_mat2 (Cx(&0)) (Cx(&0)) ii (Cx(&0))`;
      `\t:real. --t`; `\t:real. &0`; `-- &1`; `&0`]
     (CBDANN8_RING_TAC)]);;

(* The left Casimir operator in terms of the left derivatives cbd_ann_ld     *)
(* (the definition with its operator ld folded).                             *)

let CBDANN8_LEFT_CASIMIR = prove
 (`!(k:A ring) (w:A->real) (f:ann8_gl->complex).
     arch_left_casimir k w f =
     if w IN real_infinite_places k then
       let mh = (\t:real. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0))
                                    (Cx(exp(--t))))
       and me = (\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1)))
       and mf = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) in
       \x. --((Cx(&1 / &4) * cbd_ann_ld k w mh (cbd_ann_ld k w mh f) x -
               Cx(&1 / &2) * cbd_ann_ld k w mh f x) +
              cbd_ann_ld k w me (cbd_ann_ld k w mf f) x)
     else
       let del = \(m:real->complex^2^2) (mi:real->complex^2^2)
                  (q:ann8_gl->complex) (x:ann8_gl).
                    Cx(&1 / &2) *
                    (cbd_ann_ld k w m q x - ii * cbd_ann_ld k w mi q x) in
       let mh = (\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0))
                                    (cexp(--Cx t)))
       and mih = (\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                                     (cexp(--(Cx t * ii))))
       and me = (\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1)))
       and mie = (\t:real. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1)))
       and mf = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1)))
       and mif = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1))) in
       \x. --((Cx(&1 / &4) * del mh mih (del mh mih f) x -
               Cx(&1 / &2) * del mh mih f x) +
              del me mie (del mf mif f) x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[arch_left_casimir; cbd_ann_ld; arch_inf_gl_incl_at] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]);;

(* The flows have determinant 1.                                             *)

let CBDANN8_FLOW_DET = prove
 (`(!t. ~(ring_matrix_det complex_ring
           (ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t)))) =
          Cx(&0))) /\
   (!t. ~(ring_matrix_det complex_ring
           (ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t))) =
          Cx(&0))) /\
   (!t. ~(ring_matrix_det complex_ring
           (ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                      (cexp(--(Cx t * ii)))) =
          Cx(&0))) /\
   (!b. ~(ring_matrix_det complex_ring
           (ring_mat2 (Cx(&1)) b (Cx(&0)) (Cx(&1))) = Cx(&0))) /\
   (!c. ~(ring_matrix_det complex_ring
           (ring_mat2 (Cx(&1)) (Cx(&0)) c (Cx(&1))) = Cx(&0)))`,
  REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; GSYM CX_MUL; GSYM REAL_EXP_ADD;
              REAL_ADD_RINV; REAL_EXP_0; GSYM CEXP_ADD; COMPLEX_ADD_RINV;
              CEXP_0; REAL_MUL_LZERO; REAL_MUL_LID; REAL_MUL_RID] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN CBDANN8_RING_TAC);;

(* Negatives.                                                                *)

let CBDANN8_SMOOTH_NEG = prove
 (`!(k:A ring) (q:ann8_gl->complex).
     number_field k /\ q IN cbd_ann_smooth k
     ==> (\x. --(q x)) IN cbd_ann_smooth k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_SMOOTH_EQ THEN
  EXISTS_TAC `\x:ann8_gl. --Cx(&1) * (q:ann8_gl->complex) x` THEN
  ASM_SIMP_TAC[CBDANN8_SMOOTH_CMUL] THEN
  REPEAT STRIP_TAC THEN CBDANN8_RING_TAC);;

let CBDANN8_NABLA_NEG = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (q:ann8_gl->complex) (x:ann8_gl).
     q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_ann_nabla k w c (\y. --(q y)) x = --(cbd_ann_nabla k w c q x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_nabla] THEN
  MATCH_MP_TAC CBDANN8_DD_UNIQUE THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_NEG THEN
  MATCH_MP_TAC CBDANN8_SMOOTH_HVD THEN ASM_REWRITE_TAC[RING_MATRIX_MUL]);;

(* Second order: if L q = --(th q) on the smooth functions (on GL2) for two  *)
(* pairs of operators, then L1 (L2 f) = th1 (th2 f).                         *)

let CBDANN8_SECOND_ORDER = prove
 (`!(sm:(ann8_gl->complex)->bool) (gl:ann8_gl->bool)
    (l1:(ann8_gl->complex)->ann8_gl->complex)
    (l2:(ann8_gl->complex)->ann8_gl->complex)
    (th1:(ann8_gl->complex)->ann8_gl->complex)
    (th2:(ann8_gl->complex)->ann8_gl->complex).
     (!q y. q IN sm /\ y IN gl ==> l1 q y = --(th1 q y)) /\
     (!q y. q IN sm /\ y IN gl ==> l2 q y = --(th2 q y)) /\
     (!q r y. (!z. z IN gl ==> q z = r z) /\ y IN gl ==> l1 q y = l1 r y) /\
     (!q r y. (!z. z IN gl ==> q z = r z) /\ y IN gl ==> th1 q y = th1 r y) /\
     (!q y. q IN sm /\ y IN gl ==> th1 (\z. --(q z)) y = --(th1 q y)) /\
     (!q. q IN sm ==> (\z. --(q z)) IN sm) /\
     (!q. q IN sm ==> ?n. n IN sm /\ !z. z IN gl ==> n z = th2 q z)
     ==> !f x. f IN sm /\ x IN gl ==> l1 (l2 f) x = th1 (th2 f) x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1") (CONJUNCTS_THEN2
   (LABEL_TAC "a2") (CONJUNCTS_THEN2 (LABEL_TAC "lc") (CONJUNCTS_THEN2
   (LABEL_TAC "tc") (CONJUNCTS_THEN2 (LABEL_TAC "tn") (CONJUNCTS_THEN2
   (LABEL_TAC "sn") (LABEL_TAC "cl"))))))) THEN
  REPEAT STRIP_TAC THEN
  USE_THEN "cl" (MP_TAC o SPEC `f:ann8_gl->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:ann8_gl->complex` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `(l1:(ann8_gl->complex)->ann8_gl->complex)
      (\z. --((n:ann8_gl->complex) z)) x` THEN
  CONJ_TAC THENL
   [USE_THEN "lc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:ann8_gl` THEN DISCH_TAC THEN
    USE_THEN "a2" (MP_TAC o SPECL [`f:ann8_gl->complex`; `z:ann8_gl`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(th1:(ann8_gl->complex)->ann8_gl->complex) (n:ann8_gl->complex) x` THEN
  CONJ_TAC THENL
   [USE_THEN "sn" (MP_TAC o SPEC `n:ann8_gl->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "tn" (MP_TAC o SPECL [`n:ann8_gl->complex`; `x:ann8_gl`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "a1" (MP_TAC o SPECL
     [`\z:ann8_gl. --((n:ann8_gl->complex) z)`; `x:ann8_gl`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_NEG_NEG];
    USE_THEN "tc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* Two left derivatives in a row, and the left Casimir operator at a real    *)
(* place in terms of the fields of H, E, F.                                  *)

let CBDANN8_LD_LD = prove
 (`!(k:A ring) (w:A->real) (fl1:real->complex^2^2) (fl2:real->complex^2^2)
    (c1:complex^2^2) (a2:complex) b2 c2 d2.
     number_field k /\ w IN infinite_places k /\
     (!t. (w IN real_infinite_places k ==> !i j. real((fl1 t)$i$j)) /\
          ~(ring_matrix_det complex_ring (fl1 t) = Cx(&0))) /\
     (w IN real_infinite_places k
      ==> real a2 /\ real b2 /\ real c2 /\ real d2) /\
     (!q y. q IN cbd_ann_smooth k /\
            y IN group_carrier(general_linear_group(infinite_adele_ring k))
            ==> cbd_ann_ld k w fl1 q y = --(cbd_ann_nabla k w c1 q y)) /\
     (!q y. q IN cbd_ann_smooth k /\
            y IN group_carrier(general_linear_group(infinite_adele_ring k))
            ==> cbd_ann_ld k w fl2 q y =
                --(cbd_ann_nabla k w (ring_mat2 a2 b2 c2 d2) q y))
     ==> !f x. f IN cbd_ann_smooth k /\
               x IN group_carrier(general_linear_group(infinite_adele_ring k))
               ==> cbd_ann_ld k w fl1 (cbd_ann_ld k w fl2 f) x =
                   cbd_ann_nabla k w c1
                     (cbd_ann_nabla k w (ring_mat2 a2 b2 c2 d2) f) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CBDANN8_SECOND_ORDER THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_LD_CONG THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_NABLA_CONG THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_NABLA_NEG THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_SMOOTH_NEG THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `q:ann8_gl->complex` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\z:ann8_gl.
        if z IN group_carrier(general_linear_group
                               (infinite_adele_ring (k:A ring)))
        then cbd_ann_nabla k w (ring_mat2 a2 b2 c2 d2) q z else Cx(&0)` THEN
    ASM_SIMP_TAC[CBDANN8_NABLA_SMOOTH]]);;

let CBDANN8_CASIMIR_REAL = prove
 (`!(k:A ring) (w:A->real) (f:ann8_gl->complex) (x:ann8_gl).
     number_field k /\ w IN real_infinite_places k /\
     f IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> arch_left_casimir k w f x =
         --((Cx(&1 / &4) *
             cbd_ann_nabla k w
               (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1)))
               (cbd_ann_nabla k w
                  (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1))) f) x +
             Cx(&1 / &2) *
             cbd_ann_nabla k w
               (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1))) f x) +
            cbd_ann_nabla k w
              (ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&0)) (Cx(&0)))
              (cbd_ann_nabla k w
                 (ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&1)) (Cx(&0))) f) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(w:A->real) IN infinite_places k` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_COMPLEX_INFINITE_PLACES_SUBSET; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[CBDANN8_LEFT_CASIMIR] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`;
    `\t:real. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t)))`;
    `\t:real. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t)))`;
    `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1))`;
    `Cx(&1)`; `Cx(&0)`; `Cx(&0)`; `--Cx(&1)`] CBDANN8_LD_LD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`;
    `\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))`;
    `\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))`;
    `ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&0)) (Cx(&0))`;
    `Cx(&0)`; `Cx(&0)`; `Cx(&1)`; `Cx(&0)`] CBDANN8_LD_LD) THEN
  ASM_SIMP_TAC[CBDANN8_LD_H; CBDANN8_LD_EF; CBDANN8_FLOW_DET;
               CBDANN8_REAL_MAT2; REAL_CX; REAL_NEG] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    ASM_SIMP_TAC[th1; th2; CBDANN8_LD_H])) THEN
  CBDANN8_RING_TAC);;

(* The complex linear parts of the fields at a complex place.                *)

let CBDANN8_DEL = prove
 (`!(k:A ring) (w:A->real) (a:complex) b c d (q:ann8_gl->complex)
    (x:ann8_gl).
     cbd_ann_del k w (ring_mat2 a b c d) q x =
     Cx(&1 / &2) *
     (cbd_ann_nabla k w (ring_mat2 a b c d) q x -
      ii * cbd_ann_nabla k w
             (ring_mat2 (ii * a) (ii * b) (ii * c) (ii * d)) q x)`,
  REWRITE_TAC[cbd_ann_del; RING_MAT2_COMPONENT]);;

let CBDANN8_DEL_CONG = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (q:ann8_gl->complex)
    (r:ann8_gl->complex) (x:ann8_gl).
     number_field k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> q y = r y)
     ==> cbd_ann_del k w c q x = cbd_ann_del k w c r x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_del] THEN
  AP_TERM_TAC THEN BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN
  MATCH_MP_TAC CBDANN8_NABLA_CONG THEN ASM_REWRITE_TAC[]);;

let CBDANN8_DEL_NEG = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (q:ann8_gl->complex) (x:ann8_gl).
     q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_ann_del k w c (\y. --(q y)) x = --(cbd_ann_del k w c q x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_del] THEN
  ASM_SIMP_TAC[CBDANN8_NABLA_NEG] THEN CBDANN8_RING_TAC);;

let CBDANN8_DEL_SMOOTH = prove
 (`!(k:A ring) (w:A->real) (q:ann8_gl->complex) (a:complex) b c d.
     number_field k /\ w IN infinite_places k /\
     ~(w IN real_infinite_places k) /\ q IN cbd_ann_smooth k
     ==> (\x. if x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then cbd_ann_del k w (ring_mat2 a b c d) q x
              else Cx(&0)) IN cbd_ann_smooth k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_SMOOTH_EQ THEN
  EXISTS_TAC
   `\x:ann8_gl.
      Cx(&1 / &2) *
      (\x. if x IN group_carrier(general_linear_group
                                  (infinite_adele_ring (k:A ring)))
           then cbd_ann_nabla k w (ring_mat2 a b c d) q x else Cx(&0)) x +
      (--(Cx(&1 / &2) * ii)) *
      (\x. if x IN group_carrier(general_linear_group
                                  (infinite_adele_ring k))
           then cbd_ann_nabla k w
                  (ring_mat2 (ii * a) (ii * b) (ii * c) (ii * d)) q x
           else Cx(&0)) x` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDANN8_SMOOTH_LINCOMB THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC CBDANN8_NABLA_SMOOTH THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[CBDANN8_DEL] THEN CBDANN8_RING_TAC]);;

let CBDANN8_DEL_LINCOMB4 = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (q1:ann8_gl->complex)
    (q2:ann8_gl->complex) (q3:ann8_gl->complex) (q4:ann8_gl->complex)
    (a1:complex) (a2:complex) (a3:complex) (a4:complex) (x:ann8_gl).
     number_field k /\ q1 IN cbd_ann_smooth k /\ q2 IN cbd_ann_smooth k /\
     q3 IN cbd_ann_smooth k /\ q4 IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_ann_del k w c
           (\y. a1 * q1 y + a2 * q2 y + a3 * q3 y + a4 * q4 y) x =
         a1 * cbd_ann_del k w c q1 x + a2 * cbd_ann_del k w c q2 x +
         a3 * cbd_ann_del k w c q3 x + a4 * cbd_ann_del k w c q4 x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_del] THEN
  ASM_SIMP_TAC[CBDANN8_NABLA_LINCOMB4] THEN CBDANN8_RING_TAC);;

(* The left Casimir operator at a complex place in terms of the complex      *)
(* linear parts of the fields of H, E, F.                                    *)

let CBDANN8_DEL_FLOW = prove
 (`!(k:A ring) (w:A->real) (q:ann8_gl->complex) (x:ann8_gl).
     number_field k /\ w IN infinite_places k /\
     ~(w IN real_infinite_places k) /\ q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> Cx(&1 / &2) *
         (cbd_ann_ld k w
            (\t. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t)))
            q x -
          ii * cbd_ann_ld k w
                 (\t. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                                (cexp(--(Cx t * ii)))) q x) =
         --(cbd_ann_del k w
              (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1))) q x) /\
         Cx(&1 / &2) *
         (cbd_ann_ld k w
            (\t. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))) q x -
          ii * cbd_ann_ld k w
                 (\t. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1)))
                 q x) =
         --(cbd_ann_del k w
              (ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&0)) (Cx(&0))) q x) /\
         Cx(&1 / &2) *
         (cbd_ann_ld k w
            (\t. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) q x -
          ii * cbd_ann_ld k w
                 (\t. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1)))
                 q x) =
         --(cbd_ann_del k w
              (ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&1)) (Cx(&0))) q x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CBDANN8_LD_H; CBDANN8_LD_EF; CBDANN8_LD_I; CBDANN8_DEL] THEN
  REWRITE_TAC[COMPLEX_MUL_RNEG; COMPLEX_MUL_RID; COMPLEX_MUL_RZERO] THEN
  CBDANN8_RING_TAC);;

let CBDANN8_DEL_DEL = prove
 (`!(k:A ring) (w:A->real) (fl1:real->complex^2^2) (fi1:real->complex^2^2)
    (fl2:real->complex^2^2) (fi2:real->complex^2^2)
    (c1:complex^2^2) (a2:complex) b2 c2 d2.
     number_field k /\ w IN infinite_places k /\
     ~(w IN real_infinite_places k) /\
     (!t. ~(ring_matrix_det complex_ring (fl1 t) = Cx(&0))) /\
     (!t. ~(ring_matrix_det complex_ring (fi1 t) = Cx(&0))) /\
     (!q y. q IN cbd_ann_smooth k /\
            y IN group_carrier(general_linear_group(infinite_adele_ring k))
            ==> Cx(&1 / &2) *
                (cbd_ann_ld k w fl1 q y - ii * cbd_ann_ld k w fi1 q y) =
                --(cbd_ann_del k w c1 q y)) /\
     (!q y. q IN cbd_ann_smooth k /\
            y IN group_carrier(general_linear_group(infinite_adele_ring k))
            ==> Cx(&1 / &2) *
                (cbd_ann_ld k w fl2 q y - ii * cbd_ann_ld k w fi2 q y) =
                --(cbd_ann_del k w (ring_mat2 a2 b2 c2 d2) q y))
     ==> !f x. f IN cbd_ann_smooth k /\
               x IN group_carrier(general_linear_group(infinite_adele_ring k))
               ==> Cx(&1 / &2) *
                   (cbd_ann_ld k w fl1
                      (\z. Cx(&1 / &2) *
                           (cbd_ann_ld k w fl2 f z -
                            ii * cbd_ann_ld k w fi2 f z)) x -
                    ii * cbd_ann_ld k w fi1
                           (\z. Cx(&1 / &2) *
                                (cbd_ann_ld k w fl2 f z -
                                 ii * cbd_ann_ld k w fi2 f z)) x) =
                   cbd_ann_del k w c1
                     (cbd_ann_del k w (ring_mat2 a2 b2 c2 d2) f) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`cbd_ann_smooth (k:A ring)`;
    `group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))
     :ann8_gl->bool`;
    `\(q:ann8_gl->complex) (x:ann8_gl).
        Cx(&1 / &2) *
        (cbd_ann_ld (k:A ring) w fl1 q x - ii * cbd_ann_ld k w fi1 q x)`;
    `\(q:ann8_gl->complex) (x:ann8_gl).
        Cx(&1 / &2) *
        (cbd_ann_ld (k:A ring) w fl2 q x - ii * cbd_ann_ld k w fi2 q x)`;
    `cbd_ann_del (k:A ring) w c1`;
    `cbd_ann_del (k:A ring) w (ring_mat2 a2 b2 c2 d2)`]
   CBDANN8_SECOND_ORDER) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN
    MATCH_MP_TAC CBDANN8_LD_CONG THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_DEL_CONG THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_DEL_NEG THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_SMOOTH_NEG THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `q:ann8_gl->complex` THEN DISCH_TAC THEN
    EXISTS_TAC
     `\z:ann8_gl.
        if z IN group_carrier(general_linear_group
                               (infinite_adele_ring (k:A ring)))
        then cbd_ann_del k w (ring_mat2 a2 b2 c2 d2) q z else Cx(&0)` THEN
    ASM_SIMP_TAC[CBDANN8_DEL_SMOOTH]]);;

let CBDANN8_CASIMIR_COMPLEX = prove
 (`!(k:A ring) (w:A->real) (f:ann8_gl->complex) (x:ann8_gl).
     number_field k /\ w IN infinite_places k /\
     ~(w IN real_infinite_places k) /\ f IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> arch_left_casimir k w f x =
         --((Cx(&1 / &4) *
             cbd_ann_del k w
               (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1)))
               (cbd_ann_del k w
                  (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1))) f) x +
             Cx(&1 / &2) *
             cbd_ann_del k w
               (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1))) f x) +
            cbd_ann_del k w
              (ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&0)) (Cx(&0)))
              (cbd_ann_del k w
                 (ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&1)) (Cx(&0))) f) x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CBDANN8_LEFT_CASIMIR] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`;
    `\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t))`;
    `\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                        (cexp(--(Cx t * ii)))`;
    `\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t))`;
    `\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                        (cexp(--(Cx t * ii)))`;
    `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1))`;
    `Cx(&1)`; `Cx(&0)`; `Cx(&0)`; `--Cx(&1)`] CBDANN8_DEL_DEL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`;
    `\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))`;
    `\t:real. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1))`;
    `\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))`;
    `\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1))`;
    `ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&0)) (Cx(&0))`;
    `Cx(&0)`; `Cx(&0)`; `Cx(&1)`; `Cx(&0)`] CBDANN8_DEL_DEL) THEN
  ASM_SIMP_TAC[CBDANN8_DEL_FLOW; CBDANN8_FLOW_DET] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    ASM_SIMP_TAC[th1; th2; CBDANN8_DEL_FLOW])) THEN
  CBDANN8_RING_TAC);;

(* The complex linear part of the field is complex linear in the matrix.     *)

let CBDANN8_DEL_DECOMP = prove
 (`!(k:A ring) (w:A->real) (q:ann8_gl->complex) (x:ann8_gl)
    (z1:complex) z2 z3 z4.
     number_field k /\ w IN infinite_places k /\
     ~(w IN real_infinite_places k) /\ q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_ann_del k w (ring_mat2 z1 z2 z3 z4) q x =
         z1 * cbd_ann_del k w
                (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&0))) q x +
         z2 * cbd_ann_del k w
                (ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&0)) (Cx(&0))) q x +
         z3 * cbd_ann_del k w
                (ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&1)) (Cx(&0))) q x +
         z4 * cbd_ann_del k w
                (ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&0)) (Cx(&1))) q x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CBDANN8_DEL] THEN
  REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `q:ann8_gl->complex`; `x:ann8_gl`;
    `ii * z1`; `ii * z2`; `ii * z3`; `ii * z4`] CBDANN8_NABLA_DECOMP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `q:ann8_gl->complex`; `x:ann8_gl`;
    `z1:complex`; `z2:complex`; `z3:complex`; `z4:complex`]
   CBDANN8_NABLA_DECOMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RE_MUL_II; IM_MUL_II; CX_NEG] THEN
  MAP_EVERY (fun z -> MP_TAC(SPEC z COMPLEX_EXPAND))
   [`z1:complex`; `z2:complex`; `z3:complex`; `z4:complex`] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CBDANN8_RING_TAC);;

(* The field of c applied to the complex linear part of the field of a       *)
(* matrix.                                                                   *)

let CBDANN8_NABLA_DEL = prove
 (`!(k:A ring) (w:A->real) (q:ann8_gl->complex) (x:ann8_gl)
    (c:complex^2^2) (a:complex) b d e.
     number_field k /\ w IN infinite_places k /\
     ~(w IN real_infinite_places k) /\ q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_ann_nabla k w c (cbd_ann_del k w (ring_mat2 a b d e) q) x =
         Cx(&1 / &2) *
         (cbd_ann_nabla k w c (cbd_ann_nabla k w (ring_mat2 a b d e) q) x -
          ii * cbd_ann_nabla k w c
                 (cbd_ann_nabla k w
                    (ring_mat2 (ii * a) (ii * b) (ii * d) (ii * e)) q) x)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `n1 = \y:ann8_gl.
           if y IN group_carrier(general_linear_group
                                  (infinite_adele_ring (k:A ring)))
           then cbd_ann_nabla k w (ring_mat2 a b d e) q y else Cx(&0)` THEN
  ABBREV_TAC
   `n2 = \y:ann8_gl.
           if y IN group_carrier(general_linear_group
                                  (infinite_adele_ring (k:A ring)))
           then cbd_ann_nabla k w
                  (ring_mat2 (ii * a) (ii * b) (ii * d) (ii * e)) q y
           else Cx(&0)` THEN
  SUBGOAL_THEN
   `n1 IN cbd_ann_smooth (k:A ring) /\ n2 IN cbd_ann_smooth k /\
    (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
         ==> n1 y = cbd_ann_nabla k w (ring_mat2 a b d e) q y /\
             n2 y = cbd_ann_nabla k w
                      (ring_mat2 (ii * a) (ii * b) (ii * d) (ii * e)) q y)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["n1"; "n2"] THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CBDANN8_NABLA_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CBDANN8_NABLA_SMOOTH THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cbd_ann_nabla (k:A ring) w c
      (\y. Cx(&1 / &2) * (n1:ann8_gl->complex) y +
           (--(Cx(&1 / &2) * ii)) * (n2:ann8_gl->complex) y +
           Cx(&0) * n1 y) x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDANN8_NABLA_CONG THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:ann8_gl` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CBDANN8_DEL] THEN CBDANN8_RING_TAC;
    ASM_SIMP_TAC[CBDANN8_NABLA_LINCOMB] THEN
    SUBGOAL_THEN
     `cbd_ann_nabla (k:A ring) w c n1 x =
      cbd_ann_nabla k w c (cbd_ann_nabla k w (ring_mat2 a b d e) q) x /\
      cbd_ann_nabla k w c n2 x =
      cbd_ann_nabla k w c
        (cbd_ann_nabla k w
           (ring_mat2 (ii * a) (ii * b) (ii * d) (ii * e)) q) x`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC CBDANN8_NABLA_CONG THEN ASM_SIMP_TAC[];
      CBDANN8_RING_TAC]]);;

(* The commutator of the complex linear parts, and their behaviour under     *)
(* the left translations at the place.                                       *)

let CBDANN8_NABLA_II = prove
 (`!(k:A ring) (w:A->real) (q:ann8_gl->complex) (x:ann8_gl)
    (a:complex) b c d.
     number_field k /\ w IN infinite_places k /\
     ~(w IN real_infinite_places k) /\ q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_ann_nabla k w
           (ring_mat2 (ii * ii * a) (ii * ii * b) (ii * ii * c) (ii * ii * d))
           q x =
         --(cbd_ann_nabla k w (ring_mat2 a b c d) q x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `q:ann8_gl->complex`; `x:ann8_gl`;
    `a:complex`; `b:complex`; `c:complex`; `d:complex`]
   CBDANN8_NABLA_DECOMP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `q:ann8_gl->complex`; `x:ann8_gl`;
    `ii * ii * a`; `ii * ii * b`; `ii * ii * c`; `ii * ii * d`]
   CBDANN8_NABLA_DECOMP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RE_MUL_II; IM_MUL_II; CX_NEG] THEN CBDANN8_RING_TAC);;

let CBDANN8_DEL_COMMUTATOR =
  let m2 l =
    list_mk_comb
     (`ring_mat2:complex->complex->complex->complex->complex^2^2`,l)
  and im = map (mk_binop `( * ):complex->complex->complex` `ii`) in
  let a = [`a1:complex`; `b1:complex`; `c1:complex`; `d1:complex`]
  and b = [`a2:complex`; `b2:complex`; `c2:complex`; `d2:complex`]
  and p = [`(a2:complex) * a1 + b2 * c1`; `(a2:complex) * b1 + b2 * d1`;
           `(c2:complex) * a1 + d2 * c1`; `(c2:complex) * b1 + d2 * d1`]
  and r = [`(a1:complex) * a2 + b1 * c2`; `(a1:complex) * b2 + b1 * d2`;
           `(c1:complex) * a2 + d1 * c2`; `(c1:complex) * b2 + d1 * d2`] in
  prove
 (`!(k:A ring) (w:A->real) (q:ann8_gl->complex) (x:ann8_gl)
    (a1:complex) b1 c1 d1 (a2:complex) b2 c2 d2.
     number_field k /\ w IN infinite_places k /\
     ~(w IN real_infinite_places k) /\ q IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_ann_del k w (ring_mat2 a1 b1 c1 d1)
           (cbd_ann_del k w (ring_mat2 a2 b2 c2 d2) q) x -
         cbd_ann_del k w (ring_mat2 a2 b2 c2 d2)
           (cbd_ann_del k w (ring_mat2 a1 b1 c1 d1) q) x =
         cbd_ann_del k w
           (ring_mat2 (a2 * a1 + b2 * c1) (a2 * b1 + b2 * d1)
                      (c2 * a1 + d2 * c1) (c2 * b1 + d2 * d1)) q x -
         cbd_ann_del k w
           (ring_mat2 (a1 * a2 + b1 * c2) (a1 * b2 + b1 * d2)
                      (c1 * a2 + d1 * c2) (c1 * b2 + d1 * d2)) q x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CBDANN8_DEL; CBDANN8_NABLA_DEL] THEN
  MAP_EVERY (fun (u1,u2,u12,u21) ->
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`; `q:ann8_gl->complex`; `x:ann8_gl`;
      m2 u1; m2 u2; m2 u12; m2 u21] CBDANN8_NABLA_COMMUTATOR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
      STRIP_TAC THEN CBDANN8_MAT2_TAC THEN CBDANN8_RING_TAC;
      ALL_TAC])
   [a,b,r,p; a,im b,im r,im p; im a,b,im r,im p;
    im a,im b,im(im r),im(im p)] THEN
  MP_TAC(ISPECL
   ([`k:A ring`; `w:A->real`; `q:ann8_gl->complex`; `x:ann8_gl`] @ p)
   CBDANN8_NABLA_II) THEN
  MP_TAC(ISPECL
   ([`k:A ring`; `w:A->real`; `q:ann8_gl->complex`; `x:ann8_gl`] @ r)
   CBDANN8_NABLA_II) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CBDANN8_RING_TAC);;

let CBDANN8_DEL_LTRANS = prove
 (`!(k:A ring) (w:A->real) (q:ann8_gl->complex) (x:ann8_gl)
    (m1:complex) m2 m3 m4 (a:complex) b c d (a':complex) b' c' d'.
     w IN infinite_places k /\ ~(w IN real_infinite_places k) /\
     ring_matrix (infinite_adele_ring k) x /\
     m1 * a + m2 * c = a' * m1 + b' * m3 /\
     m1 * b + m2 * d = a' * m2 + b' * m4 /\
     m3 * a + m4 * c = c' * m1 + d' * m3 /\
     m3 * b + m4 * d = c' * m2 + d' * m4
     ==> cbd_ann_del k w (ring_mat2 a b c d)
           (\y. q(ring_matrix_mul (infinite_adele_ring k)
                    (arch_inf_gl_incl_at k w (ring_mat2 m1 m2 m3 m4)) y)) x =
         cbd_ann_del k w (ring_mat2 a' b' c' d') q
           (ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k w (ring_mat2 m1 m2 m3 m4)) x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CBDANN8_DEL] THEN
  AP_TERM_TAC THEN BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN
  MATCH_MP_TAC CBDANN8_NABLA_LTRANS THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CBDANN8_MAT2_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CBDANN8_RING_TAC);;

(* The fields and the maps of the group that respect the lines in the        *)
(* directions of the fields (of the matrices admissible at the place).       *)

let CBDANN8_NABLA_TRANSPORT = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (q:ann8_gl->complex)
    (mp:ann8_gl->ann8_gl) (x:ann8_gl).
     (w IN real_infinite_places k ==> !i j. real(c$i$j)) /\
     (!n. (w IN real_infinite_places k ==> !i j. real(n$i$j))
          ==> !t. mp(cbd_ann_line k x
                       (ring_matrix_mul (infinite_adele_ring k)
                          (cbd_ann_unit k w n) x) t) =
                  cbd_ann_line k (mp x)
                    (ring_matrix_mul (infinite_adele_ring k)
                       (cbd_ann_unit k w n) (mp x)) t)
     ==> cbd_ann_nabla k w c (\y. q(mp y)) x = cbd_ann_nabla k w c q (mp x)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:complex^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  REWRITE_TAC[cbd_ann_nabla; cbd_ann_dd] THEN ASM_REWRITE_TAC[]);;

let CBDANN8_DEL_TRANSPORT = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (q:ann8_gl->complex)
    (mp:ann8_gl->ann8_gl) (x:ann8_gl).
     ~(w IN real_infinite_places k) /\
     (!n. (w IN real_infinite_places k ==> !i j. real(n$i$j))
          ==> !t. mp(cbd_ann_line k x
                       (ring_matrix_mul (infinite_adele_ring k)
                          (cbd_ann_unit k w n) x) t) =
                  cbd_ann_line k (mp x)
                    (ring_matrix_mul (infinite_adele_ring k)
                       (cbd_ann_unit k w n) (mp x)) t)
     ==> cbd_ann_del k w c (\y. q(mp y)) x = cbd_ann_del k w c q (mp x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_del] THEN
  AP_TERM_TAC THEN BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN
  MATCH_MP_TAC CBDANN8_NABLA_TRANSPORT THEN ASM_REWRITE_TAC[]);;

(* A line through a point of an open set stays in the set near the point.    *)

let CBDANN8_LINE_NEAR_OPEN = prove
 (`!(k:A ring) (x:ann8_gl) (u:ann8_gl) (v:ann8_gl->bool).
     number_field k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ring_matrix (infinite_adele_ring k) u /\
     open_in (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k)) v /\
     x IN v
     ==> ?e. &0 < e /\
             !t:real^1. dist(t,lift(&0)) < e
                        ==> cbd_ann_line k x u (drop t) IN v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:ann8_gl`; `u:ann8_gl`; `u:ann8_gl`]
    CBDANN8_PLANE_CONTINUOUS) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:ann8_gl`; `u:ann8_gl`; `u:ann8_gl`]
    CBDANN8_PLANE_OPEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPEC `v:ann8_gl->bool` o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] OPEN_IN_CONTINUOUS_MAP_PREIMAGE)) THEN
  ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`{t:real^1 |
      cbd_ann_line (k:A ring) x u (drop t) IN
      group_carrier(general_linear_group(infinite_adele_ring k)) /\
      cbd_ann_line k x u (drop t) IN v}`;
    `{t:real^1 |
      cbd_ann_line (k:A ring) x u (drop t) IN
      group_carrier(general_linear_group(infinite_adele_ring k))}`]
   OPEN_IN_OPEN_TRANS) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `lift(&0)`) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; LIFT_DROP; CBDANN8_LINE_0; SUBSET; IN_BALL] THEN
  MESON_TAC[DIST_SYM]);;

(* The derivatives and the fields of a function that vanishes outside a      *)
(* closed set vanish there.                                                  *)

let CBDANN8_DD_SUPPORT = prove
 (`!(k:A ring) (q:ann8_gl->complex) (u:ann8_gl) (s:ann8_gl->bool)
    (x:ann8_gl).
     number_field k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ring_matrix (infinite_adele_ring k) u /\
     closed_in (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k)) s /\
     ~(x IN s) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          ~(y IN s)
          ==> q y = Cx(&0))
     ==> cbd_ann_dd k u q x = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x:ann8_gl`; `u:ann8_gl`;
    `group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))
     DIFF (s:ann8_gl->bool)`] CBDANN8_LINE_NEAR_OPEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_DIFF] THEN
    UNDISCH_TAC
     `closed_in (general_linear_topology (infinite_adele_ring (k:A ring))
                   (infinite_adele_topology k)) (s:ann8_gl->bool)` THEN
    REWRITE_TAC[closed_in; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_DIFF] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[cbd_ann_dd] THEN
  TRANS_TAC EQ_TRANS
   `vector_derivative (\t:real^1. Cx(&0)) (at (lift(&0)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VECTOR_DERIVATIVE_LOCAL_EQ THEN
    EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[VECTOR_DERIVATIVE_CONST_AT; COMPLEX_VEC_0]]);;

let CBDANN8_NABLA_SUPPORT = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (q:ann8_gl->complex)
    (s:ann8_gl->bool) (x:ann8_gl).
     number_field k /\
     closed_in (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k)) s /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ~(x IN s) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          ~(y IN s)
          ==> q y = Cx(&0))
     ==> cbd_ann_nabla k w c q x = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_nabla] THEN
  MATCH_MP_TAC CBDANN8_DD_SUPPORT THEN
  EXISTS_TAC `s:ann8_gl->bool` THEN ASM_REWRITE_TAC[RING_MATRIX_MUL]);;

let CBDANN8_DEL_SUPPORT = prove
 (`!(k:A ring) (w:A->real) (c:complex^2^2) (q:ann8_gl->complex)
    (s:ann8_gl->bool) (x:ann8_gl).
     number_field k /\
     closed_in (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k)) s /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ~(x IN s) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          ~(y IN s)
          ==> q y = Cx(&0))
     ==> cbd_ann_del k w c q x = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_del] THEN
  SUBGOAL_THEN
   `!n. cbd_ann_nabla (k:A ring) w n (q:ann8_gl->complex) (x:ann8_gl) =
        Cx(&0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC CBDANN8_NABLA_SUPPORT THEN
    EXISTS_TAC `s:ann8_gl->bool` THEN ASM_REWRITE_TAC[];
    CBDANN8_RING_TAC]);;

(* The package: at every infinite place there is a family th of operators,   *)
(* indexed by the complex 2 x 2 matrices (the fields at a real place, their  *)
(* complex linear parts at a complex place), with the properties below, in   *)
(* which the left Casimir operator is the Casimir element of H, E, F. The    *)
(* last two say that the operators respect the maps of the group that keep   *)
(* the lines in the directions of the fields, and the supports.              *)

let CBDANN8_REAL_PARTS = prove
 (`!z. real z ==> Cx(Re z) = z /\ Cx(Im z) = Cx(&0)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[REAL]; AP_TERM_TAC THEN ASM_MESON_TAC[real]]);;

let CBDANN8_THETA = prove
 (`!(k:A ring) (w:A->real).
     number_field k /\ w IN infinite_places k
     ==> ?th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex.
          (!(a:complex) b c d q.
              (w IN real_infinite_places k
               ==> real a /\ real b /\ real c /\ real d) /\
              q IN cbd_ann_smooth k
              ==> (\x. if x IN group_carrier
                              (general_linear_group(infinite_adele_ring k))
                       then th (ring_mat2 a b c d) q x else Cx(&0)) IN
                  cbd_ann_smooth k) /\
          (!c q r x.
              x IN group_carrier(general_linear_group(infinite_adele_ring k))
              /\
              (!y. y IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   ==> q y = r y)
              ==> th c q x = th c r x) /\
          (!c q1 q2 q3 q4 (a1:complex) (a2:complex) (a3:complex)
            (a4:complex) x.
              q1 IN cbd_ann_smooth k /\ q2 IN cbd_ann_smooth k /\
              q3 IN cbd_ann_smooth k /\ q4 IN cbd_ann_smooth k /\
              x IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> th c (\y. a1 * q1 y + a2 * q2 y + a3 * q3 y + a4 * q4 y) x =
                  a1 * th c q1 x + a2 * th c q2 x + a3 * th c q3 x +
                  a4 * th c q4 x) /\
          (!(z1:complex) z2 z3 z4 q x.
              (w IN real_infinite_places k
               ==> real z1 /\ real z2 /\ real z3 /\ real z4) /\
              q IN cbd_ann_smooth k /\
              x IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> th (ring_mat2 z1 z2 z3 z4) q x =
                  z1 * th (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&0))) q x +
                  z2 * th (ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&0)) (Cx(&0))) q x +
                  z3 * th (ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&1)) (Cx(&0))) q x +
                  z4 * th (ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&0)) (Cx(&1))) q x)
          /\
          (!(a1:complex) b1 c1 d1 (a2:complex) b2 c2 d2 q x.
              (w IN real_infinite_places k
               ==> real a1 /\ real b1 /\ real c1 /\ real d1 /\
                   real a2 /\ real b2 /\ real c2 /\ real d2) /\
              q IN cbd_ann_smooth k /\
              x IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> th (ring_mat2 a1 b1 c1 d1) (th (ring_mat2 a2 b2 c2 d2) q) x -
                  th (ring_mat2 a2 b2 c2 d2) (th (ring_mat2 a1 b1 c1 d1) q) x =
                  th (ring_mat2 (a2 * a1 + b2 * c1) (a2 * b1 + b2 * d1)
                                (c2 * a1 + d2 * c1) (c2 * b1 + d2 * d1)) q x -
                  th (ring_mat2 (a1 * a2 + b1 * c2) (a1 * b2 + b1 * d2)
                                (c1 * a2 + d1 * c2) (c1 * b2 + d1 * d2)) q x)
          /\
          (!(m1:complex) m2 m3 m4 (a:complex) b c d (a':complex) b' c' d'
            q x.
              (w IN real_infinite_places k
               ==> real m1 /\ real m2 /\ real m3 /\ real m4 /\
                   real a /\ real b /\ real c /\ real d /\
                   real a' /\ real b' /\ real c' /\ real d') /\
              ring_matrix (infinite_adele_ring k) x /\
              m1 * a + m2 * c = a' * m1 + b' * m3 /\
              m1 * b + m2 * d = a' * m2 + b' * m4 /\
              m3 * a + m4 * c = c' * m1 + d' * m3 /\
              m3 * b + m4 * d = c' * m2 + d' * m4
              ==> th (ring_mat2 a b c d)
                    (\y. q(ring_matrix_mul (infinite_adele_ring k)
                             (arch_inf_gl_incl_at k w
                                (ring_mat2 m1 m2 m3 m4)) y)) x =
                  th (ring_mat2 a' b' c' d') q
                    (ring_matrix_mul (infinite_adele_ring k)
                       (arch_inf_gl_incl_at k w (ring_mat2 m1 m2 m3 m4)) x))
          /\
          (!f x.
              f IN cbd_ann_smooth k /\
              x IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> arch_left_casimir k w f x =
                  --((Cx(&1 / &4) *
                      th (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1)))
                        (th (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1)))
                            f) x +
                      Cx(&1 / &2) *
                      th (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1)))
                        f x) +
                     th (ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&0)) (Cx(&0)))
                       (th (ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&1)) (Cx(&0)))
                           f) x)) /\
          (!c q (mp:ann8_gl->ann8_gl) x.
              (w IN real_infinite_places k ==> !i j. real(c$i$j)) /\
              (!n. (w IN real_infinite_places k ==> !i j. real(n$i$j))
                   ==> !t. mp(cbd_ann_line k x
                                (ring_matrix_mul (infinite_adele_ring k)
                                   (cbd_ann_unit k w n) x) t) =
                           cbd_ann_line k (mp x)
                             (ring_matrix_mul (infinite_adele_ring k)
                                (cbd_ann_unit k w n) (mp x)) t)
              ==> th c (\y. q(mp y)) x = th c q (mp x)) /\
          (!c q s x.
              closed_in (general_linear_topology (infinite_adele_ring k)
                           (infinite_adele_topology k)) s /\
              x IN group_carrier(general_linear_group(infinite_adele_ring k))
              /\ ~(x IN s) /\
              (!y. y IN group_carrier
                          (general_linear_group(infinite_adele_ring k)) /\
                   ~(y IN s)
                   ==> q y = Cx(&0))
              ==> th c q x = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(w:A->real) IN real_infinite_places k` THENL
   [EXISTS_TAC `cbd_ann_nabla (k:A ring) w` THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_NABLA_SMOOTH THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_NABLA_CONG THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_NABLA_LINCOMB4 THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `w:A->real`; `q:ann8_gl->complex`; `x:ann8_gl`;
        `z1:complex`; `z2:complex`; `z3:complex`; `z4:complex`]
       CBDANN8_NABLA_DECOMP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[CBDANN8_REAL_PARTS] THEN CBDANN8_RING_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_NABLA_COMMUTATOR THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      FIRST
       [MATCH_MP_TAC CBDANN8_REAL_MAT2 THEN
        ASM_SIMP_TAC[REAL_ADD; REAL_MUL] THEN NO_TAC;
        REPEAT GEN_TAC THEN STRIP_TAC THEN CBDANN8_MAT2_TAC THEN
        CBDANN8_RING_TAC];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_NABLA_LTRANS THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      FIRST
       [MATCH_MP_TAC CBDANN8_REAL_MAT2 THEN ASM_SIMP_TAC[] THEN NO_TAC;
        REPEAT GEN_TAC THEN STRIP_TAC THEN CBDANN8_MAT2_TAC THEN
        REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
        CBDANN8_RING_TAC];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_CASIMIR_REAL THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_NABLA_TRANSPORT THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_NABLA_SUPPORT THEN
      EXISTS_TAC `s:ann8_gl->bool` THEN ASM_REWRITE_TAC[]];
    EXISTS_TAC `cbd_ann_del (k:A ring) w` THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_DEL_SMOOTH THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_DEL_CONG THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_DEL_LINCOMB4 THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_DEL_DECOMP THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_DEL_COMMUTATOR THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_DEL_LTRANS THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_CASIMIR_COMPLEX THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_DEL_TRANSPORT THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_DEL_SUPPORT THEN
      EXISTS_TAC `s:ann8_gl->bool` THEN ASM_REWRITE_TAC[]]]);;

(* Lemmas with the package as hypothesis: the proof receives the assumed     *)
(* package (the hypotheses on the field and the place become assumptions,    *)
(* the properties are taken from it by number: 0 closure, 1                  *)
(* congruence, 2 four functions, 3 decomposition, 4 commutator, 5 left       *)
(* translations at the place, 6 the left Casimir operator, 7 transport, 8    *)
(* supports).                                                                *)

let cbdann8_pkg_prove =
  let body =
    (snd o dest_exists o rand o snd o strip_forall o concl) CBDANN8_THETA in
  let hyp_tm = mk_conj
   (`number_field (k:A ring) /\ (w:A->real) IN infinite_places k`,body) in
  fun (tm,tacfn) ->
    prove(mk_imp(hyp_tm,tm),
          DISCH_THEN(fun pk ->
            STRIP_ASSUME_TAC(CONJUNCT1 pk) THEN tacfn pk));;

let cbdann8_pk i pk = el i (CONJUNCTS(CONJUNCT2 pk));;

let cbdann8_unpkg lemma =
  prove(list_mk_forall([`k:A ring`; `w:A->real`],
          mk_imp(`number_field (k:A ring) /\ (w:A->real) IN infinite_places k`,
                 rand(concl lemma))),
        REPEAT GEN_TAC THEN DISCH_TAC THEN
        FIRST_ASSUM(X_CHOOSE_TAC
          `th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex` o
          MATCH_MP CBDANN8_THETA) THEN
        MATCH_MP_TAC lemma THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The matrix units, and the side conditions of the instances.               *)

let cbdann8_units =
  [`ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&0)):complex^2^2`;
   `ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&0)) (Cx(&0)):complex^2^2`;
   `ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&1)) (Cx(&0)):complex^2^2`;
   `ring_mat2 (Cx(&0)) (Cx(&0)) (Cx(&0)) (Cx(&1)):complex^2^2`];;

let cbdann8_unit_inst =
  vsubst (zip cbdann8_units
   [`u1:complex^2^2`; `u2:complex^2^2`; `u3:complex^2^2`; `u4:complex^2^2`]);;

let CBDANN8_SIDE_TAC ths =
  REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    CBDANN8_ADM_TAC THEN NO_TAC;
    ASM_SIMP_TAC ths THEN NO_TAC;
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CBDANN8_RING_TAC];;

(* The second order operators are bilinear in the two matrices.              *)

let CBDANN8_TH_SECOND =
  let cut u = vsubst [u,`u:complex^2^2`]
   `\y:ann8_gl.
       if y IN group_carrier(general_linear_group
                              (infinite_adele_ring (k:A ring)))
       then (th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex) u q y
       else Cx(&0)` in
  let cuts = map cut cbdann8_units in
  let tsub = vsubst (zip cuts
   [`t1:ann8_gl->complex`; `t2:ann8_gl->complex`; `t3:ann8_gl->complex`;
    `t4:ann8_gl->complex`]) in
  let avs = [`a1:complex`; `a2:complex`; `a3:complex`; `a4:complex`]
  and bvs = [`b1:complex`; `b2:complex`; `b3:complex`; `b4:complex`] in
  cbdann8_pkg_prove
 (cbdann8_unit_inst
   `!(a1:complex) a2 a3 a4 (b1:complex) b2 b3 b4 (q:ann8_gl->complex)
     (x:ann8_gl).
       (w IN real_infinite_places (k:A ring)
        ==> real a1 /\ real a2 /\ real a3 /\ real a4 /\
            real b1 /\ real b2 /\ real b3 /\ real b4) /\
       q IN cbd_ann_smooth k /\
       x IN group_carrier(general_linear_group(infinite_adele_ring k))
       ==> (th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex)
             (ring_mat2 a1 a2 a3 a4) (th (ring_mat2 b1 b2 b3 b4) q) x =
           a1 * (b1 * th u1 (th u1 q) x + b2 * th u1 (th u2 q) x +
                 b3 * th u1 (th u3 q) x + b4 * th u1 (th u4 q) x) +
           a2 * (b1 * th u2 (th u1 q) x + b2 * th u2 (th u2 q) x +
                 b3 * th u2 (th u3 q) x + b4 * th u2 (th u4 q) x) +
           a3 * (b1 * th u3 (th u1 q) x + b2 * th u3 (th u2 q) x +
                 b3 * th u3 (th u3 q) x + b4 * th u3 (th u4 q) x) +
           a4 * (b1 * th u4 (th u1 q) x + b2 * th u4 (th u2 q) x +
                 b3 * th u4 (th u3 q) x + b4 * th u4 (th u4 q) x)`,
  fun pk ->
  let p1 = cbdann8_pk 0 pk and p2 = cbdann8_pk 1 pk
  and p3 = cbdann8_pk 2 pk and dec = cbdann8_pk 3 pk in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   (tsub `(t1:ann8_gl->complex) IN cbd_ann_smooth (k:A ring) /\
          (t2:ann8_gl->complex) IN cbd_ann_smooth k /\
          (t3:ann8_gl->complex) IN cbd_ann_smooth k /\
          (t4:ann8_gl->complex) IN cbd_ann_smooth k`)
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC p1 THEN ASM_REWRITE_TAC[REAL_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (tsub
     `(th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex)
        (ring_mat2 a1 a2 a3 a4) (th (ring_mat2 b1 b2 b3 b4) q) (x:ann8_gl) =
      th (ring_mat2 a1 a2 a3 a4)
         (\y. b1 * (t1:ann8_gl->complex) y + b2 * (t2:ann8_gl->complex) y +
              b3 * (t3:ann8_gl->complex) y + b4 * (t4:ann8_gl->complex) y)
         x`)
  SUBST1_TAC THENL
   [MATCH_MP_TAC p2 THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:ann8_gl` THEN DISCH_TAC THEN
    MP_TAC(SPECL (bvs @ [`q:ann8_gl->complex`; `y:ann8_gl`]) dec) THEN
    ANTS_TAC THENL [CBDANN8_SIDE_TAC []; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   ([`ring_mat2 a1 a2 a3 a4:complex^2^2`] @ cuts @ bvs @ [`x:ann8_gl`])
   p3) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY (fun t ->
    MP_TAC(SPECL (avs @ [t; `x:ann8_gl`]) dec) THEN
    ANTS_TAC THENL [CBDANN8_SIDE_TAC []; DISCH_THEN SUBST1_TAC]) cuts THEN
  SUBGOAL_THEN
   (tsub (cbdann8_unit_inst
     `!c. (th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex) c
            (t1:ann8_gl->complex) (x:ann8_gl) = th c (th u1 q) x /\
          th c (t2:ann8_gl->complex) x = th c (th u2 q) x /\
          th c (t3:ann8_gl->complex) x = th c (th u3 q) x /\
          th c (t4:ann8_gl->complex) x = th c (th u4 q) x`))
  (fun t -> REWRITE_TAC[t]) THENL
   [GEN_TAC THEN REPEAT CONJ_TAC THEN
    (MATCH_MP_TAC p2 THEN CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[]]);
    CBDANN8_RING_TAC]);;

(* The second order operators and the left translations at the place.        *)

let CBDANN8_TH_LTRANS2 =
  let cut =
   `\z:ann8_gl.
       if z IN group_carrier(general_linear_group
                              (infinite_adele_ring (k:A ring)))
       then (th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex)
              (ring_mat2 n1' n2' n3' n4') f z
       else Cx(&0)` in
  let tsub = vsubst [cut,`tq:ann8_gl->complex`] in
  let mvs = [`m1:complex`; `m2:complex`; `m3:complex`; `m4:complex`]
  and avs = [`a:complex`; `b:complex`; `c:complex`; `d:complex`;
             `a':complex`; `b':complex`; `c':complex`; `d':complex`]
  and nvs = [`n1:complex`; `n2:complex`; `n3:complex`; `n4:complex`;
             `n1':complex`; `n2':complex`; `n3':complex`; `n4':complex`] in
  cbdann8_pkg_prove
 (`!(m1:complex) m2 m3 m4 (a:complex) b c d (a':complex) b' c' d'
    (n1:complex) n2 n3 n4 (n1':complex) n2' n3' n4'
    (f:ann8_gl->complex) (x:ann8_gl).
     (w IN real_infinite_places (k:A ring)
      ==> real m1 /\ real m2 /\ real m3 /\ real m4 /\
          real a /\ real b /\ real c /\ real d /\
          real a' /\ real b' /\ real c' /\ real d' /\
          real n1 /\ real n2 /\ real n3 /\ real n4 /\
          real n1' /\ real n2' /\ real n3' /\ real n4') /\
     ~(m1 * m4 - m2 * m3 = Cx(&0)) /\
     f IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     m1 * a + m2 * c = a' * m1 + b' * m3 /\
     m1 * b + m2 * d = a' * m2 + b' * m4 /\
     m3 * a + m4 * c = c' * m1 + d' * m3 /\
     m3 * b + m4 * d = c' * m2 + d' * m4 /\
     m1 * n1 + m2 * n3 = n1' * m1 + n2' * m3 /\
     m1 * n2 + m2 * n4 = n1' * m2 + n2' * m4 /\
     m3 * n1 + m4 * n3 = n3' * m1 + n4' * m3 /\
     m3 * n2 + m4 * n4 = n3' * m2 + n4' * m4
     ==> (th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex)
           (ring_mat2 a b c d)
           (th (ring_mat2 n1 n2 n3 n4)
               (\y. f(ring_matrix_mul (infinite_adele_ring k)
                        (arch_inf_gl_incl_at k w (ring_mat2 m1 m2 m3 m4))
                        y))) x =
         th (ring_mat2 a' b' c' d') (th (ring_mat2 n1' n2' n3' n4') f)
            (ring_matrix_mul (infinite_adele_ring k)
               (arch_inf_gl_incl_at k w (ring_mat2 m1 m2 m3 m4)) x)`,
  fun pk ->
  let p1 = cbdann8_pk 0 pk and p2 = cbdann8_pk 1 pk
  and p6 = cbdann8_pk 5 pk in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `arch_inf_gl_incl_at (k:A ring) w (ring_mat2 m1 m2 m3 m4) IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDANN8_INCL_GL THEN
    ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2] THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDANN8_REAL_MAT2 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (tsub `(tq:ann8_gl->complex) IN cbd_ann_smooth (k:A ring)`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC p1 THEN CBDANN8_SIDE_TAC []; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   (tsub
     `(th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex)
        (ring_mat2 a b c d)
        (\y. (tq:ann8_gl->complex)
               (ring_matrix_mul (infinite_adele_ring (k:A ring))
                  (arch_inf_gl_incl_at k w (ring_mat2 m1 m2 m3 m4)) y))
        (x:ann8_gl)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC p2 THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:ann8_gl` THEN DISCH_TAC THEN
    MP_TAC(SPECL (mvs @ nvs @ [`f:ann8_gl->complex`; `y:ann8_gl`]) p6) THEN
    ANTS_TAC THENL
     [CBDANN8_SIDE_TAC [CBDANN8_GL_MATRIX]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[CBDANN8_GL_MUL];
    ALL_TAC] THEN
  MP_TAC(SPECL (mvs @ avs @ [cut; `x:ann8_gl`]) p6) THEN
  ANTS_TAC THENL
   [CBDANN8_SIDE_TAC [CBDANN8_GL_MATRIX]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC p2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDANN8_GL_MUL THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[]]);;

(* The Casimir expression is invariant under conjugation: for the matrix m   *)
(* with the entries m1 ... m4 and r = 1 / det m, the matrices below are      *)
(* m H m^-1, m E m^-1, m F m^-1. The proof symmetrizes E F by the            *)
(* commutator, expands in the matrix units and ends with an identity of      *)
(* polynomials.                                                              *)

let cbdann8_h_tm =
  `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (--Cx(&1)):complex^2^2`;;

let cbdann8_ad_tms =
  [`ring_mat2 (r * (m1 * m4 + m2 * m3)) (--(Cx(&2) * r * m1 * m2))
              (Cx(&2) * r * m3 * m4)
              (--(r * (m1 * m4 + m2 * m3))):complex^2^2`;
   `ring_mat2 (--(r * m1 * m3)) (r * m1 * m1)
              (--(r * m3 * m3)) (r * m1 * m3):complex^2^2`;
   `ring_mat2 (r * m2 * m4) (--(r * m2 * m2))
              (r * m4 * m4) (--(r * m2 * m4)):complex^2^2`];;

let cbdann8_cas_inst =
  vsubst (zip (cbdann8_h_tm::cbdann8_ad_tms)
   [`x0:complex^2^2`; `x1:complex^2^2`; `x2:complex^2^2`; `x3:complex^2^2`])
  o cbdann8_unit_inst;;

let CBDANN8_TH_CASIMIR_AD = cbdann8_pkg_prove
 (list_mk_forall
   ([`m1:complex`; `m2:complex`; `m3:complex`; `m4:complex`; `r:complex`;
     `f:ann8_gl->complex`; `x:ann8_gl`],
    cbdann8_cas_inst
     `(w IN real_infinite_places (k:A ring)
       ==> real m1 /\ real m2 /\ real m3 /\ real m4 /\ real r) /\
      r * (m1 * m4 - m2 * m3) = Cx(&1) /\
      (f:ann8_gl->complex) IN cbd_ann_smooth k /\
      (x:ann8_gl) IN
      group_carrier(general_linear_group(infinite_adele_ring k))
      ==> (Cx(&1 / &4) *
           (th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex) x1
             (th x1 f) x +
           Cx(&1 / &2) * th x1 f x) +
          th x2 (th x3 f) x =
          (Cx(&1 / &4) * th x0 (th x0 f) x + Cx(&1 / &2) * th x0 f x) +
          th u2 (th u3 f) x`),
  fun pk ->
  let dec = cbdann8_pk 3 pk and com = cbdann8_pk 4 pk
  and sec = MATCH_MP CBDANN8_TH_SECOND pk in
  let ents m = snd(strip_comb m)
  and fx = [`f:ann8_gl->complex`; `x:ann8_gl`] in
  let hq = el 0 cbdann8_ad_tms and eq = el 1 cbdann8_ad_tms
  and fq = el 2 cbdann8_ad_tms
  and e0 = el 1 cbdann8_units and f0 = el 2 cbdann8_units in
  let half_tac (a,b) =
    let c = SPECL (ents a @ ents b @ fx) com in
    let l,r = dest_eq(rand(concl c)) in
    let sab = lhand l and sba = rand l in
    let rhs = vsubst [sab,`sab:complex`; sba,`sba:complex`; r,`lpq:complex`]
     `Cx(&1 / &2) * (sab + sba) + Cx(&1 / &2) * lpq` in
    MP_TAC c THEN ANTS_TAC THENL [CBDANN8_SIDE_TAC []; ALL_TAC] THEN
    DISCH_THEN(fun r1 ->
      SUBGOAL_THEN (mk_eq(sab,rhs)) SUBST1_TAC THENL
       [MP_TAC r1 THEN CBDANN8_RING_TAC; ALL_TAC]) THEN
    MAP_EVERY (fun t ->
      MP_TAC(SPECL (ents(hd(ents t)) @ fx) dec) THEN
      ANTS_TAC THENL [CBDANN8_SIDE_TAC []; DISCH_THEN SUBST1_TAC])
     [lhand r; rand r]
  and sterm (a,b) =
    MP_TAC(SPECL (ents a @ ents b @ fx) sec) THEN
    ANTS_TAC THENL [CBDANN8_SIDE_TAC []; DISCH_THEN SUBST1_TAC]
  and lterm a =
    MP_TAC(SPECL (ents a @ fx) dec) THEN
    ANTS_TAC THENL [CBDANN8_SIDE_TAC []; DISCH_THEN SUBST1_TAC] in
  REPEAT STRIP_TAC THEN
  half_tac (eq,fq) THEN half_tac (e0,f0) THEN
  MAP_EVERY sterm [hq,hq; eq,fq; fq,eq; cbdann8_h_tm,cbdann8_h_tm] THEN
  MAP_EVERY lterm [hq; cbdann8_h_tm] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  CBDANN8_RING_TAC);;

(* The left Casimir operator commutes with the left translations at the      *)
(* place.                                                                    *)

let CBDANN8_CASIMIR_LTRANS =
  let mvs = [`m1:complex`; `m2:complex`; `m3:complex`; `m4:complex`]
  and ents m = snd(strip_comb m)
  and fx = [`f:ann8_gl->complex`; `x:ann8_gl`] in
  let hq = el 0 cbdann8_ad_tms and eq = el 1 cbdann8_ad_tms
  and fq = el 2 cbdann8_ad_tms
  and e0 = el 1 cbdann8_units and f0 = el 2 cbdann8_units
  and h0 = cbdann8_h_tm in
  cbdann8_unpkg(cbdann8_pkg_prove
 (`!(m1:complex) m2 m3 m4 (f:ann8_gl->complex) (x:ann8_gl).
     (w IN real_infinite_places (k:A ring)
      ==> real m1 /\ real m2 /\ real m3 /\ real m4) /\
     ~(m1 * m4 - m2 * m3 = Cx(&0)) /\
     f IN cbd_ann_smooth k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> arch_left_casimir k w
           (\y. f(ring_matrix_mul (infinite_adele_ring k)
                    (arch_inf_gl_incl_at k w (ring_mat2 m1 m2 m3 m4)) y)) x =
         arch_left_casimir k w f
           (ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k w (ring_mat2 m1 m2 m3 m4)) x)`,
  fun pk ->
  let p6 = cbdann8_pk 5 pk and p7 = cbdann8_pk 6 pk
  and lt2 = MATCH_MP CBDANN8_TH_LTRANS2 pk
  and ad = MATCH_MP CBDANN8_TH_CASIMIR_AD pk in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?r. r * (m1 * m4 - m2 * m3) = Cx(&1) /\
        (w IN real_infinite_places (k:A ring) ==> real r)`
  (X_CHOOSE_THEN `r:complex` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `inv((m1:complex) * m4 - m2 * m3)` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LINV] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_INV THEN ASM_SIMP_TAC[REAL_SUB; REAL_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `arch_inf_gl_incl_at (k:A ring) w (ring_mat2 m1 m2 m3 m4) IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDANN8_INCL_GL THEN
    ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2] THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDANN8_REAL_MAT2 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (infinite_adele_ring (k:A ring))
      (arch_inf_gl_incl_at k w (ring_mat2 m1 m2 m3 m4)) (x:ann8_gl) IN
    group_carrier(general_linear_group(infinite_adele_ring k)) /\
    (\y. (f:ann8_gl->complex)
           (ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k w (ring_mat2 m1 m2 m3 m4)) y)) IN
    cbd_ann_smooth k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CBDANN8_GL_MUL; MATCH_MP_TAC CBDANN8_SMOOTH_LTRANS] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`\y. (f:ann8_gl->complex)
           (ring_matrix_mul (infinite_adele_ring (k:A ring))
              (arch_inf_gl_incl_at k w (ring_mat2 m1 m2 m3 m4)) y)`;
    `x:ann8_gl`] p7) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL
   [`f:ann8_gl->complex`;
    `ring_matrix_mul (infinite_adele_ring (k:A ring))
       (arch_inf_gl_incl_at k w (ring_mat2 m1 m2 m3 m4)) (x:ann8_gl)`] p7) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MAP_EVERY (fun (a,a',b,b') ->
    MP_TAC(SPECL (mvs @ ents a @ ents a' @ ents b @ ents b' @ fx) lt2) THEN
    ANTS_TAC THENL [CBDANN8_SIDE_TAC []; DISCH_THEN SUBST1_TAC])
   [h0,hq,h0,hq; e0,eq,f0,fq] THEN
  MP_TAC(SPECL (mvs @ ents h0 @ ents hq @ fx) p6) THEN
  ANTS_TAC THENL
   [CBDANN8_SIDE_TAC [CBDANN8_GL_MATRIX]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC ad THEN CBDANN8_SIDE_TAC []));;

(* The left Casimir operator of a function that is a combination of two     *)
(* functions carried along a map of the group respecting the lines in the    *)
(* directions of the fields. This one statement gives the congruence, the    *)
(* scalar multiples, the sums and the transport.                             *)

let CBDANN8_CASIMIR_REL2 =
  let cut y r = vsubst [y,`u:complex^2^2`; r,`r:ann8_gl->complex`]
   `\z:ann8_gl.
       if z IN group_carrier(general_linear_group
                              (infinite_adele_ring (k:A ring)))
       then (th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex) u r z
       else Cx(&0)` in
  let h0 = cbdann8_h_tm and e0 = el 1 cbdann8_units
  and f0 = el 2 cbdann8_units in
  let q = `q:ann8_gl->complex` and r1 = `r1:ann8_gl->complex`
  and r2 = `r2:ann8_gl->complex` and x = `x:ann8_gl`
  and mpx = `(mp:ann8_gl->ann8_gl) x` in
  cbdann8_unpkg(cbdann8_pkg_prove
 (`!(q:ann8_gl->complex) (r1:ann8_gl->complex) (r2:ann8_gl->complex)
    (c1:complex) (c2:complex) (mp:ann8_gl->ann8_gl) (x:ann8_gl).
     q IN cbd_ann_smooth (k:A ring) /\ r1 IN cbd_ann_smooth k /\
     r2 IN cbd_ann_smooth k /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> mp y IN
              group_carrier(general_linear_group(infinite_adele_ring k))) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> q y = c1 * r1 (mp y) + c2 * r2 (mp y)) /\
     (!y n. y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
            (w IN real_infinite_places k ==> !i j. real(n$i$j))
            ==> !t. mp(cbd_ann_line k y
                         (ring_matrix_mul (infinite_adele_ring k)
                            (cbd_ann_unit k w n) y) t) =
                    cbd_ann_line k (mp y)
                      (ring_matrix_mul (infinite_adele_ring k)
                         (cbd_ann_unit k w n) (mp y)) t) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> arch_left_casimir k w q x =
         c1 * arch_left_casimir k w r1 (mp x) +
         c2 * arch_left_casimir k w r2 (mp x)`,
  fun pk ->
  let p1 = cbdann8_pk 0 pk and p2 = cbdann8_pk 1 pk
  and p3 = cbdann8_pk 2 pk and p7 = cbdann8_pk 6 pk
  and p8 = cbdann8_pk 7 pk in
  let adm_tac =
    DISCH_TAC THEN MATCH_MP_TAC CBDANN8_REAL_MAT2 THEN
    SIMP_TAC[REAL_CX; REAL_NEG] in
  let so_tac (xm,ym) =
    let t1 = cut ym r1 and t2 = cut ym r2 in
    let msub = vsubst [xm,`xm:complex^2^2`; ym,`ym:complex^2^2`] in
    SUBGOAL_THEN
     (msub
       `(th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex) xm
          (th ym (q:ann8_gl->complex)) (x:ann8_gl) =
        c1 * th xm (th ym (r1:ann8_gl->complex))
               ((mp:ann8_gl->ann8_gl) x) +
        c2 * th xm (th ym (r2:ann8_gl->complex)) (mp x)`)
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       (vsubst [t1,`t1:ann8_gl->complex`; t2,`t2:ann8_gl->complex`]
         `(t1:ann8_gl->complex) IN cbd_ann_smooth (k:A ring) /\
          (t2:ann8_gl->complex) IN cbd_ann_smooth k`)
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC p1 THEN ASM_REWRITE_TAC[REAL_CX] THEN
        SIMP_TAC[REAL_NEG; REAL_CX];
        ALL_TAC] THEN
      USE_THEN "fo" (MP_TAC o SPECL
       [xm;
        msub `(th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex) ym
                (q:ann8_gl->complex)`;
        t1; t2; x]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [adm_tac; ALL_TAC] THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        X_GEN_TAC `z:ann8_gl` THEN DISCH_TAC THEN
        USE_THEN "fo" (MP_TAC o SPECL [ym; q; r1; r2; `z:ann8_gl`]) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [adm_tac; ALL_TAC] THEN
          REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "gi" (MP_TAC o SPEC `z:ann8_gl`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC THEN ASM_REWRITE_TAC[]];
        DISCH_THEN SUBST1_TAC] THEN
      BINOP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC p2 THEN
      (CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC;
         GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[]]);
      ALL_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "gi")
     (CONJUNCTS_THEN2 (LABEL_TAC "rel") (CONJUNCTS_THEN2 (LABEL_TAC "line")
        ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `(mp:ann8_gl->ann8_gl) x IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [USE_THEN "gi" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c (p:ann8_gl->complex) (s1:ann8_gl->complex) (s2:ann8_gl->complex)
       (y:ann8_gl).
       (w IN real_infinite_places (k:A ring) ==> !i j. real(c$i$j)) /\
       s1 IN cbd_ann_smooth k /\ s2 IN cbd_ann_smooth k /\
       y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
       (!z. z IN group_carrier(general_linear_group(infinite_adele_ring k))
            ==> p z = c1 * s1 ((mp:ann8_gl->ann8_gl) z) + c2 * s2 (mp z))
       ==> (th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex) c p y =
           c1 * th c s1 (mp y) + c2 * th c s2 (mp y)`
  (LABEL_TAC "fo") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "prel"))))) THEN
    TRANS_TAC EQ_TRANS
     `(th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex) c
        (\z. (\z:ann8_gl. c1 * (s1:ann8_gl->complex) z +
                          c2 * (s2:ann8_gl->complex) z +
                          Cx(&0) * s1 z + Cx(&0) * s1 z)
             ((mp:ann8_gl->ann8_gl) z)) (y:ann8_gl)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC p2 THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `z:ann8_gl` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "prel" (MP_TAC o SPEC `z:ann8_gl`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      CBDANN8_RING_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`c:complex^2^2`;
      `\z:ann8_gl. c1 * (s1:ann8_gl->complex) z +
                   c2 * (s2:ann8_gl->complex) z +
                   Cx(&0) * s1 z + Cx(&0) * s1 z`;
      `mp:ann8_gl->ann8_gl`; `y:ann8_gl`] p8) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `n:complex^2^2` THEN DISCH_TAC THEN
      USE_THEN "line" MATCH_MP_TAC THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL
     [`c:complex^2^2`; `s1:ann8_gl->complex`; `s2:ann8_gl->complex`;
      `s1:ann8_gl->complex`; `s1:ann8_gl->complex`; `c1:complex`;
      `c2:complex`; `Cx(&0)`; `Cx(&0)`; `(mp:ann8_gl->ann8_gl) y`] p3) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "gi" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    CBDANN8_RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (f,z) ->
    MP_TAC(SPECL [f; z] p7) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC])
   [q,x; r1,mpx; r2,mpx] THEN
  so_tac (h0,h0) THEN so_tac (e0,f0) THEN
  USE_THEN "fo" (MP_TAC o SPECL [h0; q; r1; r2; x]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [adm_tac; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  CBDANN8_RING_TAC));;

(* The cut-off of the left Casimir operator of a smooth function is smooth.  *)

let CBDANN8_CASIMIR_SMOOTH =
  let cut y r = vsubst [y,`u:complex^2^2`; r,`r:ann8_gl->complex`]
   `\z:ann8_gl.
       if z IN group_carrier(general_linear_group
                              (infinite_adele_ring (k:A ring)))
       then (th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex) u r z
       else Cx(&0)` in
  let h0 = cbdann8_h_tm and e0 = el 1 cbdann8_units
  and f0 = el 2 cbdann8_units and f = `f:ann8_gl->complex` in
  let t1 = cut h0 f and tf = cut f0 f in
  let ta = cut h0 t1 and tb = cut e0 tf in
  let tsub = vsubst
   [t1,`t1:ann8_gl->complex`; tf,`tf:ann8_gl->complex`;
    ta,`ta:ann8_gl->complex`; tb,`tb:ann8_gl->complex`;
    h0,`x0:complex^2^2`; e0,`u2:complex^2^2`; f0,`u3:complex^2^2`] in
  cbdann8_unpkg(cbdann8_pkg_prove
 (`!f:ann8_gl->complex.
     f IN cbd_ann_smooth (k:A ring)
     ==> (\x. if x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then arch_left_casimir k w f x else Cx(&0)) IN
         cbd_ann_smooth k`,
  fun pk ->
  let p1 = cbdann8_pk 0 pk and p2 = cbdann8_pk 1 pk
  and p7 = cbdann8_pk 6 pk in
  let cut_tac =
    CONJ_TAC THEN MATCH_MP_TAC p1 THEN ASM_REWRITE_TAC[REAL_CX] THEN
    SIMP_TAC[REAL_NEG; REAL_CX] in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   (tsub `(t1:ann8_gl->complex) IN cbd_ann_smooth (k:A ring) /\
          (tf:ann8_gl->complex) IN cbd_ann_smooth k`)
  STRIP_ASSUME_TAC THENL [cut_tac; ALL_TAC] THEN
  SUBGOAL_THEN
   (tsub `(ta:ann8_gl->complex) IN cbd_ann_smooth (k:A ring) /\
          (tb:ann8_gl->complex) IN cbd_ann_smooth k`)
  STRIP_ASSUME_TAC THENL [cut_tac; ALL_TAC] THEN
  MATCH_MP_TAC CBDANN8_SMOOTH_EQ THEN
  EXISTS_TAC
   (tsub `\x:ann8_gl.
             (--Cx(&1 / &4)) * (ta:ann8_gl->complex) x +
             Cx(&1) * (\x. (--Cx(&1 / &2)) * (t1:ann8_gl->complex) x +
                           (--Cx(&1)) * (tb:ann8_gl->complex) x) x`) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDANN8_SMOOTH_LINCOMB THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC CBDANN8_SMOOTH_LINCOMB THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [f; `x:ann8_gl`] p7) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   (tsub
     `(th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex) x0
        (t1:ann8_gl->complex) (x:ann8_gl) = th x0 (th x0 f) x /\
      th u2 (tf:ann8_gl->complex) x = th u2 (th u3 f) x`)
  (fun t -> REWRITE_TAC[t]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC p2 THEN
    (CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC;
       GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[]]);
    CBDANN8_RING_TAC]));;

(* Finite sums.                                                              *)

let CBDANN8_CASIMIR_VSUM = prove
 (`!(k:A ring) (w:A->real) (f:num->ann8_gl->complex).
     number_field k /\ w IN infinite_places k
     ==> !m. (!j. j < m ==> f j IN cbd_ann_smooth k)
             ==> !x. x IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                     ==> arch_left_casimir k w
                           (\y. vsum {j | j < m} (\j. f j y)) x =
                         vsum {j | j < m}
                              (\j. arch_left_casimir k w (f j) x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [SUBGOAL_THEN `{j:num | j < 0} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; LT]; ALL_TAC] THEN
    REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`\y:ann8_gl. Cx(&0)`; `\y:ann8_gl. Cx(&0)`; `\y:ann8_gl. Cx(&0)`;
      `Cx(&0)`; `Cx(&0)`; `\y:ann8_gl. y`; `x:ann8_gl`] o
     MATCH_MP CBDANN8_CASIMIR_REL2) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CBDANN8_SMOOTH_CONST; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
      DISCH_THEN SUBST1_TAC THEN CBDANN8_RING_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(j:num) < m` THEN ARITH_TAC;
    DISCH_TAC] THEN
  X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:num->ann8_gl->complex) m IN cbd_ann_smooth (k:A ring) /\
    (\y. vsum {j | j < m} (\j. (f:num->ann8_gl->complex) j y)) IN
    cbd_ann_smooth k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `f:num->ann8_gl->complex`]
      CBDANN8_SMOOTH_VSUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `{j:num | j < m}`) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `(i:num) < m` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `{j:num | j < SUC m} = m INSERT {j | j < m}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LT]; ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`\y:ann8_gl. (f:num->ann8_gl->complex) m y +
                 vsum {j | j < m} (\j. f j y)`;
    `(f:num->ann8_gl->complex) m`;
    `\y:ann8_gl. vsum {j | j < m} (\j. (f:num->ann8_gl->complex) j y)`;
    `Cx(&1)`; `Cx(&1)`; `\y:ann8_gl. y`; `x:ann8_gl`] o
   MATCH_MP CBDANN8_CASIMIR_REL2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN
    MATCH_MP_TAC CBDANN8_SMOOTH_ADD THEN ASM_REWRITE_TAC[ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The left Casimir operator of a function that vanishes outside a closed    *)
(* set vanishes there.                                                       *)

let CBDANN8_CASIMIR_SUPPORT = cbdann8_unpkg(cbdann8_pkg_prove
 (`!(f:ann8_gl->complex) (s:ann8_gl->bool) (x:ann8_gl).
     f IN cbd_ann_smooth (k:A ring) /\
     closed_in (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k)) s /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ~(x IN s) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          ~(y IN s)
          ==> f y = Cx(&0))
     ==> arch_left_casimir k (w:A->real) f x = Cx(&0)`,
  fun pk ->
  let p7 = cbdann8_pk 6 pk and p9 = cbdann8_pk 8 pk in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:ann8_gl->complex`; `x:ann8_gl`] p7) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!c (y:ann8_gl).
       y IN group_carrier(general_linear_group
                           (infinite_adele_ring (k:A ring))) /\
       ~(y IN s)
       ==> (th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex) c f y =
           Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC p9 THEN
    EXISTS_TAC `s:ann8_gl->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c n. (th:complex^2^2->(ann8_gl->complex)->ann8_gl->complex) c
            (th n (f:ann8_gl->complex)) (x:ann8_gl) = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC p9 THEN
    EXISTS_TAC `s:ann8_gl->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CBDANN8_RING_TAC));;

(* The group of the invertible matrices: equivariance under right            *)
(* multiplication and under the inverse of left multiplication in the forms  *)
(* in which the left Casimir operator is carried along.                      *)

let CBDANN8_GL_GROUP = prove
 (`!k:A ring.
     ring_matrix_mul (infinite_adele_ring k):ann8_gl->ann8_gl->ann8_gl =
     group_mul (general_linear_group(infinite_adele_ring k))`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let CBDANN8_RIGHT_FORM = prove
 (`!(k:A ring) (p:ann8_gl->complex) (h:ann8_gl) (c:complex).
     h IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> ((!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
               ==> p(ring_matrix_mul (infinite_adele_ring k) x h) = c * p x)
          <=>
          (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
               ==> p y =
                   c * p(ring_matrix_mul (infinite_adele_ring k) y
                          (group_inv (general_linear_group
                                       (infinite_adele_ring k)) h))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CBDANN8_GL_GROUP] THEN DISCH_TAC THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `y:ann8_gl` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
        (y:ann8_gl)
        (group_inv (general_linear_group(infinite_adele_ring k)) h)`) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_RULE
     `group_mul (G:A group) (group_mul G y (group_inv G h)) h = y`];
    X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
        (x:ann8_gl) h`) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_RULE
     `group_mul (G:A group) (group_mul G x h) (group_inv G h) = x`]]);;

let CBDANN8_LEFT_FORM = prove
 (`!(k:A ring) (p:ann8_gl->complex) (gx:ann8_gl) (c:complex).
     gx IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> ((!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
               ==> p(group_inv (general_linear_group(infinite_adele_ring k))
                       (ring_matrix_mul (infinite_adele_ring k) x gx)) =
                   c * p(group_inv (general_linear_group
                                     (infinite_adele_ring k)) x)) <=>
          (!z. z IN group_carrier(general_linear_group(infinite_adele_ring k))
               ==> p z =
                   c * p(ring_matrix_mul (infinite_adele_ring k) gx z)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CBDANN8_GL_GROUP] THEN DISCH_TAC THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `z:ann8_gl` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `group_inv (general_linear_group(infinite_adele_ring (k:A ring)))
        (group_mul (general_linear_group(infinite_adele_ring k))
           (gx:ann8_gl) z)`) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_INV; GROUP_RULE
     `group_inv G (group_mul (G:A group)
                    (group_inv G (group_mul G gx z)) gx) = z`];
    X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `group_inv (general_linear_group(infinite_adele_ring (k:A ring)))
        (group_mul (general_linear_group(infinite_adele_ring k))
           (x:ann8_gl) gx)`) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_RULE
     `group_mul (G:A group) gx (group_inv G (group_mul G x gx)) =
      group_inv G x`]]);;

(* Right multiplication respects the lines in the directions of the fields.  *)

let CBDANN8_RMUL_LINE = prove
 (`!(k:A ring) (w:A->real) (n:complex^2^2) (y:ann8_gl) (h:ann8_gl) (t:real).
     w IN infinite_places k /\
     (w IN real_infinite_places k ==> !i j. real(n$i$j)) /\
     ring_matrix (infinite_adele_ring k) y /\
     ring_matrix (infinite_adele_ring k) h
     ==> ring_matrix_mul (infinite_adele_ring k)
           (cbd_ann_line k y
              (ring_matrix_mul (infinite_adele_ring k)
                 (cbd_ann_unit k w n) y) t) h =
         cbd_ann_line k (ring_matrix_mul (infinite_adele_ring k) y h)
           (ring_matrix_mul (infinite_adele_ring k) (cbd_ann_unit k w n)
              (ring_matrix_mul (infinite_adele_ring k) y h)) t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring (k:A ring)) (cbd_ann_unit k w n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDANN8_UNIT_MATRIX THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[CBDANN8_MUL_LINE; RING_MATRIX_MUL; RING_MATRIX_MUL_ASSOC]);;

(* The left Casimir operator and right multiplication.                       *)

let CBDANN8_CASIMIR_RIGHT_EQUIV = prove
 (`!(k:A ring) (w:A->real) (f:ann8_gl->complex) (h:ann8_gl) (c:complex).
     number_field k /\ w IN infinite_places k /\ f IN cbd_ann_smooth k /\
     h IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> f y = c * f(ring_matrix_mul (infinite_adele_ring k) y h))
     ==> !x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> arch_left_casimir k w f x =
                 c * arch_left_casimir k w f
                       (ring_matrix_mul (infinite_adele_ring k) x h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "eq"))))) THEN
  X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`f:ann8_gl->complex`; `f:ann8_gl->complex`; `f:ann8_gl->complex`;
    `c:complex`; `Cx(&0)`;
    `\y:ann8_gl. ring_matrix_mul (infinite_adele_ring (k:A ring)) y
                   (h:ann8_gl)`;
    `x:ann8_gl`]
   (MATCH_MP CBDANN8_CASIMIR_REL2
     (CONJ (ASSUME `number_field (k:A ring)`)
           (ASSUME `(w:A->real) IN infinite_places k`)))) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC `y:ann8_gl` THEN DISCH_TAC THEN
      MATCH_MP_TAC CBDANN8_GL_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:ann8_gl` THEN DISCH_TAC THEN
      USE_THEN "eq" (MP_TAC o SPEC `y:ann8_gl`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      CBDANN8_RING_TAC;
      MAP_EVERY X_GEN_TAC [`y:ann8_gl`; `n:complex^2^2`] THEN STRIP_TAC THEN
      GEN_TAC THEN MATCH_MP_TAC CBDANN8_RMUL_LINE THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC CBDANN8_GL_MATRIX THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC THEN CBDANN8_RING_TAC]);;

(* An invertible matrix is the product of the inclusion at the place of its  *)
(* component there and of a matrix that is trivial at the place; the second  *)
(* factor commutes with the unit matrices at the place.                      *)

let cbdann8_split_ms =
  [`((gx:ann8_gl)$1$1) (infinite_place_embedding (k:A ring) w)`;
   `((gx:ann8_gl)$1$2) (infinite_place_embedding (k:A ring) w)`;
   `((gx:ann8_gl)$2$1) (infinite_place_embedding (k:A ring) w)`;
   `((gx:ann8_gl)$2$2) (infinite_place_embedding (k:A ring) w)`];;

let cbdann8_split_inst =
  let a = list_mk_comb
   (`ring_mat2:complex->complex->complex->complex->complex^2^2`,
    cbdann8_split_ms) in
  let g1 = vsubst [a,`a:complex^2^2`]
   `cbd_ann_line (k:A ring)
      (cbd_ann_line k (gx:ann8_gl) (cbd_ann_unit k w a) (-- &1))
      (cbd_ann_unit k w (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))))
      (&1)` in
  vsubst ([a,`a:complex^2^2`; g1,`g1:ann8_gl`] @
          zip cbdann8_split_ms
           [`m1:complex`; `m2:complex`; `m3:complex`; `m4:complex`]);;

let CBDANN8_SPLIT = prove
 (list_mk_forall([`k:A ring`; `w:A->real`; `gx:ann8_gl`],
   cbdann8_split_inst
   `w IN infinite_places (k:A ring) /\
    (gx:ann8_gl) IN group_carrier(general_linear_group(infinite_adele_ring k))
    ==> (w IN real_infinite_places k
         ==> real m1 /\ real m2 /\ real m3 /\ real m4) /\
        ~(m1 * m4 - m2 * m3 = Cx(&0)) /\
        (g1:ann8_gl) IN
        group_carrier(general_linear_group(infinite_adele_ring k)) /\
        (!y:ann8_gl. ring_matrix (infinite_adele_ring k) y
             ==> ring_matrix_mul (infinite_adele_ring k)
                   (arch_inf_gl_incl_at k w a)
                   (ring_matrix_mul (infinite_adele_ring k) g1 y) =
                 ring_matrix_mul (infinite_adele_ring k) gx y) /\
        (!(n:complex^2^2) (y:ann8_gl).
               (w IN real_infinite_places k ==> !i j. real(n$i$j)) /\
               ring_matrix (infinite_adele_ring k) y
               ==> ring_matrix_mul (infinite_adele_ring k) g1
                     (ring_matrix_mul (infinite_adele_ring k)
                        (cbd_ann_unit k w n) y) =
                   ring_matrix_mul (infinite_adele_ring k)
                     (cbd_ann_unit k w n)
                     (ring_matrix_mul (infinite_adele_ring k) g1 y))`),
  let ent_tac =
    CBDANN8_ENTRIES_TAC [] THEN CBDANN8_MAT2_TAC THEN REWRITE_TAC[ARITH] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    ASM_SIMP_TAC[INFINITE_ADELE_CNJ; CNJ_CX] THEN CBDANN8_RING_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN8_PLACE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
  FIRST_ASSUM(LABEL_TAC "det" o CONJUNCT2 o
    GEN_REWRITE_RULE I [CBDANN8_IN_GL]) THEN
  SUBGOAL_THEN
   `!i j. (gx:ann8_gl)$i$j IN ring_carrier(infinite_adele_ring (k:A ring))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[CBDANN8_MATRIX_ALL]; ALL_TAC] THEN
  SUBGOAL_THEN
   (cbdann8_split_inst
     `w IN real_infinite_places (k:A ring)
      ==> real m1 /\ real m2 /\ real m3 /\ real m4`)
  ASSUME_TAC THENL
   [DISCH_TAC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC INFINITE_ADELE_REAL_AT_REAL_EMBEDDING THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[REAL_INFINITE_PLACE_EMBEDDING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (cbdann8_split_inst
     `(w IN real_infinite_places (k:A ring)
       ==> !i j. real((a:complex^2^2)$i$j)) /\
      (w IN real_infinite_places k
       ==> !i j. real((ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))
                       :complex^2^2)$i$j))`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CBDANN8_REAL_MAT2 THEN
    ASM_SIMP_TAC[REAL_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (cbdann8_split_inst
     `ring_matrix (infinite_adele_ring (k:A ring)) (g1:ann8_gl)`)
  ASSUME_TAC THENL
   [CBDANN8_GEN_MATRIX_TAC THEN ASM_SIMP_TAC[CBDANN8_LINE_MATRIX];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "det" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[CBDANN8_IN_GL] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CBDANN8_LINE_ENTRY; CBDANN8_UNIT_ENTRY; ARITH;
                 RING_MAT2_COMPONENT] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    ASM_SIMP_TAC[INFINITE_ADELE_CNJ; CNJ_CX] THEN
    USE_THEN "det" (MP_TAC o SPEC `s:A->complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CBDANN8_RING_TAC;
    X_GEN_TAC `y:ann8_gl` THEN DISCH_TAC THEN ent_tac;
    MAP_EVERY X_GEN_TAC [`n:complex^2^2`; `y:ann8_gl`] THEN STRIP_TAC THEN
    ent_tac]);;

(* The left Casimir operator and left multiplication.                        *)

let CBDANN8_CASIMIR_LEFT_EQUIV =
  let sub = cbdann8_split_inst in
  prove
 (`!(k:A ring) (w:A->real) (f:ann8_gl->complex) (gx:ann8_gl) (c:complex).
     number_field k /\ w IN infinite_places k /\ f IN cbd_ann_smooth k /\
     gx IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> f y = c * f(ring_matrix_mul (infinite_adele_ring k) gx y))
     ==> !x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> arch_left_casimir k w f x =
                 c * arch_left_casimir k w f
                       (ring_matrix_mul (infinite_adele_ring k) gx x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "eq"))))) THEN
  X_GEN_TAC `x:ann8_gl` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `gx:ann8_gl`] CBDANN8_SPLIT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fac")
     (LABEL_TAC "com"))))) THEN
  SUBGOAL_THEN
   (sub `arch_inf_gl_incl_at (k:A ring) w a IN
         group_carrier(general_linear_group(infinite_adele_ring k))`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDANN8_INCL_GL THEN
    ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2] THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDANN8_REAL_MAT2 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (sub `(\z. (f:ann8_gl->complex)
                (ring_matrix_mul (infinite_adele_ring (k:A ring))
                   (arch_inf_gl_incl_at k w a) z)) IN cbd_ann_smooth k`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDANN8_SMOOTH_LTRANS THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`f:ann8_gl->complex`;
    sub `\z. (f:ann8_gl->complex)
               (ring_matrix_mul (infinite_adele_ring (k:A ring))
                  (arch_inf_gl_incl_at k w a) z)`;
    sub `\z. (f:ann8_gl->complex)
               (ring_matrix_mul (infinite_adele_ring (k:A ring))
                  (arch_inf_gl_incl_at k w a) z)`;
    `c:complex`; `Cx(&0)`;
    sub `\y:ann8_gl. ring_matrix_mul (infinite_adele_ring (k:A ring))
                       (g1:ann8_gl) y`;
    `x:ann8_gl`]
   (MATCH_MP CBDANN8_CASIMIR_REL2
     (CONJ (ASSUME `number_field (k:A ring)`)
           (ASSUME `(w:A->real) IN infinite_places k`)))) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC `y:ann8_gl` THEN DISCH_TAC THEN
      MATCH_MP_TAC CBDANN8_GL_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:ann8_gl` THEN DISCH_TAC THEN
      USE_THEN "fac" (MP_TAC o SPEC `y:ann8_gl`) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC CBDANN8_GL_MATRIX THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "eq" (MP_TAC o SPEC `y:ann8_gl`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      CBDANN8_RING_TAC;
      MAP_EVERY X_GEN_TAC [`y:ann8_gl`; `n:complex^2^2`] THEN STRIP_TAC THEN
      GEN_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
      ASM_SIMP_TAC[CBDANN8_MUL_LINE; CBDANN8_GL_MATRIX; RING_MATRIX_MUL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN USE_THEN "com" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL
   (map sub [`m1:complex`; `m2:complex`; `m3:complex`; `m4:complex`] @
    [`f:ann8_gl->complex`;
     sub `ring_matrix_mul (infinite_adele_ring (k:A ring)) (g1:ann8_gl)
            (x:ann8_gl)`])
   (MATCH_MP CBDANN8_CASIMIR_LTRANS
     (CONJ (ASSUME `number_field (k:A ring)`)
           (ASSUME `(w:A->real) IN infinite_places k`)))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC CBDANN8_GL_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "fac" (MP_TAC o SPEC `x:ann8_gl`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CBDANN8_GL_MATRIX THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  CBDANN8_RING_TAC);;

(* The functions of the type of a character at every place: zero outside    *)
(* the group and equivariant on the right under the groups at the places.    *)

let CBDANN8_CUT_CHAR = prove
 (`!(k:A ring) (ro:(A->real)->complex^2^2->complex) (f:ann8_gl->complex).
     f IN arch_factor_cut_submodule k
            ((\w. 1),(\w i. 1,(\m (r:num) (s:num). ro w m))) <=>
     (!x. ~(x IN group_carrier(general_linear_group(infinite_adele_ring k)))
          ==> f x = Cx(&0)) /\
     (!w m x. w IN infinite_places k /\ m IN arch_row_isometry0 k w /\
              x IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> f(ring_matrix_mul (infinite_adele_ring k) x
                      (arch_inf_gl_incl_at k w m)) =
                  ro w m * f x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[arch_factor_cut_submodule; arch_factor_type_submodule_at] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM; ARITH_RULE `i < 1 <=> i = 0`; SING_GSPEC;
              IMAGE_CLAUSES; UNIONS_1; NUMSEG_SING; VSUM_SING; IN_SING] THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MAP_EVERY X_GEN_TAC [`w:A->real`; `m:complex^2^2`; `x:ann8_gl`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `w:A->real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    W(fun (_,gl) ->
      let s2 = rand(rand(lhand gl)) in
      let s1 = rand s2 in
      let args =
       [`\x:ann8_gl. ring_matrix_mul (infinite_adele_ring (k:A ring)) x
                       (arch_inf_gl_incl_at k w m)`;
        `(ro:(A->real)->complex^2^2->complex) w m`;
        `group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))
         :ann8_gl->bool`] in
      MP_TAC(ISPECL (s2::args) COMPLEX_FUNCTION_SPAN_EQUIVARIANT) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC(ISPECL (s1::args) COMPLEX_FUNCTION_SPAN_EQUIVARIANT) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN CBDANN8_RING_TAC;
        DISCH_THEN(fun th -> DISCH_THEN(fun fin ->
          MP_TAC(MATCH_MP (MATCH_MP th fin)
           (ASSUME `(x:ann8_gl) IN
                    group_carrier(general_linear_group
                                   (infinite_adele_ring (k:A ring)))`)))) THEN
        REWRITE_TAC[]]);
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `\j:num. (f:ann8_gl->complex)` THEN
    EXISTS_TAC `\j:num. Cx(&1)` THEN
    REWRITE_TAC[COMPLEX_MUL_LID; ETA_AX] THEN ASM_SIMP_TAC[]]);;

(* The bi-finite functions of the type of a character.                       *)

let CBDANN8_BI_FINITE_CHAR = prove
 (`!(k:A ring) (chi:(A->real)->complex^2^2->complex) (fa:ann8_gl->complex).
     is_arch_factor_bi_finite k (arch_type_of_char chi) fa <=>
     (!x. ~(x IN group_carrier(general_linear_group(infinite_adele_ring k)))
          ==> fa x = Cx(&0)) /\
     (!w m x. w IN infinite_places k /\ m IN arch_row_isometry0 k w /\
              x IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> fa(group_inv (general_linear_group(infinite_adele_ring k))
                       (ring_matrix_mul (infinite_adele_ring k) x
                          (arch_inf_gl_incl_at k w m))) =
                  chi w m *
                  fa(group_inv (general_linear_group(infinite_adele_ring k))
                       x)) /\
     (!w m x. w IN infinite_places k /\ m IN arch_row_isometry0 k w /\
              x IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> fa(ring_matrix_mul (infinite_adele_ring k) x
                       (arch_inf_gl_incl_at k w m)) =
                  chi w (ring_mat2 (m$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1)) *
                  fa x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_arch_factor_bi_finite; arch_type_of_char;
              arch_factor_dual_cut_submodule; arch_rep_dual;
              CBDANN8_CUT_CHAR] THEN
  SUBGOAL_THEN
   `!(w:A->real) (m:complex^2^2) (x:ann8_gl).
       w IN infinite_places k /\ m IN arch_row_isometry0 k w /\
       x IN group_carrier(general_linear_group(infinite_adele_ring k))
       ==> ring_matrix_mul (infinite_adele_ring k) x
             (arch_inf_gl_incl_at k w m) IN
           group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDANN8_GL_MUL THEN
    ASM_SIMP_TAC[ARCH_ROW_ISOMETRY0_INCL_IN_GL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The cut-off of the left Casimir operator of a test factor is a test       *)
(* factor, of the same bi-finite type; so the algebra is stable.             *)

let cbdann8_at th =
  MATCH_MP th (CONJ (ASSUME `number_field (k:A ring)`)
                    (ASSUME `(w:A->real) IN infinite_places k`));;

let CBDANN8_CASIMIR_TEST_FACTOR = prove
 (`!(k:A ring) (w:A->real) (f:ann8_gl->complex).
     number_field k /\ w IN infinite_places k /\ is_arch_test_factor k f
     ==> is_arch_test_factor k
           (\x. if x IN group_carrier
                         (general_linear_group(infinite_adele_ring k))
                then arch_left_casimir k w f x else Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CBDANN8_TEST_FACTOR] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:ann8_gl->bool` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(cbdann8_at CBDANN8_CASIMIR_SMOOTH) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `c:ann8_gl->bool` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:ann8_gl` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(cbdann8_at CBDANN8_CASIMIR_SUPPORT) THEN
  EXISTS_TAC `c:ann8_gl->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
  REWRITE_TAC[HAUSDORFF_SPACE_INFINITE_ADELE_TOPOLOGY;
              TOPSPACE_INFINITE_ADELE_TOPOLOGY]);;

let CBDANN8_CASIMIR_BI_FINITE =
  let sub = vsubst
   [`arch_inf_gl_incl_at (k:A ring) v m`,`gx:ann8_gl`;
    `general_linear_group(infinite_adele_ring (k:A ring)):(ann8_gl)group`,
    `gg:(ann8_gl)group`;
    `infinite_adele_ring (k:A ring)`,`rr:((A->complex)->complex)ring`] in
  let lcf = `arch_left_casimir (k:A ring) w f`
  and cl = `(chi:(A->real)->complex^2^2->complex) v m`
  and cr = `(chi:(A->real)->complex^2^2->complex) v
              (ring_mat2 ((m:complex^2^2)$2$2) (--(m$1$2)) (--(m$2$1))
                          (m$1$1))`
  and g = `arch_inf_gl_incl_at (k:A ring) v m`
  and ginv = sub `group_inv (gg:(ann8_gl)group) (gx:ann8_gl)` in
  let kf = [`k:A ring`; `f:ann8_gl->complex`]
  and kwf = [`k:A ring`; `w:A->real`; `f:ann8_gl->complex`] in
  prove
 (`!(k:A ring) (w:A->real) (chi:(A->real)->complex^2^2->complex)
    (f:ann8_gl->complex).
     number_field k /\ w IN infinite_places k /\ f IN cbd_ann_smooth k /\
     is_arch_factor_bi_finite k (arch_type_of_char chi) f
     ==> is_arch_factor_bi_finite k (arch_type_of_char chi)
           (\x. if x IN group_carrier
                         (general_linear_group(infinite_adele_ring k))
                then arch_left_casimir k w f x else Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CBDANN8_BI_FINITE_CHAR] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "linv") (LABEL_TAC "rt")))))) THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THEN
  (MAP_EVERY X_GEN_TAC [`v:A->real`; `m:complex^2^2`; `x:ann8_gl`] THEN
   STRIP_TAC THEN
  SUBGOAL_THEN (sub `(gx:ann8_gl) IN group_carrier (gg:(ann8_gl)group)`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC
     ARCH_ROW_ISOMETRY0_INCL_IN_GL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (sub `group_inv gg (ring_matrix_mul rr (x:ann8_gl) gx) IN
         group_carrier (gg:(ann8_gl)group) /\
         group_inv gg x IN group_carrier gg /\
         ring_matrix_mul rr x gx IN group_carrier gg /\
         group_inv gg gx IN group_carrier gg`)
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV; CBDANN8_GL_MUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]) THENL
   [SUBGOAL_THEN
     (sub `!x. x IN group_carrier (gg:(ann8_gl)group)
               ==> (f:ann8_gl->complex)
                     (group_inv gg (ring_matrix_mul rr x gx)) =
                   (chi:(A->real)->complex^2^2->complex) v m *
                   f(group_inv gg x)`)
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "linv" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL (kf @ [g; cl]) CBDANN8_LEFT_FORM) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL (kwf @ [g; cl]) CBDANN8_CASIMIR_LEFT_EQUIV) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; lcf; g; cl] CBDANN8_LEFT_FORM) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN
     (sub `!x. x IN group_carrier (gg:(ann8_gl)group)
               ==> (f:ann8_gl->complex) (ring_matrix_mul rr x gx) =
                   (chi:(A->real)->complex^2^2->complex) v
                     (ring_mat2 ((m:complex^2^2)$2$2) (--(m$1$2)) (--(m$2$1))
                          (m$1$1)) *
                   f x`)
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "rt" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL (kf @ [g; cr]) CBDANN8_RIGHT_FORM) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL (kwf @ [ginv; cr]) CBDANN8_CASIMIR_RIGHT_EQUIV) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; lcf; g; cr] CBDANN8_RIGHT_FORM) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let CBDANN8_CUTOFF_ALGEBRA = prove
 (`!(k:A ring) (w:A->real) (chis:((A->real)->complex^2^2->complex)->bool)
    (fa:ann8_gl->complex).
     number_field k /\ w IN infinite_places k /\
     fa IN cbd_arch_algebra k chis
     ==> (\x. if x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then arch_left_casimir k w fa x else Cx(&0)) IN
         cbd_arch_algebra k chis`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `faj:num->ann8_gl->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "fj") SUBST1_TAC))) THEN
  EXISTS_TAC `m:num` THEN
  EXISTS_TAC
   `\(j:num) (x:ann8_gl).
       if x IN group_carrier(general_linear_group
                              (infinite_adele_ring (k:A ring)))
       then arch_left_casimir k w ((faj:num->ann8_gl->complex) j) x
       else Cx(&0)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "fj" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `chi:(A->real)->complex^2^2->complex`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `chi:(A->real)->complex^2^2->complex` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CBDANN8_CASIMIR_TEST_FACTOR THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CBDANN8_CASIMIR_BI_FINITE THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CBDANN8_TEST_FACTOR]) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:ann8_gl` THEN
  ASM_CASES_TAC
   `(x:ann8_gl) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))` THEN
  ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPEC `m:num` (cbdann8_at
     (ISPECL [`k:A ring`; `w:A->real`; `faj:num->ann8_gl->complex`]
       CBDANN8_CASIMIR_VSUM))) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "fj" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[CBDANN8_TEST_FACTOR] THEN STRIP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]]);;

(* The cut-off of the left Casimir operator of a bi-invariant smooth         *)
(* function is bi-invariant.                                                 *)

let CBDANN8_AT_MAT2 = prove
 (`!(m:ann8_gl) (e:A->complex).
     ((lambda i j. (m$i$j) e):complex^2^2) =
     ring_mat2 ((m$1$1) e) ((m$1$2) e) ((m$2$1) e) ((m$2$2) e)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]);;

let CBDANN8_ONE_KC = prove
 (`!(k:A ring) (e:A->complex).
     e IN complex_embeddings k
     ==> complex_row_isometry
          ((lambda i j. ((ring_matrix_1 (infinite_adele_ring k):ann8_gl)$i$j)
                        e):complex^2^2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CBDANN8_AT_MAT2] THEN
  ASM_SIMP_TAC[CBDANN8_ONE_ENTRY; ARITH] THEN
  REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
  REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID;
              COMPLEX_ADD_LID; COMPLEX_SUB_RZERO; COMPLEX_NORM_CX;
              REAL_ABS_NUM]);;

let CBDANN8_ALGEBRA_SMOOTH = prove
 (`!(k:A ring) (chis:((A->real)->complex^2^2->complex)->bool)
    (fa:ann8_gl->complex).
     number_field k /\ fa IN cbd_arch_algebra k chis
     ==> fa IN cbd_ann_smooth k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `faj:num->ann8_gl->complex`]
    CBDANN8_SMOOTH_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `{j:num | j < m}`) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[CBDANN8_TEST_FACTOR] THEN STRIP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

let CBDANN8_CUTOFF_BI_INVARIANT =
  let sub = vsubst
   [`ring_matrix_1 (infinite_adele_ring (k:A ring)):ann8_gl`,`idm:ann8_gl`;
    `general_linear_group(infinite_adele_ring (k:A ring)):(ann8_gl)group`,
    `gg:(ann8_gl)group`;
    `infinite_adele_ring (k:A ring)`,`rr:((A->complex)->complex)ring`] in
  let kwf = [`k:A ring`; `w:A->real`; `fa:ann8_gl->complex`]
  and inv_tac eq args =
    X_GEN_TAC `y:ann8_gl` THEN DISCH_TAC THEN
    SUBGOAL_THEN eq (fun th ->
      USE_THEN "inv" (MP_TAC o REWRITE_RULE[th] o SPECL args)) THENL
     [ALL_TAC;
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID]]] in
  prove
 (`!(k:A ring) (w:A->real) (fa:ann8_gl->complex).
     number_field k /\ w IN infinite_places k /\ fa IN cbd_ann_smooth k /\
     arch_bi_invariant k fa
     ==> arch_bi_invariant k
           (\x. if x IN group_carrier
                         (general_linear_group(infinite_adele_ring k))
                then arch_left_casimir k w fa x else Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_bi_invariant] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inv")))) THEN
  SUBGOAL_THEN
   (sub `(idm:ann8_gl) IN group_carrier (gg:(ann8_gl)group) /\
         (!e. e IN complex_embeddings (k:A ring)
              ==> complex_row_isometry
                   ((lambda i j. ((idm:ann8_gl)$i$j) e):complex^2^2))`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPEC
       `general_linear_group(infinite_adele_ring (k:A ring)):(ann8_gl)group`
       GROUP_ID) THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)];
      REWRITE_TAC[CBDANN8_ONE_KC]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`gx:ann8_gl`; `m1:ann8_gl`; `m2:ann8_gl`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   (sub `ring_matrix_mul rr (m1:ann8_gl) (gx:ann8_gl) IN
         group_carrier (gg:(ann8_gl)group) /\
         ring_matrix_mul rr (ring_matrix_mul rr m1 gx) (m2:ann8_gl) IN
         group_carrier gg`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT(MATCH_MP_TAC CBDANN8_GL_MUL THEN CONJ_TAC) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL (kwf @ [`m1:ann8_gl`; `Cx(&1)`])
    CBDANN8_CASIMIR_LEFT_EQUIV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    inv_tac
     (sub `ring_matrix_mul rr (ring_matrix_mul rr (m1:ann8_gl) (y:ann8_gl))
             (idm:ann8_gl) = ring_matrix_mul rr m1 y`)
     [`y:ann8_gl`; `m1:ann8_gl`; sub `idm:ann8_gl`] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_RID THEN REWRITE_TAC[RING_MATRIX_MUL];
    DISCH_THEN(MP_TAC o SPEC `gx:ann8_gl`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]] THEN
  MP_TAC(ISPECL (kwf @ [`m2:ann8_gl`; `Cx(&1)`])
    CBDANN8_CASIMIR_RIGHT_EQUIV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    inv_tac
     (sub `ring_matrix_mul rr (idm:ann8_gl) (y:ann8_gl) = y`)
     [`y:ann8_gl`; sub `idm:ann8_gl`; `m2:ann8_gl`] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_LID THEN
    MATCH_MP_TAC CBDANN8_GL_MATRIX THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MP_TAC o SPEC
     (sub `ring_matrix_mul rr (m1:ann8_gl) (gx:ann8_gl)`)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]] THEN
  CBDANN8_RING_TAC);;

(* The holomorphic Casimir operator of GL2(C) in terms of the right          *)
(* derivatives along the flows.                                              *)

let CBDANN8_LOCAL_CASIMIR = prove
 (`!(ph:complex^2^2->complex) (b:complex^2^2).
     local_casimir_hol ph b =
     let del = \(m:real->complex^2^2) (mi:real->complex^2^2)
                (q:complex^2^2->complex) (x:complex^2^2).
                  Cx(&1 / &2) * (cbd_ann_rd m q x - ii * cbd_ann_rd mi q x) in
     let mh = (\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0))
                                  (cexp(--Cx t)))
     and mih = (\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                                   (cexp(--(Cx t * ii))))
     and me = (\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1)))
     and mie = (\t:real. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1)))
     and mf = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1)))
     and mif = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1))) in
     --(Cx(&1 / &4) * del mh mih (del mh mih ph) b -
        Cx(&1 / &2) * del mh mih ph b + del me mie (del mf mif ph) b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[local_casimir_hol; cbd_ann_rd] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]);;

(* The embeddings of two different infinite places, and their conjugates,    *)
(* are different (the lemma is local to a proof of                           *)
(* FLT/casimirtranslate.ml; its proof is repeated here).                     *)

let CBDANN8_PLACE_DISTINCT = prove
 (`!(k:A ring) (w:A->real) (w':A->real).
        w IN infinite_places k /\ w' IN infinite_places k /\ ~(w = w')
        ==> ~(infinite_place_embedding k w = infinite_place_embedding k w') /\
            ~(infinite_place_embedding k w =
              RESTRICTION (ring_carrier k)
                          (cnj o infinite_place_embedding k w')) /\
            ~(RESTRICTION (ring_carrier k)
                          (cnj o infinite_place_embedding k w) =
              infinite_place_embedding k w') /\
            ~(RESTRICTION (ring_carrier k)
                          (cnj o infinite_place_embedding k w) =
              RESTRICTION (ring_carrier k)
                          (cnj o infinite_place_embedding k w'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `w:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  MP_TAC(SPECL [`k:A ring`; `w':A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e = infinite_place_embedding (k:A ring) (w:A->real)` THEN
  ABBREV_TAC `e' = infinite_place_embedding (k:A ring) (w':A->real)` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->complex`] INFINITE_PLACE_EMBEDDINGS) THEN
  MP_TAC(ISPECL [`k:A ring`; `e':A->complex`] INFINITE_PLACE_EMBEDDINGS) THEN
  ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ; COMPLEX_EMBEDDINGS_CNJ_CNJ]);;

(* Products, determinants and associativity of complex 2 x 2 matrices.       *)

let CBDANN8_CMUL_ENTRY = prove
 (`!(a:complex^2^2) (b:complex^2^2) i j.
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
     ==> (ring_matrix_mul complex_ring a b)$i$j =
         a$i$1 * b$1$j + a$i$2 * b$2$j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(a:complex^2^2)$1$1`; `(a:complex^2^2)$1$2`; `(a:complex^2^2)$2$1`;
    `(a:complex^2^2)$2$2`; `(b:complex^2^2)$1$1`; `(b:complex^2^2)$1$2`;
    `(b:complex^2^2)$2$1`; `(b:complex^2^2)$2$2`]
   COMPLEX_RING_MATRIX_MUL_MAT2) THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN DISCH_THEN SUBST1_TAC THEN
  CBDANN8_MAT2_TAC THEN REWRITE_TAC[]);;

(* A pure tensor at a point of the group is the factor at one place times    *)
(* the product over the other places; along the inclusions at the place      *)
(* only the factor at the place moves.                                       *)

let CBDANN8_TENSOR_AT = prove
 (`!(k:A ring) (v:A->real) (fs:(A->real)->complex^2^2->complex) (x:ann8_gl).
     number_field k /\ v IN infinite_places k /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> cbd_arch_pure_tensor k fs x =
         cproduct (infinite_places k DELETE v)
           (\w. fs w ((lambda i j. (x$i$j) (infinite_place_embedding k w))
                      :complex^2^2)) *
         fs v ((lambda i j. (x$i$j) (infinite_place_embedding k v))
               :complex^2^2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_arch_pure_tensor] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `infinite_places (k:A ring) = v INSERT (infinite_places k DELETE v)`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
   [UNDISCH_TAC `(v:A->real) IN infinite_places k` THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; FINITE_DELETE; FINITE_INFINITE_PLACES;
               IN_DELETE] THEN
  CBDANN8_RING_TAC);;

let CBDANN8_TENSOR_SLICE = prove
 (`!(k:A ring) (v:A->real) (fs:(A->real)->complex^2^2->complex) (x:ann8_gl)
    (c:complex^2^2).
     number_field k /\ v IN infinite_places k /\
     ~(v IN real_infinite_places k) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ~(ring_matrix_det complex_ring c = Cx(&0))
     ==> cbd_arch_pure_tensor k fs
           (ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k v c) x) =
         cproduct (infinite_places k DELETE v)
           (\w. fs w ((lambda i j. (x$i$j) (infinite_place_embedding k w))
                      :complex^2^2)) *
         fs v (ring_matrix_mul complex_ring c
                 ((lambda i j. (x$i$j) (infinite_place_embedding k v))
                  :complex^2^2))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring (k:A ring))
      (arch_inf_gl_incl_at k v c) /\
    arch_inf_gl_incl_at k v c IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CBDANN8_INCL_MATRIX; MATCH_MP_TAC CBDANN8_INCL_GL] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `fs:(A->real)->complex^2^2->complex`;
    `ring_matrix_mul (infinite_adele_ring (k:A ring))
       (arch_inf_gl_incl_at k v c) (x:ann8_gl)`] CBDANN8_TENSOR_AT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC CBDANN8_GL_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `w:A->real` THEN
    REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `v:A->real`]
      CBDANN8_PLACE_DISTINCT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->real`] CBDANN8_PLACE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    REWRITE_TAC[CBDANN8_AT_MAT2] THEN
    ASM_SIMP_TAC[CBDANN8_MUL_ENTRY; CBDANN8_INCL_ENTRY; ARITH;
                 COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                 COMPLEX_ADD_RID];
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CBDANN8_PLACE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    REWRITE_TAC[CBDANN8_AT_MAT2] THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [RING_MAT2_EXPAND] THEN
    REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2] THEN
    ASM_SIMP_TAC[CBDANN8_MUL_ENTRY; CBDANN8_INCL_ENTRY; ARITH]]);;

(* Functions that along the inclusions at a complex place v are a constant   *)
(* times a function of the complex matrix b times the transpose of the       *)
(* included matrix: the left derivatives along flows at v keep this form,    *)
(* with the opposite constant and the right derivative along the transposed  *)
(* flow.                                                                     *)

let CBDANN8_SLICE_LD = prove
 (`!(k:A ring) (v:A->real) (x:ann8_gl) (b:complex^2^2) (q:ann8_gl->complex)
    (cq:complex) (ps:complex^2^2->complex) (fl:real->complex^2^2).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     ring_matrix (infinite_adele_ring k) x /\
     (!t. ~(ring_matrix_det complex_ring (fl t) = Cx(&0))) /\
     (!c. ~(ring_matrix_det complex_ring c = Cx(&0))
          ==> q(ring_matrix_mul (infinite_adele_ring k)
                  (arch_inf_gl_incl_at k v c) x) =
              cq * ps(ring_matrix_mul complex_ring b
                        ((lambda i j. c$j$i):complex^2^2)))
     ==> !c. ~(ring_matrix_det complex_ring c = Cx(&0))
             ==> cbd_ann_ld k v fl q
                   (ring_matrix_mul (infinite_adele_ring k)
                      (arch_inf_gl_incl_at k v c) x) =
                 --cq *
                 cbd_ann_rd (\t. (lambda i j. (fl t)$j$i):complex^2^2) ps
                   (ring_matrix_mul complex_ring b
                      ((lambda i j. c$j$i):complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `c:complex^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[cbd_ann_ld; cbd_ann_rd] THEN
  SUBGOAL_THEN
   `!s:real.
       (q:ann8_gl->complex)
        (ring_matrix_mul (infinite_adele_ring (k:A ring))
           (arch_inf_gl_incl_at k v (fl s))
           (ring_matrix_mul (infinite_adele_ring k)
              (arch_inf_gl_incl_at k v c) x)) =
       cq * (ps:complex^2^2->complex)
              (ring_matrix_mul complex_ring
                 (ring_matrix_mul complex_ring (b:complex^2^2)
                    ((lambda i j. (c:complex^2^2)$j$i):complex^2^2))
                 ((lambda i j. ((fl:real->complex^2^2) s)$j$i)
                  :complex^2^2))`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `s:real` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `(fl:real->complex^2^2) s`; `c:complex^2^2`;
      `ring_matrix_mul complex_ring ((fl:real->complex^2^2) s)
        (c:complex^2^2)`;
      `x:ann8_gl`] CBDANN8_INCL_MUL) THEN
    ASM_SIMP_TAC[CBDANN8_CMUL_ENTRY] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_matrix_mul complex_ring ((fl:real->complex^2^2) s)
        (c:complex^2^2)`) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MUL_2; COMPLEX_ENTIRE] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[CR_ADELIC_COMPLEX_TRANSP_MUL; COMPLEX_RING_MATRIX_MUL_ASSOC_2];
    ALL_TAC] THEN
  REWRITE_TAC[CR_ADELIC_DERIVATIVE_OR_ZERO_CMUL; GSYM DROP_NEG] THEN
  MP_TAC(ISPEC
   `\t:real^1.
       (ps:complex^2^2->complex)
        (ring_matrix_mul complex_ring
           (ring_matrix_mul complex_ring b
              ((lambda i j. (c:complex^2^2)$j$i):complex^2^2))
           ((lambda i j. ((fl:real->complex^2^2) (drop t))$j$i)
            :complex^2^2))`
   CR_ADELIC_DERIVATIVE_OR_ZERO_REFLECT) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CBDANN8_RING_TAC);;

(* The same for the complex linear combination of two flows.                 *)

let CBDANN8_SLICE_DEL = prove
 (`!(k:A ring) (v:A->real) (x:ann8_gl) (b:complex^2^2) (q:ann8_gl->complex)
    (cq:complex) (ps:complex^2^2->complex) (fl:real->complex^2^2)
    (fi:real->complex^2^2).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     ring_matrix (infinite_adele_ring k) x /\
     (!t. ~(ring_matrix_det complex_ring (fl t) = Cx(&0))) /\
     (!t. ~(ring_matrix_det complex_ring (fi t) = Cx(&0))) /\
     (!c. ~(ring_matrix_det complex_ring c = Cx(&0))
          ==> q(ring_matrix_mul (infinite_adele_ring k)
                  (arch_inf_gl_incl_at k v c) x) =
              cq * ps(ring_matrix_mul complex_ring b
                        ((lambda i j. c$j$i):complex^2^2)))
     ==> !c. ~(ring_matrix_det complex_ring c = Cx(&0))
             ==> (\y. Cx(&1 / &2) *
                      (cbd_ann_ld k v fl q y - ii * cbd_ann_ld k v fi q y))
                 (ring_matrix_mul (infinite_adele_ring k)
                    (arch_inf_gl_incl_at k v c) x) =
                 --cq *
                 (\z. Cx(&1 / &2) *
                      (cbd_ann_rd (\t. (lambda i j. (fl t)$j$i):complex^2^2)
                         ps z -
                       ii *
                       cbd_ann_rd (\t. (lambda i j. (fi t)$j$i):complex^2^2)
                         ps z))
                 (ring_matrix_mul complex_ring b
                    ((lambda i j. c$j$i):complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `c:complex^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MAP_EVERY (fun fl ->
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `x:ann8_gl`; `b:complex^2^2`;
      `q:ann8_gl->complex`; `cq:complex`; `ps:complex^2^2->complex`; fl]
     CBDANN8_SLICE_LD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `c:complex^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC])
   [`fl:real->complex^2^2`; `fi:real->complex^2^2`] THEN
  CBDANN8_RING_TAC);;

(* The value at the point.                                                   *)

let CBDANN8_SLICE_AT = prove
 (`!(k:A ring) (v:A->real) (x:ann8_gl) (b:complex^2^2) (q:ann8_gl->complex)
    (cq:complex) (ps:complex^2^2->complex).
     v IN infinite_places k /\ ~(v IN real_infinite_places k) /\
     ring_matrix (infinite_adele_ring k) x /\
     (!c. ~(ring_matrix_det complex_ring c = Cx(&0))
          ==> q(ring_matrix_mul (infinite_adele_ring k)
                  (arch_inf_gl_incl_at k v c) x) =
              cq * ps(ring_matrix_mul complex_ring b
                        ((lambda i j. c$j$i):complex^2^2)))
     ==> q x = cq * ps b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (infinite_adele_ring (k:A ring))
      (arch_inf_gl_incl_at k v
         (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)))) (x:ann8_gl) = x /\
    ring_matrix_mul complex_ring (b:complex^2^2)
      ((lambda i j. (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))
                     :complex^2^2)$j$i):complex^2^2) = b /\
    ~(ring_matrix_det complex_ring
        (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [CBDANN8_ENTRIES_TAC [] THEN CBDANN8_MAT2_TAC THEN
      REWRITE_TAC[ARITH; CNJ_CX] THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN CBDANN8_RING_TAC;
      REWRITE_TAC[CR_ADELIC_COMPLEX_TRANSP_MAT2;
                  GSYM COMPLEX_RING_MATRIX_1_MAT2] THEN
      MATCH_MP_TAC RING_MATRIX_MUL_RID THEN
      REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV];
      REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2] THEN CBDANN8_RING_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)):complex^2^2`) THEN
  ASM_REWRITE_TAC[]);;

(* The left Casimir operator at a place of a pure tensor, for a field        *)
(* without real places: the holomorphic Casimir operator of GL2(C) on the    *)
(* factor at the place (statement ANN_ARCH_CASIMIR_TENSOR).                  *)

let ANN_ARCH_CASIMIR_TENSOR =
  let xv =
   `(lambda i j. ((x:ann8_gl)$i$j) (infinite_place_embedding (k:A ring) v))
    :complex^2^2` in
  let bt = vsubst [xv,`xv:complex^2^2`]
   `(lambda i j. (xv:complex^2^2)$j$i):complex^2^2` in
  let cq0 =
   `cproduct (infinite_places (k:A ring) DELETE v)
      (\w. (ft:(A->real)->complex^2^2->complex) w
             ((lambda i j. ((x:ann8_gl)$i$j) (infinite_place_embedding k w))
              :complex^2^2))` in
  let tt = `cbd_arch_pure_tensor (k:A ring) ft`
  and ph = `(ft:(A->real)->complex^2^2->complex) v` in
  let mh = `\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t))`
  and mih = `\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                                (cexp(--(Cx t * ii)))`
  and me = `\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))`
  and mie = `\t:real. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1))`
  and mf = `\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))`
  and mif = `\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1))` in
  let dl (fl,fi) q =
    vsubst [fl,`fl:real->complex^2^2`; fi,`fi:real->complex^2^2`;
            q,`q:ann8_gl->complex`]
     `\y:ann8_gl. Cx(&1 / &2) *
                  (cbd_ann_ld (k:A ring) v fl q y -
                   ii * cbd_ann_ld k v fi q y)`
  and dr (fl,fi) ps =
    vsubst [fl,`fl:real->complex^2^2`; fi,`fi:real->complex^2^2`;
            ps,`ps:complex^2^2->complex`]
     `\z:complex^2^2. Cx(&1 / &2) *
                      (cbd_ann_rd fl ps z - ii * cbd_ann_rd fi ps z)`
  and neg c = mk_comb(`(--):complex->complex`,c) in
  let sl (q,cq,ps) =
    vsubst [q,`q:ann8_gl->complex`; cq,`cq:complex`;
            ps,`ps:complex^2^2->complex`; bt,`b:complex^2^2`]
     `!c. ~(ring_matrix_det complex_ring c = Cx(&0))
          ==> (q:ann8_gl->complex)
               (ring_matrix_mul (infinite_adele_ring (k:A ring))
                  (arch_inf_gl_incl_at k v c) x) =
              cq * (ps:complex^2^2->complex)
                    (ring_matrix_mul complex_ring b
                       ((lambda i j. c$j$i):complex^2^2))` in
  let kvxb = [`k:A ring`; `v:A->real`; `x:ann8_gl`; bt] in
  let del_step (fl,fi) (q,cq,ps) lab =
    MP_TAC(ISPECL (kvxb @ [q; cq; ps; fl; fi]) CBDANN8_SLICE_DEL) THEN
    REWRITE_TAC[CBDANN8_FLOW_DET; CR_ADELIC_COMPLEX_TRANSP_MAT2] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(LABEL_TAC lab)]
  and at_step (q,cq,ps) =
    MP_TAC(ISPECL (kvxb @ [q; cq; ps]) CBDANN8_SLICE_AT) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] in
  let d1 = dl (mh,mih) tt and r1 = dr (mh,mih) ph
  and d3 = dl (mf,mif) tt and r3 = dr (me,mie) ph in
  prove
 (`!(k:A ring) (v:A->real) (ft:(A->real)->complex^2^2->complex) x.
     number_field k /\ real_infinite_places k = {} /\
     v IN infinite_places k /\
     (!w. w IN infinite_places k
          ==> smooth_compact_gl2c (ft w) /\ cbd_real_u2_bi_invariant (ft w)) /\
     x IN group_carrier(general_linear_group(infinite_adele_ring k))
     ==> arch_left_casimir k v (cbd_arch_pure_tensor k ft) x =
         cbd_arch_pure_tensor k
           (\w. if w = v then local_casimir_hol (ft v) else ft w) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((v:A->real) IN real_infinite_places k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDANN8_GL_MATRIX) THEN
  FIRST_ASSUM(fun th -> STRIP_ASSUME_TAC
   (MATCH_MP th (ASSUME `(v:A->real) IN infinite_places k`))) THEN
  SUBGOAL_THEN (sl (tt,cq0,ph)) (LABEL_TAC "s0") THENL
   [X_GEN_TAC `c:complex^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`; `ft:(A->real)->complex^2^2->complex`;
      `x:ann8_gl`; `c:complex^2^2`] CBDANN8_TENSOR_SLICE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(ISPEC
     (vsubst [xv,`xv:complex^2^2`]
       `ring_matrix_mul complex_ring (c:complex^2^2) (xv:complex^2^2)`)
     (MATCH_MP CR_ADELIC_U2_BI_INVARIANT_TRANSP th))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    REWRITE_TAC[CR_ADELIC_COMPLEX_TRANSP_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[CBDANN8_LEFT_CASIMIR] THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
  del_step (mh,mih) (tt,cq0,ph) "s1" THEN
  del_step (mh,mih) (d1,neg cq0,r1) "s2" THEN
  del_step (mf,mif) (tt,cq0,ph) "s3" THEN
  del_step (me,mie) (d3,neg cq0,r3) "s4" THEN
  at_step (dl (mh,mih) d1,neg(neg cq0),dr (mh,mih) r1) THEN
  at_step (d1,neg cq0,r1) THEN
  at_step (dl (me,mie) d3,neg(neg cq0),dr (mf,mif) r3) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`;
    `\w:A->real. if w = v
                 then local_casimir_hol
                       ((ft:(A->real)->complex^2^2->complex) v)
                 else ft w`;
    `x:ann8_gl`] CBDANN8_TENSOR_AT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   (mk_eq
     (`cproduct (infinite_places (k:A ring) DELETE v)
         (\w. (if w = v
               then local_casimir_hol
                     ((ft:(A->real)->complex^2^2->complex) v)
               else ft w)
              ((lambda i j. ((x:ann8_gl)$i$j) (infinite_place_embedding k w))
               :complex^2^2))`,cq0))
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[IN_DELETE]; ALL_TAC] THEN
  MP_TAC(ISPEC xv
   (MATCH_MP CR_ADELIC_U2_BI_INVARIANT_TRANSP
     (CONJUNCT2(MATCH_MP CR_CASIMIR_HOL_U2
       (CONJ (ASSUME
               `smooth_compact_gl2c
                 ((ft:(A->real)->complex^2^2->complex) v)`)
             (ASSUME
               `cbd_real_u2_bi_invariant
                 ((ft:(A->real)->complex^2^2->complex) v)`)))))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[CBDANN8_LOCAL_CASIMIR] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
  MP_TAC(SPEC bt
   (MATCH_MP CR_ADELIC_LOCAL_HOL_COMMUTATOR
     (ASSUME `smooth_compact_gl2c
               ((ft:(A->real)->complex^2^2->complex) v)`))) THEN
  REWRITE_TAC[cbd_ann_rd] THEN CBDANN8_RING_TAC);;

(* The sums of pure tensors (no real places): the cut-off of the left        *)
(* Casimir operator is again a sum of pure tensors. This uses LS_ARCH_TENSOR *)
(* (the pure tensors are in the algebra).                                    *)

let CBDANN8_TENSORS_CUTOFF = prove
 (`!(k:A ring) (w:A->real) (fa:ann8_gl->complex).
     number_field k /\ real_infinite_places k = {} /\
     w IN infinite_places k /\ fa IN cbd_arch_tensors k
     ==> (\x. if x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then arch_left_casimir k w fa x else Cx(&0)) IN
         cbd_arch_tensors k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_tensors; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `fs:num->(A->real)->complex^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "fj") SUBST1_TAC))) THEN
  EXISTS_TAC `m:num` THEN
  EXISTS_TAC
   `\(j:num) (u:A->real).
       if u = w
       then local_casimir_hol
             ((fs:num->(A->real)->complex^2^2->complex) j w)
       else fs j u` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `u:A->real`] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [MATCH_MP_TAC CR_CASIMIR_HOL_U2 THEN USE_THEN "fj" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "fj" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < m
        ==> cbd_arch_pure_tensor (k:A ring)
              ((fs:num->(A->real)->complex^2^2->complex) j) IN
            cbd_ann_smooth k`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDANN8_ALGEBRA_SMOOTH THEN
    EXISTS_TAC `cbd_ktypes (k:A ring)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(fs:num->(A->real)->complex^2^2->complex) j`]
     LS_ARCH_TENSOR) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `u:A->real` THEN DISCH_TAC THEN
      USE_THEN "fj" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:ann8_gl` THEN
  REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `(x:ann8_gl) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))` THEN
  ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPEC `m:num` (cbdann8_at
     (ISPECL
       [`k:A ring`; `w:A->real`;
        `\j:num. cbd_arch_pure_tensor (k:A ring)
                   ((fs:num->(A->real)->complex^2^2->complex) j)`]
       CBDANN8_CASIMIR_VSUM))) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:ann8_gl`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`;
      `(fs:num->(A->real)->complex^2^2->complex) j`; `x:ann8_gl`]
     ANN_ARCH_CASIMIR_TENSOR) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `u:A->real` THEN DISCH_TAC THEN
      USE_THEN "fj" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    REWRITE_TAC[cbd_arch_pure_tensor] THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]]);;

(* The statement.                                                            *)

let ANN_ARCH_CASIMIR_CUTOFF = prove
 (`!(k:A ring) w fa.
     number_field k /\ w IN infinite_places k /\
     fa IN cbd_arch_algebra k (cbd_ktypes k)
     ==> (\x. if x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
              then arch_left_casimir k w fa x else Cx(&0)) IN
         cbd_arch_algebra k (cbd_ktypes k) /\
         (arch_bi_invariant k fa
          ==> arch_bi_invariant k
                (\x. if x IN group_carrier
                              (general_linear_group(infinite_adele_ring k))
                     then arch_left_casimir k w fa x else Cx(&0))) /\
         (real_infinite_places k = {} /\ fa IN cbd_arch_accepted k
          ==> (\x. if x IN group_carrier
                            (general_linear_group(infinite_adele_ring k))
                   then arch_left_casimir k w fa x else Cx(&0)) IN
              cbd_arch_accepted k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `cbd_ktypes (k:A ring)`; `fa:ann8_gl->complex`]
    CBDANN8_ALGEBRA_SMOOTH) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `cbd_ktypes (k:A ring)`; `fa:ann8_gl->complex`]
   CBDANN8_CUTOFF_ALGEBRA) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `arch_bi_invariant (k:A ring) (fa:ann8_gl->complex)
    ==> arch_bi_invariant k
          (\x. if x IN group_carrier
                        (general_linear_group(infinite_adele_ring k))
               then arch_left_casimir k w fa x else Cx(&0))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC CBDANN8_CUTOFF_BI_INVARIANT THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SUBGOAL_THEN
   `arch_bi_invariant (k:A ring)
      (\x. if x IN group_carrier
                    (general_linear_group(infinite_adele_ring k))
           then arch_left_casimir k w (fa:ann8_gl->complex) x else Cx(&0))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_TAC `u:A->real`) ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [DISJ1_TAC THEN EXISTS_TAC `u:A->real` THEN FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN MATCH_MP_TAC CBDANN8_TENSORS_CUTOFF THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The end of the file: the type abbreviation is removed, the interface and  *)
(* the flag are restored.                                                    *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "ann8_gl";;
the_interface := cbd_ann_cutoff_saved_interface;;
type_invention_error := cbd_ann_cutoff_saved_tie;;
