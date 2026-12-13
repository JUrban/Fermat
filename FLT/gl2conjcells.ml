(* ========================================================================= *)
(* The conjugacy cells of GL_2.                                              *)
(*                                                                           *)
(* For any ring k: the central, unipotent, hyperbolic and elliptic cells of  *)
(* GL_2(k) (gl2_central_cell, gl2_unipotent_cell, gl2_hyperbolic_cell and    *)
(* gl2_elliptic_cell), with the characteristic polynomial X^2 - tr X + det   *)
(* replaced by its coefficients; the four membership lemmas; and             *)
(* GL2_CELLS_CONJUGATION_INVARIANT: each cell is stable under conjugation    *)
(* in GL_2(k) (trace and determinant are conjugation invariant, and a scalar *)
(* matrix is fixed by every conjugation).                                    *)
(* ========================================================================= *)

needs "Library/matrix_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* The four conjugacy cells of GL_2.                                         *)
(* The characteristic polynomial X^2 - tr X + det is replaced by its        *)
(* coefficients: (X - a)^2 has tr = a + a and det = a * a, (X - a)(X - b)    *)
(* has tr = a + b and det = a * b, and a root a gives the factorization      *)
(* with b = tr - a, as in the elliptic hypothesis of FLT/twistednorm.ml.     *)
(* ------------------------------------------------------------------------- *)

(* The scalar matrices c * 1 of GL_2.                                       *)
let gl2_central_cell = new_definition
 `gl2_central_cell (k:K ring) =
    {g:K^2^2 | g IN group_carrier(general_linear_group k) /\
               ?c. c IN ring_carrier k /\ g = ring_matrix_scalar k c}`;;

(* Not central, charpoly (X - a)^2.                                          *)
let gl2_unipotent_cell = new_definition
 `gl2_unipotent_cell (k:K ring) =
    {g:K^2^2 | g IN group_carrier(general_linear_group k) /\
               ~(?c. c IN ring_carrier k /\ g = ring_matrix_scalar k c) /\
               ?a. a IN ring_carrier k /\
                   ring_matrix_trace k g = ring_add k a a /\
                   ring_matrix_det k g = ring_mul k a a}`;;

(* Charpoly (X - a)(X - b), a <> b.                                         *)
let gl2_hyperbolic_cell = new_definition
 `gl2_hyperbolic_cell (k:K ring) =
    {g:K^2^2 | g IN group_carrier(general_linear_group k) /\
               ?a b. a IN ring_carrier k /\ b IN ring_carrier k /\ ~(a = b) /\
                     ring_matrix_trace k g = ring_add k a b /\
                     ring_matrix_det k g = ring_mul k a b}`;;

(* The charpoly has no root in k.                                            *)
let gl2_elliptic_cell = new_definition
 `gl2_elliptic_cell (k:K ring) =
    {g:K^2^2 | g IN group_carrier(general_linear_group k) /\
               ~(?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                       ring_matrix_trace k g = ring_add k a b /\
                       ring_matrix_det k g = ring_mul k a b)}`;;

let IN_GL2_CENTRAL_CELL = prove
 (`!(k:K ring) (g:K^2^2).
     g IN gl2_central_cell k <=>
       g IN group_carrier(general_linear_group k) /\
       ?c. c IN ring_carrier k /\ g = ring_matrix_scalar k c`,
  REWRITE_TAC[gl2_central_cell; IN_ELIM_THM]);;

let IN_GL2_UNIPOTENT_CELL = prove
 (`!(k:K ring) (g:K^2^2).
     g IN gl2_unipotent_cell k <=>
       g IN group_carrier(general_linear_group k) /\
       ~(?c. c IN ring_carrier k /\ g = ring_matrix_scalar k c) /\
       ?a. a IN ring_carrier k /\
           ring_matrix_trace k g = ring_add k a a /\
           ring_matrix_det k g = ring_mul k a a`,
  REWRITE_TAC[gl2_unipotent_cell; IN_ELIM_THM]);;

let IN_GL2_HYPERBOLIC_CELL = prove
 (`!(k:K ring) (g:K^2^2).
     g IN gl2_hyperbolic_cell k <=>
       g IN group_carrier(general_linear_group k) /\
       ?a b. a IN ring_carrier k /\ b IN ring_carrier k /\ ~(a = b) /\
             ring_matrix_trace k g = ring_add k a b /\
             ring_matrix_det k g = ring_mul k a b`,
  REWRITE_TAC[gl2_hyperbolic_cell; IN_ELIM_THM]);;

let IN_GL2_ELLIPTIC_CELL = prove
 (`!(k:K ring) (g:K^2^2).
     g IN gl2_elliptic_cell k <=>
       g IN group_carrier(general_linear_group k) /\
       ~(?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
               ring_matrix_trace k g = ring_add k a b /\
               ring_matrix_det k g = ring_mul k a b)`,
  REWRITE_TAC[gl2_elliptic_cell; IN_ELIM_THM]);;

(* Any ring k; conjugacy of g and d as d = u g u^-1 for some u in GL_2(k). *)
let GL2_CELLS_CONJUGATION_INVARIANT = prove
 (`!(k:K ring) (g:K^2^2) (d:K^2^2).
     g IN group_carrier(general_linear_group k) /\
     (?u. u IN group_carrier(general_linear_group k) /\
          group_conjugation (general_linear_group k) u g = d)
     ==> (g IN gl2_central_cell k <=> d IN gl2_central_cell k) /\
         (g IN gl2_unipotent_cell k <=> d IN gl2_unipotent_cell k) /\
         (g IN gl2_hyperbolic_cell k <=> d IN gl2_hyperbolic_cell k) /\
         (g IN gl2_elliptic_cell k <=> d IN gl2_elliptic_cell k)`,
  let tdconj = prove
   (`!(k:K ring) (u:K^2^2) (g:K^2^2).
       u IN group_carrier(general_linear_group k) /\
       g IN group_carrier(general_linear_group k)
       ==> ring_matrix_trace k
             (group_conjugation (general_linear_group k) u g) =
           ring_matrix_trace k g /\
           ring_matrix_det k
             (group_conjugation (general_linear_group k) u g) =
           ring_matrix_det k g`,
    REWRITE_TAC[group_conjugation; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[RING_MATRIX_TRACE_CONJUGATE; RING_MATRIX_DET_CONJUGATE]) in
  let cscal = prove
   (`!(k:K ring) (u:K^2^2) (g:K^2^2).
       u IN group_carrier(general_linear_group k) /\
       g IN group_carrier(general_linear_group k) /\
       (?c. c IN ring_carrier k /\ g = ring_matrix_scalar k c)
       ==> group_conjugation (general_linear_group k) u g = g`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_EQ_SELF] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(u:K^2^2) IN group_carrier(general_linear_group k)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:K^2^2` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(d:K^2^2) IN group_carrier(general_linear_group(k:K ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[GROUP_CONJUGATION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace (k:K ring) (d:K^2^2) = ring_matrix_trace k (g:K^2^2) /\
    ring_matrix_det k d = ring_matrix_det k g`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[tdconj]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(?c. c IN ring_carrier (k:K ring) /\ (g:K^2^2) = ring_matrix_scalar k c) \/
    (?c. c IN ring_carrier k /\ (d:K^2^2) = ring_matrix_scalar k c)
    ==> d = g`
  MP_TAC THENL
   [DISCH_THEN DISJ_CASES_TAC THENL
     [EXPAND_TAC "d" THEN MATCH_MP_TAC cscal THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`general_linear_group(k:K ring):(K^2^2)group`;
                     `u:K^2^2`; `g:K^2^2`] GROUP_CONJUGATION_LINV) THEN
      MP_TAC(ISPECL [`k:K ring`;
                     `group_inv (general_linear_group k) (u:K^2^2)`;
                     `d:K^2^2`] cscal) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `(?c. c IN ring_carrier (k:K ring) /\
           (g:K^2^2) = ring_matrix_scalar k c) <=>
      (?c. c IN ring_carrier k /\ (d:K^2^2) = ring_matrix_scalar k c)`
    ASSUME_TAC THENL [MESON_TAC[th]; ALL_TAC]) THEN
  ASM_REWRITE_TAC[IN_GL2_CENTRAL_CELL; IN_GL2_UNIPOTENT_CELL;
                  IN_GL2_HYPERBOLIC_CELL; IN_GL2_ELLIPTIC_CELL]);;
