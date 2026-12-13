(* ========================================================================= *)
(* Restrictions of 2-dimensional representations to subgroups of index two.  *)
(* Let k be an algebraic closure of Q, p an odd prime and r an odd           *)
(* irreducible residual Galois representation of Gal(k/Q) over a field with  *)
(* p elements, unipotent on inertia away from p, with determinant onto the   *)
(* units on inertia at p, and ordinary or supersingular at p (with a         *)
(* hypothesis for p = 3). Then r is absolutely irreducible on every subgroup *)
(* of index two (GALOIS_REP_RESTRICT_INDEX_2_ABSOLUTELY_IRREDUCIBLE;         *)
(* GALOIS_REP_RESTRICT_INDEX_2_ABSOLUTELY_IRREDUCIBLE_COND for               *)
(* galrepcond.ml's conditions). For a field a of characteristic other than 2 *)
(* and a homomorphism r from a group G to GL_2(a), an involution c with det  *)
(* r(c) = -1 makes an irreducible r absolutely irreducible                   *)
(* (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_INVOLUTION_2), so an odd            *)
(* irreducible residual Galois representation of Gal(k/Q), for k an          *)
(* algebraic closure of Q, is absolutely irreducible                         *)
(* (GALOIS_REP_ODD_IRREDUCIBLE_IMP_ABSOLUTELY_IRREDUCIBLE). If r is          *)
(* absolutely irreducible on G but not on a subgroup u of index two, then    *)
(* some matrix x with nonzero discriminant commutes with r(u) and satisfies  *)
(* r(s) x + x r(s) = tr(x) r(s) for s outside u                              *)
(* (MATRIX_ACTION_INDEX_2_DIHEDRAL_FORM_2). Hence                            *)
(* (MATRIX_ACTION_INDEX_2_NOT_ABSOLUTELY_IRREDUCIBLE_2): r(s) has trace 0    *)
(* for s outside u; trace 2 and determinant 1 put s in u with r(s) = 1; r(s) *)
(* commuting with a nonscalar r(h), h in u, puts s in u; and r(h), h in u,   *)
(* with a repeated eigenvalue is scalar. Inertia subgroups that act          *)
(* ordinarily or supersingularly lie in u (MATRIX_ACTION_INDEX_2_ORDINARY_2, *)
(* MATRIX_ACTION_INDEX_2_SUPERSINGULAR_2), and an open u containing every    *)
(* inertia group is everything by Minkowski's theorem                        *)
(* (QBAR_OPEN_SUBGROUP_INERTIA_EQ, qbarminkowski.ml). The matrix-criteria    *)
(* section also shows, in any dimension, that absolute irreducibility does   *)
(* not depend on the field                                                   *)
(* (GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE_EQ, and                    *)
(* ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_BASE_CHANGE_EQ for any group), that  *)
(* over an algebraically closed field it is irreducibility                   *)
(* (GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_ALGEBRAICALLY_CLOSED), and that it     *)
(* lifts from the residual representation over a local ring                  *)
(* (GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_OF_RESIDUAL). It gives, for any group, *)
(* the matrix criteria used on decomposition groups in galrepirred.ml        *)
(* (stable lines, descent along field maps, conjugation, characters, and     *)
(* eigenvectors with distinct eigenvalues swapped), and the index-two        *)
(* subgroups: a converse of SUBGROUP_INDEX_2, trace zero on a coset against  *)
(* absolute irreducibility, and the absolute irreducibility on all subgroups *)
(* of index two under a change of field                                      *)
(* (GALOIS_REP_INDEX_2_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE_EQ).               *)
(*                                                                           *)
(* Uses: FLT/galrep.ml, FLT/complexconj.ml, FLT/qbarminkowski.ml,            *)
(* FLT/galrepcond.ml, Library/dickson.ml and FLT/galrepmatrix2.ml, loaded    *)
(* in that order; the last has the rank-2 matrix lemmas and the MAT2         *)
(* tactics, split off so that they can be used without this file's closure.  *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 37 theorems of this file are kept.  *)

needs "FLT/galrep.ml";;
needs "FLT/complexconj.ml";;
needs "FLT/qbarminkowski.ml";;
needs "FLT/galrepcond.ml";;
needs "Library/dickson.ml";;
needs "FLT/galrepmatrix2.ml";;

(* ------------------------------------------------------------------------- *)
(* Subgroups of index two. A subgroup u of G with exactly two left cosets    *)
(* has an element g0 of G outside it, contains a product x y of elements of  *)
(* G exactly when x and y are both in u or both outside it, and is normal    *)
(* (SUBGROUP_INDEX_2; James and Liebeck, Representations and Characters of   *)
(* Groups, p. 217 and Exercise 1.10). Conversely a subgroup u with an        *)
(* element s of G outside it such that s^-1 x lies in u for every x of G     *)
(* outside u has exactly two left cosets (SUBGROUP_INDEX_2_COSET).           *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_INDEX_2 = prove
 (`!G u:A->bool.
        u subgroup_of G /\
        {left_coset G g u | g | g IN group_carrier G} HAS_SIZE 2
        ==> (?g0. g0 IN group_carrier G /\ ~(g0 IN u)) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> (group_mul G x y IN u <=> (x IN u <=> y IN u))) /\
            u normal_subgroup_of G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `?g0:A. g0 IN group_carrier G /\ ~(g0 IN u)` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
      TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    UNDISCH_TAC
     `{left_coset G g (u:A->bool) | g | g IN group_carrier G} HAS_SIZE 2` THEN
    SUBGOAL_THEN
     `{left_coset G g (u:A->bool) | g | g IN group_carrier G} = {u}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `s:A->bool` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
        ASM_SIMP_TAC[LEFT_COSET_EQ_SUBGROUP];
        DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `group_id G:A` THEN
        ASM_SIMP_TAC[GROUP_ID; LEFT_COSET_ID]];
      REWRITE_TAC[HAS_SIZE; FINITE_SING; CARD_SING] THEN ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x y:A. x IN group_carrier G /\ y IN group_carrier G
            ==> (group_mul G x y IN u <=> (x IN u <=> y IN u))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(x:A) IN u` THEN ASM_REWRITE_TAC[] THENL
     [EQ_TAC THEN DISCH_TAC THENL
       [SUBGOAL_THEN `y = group_mul G (group_inv G x) (group_mul G x y:A)`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                       GROUP_MUL_LID];
          ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]];
        ASM_SIMP_TAC[IN_SUBGROUP_MUL]];
      ALL_TAC] THEN
    ASM_CASES_TAC `(y:A) IN u` THEN ASM_REWRITE_TAC[] THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((x:A) IN u)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `x = group_mul G (group_mul G x y) (group_inv G y:A)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_RID];
        ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~((y:A) IN u)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `left_coset G x (u:A->bool) = left_coset G (group_mul G x y) u`
    MP_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_LID]] THEN
    UNDISCH_TAC
     `{left_coset G g (u:A->bool) | g | g IN group_carrier G} HAS_SIZE 2` THEN
    CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:A->bool` (X_CHOOSE_THEN `c2:A->bool`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `!g:A. g IN group_carrier G ==> left_coset G g u IN {c1,c2}`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `x:A`]
      LEFT_COSET_EQ_SUBGROUP) THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `group_mul G x y:A`]
      LEFT_COSET_EQ_SUBGROUP) THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`] LEFT_COSET_ID) THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `group_mul G x y:A` th) THEN
      MP_TAC(SPEC `x:A` th) THEN MP_TAC(SPEC `group_id G:A` th)) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL; IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION; SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `n:A` THEN DISCH_TAC THEN
  REWRITE_TAC[group_conjugation] THEN
  SUBGOAL_THEN `(n:A) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:A->bool) SUBSET group_carrier G` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_inv G a IN u <=> (a:A) IN u` ASSUME_TAC THENL
   [EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `a = group_inv G (group_inv G a):A` SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV_INV]; ASM_SIMP_TAC[IN_SUBGROUP_INV]];
      ASM_SIMP_TAC[IN_SUBGROUP_INV]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Small facts about rings, vectors and matrices: 2 is nonzero in a field of *)
(* characteristic other than 2 (FIELD_RING_OF_NUM_2_NONZERO), a field with p *)
(* elements, p prime, has characteristic p (FIELD_CARD_PRIME_CHAR), traces   *)
(* lie in the ring (RING_MATRIX_TRACE_IN_CARRIER), a nonzero vector cancels  *)
(* from scalar multiples over an integral domain (RING_VECTOR_LMUL_CANCEL),  *)
(* the lines of two independent vectors of a^2 over a field meet only in 0   *)
(* (RING_VECTOR_2_LINES_INTER), matrix-vector products distribute over sums  *)
(* of matrices (RING_MATRIX_VECTOR_MUL_ADD), and the conjugate x y x^-1      *)
(* times x is x y (RING_MATRIX_CONJUGATE_RMUL).                              *)
(* ------------------------------------------------------------------------- *)

let FIELD_CARD_PRIME_CHAR = prove
 (`!(a:A ring) p.
        field a /\ prime p /\ ring_carrier a HAS_SIZE p ==> ring_char a = p`,
  REWRITE_TAC[HAS_SIZE] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `a:A ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `p = ring_char (a:A ring) EXP e` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `prime(ring_char (a:A ring) EXP e)` THEN
  SIMP_TAC[PRIME_EXP; EXP_1]);;

let RING_MATRIX_VECTOR_MUL_ADD = prove
 (`!r (m1:A^N^M) (m2:A^N^M) (v:A^N).
        ring_matrix r m1 /\ ring_matrix r m2 /\ ring_vector r v
        ==> ring_matrix_vector_mul r (ring_matrix_add r m1 m2) v =
            lambda i. ring_add r ((ring_matrix_vector_mul r m1 v)$i)
                                 ((ring_matrix_vector_mul r m2 v)$i)`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (1..dimindex(:N))
      (\j. ring_add r (ring_mul r ((m1:A^N^M)$i$j) ((v:A^N)$j))
                      (ring_mul r ((m2:A^N^M)$i$j) (v$j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_ADD_RDISTRIB];
    MATCH_MP_TAC RING_SUM_ADD THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; IN_NUMSEG]]);;

(* ------------------------------------------------------------------------- *)
(* 2 x 2 matrices, entry by entry. MAT2_EXPAND_TAC writes 2 x 2 matrices and *)
(* their sums, products, scalars, traces and determinants in ring_mat2 form, *)
(* and MAT2_RING_RULE_TAC and MAT2_ENTRIES_RING_RULE_TAC finish the          *)
(* resulting goals with RING_RULE; mat2_mul_assoc instantiates the           *)
(* associativity of matrix products. An involution of determinant -1 has     *)
(* trace 0 (RING_MATRIX_INVOLUTION_TRACE_2). Eigenvectors for distinct       *)
(* eigenvalues are independent (RING_MATRIX_EIGENVECTORS_INDEPENDENT_2), a   *)
(* matrix is determined by its values on two independent vectors             *)
(* (RING_MATRIX_EQ_SCALAR_INDEPENDENT_2, RING_MATRIX_EQ_ON_INDEPENDENT_2),   *)
(* and there is a projection of trace 1 and determinant 0 with any given     *)
(* independent image and kernel vectors (RING_MATRIX_PROJECTION_EXISTS_2).   *)
(* The discriminant tr(x)^2 - 4 det(x) is 0 for scalars and is multiplied by *)
(* q^2 when x is replaced by p + q x (RING_MATRIX_DISCRIMINANT_SCALAR_2,     *)
(* RING_MATRIX_DISCRIMINANT_AFFINE_2); in characteristic other than 2 a      *)
(* matrix of discriminant 0 has an eigenvector                               *)
(* (RING_MATRIX_DISCRIMINANT_ZERO_EIGENVECTOR_2). A matrix commuting with a  *)
(* nonscalar x maps each eigenvector of x into its line and is p + q x       *)
(* (RING_MATRIX_COMMUTING_EIGENVECTOR_NONSCALAR_2,                           *)
(* RING_MATRIX_COMMUTANT_NONSCALAR_2); m x + x m = tr(x) m for x of nonzero  *)
(* discriminant forces tr(m) = 0 (RING_MATRIX_ANTICOMMUTING_TRACE_2); and if *)
(* p + q y has the trace and determinant of y, of nonzero discriminant, then *)
(* p + q y is y or tr(y) - y (RING_MATRIX_CONJUGATE_AFFINE_2). The identity  *)
(* has trace 2 (RING_MATRIX_TRACE_1_2); (m - 1)^2 = 0 holds exactly when     *)
(* tr(m) = 2 and det(m) = 1 over an integral domain                          *)
(* (RING_MATRIX_UNIPOTENT_TRACE_DET_2, RING_MATRIX_TRACE_DET_UNIPOTENT_2),   *)
(* and then whenever m^(p^n) = 1 in GL_2 over a field of characteristic p    *)
(* (GENERAL_LINEAR_GROUP_2_POW_CHAR_TRACE_DET); if m - 1 maps everything     *)
(* into one line, then tr(m) = 1 + det(m) (RING_MATRIX_LINE_DEFECT_TRACE_2). *)
(* ------------------------------------------------------------------------- *)

let rec mat2_ring_matrix a t =
  try let f,args = strip_comb t in
      match (fst(dest_const f), args) with
        ("ring_matrix_mul",[_;x;y]) -> ISPECL [a; x; y] RING_MATRIX_MUL
      | ("ring_matrix_inv",[_;x]) -> ISPECL [a; x] RING_MATRIX_INV
      | _ -> failwith ""
  with Failure _ ->
    ASSUME(mk_comb(mk_comb(`ring_matrix:A ring->A^2^2->bool`, a), t));;

let mat2_mul_assoc a m1 m2 m3 =
  ISPECL [a; m1; m2; m3] RING_MATRIX_MUL_ASSOC |>
  C MP (CONJ (mat2_ring_matrix a m1)
             (CONJ (mat2_ring_matrix a m2) (mat2_ring_matrix a m3)));;

let RING_MATRIX_INVOLUTION_TRACE_2 = prove
 (`!(a:A ring) (m:A^2^2).
        ring_matrix a m /\ ring_matrix_mul a m m = ring_matrix_1 a /\
        ring_matrix_det a m = ring_neg a (ring_1 a)
        ==> ring_matrix_trace a m = ring_0 a`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  SUBST1_TAC(ISPEC `m:A^2^2` RING_MAT2_EXPAND) THEN
  MAT2_EXPAND_TAC THEN
  MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:A`] `(z:A) IN ring_carrier a`))
   [`(m:A^2^2)$1$1`; `(m:A^2^2)$1$2`; `(m:A^2^2)$2$1`; `(m:A^2^2)$2$2`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  SPEC_TAC(`(m:A^2^2)$2$2`,`m22:A`) THEN SPEC_TAC(`(m:A^2^2)$2$1`,`m21:A`) THEN
  SPEC_TAC(`(m:A^2^2)$1$2`,`m12:A`) THEN SPEC_TAC(`(m:A^2^2)$1$1`,`m11:A`) THEN
  CONV_TAC RING_RULE);;

let RING_MATRIX_EIGENVECTORS_INDEPENDENT_2 = prove
 (`!(a:A ring) (m:A^2^2) (v:A^2) (w:A^2) c d.
        field a /\ ring_matrix a m /\
        ring_vector a v /\ ~(v = lambda i. ring_0 a) /\
        ring_vector a w /\ ~(w = lambda i. ring_0 a) /\
        c IN ring_carrier a /\ d IN ring_carrier a /\ ~(c = d) /\
        ring_matrix_vector_mul a m v = (lambda i. ring_mul a c (v$i)) /\
        ring_matrix_vector_mul a m w = (lambda i. ring_mul a d (w$i))
        ==> ~(ring_mul a (v$1) (w$2) = ring_mul a (v$2) (w$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`a:A ring`; `m:A^2^2`; `v:A^2`] RING_MATRIX_VECTOR_MUL_2) THEN
  MP_TAC(ISPECL [`a:A ring`; `m:A^2^2`; `w:A^2`] RING_MATRIX_VECTOR_MUL_2) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix a (m:A^2^2)`)) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [RING_VECTOR_2] o check (fun th -> concl th = t)))
   [`ring_vector a (v:A^2)`; `ring_vector a (w:A^2)`] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t ->
    UNDISCH_TAC (subst [t,`u:A^2`] `~(u:A^2 = lambda i. ring_0 a)`))
   [`v:A^2`; `w:A^2`] THEN
  REWRITE_TAC[RING_VECTOR_2_EQ] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  MAP_EVERY ABBREV_TAC
   [`m11 = (m:A^2^2)$1$1`; `m12 = (m:A^2^2)$1$2`; `m21 = (m:A^2^2)$2$1`;
    `m22 = (m:A^2^2)$2$2`; `p1 = (v:A^2)$1`; `p2 = (v:A^2)$2`;
    `q1 = (w:A^2)$1`; `q2 = (w:A^2)$2`] THEN
  SUBGOAL_THEN
   `ring_mul a (ring_sub a c d) (ring_mul a p1 q1) = ring_0 a /\
    ring_mul a (ring_sub a c d) (ring_mul a p1 q2) = ring_0 a /\
    ring_mul a (ring_sub a c d) (ring_mul a p2 q1) = ring_0 a /\
    ring_mul a (ring_sub a c d) (ring_mul a p2 (q2:A)) = ring_0 a`
  MP_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      not(can (find_term (fun t -> is_const t &&
        mem (fst(dest_const t)) ["$"; "ring_matrix_vector_mul"])) (concl th)) &&
      not(is_var(rhs(concl th)))))) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check mat2_carrier_mem)) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check mat2_carrier_mem)) THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_MUL; RING_SUB_EQ_0] THEN
  SMT_TAC[]);;

let RING_MATRIX_EQ_SCALAR_INDEPENDENT_2 = prove
 (`!(a:A ring) (y:A^2^2) (v:A^2) (w:A^2) c.
        field a /\ ring_matrix a y /\ ring_vector a v /\ ring_vector a w /\
        c IN ring_carrier a /\
        ~(ring_mul a (v$1) (w$2) = ring_mul a (v$2) (w$1)) /\
        ring_matrix_vector_mul a y v = (lambda i. ring_mul a c (v$i)) /\
        ring_matrix_vector_mul a y w = (lambda i. ring_mul a c (w$i))
        ==> y = ring_matrix_scalar a c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`a:A ring`; `y:A^2^2`; `v:A^2`] RING_MATRIX_VECTOR_MUL_2) THEN
  MP_TAC(ISPECL [`a:A ring`; `y:A^2^2`; `w:A^2`] RING_MATRIX_VECTOR_MUL_2) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
      concl th = `ring_matrix a (y:A^2^2)`)) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [RING_VECTOR_2] o check (fun th -> concl th = t)))
   [`ring_vector a (v:A^2)`; `ring_vector a (w:A^2)`] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH] THEN
  MAP_EVERY ABBREV_TAC
   [`y11 = (y:A^2^2)$1$1`; `y12 = (y:A^2^2)$1$2`; `y21 = (y:A^2^2)$2$1`;
    `y22 = (y:A^2^2)$2$2`; `p1 = (v:A^2)$1`; `p2 = (v:A^2)$2`;
    `q1 = (w:A^2)$1`; `q2 = (w:A^2)$2`] THEN
  SUBGOAL_THEN
   `ring_mul a (ring_sub a y11 c)
      (ring_sub a (ring_mul a p1 q2) (ring_mul a p2 q1)) = ring_0 a /\
    ring_mul a y12 (ring_sub a (ring_mul a p1 q2) (ring_mul a p2 q1)) =
    ring_0 a /\
    ring_mul a y21 (ring_sub a (ring_mul a p1 q2) (ring_mul a p2 q1)) =
    ring_0 a /\
    ring_mul a (ring_sub a y22 c)
      (ring_sub a (ring_mul a p1 q2) (ring_mul a p2 (q1:A))) = ring_0 a`
  MP_TAC THENL [REPEAT CONJ_TAC THEN MAT2_RING_RULE_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_MUL; RING_SUB_EQ_0]);;

let RING_MATRIX_DISCRIMINANT_SCALAR_2 = prove
 (`!(a:A ring) c.
        c IN ring_carrier a
        ==> ring_sub a (ring_pow a (ring_matrix_trace a
                         (ring_matrix_scalar a c:A^2^2)) 2)
              (ring_mul a (ring_of_num a 4)
                (ring_matrix_det a (ring_matrix_scalar a c:A^2^2))) =
            ring_0 a`,
  REPEAT STRIP_TAC THEN MAT2_EXPAND_TAC THEN
  UNDISCH_TAC `(c:A) IN ring_carrier a` THEN CONV_TAC RING_RULE);;

let RING_MATRIX_DISCRIMINANT_AFFINE_2 = prove
 (`!(a:A ring) (x:A^2^2) p q.
        ring_matrix a x /\ p IN ring_carrier a /\ q IN ring_carrier a
        ==> ring_sub a
             (ring_pow a (ring_matrix_trace a
               (ring_matrix_add a (ring_matrix_scalar a p)
                 (ring_matrix_mul a (ring_matrix_scalar a q) x))) 2)
             (ring_mul a (ring_of_num a 4)
               (ring_matrix_det a
                 (ring_matrix_add a (ring_matrix_scalar a p)
                   (ring_matrix_mul a (ring_matrix_scalar a q) x)))) =
            ring_mul a (ring_pow a q 2)
             (ring_sub a (ring_pow a (ring_matrix_trace a x) 2)
               (ring_mul a (ring_of_num a 4) (ring_matrix_det a x)))`,
  REPEAT STRIP_TAC THEN MAT2_ENTRIES_RING_RULE_TAC [`x:A^2^2`]);;

let RING_MATRIX_ANTICOMMUTING_TRACE_2 = prove
 (`!(a:A ring) (x:A^2^2) (m:A^2^2).
        field a /\ ring_matrix a x /\ ring_matrix a m /\
        ~(ring_sub a (ring_pow a (ring_matrix_trace a x) 2)
            (ring_mul a (ring_of_num a 4) (ring_matrix_det a x)) = ring_0 a) /\
        ring_matrix_add a (ring_matrix_mul a m x) (ring_matrix_mul a x m) =
        ring_matrix_mul a (ring_matrix_scalar a (ring_matrix_trace a x)) m
        ==> ring_matrix_trace a m = ring_0 a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `ring_mul a (ring_sub a (ring_pow a (ring_matrix_trace a (x:A^2^2)) 2)
                 (ring_mul a (ring_of_num a 4) (ring_matrix_det a x)))
               (ring_matrix_trace a (m:A^2^2)) = ring_0 a`
  MP_TAC THENL
   [UNDISCH_TAC
     `ring_matrix_add a (ring_matrix_mul a m x) (ring_matrix_mul a x m) =
      ring_matrix_mul a (ring_matrix_scalar a (ring_matrix_trace a x))
        (m:A^2^2)` THEN
    MAT2_ENTRIES_RING_RULE_TAC [`x:A^2^2`; `m:A^2^2`];
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_POW; RING_MUL;
                 RING_OF_NUM; RING_MATRIX_DET; RING_MATRIX_TRACE_IN_CARRIER]]);;

let RING_MATRIX_TRACE_1_2 = prove
 (`!a:A ring.
        ring_matrix_trace a (ring_matrix_1 a:A^2^2) =
        ring_add a (ring_1 a) (ring_1 a)`,
  GEN_TAC THEN MAT2_EXPAND_TAC);;

let RING_MATRIX_UNIPOTENT_TRACE_DET_2 = prove
 (`!(a:A ring) (m:A^2^2).
        integral_domain a /\ ring_matrix a m /\
        ring_matrix_add a (ring_matrix_mul a m m) (ring_matrix_1 a) =
        ring_matrix_add a m m
        ==> ring_matrix_trace a m = ring_add a (ring_1 a) (ring_1 a) /\
            ring_matrix_det a m = ring_1 a`,
  REPEAT GEN_TAC THEN
  SUBST1_TAC(ISPEC `m:A^2^2` RING_MAT2_EXPAND) THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN
  SPEC_TAC(`(m:A^2^2)$2$2`,`w:A`) THEN SPEC_TAC(`(m:A^2^2)$2$1`,`z:A`) THEN
  SPEC_TAC(`(m:A^2^2)$1$2`,`y:A`) THEN SPEC_TAC(`(m:A^2^2)$1$1`,`x:A`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
  MAT2_EXPAND_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!d t:A. d IN ring_carrier a /\ t IN ring_carrier a /\
            ring_pow a d 2 = ring_0 a /\
            ring_sub a (ring_pow a t 2)
              (ring_mul a (ring_add a (ring_1 a) (ring_1 a)) d) = ring_0 a
            ==> d = ring_0 a /\ t = ring_0 a`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `d = ring_0 (a:A ring)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`a:A ring`; `d:A`; `2`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`a:A ring`; `t:A`; `2`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `ring_sub a (ring_pow a t 2)
        (ring_mul a (ring_add a (ring_1 a) (ring_1 a)) d) =
      ring_0 (a:A ring)` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(t:A) IN ring_carrier a` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_sub a (ring_mul a (ring_sub a x (ring_1 a)) (ring_sub a w (ring_1 a)))
               (ring_mul a y z):A`;
    `ring_sub a (ring_add a x w) (ring_add a (ring_1 a) (ring_1 a)):A`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAT2_CARRIER_TAC; MAT2_CARRIER_TAC;
      MAT2_RING_RULE_TAC; MAT2_RING_RULE_TAC];
    STRIP_TAC THEN MAT2_RING_RULE_TAC]);;

let RING_MATRIX_TRACE_DET_UNIPOTENT_2 = prove
 (`!(a:A ring) (m:A^2^2).
        ring_matrix a m /\
        ring_matrix_trace a m = ring_add a (ring_1 a) (ring_1 a) /\
        ring_matrix_det a m = ring_1 a
        ==> ring_matrix_add a (ring_matrix_mul a m m) (ring_matrix_1 a) =
            ring_matrix_add a m m`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th)))) THEN
  MAT2_ENTRIES_RING_RULE_TAC [`m:A^2^2`]);;

let GENERAL_LINEAR_GROUP_2_POW_CHAR_TRACE_DET = prove
 (`!(a:A ring) (m:A^2^2) n.
        field a /\ prime(ring_char a) /\
        m IN group_carrier(general_linear_group a) /\
        group_pow (general_linear_group a) m (ring_char a EXP n) =
        ring_matrix_1 a
        ==> ring_matrix_trace a m = ring_add a (ring_1 a) (ring_1 a) /\
            ring_matrix_det a m = ring_1 a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `ring_matrix_det a (m:A^2^2) = ring_1 a` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:A ring`; `n:num`]
      RING_MONOMORPHISM_FROBENIUS_ITERATE) THEN
    ASM_REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[RING_MATRIX_DET; RING_1] THEN
    MP_TAC(ISPECL [`a:A ring`; `m:A^2^2`; `ring_char(a:A ring) EXP n`]
      GENERAL_LINEAR_GROUP_DET_POW) THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET_1; RING_POW_ONE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `?j. group_element_order (general_linear_group a) (m:A^2^2) =
        ring_char(a:A ring) EXP j`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group(a:A ring):(A^2^2)group`; `m:A^2^2`;
                   `ring_char(a:A ring) EXP n`] GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DIVIDES_PRIMEPOW th]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`;
                 `group_carrier(subgroup_generated (general_linear_group a)
                                  {m:A^2^2})`; `j:num`]
    GENERAL_LINEAR_GROUP_2_PGROUP_FIXED_VECTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED; HAS_SIZE] THEN
    MP_TAC(ISPECL [`general_linear_group(a:A ring):(A^2^2)group`; `m:A^2^2`]
      FINITE_CYCLIC_SUBGROUP_ORDER) THEN
    MP_TAC(ISPECL [`general_linear_group(a:A ring):(A^2^2)group`; `m:A^2^2`]
      CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_SIMP_TAC[EXP_EQ_0] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PRIME_IMP_NZ th]);
    DISCH_THEN(X_CHOOSE_THEN `v:A^2` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:A^2^2`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `m:A^2^2`; `v:A^2`; `ring_1 a:A`]
    RING_MATRIX_2_EIGENVALUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_1] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(m:A^2^2) IN group_carrier(general_linear_group a)` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
      ASM_SIMP_TAC[RING_MUL_LID]];
    DISCH_TAC] THEN
  SUBGOAL_THEN `ring_matrix a (m:A^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(m:A^2^2) IN group_carrier(general_linear_group a)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_matrix_det a (m:A^2^2) = ring_1 a` THEN
  UNDISCH_TAC
   `ring_mul a (ring_sub a (ring_1 a) ((m:A^2^2)$1$1))
               (ring_sub a (ring_1 a) (m$2$2)) =
    ring_mul a (m$1$2) (m$2$1)` THEN
  MAT2_ENTRIES_RING_RULE_TAC [`m:A^2^2`]);;

let RING_MATRIX_LINE_DEFECT_TRACE_2 = prove
 (`!(a:A ring) (m:A^2^2) (w:A^2).
        ring_matrix a m /\ ring_vector a w /\
        (!x. ring_vector a x
             ==> (lambda i. ring_sub a ((ring_matrix_vector_mul a m x)$i)
                                       (x$i)):A^2 IN ring_vector_line a w)
        ==> ring_matrix_trace a m =
            ring_add a (ring_1 a) (ring_matrix_det a m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_vector_basis a 1:A^2)$1 = ring_1 a /\
    (ring_vector_basis a 1:A^2)$2 = ring_0 a /\
    (ring_vector_basis a 2:A^2)$1 = ring_0 a /\
    (ring_vector_basis a 2:A^2)$2 = ring_1 a`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[ring_vector_basis; LAMBDA_BETA; DIMINDEX_2; ARITH]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `ring_vector_basis a 1:A^2` th) THEN
    MP_TAC(SPEC `ring_vector_basis a 2:A^2` th)) THEN
  REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS; IN_RING_VECTOR_LINE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && can (find_term ((=) `w:A^2`)) (concl th)))) THEN
  REWRITE_TAC[RING_VECTOR_2_EQ] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  MP_TAC(ISPECL [`a:A ring`; `m:A^2^2`; `ring_vector_basis a 1:A^2`]
    RING_MATRIX_VECTOR_MUL_2) THEN
  MP_TAC(ISPECL [`a:A ring`; `m:A^2^2`; `ring_vector_basis a 2:A^2`]
    RING_MATRIX_VECTOR_MUL_2) THEN
  ASM_REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_VECTOR_2] o
    check (fun th -> concl th = `ring_vector a (w:A^2)`)) THEN
  MAT2_ENTRIES_RING_RULE_TAC [`m:A^2^2`]);;

(* ------------------------------------------------------------------------- *)
(* Matrix criteria for irreducibility of r acting on a^2 (Schur's lemma),    *)
(* and absolute irreducibility under a change of field. For r irreducible,   *)
(* no nonzero vector spans a line stable under r(G)                          *)
(* (IRREDUCIBLE_MATRIX_ACTION_NO_LINE_2), and conversely                     *)
(* (IRREDUCIBLE_MATRIX_ACTION_LINE_2, by RING_VECTOR_2_SPAN), so             *)
(* irreducibility descends along a homomorphism of fields                    *)
(* (IRREDUCIBLE_MATRIX_ACTION_MAP_2) and passes to conjugates c r(g) c^-1    *)
(* (IRREDUCIBLE_MATRIX_ACTION_CONJUGATE_2); also r is absolutely irreducible *)
(* exactly when it is irreducible and only scalar matrices commute with r(G) *)
(* (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_COMMUTANT, in any dimension, from   *)
(* ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE). If no line is stable under r(u),    *)
(* then a matrix commuting with r(u) that kills a nonzero vector is 0        *)
(* (MATRIX_NO_LINE_COMMUTANT_KILLS_VECTOR_2), and every matrix commuting     *)
(* with r(u) is p + q y for any nonscalar y commuting with r(u)              *)
(* (MATRIX_NO_LINE_COMMUTANT_AFFINE_2). An absolutely irreducible r has more *)
(* than two values (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_IMAGE_CARD_2): two  *)
(* values commute, so they would be scalars.                                 *)
(*                                                                           *)
(* In any dimension, if f is a homomorphism of fields from a to b and the    *)
(* matrices f(r(g)) span all matrices over b, then the r(g) span all         *)
(* matrices over a (RING_MATRIX_SPAN_DESCENT): the n^2 entry functions of    *)
(* the r(g) are then independent over a, so some n^2 x n^2 minor of them is  *)
(* nonzero (RING_DET_MINOR_SELECTION) and its n^2 matrices span              *)
(* (FUNCTIONS_INDEPENDENT_SPAN). Hence, for any group, r is absolutely       *)
(* irreducible exactly when its base change to b is                          *)
(* (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_BASE_CHANGE_EQ; one direction holds *)
(* over any nontrivial rings,                                                *)
(* ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_BASE_CHANGE), absolute               *)
(* irreducibility depends only on the character                              *)
(* (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_OF_TRACE, from                      *)
(* ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE_CHARACTER), and for Galois            *)
(* representations r is absolutely irreducible exactly when its base change  *)
(* to b is (GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE_EQ). For b         *)
(* algebraically closed that is irreducibility of the base change            *)
(* (GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_ALGEBRAICALLY_CLOSED, by               *)
(* ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE_ALGEBRAICALLY_CLOSED). Over a local   *)
(* ring a with maximal ideal j, r is absolutely irreducible when its         *)
(* reduction modulo j is (GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_OF_RESIDUAL, by  *)
(* Nakayama's lemma in FREE_MODULE_RESIDUAL_ENDOMORPHISMS), so the r(g) span *)
(* the matrices over a (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION). If r(g0) has  *)
(* independent eigenvectors u0 and u1 with distinct eigenvalues and r(h0)    *)
(* maps u0 into the line of u1, then r is irreducible                        *)
(* (IRREDUCIBLE_MATRIX_ACTION_EIGENVECTOR_SWAP_2: a stable line is one of    *)
(* the two eigenlines of r(g0), by GENERAL_LINEAR_GROUP_2_EIGENVECTOR_LINES, *)
(* and r(h0) moves both); with the eigenvectors over an extension field b it *)
(* is absolutely irreducible                                                 *)
(* (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_EIGENVECTOR_SWAP_2, over an         *)
(* algebraic closure of b).                                                  *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_IMAGE_CARD_2 = prove
 (`!(a:A ring) (G:H group) (r:H->A^2^2).
        field a /\ group_homomorphism (G,general_linear_group a) r /\
        absolutely_irreducible_group_module a G
          (free_module a {i | i < dimindex(:2)}) (matrix_action a r) /\
        FINITE(IMAGE r (group_carrier G))
        ==> ~(CARD(IMAGE r (group_carrier G)) <= 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `G:H group`; `r:H->A^2^2`]
    (INST_TYPE [`:2`,`:N`] ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_COMMUTANT)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comm")) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix a ((r:H->A^2^2) g) /\
            ring_unit a (ring_matrix_det a (r g))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> concl th =
        `group_homomorphism (G,general_linear_group a) (r:H->A^2^2)`)) THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:H->A^2^2) (group_id G) = ring_matrix_1 a` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> concl th =
        `group_homomorphism (G,general_linear_group a) (r:H->A^2^2)`)) THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g h. g IN group_carrier G /\ h IN group_carrier G
          ==> ring_matrix_mul a ((r:H->A^2^2) g) (r h) =
              ring_matrix_mul a (r h) (r g)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:H`; `h:H`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(r:H->A^2^2) g = ring_matrix_1 a` THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID]; ALL_TAC] THEN
    ASM_CASES_TAC `(r:H->A^2^2) h = ring_matrix_1 a` THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID]; ALL_TAC] THEN
    ASM_CASES_TAC `(r:H->A^2^2) g = r h` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`{ring_matrix_1 a,(r:H->A^2^2) g,r h}`;
                   `IMAGE (r:H->A^2^2) (group_carrier G)`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_IMAGE] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[GROUP_ID]; ALL_TAC] THEN
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC
     `CARD(IMAGE (r:H->A^2^2) (group_carrier G)) <= 2` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `G:H group`; `r:H->A^2^2`]
    IRREDUCIBLE_MATRIX_ACTION_NO_LINE_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_vector_basis a 1:A^2`) THEN
  REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS; NOT_IMP; NOT_EXISTS_THM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_VECTOR_2_EQ] THEN
    SIMP_TAC[ring_vector_basis; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  X_GEN_TAC `g:H` THEN
  ASM_CASES_TAC `(g:H) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "comm" (MP_TAC o SPEC `(r:H->A^2^2) g`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR; RING_VECTOR_RING_VECTOR_BASIS;
               IN_RING_VECTOR_LINE] THEN
  EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[]);;

let RING_MATRIX_SPAN_DESCENT = prove
 (`!(a:A ring) (b:B ring) (f:A->B) (G:H group) (r:H->A^N^N).
        field a /\ field b /\ ring_homomorphism(a,b) f /\
        (!g. g IN group_carrier G ==> ring_matrix a (r g)) /\
        (!m:B^N^N.
            ring_matrix b m
            ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                      (!g. g IN s ==> c g IN ring_carrier b) /\
                      !i j. 1 <= i /\ i <= dimindex(:N) /\
                            1 <= j /\ j <= dimindex(:N)
                            ==> m$i$j =
                                ring_sum b s
                                 (\g. ring_mul b (c g)
                                       ((ring_matrix_map f (r g))$i$j)))
        ==> !m:A^N^N.
                ring_matrix a m
                ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                          (!g. g IN s ==> c g IN ring_carrier a) /\
                          !i j. 1 <= i /\ i <= dimindex(:N) /\
                                1 <= j /\ j <= dimindex(:N)
                                ==> m$i$j =
                                    ring_sum a s
                                     (\g. ring_mul a (c g) ((r g)$i$j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier a /\ (f:A->B) x = ring_0 b ==> x = ring_0 a`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; RING_MONOMORPHISM_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier a ==> (f:A->B) x IN ring_carrier b`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `n = dimindex(:N)` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[DIMINDEX_NONZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k < n * n
        ==> 1 <= k DIV n + 1 /\ k DIV n + 1 <= n /\
            1 <= k MOD n + 1 /\ k MOD n + 1 <= n`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[ARITH_RULE `1 <= x + 1`; ARITH_RULE `x + 1 <= n <=> x < n`] THEN
    ASM_SIMP_TAC[RDIV_LT_EQ; MOD_LT_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g i j. g IN group_carrier G /\ 1 <= i /\ i <= n /\ 1 <= j /\ j <= n
            ==> ((r:H->A^N^N) g)$i$j IN ring_carrier a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:H` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_matrix"))
        (concl th) &&
      not(can (find_term (fun t -> is_const t &&
                            fst(dest_const t) = "ring_sum"))
        (concl th)))) THEN
    ASM_REWRITE_TAC[ring_matrix] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (!k. k < n * n ==> c k IN ring_carrier a) /\
        (!g. g IN group_carrier G
             ==> ring_sum a {k:num | k < n * n}
                  (\k. ring_mul a (c k)
                        (((r:H->A^N^N) g)$(k DIV n + 1)$(k MOD n + 1))) =
                 ring_0 a)
        ==> !k. k < n * n ==> c k = ring_0 (a:A ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN X_GEN_TAC `k0:num` THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      try let v,bd = dest_forall(concl th) in
          let _,cc = dest_imp bd in
          is_eq cc && rhs cc = `ring_0 (a:A ring)`
      with Failure _ -> false)) THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `(lambda i j. if (i - 1) * n + (j - 1) = k0 then ring_1 b else ring_0 b):
      B^N^N` o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_sum"))
          (concl th) &&
        can (find_term (fun t -> is_const t &&
                           fst(dest_const t) = "ring_matrix"))
          (concl th))) THEN
    ANTS_TAC THENL
     [SIMP_TAC[ring_matrix; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:H->bool` (X_CHOOSE_THEN `e:H->B`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `!g:H. g IN s ==> g IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum b {k:num | k < n * n}
       (\k. ring_mul b ((f:A->B)(c k))
             (((lambda i j. if (i - 1) * n + (j - 1) = k0 then ring_1 b
                            else ring_0 b):B^N^N)$(k DIV n + 1)$
                                               (k MOD n + 1)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       `ring_sum b {k:num | k < n * n}
          (\k. if k = k0 then (f:A->B)(c k0) else ring_0 b)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        MP_TAC(MP (SPEC `k:num` (ASSUME
         `!k. k < n * n
              ==> 1 <= k DIV n + 1 /\ k DIV n + 1 <= n /\
                  1 <= k MOD n + 1 /\ k MOD n + 1 <= n`))
         (ASSUME `(k:num) < n * n`)) THEN
        STRIP_TAC THEN
        SIMP_TAC[LAMBDA_BETA; ASSUME `dimindex(:N) = n`;
                 ASSUME `1 <= k DIV n + 1`; ASSUME `k DIV n + 1 <= n`;
                 ASSUME `1 <= k MOD n + 1`; ASSUME `k MOD n + 1 <= n`] THEN
        REWRITE_TAC[ADD_SUB] THEN
        MP_TAC(SPECL [`k:num`; `n:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
        REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum b {k:num | k < n * n}
        (\k. ring_sum b s
               (\g. ring_mul b ((f:A->B)(c k))
                      (ring_mul b (e g)
                        (f(((r:H->A^N^N) g)$(k DIV n + 1)$
                                            (k MOD n + 1))))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MP_TAC(MP (SPEC `k:num` (ASSUME
       `!k. k < n * n
            ==> 1 <= k DIV n + 1 /\ k DIV n + 1 <= n /\
                1 <= k MOD n + 1 /\ k MOD n + 1 <= n`))
       (ASSUME `(k:num) < n * n`)) THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      X_GEN_TAC `g:H` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`k:num`; `g:H`] THEN STRIP_TAC THEN
      MP_TAC(MP (SPEC `k:num` (ASSUME
       `!k. k < n * n
            ==> 1 <= k DIV n + 1 /\ k DIV n + 1 <= n /\
                1 <= k MOD n + 1 /\ k MOD n + 1 <= n`))
       (ASSUME `(k:num) < n * n`)) THEN
      STRIP_TAC THEN
      REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `g:H` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(g:H) IN group_carrier G /\ (e:H->B) g IN ring_carrier b`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. k < n * n
          ==> (c:num->A) k IN ring_carrier a /\
              ((r:H->A^N^N) g)$(k DIV n + 1)$(k MOD n + 1) IN ring_carrier a`
    ASSUME_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      MP_TAC(MP (SPEC `k:num` (ASSUME
       `!k. k < n * n
            ==> 1 <= k DIV n + 1 /\ k DIV n + 1 <= n /\
                1 <= k MOD n + 1 /\ k MOD n + 1 <= n`))
       (ASSUME `(k:num) < n * n`)) THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul b ((e:H->B) g)
       ((f:A->B) (ring_sum a {k:num | k < n * n}
          (\k. ring_mul a ((c:num->A) k)
                (((r:H->A^N^N) g)$(k DIV n + 1)$(k MOD n + 1)))))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        W(MP_TAC o PART_MATCH (lhand o rand)
          (MATCH_MP RING_HOMOMORPHISM_SUM th) o rand o rand o snd)) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        X_GEN_TAC `k:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
        ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF] THEN
      SUBGOAL_THEN
       `ring_sum b {k:num | k < n * n}
         (\k. (f:A->B) (ring_mul a ((c:num->A) k)
                         (((r:H->A^N^N) g)$(k DIV n + 1)$(k MOD n + 1)))) =
        ring_sum b {k:num | k < n * n}
         (\k. ring_mul b (f (c k)) (f ((r g)$(k DIV n + 1)$(k MOD n + 1))))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!k. k < n * n
            ==> (f:A->B) ((c:num->A) k) IN ring_carrier b /\
                f (((r:H->A^N^N) g)$(k DIV n + 1)$(k MOD n + 1)) IN
                ring_carrier b`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG_LT; IN_ELIM_THM;
                   RING_MUL] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_AC; RING_MUL];
      FIRST_X_ASSUM(MP_TAC o SPEC `g:H` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_sum"))
          (concl th) &&
        can (find_term ((=) `c:num->A`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
      ASM_SIMP_TAC[RING_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `{k:num | k < n * n}`; `group_carrier(G:H group)`;
                 `\k (g:H). ((r:H->A^N^N) g)$(k DIV n + 1)$(k MOD n + 1)`]
    RING_DET_MINOR_SELECTION) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `g:H`] THEN STRIP_TAC THEN
    MP_TAC(MP (SPEC `k:num` (ASSUME
     `!k. k < n * n
          ==> 1 <= k DIV n + 1 /\ k DIV n + 1 <= n /\
              1 <= k MOD n + 1 /\ k MOD n + 1 <= n`))
     (ASSUME `(k:num) < n * n`)) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `g0:num->H` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`a:A ring`;
                 `\i x. ((r:H->A^N^N) ((g0:num->H) i))$(x DIV n + 1)$
                        (x MOD n + 1)`;
                 `{k:num | k < n * n}`] FUNCTIONS_INDEPENDENT_SPAN) THEN
  REWRITE_TAC[CARD_NUMSEG_LT; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!i x. i < n * n /\ x < n * n
          ==> ((r:H->A^N^N) ((g0:num->H) i))$(x DIV n + 1)$(x MOD n + 1) IN
              ring_carrier a`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `x:num`] THEN STRIP_TAC THEN
    MP_TAC(MP (SPEC `x:num` (ASSUME
     `!k. k < n * n
          ==> 1 <= k DIV n + 1 /\ k DIV n + 1 <= n /\
              1 <= k MOD n + 1 /\ k MOD n + 1 <= n`))
     (ASSUME `(x:num) < n * n`)) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`a:A ring`; `{k:num | k < n * n}`;
                   `\i j. ((r:H->A^N^N) ((g0:num->H) j))$(i DIV n + 1)$
                          (i MOD n + 1)`] RING_DET_EQ_0_COLUMNS) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[th] o
      check (is_neg o concl))) THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `c:num->A`) THEN
    MATCH_MP_TAC(TAUT `p /\ r /\ (~q ==> s) ==> ~(p /\ q /\ r) ==> s`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `c:num->A`)) (concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_sum"))
          (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
      MESON_TAC[]];
    DISCH_TAC] THEN
  X_GEN_TAC `m:A^N^N` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\x. (m:A^N^N)$(x DIV n + 1)$(x MOD n + 1)` o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_var t && fst(dest_var t) = "f" &&
                     type_of t = `:num->A`)) (concl th))) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    MP_TAC(MP (SPEC `x:num` (ASSUME
     `!k. k < n * n
          ==> 1 <= k DIV n + 1 /\ k DIV n + 1 <= n /\
              1 <= k MOD n + 1 /\ k MOD n + 1 <= n`))
     (ASSUME `(x:num) < n * n`)) THEN
    STRIP_TAC THEN UNDISCH_TAC `ring_matrix a (m:A^N^N)` THEN
    REWRITE_TAC[ring_matrix] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `d:num->A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `IMAGE (g0:num->H) {k:num | k < n * n}` THEN
  EXISTS_TAC `\g:H. (d:num->A) (@i. i < n * n /\ g0 i = g)` THEN
  SUBGOAL_THEN
   `!i. i < n * n ==> (@i'. i' < n * n /\ (g0:num->H) i' = g0 i) = i`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN SELECT_ELIM_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC[FINITE_NUMSEG_LT];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    REWRITE_TAC[MP (SPEC `x:num` (ASSUME
      `!i. i < n * n ==> (@i'. i' < n * n /\ (g0:num->H) i' = g0 i) = i`))
      (ASSUME `(x:num) < n * n`)] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `d:num->A`)) (concl th) &&
      not(can (find_term ((=) `m:A^N^N`)) (concl th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_ASSUM(ACCEPT_TAC o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `g0:num->H`)) (concl th) &&
      not(can (find_term (fun t -> is_const t && fst(dest_const t) = "@"))
        (concl th)) &&
      not(can (find_term (fun t -> is_const t && fst(dest_const t) = "IN"))
        (concl th))));
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN
   `(i - 1) * n + (j - 1) < n * n /\
    ((i - 1) * n + (j - 1)) DIV n + 1 = i /\
    ((i - 1) * n + (j - 1)) MOD n + 1 = j`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `i - 1 < n /\ j - 1 < n` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`(i - 1) * n + (j - 1)`; `n:num`; `i - 1`; `j - 1`]
      DIVMOD_UNIQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [TRANS_TAC LTE_TRANS `(i - 1) * n + n` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN
      REWRITE_TAC[ARITH_RULE `u * n + n = (u + 1) * n`] THEN
      REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(i - 1) * n + (j - 1)` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `d:num->A`)) (concl th) &&
    can (find_term ((=) `m:A^N^N`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[MP (SPEC `k:num` (ASSUME
      `!i. i < n * n ==> (@i'. i' < n * n /\ (g0:num->H) i' = g0 i) = i`))
      (ASSUME `(k:num) < n * n`)]);;

let ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_BASE_CHANGE_EQ = prove
 (`!(a:R ring) (b:S ring) (f:R->S) (G:H group) (r:H->R^N^N).
        field a /\ field b /\ ring_homomorphism(a,b) f /\
        group_homomorphism(G,general_linear_group a) r
        ==> (absolutely_irreducible_group_module a G
               (free_module a {i | i < dimindex(:N)}) (matrix_action a r) <=>
             absolutely_irreducible_group_module b G
               (free_module b {i | i < dimindex(:N)})
               (matrix_action b (\g. ring_matrix_map f (r g))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_1 a = ring_0 (a:R ring)) /\ ~(ring_1 b = ring_0 (b:S ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_BASE_CHANGE THEN
    EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(G:H group,general_linear_group b)
      (\g. ring_matrix_map (f:R->S) ((r:H->R^N^N) g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `b:S ring`; `f:R->S`;
                 `G:H group`; `r:H->R^N^N`] RING_MATRIX_SPAN_DESCENT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
  EXISTS_TAC `G:H group` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Odd representations (Gelbart, in Cornell, Silverman and Stevens, Modular  *)
(* Forms and Fermat's Last Theorem, p. 161). If c is an involution with det  *)
(* r(c) = -1, then r(c) has the distinct eigenvalues 1 and -1, a matrix      *)
(* commuting with r(G) preserves both eigenlines and, as r is irreducible,   *)
(* is scalar; so r is absolutely irreducible                                 *)
(* (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_INVOLUTION_2). For k an algebraic   *)
(* closure of Q, complex conjugation (QBAR_COMPLEX_CONJUGATION) is such an   *)
(* involution for an odd residual Galois representation                      *)
(* (GALOIS_REP_ODD_IRREDUCIBLE_IMP_ABSOLUTELY_IRREDUCIBLE).                  *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_INVOLUTION_2 = prove
 (`!(a:A ring) (G:H group) (r:H->A^2^2) c.
        field a /\ ~(ring_char a = 2) /\
        group_homomorphism (G,general_linear_group a) r /\
        irreducible_group_module a G (free_module a {i | i < dimindex(:2)})
          (matrix_action a r) /\
        c IN group_carrier G /\ group_mul G c c = group_id G /\
        ring_matrix_det a (r c) = ring_neg a (ring_1 a)
        ==> absolutely_irreducible_group_module a G
              (free_module a {i | i < dimindex(:2)}) (matrix_action a r)`,
  let entries_tac =
    MP_TAC(ISPECL [`a:A ring`; `(r:H->A^2^2) c`] RING_MATRIX_TRACE_DET_2) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        concl th = `ring_matrix a ((r:H->A^2^2) c)`)) THEN
    MAP_EVERY (fun t ->
      UNDISCH_TAC (subst [t,`z:A`] `(z:A) IN ring_carrier a`))
     [`((r:H->A^2^2) c)$1$1`; `((r:H->A^2^2) c)$1$2`;
      `((r:H->A^2^2) c)$2$1`; `((r:H->A^2^2) c)$2$2`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    SPEC_TAC(`((r:H->A^2^2) c)$2$2`,`m22:A`) THEN
    SPEC_TAC(`((r:H->A^2^2) c)$2$1`,`m21:A`) THEN
    SPEC_TAC(`((r:H->A^2^2) c)$1$2`,`m12:A`) THEN
    SPEC_TAC(`((r:H->A^2^2) c)$1$1`,`m11:A`) THEN
    CONV_TAC RING_RULE in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPEC `a:A ring` FIELD_RING_OF_NUM_2_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_COMMUTANT] THEN
  X_GEN_TAC `y:A^2^2` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G ==> ring_matrix a ((r:H->A^2^2) g)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul a ((r:H->A^2^2) c) (r c) = ring_matrix_1 a`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
        "group_homomorphism" with Failure _ -> false)) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 MP_TAC
      (MP_TAC o SPECL [`c:H`; `c:H`] o CONJUNCT2))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix a ((r:H->A^2^2) c)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `(r:H->A^2^2) c`]
    RING_MATRIX_INVOLUTION_TRACE_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?w1:A^2. ring_vector a w1 /\ ~(w1 = lambda i. ring_0 a) /\
             ring_matrix_vector_mul a ((r:H->A^2^2) c) w1 =
             (lambda i. ring_mul a (ring_1 a) (w1$i))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_2_EIGENVECTOR THEN
    ASM_REWRITE_TAC[RING_1] THEN entries_tac;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w2:A^2. ring_vector a w2 /\ ~(w2 = lambda i. ring_0 a) /\
             ring_matrix_vector_mul a ((r:H->A^2^2) c) w2 =
             (lambda i. ring_mul a (ring_neg a (ring_1 a)) (w2$i))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_2_EIGENVECTOR THEN
    ASM_SIMP_TAC[RING_1; RING_NEG] THEN entries_tac;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(?d. d IN ring_carrier a /\ (r:H->A^2^2) c = ring_matrix_scalar a d)`
  ASSUME_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~(ring_of_num a 2 = ring_0 (a:A ring))` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_matrix_mul a ((r:H->A^2^2) c) (r c) = ring_matrix_1 a` THEN
    UNDISCH_TAC
     `ring_matrix_det a ((r:H->A^2^2) c) = ring_neg a (ring_1 a)` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(d:A) IN ring_carrier a` THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCH_TAC THEN MAT2_EXPAND_TAC THEN
    UNDISCH_TAC `(d:A) IN ring_carrier a` THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul a (y:A^2^2) ((r:H->A^2^2) c) = ring_matrix_mul a (r c) y`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `(r:H->A^2^2) c`; `y:A^2^2`; `w1:A^2`;
                 `ring_1 a:A`]
    RING_MATRIX_COMMUTING_EIGENVECTOR_NONSCALAR_2) THEN
  MP_TAC(ISPECL [`a:A ring`; `(r:H->A^2^2) c`; `y:A^2^2`; `w2:A^2`;
                 `ring_neg a (ring_1 a):A`]
    RING_MATRIX_COMMUTING_EIGENVECTOR_NONSCALAR_2) THEN
  ASM_SIMP_TAC[RING_1; RING_NEG; IN_RING_VECTOR_LINE] THEN
  DISCH_THEN(X_CHOOSE_THEN `be:A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `al:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(ring_1 a = ring_neg a (ring_1 (a:A ring)))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num a 2 = ring_0 (a:A ring))` THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_1 a = ring_neg a (ring_1 (a:A ring))` THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `(r:H->A^2^2) c`; `w1:A^2`; `w2:A^2`;
                 `ring_1 a:A`; `ring_neg a (ring_1 a):A`]
    RING_MATRIX_EIGENVECTORS_INDEPENDENT_2) THEN
  ASM_SIMP_TAC[RING_1; RING_NEG] THEN DISCH_TAC THEN
  ASM_CASES_TAC `al:A = be` THENL
   [EXISTS_TAC `al:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`a:A ring`; `y:A^2^2`; `w1:A^2`; `w2:A^2`; `al:A`]
      RING_MATRIX_EQ_SCALAR_INDEPENDENT_2) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(?d. d IN ring_carrier a /\ (y:A^2^2) = ring_matrix_scalar a d)`
  ASSUME_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~(al:A = be)` THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `d:A` THEN CONJ_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:2`,`:N`] RING_VECTOR_LMUL_CANCEL) THENL
     [MAP_EVERY EXISTS_TAC [`a:A ring`; `w1:A^2`];
      MAP_EVERY EXISTS_TAC [`a:A ring`; `w2:A^2`]] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `y:A^2^2 = ring_matrix_scalar a d`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    ASM_SMT_TAC[RING_MATRIX_VECTOR_MUL_SCALAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `G:H group`; `r:H->A^2^2`]
    IRREDUCIBLE_MATRIX_ACTION_NO_LINE_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w1:A^2`) THEN
  ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `g:H` THEN
  ASM_CASES_TAC `(g:H) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MATRIX_COMMUTING_EIGENVECTOR_NONSCALAR_2 THEN
  MAP_EVERY EXISTS_TAC [`y:A^2^2`; `al:A`] THEN ASM_SIMP_TAC[]);;

let GALOIS_REP_ODD_IRREDUCIBLE_IMP_ABSOLUTELY_IRREDUCIBLE = prove
 (`!(k:A ring) (a:R ring) (r:(A->A)->R^2^2).
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        ~(ring_char a = 2) /\
        residual_galois_rep (subfield_generated k {},k) I a r /\
        galois_rep_irreducible (subfield_generated k {},k) I a r /\
        galois_rep_odd (subfield_generated k {},k) I a r
        ==> galois_rep_absolutely_irreducible
              (subfield_generated k {},k) I a r`,
  REWRITE_TAC[residual_galois_rep; galois_rep_irreducible; galois_rep_odd;
              galois_rep_absolutely_irreducible] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` QBAR_COMPLEX_CONJUGATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->A` (X_CHOOSE_THEN `e:A->complex`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_INVOLUTION_2 THEN
  EXISTS_TAC `c:A->A` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restriction to a subgroup u of index two (compare James and Liebeck,      *)
(* Representations and Characters of Groups, (20.9) and (20.10), pp.         *)
(* 217-218, for complex characters). Suppose that r is absolutely            *)
(* irreducible on G but not on u. If some vector v spans a line stable under *)
(* r(u), then v and v' = r(g0) v are independent, and the projection onto    *)
(* the line of v along v' commutes with r(u) and satisfies r(s) x + x r(s) = *)
(* tr(x) r(s) for s outside u. Otherwise some nonscalar y commutes with      *)
(* r(u), every matrix commuting with r(u) is affine in y, and the conjugate  *)
(* r(s) y r(s)^-1 is either y, which would make y commute with r(G), or      *)
(* tr(y) - y. This gives the dihedral normal form                            *)
(* (MATRIX_ACTION_INDEX_2_DIHEDRAL_FORM_2). From it, 2 x 2 algebra           *)
(* (MATRIX_ACTION_DIHEDRAL_FORM_CONSEQUENCES_2) gives the four consequences  *)
(* of MATRIX_ACTION_INDEX_2_NOT_ABSOLUTELY_IRREDUCIBLE_2. In the other       *)
(* direction, if tr r(s h) = 0 for all h in a subgroup u, then r is not      *)
(* absolutely irreducible on u, in any dimension                             *)
(* (NOT_ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_TRACE_ZERO_COSET): the trace    *)
(* form would make r(s) = 0 (GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_TRACE_FORM).  *)
(* ------------------------------------------------------------------------- *)

let MATRIX_ACTION_DIHEDRAL_FORM_CONSEQUENCES_2 = prove
 (`!(a:A ring) (G:H group) (r:H->A^2^2) u (x:A^2^2).
        field a /\ ~(ring_char a = 2) /\
        group_homomorphism (G,general_linear_group a) r /\
        u SUBSET group_carrier G /\ ring_matrix a x /\
        ~(ring_sub a (ring_pow a (ring_matrix_trace a x) 2)
            (ring_mul a (ring_of_num a 4) (ring_matrix_det a x)) = ring_0 a) /\
        (!h. h IN u
             ==> ring_matrix_mul a (r h) x = ring_matrix_mul a x (r h)) /\
        (!s. s IN group_carrier G /\ ~(s IN u)
             ==> ring_matrix_add a (ring_matrix_mul a (r s) x)
                   (ring_matrix_mul a x (r s)) =
                 ring_matrix_mul a
                   (ring_matrix_scalar a (ring_matrix_trace a x)) (r s))
        ==> (!s. s IN group_carrier G /\ ~(s IN u)
                 ==> ring_matrix_trace a (r s) = ring_0 a) /\
            (!s. s IN group_carrier G /\
                 ring_matrix_trace a (r s) = ring_add a (ring_1 a) (ring_1 a) /\
                 ring_matrix_det a (r s) = ring_1 a
                 ==> s IN u /\ r s = ring_matrix_1 a) /\
            (!h s. h IN u /\ s IN group_carrier G /\
                   ~(?c. c IN ring_carrier a /\ r h = ring_matrix_scalar a c) /\
                   ring_matrix_mul a (r s) (r h) = ring_matrix_mul a (r h) (r s)
                   ==> s IN u) /\
            (!h. h IN u /\
                 ring_sub a (ring_pow a (ring_matrix_trace a (r h)) 2)
                   (ring_mul a (ring_of_num a 4) (ring_matrix_det a (r h))) =
                 ring_0 a
                 ==> ?c. c IN ring_carrier a /\ r h = ring_matrix_scalar a c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPEC `a:A ring` FIELD_RING_OF_NUM_2_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G ==> ring_matrix a ((r:H->A^2^2) g)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(?c. c IN ring_carrier a /\ (x:A^2^2) = ring_matrix_scalar a c)`
  ASSUME_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `~(ring_sub a (ring_pow a (ring_matrix_trace a (x:A^2^2)) 2)
          (ring_mul a (ring_of_num a 4) (ring_matrix_det a x)) = ring_0 a)` THEN
    ASM_SIMP_TAC[RING_MATRIX_DISCRIMINANT_SCALAR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier G /\ ~(s IN u)
        ==> ring_matrix_trace a ((r:H->A^2^2) s) = ring_0 a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_ANTICOMMUTING_TRACE_2 THEN
    EXISTS_TAC `x:A^2^2` THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!h. h IN u
        ==> ?p q. p IN ring_carrier a /\ q IN ring_carrier a /\
                  (r:H->A^2^2) h =
                  ring_matrix_add a (ring_matrix_scalar a p)
                    (ring_matrix_mul a (ring_matrix_scalar a q) x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_COMMUTANT_NONSCALAR_2 THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_matrix"
                               with Failure _ -> false)) (concl th) &&
      not(can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_mul"
                                   with Failure _ -> false)) (concl th)))) THEN
    UNDISCH_TAC `(u:H->bool) SUBSET group_carrier G` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN u /\
        ring_sub a (ring_pow a (ring_matrix_trace a ((r:H->A^2^2) h)) 2)
          (ring_mul a (ring_of_num a 4) (ring_matrix_det a (r h))) =
        ring_0 a
        ==> ?c. c IN ring_carrier a /\ r h = ring_matrix_scalar a c`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:H` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:H` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_add"
                               with Failure _ -> false)) (concl th) &&
      not(can (find_term (fun t -> try fst(dest_const t) = "group_carrier"
                                   with Failure _ -> false)) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A` (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `p:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `q = ring_0 (a:A ring)` SUBST1_TAC THENL
     [UNDISCH_TAC
       `ring_sub a (ring_pow a (ring_matrix_trace a ((r:H->A^2^2) h)) 2)
          (ring_mul a (ring_of_num a 4) (ring_matrix_det a (r h))) =
        ring_0 a` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MATRIX_DISCRIMINANT_AFFINE_2] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_POW; RING_SUB; RING_MUL;
                   RING_OF_NUM; RING_MATRIX_DET; RING_MATRIX_TRACE_IN_CARRIER;
                   INTEGRAL_DOMAIN_POW_EQ_0];
      ALL_TAC] THEN
    UNDISCH_TAC `(p:A) IN ring_carrier a` THEN
    UNDISCH_TAC `ring_matrix a (x:A^2^2)` THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    REPEAT DISCH_TAC THEN MAT2_ENTRIES_RING_RULE_TAC [`x:A^2^2`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:H` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:H) IN u` ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:H` o check (fun th ->
        is_forall(concl th) && can (find_term (fun t -> try fst(dest_const t) =
          "ring_matrix_trace" with Failure _ -> false)) (concl th) &&
        not(can (find_term (fun t -> try fst(dest_const t) =
          "ring_matrix_add" with Failure _ -> false)) (concl th)) &&
        not(can (find_term (fun t -> try fst(dest_const t) =
          "ring_pow" with Failure _ -> false)) (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(ring_of_num a 2 = ring_0 (a:A ring))` THEN
      CONV_TAC RING_RULE;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:H` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> try fst(dest_const t) =
        "ring_pow" with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONV_TAC RING_RULE; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `c = ring_1 (a:A ring)` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `ring_matrix_trace a ((r:H->A^2^2) s) =
                   ring_add a (ring_1 a) (ring_1 a)` THEN
      ASM_REWRITE_TAC[] THEN MAT2_EXPAND_TAC THEN
      UNDISCH_TAC `~(ring_of_num a 2 = ring_0 (a:A ring))` THEN
      UNDISCH_TAC `(c:A) IN ring_carrier a` THEN
      UNDISCH_TAC `integral_domain(a:A ring)` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_mul a (ring_of_num a 2) (ring_sub a c (ring_1 a)) =
                    ring_0 (a:A ring)` MP_TAC THENL
       [UNDISCH_TAC
         `ring_add a c c = ring_add a (ring_1 a) (ring_1 (a:A ring))` THEN
        UNDISCH_TAC `(c:A) IN ring_carrier a` THEN CONV_TAC RING_RULE;
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM; RING_SUB; RING_1;
                     RING_SUB_EQ_0]];
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_matrix_scalar; ring_matrix_1]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`h:H`; `s:H`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:H) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:H->bool) SUBSET group_carrier G` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `(r:H->A^2^2) h`; `x:A^2^2`]
    RING_MATRIX_COMMUTANT_NONSCALAR_2) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A` (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_mul a (ring_matrix_det a ((r:H->A^2^2) s))
      (ring_sub a (ring_pow a (ring_matrix_trace a (x:A^2^2)) 2)
        (ring_mul a (ring_of_num a 4) (ring_matrix_det a x))) = ring_0 a`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `s:H` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> try fst(dest_const t) =
        "ring_matrix_add" with Failure _ -> false)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) =
        "group_carrier" with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_matrix_mul a ((r:H->A^2^2) s) (r h) =
                 ring_matrix_mul a (r h) (r s)` THEN
    SUBGOAL_THEN `ring_matrix a ((r:H->A^2^2) s) /\ ring_matrix a (r h)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAT2_ENTRIES_RING_RULE_TAC [`(r:H->A^2^2) s`; `(r:H->A^2^2) h`];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit a (ring_matrix_det a ((r:H->A^2^2) s))` MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
        "group_homomorphism" with Failure _ -> false)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_UNIT; INTEGRAL_DOMAIN_MUL_EQ_0; RING_MATRIX_DET; RING_SUB;
               RING_POW; RING_MUL; RING_OF_NUM; RING_MATRIX_TRACE_IN_CARRIER]);;

let MATRIX_ACTION_INDEX_2_DIHEDRAL_FORM_2 = prove
 (`!(a:A ring) (G:H group) (r:H->A^2^2) u.
        field a /\ ~(ring_char a = 2) /\
        group_homomorphism (G,general_linear_group a) r /\
        absolutely_irreducible_group_module a G
          (free_module a {i | i < dimindex(:2)}) (matrix_action a r) /\
        u subgroup_of G /\
        {left_coset G g u | g | g IN group_carrier G} HAS_SIZE 2 /\
        ~(absolutely_irreducible_group_module a (subgroup_generated G u)
            (free_module a {i | i < dimindex(:2)}) (matrix_action a r))
        ==> ?x. ring_matrix a x /\
                ~(ring_sub a (ring_pow a (ring_matrix_trace a x) 2)
                    (ring_mul a (ring_of_num a 4) (ring_matrix_det a x)) =
                  ring_0 a) /\
                (!h. h IN u
                     ==> ring_matrix_mul a (r h) x =
                         ring_matrix_mul a x (r h)) /\
                (!s. s IN group_carrier G /\ ~(s IN u)
                     ==> ring_matrix_add a (ring_matrix_mul a (r s) x)
                           (ring_matrix_mul a x (r s)) =
                         ring_matrix_mul a
                           (ring_matrix_scalar a (ring_matrix_trace a x))
                           (r s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPEC `a:A ring` FIELD_RING_OF_NUM_2_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G ==> ring_matrix a ((r:H->A^2^2) g)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `u:H->bool`] SUBGROUP_INDEX_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `g0:H` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "par") ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o check (fun th ->
    concl th = `(u:H->bool) subgroup_of G`)) THEN
  SUBGOAL_THEN
   `group_homomorphism (subgroup_generated G u,general_linear_group a)
                       (r:H->A^2^2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED]; ALL_TAC] THEN
  UNDISCH_TAC
   `absolutely_irreducible_group_module a G
      (free_module a {i | i < dimindex(:2)})
      (matrix_action a (r:H->A^2^2))` THEN
  UNDISCH_TAC
   `~(absolutely_irreducible_group_module a (subgroup_generated G u)
       (free_module a {i | i < dimindex(:2)})
       (matrix_action a (r:H->A^2^2)))` THEN
  ASM_SIMP_TAC[ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_COMMUTANT;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN
  DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "commG")) THEN
  MP_TAC(ISPECL [`a:A ring`; `G:H group`; `r:H->A^2^2`]
    IRREDUCIBLE_MATRIX_ACTION_NO_LINE_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "nolineG") THEN
  SUBGOAL_THEN
   `!x:H. x IN group_carrier G
          ==> x IN u \/ group_mul G x (group_inv G g0) IN u`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:H` THEN DISCH_TAC THEN
    USE_THEN "par" (MP_TAC o SPECL [`x:H`; `group_inv G g0:H`]) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    SUBGOAL_THEN `~(group_inv G g0 IN (u:H->bool))` (fun th -> REWRITE_TAC[th])
    THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((g0:H) IN u)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `g0 = group_inv G (group_inv G g0:H)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV_INV]; ASM_SIMP_TAC[IN_SUBGROUP_INV]];
      CONV_TAC TAUT];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `irreducible_group_module a (subgroup_generated G u)
      (free_module a {i | i < dimindex(:2)}) (matrix_action a (r:H->A^2^2))`
  THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th))) THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      is_forall(dest_neg(concl th)))) THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A^2^2` (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ycomm")) ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`a:A ring`; `subgroup_generated G (u:H->bool)`; `r:H->A^2^2`]
      IRREDUCIBLE_MATRIX_ACTION_NO_LINE_2) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN(LABEL_TAC "nolineU") THEN
    SUBGOAL_THEN
     `!w c. ring_vector a w /\ ~(w = lambda i. ring_0 a) /\
            c IN ring_carrier a /\
            ring_matrix_vector_mul a (y:A^2^2) w =
            (lambda i. ring_mul a c (w$i))
            ==> F`
    (LABEL_TAC "noeig") THENL
     [MAP_EVERY X_GEN_TAC [`w:A^2`; `c:A`] THEN STRIP_TAC THEN
      USE_THEN "nolineU" (MP_TAC o SPEC `w:A^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `h:H` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `~(ring_matrix_vector_mul a ((r:H->A^2^2) h) w IN
                     ring_vector_line a w)` THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MATRIX_COMMUTING_EIGENVECTOR_NONSCALAR_2 THEN
      MAP_EVERY EXISTS_TAC [`y:A^2^2`; `c:A`] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
        CONV_TAC SYM_CONV THEN USE_THEN "ycomm" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_sub a (ring_pow a (ring_matrix_trace a (y:A^2^2)) 2)
          (ring_mul a (ring_of_num a 4) (ring_matrix_det a y)) = ring_0 a)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
        MP_TAC(ISPECL [`a:A ring`; `y:A^2^2`]
          RING_MATRIX_DISCRIMINANT_ZERO_EIGENVECTOR_2) THEN
        ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`w:A^2`; `c:A`] THEN STRIP_TAC THEN
      USE_THEN "noeig" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`w:A^2`; `c:A`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `y:A^2^2` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `h:H` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "ycomm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `s:H` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x y. x IN group_carrier G /\ y IN group_carrier G
            ==> (r:H->A^2^2) (group_mul G x y) = ring_matrix_mul a (r x) (r y)`
    (LABEL_TAC "rmul") THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
        check (fun th -> concl th =
          `group_homomorphism (G,general_linear_group a) (r:H->A^2^2)`)) THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(r:H->A^2^2) (group_inv G s) = ring_matrix_inv a (r s) /\
      ring_unit a (ring_matrix_det a (r s))`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
        check (fun th -> concl th =
          `group_homomorphism (G,general_linear_group a) (r:H->A^2^2)`)) THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; SUBSET; FORALL_IN_IMAGE;
                  IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix a ((r:H->A^2^2) s)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `z = ring_matrix_mul a ((r:H->A^2^2) s)
            (ring_matrix_mul a (y:A^2^2) (ring_matrix_inv a (r s)))` THEN
    SUBGOAL_THEN `ring_matrix a (z:A^2^2)` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!h. h IN u
          ==> ring_matrix_mul a ((r:H->A^2^2) h) z = ring_matrix_mul a z (r h)`
    ASSUME_TAC THENL
     [X_GEN_TAC `h:H` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:H) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `k = group_mul G (group_inv G s) (group_mul G h s:H)` THEN
      SUBGOAL_THEN `(k:H) IN u /\ k IN group_carrier G` STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "k" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
        USE_THEN "par" (fun th -> ASM_SIMP_TAC[th; GROUP_MUL; GROUP_INV]) THEN
        DISCH_TAC THEN UNDISCH_TAC `~((s:H) IN u)` THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `s = group_inv G (group_inv G s:H)` SUBST1_TAC THENL
         [ASM_SIMP_TAC[GROUP_INV_INV]; ASM_SIMP_TAC[IN_SUBGROUP_INV]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix a ((r:H->A^2^2) h) /\ ring_matrix a (r k)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_mul a ((r:H->A^2^2) h) (r s) =
        ring_matrix_mul a (r s) (r k)`
      ASSUME_TAC THENL
       [USE_THEN "rmul" (fun th ->
          REWRITE_TAC[GSYM(MATCH_MP th
                        (CONJ (ASSUME `(h:H) IN group_carrier G`)
                              (ASSUME `(s:H) IN group_carrier G`)));
                      GSYM(MATCH_MP th
                        (CONJ (ASSUME `(s:H) IN group_carrier G`)
                              (ASSUME `(k:H) IN group_carrier G`)))]) THEN
        AP_TERM_TAC THEN EXPAND_TAC "k" THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_mul a (ring_matrix_inv a ((r:H->A^2^2) s)) (r h) =
        ring_matrix_mul a (r k) (ring_matrix_inv a (r s))`
      ASSUME_TAC THENL
       [FIRST_ASSUM(fun th -> if concl th =
          `(r:H->A^2^2) (group_inv G s) = ring_matrix_inv a (r s)`
          then SUBST1_TAC(SYM th) else NO_TAC) THEN
        USE_THEN "rmul" (fun th ->
          REWRITE_TAC[GSYM(MATCH_MP th (CONJ
            (MP (ISPECL [`G:H group`; `s:H`] GROUP_INV)
                (ASSUME `(s:H) IN group_carrier G`))
            (ASSUME `(h:H) IN group_carrier G`)));
                      GSYM(MATCH_MP th (CONJ (ASSUME `(k:H) IN group_carrier G`)
            (MP (ISPECL [`G:H group`; `s:H`] GROUP_INV)
                (ASSUME `(s:H) IN group_carrier G`))))]) THEN
        AP_TERM_TAC THEN EXPAND_TAC "k" THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_RID];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_mul a (y:A^2^2) ((r:H->A^2^2) k) =
        ring_matrix_mul a (r k) y`
      ASSUME_TAC THENL
       [USE_THEN "ycomm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "z" THEN
      REWRITE_TAC[mat2_mul_assoc `a:A ring` `(r:H->A^2^2) h` `(r:H->A^2^2) s`
        `ring_matrix_mul a (y:A^2^2) (ring_matrix_inv a ((r:H->A^2^2) s))`] THEN
      REWRITE_TAC[ASSUME `ring_matrix_mul a ((r:H->A^2^2) h) (r s) =
                          ring_matrix_mul a (r s) (r k)`] THEN
      REWRITE_TAC[GSYM(mat2_mul_assoc `a:A ring`
        `(r:H->A^2^2) s` `(r:H->A^2^2) k`
        `ring_matrix_mul a (y:A^2^2)
           (ring_matrix_inv a ((r:H->A^2^2) s))`)] THEN
      REWRITE_TAC[mat2_mul_assoc `a:A ring` `(r:H->A^2^2) k` `y:A^2^2`
        `ring_matrix_inv a ((r:H->A^2^2) s)`] THEN
      REWRITE_TAC[GSYM(ASSUME `ring_matrix_mul a (y:A^2^2) ((r:H->A^2^2) k) =
                               ring_matrix_mul a (r k) y`)] THEN
      REWRITE_TAC[GSYM(mat2_mul_assoc `a:A ring` `y:A^2^2` `(r:H->A^2^2) k`
        `ring_matrix_inv a ((r:H->A^2^2) s)`)] THEN
      REWRITE_TAC[GSYM(ASSUME
        `ring_matrix_mul a (ring_matrix_inv a ((r:H->A^2^2) s)) (r h) =
         ring_matrix_mul a (r k) (ring_matrix_inv a (r s))`)] THEN
      REWRITE_TAC[mat2_mul_assoc `a:A ring` `y:A^2^2`
        `ring_matrix_inv a ((r:H->A^2^2) s)` `(r:H->A^2^2) h`] THEN
      REWRITE_TAC[mat2_mul_assoc `a:A ring` `(r:H->A^2^2) s`
        `ring_matrix_mul a (y:A^2^2) (ring_matrix_inv a ((r:H->A^2^2) s))`
        `(r:H->A^2^2) h`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:A ring`; `u:H->bool`; `r:H->A^2^2`; `y:A^2^2`; `z:A^2^2`]
      MATRIX_NO_LINE_COMMUTANT_AFFINE_2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ASSUME `(u:H->bool) SUBSET group_carrier G`) THEN
        MP_TAC(ASSUME
          `!g. g IN group_carrier G ==> ring_matrix a ((r:H->A^2^2) g)`) THEN
        SET_TAC[];
        X_GEN_TAC `h:H` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        USE_THEN "ycomm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `p:A`
        (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC))] THEN
    MP_TAC(ISPECL [`a:A ring`; `y:A^2^2`; `p:A`; `q:A`]
      RING_MATRIX_CONJUGATE_AFFINE_2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `z:A^2^2`
                            then SUBST1_TAC(SYM th) else NO_TAC) THEN
      FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `z:A^2^2`
                            then SUBST1_TAC(SYM th) else NO_TAC) THEN
      ASM_SIMP_TAC[RING_MATRIX_TRACE_CONJUGATE; RING_MATRIX_DET_CONJUGATE];
      DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC)] THENL
     [SUBGOAL_THEN `z:A^2^2 = y` ASSUME_TAC THENL
       [FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `z:A^2^2`
                              then SUBST1_TAC th else NO_TAC) THEN
        ASM_REWRITE_TAC[] THEN MAT2_ENTRIES_RING_RULE_TAC [`y:A^2^2`];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_mul a ((r:H->A^2^2) s) y = ring_matrix_mul a y (r s)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`a:A ring`; `(r:H->A^2^2) s`; `y:A^2^2`]
          RING_MATRIX_CONJUGATE_RMUL) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[ASSUME `ring_matrix_mul a ((r:H->A^2^2) s)
                             (ring_matrix_mul a (y:A^2^2)
                               (ring_matrix_inv a (r s))) =
                            z`;
                    ASSUME `z:A^2^2 = y`] THEN
        DISCH_THEN(ACCEPT_TAC o SYM);
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> aconv (concl th)
        `~(?c. c IN ring_carrier a /\
               (y:A^2^2) = ring_matrix_scalar a c)`)) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      USE_THEN "commG" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `g:H` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(g:H) IN u` THENL
       [USE_THEN "ycomm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `k = group_mul G g (group_inv G s:H)` THEN
      SUBGOAL_THEN `(k:H) IN u /\ k IN group_carrier G` STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "k" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
        USE_THEN "par" (fun th -> ASM_SIMP_TAC[th; GROUP_INV]) THEN
        DISCH_TAC THEN UNDISCH_TAC `~((s:H) IN u)` THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `s = group_inv G (group_inv G s:H)` SUBST1_TAC THENL
         [ASM_SIMP_TAC[GROUP_INV_INV]; ASM_SIMP_TAC[IN_SUBGROUP_INV]];
        ALL_TAC] THEN
      SUBGOAL_THEN `(r:H->A^2^2) g = ring_matrix_mul a (r k) (r s)`
      SUBST1_TAC THENL
       [USE_THEN "rmul" (fun th ->
          REWRITE_TAC[GSYM(MATCH_MP th
                        (CONJ (ASSUME `(k:H) IN group_carrier G`)
                              (ASSUME `(s:H) IN group_carrier G`)))]) THEN
        AP_TERM_TAC THEN EXPAND_TAC "k" THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_RID];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_mul a (y:A^2^2) ((r:H->A^2^2) k) =
        ring_matrix_mul a (r k) y`
      ASSUME_TAC THENL
       [USE_THEN "ycomm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_matrix a ((r:H->A^2^2) k)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[mat2_mul_assoc `a:A ring` `y:A^2^2` `(r:H->A^2^2) k`
                           `(r:H->A^2^2) s`] THEN
      REWRITE_TAC[ASSUME `ring_matrix_mul a (y:A^2^2) ((r:H->A^2^2) k) =
                          ring_matrix_mul a (r k) y`] THEN
      REWRITE_TAC[GSYM(mat2_mul_assoc `a:A ring` `(r:H->A^2^2) k` `y:A^2^2`
                                `(r:H->A^2^2) s`)] THEN
      REWRITE_TAC[GSYM(ASSUME `ring_matrix_mul a ((r:H->A^2^2) s) y =
                               ring_matrix_mul a y (r s)`)] THEN
      REWRITE_TAC[mat2_mul_assoc `a:A ring` `(r:H->A^2^2) k` `(r:H->A^2^2) s`
                           `y:A^2^2`];
      SUBGOAL_THEN
       `ring_matrix_mul a ((r:H->A^2^2) s) y = ring_matrix_mul a z (r s)`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`a:A ring`; `(r:H->A^2^2) s`; `y:A^2^2`]
          RING_MATRIX_CONJUGATE_RMUL) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[ASSUME `ring_matrix_mul a ((r:H->A^2^2) s)
                             (ring_matrix_mul a (y:A^2^2)
                               (ring_matrix_inv a (r s))) =
                            z`] THEN
        DISCH_THEN(ACCEPT_TAC o SYM);
        ALL_TAC] THEN
      FIRST_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `z:A^2^2`
                            then SUBST1_TAC th else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MAT2_ENTRIES_RING_RULE_TAC [`(r:H->A^2^2) s`; `y:A^2^2`]];
    MP_TAC(ISPECL [`a:A ring`; `G:H group`; `u:H->bool`;
                   `FST(free_module (a:A ring) {i:num | i < dimindex(:2)})`;
                   `SND(free_module (a:A ring) {i:num | i < dimindex(:2)})`;
                   `matrix_action (a:A ring) (r:H->A^2^2)`; `g0:H`]
      GROUP_MODULE_INDEX_2_DIMENSION_2) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG_LT;
                 MODULE_DIMENSION_FREE_MODULE; CARD_NUMSEG_LT; DIMINDEX_2] THEN
    MP_TAC(ISPECL [`a:A ring`; `G:H group`; `r:H->A^2^2`]
      (INST_TYPE [`:2`,`:N`]
        ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_COMMUTANT)) THEN
    ASM_REWRITE_TAC[DIMINDEX_2] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "commG" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num->A` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
    SUBGOAL_THEN
     `?v:A^2. ring_vector a v /\ ~(v = lambda i. ring_0 a) /\
              !y. y IN u
                  ==> ?c. c IN ring_carrier a /\
                          ring_matrix_vector_mul a ((r:H->A^2^2) y) v =
                          lambda i. ring_mul a c (v$i)`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `shift_vector(l:num->A):A^2` THEN
      ASM_SIMP_TAC[SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE] THEN CONJ_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC
         `~(l = group_id
                 (FST (free_module (a:A ring) {i | i < dimindex (:2)})))` THEN
        REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`a:A ring`; `l:num->A`]
          (INST_TYPE [`:2`,`:N`] UNSHIFT_VECTOR_SHIFT_VECTOR_FREE_MODULE)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[FREE_MODULE_OPERATIONS; unshift_vector] THEN
        REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
        X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `1 <= i + 1 /\ i + 1 <= dimindex(:2)`
        STRIP_ASSUME_TAC THENL
         [ASM_ARITH_TAC; ASM_SIMP_TAC[LAMBDA_BETA]];
        X_GEN_TAC `y:H` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `y:H` o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t ->
            try fst(dest_const t) = "matrix_action"
            with Failure _ -> false)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o AP_TERM `shift_vector:(num->A)->A^2` o
          check (fun th -> is_eq(concl th) && can (find_term (fun t ->
            try fst(dest_const t) = "matrix_action" with Failure _ -> false))
            (concl th))) THEN
        REWRITE_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
        DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[FREE_MODULE_OPERATIONS] THEN
        SIMP_TAC[CART_EQ; LAMBDA_BETA; SHIFT_VECTOR_COMPONENT] THEN
        REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM;
                     ARITH_RULE `1 <= i /\ i <= n ==> i - 1 < n`]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN group_carrier G /\ y IN group_carrier G
            ==> (r:H->A^2^2) (group_mul G x y) = ring_matrix_mul a (r x) (r y)`
    (LABEL_TAC "rmul") THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
        check (fun th -> concl th =
          `group_homomorphism (G,general_linear_group a) (r:H->A^2^2)`)) THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    ABBREV_TAC `v' = ring_matrix_vector_mul a ((r:H->A^2^2) g0) v` THEN
    SUBGOAL_THEN `ring_vector a (v':A^2)` ASSUME_TAC THENL
     [EXPAND_TAC "v'" THEN REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!h. h IN u
          ==> ?c. c IN ring_carrier a /\
                  ring_matrix_vector_mul a ((r:H->A^2^2) h) v' =
                  lambda i. ring_mul a c ((v':A^2)$i)`
    ASSUME_TAC THENL
   [X_GEN_TAC `h:H` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:H) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `k = group_mul G (group_inv G g0) (group_mul G h g0:H)` THEN
    SUBGOAL_THEN `(k:H) IN u /\ k IN group_carrier G` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
        USE_THEN "par" (fun th -> ASM_SIMP_TAC[th; GROUP_MUL; GROUP_INV]) THEN
      DISCH_TAC THEN UNDISCH_TAC `~((g0:H) IN u)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `g0 = group_inv G (group_inv G g0:H)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_INV]; ASM_SIMP_TAC[IN_SUBGROUP_INV]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:H` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `v:A^2`)) (concl th) &&
        not(can (find_term ((=) `v':A^2`)) (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `group_mul G h g0 = group_mul G g0 (k:H)` ASSUME_TAC THENL
       [EXPAND_TAC "k" THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID];
        ALL_TAC] THEN
    EXPAND_TAC "v'" THEN
    SUBGOAL_THEN `ring_matrix a ((r:H->A^2^2) h) /\ ring_matrix a (r g0) /\
                  ring_matrix a (r k)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC] THEN
    USE_THEN "rmul" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (CONJ (ASSUME `(h:H) IN group_carrier G`)
            (ASSUME `(g0:H) IN group_carrier G`)))]) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "rmul" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(g0:H) IN group_carrier G`)
            (ASSUME `(k:H) IN group_carrier G`))]) THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_VECTOR_MUL_LMUL];
    ALL_TAC] THEN
    SUBGOAL_THEN `~(group_inv G g0 IN (u:H->bool))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((g0:H) IN u)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `g0 = group_inv G (group_inv G g0:H)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV_INV]; ASM_SIMP_TAC[IN_SUBGROUP_INV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G /\ ~(g IN u)
          ==> group_mul G g (group_inv G g0) IN u /\ group_mul G g g0 IN u /\
              (r:H->A^2^2) g =
              ring_matrix_mul a (r(group_mul G g (group_inv G g0))) (r g0)`
    (LABEL_TAC "outside") THENL
     [X_GEN_TAC `g:H` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
       [USE_THEN "par" (fun th -> ASM_SIMP_TAC[th; GROUP_INV]);
        USE_THEN "par" (fun th -> ASM_SIMP_TAC[th; GROUP_INV]);
        ALL_TAC] THEN
      SUBGOAL_THEN `g = group_mul G (group_mul G g (group_inv G g0)) (g0:H)`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_RID];
        USE_THEN "rmul" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_mul a ((v:A^2)$1) ((v':A^2)$2) = ring_mul a (v$2) (v'$1))`
    ASSUME_TAC THENL
   [DISCH_TAC THEN
      MP_TAC(ISPECL [`a:A ring`; `v':A^2`; `v:A^2`] RING_VECTOR_2_CROSS_EQ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
          can (find_term ((=) `v':A^2`)) (concl th) &&
          not(can (find_term (fun t ->
            try fst(dest_const t) = "ring_matrix_vector_mul"
            with Failure _ -> false)) (concl th)))) THEN
        MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
          GEN_REWRITE_RULE I [RING_VECTOR_2] o check (fun th -> concl th = t)))
         [`ring_vector a (v:A^2)`; `ring_vector a (v':A^2)`] THEN
        ASM_SIMP_TAC[RING_MUL_SYM];
        DISCH_THEN(X_CHOOSE_THEN `la:A` STRIP_ASSUME_TAC)] THEN
    USE_THEN "nolineG" (MP_TAC o SPEC `v:A^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:H` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~(ring_matrix_vector_mul a ((r:H->A^2^2) g) v IN
                   ring_vector_line a v)` THEN
    REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
    ASM_CASES_TAC `(g:H) IN u` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `g:H` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `v:A^2`)) (concl th) &&
        not(can (find_term ((=) `v':A^2`)) (concl th)) &&
        not(can (find_term (fun t ->
          try fst(dest_const t) = "matrix_action"
          with Failure _ -> false)) (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "outside" (MP_TAC o SPEC `g:H`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G g (group_inv G g0):H` o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `v:A^2`)) (concl th) &&
          not(can (find_term ((=) `v':A^2`)) (concl th)) &&
          not(can (find_term (fun t ->
            try fst(dest_const t) = "matrix_action"
            with Failure _ -> false)) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul a la c:A` THEN
    SUBGOAL_THEN
     `ring_matrix a ((r:H->A^2^2) (group_mul G g (group_inv G g0))) /\
      ring_matrix a (r g0)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_matrix"
                                 with Failure _ -> false)) (concl th) &&
        not(can (find_term (fun t ->
          try fst(dest_const t) = "ring_matrix_mul"
          with Failure _ -> false)) (concl th)))) THEN
      ASM_SMT_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:A ring`;
                   `(r:H->A^2^2) (group_mul G g (group_inv G g0))`;
                   `(r:H->A^2^2) g0`; `v:A^2`]
      RING_MATRIX_VECTOR_MUL_ASSOC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      concl th = `ring_matrix_vector_mul a ((r:H->A^2^2) g0) v = v'`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `v':A^2`)) THEN
    MP_TAC(ISPECL [`a:A ring`;
                   `(r:H->A^2^2) (group_mul G g (group_inv G g0))`;
                   `la:A`; `v:A^2`] RING_MATRIX_VECTOR_MUL_LMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `la IN ring_carrier r /\ c IN ring_carrier r /\ (x:A) IN ring_carrier r
      ==> ring_mul r la (ring_mul r c x) = ring_mul r (ring_mul r la c) x`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
    MP_TAC(ISPECL [`a:A ring`; `v:A^2`; `v':A^2`]
      RING_MATRIX_PROJECTION_EXISTS_2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:A^2^2` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_sub a (ring_pow a (ring_1 a) 2)
          (ring_mul a (ring_of_num a 4) (ring_0 a)) = ring_1 (a:A ring)`
      SUBST1_TAC THENL [CONV_TAC RING_RULE; ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `h:H` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:H) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_matrix a ((r:H->A^2^2) h)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(h:H) IN u`) o SPEC `h:H` o
        check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `v:A^2`)) (concl th) &&
        not(can (find_term ((=) `v':A^2`)) (concl th)) &&
        not(can (find_term (fun t ->
          try fst(dest_const t) = "matrix_action"
          with Failure _ -> false)) (concl th)))) THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(h:H) IN u`) o SPEC `h:H` o
        check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `v':A^2`)) (concl th) &&
        not(can (find_term (fun t ->
          try fst(dest_const t) = "group_carrier"
          with Failure _ -> false)) (concl th)))) THEN
      DISCH_THEN(X_CHOOSE_THEN `c':A` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC RING_MATRIX_EQ_ON_INDEPENDENT_2 THEN
      MAP_EVERY EXISTS_TAC [`a:A ring`; `v:A^2`; `v':A^2`] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_VECTOR_MUL_ASSOC] THEN
      ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_LMUL; RING_MATRIX_VECTOR_MUL_0] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      ALL_TAC] THEN
    X_GEN_TAC `s:H` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix a ((r:H->A^2^2) s)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "outside" (MP_TAC o SPEC `s:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `?c1. c1 IN ring_carrier a /\
           ring_matrix_vector_mul a ((r:H->A^2^2) s) v =
           lambda i. ring_mul a c1 ((v':A^2)$i)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MP (ASSUME
        `group_mul G s (group_inv G g0) IN (u:H->bool)`) o
        SPEC `group_mul G s (group_inv G g0):H` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `v':A^2`)) (concl th) &&
        not(can (find_term (fun t ->
          try fst(dest_const t) = "group_carrier"
          with Failure _ -> false)) (concl th)))) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c1:A` THEN
      MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
          lhs(concl th) = `(r:H->A^2^2) s` then SUBST1_TAC th else NO_TAC) THEN
      MP_TAC(ISPECL [`a:A ring`;
                     `(r:H->A^2^2) (group_mul G s (group_inv G g0))`;
                     `(r:H->A^2^2) g0`; `v:A^2`]
        RING_MATRIX_VECTOR_MUL_ASSOC) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?c2. c2 IN ring_carrier a /\
           ring_matrix_vector_mul a ((r:H->A^2^2) s) v' =
           lambda i. ring_mul a c2 ((v:A^2)$i)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MP (ASSUME `group_mul G s g0 IN (u:H->bool)`) o
        SPEC `group_mul G s g0:H` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `v:A^2`)) (concl th) &&
        not(can (find_term ((=) `v':A^2`)) (concl th)) &&
        not(can (find_term (fun t ->
          try fst(dest_const t) = "matrix_action"
          with Failure _ -> false)) (concl th)))) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c2:A` THEN
      MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "rmul" (fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `(s:H) IN group_carrier G`)
              (ASSUME `(g0:H) IN group_carrier G`))]) THEN
      MP_TAC(ISPECL [`a:A ring`; `(r:H->A^2^2) s`; `(r:H->A^2^2) g0`; `v:A^2`]
        RING_MATRIX_VECTOR_MUL_ASSOC) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        CONJ_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `(r:H->A^2^2) s`)) THEN
    REMOVE_THEN "outside" (K ALL_TAC) THEN REMOVE_THEN "rmul" (K ALL_TAC) THEN
    REMOVE_THEN "par" (K ALL_TAC) THEN
    MATCH_MP_TAC RING_MATRIX_EQ_ON_INDEPENDENT_2 THEN
    MAP_EVERY EXISTS_TAC [`a:A ring`; `v:A^2`; `v':A^2`] THEN
    SUBGOAL_THEN `ring_matrix a (ring_matrix_scalar a (ring_1 a):A^2^2)`
    ASSUME_TAC THENL [REWRITE_TAC[RING_MATRIX_SCALAR_EQ; RING_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_MUL] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ADD; RING_MATRIX_MUL;
                 RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_SCALAR_EQ; RING_1;
                 RING_VECTOR_MATRIX_VECTOR_MUL;
                 RING_MATRIX_VECTOR_MUL_SCALAR] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_LMUL; RING_MATRIX_VECTOR_MUL_0] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL_LID;
                 RING_MUL]]);;

let MATRIX_ACTION_INDEX_2_NOT_ABSOLUTELY_IRREDUCIBLE_2 = prove
 (`!(a:A ring) (G:H group) (r:H->A^2^2) u.
        field a /\ ~(ring_char a = 2) /\
        group_homomorphism (G,general_linear_group a) r /\
        absolutely_irreducible_group_module a G
          (free_module a {i | i < dimindex(:2)}) (matrix_action a r) /\
        u subgroup_of G /\
        {left_coset G g u | g | g IN group_carrier G} HAS_SIZE 2 /\
        ~(absolutely_irreducible_group_module a (subgroup_generated G u)
            (free_module a {i | i < dimindex(:2)}) (matrix_action a r))
        ==> (!s. s IN group_carrier G /\ ~(s IN u)
                 ==> ring_matrix_trace a (r s) = ring_0 a) /\
            (!s. s IN group_carrier G /\
                 ring_matrix_trace a (r s) = ring_add a (ring_1 a) (ring_1 a) /\
                 ring_matrix_det a (r s) = ring_1 a
                 ==> s IN u /\ r s = ring_matrix_1 a) /\
            (!h s. h IN u /\ s IN group_carrier G /\
                   ~(?c. c IN ring_carrier a /\ r h = ring_matrix_scalar a c) /\
                   ring_matrix_mul a (r s) (r h) = ring_matrix_mul a (r h) (r s)
                   ==> s IN u) /\
            (!h. h IN u /\
                 ring_sub a (ring_pow a (ring_matrix_trace a (r h)) 2)
                   (ring_mul a (ring_of_num a 4) (ring_matrix_det a (r h))) =
                 ring_0 a
                 ==> ?c. c IN ring_carrier a /\ r h = ring_matrix_scalar a c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `G:H group`; `r:H->A^2^2`; `u:H->bool`]
    MATRIX_ACTION_INDEX_2_DIHEDRAL_FORM_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A^2^2` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MATRIX_ACTION_DIHEDRAL_FORM_CONSEQUENCES_2 THEN
  EXISTS_TAC `x:A^2^2` THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]);;

let NOT_ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_TRACE_ZERO_COSET = prove
 (`!(a:R ring) (G:H group) (r:H->R^N^N) u s.
        ~(ring_1 a = ring_0 a) /\
        group_homomorphism(G,general_linear_group a) r /\
        u subgroup_of G /\ s IN group_carrier G /\
        (!h. h IN u ==> ring_matrix_trace a (r(group_mul G s h)) = ring_0 a)
        ==> ~(absolutely_irreducible_group_module a (subgroup_generated G u)
                (free_module a {i | i < dimindex(:N)}) (matrix_action a r))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (r:H->R^N^N) g IN group_carrier(general_linear_group a)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
        "group_homomorphism" with Failure _ -> false)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `subgroup_generated G (u:H->bool)`;
                 `r:H->R^N^N`; `(r:H->R^N^N) s`]
    GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_TRACE_FORM) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      X_GEN_TAC `g:H` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:H) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:H` o check (fun th ->
        can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_trace"
          with Failure _ -> false)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]) THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul a ((r:H->R^N^N) s) (ring_matrix_inv a (r s)) =
    ring_matrix_1 a`
  MP_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MUL_RINV THEN
    ASM_MESON_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `1` o C AP_THM `1` o
    AP_TERM `(\m:R^N^N. \i j. m$i$j)`) THEN
  REWRITE_TAC[] THEN
  SIMP_TAC[RING_MATRIX_MUL_COMPONENT; RING_MATRIX_1_COMPONENT; LE_REFL;
           DIMINDEX_GE_1] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; IN_NUMSEG; RING_MATRIX_INV_COMPONENT] THEN
  ASM_SIMP_TAC[RING_SUM_0] THEN
  MP_TAC(ISPECL [`a:R ring`; `(r:H->R^N^N) s`] RING_MATRIX_INV) THEN
  REWRITE_TAC[ring_matrix] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sum a (1..dimindex(:N))
     (\k. ring_mul a (((r:H->R^N^N) s)$1$k)
                     ((ring_matrix_inv a (r s))$k$1)) = ring_0 a`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LE_REFL; DIMINDEX_GE_1] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[LE_REFL; DIMINDEX_GE_1];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Subgroups acting ordinarily or supersingularly (the local conditions at   *)
(* p). Let r be absolutely irreducible on G but not on the subgroup u of     *)
(* index two, over a field with p elements. If r(g) - 1 maps everything into *)
(* a fixed line for every g in a subgroup t, then tr r(g) = 1 + det r(g), so *)
(* by the consequences above the determinant is injective on r(t) and |r(t)| *)
(* <= p - 1; if moreover the determinants on t are all the nonzero elements  *)
(* and t is not inside u, every determinant is 1 or -1 and p <= 3            *)
(* (MATRIX_ACTION_INDEX_2_ORDINARY_2). If the commutators of t lie in a set  *)
(* acting with p-power orders, they act unipotently, hence trivially, so     *)
(* r(t) is abelian; were t not inside u, r would be scalar on t meet u, so   *)
(* |r(t)| <= 2(p - 1) and p^2 - 1 could not divide |r(t)|                    *)
(* (MATRIX_ACTION_INDEX_2_SUPERSINGULAR_2).                                  *)
(* ------------------------------------------------------------------------- *)

let MATRIX_ACTION_INDEX_2_ORDINARY_2 = prove
 (`!(a:A ring) (G:H group) (r:H->A^2^2) u t (w:A^2) p.
        field a /\ ~(ring_char a = 2) /\ ring_carrier a HAS_SIZE p /\
        group_homomorphism (G,general_linear_group a) r /\
        absolutely_irreducible_group_module a G
          (free_module a {i | i < dimindex(:2)}) (matrix_action a r) /\
        u subgroup_of G /\
        {left_coset G g u | g | g IN group_carrier G} HAS_SIZE 2 /\
        ~(absolutely_irreducible_group_module a (subgroup_generated G u)
            (free_module a {i | i < dimindex(:2)}) (matrix_action a r)) /\
        t subgroup_of G /\ ring_vector a w /\
        (!g x. g IN t /\ ring_vector a x
               ==> (lambda j. ring_sub a ((ring_matrix_vector_mul a (r g) x)$j)
                                         (x$j)):A^2 IN ring_vector_line a w) /\
        (!x. x IN ring_carrier a /\ ~(x = ring_0 a)
             ==> ?g. g IN t /\ ring_matrix_det a (r g) = x)
        ==> CARD(IMAGE r t) <= p - 1 /\ (~(t SUBSET u) ==> p <= 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `G:H group`; `r:H->A^2^2`; `u:H->bool`]
    MATRIX_ACTION_INDEX_2_NOT_ABSOLUTELY_IRREDUCIBLE_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "P1")
   (CONJUNCTS_THEN2 (LABEL_TAC "P2") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`G:H group`; `u:H->bool`] SUBGROUP_INDEX_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "par") (K ALL_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(t:H->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix a ((r:H->A^2^2) g) /\
            ring_unit a (ring_matrix_det a (r g))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> concl th =
        `group_homomorphism (G,general_linear_group a) (r:H->A^2^2)`)) THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN t
        ==> ring_matrix_trace a ((r:H->A^2^2) g) =
            ring_add a (ring_1 a) (ring_matrix_det a (r g))`
  (LABEL_TAC "trdet") THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MATRIX_LINE_DEFECT_TRACE_2 THEN
    EXISTS_TAC `w:A^2` THEN
    SUBGOAL_THEN `(g:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> (r:H->A^2^2) (group_mul G x y) = ring_matrix_mul a (r x) (r y)`
  (LABEL_TAC "rmul") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> concl th =
        `group_homomorphism (G,general_linear_group a) (r:H->A^2^2)`)) THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g h. g IN t /\ h IN t /\
          ring_matrix_det a ((r:H->A^2^2) g) = ring_matrix_det a (r h)
          ==> r g = r h`
  (LABEL_TAC "inj") THENL
   [MAP_EVERY X_GEN_TAC [`g:H`; `h:H`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:H) IN group_carrier G /\ h IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G g (group_inv G h:H) IN t /\
      group_mul G g (group_inv G h:H) IN group_carrier G /\
      g = group_mul G (group_mul G g (group_inv G h)) h`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV];
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
        GROUP_TAC];
      ALL_TAC] THEN
    ABBREV_TAC `q = group_mul G g (group_inv G h:H)` THEN
    SUBGOAL_THEN `(r:H->A^2^2) g = ring_matrix_mul a (r q) (r h)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> if concl th = `g = group_mul G q (h:H)`
                            then GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]
                            else NO_TAC) THEN
      USE_THEN "rmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det a ((r:H->A^2^2) q) = ring_1 a`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`a:A ring`; `(r:H->A^2^2) q`; `(r:H->A^2^2) h`]
        RING_MATRIX_DET_MUL) THEN
      ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(fun th -> if concl th =
          `(r:H->A^2^2) g = ring_matrix_mul a (r q) (r h)`
        then REWRITE_TAC[SYM th] else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`a:A ring`; `ring_matrix_det a ((r:H->A^2^2) h)`]
        RING_MUL_RINV) THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(MP (ISPECL [`a:A ring`; `ring_matrix_det a ((r:H->A^2^2) h)`]
                  RING_INV)
                (ISPECL [`a:A ring`; `(r:H->A^2^2) h`] RING_MATRIX_DET)) THEN
      MP_TAC(ISPECL [`a:A ring`; `(r:H->A^2^2) q`] RING_MATRIX_DET) THEN
      MP_TAC(ISPECL [`a:A ring`; `(r:H->A^2^2) h`] RING_MATRIX_DET) THEN
      SPEC_TAC(`ring_inv a (ring_matrix_det a ((r:H->A^2^2) h))`,`f:A`) THEN
      SPEC_TAC(`ring_matrix_det a ((r:H->A^2^2) h)`,`d:A`) THEN
      SPEC_TAC(`ring_matrix_det a ((r:H->A^2^2) q)`,`e:A`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      ALL_TAC] THEN
    USE_THEN "P2" (MP_TAC o SPEC `q:H`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "trdet" (fun th -> ASM_SIMP_TAC[th]);
      STRIP_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier a DELETE ring_0 (a:A ring)) /\
    CARD(ring_carrier a DELETE ring_0 (a:A ring)) = p - 1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_carrier (a:A ring) HAS_SIZE p` THEN
    SIMP_TAC[HAS_SIZE; FINITE_DELETE; CARD_DELETE; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN t
        ==> ring_matrix_det a ((r:H->A^2^2) g) IN
            ring_carrier a DELETE ring_0 a`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_DELETE] THEN ASM_SMT_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_matrix_det (a:A ring):A^2^2->A`;
                   `IMAGE (r:H->A^2^2) t`] CARD_IMAGE_INJ) THEN
    MP_TAC(ISPECL [`ring_matrix_det (a:A ring):A^2^2->A`;
                   `IMAGE (r:H->A^2^2) t`] FINITE_IMAGE_INJ_EQ) THEN
    SUBGOAL_THEN
     `!x y. x IN IMAGE (r:H->A^2^2) t /\ y IN IMAGE r t /\
            ring_matrix_det a x = ring_matrix_det a y ==> x = y`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `g:H` THEN DISCH_TAC THEN X_GEN_TAC `gg:H` THEN
      REPEAT DISCH_TAC THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (ring_matrix_det a) (IMAGE (r:H->A^2^2) t) SUBSET
      ring_carrier a DELETE ring_0 a`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE(IMAGE (ring_matrix_det a) (IMAGE (r:H->A^2^2) t))`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      fst(dest_const(rator(lhs(concl th)))) = "CARD")) THEN
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN t /\ ~(g IN u)
        ==> ring_matrix_det a ((r:H->A^2^2) g) = ring_neg a (ring_1 a)`
  (LABEL_TAC "out") THENL
   [X_GEN_TAC `g:H` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    USE_THEN "trdet" (fun th -> MP_TAC(MP (SPEC `g:H` th)
      (ASSUME `(g:H) IN t`))) THEN
    USE_THEN "P1" (fun th -> MP_TAC(MP (SPEC `g:H` th)
      (CONJ (ASSUME `(g:H) IN group_carrier G`) (ASSUME `~((g:H) IN u)`)))) THEN
    MP_TAC(ISPECL [`a:A ring`; `(r:H->A^2^2) g`] RING_MATRIX_DET) THEN
    MP_TAC(ISPECL [`a:A ring`; `(r:H->A^2^2) g`]
      RING_MATRIX_TRACE_IN_CARRIER) THEN
    SPEC_TAC(`ring_matrix_det a ((r:H->A^2^2) g)`,`d:A`) THEN
    SPEC_TAC(`ring_matrix_trace a ((r:H->A^2^2) g)`,`x:A`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:H` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(s0:H) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN t
        ==> ring_matrix_det a ((r:H->A^2^2) g) = ring_1 a \/
            ring_matrix_det a (r g) = ring_neg a (ring_1 a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(g:H) IN u` THENL
     [DISJ1_TAC; DISJ2_TAC THEN USE_THEN "out" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `(g:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G g s0 IN (t:H->bool) /\ ~(group_mul G g s0 IN u)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
      USE_THEN "par" (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "out" (fun th -> MP_TAC(MP (SPEC `group_mul G g s0:H` th)
      (CONJ (ASSUME `group_mul G g s0 IN (t:H->bool)`)
            (ASSUME `~(group_mul G g s0 IN (u:H->bool))`)))) THEN
    USE_THEN "out" (fun th -> MP_TAC(MP (SPEC `s0:H` th)
      (CONJ (ASSUME `(s0:H) IN t`) (ASSUME `~((s0:H) IN u)`)))) THEN
    USE_THEN "rmul" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(g:H) IN group_carrier G`)
            (ASSUME `(s0:H) IN group_carrier G`))]) THEN
    SUBGOAL_THEN
     `ring_matrix_det a (ring_matrix_mul a ((r:H->A^2^2) g) (r s0)) =
      ring_mul a (ring_matrix_det a (r g)) (ring_matrix_det a (r s0))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_DET_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`a:A ring`; `(r:H->A^2^2) g`] RING_MATRIX_DET) THEN
    SPEC_TAC(`ring_matrix_det a ((r:H->A^2^2) g)`,`d:A`) THEN
    SPEC_TAC(`ring_matrix_det a ((r:H->A^2^2) s0)`,`e:A`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT GEN_TAC THEN
    DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `(d:A) IN ring_carrier a` THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier a DELETE ring_0 a SUBSET
    {ring_1 a, ring_neg a (ring_1 (a:A ring))}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_DELETE; IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
                             is_exists(rand(snd(dest_forall(concl th))))
      then MP_TAC(MP (SPEC `x:A` th)
             (CONJ (ASSUME `(x:A) IN ring_carrier a`)
                   (ASSUME `~(x = ring_0 (a:A ring))`)))
      else NO_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `g:H` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o SYM))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_carrier a DELETE ring_0 (a:A ring)`;
                 `{ring_1 a, ring_neg a (ring_1 (a:A ring))}`] CARD_SUBSET) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; NOT_IN_EMPTY] THEN
  COND_CASES_TAC THEN ARITH_TAC);;

let MATRIX_ACTION_INDEX_2_SUPERSINGULAR_2 = prove
 (`!(a:A ring) (G:H group) (r:H->A^2^2) u t (W:H->bool) p.
        field a /\ ~(ring_char a = 2) /\ prime(ring_char a) /\
        ring_carrier a HAS_SIZE p /\
        group_homomorphism (G,general_linear_group a) r /\
        absolutely_irreducible_group_module a G
          (free_module a {i | i < dimindex(:2)}) (matrix_action a r) /\
        u subgroup_of G /\
        {left_coset G g u | g | g IN group_carrier G} HAS_SIZE 2 /\
        ~(absolutely_irreducible_group_module a (subgroup_generated G u)
            (free_module a {i | i < dimindex(:2)}) (matrix_action a r)) /\
        t subgroup_of G /\
        (!g h. g IN t /\ h IN t
               ==> group_mul G (group_mul G (group_mul G g h) (group_inv G g))
                               (group_inv G h) IN W) /\
        (!g. g IN W
             ==> ?n. group_pow (general_linear_group a) (r g)
                               (ring_char a EXP n) = ring_matrix_1 a) /\
        (p EXP 2 - 1) divides CARD(IMAGE r t)
        ==> t SUBSET u`,
  let lemma = prove
   (`!G x y:B.
        x IN group_carrier G /\ y IN group_carrier G
        ==> (group_mul G (group_mul G (group_mul G x y) (group_inv G x))
                       (group_inv G y) = group_id G <=>
             group_mul G x y = group_mul G y x)`,
    GROUP_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `G:H group`; `r:H->A^2^2`; `u:H->bool`]
    MATRIX_ACTION_INDEX_2_NOT_ABSOLUTELY_IRREDUCIBLE_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "P2")
   (CONJUNCTS_THEN2 (LABEL_TAC "P3") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`G:H group`; `u:H->bool`] SUBGROUP_INDEX_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "par") (K ALL_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(t:H->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (r:H->A^2^2) g IN group_carrier(general_linear_group a) /\
            ring_matrix a (r g) /\ ring_unit a (ring_matrix_det a (r g))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> concl th =
        `group_homomorphism (G,general_linear_group a) (r:H->A^2^2)`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> (r:H->A^2^2) (group_mul G x y) = ring_matrix_mul a (r x) (r y)`
  (LABEL_TAC "rmul") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> concl th =
        `group_homomorphism (G,general_linear_group a) (r:H->A^2^2)`)) THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `s0:H` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(s0:H) IN u` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(s0:H) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g h. g IN t /\ h IN t
          ==> ring_matrix_mul a ((r:H->A^2^2) g) (r h) =
              ring_matrix_mul a (r h) (r g)`
  (LABEL_TAC "comm") THENL
   [MAP_EVERY X_GEN_TAC [`g:H`; `h:H`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:H) IN group_carrier G /\ h IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `c = group_mul G (group_mul G (group_mul G g h) (group_inv G g))
                      (group_inv G h:H)` THEN
    SUBGOAL_THEN `(c:H) IN W /\ c IN group_carrier G` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
                             can (find_term ((=) `W:H->bool`)) (concl th) &&
                             not(can (find_term ((=) `t:H->bool`)) (concl th))
      then MP_TAC(MP (SPEC `c:H` th) (ASSUME `(c:H) IN W`)) else NO_TAC) THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    MP_TAC(ISPECL [`a:A ring`; `(r:H->A^2^2) c`; `n:num`]
      GENERAL_LINEAR_GROUP_2_POW_CHAR_TRACE_DET) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    USE_THEN "P2" (MP_TAC o SPEC `c:H`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    UNDISCH_TAC `(r:H->A^2^2) c = ring_matrix_1 a` THEN EXPAND_TAC "c" THEN
    FIRST_ASSUM(fun th ->
      let h1 = MATCH_MP GROUP_HOMOMORPHISM_MUL th
      and h2 = MATCH_MP GROUP_HOMOMORPHISM_INV th in
      ASM_SIMP_TAC[h1; h2; GROUP_MUL; GROUP_INV]) THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[lemma];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier G /\ (r:H->A^2^2) h = ring_matrix_scalar a (ring_0 a)
        ==> F`
  (LABEL_TAC "nz") THENL
   [X_GEN_TAC `h:H` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit a (ring_matrix_det a ((r:H->A^2^2) h))` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; RING_0; DIMINDEX_2; RING_POW_ZERO;
                 ARITH_EQ; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN t /\ h IN u
        ==> ?c. c IN ring_carrier a DELETE ring_0 a /\
                (r:H->A^2^2) h = ring_matrix_scalar a c`
  (LABEL_TAC "scal") THENL
   [X_GEN_TAC `h:H` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?c. c IN ring_carrier a /\ (r:H->A^2^2) h = ring_matrix_scalar a c`
    MP_TAC THENL
     [GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
      UNDISCH_TAC `~((s0:H) IN u)` THEN REWRITE_TAC[] THEN
      USE_THEN "P3" MATCH_MP_TAC THEN EXISTS_TAC `h:H` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_DELETE] THEN DISCH_TAC THEN
    USE_THEN "nz" MATCH_MP_TAC THEN EXISTS_TAC `h:H` THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (r:H->A^2^2) t SUBSET
    IMAGE (ring_matrix_scalar a) (ring_carrier a DELETE ring_0 a) UNION
    IMAGE (\c. ring_matrix_mul a (ring_matrix_scalar a c) (r s0))
          (ring_carrier a DELETE ring_0 a)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNION; IN_IMAGE] THEN
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(g:H) IN u` THENL
     [DISJ1_TAC THEN
      USE_THEN "scal" (fun th -> MP_TAC(MP (SPEC `g:H` th)
        (CONJ (ASSUME `(g:H) IN t`) (ASSUME `(g:H) IN u`)))) THEN
      MESON_TAC[];
      DISJ2_TAC] THEN
    SUBGOAL_THEN `(g:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G g (group_inv G s0) IN (t:H->bool) /\
      group_mul G g (group_inv G s0) IN u /\
      g = group_mul G (group_mul G g (group_inv G s0)) s0`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV];
        USE_THEN "par" (fun th -> ASM_SIMP_TAC[th; GROUP_INV]) THEN
        DISCH_TAC THEN UNDISCH_TAC `~((s0:H) IN u)` THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `s0 = group_inv G (group_inv G s0:H)` SUBST1_TAC THENL
         [ASM_SIMP_TAC[GROUP_INV_INV]; ASM_SIMP_TAC[IN_SUBGROUP_INV]];
        GROUP_TAC];
      ALL_TAC] THEN
    USE_THEN "scal" (fun th -> MP_TAC(MP
      (SPEC `group_mul G g (group_inv G s0):H` th)
      (CONJ (ASSUME `group_mul G g (group_inv G s0) IN (t:H->bool)`)
            (ASSUME `group_mul G g (group_inv G s0) IN (u:H->bool)`)))) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> if concl th =
        `g = group_mul G (group_mul G g (group_inv G s0)) (s0:H)`
      then GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] else NO_TAC) THEN
    USE_THEN "rmul" (fun th -> W(fun (asl,w) ->
      MP_TAC(PART_MATCH (lhand o rand) th (lhand w)))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier a DELETE ring_0 (a:A ring)) /\
    CARD(ring_carrier a DELETE ring_0 (a:A ring)) = p - 1 /\ 2 <= p`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_carrier (a:A ring) HAS_SIZE p` THEN
    SIMP_TAC[HAS_SIZE; FINITE_DELETE; CARD_DELETE; RING_0] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`{ring_0 a, ring_1 (a:A ring)}`; `ring_carrier (a:A ring)`]
      CARD_SUBSET) THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1] THEN
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING;
             NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[GSYM FIELD_NONTRIVIAL] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (r:H->A^2^2) t) /\ CARD(IMAGE r t) <= 2 * (p - 1)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[FINITE_SUBSET; CARD_SUBSET; LE_TRANS]
     `!s t:B->bool n. s SUBSET t /\ FINITE t /\ CARD t <= n
                      ==> FINITE s /\ CARD s <= n`) THEN
    FIRST_ASSUM(fun th ->
      if (try fst(dest_const(rator(rator(concl th)))) = "SUBSET" &&
              can (find_term ((=) `s0:H`)) (concl th)
          with Failure _ -> false)
      then EXISTS_TAC(rand(concl th)) THEN REWRITE_TAC[th] else NO_TAC) THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `CARD(IMAGE (ring_matrix_scalar a) (ring_carrier a DELETE ring_0 a):
           A^2^2->bool) +
      CARD(IMAGE (\c. ring_matrix_mul a (ring_matrix_scalar a c)
                                       ((r:H->A^2^2) s0))
                 (ring_carrier a DELETE ring_0 a))` THEN
    ASM_SIMP_TAC[CARD_UNION_LE; FINITE_IMAGE] THEN
    MATCH_MP_TAC(ARITH_RULE
     `a <= p - 1 /\ b <= p - 1 ==> a + b <= 2 * (p - 1)`) THEN
    FIRST_X_ASSUM(fun th -> if concl th =
       `CARD(ring_carrier a DELETE ring_0 (a:A ring)) = p - 1`
       then SUBST1_TAC(SYM th) else NO_TAC) THEN
    CONJ_TAC THEN MATCH_MP_TAC CARD_IMAGE_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(IMAGE (r:H->A^2^2) t) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; IMAGE_EQ_EMPTY] THEN
    ASM_SMT_TAC[IN_SUBGROUP_ID; NOT_IN_EMPTY];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE o check (fun th ->
    try fst(dest_const(rator(rator(concl th)))) = "num_divides"
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[EXP_2] THEN
  SUBGOAL_THEN `2 * p <= p * p` MP_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
  UNDISCH_TAC `CARD(IMAGE (r:H->A^2^2) t) <= 2 * (p - 1)` THEN
  UNDISCH_TAC `2 <= p` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The index-two theorem                                                     *)
(* (GALOIS_REP_RESTRICT_INDEX_2_ABSOLUTELY_IRREDUCIBLE). Suppose that r is   *)
(* not absolutely irreducible on a subgroup u of index two of G = Gal(k/Q).  *)
(* It is absolutely irreducible on G, being odd                              *)
(* (GALOIS_REP_ODD_IRREDUCIBLE_IMP_ABSOLUTELY_IRREDUCIBLE), so elements      *)
(* acting unipotently lie in u. Hence u contains the subgroup fixing the     *)
(* finite set of the finite level of r, so u is open, and it contains every  *)
(* inertia group: away from p by the unipotence on inertia there, and at p   *)
(* by the section above, using the hypothesis for p = 3 and                  *)
(* ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_IMAGE_CARD_2 in the ordinary case    *)
(* with p = 3. So u is all of G, which is impossible.                        *)
(* GALOIS_REP_RESTRICT_INDEX_2_ABSOLUTELY_IRREDUCIBLE_COND takes the         *)
(* unipotence on inertia away from p and the ordinary case from              *)
(* galrepcond.ml's galois_rep_unipotent_on_inertia_at and                    *)
(* galois_rep_ordinary_at (through RING_MATRIX_CHARPOLY_EQ_2 and             *)
(* RING_MATRIX_TRACE_DET_UNIPOTENT_2). Absolute irreducibility on every      *)
(* subgroup of index two does not depend on the field                        *)
(* (GALOIS_REP_INDEX_2_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE_EQ, there in one   *)
(* direction).                                                               *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_RESTRICT_INDEX_2_ABSOLUTELY_IRREDUCIBLE = prove
 (`!(k:A ring) (a:R ring) (r:(A->A)->R^2^2) p.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\ ring_carrier a HAS_SIZE p /\
        residual_galois_rep (subfield_generated k {},k) I a r /\
        galois_rep_irreducible (subfield_generated k {},k) I a r /\
        galois_rep_odd (subfield_generated k {},k) I a r /\
        (!q v m g.
             prime q /\ ~(q = p) /\ valuation_lies_over k (v,m) q /\
             g IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m)
             ==> ring_matrix_add a (ring_matrix_mul a (r g) (r g))
                   (ring_matrix_1 a) =
                 ring_matrix_add a (r g) (r g)) /\
        (!v m x.
             valuation_lies_over k (v,m) p /\
             x IN ring_carrier a /\ ~(x = ring_0 a)
             ==> ?g. g IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                            (subring_generated k v) m) /\
                     ring_matrix_det a (r g) = x) /\
        ((!v m. valuation_lies_over k (v,m) p
                ==> ?w. ring_vector a w /\
                        !g x. g IN group_carrier
                                    (inertia_group
                                      (subfield_generated k {},k) I
                                      (subring_generated k v) m) /\
                              ring_vector a x
                              ==> (lambda j. ring_sub a
                                     ((ring_matrix_vector_mul a (r g) x)$j)
                                     (x$j)):R^2 IN ring_vector_line a w) \/
         (!v m. valuation_lies_over k (v,m) p
                ==> (?W. (!g h.
                            g IN group_carrier
                                  (inertia_group
                                    (subfield_generated k {},k) I
                                    (subring_generated k v) m) /\
                            h IN group_carrier
                                  (inertia_group
                                    (subfield_generated k {},k) I
                                    (subring_generated k v) m)
                            ==> group_mul
                                 (galois_group
                                   (subfield_generated k {},k) I)
                                 (group_mul
                                   (galois_group
                                     (subfield_generated k {},k) I)
                                   (group_mul
                                     (galois_group
                                       (subfield_generated k {},k) I)
                                     g h)
                                   (group_inv
                                     (galois_group
                                       (subfield_generated k {},k) I)
                                     g))
                                 (group_inv
                                   (galois_group
                                     (subfield_generated k {},k) I)
                                   h) IN W) /\
                         (!g. g IN W
                              ==> ?n. group_pow (general_linear_group a) (r g)
                                        (p EXP n) =
                                      ring_matrix_1 a)) /\
                    (p EXP 2 - 1) divides
                    CARD(IMAGE r (group_carrier
                                   (inertia_group
                                     (subfield_generated k {},k) I
                                     (subring_generated k v) m))))) /\
        (p = 3 /\
         (!q v m g.
              prime q /\ ~(q = p) /\ valuation_lies_over k (v,m) q /\
              g IN group_carrier
                    (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)
              ==> r g = ring_matrix_1 a) /\
         (!v m. valuation_lies_over k (v,m) p
                ==> CARD(IMAGE r (group_carrier
                                   (inertia_group
                                     (subfield_generated k {},k) I
                                     (subring_generated k v) m))) <= 2)
         ==> CARD(IMAGE r (group_carrier
                            (galois_group
                              (subfield_generated k {},k) I))) <= 2)
        ==> !u. u subgroup_of
                galois_group(subfield_generated k {},k) I /\
                {left_coset (galois_group(subfield_generated k {},k) I)
                   g u |
                 g | g IN group_carrier
                           (galois_group(subfield_generated k {},k) I)}
                HAS_SIZE 2
                ==> absolutely_irreducible_group_module a
                      (subgroup_generated
                        (galois_group(subfield_generated k {},k) I) u)
                      (free_module a {i | i < dimindex(:2)})
                      (matrix_action a r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(LABEL_TAC "hloc" o check (is_disj o concl)) THEN
  FIRST_X_ASSUM(LABEL_TAC "h3" o check (fun th -> is_imp(concl th) &&
    can (find_term ((=) `3`)) (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "hq" o check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_add"
                             with Failure _ -> false)) (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "hcyc" o check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_det"
                             with Failure _ -> false)) (concl th))) THEN
  X_GEN_TAC `u:(A->A)->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "residual_galois_rep" with Failure _ -> false)) THEN
  SUBGOAL_THEN `ring_char (a:R ring) = p` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_CARD_PRIME_CHAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `absolutely_irreducible_group_module a
      (galois_group(subfield_generated k {},k) I)
      (free_module a {i | i < dimindex(:2)})
      (matrix_action a (r:(A->A)->R^2^2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:R ring`; `r:(A->A)->R^2^2`]
      GALOIS_REP_ODD_IRREDUCIBLE_IMP_ABSOLUTELY_IRREDUCIBLE) THEN
    ASM_REWRITE_TAC[galois_rep_absolutely_irreducible];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:R ring`;
                 `galois_group(subfield_generated k {},k) (I:A->A)`;
                 `r:(A->A)->R^2^2`; `u:(A->A)->bool`]
    MATRIX_ACTION_INDEX_2_NOT_ABSOLUTELY_IRREDUCIBLE_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "P2") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`galois_group(subfield_generated k {},k) (I:A->A)`;
                 `u:(A->A)->bool`] SUBGROUP_INDEX_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `g0:A->A` STRIP_ASSUME_TAC)
   (K ALL_TAC)) THEN
  SUBGOAL_THEN
   `u = group_carrier(galois_group(subfield_generated k {},k)
                                   (I:A->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QBAR_OPEN_SUBGROUP_INERTIA_EQ THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[galois_extension; ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0; RING_CHAR_SUBFIELD_GENERATED];
      ASM_SIMP_TAC[OPEN_IN_KRULL_TOPOLOGY_SUBGROUP] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [galois_rep_finite_level] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                             "galois_rep_finite_level"
                         with Failure _ -> false)) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `f:A->A` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(r:(A->A)->R^2^2) f = ring_matrix_1 a` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "P2" (MP_TAC o SPEC `f:A->A`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_MATRIX_TRACE_1_2; RING_MATRIX_DET_1];
        SIMP_TAC[]];
      SUBGOAL_THEN
       `!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
            ==> ring_matrix a ((r:(A->A)->R^2^2) g) /\
                ring_unit a (ring_matrix_det a (r g))`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
          check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                               "group_homomorphism"
                           with Failure _ -> false)) THEN
        SIMP_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) q` ASSUME_TAC THENL
       [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_carrier(inertia_group(subfield_generated k {},k) (I:A->A)
                       (subring_generated k v) m) subgroup_of
        galois_group(subfield_generated k {},k) I`
      ASSUME_TAC THENL
       [REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_CASES_TAC `q:num = p` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC; ALL_TAC] THENL
       [ALL_TAC;
        REWRITE_TAC[SUBSET] THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `(g:A->A) IN
          group_carrier(galois_group(subfield_generated k {},k) I)`
        ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        USE_THEN "P2" (MP_TAC o SPEC `g:A->A`) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC RING_MATRIX_UNIPOTENT_TRACE_DET_2 THEN
          ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
          USE_THEN "hq" MATCH_MP_TAC THEN
          MAP_EVERY EXISTS_TAC [`q:num`; `v:A->bool`; `m:A->bool`] THEN
          ASM_REWRITE_TAC[];
          SIMP_TAC[]]] THEN
      SUBGOAL_THEN
       `!v m. group_carrier(inertia_group(subfield_generated k {},k)
                             (I:A->A) (subring_generated k v) m) SUBSET
              group_carrier(galois_group(subfield_generated k {},k) I)`
      (LABEL_TAC "isub") THENL
       [REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!q v m g.
            prime q /\ ~(q = p) /\ valuation_lies_over k (v,m) q /\
            g IN group_carrier
                  (inertia_group(subfield_generated k {},k) I
                    (subring_generated k v) m)
            ==> (r:(A->A)->R^2^2) g = ring_matrix_1 a`
      (LABEL_TAC "hq1") THENL
       [MAP_EVERY X_GEN_TAC
         [`q':num`; `v':A->bool`; `m':A->bool`; `g:A->A`] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN
         `(g:A->A) IN
          group_carrier(galois_group(subfield_generated k {},k) I)`
        ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        USE_THEN "P2" (MP_TAC o SPEC `g:A->A`) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC RING_MATRIX_UNIPOTENT_TRACE_DET_2 THEN
          ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
          USE_THEN "hq" MATCH_MP_TAC THEN
          MAP_EVERY EXISTS_TAC [`q':num`; `v':A->bool`; `m':A->bool`] THEN
          ASM_REWRITE_TAC[];
          SIMP_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `FINITE(IMAGE (r:(A->A)->R^2^2)
                (group_carrier
                  (galois_group(subfield_generated k {},k) I)))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `group_carrier(general_linear_group a:(R^2^2)group)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_GENERAL_LINEAR_GROUP THEN ASM_SMT_TAC[HAS_SIZE];
          FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
            check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                                 "group_homomorphism"
                             with Failure _ -> false)) THEN
          SIMP_TAC[]];
        ALL_TAC] THEN
      USE_THEN "hloc" DISJ_CASES_TAC THENL
       [ALL_TAC;
        FIRST_ASSUM(fun th -> if is_forall(concl th) &&
             can (find_term (fun t -> try fst(dest_const t) = "num_divides"
                                      with Failure _ -> false)) (concl th)
           then MP_TAC(MP (SPECL [`v:A->bool`; `m:A->bool`] th)
                  (ASSUME `valuation_lies_over (k:A ring) (v,m) p`))
           else NO_TAC) THEN
        DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `W:(A->A)->bool`
          STRIP_ASSUME_TAC) ASSUME_TAC) THEN
        MP_TAC(ISPECL
         [`a:R ring`;
          `galois_group(subfield_generated k {},k) (I:A->A)`;
          `r:(A->A)->R^2^2`; `u:(A->A)->bool`;
          `group_carrier(inertia_group(subfield_generated k {},k)
                           (I:A->A) (subring_generated k v) m)`;
          `W:(A->A)->bool`; `p:num`] MATRIX_ACTION_INDEX_2_SUPERSINGULAR_2) THEN
        ASM_REWRITE_TAC[]] THEN
      SUBGOAL_THEN
       `!v' m'.
            valuation_lies_over k (v',m') p
            ==> CARD(IMAGE (r:(A->A)->R^2^2)
                       (group_carrier
                         (inertia_group(subfield_generated k {},k) I
                           (subring_generated k v') m'))) <= p - 1 /\
                (~(group_carrier
                    (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v') m') SUBSET u)
                 ==> p <= 3)`
      (LABEL_TAC "ordv") THENL
       [MAP_EVERY X_GEN_TAC [`v':A->bool`; `m':A->bool`] THEN DISCH_TAC THEN
        FIRST_ASSUM(fun th -> if is_forall(concl th) &&
             can (find_term (fun t -> try fst(dest_const t) = "ring_vector_line"
                                      with Failure _ -> false)) (concl th)
           then MP_TAC(MP (SPECL [`v':A->bool`; `m':A->bool`] th)
                  (ASSUME `valuation_lies_over (k:A ring) (v',m') p`))
           else NO_TAC) THEN
        DISCH_THEN(X_CHOOSE_THEN `w:R^2` STRIP_ASSUME_TAC) THEN
        MP_TAC(ISPECL
         [`a:R ring`;
          `galois_group(subfield_generated k {},k) (I:A->A)`;
          `r:(A->A)->R^2^2`; `u:(A->A)->bool`;
          `group_carrier(inertia_group(subfield_generated k {},k)
                           (I:A->A) (subring_generated k v') m')`;
          `w:R^2`; `p:num`] MATRIX_ACTION_INDEX_2_ORDINARY_2) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
        X_GEN_TAC `x:R` THEN STRIP_TAC THEN USE_THEN "hcyc" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "ordv" (fun th -> MP_TAC(MP (SPECL [`v:A->bool`; `m:A->bool`] th)
        (ASSUME `valuation_lies_over (k:A ring) (v,m) p`))) THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      ASM_CASES_TAC
       `group_carrier(inertia_group(subfield_generated k {},k) (I:A->A)
                       (subring_generated k v) m) SUBSET u` THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `p = 3` SUBST_ALL_TAC THENL
       [MP_TAC(MATCH_MP PRIME_GE_2 (ASSUME `prime p`)) THEN
        UNDISCH_TAC `~(p = 2)` THEN UNDISCH_TAC `p <= 3` THEN ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`a:R ring`;
                     `galois_group(subfield_generated k {},k) (I:A->A)`;
                     `r:(A->A)->R^2^2`]
        ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_IMAGE_CARD_2) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "h3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`v':A->bool`; `m':A->bool`] THEN DISCH_TAC THEN
      USE_THEN "ordv" (fun th ->
        MP_TAC(MP (SPECL [`v':A->bool`; `m':A->bool`] th)
          (ASSUME `valuation_lies_over (k:A ring) (v',m') 3`))) THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN ARITH_TAC];
    UNDISCH_TAC `~((g0:A->A) IN u)` THEN ASM_REWRITE_TAC[]]);;

let GALOIS_REP_RESTRICT_INDEX_2_ABSOLUTELY_IRREDUCIBLE_COND = prove
 (`!(k:A ring) (a:R ring) (r:(A->A)->R^2^2) p.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\ ring_carrier a HAS_SIZE p /\
        residual_galois_rep (subfield_generated k {},k) I a r /\
        galois_rep_irreducible (subfield_generated k {},k) I a r /\
        galois_rep_odd (subfield_generated k {},k) I a r /\
        (!q. prime q /\ ~(q = p)
             ==> galois_rep_unipotent_on_inertia_at
                   (subfield_generated k {},k) I a r q) /\
        (!v m x.
             valuation_lies_over k (v,m) p /\
             x IN ring_carrier a /\ ~(x = ring_0 a)
             ==> ?g. g IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                            (subring_generated k v) m) /\
                     ring_matrix_det a (r g) = x) /\
        (galois_rep_ordinary_at (subfield_generated k {},k) I a r p \/
         (!v m. valuation_lies_over k (v,m) p
                ==> (?W. (!g h.
                            g IN group_carrier
                                  (inertia_group
                                    (subfield_generated k {},k) I
                                    (subring_generated k v) m) /\
                            h IN group_carrier
                                  (inertia_group
                                    (subfield_generated k {},k) I
                                    (subring_generated k v) m)
                            ==> group_mul
                                 (galois_group
                                   (subfield_generated k {},k) I)
                                 (group_mul
                                   (galois_group
                                     (subfield_generated k {},k) I)
                                   (group_mul
                                     (galois_group
                                       (subfield_generated k {},k) I)
                                     g h)
                                   (group_inv
                                     (galois_group
                                       (subfield_generated k {},k) I)
                                     g))
                                 (group_inv
                                   (galois_group
                                     (subfield_generated k {},k) I)
                                   h) IN W) /\
                         (!g. g IN W
                              ==> ?n. group_pow (general_linear_group a) (r g)
                                        (p EXP n) =
                                      ring_matrix_1 a)) /\
                    (p EXP 2 - 1) divides
                    CARD(IMAGE r (group_carrier
                                   (inertia_group
                                     (subfield_generated k {},k) I
                                     (subring_generated k v) m))))) /\
        (p = 3 /\
         (!q v m g.
              prime q /\ ~(q = p) /\ valuation_lies_over k (v,m) q /\
              g IN group_carrier
                    (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)
              ==> r g = ring_matrix_1 a) /\
         (!v m. valuation_lies_over k (v,m) p
                ==> CARD(IMAGE r (group_carrier
                                   (inertia_group
                                     (subfield_generated k {},k) I
                                     (subring_generated k v) m))) <= 2)
         ==> CARD(IMAGE r (group_carrier
                            (galois_group
                              (subfield_generated k {},k) I))) <= 2)
        ==> !u. u subgroup_of
                galois_group(subfield_generated k {},k) I /\
                {left_coset (galois_group(subfield_generated k {},k) I)
                   g u |
                 g | g IN group_carrier
                           (galois_group(subfield_generated k {},k) I)}
                HAS_SIZE 2
                ==> absolutely_irreducible_group_module a
                      (subgroup_generated
                        (galois_group(subfield_generated k {},k) I) u)
                      (free_module a {i | i < dimindex(:2)})
                      (matrix_action a r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MATCH_MP_TAC GALOIS_REP_RESTRICT_INDEX_2_ABSOLUTELY_IRREDUCIBLE THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "residual_galois_rep" with Failure _ -> false)) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> ring_matrix a ((r:(A->A)->R^2^2) g)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "group_homomorphism" with Failure _ -> false)) THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `g:A->A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix a ((r:(A->A)->R^2^2) g)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC
       `(g:A->A) IN group_carrier
          (inertia_group(subfield_generated k {},k) I
            (subring_generated k v) m)` THEN
      REWRITE_TAC[inertia_group] THEN
      MP_TAC(ISPECL
       [`galois_group(subfield_generated k {},k) (I:A->A)`]
       GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
      SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_MATRIX_TRACE_DET_UNIPOTENT_2 THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) =
                                   "galois_rep_unipotent_on_inertia_at"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[galois_rep_unipotent_on_inertia_at] THEN
    DISCH_THEN(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `g:A->A`]) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_CHARPOLY_EQ_2; RING_MATRIX_1;
                 RING_MATRIX_TRACE_1_2; RING_MATRIX_DET_1];
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [DISJ1_TAC; DISJ2_TAC THEN ASM_REWRITE_TAC[]] THEN
    MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`] o
      GEN_REWRITE_RULE I [galois_rep_ordinary_at] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "galois_rep_ordinary_at"
                       with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:R^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(lambda i. (P:R^2^2)$i$1):R^2` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_vector] THEN SIMP_TAC[LAMBDA_BETA] THEN
    UNDISCH_TAC `ring_matrix a (P:R^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    MESON_TAC[LE_REFL; ARITH_RULE `1 <= 2`]]);;

let GALOIS_REP_INDEX_2_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE_EQ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (b:S ring) (f:R->S)
    (r:(B->B)->R^N^N).
        field a /\ field b /\ ring_homomorphism(a,b) f /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r
        ==> ((!u. u subgroup_of galois_group(k,l) h /\
                  {left_coset (galois_group(k,l) h) g u | g |
                   g IN group_carrier(galois_group(k,l) h)} HAS_SIZE 2
                  ==> absolutely_irreducible_group_module a
                        (subgroup_generated (galois_group(k,l) h) u)
                        (free_module a {i | i < dimindex(:N)})
                        (matrix_action a r)) <=>
             (!u. u subgroup_of galois_group(k,l) h /\
                  {left_coset (galois_group(k,l) h) g u | g |
                   g IN group_carrier(galois_group(k,l) h)} HAS_SIZE 2
                  ==> absolutely_irreducible_group_module b
                        (subgroup_generated (galois_group(k,l) h) u)
                        (free_module b {i | i < dimindex(:N)})
                        (matrix_action b (\g. ring_matrix_map f (r g)))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(!u:(B->B)->bool. P u ==> (Q u <=> R u))
    ==> ((!u. P u ==> Q u) <=> (!u. P u ==> R u))`) THEN
  X_GEN_TAC `u:(B->B)->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_BASE_CHANGE_EQ THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED]);;
