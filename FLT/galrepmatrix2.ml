(* ========================================================================= *)
(* Rank-2 matrix actions: commutants, lines and projections.                 *)
(* FLT/galrepindex2.ml loads this file. FLT/galreptwist.ml needs these       *)
(* lemmas and the MAT2 tactics without galrepindex2's closure (complexconj,  *)
(* qbarminkowski, galrepcond and Multivariate).                              *)
(*                                                                           *)
(* Sections, in the order of FLT/galrepindex2.ml: the converse of            *)
(* SUBGROUP_INDEX_2 for subgroups of index two (SUBGROUP_INDEX_2_COSET);     *)
(* small facts about rings, vectors and matrices; 2 x 2 matrices entry by    *)
(* entry, with the MAT2 tactics, projections                                 *)
(* (RING_MATRIX_PROJECTION_EXISTS_2), eigenvectors and the commutant of a    *)
(* nonscalar matrix (RING_MATRIX_COMMUTANT_NONSCALAR_2), and determinants    *)
(* from traces (GENERAL_LINEAR_GROUP_2_DET_EQ_OF_TRACE_EQ_CONJ, with its     *)
(* Galois form GALOIS_REP_DET_EQ_OF_TRACE_EQ_FROBENIUS_CONJ); and matrix     *)
(* criteria for irreducibility on a^2 (Schur's lemma,                        *)
(* ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_COMMUTANT in any dimension), the     *)
(* commutants of r(u) when no line is stable                                 *)
(* (MATRIX_NO_LINE_COMMUTANT_AFFINE_2), and absolute irreducibility under    *)
(* base change (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_BASE_CHANGE).           *)
(*                                                                           *)
(* Uses: FLT/galrep.ml and Library/dickson.ml, loaded in that order.         *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 19 theorems of this file are kept.  *)

needs "FLT/galrep.ml";;
needs "Library/dickson.ml";;

(* ------------------------------------------------------------------------- *)
(* Subgroups of index two. A subgroup u of G with an element s of G outside  *)
(* it such that s^-1 x lies in u for every x of G outside u has exactly two  *)
(* left cosets (SUBGROUP_INDEX_2_COSET, the converse of SUBGROUP_INDEX_2 of  *)
(* FLT/galrepindex2.ml).                                                     *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_INDEX_2_COSET = prove
 (`!G (u:A->bool) s.
        u subgroup_of G /\ s IN group_carrier G /\ ~(s IN u) /\
        (!x. x IN group_carrier G /\ ~(x IN u)
             ==> group_mul G (group_inv G s) x IN u)
        ==> {left_coset G g u | g | g IN group_carrier G} HAS_SIZE 2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `{left_coset G g u | g | g IN group_carrier G} =
    {u, left_coset G s (u:A->bool)}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `c:A->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `g:A` (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC)) THEN
      ASM_CASES_TAC `(g:A) IN u` THENL
       [DISJ1_TAC THEN ASM_SIMP_TAC[LEFT_COSET_EQ_SUBGROUP];
        DISJ2_TAC THEN ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `g:A`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_INV o
          CONJ (ASSUME `(u:A->bool) subgroup_of G`)) THEN
        ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV]];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
       [EXISTS_TAC `group_id G:A` THEN CONV_TAC(RAND_CONV SYM_CONV) THEN
        ASM_SIMP_TAC[GROUP_ID; LEFT_COSET_EQ_SUBGROUP; IN_SUBGROUP_ID];
        EXISTS_TAC `s:A` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u = left_coset G s (u:A->bool))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((s:A) IN u)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM SUBST1_TAC THEN ASM_SIMP_TAC[IN_LEFT_COSET_SELF];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HAS_SIZE; CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY;
               IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Small facts about rings, vectors and matrices: 2 is nonzero in a field of *)
(* characteristic other than 2 (FIELD_RING_OF_NUM_2_NONZERO), traces lie in  *)
(* the ring (RING_MATRIX_TRACE_IN_CARRIER), a nonzero vector cancels from    *)
(* scalar multiples over an integral domain (RING_VECTOR_LMUL_CANCEL), and   *)
(* the conjugate x y x^-1 times x is x y (RING_MATRIX_CONJUGATE_RMUL).       *)
(* ------------------------------------------------------------------------- *)

let FIELD_RING_OF_NUM_2_NONZERO = prove
 (`!a:A ring. field a /\ ~(ring_char a = 2) ==> ~(ring_of_num a 2 = ring_0 a)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_OF_NUM_EQ_0]) THEN
  MP_TAC(ISPEC `a:A ring` INTEGRAL_DOMAIN_CHAR) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  ASM_CASES_TAC `ring_char(a:A ring) = 0` THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
  UNDISCH_TAC `~(ring_char(a:A ring) = 2)` THEN ARITH_TAC);;

let RING_VECTOR_LMUL_CANCEL = prove
 (`!(a:A ring) c d (v:A^N).
        integral_domain a /\ ring_vector a v /\ ~(v = lambda i. ring_0 a) /\
        c IN ring_carrier a /\ d IN ring_carrier a /\
        (lambda i. ring_mul a c (v$i)):A^N = (lambda i. ring_mul a d (v$i))
        ==> c = d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_vector] THEN STRIP_TAC THEN
  UNDISCH_TAC `~(v:A^N = lambda i. ring_0 a)` THEN
  REWRITE_TAC[CART_EQ] THEN SIMP_TAC[LAMBDA_BETA] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC
   `(lambda i. ring_mul a c ((v:A^N)$i)):A^N =
    (lambda i. ring_mul a d (v$i))` THEN
  REWRITE_TAC[CART_EQ] THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN
  MP_TAC(ISPECL [`a:A ring`; `(v:A^N)$i`; `c:A`; `d:A`]
    INTEGRAL_DOMAIN_MUL_RCANCEL) THEN ASM_SIMP_TAC[]);;

let RING_MATRIX_CONJUGATE_RMUL = prove
 (`!(a:A ring) (x:A^N^N) (y:A^N^N).
        ring_matrix a x /\ ring_unit a (ring_matrix_det a x) /\
        ring_matrix a y
        ==> ring_matrix_mul a
              (ring_matrix_mul a x (ring_matrix_mul a y (ring_matrix_inv a x)))
              x =
            ring_matrix_mul a x y`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_INV;
               RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* 2 x 2 matrices, entry by entry. MAT2_EXPAND_TAC writes 2 x 2 matrices and *)
(* their sums, products, scalars, traces and determinants in ring_mat2 form, *)
(* and MAT2_RING_RULE_TAC and MAT2_ENTRIES_RING_RULE_TAC finish the          *)
(* resulting goals with RING_RULE (MAT2_CARRIER_TAC proves the carrier       *)
(* conditions). A matrix is determined by its values on two independent      *)
(* vectors (RING_MATRIX_EQ_ON_INDEPENDENT_2), and there is a projection of   *)
(* trace 1 and determinant 0 with any given independent image and kernel     *)
(* vectors (RING_MATRIX_PROJECTION_EXISTS_2). In characteristic other than 2 *)
(* a matrix of discriminant tr(x)^2 - 4 det(x) equal to 0 has an eigenvector *)
(* (RING_MATRIX_DISCRIMINANT_ZERO_EIGENVECTOR_2). A matrix commuting with a  *)
(* nonscalar x maps each eigenvector of x into its line and is p + q x       *)
(* (RING_MATRIX_COMMUTING_EIGENVECTOR_NONSCALAR_2,                           *)
(* RING_MATRIX_COMMUTANT_NONSCALAR_2); and if p + q y has the trace and      *)
(* determinant of y, of nonzero discriminant, then p + q y is y or tr(y) - y *)
(* (RING_MATRIX_CONJUGATE_AFFINE_2). For two homomorphisms r1, r2 from a     *)
(* group G into GL_2 of a field of characteristic other than 2, equal traces *)
(* on a set X give equal determinants on G when every s in G has under r1    *)
(* and under r2 the value of some conjugate g t g^-1 with t in X             *)
(* (GENERAL_LINEAR_GROUP_2_DET_EQ_OF_TRACE_EQ_CONJ, from 2 det(x) = tr(x)^2  *)
(* - tr(x^2)), and its Galois form with X the Frobenius elements at primes   *)
(* outside S (GALOIS_REP_DET_EQ_OF_TRACE_EQ_FROBENIUS_CONJ).                 *)
(* ------------------------------------------------------------------------- *)

let mat2_carrier_mem th =
  let c = concl th in
  try let l,r = dest_binary "IN" c in
      is_var l && (try fst(dest_const(rator r)) = "ring_carrier"
                   with Failure _ -> false)
  with Failure _ -> false;;

let mat2_entry_eq th =
  let c = concl th in
  is_eq c && not(is_var(rhs c)) &&
  not(can (find_term (fun t -> is_const t &&
        let n = fst(dest_const t) in
        mem n ["$"; "ring_matrix_vector_mul"; "ring_matrix_mul"] ||
        (String.length n >= 6 && String.sub n 0 6 = "group_"))) c);;

let MAT2_RING_RULE_TAC =
  REPEAT(FIRST_X_ASSUM(MP_TAC o check mat2_entry_eq)) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check mat2_carrier_mem)) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;;

let mat2_entry_carrier_mem th =
  let c = concl th in
  try let l,r = dest_binary "IN" c in
      (is_var l ||
       (try fst(dest_const(rator(rator l))) = "$" with Failure _ -> false)) &&
      (try fst(dest_const(rator r)) = "ring_carrier" with Failure _ -> false)
  with Failure _ -> false;;

let MAT2_CARRIER_TAC =
  REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC;
                MATCH_ACCEPT_TAC RING_0; MATCH_ACCEPT_TAC RING_1;
                MATCH_ACCEPT_TAC RING_OF_NUM;
                MATCH_ACCEPT_TAC RING_MATRIX_TRACE_IN_CARRIER;
                MATCH_ACCEPT_TAC RING_MATRIX_DET;
                MATCH_MP_TAC RING_ADD THEN CONJ_TAC;
                MATCH_MP_TAC RING_SUB THEN CONJ_TAC;
                MATCH_MP_TAC RING_MUL THEN CONJ_TAC;
                MATCH_MP_TAC RING_NEG; MATCH_MP_TAC RING_POW]);;

let MAT2_EXPAND_TAC =
  let scalar_mat2 = prove
   (`!r c:A.
        ring_matrix_scalar r c:A^2^2 = ring_mat2 c (ring_0 r) (ring_0 r) c`,
    REPEAT GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; RING_MAT2_COMPONENT; DIMINDEX_2;
             ARITH])
  and add_mat2 = prove
   (`!r a b c d a' b' c' d':A.
        ring_matrix_add r (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
        ring_mat2 (ring_add r a a') (ring_add r b b') (ring_add r c c')
                  (ring_add r d d')`,
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MAT2_COMPONENT; DIMINDEX_2;
             ARITH]) in
  let tac th =
    REPEAT(W(fun (asl,w) ->
      let t = find_term (can (PART_MATCH (lhand o rand) th)) w in
      MP_TAC(PART_MATCH (lhand o rand) th t) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN MAT2_CARRIER_TAC THEN NO_TAC;
                      DISCH_THEN SUBST1_TAC])) in
  let step = REWRITE_TAC[RING_MATRIX_1_MAT2; scalar_mat2; add_mat2;
                         RING_MAT2_COMPONENT] THEN
             tac RING_MATRIX_TRACE_MAT2 THEN tac RING_MATRIX_DET_MAT2 THEN
             tac RING_MATRIX_MUL_MAT2 in
  REPEAT(CHANGED_TAC step) THEN REWRITE_TAC[RING_MAT2_EQ];;

let MAT2_ENTRIES_RING_RULE_TAC ms =
  MAP_EVERY (fun m -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        try let f,args = strip_comb(concl th) in
            fst(dest_const f) = "ring_matrix" && last args = m
        with Failure _ -> false))) ms THEN
  MAP_EVERY (fun m -> SUBST1_TAC(ISPEC m RING_MAT2_EXPAND)) ms THEN
  MAT2_EXPAND_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check mat2_entry_carrier_mem)) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;;

let RING_MATRIX_EQ_ON_INDEPENDENT_2 = prove
 (`!(a:A ring) (m:A^2^2) (n:A^2^2) (v:A^2) (w:A^2).
        field a /\ ring_matrix a m /\ ring_matrix a n /\
        ring_vector a v /\ ring_vector a w /\
        ~(ring_mul a (v$1) (w$2) = ring_mul a (v$2) (w$1)) /\
        ring_matrix_vector_mul a m v = ring_matrix_vector_mul a n v /\
        ring_matrix_vector_mul a m w = ring_matrix_vector_mul a n w
        ==> m = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th -> concl th = t)))
   [`ring_matrix a (m:A^2^2)`; `ring_matrix a (n:A^2^2)`] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [RING_VECTOR_2] o check (fun th -> concl th = t)))
   [`ring_vector a (v:A^2)`; `ring_vector a (w:A^2)`] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_vector_mul"
                             with Failure _ -> false)) (concl th)))) THEN
  REWRITE_TAC[RING_VECTOR_2_EQ] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_2] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ONCE_REWRITE_TAC[CART_EQ] THEN REWRITE_TAC[DIMINDEX_2; FORALL_1_2] THEN
  ONCE_REWRITE_TAC[CART_EQ] THEN REWRITE_TAC[DIMINDEX_2; FORALL_1_2] THEN
  MAP_EVERY ABBREV_TAC
   [`m11 = (m:A^2^2)$1$1`; `m12 = (m:A^2^2)$1$2`; `m21 = (m:A^2^2)$2$1`;
    `m22 = (m:A^2^2)$2$2`; `n11 = (n:A^2^2)$1$1`; `n12 = (n:A^2^2)$1$2`;
    `n21 = (n:A^2^2)$2$1`; `n22 = (n:A^2^2)$2$2`; `p1 = (v:A^2)$1`;
    `p2 = (v:A^2)$2`; `q1 = (w:A^2)$1`; `q2 = (w:A^2)$2`] THEN
  SUBGOAL_THEN
   `ring_mul a (ring_sub a m11 n11)
      (ring_sub a (ring_mul a p1 q2) (ring_mul a p2 q1)) = ring_0 a /\
    ring_mul a (ring_sub a m12 n12)
      (ring_sub a (ring_mul a p1 q2) (ring_mul a p2 q1)) = ring_0 a /\
    ring_mul a (ring_sub a m21 n21)
      (ring_sub a (ring_mul a p1 q2) (ring_mul a p2 q1)) = ring_0 a /\
    ring_mul a (ring_sub a m22 n22)
      (ring_sub a (ring_mul a p1 q2) (ring_mul a p2 (q1:A))) = ring_0 a`
  MP_TAC THENL [REPEAT CONJ_TAC THEN MAT2_RING_RULE_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_MUL; RING_SUB_EQ_0]);;

let RING_MATRIX_PROJECTION_EXISTS_2 = prove
 (`!(a:A ring) (v:A^2) (w:A^2).
        field a /\ ring_vector a v /\ ring_vector a w /\
        ~(ring_mul a (v$1) (w$2) = ring_mul a (v$2) (w$1))
        ==> ?x. ring_matrix a x /\
                ring_matrix_vector_mul a x v = v /\
                ring_matrix_vector_mul a x w = (lambda i. ring_0 a) /\
                ring_matrix_trace a x = ring_1 a /\
                ring_matrix_det a x = ring_0 a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_VECTOR_2] THEN STRIP_TAC THEN
  ABBREV_TAC
   `d = ring_sub a (ring_mul a ((v:A^2)$1) ((w:A^2)$2))
                   (ring_mul a (v$2) (w$1))` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier a /\ ~(d = ring_0 a)` STRIP_ASSUME_TAC
  THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_SUB_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `d:A`] RING_MUL_LINV) THEN
  MP_TAC(ISPECL [`a:A ring`; `d:A`] RING_INV) THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN
  SPEC_TAC(`ring_inv a (d:A)`,`e:A`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
  EXISTS_TAC
   `ring_mat2 (ring_mul a e (ring_mul a ((v:A^2)$1) ((w:A^2)$2)))
              (ring_neg a (ring_mul a e (ring_mul a (v$1) (w$1))))
              (ring_mul a e (ring_mul a (v$2) (w$2)))
              (ring_neg a (ring_mul a e (ring_mul a (v$2) (w$1))))` THEN
  SUBGOAL_THEN
   `ring_matrix a (ring_mat2 (ring_mul a e (ring_mul a ((v:A^2)$1) ((w:A^2)$2)))
              (ring_neg a (ring_mul a e (ring_mul a (v$1) (w$1))))
              (ring_mul a e (ring_mul a (v$2) (w$2)))
              (ring_neg a (ring_mul a e (ring_mul a (v$2) (w$1))))
              :A^2^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT CONJ_TAC THEN MAT2_CARRIER_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_VECTOR_2_EQ; RING_MATRIX_VECTOR_MUL_2; RING_VECTOR_2;
               LAMBDA_BETA; DIMINDEX_2; ARITH; RING_MAT2_COMPONENT] THEN
  MAT2_EXPAND_TAC THEN
  UNDISCH_TAC `ring_mul a e d = ring_1 (a:A ring)` THEN EXPAND_TAC "d" THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check mat2_entry_carrier_mem)) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE);;

let RING_MATRIX_DISCRIMINANT_ZERO_EIGENVECTOR_2 = prove
 (`!(a:A ring) (y:A^2^2).
        field a /\ ~(ring_char a = 2) /\ ring_matrix a y /\
        ring_sub a (ring_pow a (ring_matrix_trace a y) 2)
          (ring_mul a (ring_of_num a 4) (ring_matrix_det a y)) = ring_0 a
        ==> ?w c. ring_vector a w /\ ~(w = lambda i. ring_0 a) /\
                  c IN ring_carrier a /\
                  ring_matrix_vector_mul a y w =
                  (lambda i. ring_mul a c (w$i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPEC `a:A ring` FIELD_RING_OF_NUM_2_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `ring_of_num a 2:A`] RING_MUL_LINV) THEN
  MP_TAC(ISPECL [`a:A ring`; `ring_of_num a 2:A`] RING_INV) THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM] THEN
  SPEC_TAC(`ring_inv a (ring_of_num a 2:A)`,`i:A`) THEN GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC `t = ring_matrix_trace a (y:A^2^2)` THEN
  ABBREV_TAC `d = ring_matrix_det a (y:A^2^2)` THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier a /\ (d:A) IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t"; "d"] THEN
    REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET];
    ALL_TAC] THEN
  ABBREV_TAC `c = ring_mul a t (i:A)` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier a /\ ring_add a c c = t`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `c:A`)) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    UNDISCH_TAC `ring_mul a i (ring_of_num a 2) = ring_1 (a:A ring)` THEN
    UNDISCH_TAC `(i:A) IN ring_carrier a` THEN
    UNDISCH_TAC `(t:A) IN ring_carrier a` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul a c c = (d:A)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul a (ring_mul a (ring_of_num a 2) (ring_of_num a 2))
        (ring_sub a (ring_mul a c c) d) = ring_0 (a:A ring)`
    MP_TAC THENL
     [UNDISCH_TAC
       `ring_sub a (ring_pow a t 2) (ring_mul a (ring_of_num a 4) d) =
        ring_0 (a:A ring)` THEN
      UNDISCH_TAC `ring_add a c c = (t:A)` THEN
      MAP_EVERY UNDISCH_TAC
       [`(c:A) IN ring_carrier a`; `(d:A) IN ring_carrier a`;
        `(t:A) IN ring_carrier a`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM; RING_MUL; RING_SUB;
                   RING_SUB_EQ_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `y:A^2^2`; `c:A`] RING_MATRIX_2_EIGENVECTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`a:A ring`; `y:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        concl th = `ring_matrix a (y:A^2^2)`)) THEN
    UNDISCH_TAC `ring_add a c c = (t:A)` THEN
    UNDISCH_TAC `ring_mul a c c = (d:A)` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check mat2_entry_carrier_mem)) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    DISCH_THEN(X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`w:A^2`; `c:A`] THEN ASM_REWRITE_TAC[]]);;

let RING_MATRIX_COMMUTING_EIGENVECTOR_NONSCALAR_2 = prove
 (`!(a:A ring) (x:A^2^2) (m:A^2^2) (v:A^2) c.
        field a /\ ring_matrix a x /\ ring_matrix a m /\
        ~(?d. d IN ring_carrier a /\ x = ring_matrix_scalar a d) /\
        c IN ring_carrier a /\ ring_vector a v /\ ~(v = lambda i. ring_0 a) /\
        ring_matrix_vector_mul a x v = (lambda i. ring_mul a c (v$i)) /\
        ring_matrix_mul a m x = ring_matrix_mul a x m
        ==> ring_matrix_vector_mul a m v IN ring_vector_line a v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
  MATCH_MP_TAC RING_VECTOR_2_CROSS_EQ THEN
  ASM_REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL] THEN
  SUBGOAL_THEN
   `~(ring_sub a ((x:A^2^2)$1$1) c = ring_0 a /\ x$1$2 = ring_0 a /\
      x$2$1 = ring_0 a /\ ring_sub a (x$2$2) c = ring_0 a)`
  MP_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o
       REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
       GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
         concl th = `ring_matrix a (x:A^2^2)`)) THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `~(?d. d IN ring_carrier a /\ x = ring_matrix_scalar a (d:A):A^2^2)` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `m:A^2^2`; `x:A^2^2`] RING_MATRIX_MUL_2) THEN
  MP_TAC(ISPECL [`a:A ring`; `x:A^2^2`; `m:A^2^2`] RING_MATRIX_MUL_2) THEN
  MP_TAC(ISPECL [`a:A ring`; `x:A^2^2`; `v:A^2`] RING_MATRIX_VECTOR_MUL_2) THEN
  MP_TAC(ISPECL [`a:A ring`; `m:A^2^2`; `v:A^2`] RING_MATRIX_VECTOR_MUL_2) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th -> concl th = t)))
   [`ring_matrix a (x:A^2^2)`; `ring_matrix a (m:A^2^2)`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_VECTOR_2] o
    check (fun th -> concl th = `ring_vector a (v:A^2)`)) THEN
  UNDISCH_TAC
   `ring_matrix_vector_mul a (x:A^2^2) v =
    (lambda i. ring_mul a c ((v:A^2)$i))` THEN
  UNDISCH_TAC `ring_matrix_mul a m x = ring_matrix_mul a (x:A^2^2) m` THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY ABBREV_TAC
   [`x11 = (x:A^2^2)$1$1`; `x12 = (x:A^2^2)$1$2`; `x21 = (x:A^2^2)$2$1`;
    `x22 = (x:A^2^2)$2$2`; `m11 = (m:A^2^2)$1$1`; `m12 = (m:A^2^2)$1$2`;
    `m21 = (m:A^2^2)$2$1`; `m22 = (m:A^2^2)$2$2`; `v1 = (v:A^2)$1`;
    `v2 = (v:A^2)$2`] THEN
  ABBREV_TAC
   `cr = ring_sub a
          (ring_mul a (ring_add a (ring_mul a m11 v1) (ring_mul a m12 v2)) v2)
          (ring_mul a (ring_add a (ring_mul a m21 v1) (ring_mul a m22 v2))
                    (v1:A))` THEN
  SUBGOAL_THEN `cr = ring_0 (a:A ring)` MP_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `cr:A`)) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check mat2_carrier_mem)) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE] THEN
  SUBGOAL_THEN
   `ring_mul a (ring_sub a x11 c) cr = ring_0 a /\
    ring_mul a x12 cr = ring_0 a /\ ring_mul a x21 cr = ring_0 a /\
    ring_mul a (ring_sub a x22 c) (cr:A) = ring_0 a`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `cr:A`)) THEN
    REPEAT CONJ_TAC THEN MAT2_RING_RULE_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(cr:A) IN ring_carrier a` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `cr:A`)) THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    is_conj(dest_neg(concl th)))) THEN
  CONV_TAC TAUT);;

let RING_MATRIX_COMMUTANT_NONSCALAR_2 = prove
 (`!(a:A ring) (x:A^2^2) (m:A^2^2).
        field a /\ ring_matrix a x /\ ring_matrix a m /\
        ~(?d. d IN ring_carrier a /\ x = ring_matrix_scalar a d) /\
        ring_matrix_mul a m x = ring_matrix_mul a x m
        ==> ?p q. p IN ring_carrier a /\ q IN ring_carrier a /\
                  m = ring_matrix_add a (ring_matrix_scalar a p)
                        (ring_matrix_mul a (ring_matrix_scalar a q) x)`,
  let inv_tac d =
    MP_TAC(ISPECL [`a:A ring`; d] RING_MUL_LINV) THEN
    MP_TAC(ISPECL [`a:A ring`; d] RING_INV) THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_SUB] THEN
    SPEC_TAC(mk_comb(mk_comb(`ring_inv:A ring->A->A`, `a:A ring`), d),
             `i:A`) THEN
    GEN_TAC THEN REPEAT DISCH_TAC in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `!p q. p IN ring_carrier a /\ q IN ring_carrier a
          ==> ring_matrix_add a (ring_matrix_scalar a p)
                (ring_matrix_mul a (ring_matrix_scalar a q) (x:A^2^2)) =
              ring_mat2 (ring_add a p (ring_mul a q (x$1$1)))
                        (ring_mul a q (x$1$2)) (ring_mul a q (x$2$1))
                        (ring_add a p (ring_mul a q (x$2$2)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; RING_MAT2_COMPONENT] THEN
    SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MATRIX_SCALAR_COMPONENT;
             LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th ->
        concl th = `ring_matrix a (x:A^2^2)`)) THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
      GEN_REWRITE_RULE I [ring_matrix] o check (fun th -> concl th = t)))
   [`ring_matrix a (x:A^2^2)`; `ring_matrix a (m:A^2^2)`] THEN
  SUBGOAL_THEN
   `~((x:A^2^2)$1$2 = ring_0 a /\ x$2$1 = ring_0 a /\ x$1$1 = x$2$2)`
  ASSUME_TAC THENL
   [STRIP_TAC THEN
    UNDISCH_TAC
     `~(?d. d IN ring_carrier a /\ x = ring_matrix_scalar a (d:A):A^2^2)` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `(x:A^2^2)$1$1` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    concl th = `ring_matrix_mul a m x = ring_matrix_mul a (x:A^2^2) m`)) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2] THEN STRIP_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`x11 = (x:A^2^2)$1$1`; `x12 = (x:A^2^2)$1$2`; `x21 = (x:A^2^2)$2$1`;
    `x22 = (x:A^2^2)$2$2`; `m11 = (m:A^2^2)$1$1`; `m12 = (m:A^2^2)$1$2`;
    `m21 = (m:A^2^2)$2$1`; `m22 = (m:A^2^2)$2$2`] THEN
  SUBGOAL_THEN
   `?q. q IN ring_carrier a /\ m12 = ring_mul a q x12 /\
        m21 = ring_mul a q x21 /\
        ring_sub a m11 m22 = ring_mul a q (ring_sub a x11 (x22:A))`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `x12 = ring_0 (a:A ring)` THENL
     [ASM_CASES_TAC `x21 = ring_0 (a:A ring)` THENL
       [SUBGOAL_THEN `~(ring_sub a x11 x22 = ring_0 (a:A ring))` ASSUME_TAC
        THENL [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
        EXISTS_TAC
         `ring_mul a (ring_sub a m11 m22)
            (ring_inv a (ring_sub a x11 (x22:A)))` THEN
        ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_INV; FIELD_UNIT] THEN
        inv_tac `ring_sub a x11 (x22:A)`;
        EXISTS_TAC `ring_mul a m21 (ring_inv a (x21:A))` THEN
        ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_INV; FIELD_UNIT] THEN
        inv_tac `x21:A`];
      EXISTS_TAC `ring_mul a m12 (ring_inv a (x12:A))` THEN
      ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_INV; FIELD_UNIT] THEN
      inv_tac `x12:A`] THEN
    REPEAT CONJ_TAC THEN MAT2_RING_RULE_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ring_sub a m11 (ring_mul a q (x11:A))`; `q:A`] THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_MAT2_COMPONENT] THEN
  REPEAT CONJ_TAC THEN MAT2_RING_RULE_TAC);;

let RING_MATRIX_CONJUGATE_AFFINE_2 = prove
 (`!(a:A ring) (y:A^2^2) p q.
        field a /\ ~(ring_char a = 2) /\ ring_matrix a y /\
        ~(ring_sub a (ring_pow a (ring_matrix_trace a y) 2)
            (ring_mul a (ring_of_num a 4) (ring_matrix_det a y)) = ring_0 a) /\
        p IN ring_carrier a /\ q IN ring_carrier a /\
        ring_matrix_trace a
          (ring_matrix_add a (ring_matrix_scalar a p)
            (ring_matrix_mul a (ring_matrix_scalar a q) y)) =
        ring_matrix_trace a y /\
        ring_matrix_det a
          (ring_matrix_add a (ring_matrix_scalar a p)
            (ring_matrix_mul a (ring_matrix_scalar a q) y)) =
        ring_matrix_det a y
        ==> p = ring_0 a /\ q = ring_1 a \/
            p = ring_matrix_trace a y /\ q = ring_neg a (ring_1 a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPEC `a:A ring` FIELD_RING_OF_NUM_2_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_add a (ring_mul a (ring_of_num a 2) p)
      (ring_mul a q (ring_matrix_trace a y)) = ring_matrix_trace a (y:A^2^2) /\
    ring_mul a (ring_sub a (ring_1 a) (ring_mul a q q))
      (ring_sub a (ring_pow a (ring_matrix_trace a y) 2)
        (ring_mul a (ring_of_num a 4) (ring_matrix_det a y))) = ring_0 a`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_matrix_trace a
         (ring_matrix_add a (ring_matrix_scalar a p)
           (ring_matrix_mul a (ring_matrix_scalar a q) (y:A^2^2))) =
       ring_matrix_trace a y`;
      `ring_matrix_det a
         (ring_matrix_add a (ring_matrix_scalar a p)
           (ring_matrix_mul a (ring_matrix_scalar a q) (y:A^2^2))) =
       ring_matrix_det a y`] THEN
    UNDISCH_TAC `(p:A) IN ring_carrier a` THEN
    UNDISCH_TAC `(q:A) IN ring_carrier a` THEN
    UNDISCH_TAC `ring_matrix a (y:A^2^2)` THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    MAT2_ENTRIES_RING_RULE_TAC [`y:A^2^2`];
    ALL_TAC] THEN
  ABBREV_TAC `t = ring_matrix_trace a (y:A^2^2)` THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier a` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub a (ring_1 a) (ring_mul a q q) = ring_0 (a:A ring)`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_pow"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_POW; RING_MUL;
                 RING_OF_NUM; RING_1; RING_MATRIX_DET];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul a (ring_sub a q (ring_1 a)) (ring_add a q (ring_1 a)) =
    ring_0 (a:A ring)`
  MP_TAC THENL
   [UNDISCH_TAC
     `ring_sub a (ring_1 a) (ring_mul a q q) = ring_0 (a:A ring)` THEN
    UNDISCH_TAC `(q:A) IN ring_carrier a` THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_ADD; RING_1] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN `q = ring_1 (a:A ring)` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `ring_sub a q (ring_1 a) = ring_0 (a:A ring)` THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1];
      REWRITE_TAC[]] THEN
    SUBGOAL_THEN `ring_mul a (ring_of_num a 2) p = ring_0 (a:A ring)` MP_TAC
    THENL
     [UNDISCH_TAC
       `ring_add a (ring_mul a (ring_of_num a 2) p) (ring_mul a (ring_1 a) t) =
        (t:A)` THEN
      MAP_EVERY UNDISCH_TAC
       [`(p:A) IN ring_carrier a`; `(t:A) IN ring_carrier a`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM]];
    DISJ2_TAC THEN
    SUBGOAL_THEN `q = ring_neg a (ring_1 (a:A ring))` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `ring_add a q (ring_1 a) = ring_0 (a:A ring)` THEN
      UNDISCH_TAC `(q:A) IN ring_carrier a` THEN POP_ASSUM_LIST(K ALL_TAC) THEN
      CONV_TAC RING_RULE;
      REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `ring_mul a (ring_of_num a 2) (ring_sub a p t) = ring_0 (a:A ring)`
    MP_TAC THENL
     [UNDISCH_TAC
       `ring_add a (ring_mul a (ring_of_num a 2) p)
          (ring_mul a (ring_neg a (ring_1 a)) t) = (t:A)` THEN
      MAP_EVERY UNDISCH_TAC
       [`(p:A) IN ring_carrier a`; `(t:A) IN ring_carrier a`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM; RING_SUB;
                   RING_SUB_EQ_0]]]);;

(* ------------------------------------------------------------------------- *)
(* Matrix criteria for irreducibility of r acting on a^2 (Schur's lemma).    *)
(* For r irreducible, no nonzero vector spans a line stable under r(G)       *)
(* (IRREDUCIBLE_MATRIX_ACTION_NO_LINE_2), and conversely                     *)
(* (IRREDUCIBLE_MATRIX_ACTION_LINE_2, by RING_VECTOR_2_SPAN); r is           *)
(* absolutely irreducible exactly when it is irreducible and only scalar     *)
(* matrices commute with r(G)                                                *)
(* (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_COMMUTANT, in any dimension, from   *)
(* ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE). If no line is stable under r(u),    *)
(* then a matrix commuting with r(u) that kills a nonzero vector is 0        *)
(* (MATRIX_NO_LINE_COMMUTANT_KILLS_VECTOR_2), and every matrix commuting     *)
(* with r(u) is p + q y for any nonscalar y commuting with r(u)              *)
(* (MATRIX_NO_LINE_COMMUTANT_AFFINE_2). In any dimension, over nontrivial    *)
(* rings, absolute irreducibility passes to the base change of r along a     *)
(* ring homomorphism (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_BASE_CHANGE; the  *)
(* converse over fields is                                                   *)
(* ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_BASE_CHANGE_EQ of                    *)
(* FLT/galrepindex2.ml).                                                     *)
(* ------------------------------------------------------------------------- *)

let IRREDUCIBLE_MATRIX_ACTION_NO_LINE_2 = prove
 (`!(a:A ring) (G:H group) (r:H->A^2^2).
        field a /\ group_homomorphism (G,general_linear_group a) r /\
        irreducible_group_module a G (free_module a {i | i < dimindex(:2)})
          (matrix_action a r)
        ==> !v:A^2. ring_vector a v /\ ~(v = lambda i. ring_0 a)
                    ==> ?g. g IN group_carrier G /\
                            ~(ring_matrix_vector_mul a (r g) v IN
                              ring_vector_line a v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `v:A^2` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
    TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G ==> ring_matrix a ((r:H->A^2^2) g)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  ABBREV_TAC
   `s = IMAGE (unshift_vector:A^2->num->A) (ring_vector_line a v)` THEN
  SUBGOAL_THEN
   `module_span a (free_module a {i | i < dimindex(:2)})
                  {unshift_vector(v:A^2)} = s`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:A ring`;
                   `FST(free_module (a:A ring) {i:num | i < dimindex(:2)})`;
                   `SND(free_module (a:A ring) {i:num | i < dimindex(:2)})`;
                   `unshift_vector(v:A^2)`] MODULE_SPAN_SING) THEN
    ASM_SIMP_TAC[PAIR; MODULE_FREE_MODULE; UNSHIFT_VECTOR_IN_FREE_MODULE] THEN
    DISCH_THEN(K ALL_TAC) THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[ring_vector_line; SIMPLE_IMAGE; GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:C. x IN s ==> (f:C->D) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; FREE_MODULE_OPERATIONS; unshift_vector] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `1 <= i + 1 /\ i + 1 <= dimindex(:2)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LAMBDA_BETA];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [irreducible_group_module] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
      "irreducible_group_module" with Failure _ -> false)) THEN
  DISCH_THEN(MP_TAC o SPEC `s:(num->A)->bool` o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[NOT_IMP; DE_MORGAN_THM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_var(rhs(concl th)) &&
        can (find_term (fun t ->
          try fst(dest_const t) = "module_span"
          with Failure _ -> false)) (lhs(concl th)))) THEN
      MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN REWRITE_TAC[MODULE_FREE_MODULE];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:H`; `x:num->A`] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE"
       with Failure _ -> false))) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:A^2` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
    EXISTS_TAC `ring_matrix_vector_mul a ((r:H->A^2^2) g) y` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:H` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> try fst(dest_const t) =
        "ring_vector_line" with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `(y:A^2) IN ring_vector_line a v` THEN
    REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    EXISTS_TAC `ring_mul a c d:A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_MATRIX_VECTOR_MUL_LMUL] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC];
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE"
       with Failure _ -> false))) THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS] THEN
    DISCH_THEN(MP_TAC o SPEC `unshift_vector(v:A^2)` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_SING; IN_IMAGE] THEN
    MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p <=> q)`) THEN CONJ_TAC THENL
     [EXISTS_TAC `v:A^2` THEN ASM_SIMP_TAC[RING_VECTOR_LINE_SELF];
      DISCH_THEN(MP_TAC o AP_TERM `shift_vector:(num->A)->A^2`) THEN
      REWRITE_TAC[SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
      UNDISCH_TAC `~(v:A^2 = lambda i. ring_0 a)` THEN
      REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; SHIFT_VECTOR_COMPONENT; RESTRICTION;
               IN_ELIM_THM; ARITH_RULE `1 <= i /\ i <= n ==> i - 1 < n`]];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(ring_vector_basis a 1:A^2) IN ring_vector_line a v /\
      (ring_vector_basis a 2:A^2) IN ring_vector_line a v`
    MP_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC(prove
       (`!s e:A^2. unshift_vector e IN IMAGE unshift_vector s ==> e IN s`,
        REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `y:A^2` (CONJUNCTS_THEN2
          (MP_TAC o AP_TERM `shift_vector:(num->A)->A^2`) ASSUME_TAC)) THEN
        REWRITE_TAC[SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[])) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC UNSHIFT_VECTOR_IN_FREE_MODULE THEN
      REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS];
      ALL_TAC] THEN
    REWRITE_TAC[IN_RING_VECTOR_LINE; ring_vector_basis] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_NONTRIVIAL o check (fun th ->
      concl th = `field(a:A ring)`)) THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_VECTOR_2] o
      check (fun th -> concl th = `ring_vector a (v:A^2)`)) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `c1:A`)) (concl th) ||
      is_eq(concl th) && can (find_term ((=) `c2:A`)) (concl th)))) THEN
    MAP_EVERY (fun t -> UNDISCH_TAC (subst [t,`z:A`] `(z:A) IN ring_carrier a`))
     [`(v:A^2)$1`; `(v:A^2)$2`; `c1:A`; `c2:A`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE]);;

let ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_COMMUTANT = prove
 (`!(a:A ring) (G:H group) (r:H->A^N^N).
        field a /\ group_homomorphism (G,general_linear_group a) r
        ==> (absolutely_irreducible_group_module a G
              (free_module a {i | i < dimindex(:N)}) (matrix_action a r) <=>
             irreducible_group_module a G
              (free_module a {i | i < dimindex(:N)}) (matrix_action a r) /\
             !x:A^N^N.
                ring_matrix a x /\
                (!g. g IN group_carrier G
                     ==> ring_matrix_mul a x (r g) = ring_matrix_mul a (r g) x)
                ==> ?c. c IN ring_carrier a /\ x = ring_matrix_scalar a c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `G:H group`;
                 `FST(free_module (a:A ring) {i:num | i < dimindex(:N)})`;
                 `SND(free_module (a:A ring) {i:num | i < dimindex(:N)})`;
                 `matrix_action (a:A ring) (r:H->A^N^N)`]
    ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE) THEN
  ASM_SIMP_TAC[PAIR; FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG_LT] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G ==> ring_matrix a ((r:H->A^N^N) g)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `x:A^N^N` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `unshift_vector o ring_matrix_vector_mul a (x:A^N^N) o shift_vector`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[group_module_homomorphism] THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_MATRIX_SHIFT] THEN
      MAP_EVERY X_GEN_TAC [`g:H`; `v:num->A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[matrix_action; o_THM; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
      AP_TERM_TAC THEN
      ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC;
                   SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE];
      DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_EQ_VECTOR_MUL_BASIS THEN
    EXISTS_TAC `a:A ring` THEN ASM_REWRITE_TAC[RING_MATRIX_SCALAR_EQ] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `unshift_vector(ring_vector_basis a j:A^N)` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `c:A`)) (concl th))) THEN
    SIMP_TAC[UNSHIFT_VECTOR_IN_FREE_MODULE; RING_VECTOR_RING_VECTOR_BASIS] THEN
    REWRITE_TAC[o_THM; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
    DISCH_THEN(MP_TAC o AP_TERM `shift_vector:(num->A)->A^N`) THEN
    REWRITE_TAC[SHIFT_VECTOR_UNSHIFT_VECTOR] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR;
                 RING_VECTOR_RING_VECTOR_BASIS] THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; SHIFT_VECTOR_COMPONENT] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; unshift_vector;
                 ARITH_RULE `1 <= i /\ i <= n ==> i - 1 < n`] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= i ==> i - 1 + 1 = i`];
    X_GEN_TAC `h:(num->A)->num->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [group_module_homomorphism]) THEN
    SUBGOAL_THEN
     `module_homomorphism a
       (ring_vector_module a:(A^N)group#(A->A^N->A^N),
        ring_vector_module a:(A^N)group#(A->A^N->A^N))
       (shift_vector o (h:(num->A)->num->A) o unshift_vector)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `free_module (a:A ring) {i:num | i < dimindex(:N)}` THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_SHIFT_VECTOR] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `free_module (a:A ring) {i:num | i < dimindex(:N)}` THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_UNSHIFT_VECTOR];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:A ring`;
      `(shift_vector o (h:(num->A)->num->A) o unshift_vector):A^N->A^N`]
      RING_MATRIX_RING_MATRIX_OF) THEN
    MP_TAC(ISPECL [`a:A ring`;
      `(shift_vector o (h:(num->A)->num->A) o unshift_vector):A^N->A^N`]
      RING_MATRIX_VECTOR_MUL_MATRIX_OF) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    ABBREV_TAC
     `x = ring_matrix_of a
            (shift_vector o (h:(num->A)->num->A) o unshift_vector):A^N^N` THEN
    REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A^N^N` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_scalar"
                               with Failure _ -> false)) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:H` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_MATRIX_EQ_VECTOR_MUL_BASIS THEN
      EXISTS_TAC `a:A ring` THEN ASM_SIMP_TAC[RING_MATRIX_MUL] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_VECTOR_RING_VECTOR_BASIS;
                   RING_VECTOR_MATRIX_VECTOR_MUL] THEN
      SUBGOAL_THEN
       `unshift_vector(ring_matrix_vector_mul a ((r:H->A^N^N) g)
                         (ring_vector_basis a j)) =
        matrix_action a r g (unshift_vector(ring_vector_basis a j:A^N))`
      SUBST1_TAC THENL
       [REWRITE_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR]; ALL_TAC] THEN
      ASM_SIMP_TAC[UNSHIFT_VECTOR_IN_FREE_MODULE;
                   RING_VECTOR_RING_VECTOR_BASIS] THEN
      REWRITE_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:num->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_vector a (shift_vector v:A^N)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:(num->A)->num->A) v =
      unshift_vector(ring_matrix_vector_mul a (x:A^N^N) (shift_vector v))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `shift_vector v:A^N` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `x:A^N^N`)) (concl th))) THEN
      ASM_SIMP_TAC[UNSHIFT_VECTOR_SHIFT_VECTOR_FREE_MODULE] THEN
      MP_TAC(ISPECL [`a:A ring`; `v:num->A`]
        (INST_TYPE [`:N`,`:N`] UNSHIFT_VECTOR_SHIFT_VECTOR_FREE_MODULE)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(K ALL_TAC) THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC UNSHIFT_VECTOR_SHIFT_VECTOR_FREE_MODULE THEN
      EXISTS_TAC `a:A ring` THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> aconv (concl th)
         `module_homomorphism a
           (free_module a {i | i < dimindex(:N)},
            free_module a {i | i < dimindex(:N)}) (h:(num->A)->num->A)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      concl th = `x:A^N^N = ring_matrix_scalar a c`)) THEN
    MP_TAC(ISPECL [`a:A ring`; `c:A`; `shift_vector v:A^N`]
      RING_MATRIX_VECTOR_MUL_SCALAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS; unshift_vector] THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `1 <= i + 1 /\ i + 1 <= dimindex(:N)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LAMBDA_BETA; SHIFT_VECTOR_COMPONENT; ADD_SUB]]);;

let MATRIX_NO_LINE_COMMUTANT_KILLS_VECTOR_2 = prove
 (`!(a:A ring) (u:H->bool) (r:H->A^2^2) (q:A^2^2) (e:A^2).
        field a /\ (!h. h IN u ==> ring_matrix a (r h)) /\
        (!v. ring_vector a v /\ ~(v = lambda i. ring_0 a)
             ==> ?h. h IN u /\
                     ~(ring_matrix_vector_mul a (r h) v IN
                       ring_vector_line a v)) /\
        ring_matrix a q /\
        (!h. h IN u
             ==> ring_matrix_mul a (r h) q = ring_matrix_mul a q (r h)) /\
        ring_vector a e /\ ~(e = lambda i. ring_0 a) /\
        ring_matrix_vector_mul a q e = (lambda i. ring_0 a)
        ==> q = ring_matrix_scalar a (ring_0 a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  ASM_CASES_TAC `?c. c IN ring_carrier a /\ (q:A^2^2) = ring_matrix_scalar a c`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:2`,`:N`] RING_VECTOR_LMUL_CANCEL) THEN
    MAP_EVERY EXISTS_TAC [`a:A ring`; `e:A^2`] THEN
    ASM_REWRITE_TAC[RING_0] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `e:A^2`)) (lhs(concl th)))) THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:A^2` o check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "ring_vector_line"
                             with Failure _ -> false)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:H` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `~(ring_matrix_vector_mul a ((r:H->A^2^2) h) e IN
                 ring_vector_line a e)` THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  MATCH_MP_TAC RING_MATRIX_COMMUTING_EIGENVECTOR_NONSCALAR_2 THEN
  MAP_EVERY EXISTS_TAC [`q:A^2^2`; `ring_0 a:A`] THEN
  ASM_SIMP_TAC[RING_0] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO]);;

let MATRIX_NO_LINE_COMMUTANT_AFFINE_2 = prove
 (`!(a:A ring) (u:H->bool) (r:H->A^2^2) (y:A^2^2) (z:A^2^2).
        field a /\ (!h. h IN u ==> ring_matrix a (r h)) /\
        (!v. ring_vector a v /\ ~(v = lambda i. ring_0 a)
             ==> ?h. h IN u /\
                     ~(ring_matrix_vector_mul a (r h) v IN
                       ring_vector_line a v)) /\
        ring_matrix a y /\
        ~(?c. c IN ring_carrier a /\ y = ring_matrix_scalar a c) /\
        (!h. h IN u
             ==> ring_matrix_mul a (r h) y = ring_matrix_mul a y (r h)) /\
        ring_matrix a z /\
        (!h. h IN u
             ==> ring_matrix_mul a (r h) z = ring_matrix_mul a z (r h))
        ==> ?p q. p IN ring_carrier a /\ q IN ring_carrier a /\
                  z = ring_matrix_add a (ring_matrix_scalar a p)
                        (ring_matrix_mul a (ring_matrix_scalar a q) y)`,
  let wtm = `ring_matrix_add a (z:A^2^2)
              (ring_matrix_add a
                (ring_matrix_scalar a
                  (ring_neg a (ring_sub a (z$1$1)
                    (ring_mul a (ring_mul a i0 (z$2$1)) ((y:A^2^2)$1$1)))))
                (ring_matrix_mul a
                  (ring_matrix_scalar a (ring_neg a (ring_mul a i0 (z$2$1))))
                  y))` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "noline") STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `ring_vector a (ring_vector_basis a 1:A^2) /\
    ~(ring_vector_basis a 1:A^2 = lambda i. ring_0 a) /\
    (ring_vector_basis a 1:A^2)$1 = ring_1 a /\
    (ring_vector_basis a 1:A^2)$2 = ring_0 a`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS; RING_VECTOR_2_EQ] THEN
    SIMP_TAC[ring_vector_basis; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o
    check (fun th -> concl th = `ring_matrix a (y:A^2^2)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix] o
    check (fun th -> concl th = `ring_matrix a (z:A^2^2)`)) THEN
  SUBGOAL_THEN `~((y:A^2^2)$2$1 = ring_0 a)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "noline" (MP_TAC o SPEC `ring_vector_basis a 1:A^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:H` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~(ring_matrix_vector_mul a ((r:H->A^2^2) h)
                    (ring_vector_basis a 1) IN
                   ring_vector_line a (ring_vector_basis a 1:A^2))` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_COMMUTING_EIGENVECTOR_NONSCALAR_2 THEN
    MAP_EVERY EXISTS_TAC [`y:A^2^2`; `(y:A^2^2)$1$1`] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[RING_VECTOR_2_EQ] THEN
    MP_TAC(ISPECL [`a:A ring`; `y:A^2^2`; `ring_vector_basis a 1:A^2`]
      RING_MATRIX_VECTOR_MUL_2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])]
    THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check mat2_entry_carrier_mem)) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?i0:A. i0 IN ring_carrier a /\ ring_mul a i0 ((y:A^2^2)$2$1) = ring_1 a`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_inv a ((y:A^2^2)$2$1)` THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; FIELD_UNIT];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sub a ((z:A^2^2)$1$1)
       (ring_mul a (ring_mul a i0 (z$2$1)) ((y:A^2^2)$1$1))`;
    `ring_mul a i0 ((z:A^2^2)$2$1)`] THEN
  REPEAT CONJ_TAC THENL [MAT2_CARRIER_TAC; MAT2_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (mk_comb(`ring_matrix (a:A ring):A^2^2->bool`, wtm))
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_ADD THEN REWRITE_TAC[RING_MATRIX_MUL] THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR THEN MAT2_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `u:H->bool`; `r:H->A^2^2`; wtm;
                 `ring_vector_basis a 1:A^2`]
    MATRIX_NO_LINE_COMMUTANT_KILLS_VECTOR_2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `h:H` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_matrix a ((r:H->A^2^2) h)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(MP (SPEC `h:H` (ASSUME
        `!h. h IN u ==> ring_matrix_mul a ((r:H->A^2^2) h) (y:A^2^2) =
                        ring_matrix_mul a y (r h)`)) (ASSUME `(h:H) IN u`)) THEN
      MP_TAC(MP (SPEC `h:H` (ASSUME
        `!h. h IN u ==> ring_matrix_mul a ((r:H->A^2^2) h) (z:A^2^2) =
                        ring_matrix_mul a z (r h)`)) (ASSUME `(h:H) IN u`)) THEN
      MAT2_ENTRIES_RING_RULE_TAC [`(r:H->A^2^2) h`; `y:A^2^2`; `z:A^2^2`];
      REWRITE_TAC[RING_VECTOR_2_EQ] THEN
      MP_TAC(ISPECL [`a:A ring`; wtm; `ring_vector_basis a 1:A^2`]
        RING_MATRIX_VECTOR_MUL_2) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])]
      THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ASSUME `ring_mul a i0 ((y:A^2^2)$2$1) = ring_1 a`) THEN
      MAT2_ENTRIES_RING_RULE_TAC [`y:A^2^2`; `z:A^2^2`]];
    MAT2_ENTRIES_RING_RULE_TAC [`y:A^2^2`; `z:A^2^2`]]);;

let ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_BASE_CHANGE = prove
 (`!(a:R ring) (b:S ring) (f:R->S) (G:H group) (r:H->R^N^N).
        ~(ring_1 a = ring_0 a) /\ ~(ring_1 b = ring_0 b) /\
        ring_homomorphism(a,b) f /\
        group_homomorphism(G,general_linear_group a) r /\
        absolutely_irreducible_group_module a G
          (free_module a {i | i < dimindex(:N)}) (matrix_action a r)
        ==> absolutely_irreducible_group_module b G
              (free_module b {i | i < dimindex(:N)})
              (matrix_action b (\g. ring_matrix_map f (r g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism(G:H group,general_linear_group b)
      (\g. ring_matrix_map (f:R->S) ((r:H->R^N^N) g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION] THEN
  UNDISCH_TAC
   `absolutely_irreducible_group_module (a:R ring) (G:H group)
     (free_module a {i | i < dimindex(:N)})
     (matrix_action a (r:H->R^N^N))` THEN
  ASM_SIMP_TAC[ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p q. ?s c. FINITE s /\
                s SUBSET group_carrier(G:H group) /\
                (!g. g IN s ==> c g IN ring_carrier a) /\
                !i j. 1 <= i /\ i <= dimindex(:N) /\
                      1 <= j /\ j <= dimindex(:N)
                      ==> (if p = i /\ q = j then ring_1 a else ring_0 a) =
                          ring_sum (a:R ring) s
                           (\g. ring_mul a (c g)
                                 (((r:H->R^N^N) g)$i$j))`
  MP_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:num`; `q:num`] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `(lambda i j. if p = i /\ q = j then ring_1 a else ring_0 a):R^N^N`) THEN
    ANTS_TAC THENL
     [SIMP_TAC[ring_matrix; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      SIMP_TAC[LAMBDA_BETA]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`sm:num->num->H->bool`; `cm:num->num->H->R`] THEN
  DISCH_TAC THEN X_GEN_TAC `m:S^N^N` THEN DISCH_TAC THEN
  EXISTS_TAC
   `UNIONS {(sm:num->num->H->bool) p q |
            p IN 1..dimindex(:N) /\ q IN 1..dimindex(:N)}` THEN
  EXISTS_TAC
   `\g. ring_sum (b:S ring) (1..dimindex(:N))
         (\p. ring_sum b (1..dimindex(:N))
               (\q. ring_mul b ((m:S^N^N)$p$q)
                     ((f:R->S) (if g IN (sm:num->num->H->bool) p q
                                then (cm:num->num->H->R) p q g
                                else ring_0 a))))` THEN
  ABBREV_TAC
   `t = UNIONS {(sm:num->num->H->bool) p q |
                p IN 1..dimindex(:N) /\ q IN 1..dimindex(:N)}` THEN
  SUBGOAL_THEN
   `FINITE (t:H->bool) /\
    t SUBSET group_carrier(G:H group) /\
    !p q. p IN 1..dimindex(:N) /\ q IN 1..dimindex(:N)
          ==> (sm:num->num->H->bool) p q SUBSET t`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REPEAT CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) FINITE_FINITE_UNIONS o snd) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
        REWRITE_TAC[FINITE_NUMSEG];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN ASM_REWRITE_TAC[];
      SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN t ==> ring_matrix (a:R ring) ((r:H->R^N^N) g)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX; SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_SUM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p q. p IN 1..dimindex(:N) /\ q IN 1..dimindex(:N)
          ==> ring_sum (b:S ring) t
               (\g. ring_mul b
                     ((f:R->S) (if g IN (sm:num->num->H->bool) p q
                                then (cm:num->num->H->R) p q g
                                else ring_0 a))
                     (f(((r:H->R^N^N) g)$i$j))) =
              (if p = i /\ q = j then ring_1 b else ring_0 b)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:num`; `q:num`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`p:num`; `q:num`] o check (fun th ->
      can (find_term ((=) `cm:num->num->H->R`)) (concl th))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL [`i:num`; `j:num`])))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(f:R->S)
       (ring_sum a t
         (\g. ring_mul a
               (if g IN (sm:num->num->H->bool) p q
                then (cm:num->num->H->R) p q g else ring_0 a)
               (((r:H->R^N^N) g)$i$j)))` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_SUM
          (ASSUME `ring_homomorphism(a:R ring,b:S ring) f`)) o
        rand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:H` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_MUL THEN
        RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:H` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(a:R ring,b:S ring) f`)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum a t
       (\g. ring_mul a
             (if g IN (sm:num->num->H->bool) p q
              then (cm:num->num->H->R) p q g else ring_0 a)
             (((r:H->R^N^N) g)$i$j)) =
      ring_sum a (sm p q)
       (\g. ring_mul a (cm p q g) ((r g)$i$j))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum a ((sm:num->num->H->bool) p q)
         (\g. ring_mul a
               (if g IN sm p q then (cm:num->num->H->R) p q g
                else ring_0 a)
               (((r:H->R^N^N) g)$i$j))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_SIMP_TAC[] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    COND_CASES_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
  SUBGOAL_THEN
   `!g p q. (if g IN (sm:num->num->H->bool) p q
             then (cm:num->num->H->R) p q g else ring_0 a)
            IN ring_carrier a`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier a ==> (f:R->S) x IN ring_carrier b`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th ->
        concl th = `ring_homomorphism(a:R ring,b:S ring) f`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
  CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_MUL_DOUBLE_SUM o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum b (1..dimindex(:N))
     (\p. ring_sum b (1..dimindex(:N))
           (\q. if p = i /\ q = j then (m:S^N^N)$i$j else ring_0 b))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    MATCH_MP_TAC RING_SUM_DOUBLE_DELTA THEN ASM_SIMP_TAC[IN_NUMSEG]]);;
