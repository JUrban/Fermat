(* ========================================================================= *)
(* Residual Deligne-Serre: a semisimple representation over a finite         *)
(* field realizing two characters whose sums and products lie in it,         *)
(* with general lemmas on 2 x 2 matrices, Frobenius powers and               *)
(* irreducible and semisimple group modules.                                 *)
(* ========================================================================= *)

needs "Library/finite_fields.ml";;
needs "Library/representations.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A 2 x 2 matrix over a ring with trace y + z and determinant y z has       *)
(* characteristic polynomial (X - y)(X - z).                                 *)
(* ------------------------------------------------------------------------- *)
let MAT2_CHARPOLY_OF_TRACE_DET = prove
 (`!(r:B ring) (m:B^2^2) y z.
     ring_matrix r m /\ y IN ring_carrier r /\ z IN ring_carrier r /\
     ring_matrix_trace r m = ring_add r y z /\
     ring_matrix_det r m = ring_mul r y z
     ==> ring_matrix_charpoly r m =
         poly_mul r (poly_sub r (poly_var r one) (poly_const r y))
                    (poly_sub r (poly_var r one) (poly_const r z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `m:B^2^2`;
                 `ring_mat2 (y:B) (ring_0 r) (ring_0 r) z`]
    RING_MATRIX_CHARPOLY_EQ_2) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_MATRIX_TRACE_MAT2;
               RING_MATRIX_DET_MAT2; RING_MUL_LZERO; RING_SUB_RZERO;
               RING_MUL] THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[ring_matrix_charpoly; ring_charpoly; DIMINDEX_2] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_NUMSEG_2 o lhand o snd) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[ARITH_EQ; RING_MAT2_COMPONENT; POLY_CLAUSES] THEN
    ASM_SIMP_TAC[RING_SUB; RING_0; POLY_VAR_UNIV; POLY_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  BETA_TAC THEN
  REWRITE_TAC[ARITH_EQ; RING_MAT2_COMPONENT; POLY_CONST_0; POLY_CLAUSES] THEN
  ASM_SIMP_TAC[RING_SUB_REFL; RING_0; RING_MUL_LZERO; RING_SUB_RZERO; RING_MUL;
               RING_SUB; POLY_VAR_UNIV; POLY_CONST]);;

(* ------------------------------------------------------------------------- *)
(* If a finite field k maps to a field l, then x |-> x^CARD(k) is a ring     *)
(* homomorphism from l to itself.                                            *)
(* ------------------------------------------------------------------------- *)
let FROBENIUS_POWER_HOMOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
     field k /\ FINITE(ring_carrier k) /\ field l /\ ring_homomorphism(k,l) h
     ==> ring_homomorphism(l,l) (\x. ring_pow l x (CARD(ring_carrier k)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` FINITE_FIELD_CARD_CHAR_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_char(l:B ring) = ring_char(k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_SYM THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:A->B` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN
    ASM_MESON_TAC[RING_1; RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime(ring_char(k:A ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier l /\ y IN ring_carrier l
          ==> ring_pow l (ring_add l x y) (CARD(ring_carrier(k:A ring))) =
              ring_add l (ring_pow l x (CARD(ring_carrier k)))
                         (ring_pow l (y:B) (CARD(ring_carrier k)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_char(k:A ring) = ring_char(l:B ring)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC FROBENIUS_ADD_POWER THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char(k:A ring) EXP e = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[RING_POW; RING_POW_ONE; RING_MUL_POW; RING_POW_ZERO] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `ring_neg l x:B`]) THEN
  ASM_SIMP_TAC[RING_NEG; RING_ADD_RNEG; RING_POW_ZERO] THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_ADD_EQ_0; RING_POW; RING_NEG] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* If a finite field k maps by h to a field l and y + z, y z lie in the      *)
(* image of h, then y^CARD(k) is y or z.                                     *)
(* ------------------------------------------------------------------------- *)
let FROBENIUS_QUADRATIC_ROOT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) y z.
     field k /\ FINITE(ring_carrier k) /\ field l /\
     ring_homomorphism(k,l) h /\
     y IN ring_carrier l /\ z IN ring_carrier l /\
     ring_add l y z IN IMAGE h (ring_carrier k) /\
     ring_mul l y z IN IMAGE h (ring_carrier k)
     ==> ring_pow l y (CARD(ring_carrier k)) = y \/
         ring_pow l y (CARD(ring_carrier k)) = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    FINITE_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; IN_ELIM_THM])) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    FROBENIUS_POWER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = CARD(ring_carrier(k:A ring))` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    MESON_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c. a IN ring_carrier l /\ b IN ring_carrier l /\ c IN ring_carrier l
            ==> ring_pow l (ring_add l (ring_mul l a a)
                  (ring_add l (ring_neg l (ring_mul l b a)) c)) q =
                ring_add l (ring_mul l (ring_pow l a q) (ring_pow l a q))
                  (ring_add l (ring_neg l (ring_mul l (ring_pow l b q)
                                                      (ring_pow l a q)))
                              (ring_pow l (c:B) q))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(l,l) (\x:B. ring_pow l x q)` THEN
    REWRITE_TAC[ring_homomorphism] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN BETA_TAC THEN STRIP_TAC THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul l a a IN ring_carrier l /\ ring_mul l b a IN ring_carrier l /\
      ring_neg l (ring_mul l b a) IN ring_carrier l /\
      ring_add l (ring_neg l (ring_mul l b a)) (c:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_NEG]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add l (ring_mul l y y)
      (ring_add l (ring_neg l (ring_mul l (ring_add l y z) y))
                  (ring_mul l y z)) = ring_0 (l:B ring)`
  MP_TAC THENL
   [UNDISCH_TAC `(y:B) IN ring_carrier l` THEN
    UNDISCH_TAC `(z:B) IN ring_carrier l` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x:B. ring_pow l x q`) THEN BETA_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`y:B`; `ring_add l y z:B`; `ring_mul l y z:B`])
    THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_POW_ZERO] THEN
  ABBREV_TAC `w = ring_pow l (y:B) q` THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul l (ring_sub l w y) (ring_sub l w z) = ring_0 (l:B ring)`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `(y:B) IN ring_carrier l` THEN
    UNDISCH_TAC `(z:B) IN ring_carrier l` THEN
    UNDISCH_TAC `(w:B) IN ring_carrier l` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_SUB; RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* An irreducible group module is semisimple.                                *)
(* ------------------------------------------------------------------------- *)
let IRREDUCIBLE_IMP_SEMISIMPLE_GROUP_MODULE = prove
 (`!(r:A ring) (G:K group) (M:B group#(A->B->B)) (act:K->B->B).
     irreducible_group_module r G M act
     ==> semisimple_group_module r G M act`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [irreducible_group_module]) THEN
  ASM_REWRITE_TAC[semisimple_group_module] THEN
  EXISTS_TAC `{group_carrier(FST(M:B group#(A->B->B)))}` THEN
  REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2] THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; PAIR; GROUP_SUM_SING] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                     `SND(M:B group#(A->B->B))`] SUBMODULE_CARRIER) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[group_module]) THEN
      ASM_REWRITE_TAC[PAIR];
      RULE_ASSUM_TAC(REWRITE_RULE[group_module; group_action]) THEN
      ASM_MESON_TAC[]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN EXISTS_TAC `\t:B->bool. (x:B)` THEN
    ASM_REWRITE_TAC[];
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Over an integral domain, an eigenvalue e of the matrix [a b; c d] with    *)
(* a nonzero eigenvector satisfies e^2 - (a + d) e + (a d - b c) = 0.        *)
(* ------------------------------------------------------------------------- *)
let MAT2_EIGENVALUE_QUADRATIC = prove
 (`!(k:A ring) a b c d e (w:A^2).
     integral_domain k /\
     a IN ring_carrier k /\ b IN ring_carrier k /\
     c IN ring_carrier k /\ d IN ring_carrier k /\ e IN ring_carrier k /\
     ring_vector k w /\ ~(w = lambda i. ring_0 k) /\
     ring_matrix_vector_mul k (ring_mat2 a b c d) w =
     (lambda i. ring_mul k e (w$i))
     ==> ring_add k (ring_mul k e e)
           (ring_add k (ring_neg k (ring_mul k (ring_add k a d) e))
              (ring_sub k (ring_mul k a d) (ring_mul k b c))) = ring_0 k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; LAMBDA_BETA; ARITH;
           RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[ring_mat2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[ARITH]) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (free_in `ring_sum:A ring->(num->bool)->(num->A)->A` o concl))) THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  ABBREV_TAC
   `P = ring_add k (ring_mul k e e)
         (ring_add k (ring_neg k (ring_mul k (ring_add k a d) e))
            (ring_sub k (ring_mul k a d) (ring_mul k b c))):A` THEN
  SUBGOAL_THEN `(P:A) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REPEAT(FIRST[MATCH_MP_TAC RING_ADD; MATCH_MP_TAC RING_MUL;
                 MATCH_MP_TAC RING_NEG; MATCH_MP_TAC RING_SUB; CONJ_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul k P ((w:A^2)$1) = ring_0 k /\ ring_mul k P (w$2) = ring_0 k`
  MP_TAC THENL
   [EXPAND_TAC "P" THEN
    UNDISCH_TAC
     `ring_add k (ring_mul k a ((w:A^2)$1)) (ring_mul k b (w$2)) =
      ring_mul k e (w$1)` THEN
    UNDISCH_TAC
     `ring_add k (ring_mul k c ((w:A^2)$1)) (ring_mul k d (w$2)) =
      ring_mul k e (w$2)` THEN
    MAP_EVERY UNDISCH_TAC
     [`(a:A) IN ring_carrier k`; `(b:A) IN ring_carrier k`;
      `(c:A) IN ring_carrier k`; `(d:A) IN ring_carrier k`;
      `(e:A) IN ring_carrier k`; `(w:A^2)$1 IN ring_carrier k`;
      `(w:A^2)$2 IN ring_carrier k`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Over a field, if w is nonzero and w1 v2 = w2 v1, then v = c w for some    *)
(* scalar c.                                                                 *)
(* ------------------------------------------------------------------------- *)
let VEC2_PROPORTIONAL = prove
 (`!(k:A ring) (w:A^2) (v:A^2).
     field k /\ ring_vector k w /\ ring_vector k v /\
     ~(w = lambda i. ring_0 k) /\
     ring_mul k (w$1) (v$2) = ring_mul k (w$2) (v$1)
     ==> ?c. c IN ring_carrier k /\ v = lambda i. ring_mul k c (w$i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; LAMBDA_BETA; ARITH] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `(w:A^2)$1 = ring_0 k` THENL
   [SUBGOAL_THEN `~((w:A^2)$2 = ring_0 k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul k (ring_inv k ((w:A^2)$2)) ((v:A^2)$2)` THEN
    MP_TAC(ISPECL [`k:A ring`; `(w:A^2)$2`] FIELD_MUL_LINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [REPEAT(FIRST[MATCH_MP_TAC RING_MUL; MATCH_MP_TAC RING_INV; CONJ_TAC]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k ((w:A^2)$2) IN ring_carrier k` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_mul k (ring_inv k ((w:A^2)$2)) (w$2) = ring_1 k`;
      `ring_inv k ((w:A^2)$2) IN ring_carrier k`;
      `(w:A^2)$1 = ring_0 k`;
      `ring_mul k ((w:A^2)$1) ((v:A^2)$2) = ring_mul k (w$2) (v$1)`;
      `(w:A^2)$1 IN ring_carrier k`; `(w:A^2)$2 IN ring_carrier k`;
      `(v:A^2)$1 IN ring_carrier k`; `(v:A^2)$2 IN ring_carrier k`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    SPEC_TAC(`ring_inv k ((w:A^2)$2)`,`u:A`) THEN RING_TAC;
    EXISTS_TAC `ring_mul k (ring_inv k ((w:A^2)$1)) ((v:A^2)$1)` THEN
    MP_TAC(ISPECL [`k:A ring`; `(w:A^2)$1`] FIELD_MUL_LINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [REPEAT(FIRST[MATCH_MP_TAC RING_MUL; MATCH_MP_TAC RING_INV; CONJ_TAC]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k ((w:A^2)$1) IN ring_carrier k` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_mul k (ring_inv k ((w:A^2)$1)) (w$1) = ring_1 k`;
      `ring_inv k ((w:A^2)$1) IN ring_carrier k`;
      `ring_mul k ((w:A^2)$1) ((v:A^2)$2) = ring_mul k (w$2) (v$1)`;
      `(w:A^2)$1 IN ring_carrier k`; `(w:A^2)$2 IN ring_carrier k`;
      `(v:A^2)$1 IN ring_carrier k`; `(v:A^2)$2 IN ring_carrier k`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    SPEC_TAC(`ring_inv k ((w:A^2)$1)`,`u:A`) THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Over a field, if w1 v2 <> w2 v1, every 2-vector x is a w + b v.           *)
(* ------------------------------------------------------------------------- *)
let VEC2_CRAMER = prove
 (`!(k:A ring) (w:A^2) (v:A^2) (x:A^2).
     field k /\ ring_vector k w /\ ring_vector k v /\ ring_vector k x /\
     ~(ring_mul k (w$1) (v$2) = ring_mul k (w$2) (v$1))
     ==> ?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
               x = lambda i. ring_add k (ring_mul k a (w$i))
                                        (ring_mul k b (v$i))`,
  let rmem = REPEAT(FIRST[MATCH_MP_TAC RING_ADD; MATCH_MP_TAC RING_MUL;
                          MATCH_MP_TAC RING_SUB; MATCH_MP_TAC RING_NEG;
                          MATCH_MP_TAC RING_INV; CONJ_TAC]) THEN
             ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?d:A. d IN ring_carrier k /\ ~(d = ring_0 k) /\
          ring_sub k (ring_mul k ((w:A^2)$1) ((v:A^2)$2))
                     (ring_mul k (w$2) (v$1)) = d`
  (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `ring_sub k (ring_mul k ((w:A^2)$1) ((v:A^2)$2))
                           (ring_mul k (w$2) (v$1))` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL [rmem; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_mul k ((w:A^2)$1) ((v:A^2)$2)`;
                   `ring_mul k ((w:A^2)$2) ((v:A^2)$1)`] RING_SUB_EQ_0) THEN
    ANTS_TAC THENL [rmem; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`] FIELD_MUL_LINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv k (d:A) IN ring_carrier k` ASSUME_TAC THENL
   [rmem; ALL_TAC] THEN
  EXISTS_TAC `ring_mul k (ring_inv k d)
               (ring_sub k (ring_mul k ((x:A^2)$1) ((v:A^2)$2))
                           (ring_mul k (x$2) (v$1))):A` THEN
  EXISTS_TAC `ring_mul k (ring_inv k d)
               (ring_sub k (ring_mul k ((w:A^2)$1) ((x:A^2)$2))
                           (ring_mul k (w$2) (x$1))):A` THEN
  CONJ_TAC THENL [rmem; ALL_TAC] THEN CONJ_TAC THENL [rmem; ALL_TAC] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; LAMBDA_BETA; ARITH] THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_mul k (ring_inv k (d:A)) d = ring_1 k`;
    `ring_sub k (ring_mul k ((w:A^2)$1) ((v:A^2)$2))
                (ring_mul k (w$2) (v$1)) = d`;
    `ring_inv k (d:A) IN ring_carrier k`; `(d:A) IN ring_carrier k`;
    `(w:A^2)$1 IN ring_carrier k`; `(w:A^2)$2 IN ring_carrier k`;
    `(v:A^2)$1 IN ring_carrier k`; `(v:A^2)$2 IN ring_carrier k`;
    `(x:A^2)$1 IN ring_carrier k`; `(x:A^2)$2 IN ring_carrier k`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  SPEC_TAC(`ring_inv k (d:A)`,`u:A`) THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism rho into GL_N(l) makes the column vectors l^N a group      *)
(* module by matrix multiplication.                                          *)
(* ------------------------------------------------------------------------- *)
let RING_VECTOR_MODULE_GROUP_MODULE = prove
 (`!(l:B ring) (G:K group) (rho:K->B^N^N).
        group_homomorphism(G,general_linear_group l) rho
        ==> group_module l G (ring_vector_module l)
              (\g. ring_matrix_vector_mul l (rho g))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G ==> ring_matrix l ((rho:K->B^N^N) g)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE (rho:K->B^N^N) (group_carrier G) SUBSET
      group_carrier(general_linear_group l)` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM]
      THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_module; MODULE_RING_VECTOR_MODULE] THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_vector_module; RING_VECTOR_GROUP] THEN
    REWRITE_TAC[group_action; IN_ELIM_THM; RING_VECTOR_MATRIX_VECTOR_MUL] THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_VECTOR_MUL_1;
                 RING_MATRIX_VECTOR_MUL_ASSOC];
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* A representation rho : G -> GL_2(k) over a field is irreducible on k^2    *)
(* if some rho g0 has no eigenvector with eigenvalue in k.                   *)
(* ------------------------------------------------------------------------- *)
let IRREDUCIBLE_MAT2_NO_EIGENVECTOR = prove
 (`!(k:A ring) (G:K group) (rho:K->A^2^2) g0.
     field k /\ group_homomorphism(G,general_linear_group k) rho /\
     g0 IN group_carrier G /\
     (!w c. ring_vector k w /\ ~(w = lambda i. ring_0 k) /\
            c IN ring_carrier k
            ==> ~(ring_matrix_vector_mul k (rho g0) w =
                  lambda i. ring_mul k c (w$i)))
     ==> irreducible_group_module k G (ring_vector_module k)
           (\g. ring_matrix_vector_mul k (rho g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[irreducible_group_module] THEN
  ASM_SIMP_TAC[RING_VECTOR_MODULE_GROUP_MODULE] THEN
  REWRITE_TAC[ring_vector_module; FST; RING_VECTOR_GROUP; trivial_group] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_SING; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `(lambda i. ring_1 k):A^2`) THEN
    SIMP_TAC[ring_vector; CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2;
             ARITH; RING_1] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  X_GEN_TAC `s:A^2->bool` THEN
  REWRITE_TAC[group_submodule; submodule; subgroup_of; RING_VECTOR_GROUP;
              SUBSET; IN_ELIM_THM] THEN
  BETA_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `?w:A^2. w IN s /\ ~(w = lambda i. ring_0 k)` THENL
   [DISJ2_TAC;
    DISJ1_TAC THEN REWRITE_TAC[EXTENSION; IN_SING] THEN ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A^2` THEN
  EQ_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `ring_matrix_vector_mul k ((rho:K->A^2^2) g0) w IN s`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `v = ring_matrix_vector_mul k ((rho:K->A^2^2) g0) w` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_vector k (w:A^2) /\ ring_vector k (v:A^2)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_mul k ((w:A^2)$1) ((v:A^2)$2) = ring_mul k (w$2) (v$1))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A^2`; `v:A^2`] VEC2_PROPORTIONAL) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A^2`; `v:A^2`; `x:A^2`] VEC2_CRAMER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(x:A^2) = lambda i. ring_add k
       (((lambda j. ring_mul k a ((w:A^2)$j)):A^2)$i)
       (((lambda j. ring_mul k b ((v:A^2)$j)):A^2)$i)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A group submodule whose elements are all scalar multiples of one of its   *)
(* nonzero elements is irreducible.                                          *)
(* ------------------------------------------------------------------------- *)
let IRREDUCIBLE_GROUP_SUBMODULE_LINE = prove
 (`!(r:A ring) (G:K group) (V:B group) (e:A->B->B) (act:K->B->B) s.
     group_module r G (V,e) act /\ group_submodule r G (V,e) act s /\
     (?u. u IN s /\ ~(u = group_id V)) /\
     (!u v. u IN s /\ v IN s /\ ~(u = group_id V)
            ==> ?c. c IN ring_carrier r /\ v = e c u)
     ==> irreducible_group_module r G (subgroup_generated V s,e) act`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:B->bool) subgroup_of V` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[group_submodule; submodule]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[irreducible_group_module; FST] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V:B group,(e:A->B->B))`;
                   `act:K->B->B`; `s:B->bool`]
      GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
    ASM_REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
  ASM_SIMP_TAC[trivial_group; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_SING] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `t:B->bool` THEN ASM_SIMP_TAC[GROUP_SUBMODULE_OF_SUBMODULE] THEN
  REWRITE_TAC[group_submodule; submodule; subgroup_of] THEN STRIP_TAC THEN
  ASM_CASES_TAC `?u:B. u IN t /\ ~(u = group_id V)` THENL
   [DISJ2_TAC THEN FIRST_X_ASSUM(X_CHOOSE_THEN `u':B` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `v:B` THEN
    EQ_TAC THENL [ASM_SMT_TAC[SUBSET]; DISCH_TAC] THEN
    SUBGOAL_THEN `?c:A. c IN ring_carrier r /\ (v:B) = (e:A->B->B) c (u':B)`
    (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET]; ASM_MESON_TAC[]];
    DISJ1_TAC THEN REWRITE_TAC[EXTENSION; IN_SING] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For a diagonal representation rho : G -> GL_2(k) over a field, each       *)
(* coordinate line {v | v$i = 0} (i = 1, 2) is an irreducible submodule.     *)
(* ------------------------------------------------------------------------- *)
let MAT2_DIAGONAL_LINE = prove
 (`!(k:A ring) (G:K group) (rho:K->A^2^2) i.
     field k /\ group_homomorphism(G,general_linear_group k) rho /\
     (!g. g IN group_carrier G
          ==> (rho g)$1$2 = ring_0 k /\ (rho g)$2$1 = ring_0 k) /\
     (i = 1 \/ i = 2)
     ==> group_submodule k G (ring_vector_module k)
           (\g. ring_matrix_vector_mul k (rho g))
           {v:A^2 | ring_vector k v /\ v$i = ring_0 k} /\
         irreducible_group_module k G
           (subgroup_generated (FST(ring_vector_module k))
              {v:A^2 | ring_vector k v /\ v$i = ring_0 k},
            SND(ring_vector_module k))
           (\g. ring_matrix_vector_mul k (rho g))`,
  let ent = prove
   (`!(l:B ring) (m:B^2^2).
        ring_matrix l m <=>
        m$1$1 IN ring_carrier l /\ m$1$2 IN ring_carrier l /\
        m$2$1 IN ring_carrier l /\ m$2$2 IN ring_carrier l`,
    REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
    REWRITE_TAC[RING_MATRIX_MAT2]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `1 <= i /\ i <= dimindex(:2)` ASSUME_TAC THENL
   [REWRITE_TAC[DIMINDEX_2] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G ==> ring_matrix k ((rho:K->A^2^2) g)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g (x:A^2). g IN group_carrier G /\ ring_vector k x
                ==> ring_matrix_vector_mul k ((rho:K->A^2^2) g) x =
                    lambda j. ring_mul k ((rho g)$j$j) (x$j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix k ((rho:K->A^2^2) g)` MP_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[ent] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `((rho:K->A^2^2) g)$1$2 = ring_0 k /\ (rho g)$2$1 = ring_0 k`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector; DIMINDEX_2; FORALL_1_2]) THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; LAMBDA_BETA; ARITH;
             RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
    ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; RING_0; RING_MUL_LZERO; RING_ADD_LZERO;
                 RING_ADD_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `rho:K->A^2^2`]
    RING_VECTOR_MODULE_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_submodule k G (ring_vector_module k)
      (\g. ring_matrix_vector_mul k ((rho:K->A^2^2) g))
      {v:A^2 | ring_vector k v /\ v$i = ring_0 k}`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_submodule; submodule; subgroup_of; ring_vector_module;
                RING_VECTOR_GROUP; SUBSET; IN_ELIM_THM] THEN
    BETA_TAC THEN
    ASM_SIMP_TAC[ring_vector; LAMBDA_BETA; RING_0; RING_NEG; RING_ADD;
                 RING_MUL; RING_NEG_0; RING_ADD_LZERO; RING_MUL_RZERO] THEN
    REPEAT STRIP_TAC THEN
    (SUBGOAL_THEN
      `!j. 1 <= j /\ j <= dimindex(:2)
           ==> ((rho:K->A^2^2) g)$j$j IN ring_carrier k`
     ASSUME_TAC THENL
      [REWRITE_TAC[DIMINDEX_2; FORALL_1_2] THEN ASM_SMT_TAC[ent];
       ALL_TAC]) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[ring_vector_module; FST; SND] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC IRREDUCIBLE_GROUP_SUBMODULE_LINE THEN
  ASM_REWRITE_TAC[RING_VECTOR_GROUP; IN_ELIM_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `(lambda j. if j = i then ring_0 k else ring_1 k):A^2` THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
      check (is_disj o concl)) THEN
    SIMP_TAC[ring_vector; CART_EQ; DIMINDEX_2; FORALL_1_2; LAMBDA_BETA;
             ARITH; RING_0; RING_1] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    MAP_EVERY X_GEN_TAC [`u:A^2`; `v:A^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A^2`; `v:A^2`] VEC2_PROPORTIONAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
        check (is_disj o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_vector; DIMINDEX_2; FORALL_1_2]) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO];
      ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A diagonal representation rho : G -> GL_2(k) over a field is              *)
(* semisimple on k^2.                                                        *)
(* ------------------------------------------------------------------------- *)
let SEMISIMPLE_MAT2_DIAGONAL = prove
 (`!(k:A ring) (G:K group) (rho:K->A^2^2).
     field k /\ group_homomorphism(G,general_linear_group k) rho /\
     (!g. g IN group_carrier G
          ==> (rho g)$1$2 = ring_0 k /\ (rho g)$2$1 = ring_0 k)
     ==> semisimple_group_module k G (ring_vector_module k)
           (\g. ring_matrix_vector_mul k (rho g))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `rho:K->A^2^2`; `1`]
    MAT2_DIAGONAL_LINE) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `rho:K->A^2^2`; `2`]
    MAT2_DIAGONAL_LINE) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  ABBREV_TAC `L1 = {v:A^2 | ring_vector k v /\ v$2 = ring_0 k}` THEN
  ABBREV_TAC `L2 = {v:A^2 | ring_vector k v /\ v$1 = ring_0 k}` THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[semisimple_group_module] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_VECTOR_MODULE_GROUP_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `{L1:A^2->bool, L2}` THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
  SUBGOAL_THEN `~(L1:A^2->bool = L2)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L1"; "L2"] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `(lambda j. if j = 1 then ring_1 k
                                         else ring_0 k):A^2`) THEN
    SIMP_TAC[ring_vector; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH;
             RING_0; RING_1] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y L1 IN group_carrier(ring_vector_group k) /\
        y L2 IN group_carrier(ring_vector_group k)
        ==> group_sum (ring_vector_group k) {L1:A^2->bool, L2} y =
            group_mul (ring_vector_group k) (y L1) (y L2:A^2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
      lhand o snd) THEN
    REWRITE_TAC[ABELIAN_RING_VECTOR_GROUP] THEN ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{L2:A^2->bool}` THEN
      REWRITE_TAC[FINITE_SING] THEN SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[IN_SING; GROUP_SUM_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!v:A^2. v IN L1 <=> v$1 IN ring_carrier k /\ v$2 IN ring_carrier k /\
                         v$2 = ring_0 k) /\
    (!v:A^2. v IN L2 <=> v$1 IN ring_carrier k /\ v$2 IN ring_carrier k /\
                         v$1 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L1"; "L2"] THEN
    REWRITE_TAC[IN_ELIM_THM; ring_vector; DIMINDEX_2; FORALL_1_2; CONJ_ASSOC];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_VECTOR_GROUP; IN_ELIM_THM]) THEN
  RULE_ASSUM_TAC(BETA_RULE) THEN
  REWRITE_TAC[ring_vector_module; FST; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A^2` THEN DISCH_TAC THEN
    EXISTS_TAC `\t:A^2->bool.
      if t = L1 then (lambda j. if j = 1 then (x:A^2)$1 else ring_0 k):A^2
      else (lambda j. if j = 2 then x$2 else ring_0 k)` THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector; DIMINDEX_2; FORALL_1_2]) THEN
    ASM_SIMP_TAC[ring_vector; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH;
                 RING_0] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH] THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO];
    X_GEN_TAC `y:(A^2->bool)->A^2` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `group_sum (ring_vector_group (k:A ring)) {L1:A^2->bool, L2}
        (y:(A^2->bool)->A^2) = (lambda i. ring_0 k):A^2` THEN
    ASM_SIMP_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH] THEN
    ASM_SIMP_TAC[RING_0; RING_ADD_LZERO; RING_ADD_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Let chi1, chi2 : G -> l^* be characters whose sums and products lie in    *)
(* the image of a finite field k. If chi1 g0 is not in that image for one    *)
(* g0, then chi1(g)^CARD(k) = chi2(g) for every g.                           *)
(* ------------------------------------------------------------------------- *)
let FROBENIUS_CHARACTER_CONJUGATE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (G:K group) (chi1:K->B) (chi2:K->B) g0.
     field k /\ FINITE(ring_carrier k) /\ field l /\
     ring_homomorphism(k,l) h /\
     group_homomorphism(G,unit_group l) chi1 /\
     group_homomorphism(G,unit_group l) chi2 /\
     (!g. g IN group_carrier G
          ==> ring_add l (chi1 g) (chi2 g) IN IMAGE h (ring_carrier k)) /\
     (!g. g IN group_carrier G
          ==> ring_mul l (chi1 g) (chi2 g) IN IMAGE h (ring_carrier k)) /\
     g0 IN group_carrier G /\ ~(chi1 g0 IN IMAGE h (ring_carrier k))
     ==> !g. g IN group_carrier G
             ==> ring_pow l (chi1 g) (CARD(ring_carrier k)) = chi2 g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(G:K group)
        ==> (chi1:K->B) g IN ring_carrier l /\ ~(chi1 g = ring_0 l) /\
            (chi2:K->B) g IN ring_carrier l /\ ~(chi2 g = ring_0 l) /\
            (!g'. g' IN group_carrier G
                  ==> chi1(group_mul G g g') = ring_mul l (chi1 g) (chi1 g') /\
                      chi2(group_mul G g g') = ring_mul l (chi2 g) (chi2 g'))`
  (LABEL_TAC "H1") THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    UNDISCH_TAC `group_homomorphism(G,unit_group l) (chi1:K->B)` THEN
    UNDISCH_TAC `group_homomorphism(G,unit_group l) (chi2:K->B)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier l /\
         ring_pow l x (CARD(ring_carrier(k:A ring))) = x} =
    IMAGE (h:A->B) (ring_carrier k)`
  (LABEL_TAC "IM") THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FINITE_FIELD_HOMOMORPHISM_IMAGE THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(G:K group) /\
        ~((chi1:K->B) g IN IMAGE (h:A->B) (ring_carrier k))
        ==> ring_pow l (chi1 g) (CARD(ring_carrier(k:A ring))) = chi2 g`
  (LABEL_TAC "H2") THENL
   [X_GEN_TAC `g:K` THEN STRIP_TAC THEN
    USE_THEN "H1" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(g:K) IN group_carrier G`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(chi1:K->B) g`;
                   `(chi2:K->B) g`] FROBENIUS_QUADRATIC_ROOT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    UNDISCH_TAC `~((chi1:K->B) g IN IMAGE (h:A->B) (ring_carrier k))` THEN
    USE_THEN "IM" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    FROBENIUS_POWER_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN BETA_TAC THEN
  STRIP_TAC THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(chi1:K->B) g IN IMAGE (h:A->B) (ring_carrier k)` THENL
   [ALL_TAC; USE_THEN "H2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `group_mul G g (g0:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  USE_THEN "H1" (STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(g0:K) IN group_carrier G`)) THEN
  USE_THEN "H1" (STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(g:K) IN group_carrier G`)) THEN
  SUBGOAL_THEN
   `(chi1:K->B)(group_mul G g g0) = ring_mul l (chi1 g) (chi1 g0) /\
    (chi2:K->B)(group_mul G g g0) = ring_mul l (chi2 g) (chi2 g0)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l ((chi1:K->B) g) (CARD(ring_carrier(k:A ring))) = chi1 g`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(chi1:K->B) g IN IMAGE (h:A->B) (ring_carrier k)` THEN
    USE_THEN "IM" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_pow l ((chi1:K->B) g0) (CARD(ring_carrier(k:A ring))) = chi1 g0)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `~((chi1:K->B) g0 IN IMAGE (h:A->B) (ring_carrier k))` THEN
    USE_THEN "IM" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l ((chi1:K->B) g0) (CARD(ring_carrier(k:A ring))) = chi2 g0`
  ASSUME_TAC THENL
   [USE_THEN "H2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l ((chi1:K->B)(group_mul G g g0)) (CARD(ring_carrier(k:A ring))) =
    (chi2:K->B)(group_mul G g g0)`
  MP_TAC THENL
   [USE_THEN "H2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "IM" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_ELIM_THM; DE_MORGAN_THM] THEN
    DISJ2_TAC THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_pow l ((chi1:K->B) g0) (CARD(ring_carrier(k:A ring))) =
        chi1 g0)` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPEC `l:B ring` INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
    EXISTS_TAC `(chi1:K->B) g` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `l:B ring` INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
  EXISTS_TAC `(chi2:K->B) g0` THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* If rho : G -> M_2(k) maps under h : k -> l to a multiplicative M with     *)
(* trace chi1 + chi2 and determinant chi1 chi2, and M g = 1 when             *)
(* chi1 g = chi2 g = 1, then rho is a homomorphism into GL_2(k), rho g = 1   *)
(* there, and the image of rho g has polynomial (X - chi1 g)(X - chi2 g).    *)
(* ------------------------------------------------------------------------- *)
let GL2_REP_OF_MAPPED_MATRICES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (G:K group) (chi1:K->B) (chi2:K->B)
    (rho:K->A^2^2) (M:K->B^2^2).
     field k /\ field l /\ ring_homomorphism(k,l) h /\
     group_homomorphism(G,unit_group l) chi1 /\
     group_homomorphism(G,unit_group l) chi2 /\
     (!g. g IN group_carrier G
          ==> ring_matrix k (rho g) /\ ring_matrix_map h (rho g) = M g /\
              ring_matrix_trace l (M g) = ring_add l (chi1 g) (chi2 g) /\
              ring_matrix_det l (M g) = ring_mul l (chi1 g) (chi2 g)) /\
     (!g g'. g IN group_carrier G /\ g' IN group_carrier G
             ==> M(group_mul G g g') = ring_matrix_mul l (M g) (M g')) /\
     (!g. g IN group_carrier G /\ chi1 g = ring_1 l /\ chi2 g = ring_1 l
          ==> M g = ring_matrix_1 l)
     ==> group_homomorphism(G,general_linear_group k) rho /\
         (!g. g IN group_carrier G /\ chi1 g = ring_1 l /\ chi2 g = ring_1 l
              ==> rho g = ring_matrix_1 k) /\
         (!g. g IN group_carrier G
              ==> ring_matrix_charpoly l (ring_matrix_map h (rho g)) =
                  poly_mul l
                    (poly_sub l (poly_var l one) (poly_const l (chi1 g)))
                    (poly_sub l (poly_var l one) (poly_const l (chi2 g))))`,
  INTRO_TAC "!k l h G chi1 chi2 rho M; fk fl hh c1 c2 R MM I" THEN
  SUBGOAL_THEN `ring_monomorphism(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(G:K group)
        ==> (chi1:K->B) g IN ring_carrier l /\ ~(chi1 g = ring_0 l) /\
            (chi2:K->B) g IN ring_carrier l /\ ~(chi2 g = ring_0 l)`
  (LABEL_TAC "U") THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    UNDISCH_TAC `group_homomorphism(G,unit_group l) (chi1:K->B)` THEN
    UNDISCH_TAC `group_homomorphism(G,unit_group l) (chi2:K->B)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(k:A ring,l:B ring) h` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      USE_THEN "R" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(g:K) IN group_carrier G`)) THEN
      USE_THEN "U" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(g:K) IN group_carrier G`)) THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_MATRIX_DET] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(rho:K->A^2^2) g`]
        RING_MATRIX_DET_MAP) THEN
      ASM_SIMP_TAC[ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                     RING_HOMOMORPHISM_0;
                   FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0];
      MAP_EVERY X_GEN_TAC [`g:K`; `g':K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `group_mul G g (g':K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      USE_THEN "R" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(g:K) IN group_carrier G`)) THEN
      USE_THEN "R" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(g':K) IN group_carrier G`)) THEN
      USE_THEN "R" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `group_mul G g (g':K) IN group_carrier G`)) THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        RING_MATRIX_MAP_INJECTIVE) THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL;
                   ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                     RING_MATRIX_MAP_MUL]];
    X_GEN_TAC `g:K` THEN STRIP_TAC THEN
    USE_THEN "R" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(g:K) IN group_carrier G`)) THEN
    USE_THEN "I" (MP_TAC o SPEC `g:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_MATRIX_MAP_INJECTIVE) THEN
    ASM_SIMP_TAC[RING_MATRIX_1;
                 ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_MATRIX_MAP_1];
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    USE_THEN "R" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(g:K) IN group_carrier G`)) THEN
    USE_THEN "U" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(g:K) IN group_carrier G`)) THEN
    SUBGOAL_THEN `ring_matrix l ((M:K->B^2^2) g)` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_matrix_map (h:A->B) ((rho:K->A^2^2) g) = M g` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MAT2_CHARPOLY_OF_TRACE_DET THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* In an integral domain, if x0 <> x1 and u + v x = u' + v' x for x = x0     *)
(* and x = x1, then u = u' and v = v'.                                       *)
(* ------------------------------------------------------------------------- *)
let INTEGRAL_DOMAIN_AFFINE_COORDS_UNIQUE = prove
 (`!(l:B ring) x0 x1 u v u' v'.
     integral_domain l /\
     x0 IN ring_carrier l /\ x1 IN ring_carrier l /\ ~(x0 = x1) /\
     u IN ring_carrier l /\ v IN ring_carrier l /\
     u' IN ring_carrier l /\ v' IN ring_carrier l /\
     ring_add l u (ring_mul l v x0) = ring_add l u' (ring_mul l v' x0) /\
     ring_add l u (ring_mul l v x1) = ring_add l u' (ring_mul l v' x1)
     ==> u = u' /\ v = v'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `v:B = v'` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul l (ring_sub l v v') (ring_sub l x0 x1) = ring_0 (l:B ring)`
    MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`ring_add (l:B ring) u (ring_mul l v x1) = ring_add l u' (ring_mul l v'
         x1)`;
        `ring_add (l:B ring) u (ring_mul l v x0) = ring_add l u' (ring_mul l v'
          x0)`;
        `(v':B) IN ring_carrier l`; `(u':B) IN ring_carrier l`;
        `(v:B) IN ring_carrier l`; `(u:B) IN ring_carrier l`;
        `(x1:B) IN ring_carrier l`; `(x0:B) IN ring_carrier l`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_SUB_EQ_0]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_add (l:B ring) u (ring_mul l v x0) =
    ring_add l u' (ring_mul l v' x0)` THEN
  ASM_SIMP_TAC[RING_ADD_RCANCEL; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* If the CARD(k)-th power map swaps x0 <> x1 and swaps y and z, then        *)
(* y = h a + h b x0 and z = h a + h b x1 for some a, b in k.                 *)
(* ------------------------------------------------------------------------- *)
let FROBENIUS_CONJUGATE_PAIR_COORDS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) x0 x1 y z.
     field k /\ FINITE(ring_carrier k) /\ field l /\
     ring_homomorphism(k,l) h /\
     x0 IN ring_carrier l /\ x1 IN ring_carrier l /\ ~(x0 = x1) /\
     y IN ring_carrier l /\ z IN ring_carrier l /\
     ring_pow l x0 (CARD(ring_carrier k)) = x1 /\
     ring_pow l x1 (CARD(ring_carrier k)) = x0 /\
     ring_pow l y (CARD(ring_carrier k)) = z /\
     ring_pow l z (CARD(ring_carrier k)) = y
     ==> ?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
               y = ring_add l (h a) (ring_mul l (h b) x0) /\
               z = ring_add l (h a) (ring_mul l (h b) x1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((x1:B) = x0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier l /\
         ring_pow l x (CARD(ring_carrier(k:A ring))) = x} =
    IMAGE (h:A->B) (ring_carrier k)`
  (LABEL_TAC "IM") THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FINITE_FIELD_HOMOMORPHISM_IMAGE THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    FROBENIUS_POWER_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN BETA_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?b. b IN ring_carrier l /\
        ring_add l (ring_mul l b x0) z = ring_add l (ring_mul l b x1) (y:B)`
  (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `ring_mul l (ring_sub l y z) (ring_inv l (ring_sub l x0 x1)):B` THEN
    MP_TAC(ISPECL [`l:B ring`; `ring_sub l x0 x1:B`] FIELD_MUL_LINV) THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_INV; RING_SUB_EQ_0] THEN
    MP_TAC(ISPECL [`l:B ring`; `ring_sub l x0 x1:B`] RING_INV) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    SPEC_TAC(`ring_inv l (ring_sub l x0 x1):B`,`i:B`) THEN
    MAP_EVERY UNDISCH_TAC
     [`(z:B) IN ring_carrier l`; `(y:B) IN ring_carrier l`;
      `(x1:B) IN ring_carrier l`; `(x0:B) IN ring_carrier l`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_mul l i (ring_sub l x0 x1) = ring_1 (l:B ring)`;
      `(i:B) IN ring_carrier l`;
      `(z:B) IN ring_carrier l`; `(y:B) IN ring_carrier l`;
      `(x1:B) IN ring_carrier l`; `(x0:B) IN ring_carrier l`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add l (ring_mul l (ring_pow l b (CARD(ring_carrier(k:A ring)))) x1)
      (y:B) =
    ring_add l (ring_mul l (ring_pow l b (CARD(ring_carrier k))) x0) z`
  ASSUME_TAC THENL
   [MP_TAC(AP_TERM `\x:B. ring_pow l x (CARD(ring_carrier(k:A ring)))`
     (ASSUME `ring_add l (ring_mul l b x0) z =
              ring_add l (ring_mul l b x1) (y:B)`)) THEN
    BETA_TAC THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l b (CARD(ring_carrier(k:A ring))) = (b:B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `l:B ring` INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
    EXISTS_TAC `ring_sub l x1 x0:B` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB; RING_SUB_EQ_0;
                 RING_POW] THEN
    MP_TAC(MATCH_MP (ISPECL [`l:B ring`; `b:B`;
                             `CARD(ring_carrier(k:A ring))`] RING_POW)
      (ASSUME `(b:B) IN ring_carrier l`)) THEN
    UNDISCH_TAC
     `ring_add l (ring_mul l (ring_pow l b (CARD(ring_carrier(k:A ring))))
        x1) (y:B) =
      ring_add l (ring_mul l (ring_pow l b (CARD(ring_carrier k))) x0) z` THEN
    SPEC_TAC(`ring_pow l b (CARD(ring_carrier(k:A ring))):B`,`fb:B`) THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_add l (ring_mul l b x0) z = ring_add l (ring_mul l b x1) (y:B)`;
      `(b:B) IN ring_carrier l`;
      `(z:B) IN ring_carrier l`; `(y:B) IN ring_carrier l`;
      `(x1:B) IN ring_carrier l`; `(x0:B) IN ring_carrier l`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_add l (ring_mul l fb x1) (y:B) =
       ring_add l (ring_mul l fb x0) z`;
      `ring_add l (ring_mul l b x0) z = ring_add l (ring_mul l b x1) (y:B)`;
      `(fb:B) IN ring_carrier l`; `(b:B) IN ring_carrier l`;
      `(z:B) IN ring_carrier l`; `(y:B) IN ring_carrier l`;
      `(x1:B) IN ring_carrier l`; `(x0:B) IN ring_carrier l`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a. a IN ring_carrier l /\ ring_add l a (ring_mul l b x0) = (y:B)`
  (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `ring_sub l y (ring_mul l b x0):B` THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
    MAP_EVERY UNDISCH_TAC
     [`(b:B) IN ring_carrier l`; `(y:B) IN ring_carrier l`;
      `(x0:B) IN ring_carrier l`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add l a (ring_mul l b x1) = (z:B)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_add l a (ring_mul l b x0) = (y:B)`;
      `ring_add l (ring_mul l b x0) z = ring_add l (ring_mul l b x1) (y:B)`;
      `(a:B) IN ring_carrier l`; `(b:B) IN ring_carrier l`;
      `(z:B) IN ring_carrier l`; `(y:B) IN ring_carrier l`;
      `(x1:B) IN ring_carrier l`; `(x0:B) IN ring_carrier l`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l a (CARD(ring_carrier(k:A ring))) = (a:B)`
  ASSUME_TAC THENL
   [MP_TAC(AP_TERM `\x:B. ring_pow l x (CARD(ring_carrier(k:A ring)))`
     (ASSUME `ring_add l a (ring_mul l b x0) = (y:B)`)) THEN
    BETA_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(MATCH_MP (ISPECL [`l:B ring`; `a:B`;
                             `CARD(ring_carrier(k:A ring))`] RING_POW)
      (ASSUME `(a:B) IN ring_carrier l`)) THEN
    SPEC_TAC(`ring_pow l a (CARD(ring_carrier(k:A ring))):B`,`fa:B`) THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_add l a (ring_mul l b x1) = (z:B)`;
      `(a:B) IN ring_carrier l`; `(b:B) IN ring_carrier l`;
      `(z:B) IN ring_carrier l`; `(x1:B) IN ring_carrier l`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_add l fa (ring_mul l b x1) = (z:B)`;
      `ring_add l a (ring_mul l b x1) = (z:B)`;
      `(fa:B) IN ring_carrier l`;
      `(a:B) IN ring_carrier l`; `(b:B) IN ring_carrier l`;
      `(z:B) IN ring_carrier l`; `(x1:B) IN ring_carrier l`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:B) IN IMAGE (h:A->B) (ring_carrier k) /\
    (b:B) IN IMAGE (h:A->B) (ring_carrier k)`
  MP_TAC THENL
   [USE_THEN "IM" (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `b0:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`a0:A`; `b0:A`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_add l a (ring_mul l b x1) = (z:B)` THEN
  UNDISCH_TAC `ring_add l a (ring_mul l b x0) = (y:B)` THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Semisimple residual representation of two characters: let k be a finite   *)
(* field with a ring homomorphism h into a field l, and chi1, chi2 : G ->    *)
(* l^* characters whose sums and products take values in the image of h.     *)
(* Then there is a semisimple rho : G -> GL_2(k) with rho g = 1 whenever     *)
(* chi1 g = chi2 g = 1 and whose characteristic polynomials over l are (X -  *)
(* chi1 g)(X - chi2 g). If chi1 takes values in the image of h, rho is       *)
(* diagonal; otherwise chi2 = chi1^CARD(k) and rho is irreducible, in the    *)
(* basis {1, x0} of l over k where x0 = chi1 g0 is not in that image.        *)
(* ------------------------------------------------------------------------- *)
let DS_SEMISIMPLE_REP_OF_CHARACTERS =
  let DS_CASE_B_NO_EIGENVECTOR = prove
   (`!(k:A ring) (l:B ring) (h:A->B) x0 x1 a0 b0 p0 s0.
       field k /\ field l /\ ring_homomorphism(k,l) h /\
       x0 IN ring_carrier l /\ x1 IN ring_carrier l /\
       ~(x0 IN IMAGE h (ring_carrier k)) /\
       a0 IN ring_carrier k /\ b0 IN ring_carrier k /\
       p0 IN ring_carrier k /\ s0 IN ring_carrier k /\
       h a0 = ring_0 l /\ h b0 = ring_1 l /\
       h p0 = ring_mul l x0 x1 /\ h s0 = ring_add l x0 x1
       ==> !w c. ring_vector k w /\ ~(w = lambda i. ring_0 k) /\
                 c IN ring_carrier k
                 ==> ~(ring_matrix_vector_mul k
                        (ring_mat2 a0 (ring_neg k (ring_mul k p0 b0)) b0
                           (ring_add k a0 (ring_mul k s0 b0))) w =
                       lambda i. ring_mul k c (w$i))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a0:A`; `ring_neg k (ring_mul k p0 b0):A`;
                   `b0:A`; `ring_add k a0 (ring_mul k s0 b0):A`; `c:A`;
                   `w:A^2`] MAT2_EIGENVALUE_QUADRATIC) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_NEG; RING_MUL; RING_ADD] THEN
    MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_NEG; RING_SUB]; ALL_TAC])
     [`ring_mul k (s0:A) b0 IN ring_carrier k`;
      `ring_add k (a0:A) (ring_mul k (s0:A) b0) IN ring_carrier k`;
      `ring_add k (a0:A) (ring_add k (a0:A) (ring_mul k (s0:A) b0)) IN
        ring_carrier k`;
      `ring_mul k (p0:A) b0 IN ring_carrier k`;
      `ring_neg k (ring_mul k (p0:A) b0) IN ring_carrier k`;
      `ring_mul k (c:A) c IN ring_carrier k`;
      `ring_mul k (ring_add k (a0:A) (ring_add k (a0:A) (ring_mul k (s0:A) b0)))
        c IN ring_carrier k`;
      `ring_neg k (ring_mul k (ring_add k (a0:A) (ring_add k (a0:A) (ring_mul k
        (s0:A) b0))) c) IN ring_carrier k`;
      `ring_mul k (a0:A) (ring_add k (a0:A) (ring_mul k (s0:A) b0)) IN
        ring_carrier k`;
      `ring_mul k (ring_neg k (ring_mul k (p0:A) b0)) b0 IN ring_carrier k`;
      `ring_sub k (ring_mul k (a0:A) (ring_add k (a0:A) (ring_mul k (s0:A) b0)))
        (ring_mul k (ring_neg k (ring_mul k (p0:A) b0)) b0) IN ring_carrier k`;
      `ring_add k (ring_neg k (ring_mul k (ring_add k (a0:A) (ring_add k (a0:A)
        (ring_mul k (s0:A) b0))) c)) (ring_sub k (ring_mul k (a0:A) (ring_add k
        (a0:A) (ring_mul k (s0:A) b0))) (ring_mul k (ring_neg k (ring_mul k
        (p0:A) b0)) b0)) IN ring_carrier k`] THEN
    DISCH_THEN(MP_TAC o AP_TERM `h:A->B`) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_NEG; RING_SUB;
                 ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                   RING_HOMOMORPHISM_ADD;
                 ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                   RING_HOMOMORPHISM_MUL;
                 ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                   RING_HOMOMORPHISM_NEG;
                 ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                   RING_HOMOMORPHISM_SUB;
                 ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                   RING_HOMOMORPHISM_0] THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(k:A ring,l:B ring) h` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) c = x0)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((x0:B) IN IMAGE (h:A->B) (ring_carrier k))` THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) c = x1)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((x0:B) IN IMAGE (h:A->B) (ring_carrier k))` THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_sub k s0 c:A` THEN
      ASM_SIMP_TAC[RING_SUB; ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                               RING_HOMOMORPHISM_SUB] THEN
      MAP_EVERY UNDISCH_TAC
       [`(x1:B) IN ring_carrier l`; `(x0:B) IN ring_carrier l`] THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_mul l (ring_sub l ((h:A->B) c) x0) (ring_sub l (h c) x1) =
        ring_0 l)`
    MP_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_SUB; RING_SUB_EQ_0];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(p ==> q) ==> ~q ==> ~p`) THEN
    MAP_EVERY UNDISCH_TAC
     [`(h:A->B) c IN ring_carrier l`; `(x1:B) IN ring_carrier l`;
      `(x0:B) IN ring_carrier l`] THEN
    SPEC_TAC(`(h:A->B) c`,`e:B`) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    GEN_TAC THEN RING_TAC) in

  let DS_SEMISIMPLE_REP_CASE_A = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (G:K group) (chi1:K->B) (chi2:K->B).
     field k /\ FINITE(ring_carrier k) /\ field l /\
     ring_homomorphism(k,l) h /\
     group_homomorphism(G,unit_group l) chi1 /\
     group_homomorphism(G,unit_group l) chi2 /\
     (!g. g IN group_carrier G
          ==> ring_add l (chi1 g) (chi2 g) IN IMAGE h (ring_carrier k)) /\
     (!g. g IN group_carrier G
          ==> ring_mul l (chi1 g) (chi2 g) IN IMAGE h (ring_carrier k)) /\
     (!g. g IN group_carrier G ==> chi1 g IN IMAGE h (ring_carrier k))
     ==> ?rho:K->A^2^2.
           group_homomorphism(G,general_linear_group k) rho /\
           semisimple_group_module k G (ring_vector_module k)
             (\g. ring_matrix_vector_mul k (rho g)) /\
           (!g. g IN group_carrier G /\ chi1 g = ring_1 l /\ chi2 g = ring_1 l
                ==> rho g = ring_matrix_1 k) /\
           (!g. g IN group_carrier G
                ==> ring_matrix_charpoly l (ring_matrix_map h (rho g)) =
                    poly_mul l
                      (poly_sub l (poly_var l one) (poly_const l (chi1 g)))
                      (poly_sub l (poly_var l one) (poly_const l (chi2 g))))`,
    INTRO_TAC "!k l h G chi1 chi2; fk kfin fl hh c1 c2 sum prod A" THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier(G:K group)
          ==> (chi1:K->B) g IN ring_carrier l /\ ~(chi1 g = ring_0 l) /\
              (chi2:K->B) g IN ring_carrier l /\ ~(chi2 g = ring_0 l) /\
              (!g'. g' IN group_carrier G
                    ==> chi1(group_mul G g g') = ring_mul l (chi1 g) (chi1 g')
                      /\
                        chi2(group_mul G g g') = ring_mul l (chi2 g) (chi2 g'))`
    (LABEL_TAC "H1") THENL
     [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      UNDISCH_TAC `group_homomorphism(G,unit_group l) (chi1:K->B)` THEN
      UNDISCH_TAC `group_homomorphism(G,unit_group l) (chi2:K->B)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G
          ==> (chi2:K->B) g IN IMAGE (h:A->B) (ring_carrier k)`
    (LABEL_TAC "B") THENL
     [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      USE_THEN "H1" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(g:K) IN group_carrier G`)) THEN
      USE_THEN "A" (MP_TAC o C MATCH_MP (ASSUME `(g:K) IN group_carrier G`))
        THEN
      USE_THEN "sum" (MP_TAC o C MATCH_MP
        (ASSUME `(g:K) IN group_carrier G`)) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:A`
        (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A`
        (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
      EXISTS_TAC `ring_sub k (s:A) a` THEN
      ASM_SIMP_TAC[RING_SUB; ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                               RING_HOMOMORPHISM_SUB] THEN
      UNDISCH_TAC `(chi2:K->B) g IN ring_carrier l` THEN
      UNDISCH_TAC `(chi1:K->B) g IN ring_carrier l` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN IMAGE (h:A->B) (ring_carrier k)
          ==> (@a. a IN ring_carrier k /\ h a = y) IN ring_carrier k /\
              h (@a. a IN ring_carrier k /\ h a = y) = y`
    (LABEL_TAC "SEL") THENL
     [X_GEN_TAC `y:B` THEN REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
      CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    let rt = `\g:K. ring_mat2
                (@a:A. a IN ring_carrier k /\ (h:A->B) a = (chi1:K->B) g)
                (ring_0 k) (ring_0 k)
                (@a:A. a IN ring_carrier k /\ (h:A->B) a = (chi2:K->B) g)`
    and mt = `\g:K. ring_mat2 ((chi1:K->B) g) (ring_0 l) (ring_0 l)
                     ((chi2:K->B) g)` in
    EXISTS_TAC rt THEN BETA_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `G:K group`;
      `chi1:K->B`; `chi2:K->B`; rt; mt] GL2_REP_OF_MAPPED_MATRICES)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
        USE_THEN "H1" (STRIP_ASSUME_TAC o C MATCH_MP
          (ASSUME `(g:K) IN group_carrier G`)) THEN
        USE_THEN "SEL" (STRIP_ASSUME_TAC o C MATCH_MP
          (MATCH_MP (ASSUME `!g. g IN group_carrier G
                      ==> (chi1:K->B) g IN IMAGE (h:A->B) (ring_carrier k)`)
                    (ASSUME `(g:K) IN group_carrier G`))) THEN
        USE_THEN "SEL" (STRIP_ASSUME_TAC o C MATCH_MP
          (MATCH_MP (ASSUME `!g. g IN group_carrier G
                      ==> (chi2:K->B) g IN IMAGE (h:A->B) (ring_carrier k)`)
                    (ASSUME `(g:K) IN group_carrier G`))) THEN
        ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_MATRIX_MAP_MAT2;
                     RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2; RING_MUL;
                     RING_MUL_LZERO; RING_SUB_RZERO;
                     ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                       RING_HOMOMORPHISM_0];
        MAP_EVERY X_GEN_TAC [`g:K`; `g':K`] THEN STRIP_TAC THEN
        USE_THEN "H1" (STRIP_ASSUME_TAC o C MATCH_MP
          (ASSUME `(g:K) IN group_carrier G`)) THEN
        USE_THEN "H1" (STRIP_ASSUME_TAC o C MATCH_MP
          (ASSUME `(g':K) IN group_carrier G`)) THEN
        ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MUL; RING_ADD;
                     RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
                     RING_ADD_RZERO];
        X_GEN_TAC `g:K` THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[RING_MATRIX_1_MAT2]];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `G:K group`; rt]
      SEMISIMPLE_MAT2_DIAGONAL)) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT]) in

  let DS_SEMISIMPLE_REP_CASE_B = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (G:K group) (chi1:K->B) (chi2:K->B) g0.
     field k /\ FINITE(ring_carrier k) /\ field l /\
     ring_homomorphism(k,l) h /\
     group_homomorphism(G,unit_group l) chi1 /\
     group_homomorphism(G,unit_group l) chi2 /\
     (!g. g IN group_carrier G
          ==> ring_add l (chi1 g) (chi2 g) IN IMAGE h (ring_carrier k)) /\
     (!g. g IN group_carrier G
          ==> ring_mul l (chi1 g) (chi2 g) IN IMAGE h (ring_carrier k)) /\
     g0 IN group_carrier G /\ ~(chi1 g0 IN IMAGE h (ring_carrier k))
     ==> ?rho:K->A^2^2.
           group_homomorphism(G,general_linear_group k) rho /\
           semisimple_group_module k G (ring_vector_module k)
             (\g. ring_matrix_vector_mul k (rho g)) /\
           (!g. g IN group_carrier G /\ chi1 g = ring_1 l /\ chi2 g = ring_1 l
                ==> rho g = ring_matrix_1 k) /\
           (!g. g IN group_carrier G
                ==> ring_matrix_charpoly l (ring_matrix_map h (rho g)) =
                    poly_mul l
                      (poly_sub l (poly_var l one) (poly_const l (chi1 g)))
                      (poly_sub l (poly_var l one) (poly_const l (chi2 g))))`,
    INTRO_TAC "!k l h G chi1 chi2 g0; fk kfin fl hh c1 c2 sum prod g0G g0n" THEN
    let URING ts =
      let rec dd l = match l with [] -> [] | x::t -> x::dd(filter ((<>) x) t) in
      MAP_EVERY UNDISCH_TAC (rev(dd ts)) THEN
                   POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC in
    SUBGOAL_THEN
     `!g. g IN group_carrier(G:K group)
          ==> (chi1:K->B) g IN ring_carrier l /\ ~(chi1 g = ring_0 l) /\
              (chi2:K->B) g IN ring_carrier l /\ ~(chi2 g = ring_0 l) /\
              (!g'. g' IN group_carrier G
                    ==> chi1(group_mul G g g') = ring_mul l (chi1 g) (chi1 g')
                      /\
                        chi2(group_mul G g g') = ring_mul l (chi2 g) (chi2 g'))`
    (LABEL_TAC "H1") THENL
     [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      UNDISCH_TAC `group_homomorphism(G,unit_group l) (chi1:K->B)` THEN
      UNDISCH_TAC `group_homomorphism(G,unit_group l) (chi2:K->B)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
    (LABEL_TAC "HM") THENL
     [UNDISCH_TAC `ring_homomorphism(k:A ring,l:B ring) h` THEN
      SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    USE_THEN "H1" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(g0:K) IN group_carrier G`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `G:K group`;
                   `chi1:K->B`; `chi2:K->B`; `g0:K`]
      FROBENIUS_CHARACTER_CONJUGATE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "C")] THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier l /\
           ring_pow l x (CARD(ring_carrier(k:A ring))) = x} =
      IMAGE (h:A->B) (ring_carrier k)`
    (LABEL_TAC "IM") THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FINITE_FIELD_HOMOMORPHISM_IMAGE THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G
          ==> ring_pow l ((chi2:K->B) g) (CARD(ring_carrier(k:A ring))) =
              chi1 g`
    (LABEL_TAC "C2") THENL
     [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      USE_THEN "H1" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(g:K) IN group_carrier G`)) THEN
      USE_THEN "C" (ASSUME_TAC o C MATCH_MP
        (ASSUME `(g:K) IN group_carrier G`)) THEN
      USE_THEN "sum" (MP_TAC o C MATCH_MP
        (ASSUME `(g:K) IN group_carrier G`)) THEN
      USE_THEN "IM" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        FROBENIUS_POWER_HOMOMORPHISM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN BETA_TAC THEN
      DISCH_THEN(MP_TAC o SPECL [`(chi1:K->B) g`; `(chi2:K->B) g`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_ADD] THEN
      MP_TAC(MATCH_MP (ISPECL [`l:B ring`; `(chi2:K->B) g`;
                               `CARD(ring_carrier(k:A ring))`] RING_POW)
        (ASSUME `(chi2:K->B) g IN ring_carrier l`)) THEN
      SPEC_TAC(`ring_pow l ((chi2:K->B) g) (CARD(ring_carrier(k:A ring)))`,
               `fz:B`) THEN
      MAP_EVERY UNDISCH_TAC
       [`(chi2:K->B) g IN ring_carrier l`; `(chi1:K->B) g IN ring_carrier l`]
         THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
      URING [`(chi1:K->B) g IN ring_carrier l`;
             `(chi2:K->B) g IN ring_carrier l`; `(fz:B) IN ring_carrier l`;
             `ring_add l ((chi2:K->B) g) fz = ring_add l (chi1 g) (chi2 g)`];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((chi1:K->B) g0 = chi2 g0)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((chi1:K->B) g0 IN IMAGE (h:A->B) (ring_carrier k))` THEN
      REWRITE_TAC[] THEN USE_THEN "IM" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "C" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(g0:K) IN group_carrier G`)]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "sum" (MP_TAC o C MATCH_MP (ASSUME `(g0:K) IN group_carrier G`))
      THEN
    USE_THEN "prod" (MP_TAC o C MATCH_MP
      (ASSUME `(g0:K) IN group_carrier G`)) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `p0:A`
      (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `s0:A`
      (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G
          ==> ?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                    (chi1:K->B) g =
                    ring_add l ((h:A->B) a) (ring_mul l (h b) (chi1 g0)) /\
                    (chi2:K->B) g = ring_add l (h a) (ring_mul l (h b) (chi2
                      g0))`
    MP_TAC THENL
     [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      USE_THEN "H1" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(g:K) IN group_carrier G`)) THEN
      MATCH_MP_TAC FROBENIUS_CONJUGATE_PAIR_COORDS THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
      DISCH_THEN(X_CHOOSE_THEN `a:K->A` (X_CHOOSE_THEN `b:K->A`
       (fun ab -> let ABAT v = MATCH_MP ab (ASSUME (subst [v,`g:K`]
                    `(g:K) IN group_carrier G`)) in
    SUBGOAL_THEN
     `!g. g IN group_carrier G
          ==> (h:A->B)((a:K->A) g) IN ring_carrier l /\
              h((b:K->A) g) IN ring_carrier l`
    (LABEL_TAC "ABM") THENL
     [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      STRIP_ASSUME_TAC (ABAT `g:K`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B)((a:K->A) g0) = ring_0 l /\ h((b:K->A) g0) = ring_1 l`
    STRIP_ASSUME_TAC THENL
     [MP_TAC (ABAT `g0:K`) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (ASSUME_TAC o SYM)))) THEN
      MATCH_MP_TAC INTEGRAL_DOMAIN_AFFINE_COORDS_UNIQUE THEN EXISTS_TAC `l:B
        ring` THEN
      MAP_EVERY EXISTS_TAC [`(chi1:K->B) g0`; `(chi2:K->B) g0`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_0; RING_1; RING_ADD_LZERO;
                   RING_MUL_LID];
      ALL_TAC] THEN
    let rt = `\g:K. ring_mat2 ((a:K->A) g)
                (ring_neg k (ring_mul k (p0:A) ((b:K->A) g))) (b g)
                (ring_add k (a g) (ring_mul k (s0:A) (b g)))`
    and mt = `\g:K. ring_mat2 ((h:A->B)((a:K->A) g))
                (ring_neg l (ring_mul l (ring_mul l ((chi1:K->B) g0)
                   ((chi2:K->B) g0)) (h((b:K->A) g))))
                (h(b g))
                (ring_add l (h(a g))
                   (ring_mul l (ring_add l (chi1 g0) (chi2 g0)) (h(b g))))` in
    let EMEMS g = MAP_EVERY (fun t -> SUBGOAL_THEN (subst [g,`g:K`] t)
       ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_NEG]; ALL_TAC])
     [`ring_mul l ((chi1:K->B) g0) ((chi2:K->B) g0) IN ring_carrier l`;
      `ring_add l ((chi1:K->B) g0) ((chi2:K->B) g0) IN ring_carrier l`;
      `ring_mul l (ring_mul l ((chi1:K->B) g0) ((chi2:K->B) g0))
         ((h:A->B)((b:K->A) g)) IN ring_carrier l`;
      `ring_neg l (ring_mul l (ring_mul l ((chi1:K->B) g0) ((chi2:K->B) g0))
         ((h:A->B)((b:K->A) g))) IN ring_carrier l`;
      `ring_mul l (ring_add l ((chi1:K->B) g0) ((chi2:K->B) g0))
         ((h:A->B)((b:K->A) g)) IN ring_carrier l`;
      `ring_add l ((h:A->B)((a:K->A) g))
         (ring_mul l (ring_add l ((chi1:K->B) g0) ((chi2:K->B) g0))
         ((h:A->B)((b:K->A) g))) IN ring_carrier l`] in
    let CMEMS g = [`(chi1:K->B) g0 IN ring_carrier l`;
      `(chi2:K->B) g0 IN ring_carrier l`;
      subst [g,`g:K`] `(h:A->B)((a:K->A) g) IN ring_carrier l`;
      subst [g,`g:K`] `(h:A->B)((b:K->A) g) IN ring_carrier l`] in
    EXISTS_TAC rt THEN BETA_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `G:K group`;
      `chi1:K->B`; `chi2:K->B`; rt; mt] GL2_REP_OF_MAPPED_MATRICES)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
        STRIP_ASSUME_TAC (ABAT `g:K`) THEN
        USE_THEN "ABM" (STRIP_ASSUME_TAC o C MATCH_MP
          (ASSUME `(g:K) IN group_carrier G`)) THEN
        EMEMS `g:K` THEN
        REPEAT CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_NEG; RING_MUL; RING_ADD];
          ASM_SIMP_TAC[RING_MATRIX_MAP_MAT2; RING_MUL; RING_NEG;
            ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_ADD;
            ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_MUL;
            ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_NEG];
          ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2] THEN URING (CMEMS `g:K`);
          ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN URING (CMEMS `g:K`)];
        MAP_EVERY X_GEN_TAC [`g:K`; `g':K`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `group_mul G g (g':K) IN group_carrier G` ASSUME_TAC THENL
         [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
        USE_THEN "H1" (STRIP_ASSUME_TAC o C MATCH_MP
          (ASSUME `(g:K) IN group_carrier G`)) THEN
        USE_THEN "H1" (STRIP_ASSUME_TAC o C MATCH_MP
          (ASSUME `(g':K) IN group_carrier G`)) THEN
        SUBGOAL_THEN
         `(chi1:K->B)(group_mul G g g') = ring_mul l (chi1 g) (chi1 g') /\
          (chi2:K->B)(group_mul G g g') = ring_mul l (chi2 g) (chi2 g')`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MAP_EVERY (fun v -> USE_THEN "ABM" (STRIP_ASSUME_TAC o C MATCH_MP
          (ASSUME (subst [v,`g:K`] `(g:K) IN group_carrier G`))))
         [`g:K`; `g':K`; `group_mul G g (g':K)`] THEN
        MAP_EVERY (fun v -> STRIP_ASSUME_TAC (ABAT v))
         [`g:K`; `g':K`; `group_mul G g (g':K)`] THEN
        SUBGOAL_THEN
         `(h:A->B)((a:K->A)(group_mul G g g')) =
          ring_sub l (ring_mul l (h(a g)) (h(a g')))
            (ring_mul l (ring_mul l ((chi1:K->B) g0) ((chi2:K->B) g0))
               (ring_mul l (h((b:K->A) g)) (h(b g')))) /\
          h(b(group_mul G g g')) =
          ring_add l (ring_add l (ring_mul l (h(a g)) (h(b g')))
                       (ring_mul l (h(a g')) (h(b g))))
            (ring_mul l (ring_add l (chi1 g0) (chi2 g0))
               (ring_mul l (h(b g)) (h(b g'))))`
        STRIP_ASSUME_TAC THENL
         [MATCH_MP_TAC INTEGRAL_DOMAIN_AFFINE_COORDS_UNIQUE THEN EXISTS_TAC `l:B
           ring` THEN
          MAP_EVERY EXISTS_TAC [`(chi1:K->B) g0`; `(chi2:K->B) g0`] THEN
          ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_ADD; RING_MUL;
                       RING_SUB] THEN
          CONJ_TAC THENL
           [REWRITE_TAC[GSYM(ASSUME
             `(chi1:K->B)(group_mul G g g') =
              ring_add l ((h:A->B)((a:K->A)(group_mul G g g')))
                (ring_mul l (h((b:K->A)(group_mul G g g'))) (chi1 g0))`)] THEN
            REWRITE_TAC[ASSUME
             `(chi1:K->B)(group_mul G g g') = ring_mul l (chi1 g) (chi1 g')`]
               THEN
            REWRITE_TAC[ASSUME
             `(chi1:K->B) g = ring_add l ((h:A->B)((a:K->A) g))
                              (ring_mul l (h((b:K->A) g)) (chi1 g0))`;
                        ASSUME
             `(chi1:K->B) g' = ring_add l ((h:A->B)((a:K->A) g'))
                               (ring_mul l (h((b:K->A) g')) (chi1 g0))`] THEN
            URING (CMEMS `g:K` @ CMEMS `g':K`);
            REWRITE_TAC[GSYM(ASSUME
             `(chi2:K->B)(group_mul G g g') =
              ring_add l ((h:A->B)((a:K->A)(group_mul G g g')))
                (ring_mul l (h((b:K->A)(group_mul G g g'))) (chi2 g0))`)] THEN
            REWRITE_TAC[ASSUME
             `(chi2:K->B)(group_mul G g g') = ring_mul l (chi2 g) (chi2 g')`]
               THEN
            REWRITE_TAC[ASSUME
             `(chi2:K->B) g = ring_add l ((h:A->B)((a:K->A) g))
                              (ring_mul l (h((b:K->A) g)) (chi2 g0))`;
                        ASSUME
             `(chi2:K->B) g' = ring_add l ((h:A->B)((a:K->A) g'))
                               (ring_mul l (h((b:K->A) g')) (chi2 g0))`] THEN
            URING (CMEMS `g:K` @ CMEMS `g':K`)];
          ALL_TAC] THEN
        EMEMS `g:K` THEN EMEMS `g':K` THEN
        ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2] THEN REWRITE_TAC[RING_MAT2_EQ] THEN
        REPEAT CONJ_TAC THEN URING (CMEMS `g:K` @ CMEMS `g':K`);
        X_GEN_TAC `g:K` THEN STRIP_TAC THEN
        STRIP_ASSUME_TAC (ABAT `g:K`) THEN
        USE_THEN "ABM" (STRIP_ASSUME_TAC o C MATCH_MP
          (ASSUME `(g:K) IN group_carrier G`)) THEN
        SUBGOAL_THEN
         `(h:A->B)((a:K->A) g) = ring_1 l /\ h((b:K->A) g) = ring_0 l`
        STRIP_ASSUME_TAC THENL
         [MATCH_MP_TAC INTEGRAL_DOMAIN_AFFINE_COORDS_UNIQUE THEN EXISTS_TAC `l:B
           ring` THEN
          MAP_EVERY EXISTS_TAC [`(chi1:K->B) g0`; `(chi2:K->B) g0`] THEN
          ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_0; RING_1] THEN
          CONJ_TAC THENL
           [REWRITE_TAC[GSYM(ASSUME
             `(chi1:K->B) g = ring_add l ((h:A->B)((a:K->A) g))
                              (ring_mul l (h((b:K->A) g)) (chi1 g0))`)] THEN
            REWRITE_TAC[ASSUME `(chi1:K->B) g = ring_1 l`] THEN
            URING (CMEMS `g:K`);
            REWRITE_TAC[GSYM(ASSUME
             `(chi2:K->B) g = ring_add l ((h:A->B)((a:K->A) g))
                              (ring_mul l (h((b:K->A) g)) (chi2 g0))`)] THEN
            REWRITE_TAC[ASSUME `(chi2:K->B) g = ring_1 l`] THEN
            URING (CMEMS `g:K`)];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_EQ] THEN
        REPEAT CONJ_TAC THEN
        URING [`(chi1:K->B) g0 IN ring_carrier l`;
               `(chi2:K->B) g0 IN ring_carrier l`]];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IRREDUCIBLE_IMP_SEMISIMPLE_GROUP_MODULE THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `G:K group`; rt; `g0:K`]
      IRREDUCIBLE_MAT2_NO_EIGENVECTOR)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC (ABAT `g0:K`) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    MATCH_MP_TAC DS_CASE_B_NO_EIGENVECTOR THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`; `(chi1:K->B) g0`;
                          `(chi2:K->B) g0`] THEN
    ASM_REWRITE_TAC[])))]) in

  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (G:K group) (chi1:K->B) (chi2:K->B).
     field k /\ FINITE(ring_carrier k) /\ field l /\
     ring_homomorphism(k,l) h /\
     group_homomorphism(G,unit_group l) chi1 /\
     group_homomorphism(G,unit_group l) chi2 /\
     (!g. g IN group_carrier G
          ==> ring_add l (chi1 g) (chi2 g) IN IMAGE h (ring_carrier k)) /\
     (!g. g IN group_carrier G
          ==> ring_mul l (chi1 g) (chi2 g) IN IMAGE h (ring_carrier k))
     ==> ?rho:K->A^2^2.
           group_homomorphism(G,general_linear_group k) rho /\
           semisimple_group_module k G (ring_vector_module k)
             (\g. ring_matrix_vector_mul k (rho g)) /\
           (!g. g IN group_carrier G /\ chi1 g = ring_1 l /\ chi2 g = ring_1 l
                ==> rho g = ring_matrix_1 k) /\
           (!g. g IN group_carrier G
                ==> ring_matrix_charpoly l (ring_matrix_map h (rho g)) =
                    poly_mul l
                      (poly_sub l (poly_var l one) (poly_const l (chi1 g)))
                      (poly_sub l (poly_var l one) (poly_const l (chi2 g))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC
     `!g. g IN group_carrier G
          ==> (chi1:K->B) g IN IMAGE (h:A->B) (ring_carrier k)` THENL
     [MATCH_MP_TAC DS_SEMISIMPLE_REP_CASE_A THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
      DISCH_THEN(X_CHOOSE_THEN `g0:K` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC DS_SEMISIMPLE_REP_CASE_B THEN EXISTS_TAC `g0:K` THEN
      ASM_REWRITE_TAC[]]);;