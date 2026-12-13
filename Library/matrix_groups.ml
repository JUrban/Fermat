(* ========================================================================= *)
(* Matrices and the matrix groups GL, SL, PGL and PSL over rings.            *)
(*                                                                           *)
(* Matrices over a commutative ring and the matrix groups.                   *)
(*                                                                           *)
(* Matrices are elements of the finite Cartesian power type A^N^M with       *)
(* entries in the carrier of a ring r; products, identity, determinants (via *)
(* Library/ring_det.ml), traces, characteristic polynomials and inverses     *)
(* (via the adjugate) are relative to r, with names that do not clash with   *)
(* Multivariate's real matrices. The groups GL_N(r) and SL_N(r)              *)
(* (GENERAL_LINEAR_GROUP, SPECIAL_LINEAR_GROUP), the determinant onto the    *)
(* unit group with kernel SL, 2x2 matrices (ring_mat2), the congruence       *)
(* subgroups Gamma(n), Gamma_1(n), Gamma_0(n) of SL_2(Z), scalar matrices    *)
(* and the projective groups PGL_N(r) and PSL_N(r), transvections, and       *)
(* centres.                                                                  *)
(*                                                                           *)
(* Column vectors as a module and matrices as module homomorphisms: GL_N(r)  *)
(* is the automorphism group of r^N                                          *)
(* (GROUP_ISOMORPHISM_GENERAL_LINEAR_GROUP_AUTOMORPHISM), and every          *)
(* homomorphism r^N -> r^M is a matrix (RING_MATRIX_VECTOR_MUL_MATRIX_OF).   *)
(*                                                                           *)
(* Orders over a finite field: |GL_N(F_q)| = prod_{i<N} (q^N - q^i)          *)
(* (HAS_SIZE_GENERAL_LINEAR_GROUP) and |SL_N(F_q)|                           *)
(* (HAS_SIZE_SPECIAL_LINEAR_GROUP). Transvections generate SL_N over a field *)
(* and over Z (FIELD_SPECIAL_LINEAR_GENERATED_BY_TRANSVECTIONS,              *)
(* INTEGER_SPECIAL_LINEAR_GENERATED_BY_TRANSVECTIONS). Simplicity of         *)
(* PSL_n(F) by Iwasawa's criterion (PROJECTIVE_SPECIAL_LINEAR_GROUP_SIMPLE)  *)
(* and the order of PSL_n(F_q). Small linear groups: groups of order 4, 6    *)
(* and 12, the solvability of GL_2, SL_2, PGL_2 over F_2 and F_3, and        *)
(* PGL_2(F_3) = S_4, PGL_2(F_2) = S_3                                        *)
(* (PROJECTIVE_GENERAL_LINEAR_GROUP_2_MOD_3_ISOMORPHIC_S4).                  *)
(*                                                                           *)
(* The unit group comes from Library/ring_groups.ml (unit_group).            *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/symmetric_group.ml";;

(* ------------------------------------------------------------------------- *)
(* Matrices over a commutative ring and the matrix groups GL_N(r), SL_N(r).  *)
(*                                                                           *)
(* Matrices are elements of the finite Cartesian power type A^N^M, with      *)
(* entries required to lie in the carrier of a ring r:A ring. Products, the  *)
(* identity, determinants (via Library/ring_det.ml) and inverses (via the    *)
(* adjugate) are defined relative to r. The names are chosen so as not to    *)
(* clash with the real matrices of Multivariate/vectors.ml.                  *)
(*                                                                           *)
(* Main results: RING_MATRIX_MUL_ASSOC, RING_MATRIX_DET_MUL,                 *)
(* RING_MATRIX_MUL_LINV/RINV; GENERAL_LINEAR_GROUP and SPECIAL_LINEAR_GROUP  *)
(* (the groups and their operations); the determinant is an epimorphism to   *)
(* the unit group with kernel SL, so SL is normal in GL; ring homomorphisms  *)
(* induce homomorphisms of GL and SL (monomorphisms for GL when injective).  *)
(* For 2x2 matrices, the constructor ring_mat2 a b c d and explicit formulas *)
(* for products, the determinant ad - bc and the inverse; membership of GL_2 *)
(* and SL_2 in terms of the entries. The congruence subgroups Gamma(n),      *)
(* Gamma_1(n), Gamma_0(n) of SL_2(Z). Scalar matrices, and the projective    *)
(* groups PGL_N(r), PSL_N(r) as quotients by normal scalar subgroups.        *)
(* Transvections; the centres of GL_N(r) and SL_N(r) are the scalars; the    *)
(* upper triangular, lower triangular, unipotent and diagonal subgroups.     *)
(* The orders of GL_2 and SL_2 over a finite field with q elements:          *)
(* (q^2 - 1) * (q^2 - q) and q * (q^2 - 1). The upper triangular and         *)
(* unipotent subgroups of SL_N(r), of orders (q - 1) * q and q for SL_2.     *)
(* Over any finite ring, the upper triangular subgroup of SL_2 has u * q     *)
(* elements, where u is the number of units.                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Matrices over a ring: entries, products, the identity, determinants.      *)
(* ------------------------------------------------------------------------- *)

let ring_matrix = new_definition
 `ring_matrix (r:A ring) (m:A^N^M) <=>
        !i j. 1 <= i /\ i <= dimindex(:M) /\ 1 <= j /\ j <= dimindex(:N)
              ==> m$i$j IN ring_carrier r`;;

let ring_matrix_mul = new_definition
 `(ring_matrix_mul (r:A ring) (m1:A^N^M) (m2:A^P^N)):A^P^M =
        lambda i j. ring_sum r (1..dimindex(:N))
                               (\k. ring_mul r (m1$i$k) (m2$k$j))`;;

let ring_matrix_1 = new_definition
 `(ring_matrix_1 (r:A ring)):A^N^N =
        lambda i j. if i = j then ring_1 r else ring_0 r`;;

let ring_matrix_det = new_definition
 `ring_matrix_det (r:A ring) (m:A^N^N) =
        ring_det r (1..dimindex(:N)) (\i j. m$i$j)`;;

let RING_MATRIX_MUL_COMPONENT = prove
 (`!r (m1:A^N^M) (m2:A^P^N) i j.
        1 <= i /\ i <= dimindex(:M) /\ 1 <= j /\ j <= dimindex(:P)
        ==> (ring_matrix_mul r m1 m2)$i$j =
            ring_sum r (1..dimindex(:N)) (\k. ring_mul r (m1$i$k) (m2$k$j))`,
  SIMP_TAC[ring_matrix_mul; LAMBDA_BETA]);;

let RING_MATRIX_1_COMPONENT = prove
 (`!r i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
           ==> ((ring_matrix_1 r):A^N^N)$i$j =
               if i = j then ring_1 r else ring_0 r`,
  SIMP_TAC[ring_matrix_1; LAMBDA_BETA]);;

let RING_MATRIX_MUL = prove
 (`!r (m1:A^N^M) (m2:A^P^N). ring_matrix r (ring_matrix_mul r m1 m2)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_MUL_COMPONENT; RING_SUM]);;

let RING_MATRIX_1 = prove
 (`!r:A ring. ring_matrix r ((ring_matrix_1 r):A^N^N)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_1_COMPONENT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let RING_MATRIX_DET = prove
 (`!r (m:A^N^N). ring_matrix_det r m IN ring_carrier r`,
  REWRITE_TAC[ring_matrix_det; RING_DET]);;

let RING_MATRIX_DET_1 = prove
 (`!r:A ring. ring_matrix_det r ((ring_matrix_1 r):A^N^N) = ring_1 r`,
  GEN_TAC THEN REWRITE_TAC[ring_matrix_det] THEN
  TRANS_TAC EQ_TRANS
   `ring_det (r:A ring) (1..dimindex(:N))
             (\i j. if i = j then ring_1 r else ring_0 r)` THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[RING_DET_I; FINITE_NUMSEG]] THEN
  MATCH_MP_TAC RING_DET_EQ THEN
  SIMP_TAC[IN_NUMSEG; RING_MATRIX_1_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* Algebra of ring matrices: associativity, identity, determinant of a       *)
(* product, inverse via the adjugate; the general linear group.              *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MUL_ASSOC = prove
 (`!r (m1:A^N^M) (m2:A^P^N) (m3:A^Q^P).
        ring_matrix r m1 /\ ring_matrix r m2 /\ ring_matrix r m3
        ==> ring_matrix_mul r m1 (ring_matrix_mul r m2 m3) =
            ring_matrix_mul r (ring_matrix_mul r m1 m2) m3`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) (1..dimindex(:N))
      (\k. ring_sum r (1..dimindex(:P))
             (\l. ring_mul r ((m1:A^N^M)$i$k)
                             (ring_mul r ((m2:A^P^N)$k$l)
                                         ((m3:A^Q^P)$l$j))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) (1..dimindex(:P))
      (\l. ring_sum r (1..dimindex(:N))
             (\k. ring_mul r (ring_mul r ((m1:A^N^M)$i$k) ((m2:A^P^N)$k$l))
                             ((m3:A^Q^P)$l$j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_SUM_RMUL THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\l k. ring_mul (r:A ring)
             (ring_mul r ((m1:A^N^M)$i$k) ((m2:A^P^N)$k$l)) ((m3:A^Q^P)$l$j)`;
    `1..dimindex(:P)`; `1..dimindex(:N)`] RING_SUM_SWAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[]);;

let RING_MATRIX_MUL_LID = prove
 (`!r (m:A^N^M). ring_matrix r m ==> ring_matrix_mul r (ring_matrix_1 r) m = m`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) (1..dimindex(:M))
      (\k. if k = i then (m:A^N^M)$i$j else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_1_COMPONENT] THEN
    ASM_CASES_TAC `k:num = i` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[RING_MUL_LID];
      SUBGOAL_THEN `~(i:num = k)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[]; ASM_SIMP_TAC[RING_MUL_LZERO]]];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG]]);;

let RING_MATRIX_MUL_RID = prove
 (`!r (m:A^N^M). ring_matrix r m ==> ring_matrix_mul r m (ring_matrix_1 r) = m`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) (1..dimindex(:N))
      (\k. if k = j then (m:A^N^M)$i$j else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_1_COMPONENT] THEN
    REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO] THEN
    ASM_MESON_TAC[];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG]]);;

let RING_MATRIX_DET_MUL = prove
 (`!r (m1:A^N^N) m2.
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_det r (ring_matrix_mul r m1 m2) =
            ring_mul r (ring_matrix_det r m1) (ring_matrix_det r m2)`,
  REWRITE_TAC[ring_matrix; ring_matrix_det] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_det (r:A ring) (1..dimindex(:N))
      (\i j. ring_sum r (1..dimindex(:N))
               (\k. ring_mul r ((m1:A^N^N)$i$k) ((m2:A^N^N)$k$j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN
    SIMP_TAC[IN_NUMSEG; RING_MATRIX_MUL_COMPONENT];
    MATCH_MP_TAC RING_DET_MUL THEN ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of a matrix with unit determinant, and the general linear     *)
(* group GL_N(r) for any ring r.                                             *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_inv = new_definition
 `(ring_matrix_inv (r:A ring) (m:A^N^N)):A^N^N =
        lambda i j. ring_mul r (ring_inv r (ring_matrix_det r m))
                      (ring_cofactor r (1..dimindex(:N)) (\i j. m$i$j) j i)`;;

let RING_MATRIX_INV_COMPONENT = prove
 (`!r (m:A^N^N) i j.
        1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
        ==> (ring_matrix_inv r m)$i$j =
            ring_mul r (ring_inv r (ring_matrix_det r m))
                       (ring_cofactor r (1..dimindex(:N)) (\i j. m$i$j) j i)`,
  SIMP_TAC[ring_matrix_inv; LAMBDA_BETA]);;

let RING_MATRIX_INV = prove
 (`!r (m:A^N^N). ring_matrix r (ring_matrix_inv r m)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_INV_COMPONENT] THEN
  SIMP_TAC[RING_MUL; RING_INV; RING_MATRIX_DET; RING_COFACTOR]);;

let RING_MATRIX_MUL_RINV = prove
 (`!r (m:A^N^N).
        ring_matrix r m /\ ring_unit r (ring_matrix_det r m)
        ==> ring_matrix_mul r m (ring_matrix_inv r m) = ring_matrix_1 r`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MUL_COMPONENT; RING_MATRIX_1_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_mul (r:A ring) (ring_inv r (ring_matrix_det r (m:A^N^N)))
      (ring_sum r (1..dimindex(:N))
         (\j. ring_mul r (m$i$j)
                (ring_cofactor r (1..dimindex(:N)) (\i j. m$i$j) k j)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `\j. ring_mul (r:A ring) ((m:A^N^N)$i$j)
             (ring_cofactor r (1..dimindex(:N)) (\i j. m$i$j) k j)`;
      `ring_inv (r:A ring) (ring_matrix_det r (m:A^N^N))`;
      `1..dimindex(:N)`] RING_SUM_LMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_MATRIX_DET; FINITE_NUMSEG; IN_NUMSEG;
                   RING_MUL; RING_COFACTOR];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_INV_COMPONENT] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:A ring) x (ring_mul r y z) =
      ring_mul r y (ring_mul r x z)`) THEN
    ASM_SIMP_TAC[RING_INV; RING_MATRIX_DET; RING_COFACTOR];
    MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `\i j. (m:A^N^N)$i$j`;
                   `i:num`; `k:num`] RING_DET_ADJUGATE_ROWS) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM ring_matrix_det] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LINV; RING_MUL_RZERO; RING_INV; RING_MATRIX_DET]]);;

let RING_MATRIX_MUL_LINV = prove
 (`!r (m:A^N^N).
        ring_matrix r m /\ ring_unit r (ring_matrix_det r m)
        ==> ring_matrix_mul r (ring_matrix_inv r m) m = ring_matrix_1 r`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MUL_COMPONENT; RING_MATRIX_1_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_mul (r:A ring) (ring_inv r (ring_matrix_det r (m:A^N^N)))
      (ring_sum r (1..dimindex(:N))
         (\j. ring_mul r
                (ring_cofactor r (1..dimindex(:N)) (\i j. m$i$j) j i)
                (m$j$k)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `\j. ring_mul (r:A ring)
             (ring_cofactor r (1..dimindex(:N)) (\i j. (m:A^N^N)$i$j) j i)
             (m$j$k)`;
      `ring_inv (r:A ring) (ring_matrix_det r (m:A^N^N))`;
      `1..dimindex(:N)`] RING_SUM_LMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_MATRIX_DET; FINITE_NUMSEG; IN_NUMSEG;
                   RING_MUL; RING_COFACTOR];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_INV_COMPONENT] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:A ring) (ring_mul r x y) z =
      ring_mul r x (ring_mul r y z)`) THEN
    ASM_SIMP_TAC[RING_INV; RING_MATRIX_DET; RING_COFACTOR];
    MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `\i j. (m:A^N^N)$i$j`;
                   `i:num`; `k:num`] RING_DET_ADJUGATE_COLUMNS) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM ring_matrix_det] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LINV; RING_MUL_RZERO; RING_INV; RING_MATRIX_DET]]);;

let RING_MATRIX_DET_INV = prove
 (`!r (m:A^N^N).
        ring_matrix r m /\ ring_unit r (ring_matrix_det r m)
        ==> ring_matrix_det r (ring_matrix_inv r m) =
            ring_inv r (ring_matrix_det r m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_matrix_inv r (m:A^N^N)`; `m:A^N^N`]
                RING_MATRIX_DET_MUL) THEN
  ASM_SIMP_TAC[RING_MATRIX_INV; RING_MATRIX_MUL_LINV; RING_MATRIX_DET_1] THEN
  DISCH_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_LINV_UNIQUE THEN
  ASM_SIMP_TAC[RING_MATRIX_DET]);;

let RING_UNIT_MATRIX_DET_INV = prove
 (`!r (m:A^N^N).
        ring_matrix r m /\ ring_unit r (ring_matrix_det r m)
        ==> ring_unit r (ring_matrix_det r (ring_matrix_inv r m))`,
  SIMP_TAC[RING_MATRIX_DET_INV; RING_UNIT_INV]);;

let general_linear_group = new_definition
 `(general_linear_group (r:A ring)):(A^N^N)group =
        group({m | ring_matrix r m /\ ring_unit r (ring_matrix_det r m)},
              ring_matrix_1 r, ring_matrix_inv r, ring_matrix_mul r)`;;

let GENERAL_LINEAR_GROUP = prove
 (`(!r:A ring. group_carrier(general_linear_group r:(A^N^N)group) =
               {m | ring_matrix r m /\ ring_unit r (ring_matrix_det r m)}) /\
   (!r:A ring. group_id(general_linear_group r:(A^N^N)group) =
               ring_matrix_1 r) /\
   (!r:A ring. group_inv(general_linear_group r:(A^N^N)group) =
               ring_matrix_inv r) /\
   (!r:A ring. group_mul(general_linear_group r:(A^N^N)group) =
               ring_matrix_mul r)`,
  REWRITE_TAC[AND_FORALL_THM] THEN GEN_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl general_linear_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM general_linear_group] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[RING_MATRIX_1; RING_MATRIX_DET_1; RING_UNIT_1; RING_MATRIX_INV;
             RING_UNIT_MATRIX_DET_INV; RING_MATRIX_MUL; RING_MATRIX_DET_MUL;
             RING_UNIT_MUL; RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL_LID;
             RING_MATRIX_MUL_RID; RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_RINV];
    SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]);;

(* ------------------------------------------------------------------------- *)
(* The special linear group, the determinant homomorphism, and functoriality *)
(* of GL and SL under ring homomorphisms.                                    *)
(* ------------------------------------------------------------------------- *)

let special_linear_group = new_definition
 `(special_linear_group (r:A ring)):(A^N^N)group =
        subgroup_generated (general_linear_group r)
          {m | ring_matrix r m /\ ring_matrix_det r m = ring_1 r}`;;

let SPECIAL_LINEAR_SUBGROUP = prove
 (`!r:A ring.
        {m:A^N^N | ring_matrix r m /\ ring_matrix_det r m = ring_1 r}
        subgroup_of general_linear_group r`,
  GEN_TAC THEN
  REWRITE_TAC[subgroup_of; GENERAL_LINEAR_GROUP; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[RING_UNIT_1; RING_MATRIX_1; RING_MATRIX_DET_1; RING_MATRIX_INV;
           RING_MATRIX_MUL] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_DET_INV; RING_UNIT_1; RING_INV_1];
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MUL_LID; RING_1]]);;

let SPECIAL_LINEAR_GROUP = prove
 (`(!r:A ring. group_carrier(special_linear_group r:(A^N^N)group) =
               {m | ring_matrix r m /\ ring_matrix_det r m = ring_1 r}) /\
   (!r:A ring. group_id(special_linear_group r:(A^N^N)group) =
               ring_matrix_1 r) /\
   (!r:A ring. group_inv(special_linear_group r:(A^N^N)group) =
               ring_matrix_inv r) /\
   (!r:A ring. group_mul(special_linear_group r:(A^N^N)group) =
               ring_matrix_mul r)`,
  REWRITE_TAC[special_linear_group] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SPECIAL_LINEAR_SUBGROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED; GENERAL_LINEAR_GROUP]);;

let GROUP_HOMOMORPHISM_RING_MATRIX_DET = prove
 (`!r:A ring.
        group_homomorphism
         (general_linear_group r:(A^N^N)group,unit_group r)
         (ring_matrix_det r)`,
  SIMP_TAC[GROUP_HOMOMORPHISM; GENERAL_LINEAR_GROUP; UNIT_GROUP; SUBSET;
           FORALL_IN_IMAGE; IN_ELIM_THM; RING_MATRIX_DET_MUL]);;

let GROUP_KERNEL_RING_MATRIX_DET = prove
 (`!r:A ring.
        group_kernel (general_linear_group r:(A^N^N)group,unit_group r)
                     (ring_matrix_det r) =
        group_carrier(special_linear_group r)`,
  REWRITE_TAC[group_kernel; GENERAL_LINEAR_GROUP; SPECIAL_LINEAR_GROUP;
              UNIT_GROUP; EXTENSION; IN_ELIM_THM] THEN
  MESON_TAC[RING_UNIT_1]);;

let SPECIAL_LINEAR_NORMAL_SUBGROUP = prove
 (`!r:A ring.
        group_carrier(special_linear_group r:(A^N^N)group)
        normal_subgroup_of general_linear_group r`,
  GEN_TAC THEN REWRITE_TAC[GSYM GROUP_KERNEL_RING_MATRIX_DET] THEN
  MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_RING_MATRIX_DET]);;

(* ------------------------------------------------------------------------- *)
(* Functoriality: entrywise images under ring homomorphisms.                 *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_map = new_definition
 `(ring_matrix_map (f:A->B) (m:A^N^M)):B^N^M = lambda i j. f(m$i$j)`;;

let RING_MATRIX_MAP_COMPONENT = prove
 (`!(f:A->B) (m:A^N^M) i j.
        1 <= i /\ i <= dimindex(:M) /\ 1 <= j /\ j <= dimindex(:N)
        ==> (ring_matrix_map f m)$i$j = f(m$i$j)`,
  SIMP_TAC[ring_matrix_map; LAMBDA_BETA]);;

let RING_MATRIX_MAP = prove
 (`!r r' (f:A->B) (m:A^N^M).
        ring_homomorphism(r,r') f /\ ring_matrix r m
        ==> ring_matrix r' (ring_matrix_map f m)`,
  REWRITE_TAC[ring_matrix; ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT]);;

let RING_MATRIX_MAP_RING_MATRIX = prove
 (`!(a:A ring) (b:B ring) f (m:A^N^M).
        ring_matrix a m /\ (!x. x IN ring_carrier a ==> f x IN ring_carrier b)
        ==> ring_matrix b (ring_matrix_map f m)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_MAP_COMPONENT]);;

let RING_MATRIX_MAP_ID = prove
 (`!m:A^N^M. ring_matrix_map (\x. x) m = m`,
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA]);;

let RING_MATRIX_MAP_EQ = prove
 (`!(r:A ring) (f:A->B) g (m:A^N^M).
        ring_matrix r m /\ (!x. x IN ring_carrier r ==> f x = g x)
        ==> ring_matrix_map f m = ring_matrix_map g m`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let RING_MATRIX_MAP_MAP_COMPATIBLE = prove
 (`!(a:A ring) (pa:A->K) (pb:B->K) (f:A->B) (m:A^N^M).
        ring_matrix a m /\ (!x. x IN ring_carrier a ==> pb(f x) = pa x)
        ==> ring_matrix_map pb (ring_matrix_map f m) = ring_matrix_map pa m`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN ASM_SIMP_TAC[]);;

let RING_MATRIX_MAP_MUL = prove
 (`!r r' (f:A->B) (m1:A^N^M) (m2:A^P^N).
        ring_homomorphism(r,r') f /\ ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_map f (ring_matrix_mul r m1 m2) =
            ring_matrix_mul r' (ring_matrix_map f m1) (ring_matrix_map f m2)`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; RING_MATRIX_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM th) o
      lhand o snd)) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN ASM_SIMP_TAC[]);;

let RING_MATRIX_MAP_1 = prove
 (`!r r' (f:A->B).
        ring_homomorphism(r,r') f
        ==> ring_matrix_map f (ring_matrix_1 r:A^N^N) = ring_matrix_1 r'`,
  REWRITE_TAC[ring_homomorphism] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; RING_MATRIX_1_COMPONENT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let RING_MATRIX_DET_MAP = prove
 (`!r r' (f:A->B) (m:A^N^N).
        ring_homomorphism(r,r') f /\ ring_matrix r m
        ==> ring_matrix_det r' (ring_matrix_map f m) = f(ring_matrix_det r m)`,
  REWRITE_TAC[ring_matrix; ring_matrix_det] THEN REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_HOMOMORPHISM o rand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_DET_EQ THEN
  SIMP_TAC[IN_NUMSEG; RING_MATRIX_MAP_COMPONENT]);;

let GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP = prove
 (`!r r' (f:A->B).
        ring_homomorphism(r,r') f
        ==> group_homomorphism
             (general_linear_group r:(A^N^N)group,general_linear_group r')
             (ring_matrix_map f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; GENERAL_LINEAR_GROUP; SUBSET;
              FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[RING_MATRIX_MAP];
    ASM_SIMP_TAC[RING_MATRIX_DET_MAP] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[RING_MATRIX_MAP_MUL]]);;

let GROUP_HOMOMORPHISM_SPECIAL_LINEAR_GROUP = prove
 (`!r r' (f:A->B).
        ring_homomorphism(r,r') f
        ==> group_homomorphism
             (special_linear_group r:(A^N^N)group,special_linear_group r')
             (ring_matrix_map f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SPECIAL_LINEAR_GROUP; SUBSET;
              FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[RING_MATRIX_MAP];
    ASM_SIMP_TAC[RING_MATRIX_DET_MAP] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MATRIX_MAP_MUL]]);;

let RING_MATRIX_MAP_INJECTIVE = prove
 (`!r r' (f:A->B) (m1:A^N^M) m2.
        ring_monomorphism(r,r') f /\ ring_matrix r m1 /\ ring_matrix r m2 /\
        ring_matrix_map f m1 = ring_matrix_map f m2
        ==> m1 = m2`,
  REWRITE_TAC[ring_monomorphism; ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\m:B^N^M. m$i$j`) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let GROUP_MONOMORPHISM_GENERAL_LINEAR_GROUP = prove
 (`!r r' (f:A->B).
        ring_monomorphism(r,r') f
        ==> group_monomorphism
             (general_linear_group r:(A^N^N)group,general_linear_group r')
             (ring_matrix_map f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_monomorphism] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ring_monomorphism]) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  ASM_MESON_TAC[RING_MATRIX_MAP_INJECTIVE]);;

(* ------------------------------------------------------------------------- *)
(* 2x2 matrices: an explicit constructor and the formulas for products,      *)
(* the identity, the determinant and the inverse, and the powers of diagonal *)
(* matrices (RING_MAT2_DIAGONAL_POW) and of matrices congruent to 1 modulo   *)
(* an ideal m, which are again congruent to 1, with off-diagonal entries s b *)
(* and s c for some s == n (RING_MAT2_POW_CONGRUENT_1).                      *)
(* ------------------------------------------------------------------------- *)

let FORALL_1_2 = prove
 (`!P. (!i. 1 <= i /\ i <= 2 ==> P i) <=> P 1 /\ P 2`,
  MESON_TAC[ARITH_RULE `1 <= i /\ i <= 2 <=> i = 1 \/ i = 2`;
            ARITH_RULE `1 <= 1 /\ 1 <= 2 /\ 2 <= 2`]);;

let RING_SUM_1_2 = prove
 (`!r (f:num->A).
        f 1 IN ring_carrier r /\ f 2 IN ring_carrier r
        ==> ring_sum r (1..2) f = ring_add r (f 1) (f 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NUMSEG_CONV `1..2`] THEN
  SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY; ARITH_EQ] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_ADD_RZERO]);;

let FORALL_1_2_2 = prove
 (`!P. (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> P i j) <=>
       P 1 1 /\ P 1 2 /\ P 2 1 /\ P 2 2`,
  GEN_TAC THEN TRANS_TAC EQ_TRANS
   `!i. 1 <= i /\ i <= 2
        ==> !j. 1 <= j /\ j <= 2 ==> (P:num->num->bool) i j` THEN
  CONJ_TAC THENL [MESON_TAC[]; REWRITE_TAC[FORALL_1_2] THEN CONV_TAC TAUT]);;

let RING_DET_NUMSEG_2 = prove
 (`!r (f:num->num->A).
        f 1 1 IN ring_carrier r /\ f 1 2 IN ring_carrier r /\
        f 2 1 IN ring_carrier r /\ f 2 2 IN ring_carrier r
        ==> ring_det r (1..2) f =
            ring_sub r (ring_mul r (f 1 1) (f 2 2))
                       (ring_mul r (f 1 2) (f 2 1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1..2 = 1 INSERT {2}` SUBST1_TAC THENL
   [REWRITE_TAC[NUMSEG_CONV `1..2`]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `{2}`; `f:num->num->A`; `1`]
                RING_DET_LAPLACE_INSERT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_SING; IN_SING; ARITH_EQ; IN_INSERT] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM(NUMSEG_CONV `1..2`)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_1_2 o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_SIGN; RING_DET]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SWAP_REFL; I_THM; RING_SIGN_SWAP; ARITH_EQ] THEN
  ASM_SIMP_TAC[RING_DET_SING; swap; ARITH_EQ] THEN RING_TAC);;

let RING_MATRIX_MUL_2 = prove
 (`!(k:A ring) (m:A^2^2) (n:A^2^2).
        ring_matrix k m /\ ring_matrix k n
        ==> (ring_matrix_mul k m n)$1$1 =
            ring_add k (ring_mul k (m$1$1) (n$1$1))
              (ring_mul k (m$1$2) (n$2$1)) /\
            (ring_matrix_mul k m n)$1$2 =
            ring_add k (ring_mul k (m$1$1) (n$1$2))
              (ring_mul k (m$1$2) (n$2$2)) /\
            (ring_matrix_mul k m n)$2$1 =
            ring_add k (ring_mul k (m$2$1) (n$1$1))
              (ring_mul k (m$2$2) (n$2$1)) /\
            (ring_matrix_mul k m n)$2$2 =
            ring_add k (ring_mul k (m$2$1) (n$1$2))
              (ring_mul k (m$2$2) (n$2$2))`,
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[RING_MATRIX_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL]);;

let ring_mat2 = new_definition
 `(ring_mat2:A->A->A->A->A^2^2) a b c d =
        lambda i j. if i = 1 then (if j = 1 then a else b)
                    else (if j = 1 then c else d)`;;

let RING_MAT2_COMPONENT = prove
 (`!a b c d:A.
        (ring_mat2 a b c d)$1$1 = a /\ (ring_mat2 a b c d)$1$2 = b /\
        (ring_mat2 a b c d)$2$1 = c /\ (ring_mat2 a b c d)$2$2 = d`,
  SIMP_TAC[ring_mat2; LAMBDA_BETA; DIMINDEX_2; ARITH]);;

let RING_MAT2_EXPAND = prove
 (`!m:A^2^2. m = ring_mat2 (m$1$1) (m$1$2) (m$2$1) (m$2$2)`,
  GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT]);;

let RING_MAT2_EQ = prove
 (`!a b c d a' b' c' d':A.
        ring_mat2 a b c d = ring_mat2 a' b' c' d' <=>
        a = a' /\ b = b' /\ c = c' /\ d = d'`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; RING_MAT2_COMPONENT] THEN
  CONV_TAC TAUT);;

let RING_MATRIX_MAT2 = prove
 (`!r a b c d:A.
        ring_matrix r (ring_mat2 a b c d) <=>
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r`,
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2; RING_MAT2_COMPONENT]);;

let RING_MATRIX_1_MAT2 = prove
 (`!r:A ring. ring_matrix_1 r:A^2^2 = ring_mat2 (ring_1 r) (ring_0 r)
                                                (ring_0 r) (ring_1 r)`,
  GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[RING_MATRIX_1_COMPONENT; RING_MAT2_COMPONENT; DIMINDEX_2; ARITH]);;

let RING_MATRIX_MUL_MAT2 = prove
 (`!r a b c d a' b' c' d':A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        a' IN ring_carrier r /\ b' IN ring_carrier r /\
        c' IN ring_carrier r /\ d' IN ring_carrier r
        ==> ring_matrix_mul r (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
            ring_mat2 (ring_add r (ring_mul r a a') (ring_mul r b c'))
                      (ring_add r (ring_mul r a b') (ring_mul r b d'))
                      (ring_add r (ring_mul r c a') (ring_mul r d c'))
                      (ring_add r (ring_mul r c b') (ring_mul r d d'))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[RING_MATRIX_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MAT2_COMPONENT; RING_MUL]);;

let RING_MATRIX_DET_MAT2 = prove
 (`!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_det r (ring_mat2 a b c d) =
            ring_sub r (ring_mul r a d) (ring_mul r b c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
  ASM_SIMP_TAC[RING_DET_NUMSEG_2; RING_MAT2_COMPONENT]);;

let RING_MATRIX_INV_MAT2 = prove
 (`!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_inv r (ring_mat2 a b c d) =
            ring_mat2
             (ring_mul r (ring_inv r (ring_sub r (ring_mul r a d)
                                                 (ring_mul r b c))) d)
             (ring_mul r (ring_inv r (ring_sub r (ring_mul r a d)
                                                 (ring_mul r b c)))
                         (ring_neg r b))
             (ring_mul r (ring_inv r (ring_sub r (ring_mul r a d)
                                                 (ring_mul r b c)))
                         (ring_neg r c))
             (ring_mul r (ring_inv r (ring_sub r (ring_mul r a d)
                                                 (ring_mul r b c))) a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[RING_MATRIX_INV_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[ring_cofactor] THEN
  ASM_SIMP_TAC[RING_DET_NUMSEG_2; ARITH_EQ; RING_1; RING_0;
               RING_MAT2_COMPONENT] THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN RING_TAC);;

let RING_MATRIX_INV_MAT2_DET_1 = prove
 (`!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ring_sub r (ring_mul r a d) (ring_mul r b c) = ring_1 r
        ==> ring_matrix_inv r (ring_mat2 a b c d) =
            ring_mat2 d (ring_neg r b) (ring_neg r c) a`,
  SIMP_TAC[RING_MATRIX_INV_MAT2; RING_INV_1; RING_MUL_LID; RING_NEG]);;

let IN_GENERAL_LINEAR_GROUP_MAT2 = prove
 (`!r a b c d:A.
        ring_mat2 a b c d IN group_carrier(general_linear_group r) <=>
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ring_unit r (ring_sub r (ring_mul r a d) (ring_mul r b c))`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
  SMT_TAC[RING_MATRIX_DET_MAT2]);;

let IN_SPECIAL_LINEAR_GROUP_MAT2 = prove
 (`!r a b c d:A.
        ring_mat2 a b c d IN group_carrier(special_linear_group r) <=>
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        ring_sub r (ring_mul r a d) (ring_mul r b c) = ring_1 r`,
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
  SMT_TAC[RING_MATRIX_DET_MAT2]);;

let RING_MATRIX_MAP_MAT2 = prove
 (`!(f:A->B) a b c d.
        ring_matrix_map f (ring_mat2 a b c d) =
        ring_mat2 (f a) (f b) (f c) (f d)`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; RING_MAT2_COMPONENT; DIMINDEX_2; ARITH]);;

let RING_MAT2_POW_CONGRUENT_1 = prove
 (`!r m a b c d:A.
        ring_ideal r m /\
        ring_mat2 a b c d IN group_carrier(general_linear_group r) /\
        ring_sub r a (ring_1 r) IN m /\ b IN m /\ c IN m /\
        ring_sub r d (ring_1 r) IN m
        ==> !n. ?s e f.
              s IN ring_carrier r /\ e IN ring_carrier r /\
              f IN ring_carrier r /\
              group_pow (general_linear_group r) (ring_mat2 a b c d) n =
              ring_mat2 e (ring_mul r s b) (ring_mul r s c) f /\
              ring_sub r s (ring_of_num r n) IN m /\
              ring_sub r e (ring_1 r) IN m /\ ring_sub r f (ring_1 r) IN m /\
              ring_sub r e f = ring_mul r s (ring_sub r a d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier r /\ b IN ring_carrier r /\
    c IN ring_carrier r /\ d IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mat2 (a:A) b c d IN
      group_carrier(general_linear_group (r:A ring))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [MAP_EVERY EXISTS_TAC [`ring_0 r:A`; `ring_1 r:A`; `ring_1 r:A`] THEN
    REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; RING_SUB_REFL; ring_of_num;
                 RING_SUB_RZERO; IN_RING_IDEAL_0; RING_SUB];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `e:A`
    (X_CHOOSE_THEN `f:A` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add r (ring_mul r a s) (f:A)`;
    `ring_add r (ring_mul r a e) (ring_mul r b (ring_mul r s c)):A`;
    `ring_add r (ring_mul r c (ring_mul r s b)) (ring_mul r d f):A`] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MUL; RING_MAT2_EQ] THEN
    CONJ_TAC THENL
     [MP_TAC(RING_RULE
       `ring_add r (ring_mul r a (ring_mul r s b)) (ring_mul r b f) =
        ring_mul r (ring_add r (ring_mul r a s) f) (b:A)`) THEN
      ASM_SIMP_TAC[];
      MP_TAC(RING_RULE
       `ring_sub r e f = ring_mul r s (ring_sub r a d)
        ==> ring_add r (ring_mul r c e) (ring_mul r d (ring_mul r s c)) =
            ring_mul r (ring_add r (ring_mul r a s) f) (c:A)`) THEN
      ASM_SIMP_TAC[]];
    SUBGOAL_THEN
     `ring_sub r (ring_add r (ring_mul r a s) f) (ring_of_num r (SUC n)) =
      ring_add r (ring_add r (ring_mul r (ring_sub r a (ring_1 r)) s)
                             (ring_sub r s (ring_of_num r n)))
                 (ring_sub r f (ring_1 r)):A`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_of_num] THEN
      MP_TAC(INST [`ring_of_num r n:A`,`k:A`] (RING_RULE
       `ring_sub r (ring_add r (ring_mul r a s) f) (ring_add r k (ring_1 r)) =
        ring_add r (ring_add r (ring_mul r (ring_sub r a (ring_1 r)) s)
                               (ring_sub r s k))
                   (ring_sub r f (ring_1 r)):A`)) THEN
      ASM_SIMP_TAC[RING_OF_NUM];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `ring_sub r (ring_add r (ring_mul r a e) (ring_mul r b (ring_mul r s c)))
        (ring_1 r) =
      ring_add r (ring_add r (ring_mul r (ring_sub r a (ring_1 r)) e)
                             (ring_sub r e (ring_1 r)))
                 (ring_mul r b (ring_mul r s c)):A`
    SUBST1_TAC THENL
     [MP_TAC(RING_RULE
       `ring_sub r (ring_add r (ring_mul r a e) (ring_mul r b (ring_mul r s c)))
          (ring_1 r) =
        ring_add r (ring_add r (ring_mul r (ring_sub r a (ring_1 r)) e)
                               (ring_sub r e (ring_1 r)))
                   (ring_mul r b (ring_mul r s c)):A`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[RING_MUL]]];
    SUBGOAL_THEN
     `ring_sub r (ring_add r (ring_mul r c (ring_mul r s b)) (ring_mul r d f))
        (ring_1 r) =
      ring_add r (ring_mul r c (ring_mul r s b))
        (ring_add r (ring_mul r (ring_sub r d (ring_1 r)) f)
                    (ring_sub r f (ring_1 r))):A`
    SUBST1_TAC THENL
     [MP_TAC(RING_RULE
       `ring_sub r (ring_add r (ring_mul r c (ring_mul r s b))
                               (ring_mul r d f)) (ring_1 r) =
        ring_add r (ring_mul r c (ring_mul r s b))
          (ring_add r (ring_mul r (ring_sub r d (ring_1 r)) f)
                      (ring_sub r f (ring_1 r))):A`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[RING_MUL];
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]];
    MP_TAC(RING_RULE
     `ring_sub r e f = ring_mul r s (ring_sub r a d)
      ==> ring_sub r (ring_add r (ring_mul r a e)
                      (ring_mul r b (ring_mul r s c)))
            (ring_add r (ring_mul r c (ring_mul r s b)) (ring_mul r d f)) =
          ring_mul r (ring_add r (ring_mul r a s) f) (ring_sub r a (d:A))`) THEN
    ASM_SIMP_TAC[]]);;

let RING_MAT2_DIAGONAL_POW = prove
 (`!r a d:A n.
        a IN ring_carrier r /\ d IN ring_carrier r
        ==> group_pow (general_linear_group r)
              (ring_mat2 a (ring_0 r) (ring_0 r) d) n =
            ring_mat2 (ring_pow r a n) (ring_0 r) (ring_0 r) (ring_pow r d n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; ring_pow; GENERAL_LINEAR_GROUP;
                  RING_MATRIX_1_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_POW; RING_MAT2_EQ;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
               RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Trace and characteristic polynomial of a matrix: ring_matrix_trace a m is *)
(* the sum of the diagonal entries, ring_matrix_charpoly a m is              *)
(* Library/ring_det.ml's ring_charpoly of the entries (the determinant of    *)
(* X 1 - m over poly_ring a (:1)), as ring_matrix_det a m is ring_det of the *)
(* entries; the trace is minus the coefficient of X^(N-1)                    *)
(* (RING_MATRIX_TRACE_CHARPOLY). All three are invariant under conjugation   *)
(* by an invertible matrix (RING_MATRIX_DET_CONJUGATE;                       *)
(* RING_MATRIX_TRACE_CONJUGATE, by RING_SUM_TRACE_SIMILAR;                   *)
(* RING_MATRIX_CHARPOLY_CONJUGATE, by RING_CHARPOLY_SIMILAR) and commute     *)
(* with entrywise ring homomorphisms (RING_MATRIX_TRACE_MAP,                 *)
(* RING_MATRIX_CHARPOLY_MAP). In rank 2 the characteristic polynomial is the *)
(* trace and the determinant (RING_MATRIX_CHARPOLY_EQ_2, from                *)
(* Library/ring_det.ml's RING_CHARPOLY_EQ_CARD_2), and Cayley-Hamilton gives *)
(* tr(m m y) = tr m tr(m y) - det m tr y                                     *)
(* (RING_MATRIX_TRACE_CAYLEY_HAMILTON_2; RING_MATRIX_TRACE_MAT2 for          *)
(* ring_mat2), so elements of GL_2 with equal characteristic polynomials     *)
(* have powers with equal characteristic polynomials                         *)
(* (GENERAL_LINEAR_GROUP_CHARPOLY_POW_2;                                     *)
(* GENERAL_LINEAR_GROUP_DET_POW).                                            *)
(* Traces of products commute in rank 2 (RING_MATRIX_TRACE_MUL_SYM_2), and   *)
(* for a unipotent u (trace 2, determinant 1) and invertible y,              *)
(* tr(u y^-1 u y) = tr(y^-1 u y) forces tr(u y) = tr(y) over an integral     *)
(* domain (UNIPOTENT_CONJUGATE_TRACE_2: with u22 = 2 - u11, d (tr(u y) - tr  *)
(* y)^2 = -(tr(u y^-1 u y) - tr(y^-1 u y)) - d (y11^2 + 2 y12 y21 +          *)
(* y22^2)(det u - 1), d = 1/det y). In rank 2 the trace and the determinant  *)
(* are m11 + m22 and m11 m22 - m12 m21 (RING_MATRIX_TRACE_DET_2).            *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_trace = new_definition
 `ring_matrix_trace (a:A ring) (m:A^N^N) =
        ring_sum a (1..dimindex(:N)) (\i. m$i$i)`;;

let ring_matrix_charpoly = new_definition
 `ring_matrix_charpoly (a:A ring) (m:A^N^N) =
        ring_charpoly a (1..dimindex(:N)) (\i j. m$i$j)`;;

let RING_MATRIX_TRACE_MAP = prove
 (`!(a:A ring) (b:B ring) (f:A->B) (m:A^N^N).
        ring_homomorphism(a,b) f /\ ring_matrix a m
        ==> ring_matrix_trace b (ring_matrix_map f m) =
            f(ring_matrix_trace a m)`,
  REWRITE_TAC[ring_matrix; ring_matrix_trace] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM th) o
      rand o snd)) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  SIMP_TAC[IN_NUMSEG; RING_MATRIX_MAP_COMPONENT; o_THM]);;

let RING_MATRIX_CHARPOLY_MAP = prove
 (`!(a:A ring) (b:B ring) (f:A->B) (m:A^N^N).
        ring_homomorphism(a,b) f /\ ring_matrix a m
        ==> ring_matrix_charpoly b (ring_matrix_map f m) =
            f o ring_matrix_charpoly a m`,
  REWRITE_TAC[ring_matrix; ring_matrix_charpoly] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`; `1..dimindex(:N)`;
                 `\i j. (m:A^N^N)$i$j`] RING_CHARPOLY_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_CHARPOLY_EQ THEN
  SIMP_TAC[IN_NUMSEG; RING_MATRIX_MAP_COMPONENT]);;

let RING_MATRIX_TRACE_CHARPOLY = prove
 (`!(a:A ring) (m:A^N^N).
        ring_matrix a m
        ==> ring_matrix_trace a m =
            ring_neg a (coeff (dimindex(:N) - 1) (ring_matrix_charpoly a m))`,
  REWRITE_TAC[ring_matrix; ring_matrix_trace; ring_matrix_charpoly] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `1..dimindex(:N)`; `\i j. (m:A^N^N)$i$j`]
    RING_CHARPOLY_COEFF_TRACE) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; CARD_NUMSEG_1; NUMSEG_EMPTY; NOT_LT;
               DIMINDEX_GE_1] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_NEG_NEG THEN REWRITE_TAC[RING_SUM]);;

let RING_MATRIX_DET_CONJUGATE = prove
 (`!(r:A ring) (x:A^N^N) y.
        ring_matrix r x /\ ring_unit r (ring_matrix_det r x) /\
        ring_matrix r y
        ==> ring_matrix_det r
              (ring_matrix_mul r x
                (ring_matrix_mul r y (ring_matrix_inv r x))) =
            ring_matrix_det r y`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL; RING_MATRIX_INV;
               RING_MATRIX_DET_INV] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul r (ring_matrix_det r (y:A^N^N))
     (ring_mul r (ring_matrix_det r (x:A^N^N))
       (ring_inv r (ring_matrix_det r x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r x (ring_mul r y z) =
      ring_mul (r:A ring) y (ring_mul r x z)`) THEN
    SIMP_TAC[RING_MATRIX_DET; RING_INV];
    ASM_SIMP_TAC[RING_MUL_RINV; RING_MUL_RID; RING_MATRIX_DET]]);;

let RING_MATRIX_TRACE_CONJUGATE = prove
 (`!(r:A ring) (x:A^N^N) y.
        ring_matrix r x /\ ring_unit r (ring_matrix_det r x) /\
        ring_matrix r y
        ==> ring_matrix_trace r
              (ring_matrix_mul r x
                (ring_matrix_mul r y (ring_matrix_inv r x))) =
            ring_matrix_trace r y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix_trace] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (1..dimindex(:N))
     (\i. ring_sum r (1..dimindex(:N))
       (\j. ring_mul r ((x:A^N^N)$i$j)
             (ring_sum r (1..dimindex(:N))
               (\k. ring_mul r ((y:A^N^N)$j$k)
                               ((ring_matrix_inv r x)$k$i)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SIMP_TAC[IN_NUMSEG; RING_MATRIX_MUL_COMPONENT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A^N^N`] RING_MATRIX_MUL_LINV) THEN
  ASM_REWRITE_TAC[CART_EQ] THEN
  SIMP_TAC[RING_MATRIX_MUL_COMPONENT; RING_MATRIX_1_COMPONENT] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `\i j. (x:A^N^N)$i$j`;
                 `\i j. (y:A^N^N)$i$j`;
                 `\i j. (ring_matrix_inv r (x:A^N^N))$i$j`]
                RING_SUM_TRACE_SIMILAR) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
  ASM_SIMP_TAC[REWRITE_RULE[ring_matrix] RING_MATRIX_INV]);;

let RING_MATRIX_CHARPOLY_CONJUGATE = prove
 (`!(r:A ring) (x:A^N^N) y.
        ring_matrix r x /\ ring_unit r (ring_matrix_det r x) /\
        ring_matrix r y
        ==> ring_matrix_charpoly r
              (ring_matrix_mul r x
                (ring_matrix_mul r y (ring_matrix_inv r x))) =
            ring_matrix_charpoly r y`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV] THEN
  REWRITE_TAC[ring_matrix_charpoly] THEN
  TRANS_TAC EQ_TRANS
   `ring_charpoly (r:A ring) (1..dimindex(:N))
     (\i j. ring_sum r (1..dimindex(:N))
             (\v. ring_mul r
                   (ring_sum r (1..dimindex(:N))
                     (\u. ring_mul r ((x:A^N^N)$i$u) ((y:A^N^N)$u$v)))
                   ((ring_matrix_inv r x)$v$j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_CHARPOLY_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SIMP_TAC[IN_NUMSEG; RING_MATRIX_MUL_COMPONENT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A^N^N`] RING_MATRIX_MUL_LINV) THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A^N^N`] RING_MATRIX_MUL_RINV) THEN
  ASM_REWRITE_TAC[CART_EQ] THEN
  SIMP_TAC[RING_MATRIX_MUL_COMPONENT; RING_MATRIX_1_COMPONENT] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `\i j. (x:A^N^N)$i$j`;
                 `\i j. (y:A^N^N)$i$j`;
                 `\i j. (ring_matrix_inv r (x:A^N^N))$i$j`]
                RING_CHARPOLY_SIMILAR) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
  ASM_SIMP_TAC[REWRITE_RULE[ring_matrix] RING_MATRIX_INV]);;

let RING_MATRIX_TRACE_MAT2 = prove
 (`!r a b c d:A.
        a IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_trace r (ring_mat2 a b c d) = ring_add r a d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix_trace; DIMINDEX_2] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MAT2_COMPONENT]);;

let RING_MATRIX_TRACE_DET_2 = prove
 (`!(k:A ring) (m:A^2^2).
        ring_matrix k m
        ==> ring_matrix_trace k m = ring_add k (m$1$1) (m$2$2) /\
            ring_matrix_det k m =
            ring_sub k (ring_mul k (m$1$1) (m$2$2))
              (ring_mul k (m$1$2) (m$2$1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[RING_MAT2_EXPAND] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2;
    RING_MAT2_COMPONENT]);;

let RING_MATRIX_TRACE_CAYLEY_HAMILTON_2 = prove
 (`!r (m:A^2^2) y.
        ring_matrix r m /\ ring_matrix r y
        ==> ring_matrix_trace r
              (ring_matrix_mul r m (ring_matrix_mul r m y)) =
            ring_sub r
             (ring_mul r (ring_matrix_trace r m)
                         (ring_matrix_trace r (ring_matrix_mul r m y)))
             (ring_mul r (ring_matrix_det r m) (ring_matrix_trace r y))`,
  let tac th =
    REPEAT(W(fun (asl,w) ->
      let t = find_term (can (PART_MATCH (lhand o rand) th)) w in
      MP_TAC(PART_MATCH (lhand o rand) th t) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
                      DISCH_THEN SUBST1_TAC])) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBST1_TAC(ISPEC t RING_MAT2_EXPAND))
   [`m:A^2^2`; `y:A^2^2`] THEN
  tac RING_MATRIX_MUL_MAT2 THEN tac RING_MATRIX_DET_MAT2 THEN
  tac RING_MATRIX_TRACE_MAT2 THEN RING_TAC);;

let RING_MATRIX_CHARPOLY_EQ_2 = prove
 (`!r (m1:A^2^2) (m2:A^2^2).
        ring_matrix r m1 /\ ring_matrix r m2
        ==> (ring_matrix_charpoly r m1 = ring_matrix_charpoly r m2 <=>
             ring_matrix_trace r m1 = ring_matrix_trace r m2 /\
             ring_matrix_det r m1 = ring_matrix_det r m2)`,
  REWRITE_TAC[ring_matrix; ring_matrix_charpoly; ring_matrix_trace;
              ring_matrix_det; DIMINDEX_2] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `1..2`; `\i j. (m1:A^2^2)$i$j`;
                 `\i j. (m2:A^2^2)$i$j`] RING_CHARPOLY_EQ_CARD_2) THEN
  REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; IN_NUMSEG] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[]);;

let GENERAL_LINEAR_GROUP_DET_POW = prove
 (`!r (m:A^N^N) n.
        m IN group_carrier(general_linear_group r)
        ==> ring_matrix_det r (group_pow (general_linear_group r) m n) =
            ring_pow r (ring_matrix_det r m) n`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[group_pow; ring_pow] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_DET_1] THEN
  MP_TAC(ISPECL [`general_linear_group(r:A ring):(A^N^N)group`;
                 `m:A^N^N`; `n:num`] GROUP_POW) THEN
  UNDISCH_TAC
   `m IN group_carrier(general_linear_group(r:A ring):(A^N^N)group)` THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_DET_MUL]);;

let GENERAL_LINEAR_GROUP_CHARPOLY_POW_2 = prove
 (`!r (m1:A^2^2) (m2:A^2^2) n.
        m1 IN group_carrier(general_linear_group r) /\
        m2 IN group_carrier(general_linear_group r) /\
        ring_matrix_charpoly r m1 = ring_matrix_charpoly r m2
        ==> ring_matrix_charpoly r (group_pow (general_linear_group r) m1 n) =
            ring_matrix_charpoly r (group_pow (general_linear_group r) m2 n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ring_matrix r (group_pow (general_linear_group r) (m1:A^2^2) n) /\
        ring_matrix r (group_pow (general_linear_group r) (m2:A^2^2) n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`general_linear_group(r:A ring):(A^2^2)group`;
                   `m1:A^2^2`; `n:num`] GROUP_POW) THEN
    MP_TAC(ISPECL [`general_linear_group(r:A ring):(A^2^2)group`;
                   `m2:A^2^2`; `n:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix r (m1:A^2^2) /\ ring_matrix r (m2:A^2^2)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `m1 IN group_carrier(general_linear_group(r:A ring):
                                     (A^2^2)group)` THEN
    UNDISCH_TAC `m2 IN group_carrier(general_linear_group(r:A ring):
                                     (A^2^2)group)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m1:A^2^2`; `m2:A^2^2`]
                RING_MATRIX_CHARPOLY_EQ_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`r:A ring`; rand(lhand w); rand(rand w)]
                  RING_MATRIX_CHARPOLY_EQ_2)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_DET_POW] THEN
  SUBGOAL_THEN
   `!n. ring_matrix_trace r (group_pow (general_linear_group r) (m1:A^2^2) n) =
        ring_matrix_trace r (group_pow (general_linear_group r) (m2:A^2^2) n) /\
        ring_matrix_trace r
         (group_pow (general_linear_group r) (m1:A^2^2) (SUC n)) =
        ring_matrix_trace r
         (group_pow (general_linear_group r) (m2:A^2^2) (SUC n))`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_RID];
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (BINOP_CONV o RAND_CONV) [group_pow] THEN
    GEN_REWRITE_TAC (BINOP_CONV o RAND_CONV o RAND_CONV) [group_pow] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_CAYLEY_HAMILTON_2] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let RING_MATRIX_TRACE_MUL_SYM_2 = prove
 (`!r (x:A^2^2) y.
        ring_matrix r x /\ ring_matrix r y
        ==> ring_matrix_trace r (ring_matrix_mul r x y) =
            ring_matrix_trace r (ring_matrix_mul r y x)`,
  let tac th =
    REPEAT(W(fun (asl,w) ->
      let t = find_term (can (PART_MATCH (lhand o rand) th)) w in
      MP_TAC(PART_MATCH (lhand o rand) th t) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
                      DISCH_THEN SUBST1_TAC])) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBST1_TAC(ISPEC t RING_MAT2_EXPAND))
   [`x:A^2^2`; `y:A^2^2`] THEN
  tac RING_MATRIX_MUL_MAT2 THEN tac RING_MATRIX_TRACE_MAT2 THEN RING_TAC);;

let UNIPOTENT_CONJUGATE_TRACE_2 = prove
 (`!r (u:A^2^2) y.
        integral_domain r /\ ring_matrix r u /\ ring_matrix r y /\
        ring_unit r (ring_matrix_det r y) /\
        ring_matrix_trace r u = ring_add r (ring_1 r) (ring_1 r) /\
        ring_matrix_det r u = ring_1 r /\
        ring_matrix_trace r
         (ring_matrix_mul r u
           (ring_matrix_mul r (ring_matrix_inv r y) (ring_matrix_mul r u y))) =
        ring_matrix_trace r
         (ring_matrix_mul r (ring_matrix_inv r y) (ring_matrix_mul r u y))
        ==> ring_matrix_trace r (ring_matrix_mul r u y) =
            ring_matrix_trace r y`,
  let tac th =
    REPEAT(W(fun (asl,w) ->
      let t = find_term (can (PART_MATCH (lhand o rand) th)) w in
      MP_TAC(PART_MATCH (lhand o rand) th t) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
                      DISCH_THEN SUBST1_TAC])) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
  MAP_EVERY (fun t -> SUBST1_TAC(ISPEC t RING_MAT2_EXPAND))
   [`u:A^2^2`; `y:A^2^2`] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ring_unit] o check (fun th ->
      can (find_term ((=) `ring_unit:A ring->A->bool`)) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  tac RING_MATRIX_DET_MAT2 THEN tac RING_MATRIX_INV_MAT2 THEN
  tac RING_MATRIX_MUL_MAT2 THEN tac RING_MATRIX_TRACE_MAT2 THEN
  tac RING_MATRIX_DET_MAT2 THEN
  MAP_EVERY ABBREV_TAC
   [`a1 = (u:A^2^2)$1$1`; `a2 = (u:A^2^2)$1$2`; `a3 = (u:A^2^2)$2$1`;
    `a4 = (u:A^2^2)$2$2`; `b1 = (y:A^2^2)$1$1`; `b2 = (y:A^2^2)$1$2`;
    `b3 = (y:A^2^2)$2$1`; `b4 = (y:A^2^2)$2$2`] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_inv r (ring_sub r (ring_mul r b1 b4) (ring_mul r b2 b3)) = (d:A)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[] THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th)) &&
    can (term_match [] `(x:A^2^2)$i$j`) (lhs(concl th))))) THEN
  SUBGOAL_THEN
   `a4 = ring_sub r (ring_add r (ring_1 r) (ring_1 r)) (a1:A)`
  SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `ring_add r (ring_1 r) (ring_1 r):A`)) THEN
    UNDISCH_TAC `(a4:A) IN ring_carrier r` THEN
    UNDISCH_TAC `(a1:A) IN ring_carrier r` THEN RING_TAC;
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let l,rr = dest_eq w in
    let x = mk_comb(mk_comb(`ring_sub (r:A ring)`,l),rr) in
    SUBGOAL_THEN (mk_eq(mk_comb(mk_comb(`ring_mul (r:A ring)`,`d:A`),
                                mk_comb(mk_comb(`ring_mul (r:A ring)`,x),x)),
                        `ring_0 (r:A ring)`)) MP_TAC) THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `ring_1 r:A` &&
      can (find_term ((=) `a2:A`)) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `d:A`)) (concl th) &&
      can (find_term ((=) `a3:A`)) (concl th))) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `(x:A) IN ring_carrier r`) (concl th)))) THEN
    RING_TAC;
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let x = rand(rand(lhand(lhand w))) in
    SUBGOAL_THEN (mk_comb(mk_comb(`(IN):A->(A->bool)->bool`, x),
                          `ring_carrier (r:A ring)`)) ASSUME_TAC THENL
     [RING_CARRIER_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL] THEN
  DISCH_THEN DISJ_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `ring_1 r:A` &&
      can (find_term ((=) `b4:A`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) RING_MUL_RZERO
                       (lhand(lhand w)))) THEN
    ANTS_TAC THENL [RING_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC `integral_domain (r:A ring)` THEN
    REWRITE_TAC[integral_domain] THEN MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `ring_0 r:A`)) THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) RING_SUB_EQ_0
                       (lhand w))) THEN
    ANTS_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC;
                    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The congruence subgroups of SL_2(Z): Gamma(n) as the kernel of reduction  *)
(* mod n, and Gamma_1(n), Gamma_0(n) defined by congruences on the entries.  *)
(* For n = 0, integer_mod_ring 0 is the integers and Gamma(0) is trivial.    *)
(* ------------------------------------------------------------------------- *)

let FORALL_RING_MAT2 = prove
 (`!P. (!m:A^2^2. P m) <=> (!a b c d. P(ring_mat2 a b c d))`,
  MESON_TAC[RING_MAT2_EXPAND]);;

let IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2 = prove
 (`!a b c d.
        ring_mat2 a b c d IN
        group_carrier(special_linear_group integer_ring) <=>
        a * d - b * c = &1`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; INTEGER_RING; IN_UNIV;
              ring_sub; GSYM INT_SUB]);;

let SPECIAL_LINEAR_GROUP_INTEGER_MAT2 = prove
 (`group_id(special_linear_group integer_ring) =
   ring_mat2 (&1) (&0) (&0) (&1) /\
   (!a b c d.
        a * d - b * c = &1
        ==> group_inv(special_linear_group integer_ring) (ring_mat2 a b c d) =
            ring_mat2 d (--b) (--c) a) /\
   (!a b c d a' b' c' d'.
        group_mul(special_linear_group integer_ring)
         (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
        ring_mat2 (a * a' + b * c') (a * b' + b * d')
                  (c * a' + d * c') (c * b' + d * d'))`,
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; RING_MATRIX_1_MAT2; INTEGER_RING] THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_INV_MAT2_DET_1; INTEGER_RING;
           IN_UNIV; ring_sub; GSYM INT_SUB]);;

let congruence_subgroup_0 = new_definition
 `congruence_subgroup_0 n =
        {m:int^2^2 | m IN group_carrier(special_linear_group integer_ring) /\
                     &n divides m$2$1}`;;

let congruence_subgroup_1 = new_definition
 `congruence_subgroup_1 n =
        {m:int^2^2 | m IN group_carrier(special_linear_group integer_ring) /\
                     (m$1$1 == &1) (mod &n) /\ &n divides m$2$1 /\
                     (m$2$2 == &1) (mod &n)}`;;

let principal_congruence_subgroup = new_definition
 `principal_congruence_subgroup n =
        group_kernel (special_linear_group integer_ring:(int^2^2)group,
                      special_linear_group (integer_mod_ring n))
                     (ring_matrix_map (ring_of_int (integer_mod_ring n)))`;;

let IN_CONGRUENCE_SUBGROUP_0_MAT2 = prove
 (`!n a b c d.
        ring_mat2 a b c d IN congruence_subgroup_0 n <=>
        a * d - b * c = &1 /\ &n divides c`,
  REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_COMPONENT]);;

let IN_CONGRUENCE_SUBGROUP_1_MAT2 = prove
 (`!n a b c d.
        ring_mat2 a b c d IN congruence_subgroup_1 n <=>
        a * d - b * c = &1 /\ (a == &1) (mod &n) /\ &n divides c /\
        (d == &1) (mod &n)`,
  REWRITE_TAC[congruence_subgroup_1; IN_ELIM_THM;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_COMPONENT]);;

let IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2 = prove
 (`!n a b c d.
        ring_mat2 a b c d IN principal_congruence_subgroup n <=>
        a * d - b * c = &1 /\ (a == &1) (mod &n) /\ &n divides b /\
        &n divides c /\ (d == &1) (mod &n)`,
  REWRITE_TAC[principal_congruence_subgroup; group_kernel; IN_ELIM_THM;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2; SPECIAL_LINEAR_GROUP; RING_MATRIX_1_MAT2;
              RING_MAT2_EQ; INTEGER_MOD_RING_OF_INT; INTEGER_MOD_RING] THEN
  REWRITE_TAC[INT_REM_EQ; INT_REM_EQ_0] THEN CONV_TAC TAUT);;

let CONGRUENCE_SUBGROUP_0 = prove
 (`!n. congruence_subgroup_0 n subgroup_of special_linear_group integer_ring`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[congruence_subgroup_0] THEN SET_TAC[];
    REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
             IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
    CONV_TAC INTEGER_RULE]);;

let CONGRUENCE_SUBGROUP_1 = prove
 (`!n. congruence_subgroup_1 n subgroup_of special_linear_group integer_ring`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[congruence_subgroup_1] THEN SET_TAC[];
    REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                IN_CONGRUENCE_SUBGROUP_1_MAT2] THEN
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_1_MAT2] THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
             IN_CONGRUENCE_SUBGROUP_1_MAT2] THEN
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_1_MAT2;
                SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
    CONV_TAC INTEGER_RULE]);;

let PRINCIPAL_CONGRUENCE_SUBGROUP = prove
 (`!n. principal_congruence_subgroup n normal_subgroup_of
       special_linear_group integer_ring`,
  GEN_TAC THEN REWRITE_TAC[principal_congruence_subgroup] THEN
  MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_SPECIAL_LINEAR_GROUP THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

let CONGRUENCE_SUBGROUPS_SUBSET = prove
 (`!n. principal_congruence_subgroup n SUBSET congruence_subgroup_1 n /\
       congruence_subgroup_1 n SUBSET congruence_subgroup_0 n`,
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              IN_CONGRUENCE_SUBGROUP_1_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Scalar matrices, which are central, and the projective groups PGL_N(r)    *)
(* and PSL_N(r) as quotients by the normal subgroups of scalar matrices.     *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_scalar = new_definition
 `(ring_matrix_scalar (r:A ring) (c:A)):A^N^N =
        lambda i j. if i = j then c else ring_0 r`;;

let RING_MATRIX_SCALAR_COMPONENT = prove
 (`!r (c:A) i j.
        1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
        ==> (ring_matrix_scalar r c:A^N^N)$i$j =
            if i = j then c else ring_0 r`,
  SIMP_TAC[ring_matrix_scalar; LAMBDA_BETA]);;

let RING_MATRIX_SCALAR = prove
 (`!r (c:A).
        c IN ring_carrier r ==> ring_matrix r (ring_matrix_scalar r c:A^N^N)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_SCALAR_COMPONENT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]);;

let RING_MATRIX_SCALAR_1 = prove
 (`!r:A ring. ring_matrix_scalar r (ring_1 r):A^N^N = ring_matrix_1 r`,
  SIMP_TAC[CART_EQ; RING_MATRIX_SCALAR_COMPONENT; RING_MATRIX_1_COMPONENT]);;

let RING_MATRIX_MUL_SCALAR = prove
 (`!r c (m:A^N^N).
        c IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_mul r (ring_matrix_scalar r c) m =
              (lambda i j. ring_mul r c (m$i$j)) /\
            ring_matrix_mul r m (ring_matrix_scalar r c) =
              (lambda i j. ring_mul r c (m$i$j))`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MUL_COMPONENT; LAMBDA_BETA] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum (r:A ring) (1..dimindex(:N))
        (\k. if k = i then ring_mul r c ((m:A^N^N)$i$j) else ring_0 r)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT] THEN
      ASM_CASES_TAC `k:num = i` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(i:num = k)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[]; ASM_SIMP_TAC[RING_MUL_LZERO]];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; RING_MUL]];
    TRANS_TAC EQ_TRANS
     `ring_sum (r:A ring) (1..dimindex(:N))
        (\k. if k = j then ring_mul r c ((m:A^N^N)$i$j) else ring_0 r)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT] THEN
      ASM_CASES_TAC `k:num = j` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO] THEN ASM_MESON_TAC[RING_MUL_SYM];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; RING_MUL]]]);;

let RING_MATRIX_SCALAR_CENTRAL = prove
 (`!r c (m:A^N^N).
        c IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_mul r (ring_matrix_scalar r c) m =
            ring_matrix_mul r m (ring_matrix_scalar r c)`,
  SIMP_TAC[RING_MATRIX_MUL_SCALAR]);;

let RING_MATRIX_SCALAR_MUL = prove
 (`!r c d:A.
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r (ring_matrix_scalar r c)
                              (ring_matrix_scalar r d):A^N^N =
            ring_matrix_scalar r (ring_mul r c d)`,
  SIMP_TAC[RING_MATRIX_MUL_SCALAR; RING_MATRIX_SCALAR] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_SCALAR_COMPONENT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO]);;

let RING_MATRIX_DET_SCALAR = prove
 (`!r c:A.
        c IN ring_carrier r
        ==> ring_matrix_det r (ring_matrix_scalar r c:A^N^N) =
            ring_pow r c (dimindex(:N))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix_det] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_DIAGONAL o lhand o snd) THEN
  SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MATRIX_SCALAR_COMPONENT] THEN
  DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS `ring_product (r:A ring) (1..dimindex(:N)) (\i. c)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN
    SIMP_TAC[IN_NUMSEG; RING_MATRIX_SCALAR_COMPONENT];
    ASM_SIMP_TAC[RING_PRODUCT_CONST; FINITE_NUMSEG; CARD_NUMSEG_1]]);;

let SCALAR_NORMAL_SUBGROUP_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        {ring_matrix_scalar r c:A^N^N | c | ring_unit r c}
        normal_subgroup_of general_linear_group r`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!c:A. ring_unit r c
          ==> ring_matrix_scalar r c:A^N^N IN
              group_carrier(general_linear_group r)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_DET_SCALAR; RING_UNIT_POW;
             RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[normal_subgroup_of; subgroup_of] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBSET; FORALL_IN_GSPEC];
    REWRITE_TAC[IN_ELIM_THM; GENERAL_LINEAR_GROUP] THEN
    EXISTS_TAC `ring_1 r:A` THEN
    REWRITE_TAC[RING_UNIT_1; RING_MATRIX_SCALAR_1];
    REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `ring_inv r c:A` THEN
    ASM_SIMP_TAC[RING_UNIT_INV] THEN MATCH_MP_TAC GROUP_LINV_UNIQUE THEN
    ASM_SIMP_TAC[RING_UNIT_INV] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_UNIT_IN_CARRIER; RING_INV;
                 RING_MUL_RINV; RING_MATRIX_SCALAR_1];
    REWRITE_TAC[FORALL_IN_GSPEC; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN X_GEN_TAC `d:A` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; GENERAL_LINEAR_GROUP] THEN
    EXISTS_TAC `ring_mul r c d:A` THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_MATRIX_SCALAR_MUL; RING_UNIT_IN_CARRIER];
    X_GEN_TAC `m:A^N^N` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[left_coset; right_coset; group_setmul;
                GENERAL_LINEAR_GROUP] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    ASM_MESON_TAC[RING_MATRIX_SCALAR_CENTRAL; RING_UNIT_IN_CARRIER]]);;

let SCALAR_NORMAL_SUBGROUP_SPECIAL_LINEAR_GROUP = prove
 (`!r:A ring.
        {ring_matrix_scalar r c:A^N^N | c |
         c IN ring_carrier r /\ ring_pow r c (dimindex(:N)) = ring_1 r}
        normal_subgroup_of special_linear_group r`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!c:A. c IN ring_carrier r /\ ring_pow r c (dimindex(:N)) = ring_1 r
          ==> ring_unit r c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `c:A`; `dimindex(:N)`] RING_UNIT_POW_EQ) THEN
    ASM_REWRITE_TAC[RING_UNIT_1; DIMINDEX_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A. c IN ring_carrier r /\ ring_pow r c (dimindex(:N)) = ring_1 r
          ==> ring_matrix_scalar r c:A^N^N IN
              group_carrier(special_linear_group r)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_DET_SCALAR];
    ALL_TAC] THEN
  REWRITE_TAC[normal_subgroup_of; subgroup_of] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_MESON_TAC[];
    REWRITE_TAC[IN_ELIM_THM; SPECIAL_LINEAR_GROUP] THEN
    EXISTS_TAC `ring_1 r:A` THEN
    REWRITE_TAC[RING_1; RING_POW_ONE; RING_MATRIX_SCALAR_1];
    REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `ring_inv r c:A` THEN
    ASM_SIMP_TAC[RING_INV; RING_POW_INV; RING_INV_1] THEN
    MATCH_MP_TAC GROUP_LINV_UNIQUE THEN
    ASM_SIMP_TAC[RING_INV; RING_POW_INV; RING_INV_1] THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_INV; RING_MUL_RINV;
                 RING_MATRIX_SCALAR_1];
    REWRITE_TAC[FORALL_IN_GSPEC; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    X_GEN_TAC `c:A` THEN REPEAT DISCH_TAC THEN X_GEN_TAC `d:A` THEN
    REPEAT DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; SPECIAL_LINEAR_GROUP] THEN
    EXISTS_TAC `ring_mul r c d:A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_MUL_POW; RING_MATRIX_SCALAR_MUL;
                 RING_MUL_LID; RING_1];
    X_GEN_TAC `m:A^N^N` THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[left_coset; right_coset; group_setmul;
                SPECIAL_LINEAR_GROUP] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    ASM_MESON_TAC[RING_MATRIX_SCALAR_CENTRAL]]);;

let projective_general_linear_group = new_definition
 `projective_general_linear_group (r:A ring) =
        quotient_group (general_linear_group r:(A^N^N)group)
                       {ring_matrix_scalar r c | c | ring_unit r c}`;;

let projective_special_linear_group = new_definition
 `projective_special_linear_group (r:A ring) =
        quotient_group (special_linear_group r:(A^N^N)group)
          {ring_matrix_scalar r c | c |
           c IN ring_carrier r /\ ring_pow r c (dimindex(:N)) = ring_1 r}`;;

let GROUP_EPIMORPHISM_PROJECTIVE_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        group_epimorphism
         (general_linear_group r:(A^N^N)group,
          projective_general_linear_group r)
         (right_coset (general_linear_group r)
                      {ring_matrix_scalar r c | c | ring_unit r c})`,
  REWRITE_TAC[projective_general_linear_group] THEN
  SIMP_TAC[GROUP_EPIMORPHISM_RIGHT_COSET;
           SCALAR_NORMAL_SUBGROUP_GENERAL_LINEAR_GROUP]);;

let GROUP_EPIMORPHISM_PROJECTIVE_SPECIAL_LINEAR_GROUP = prove
 (`!r:A ring.
        group_epimorphism
         (special_linear_group r:(A^N^N)group,
          projective_special_linear_group r)
         (right_coset (special_linear_group r)
           {ring_matrix_scalar r c | c |
            c IN ring_carrier r /\ ring_pow r c (dimindex(:N)) = ring_1 r})`,
  REWRITE_TAC[projective_special_linear_group] THEN
  SIMP_TAC[GROUP_EPIMORPHISM_RIGHT_COSET;
           SCALAR_NORMAL_SUBGROUP_SPECIAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Sums of matrices, matrices with a single nonzero entry, transvections     *)
(* (elementary matrices), and the centres of GL_N(r) and SL_N(r): a matrix   *)
(* commuting with all transvections is scalar.                               *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_add = new_definition
 `(ring_matrix_add (r:A ring) (m1:A^N^M) (m2:A^N^M)):A^N^M =
        lambda i j. ring_add r (m1$i$j) (m2$i$j)`;;

let RING_MATRIX_ADD_COMPONENT = prove
 (`!r (m1:A^N^M) m2 i j.
        1 <= i /\ i <= dimindex(:M) /\ 1 <= j /\ j <= dimindex(:N)
        ==> (ring_matrix_add r m1 m2)$i$j = ring_add r (m1$i$j) (m2$i$j)`,
  SIMP_TAC[ring_matrix_add; LAMBDA_BETA]);;

let RING_MATRIX_ADD = prove
 (`!r (m1:A^N^M) m2.
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix r (ring_matrix_add r m1 m2)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_ADD_COMPONENT; RING_ADD]);;

let RING_MATRIX_MUL_ADD = prove
 (`(!r (m:A^N^M) (m1:A^P^N) m2.
        ring_matrix r m /\ ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_mul r m (ring_matrix_add r m1 m2) =
            ring_matrix_add r (ring_matrix_mul r m m1)
                              (ring_matrix_mul r m m2)) /\
   (!r (m1:A^N^M) m2 (m:A^P^N).
        ring_matrix r m1 /\ ring_matrix r m2 /\ ring_matrix r m
        ==> ring_matrix_mul r (ring_matrix_add r m1 m2) m =
            ring_matrix_add r (ring_matrix_mul r m1 m)
                              (ring_matrix_mul r m2 m))`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_ADD_COMPONENT; RING_MATRIX_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_ADD_LDISTRIB;
               RING_ADD_RDISTRIB]);;

let ring_matrix_single = new_definition
 `(ring_matrix_single (r:A ring) i j c):A^N^M =
        lambda k l. if k = i /\ l = j then c else ring_0 r`;;

let RING_MATRIX_SINGLE_COMPONENT = prove
 (`!r i j (c:A) k l.
        1 <= k /\ k <= dimindex(:M) /\ 1 <= l /\ l <= dimindex(:N)
        ==> (ring_matrix_single r i j c:A^N^M)$k$l =
            if k = i /\ l = j then c else ring_0 r`,
  SIMP_TAC[ring_matrix_single; LAMBDA_BETA]);;

let RING_MATRIX_SINGLE = prove
 (`!r i j (c:A).
        c IN ring_carrier r
        ==> ring_matrix r (ring_matrix_single r i j c:A^N^M)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_SINGLE_COMPONENT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]);;

let RING_MATRIX_MUL_SINGLE = prove
 (`(!r (m:A^N^M) i j (c:A) k l.
        ring_matrix r m /\ c IN ring_carrier r /\
        1 <= i /\ i <= dimindex(:N) /\
        1 <= k /\ k <= dimindex(:M) /\ 1 <= l /\ l <= dimindex(:P)
        ==> (ring_matrix_mul r m (ring_matrix_single r i j c:A^P^N))$k$l =
            if l = j then ring_mul r (m$k$i) c else ring_0 r) /\
   (!r (m:A^P^N) i j (c:A) k l.
        ring_matrix r m /\ c IN ring_carrier r /\
        1 <= j /\ j <= dimindex(:N) /\
        1 <= k /\ k <= dimindex(:M) /\ 1 <= l /\ l <= dimindex(:P)
        ==> (ring_matrix_mul r (ring_matrix_single r i j c:A^N^M) m)$k$l =
            if k = i then ring_mul r c (m$j$l) else ring_0 r)`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT] THENL
   [ASM_CASES_TAC `l:num = j` THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum (r:A ring) (1..dimindex(:N))
         (\s. if s = i then ring_mul r ((m:A^N^M)$k$i) c else ring_0 r)` THEN
      CONJ_TAC THENL
       [ALL_TAC; ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; RING_MUL]] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_SINGLE_COMPONENT] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
      X_GEN_TAC `s:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_SINGLE_COMPONENT; RING_MUL_RZERO]];
    ASM_CASES_TAC `k:num = i` THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum (r:A ring) (1..dimindex(:N))
         (\s. if s = j then ring_mul r c ((m:A^P^N)$j$l) else ring_0 r)` THEN
      CONJ_TAC THENL
       [ALL_TAC; ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; RING_MUL]] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_SINGLE_COMPONENT] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
      X_GEN_TAC `s:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_SINGLE_COMPONENT; RING_MUL_LZERO]]]);;

let ring_matrix_transvection = new_definition
 `(ring_matrix_transvection (r:A ring) i j c):A^N^N =
        lambda k l. if k = l then ring_1 r
                    else if k = i /\ l = j then c else ring_0 r`;;

let RING_MATRIX_TRANSVECTION_COMPONENT = prove
 (`!r i j (c:A) k l.
        1 <= k /\ k <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
        ==> (ring_matrix_transvection r i j c:A^N^N)$k$l =
            if k = l then ring_1 r
            else if k = i /\ l = j then c else ring_0 r`,
  SIMP_TAC[ring_matrix_transvection; LAMBDA_BETA]);;

let RING_MATRIX_TRANSVECTION = prove
 (`!r i j (c:A).
        c IN ring_carrier r
        ==> ring_matrix r (ring_matrix_transvection r i j c:A^N^N)`,
  SIMP_TAC[ring_matrix; RING_MATRIX_TRANSVECTION_COMPONENT] THEN
  REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[RING_0; RING_1]);;

let RING_MATRIX_TRANSVECTION_ADD = prove
 (`!r i j (c:A).
        c IN ring_carrier r /\ ~(i = j)
        ==> ring_matrix_transvection r i j c:A^N^N =
            ring_matrix_add r (ring_matrix_1 r) (ring_matrix_single r i j c)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_COMPONENT; RING_MATRIX_ADD_COMPONENT;
               RING_MATRIX_1_COMPONENT; RING_MATRIX_SINGLE_COMPONENT] THEN
  ASM_CASES_TAC `k:num = l` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~(l:num = i /\ l = j)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[]; SIMP_TAC[RING_ADD_RZERO; RING_1]];
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0]]);;

let RING_MATRIX_DET_TRANSVECTION = prove
 (`!r i j (c:A).
        c IN ring_carrier r /\ ~(i = j)
        ==> ring_matrix_det r (ring_matrix_transvection r i j c:A^N^N) =
            ring_1 r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix_det] THEN
  TRANS_TAC EQ_TRANS
   `ring_product (r:A ring) (1..dimindex(:N))
     (\k. (ring_matrix_transvection r i j c:A^N^N)$k$k)` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP
     (ARITH_RULE `~(i:num = j) ==> i < j \/ j < i`)) THENL
     [MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`;
                     `\k l. (ring_matrix_transvection r i j c:A^N^N)$k$l`]
                    RING_DET_UPPERTRIANGULAR);
      MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`;
                     `\k l. (ring_matrix_transvection r i j c:A^N^N)$k$l`]
                    RING_DET_LOWERTRIANGULAR)] THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `l:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_COMPONENT] THEN
    SUBGOAL_THEN `~(k:num = l) /\ ~(k = i /\ l = j)`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN
    SIMP_TAC[IN_NUMSEG; RING_MATRIX_TRANSVECTION_COMPONENT]]);;

let IN_GENERAL_LINEAR_GROUP_TRANSVECTION = prove
 (`!r i j (c:A).
        c IN ring_carrier r /\ ~(i = j)
        ==> ring_matrix_transvection r i j c:A^N^N IN
            group_carrier(general_linear_group r)`,
  SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_TRANSVECTION;
           RING_MATRIX_DET_TRANSVECTION; RING_UNIT_1]);;

let IN_SPECIAL_LINEAR_GROUP_TRANSVECTION = prove
 (`!r i j (c:A).
        c IN ring_carrier r /\ ~(i = j)
        ==> ring_matrix_transvection r i j c:A^N^N IN
            group_carrier(special_linear_group r)`,
  SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_TRANSVECTION;
           RING_MATRIX_DET_TRANSVECTION]);;

let RING_MATRIX_MUL_TRANSVECTION = prove
 (`(!r (m:A^N^N) i j c k l.
        ring_matrix r m /\ c IN ring_carrier r /\ ~(i = j) /\
        1 <= i /\ i <= dimindex(:N) /\
        1 <= k /\ k <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
        ==> (ring_matrix_mul r m (ring_matrix_transvection r i j c))$k$l =
            if l = j then ring_add r (m$k$l) (ring_mul r (m$k$i) c)
            else m$k$l) /\
   (!r (m:A^N^N) i j c k l.
        ring_matrix r m /\ c IN ring_carrier r /\ ~(i = j) /\
        1 <= j /\ j <= dimindex(:N) /\
        1 <= k /\ k <= dimindex(:N) /\ 1 <= l /\ l <= dimindex(:N)
        ==> (ring_matrix_mul r (ring_matrix_transvection r i j c) m)$k$l =
            if k = i then ring_add r (m$k$l) (ring_mul r c (m$j$l))
            else m$k$l)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_ADD; RING_MATRIX_MUL_ADD;
               RING_MATRIX_1; RING_MATRIX_SINGLE; RING_MATRIX_ADD_COMPONENT;
               RING_MATRIX_MUL_RID; RING_MATRIX_MUL_LID;
               RING_MATRIX_MUL_SINGLE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
  ASM_SIMP_TAC[RING_ADD_RZERO]);;

let RING_MATRIX_COMMUTES_TRANSVECTIONS = prove
 (`!r (m:A^N^N).
        ring_matrix r m /\
        (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
               ~(i = j)
               ==> ring_matrix_mul r m
                     (ring_matrix_transvection r i j (ring_1 r)) =
                   ring_matrix_mul r
                     (ring_matrix_transvection r i j (ring_1 r)) m)
        ==> m = ring_matrix_scalar r (m$1$1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comm")) THEN
  ASSUME_TAC(REWRITE_RULE[ring_matrix] (ASSUME `ring_matrix r (m:A^N^N)`)) THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_SCALAR_COMPONENT] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    ASM_CASES_TAC `k = 1` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "comm" (MP_TAC o SPECL [`k:num`; `1`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL; DIMINDEX_GE_1]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\a:A^N^N. a$k$1`) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_TRANSVECTION; LE_REFL; DIMINDEX_GE_1;
                 RING_1; RING_MUL_RID; RING_MUL_LID] THEN
    ASM_SIMP_TAC[RING_ADD_LCANCEL; LE_REFL; DIMINDEX_GE_1];
    USE_THEN "comm" (MP_TAC o SPECL [`l:num`; `k:num`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\a:A^N^N. a$k$k`) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_TRANSVECTION; RING_1; RING_MUL_RID] THEN
    ASM_SIMP_TAC[RING_ADD_EQ_LEFT]]);;
let RING_MATRIX_SCALAR_EQ = prove
 (`!r (c:A).
        ring_matrix r (ring_matrix_scalar r c:A^N^N) <=> c IN ring_carrier r`,
  REPEAT GEN_TAC THEN EQ_TAC THEN REWRITE_TAC[RING_MATRIX_SCALAR] THEN
  REWRITE_TAC[ring_matrix] THEN DISCH_THEN(MP_TAC o SPECL [`1`; `1`]) THEN
  SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; LE_REFL; DIMINDEX_GE_1]);;

let IN_GENERAL_LINEAR_GROUP_SCALAR = prove
 (`!r (c:A).
        ring_matrix_scalar r c:A^N^N IN
        group_carrier(general_linear_group r) <=>
        ring_unit r c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_SCALAR_EQ] THEN
  ASM_CASES_TAC `(c:A) IN ring_carrier r` THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; RING_UNIT_POW_EQ; DIMINDEX_NONZERO] THEN
  ASM_MESON_TAC[RING_UNIT_IN_CARRIER]);;

let IN_SPECIAL_LINEAR_GROUP_SCALAR = prove
 (`!r (c:A).
        ring_matrix_scalar r c:A^N^N IN
        group_carrier(special_linear_group r) <=>
        c IN ring_carrier r /\ ring_pow r c (dimindex(:N)) = ring_1 r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_SCALAR_EQ] THEN
  MESON_TAC[RING_MATRIX_DET_SCALAR]);;

let GROUP_CENTRE_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        group_centralizer (general_linear_group r:(A^N^N)group)
                          (group_carrier(general_linear_group r)) =
        {ring_matrix_scalar r c | c | ring_unit r c}`,
  GEN_TAC THEN SIMP_TAC[GROUP_CENTRALIZER; SUBSET_REFL] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `m:A^N^N` THEN
  EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `(m:A^N^N)$1$1` THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_COMMUTES_TRANSVECTIONS THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_transvection r i j (ring_1 r):A^N^N IN
        group_carrier(general_linear_group r)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_TRANSVECTION; RING_1];
        ASM_MESON_TAC[GENERAL_LINEAR_GROUP]];
      DISCH_THEN(fun th ->
        MP_TAC(ISPECL [`r:A ring`; `(m:A^N^N)$1$1`]
                      IN_GENERAL_LINEAR_GROUP_SCALAR) THEN
        REWRITE_TAC[GSYM th]) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]);;

let GROUP_CENTRE_SPECIAL_LINEAR_GROUP = prove
 (`!r:A ring.
        group_centralizer (special_linear_group r:(A^N^N)group)
                          (group_carrier(special_linear_group r)) =
        {ring_matrix_scalar r c | c |
         c IN ring_carrier r /\ ring_pow r c (dimindex(:N)) = ring_1 r}`,
  GEN_TAC THEN SIMP_TAC[GROUP_CENTRALIZER; SUBSET_REFL] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `m:A^N^N` THEN
  EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `(m:A^N^N)$1$1` THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_COMMUTES_TRANSVECTIONS THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_transvection r i j (ring_1 r):A^N^N IN
        group_carrier(special_linear_group r)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_TRANSVECTION; RING_1];
        ASM_SMT_TAC[SPECIAL_LINEAR_GROUP]];
      DISCH_THEN(fun th ->
        MP_TAC(ISPECL [`r:A ring`; `(m:A^N^N)$1$1`]
                      IN_SPECIAL_LINEAR_GROUP_SCALAR) THEN
        REWRITE_TAC[GSYM th]) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_SCALAR] THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Transvection algebra: T_ij(c) T_ij(-c) = 1, so the inverse of a           *)
(* transvection in SL_N is a transvection; for distinct i, j, k the          *)
(* commutator of T_ik(-c) and T_kj(-1) is T_ij(c); the Weyl element T_ij(1)  *)
(* T_ji(-1) T_ij(1) conjugates T_ij(c) to T_ji(-c); and conjugates of        *)
(* transvections in SL_N.                                                    *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_TRANSVECTION_MUL_NEG = prove
 (`!r i j (c:A).
        c IN ring_carrier r /\ ~(i = j) /\ 1 <= j /\ j <= dimindex(:N)
        ==> ring_matrix_mul r (ring_matrix_transvection r i j c)
                              (ring_matrix_transvection r i j (ring_neg r c)) =
            ring_matrix_1 r:A^N^N`,
  REPEAT STRIP_TAC THEN SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `a:num` THEN STRIP_TAC THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_TRANSVECTION; RING_MATRIX_TRANSVECTION; RING_NEG;
               RING_MATRIX_TRANSVECTION_COMPONENT; RING_MATRIX_1_COMPONENT] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO; RING_ADD_LZERO;
               RING_ADD_LNEG; RING_0; RING_1; RING_NEG] THEN
  ASM_SMT_TAC[]);;

let SPECIAL_LINEAR_GROUP_INV_TRANSVECTION = prove
 (`!r i j (c:A).
        c IN ring_carrier r /\ ~(i = j) /\ 1 <= j /\ j <= dimindex(:N)
        ==> group_inv (special_linear_group r)
                      (ring_matrix_transvection r i j c:A^N^N) =
            ring_matrix_transvection r i j (ring_neg r c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`special_linear_group r:(A^N^N)group`;
                 `ring_matrix_transvection r i j c:A^N^N`;
                 `ring_matrix_transvection r i j (ring_neg r c):A^N^N`]
         GROUP_LINV_EQ) THEN
  ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_TRANSVECTION; RING_NEG] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP; RING_MATRIX_TRANSVECTION_MUL_NEG]);;

let RING_MATRIX_TRANSVECTION_COMMUTATOR = prove
 (`!r i j k (c:A).
        c IN ring_carrier r /\
        1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
        1 <= k /\ k <= dimindex(:N) /\
        ~(i = j) /\ ~(i = k) /\ ~(j = k)
        ==> ring_matrix_mul r (ring_matrix_transvection r i k c)
             (ring_matrix_mul r (ring_matrix_transvection r k j (ring_1 r))
               (ring_matrix_mul r
                 (ring_matrix_transvection r i k (ring_neg r c))
                 (ring_matrix_transvection r k j
                   (ring_neg r (ring_1 r))))):A^N^N =
            ring_matrix_transvection r i j c`,
  REPEAT STRIP_TAC THEN SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `a:num` THEN STRIP_TAC THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_TRANSVECTION; RING_MATRIX_TRANSVECTION;
               RING_MATRIX_MUL; RING_NEG; RING_1] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_COMPONENT] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO; RING_ADD_LZERO;
               RING_MUL_LZERO; RING_MUL_LID; RING_ADD_LNEG; RING_ADD_RNEG;
               RING_0; RING_1; RING_NEG; RING_MUL_RNEG; RING_NEG_NEG] THEN
  TRY(ASM_SMT_TAC[]) THEN RING_TAC);;

let RING_MATRIX_TRANSVECTION_WEYL = prove
 (`!r i j (c:A).
        c IN ring_carrier r /\
        1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\ ~(i = j)
        ==> ring_matrix_mul r
             (ring_matrix_mul r (ring_matrix_transvection r i j (ring_1 r))
               (ring_matrix_mul r
                 (ring_matrix_transvection r j i (ring_neg r (ring_1 r)))
                 (ring_matrix_transvection r i j (ring_1 r))))
             (ring_matrix_transvection r i j c):A^N^N =
            ring_matrix_mul r (ring_matrix_transvection r j i (ring_neg r c))
             (ring_matrix_mul r (ring_matrix_transvection r i j (ring_1 r))
               (ring_matrix_mul r
                 (ring_matrix_transvection r j i (ring_neg r (ring_1 r)))
                 (ring_matrix_transvection r i j (ring_1 r))))`,
  REPEAT STRIP_TAC THEN SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `a:num` THEN STRIP_TAC THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_TRANSVECTION; RING_MATRIX_TRANSVECTION;
               RING_MATRIX_MUL; RING_NEG; RING_1] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_COMPONENT] THEN
  MAP_EVERY (fun t -> ASM_CASES_TAC t THEN ASM_REWRITE_TAC[])
   [`a:num = i`; `a:num = j`; `b:num = i`; `b:num = j`; `a:num = b`] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO; RING_ADD_LZERO;
               RING_MUL_LZERO; RING_MUL_LID; RING_ADD_LNEG; RING_ADD_RNEG;
               RING_0; RING_1; RING_NEG; RING_MUL_RNEG; RING_MUL_LNEG;
               RING_NEG_NEG; RING_NEG_0] THEN
  TRY(ASM_MESON_TAC[]) THEN RING_TAC);;

let SPECIAL_LINEAR_GROUP_TRANSVECTION_CONJUGATE = prove
 (`!r i j (c:A).
        c IN ring_carrier r /\
        1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\ ~(i = j)
        ==> ?w. w IN group_carrier(special_linear_group r) /\
                group_conjugation (special_linear_group r) w
                  (ring_matrix_transvection r i j c:A^N^N) =
                ring_matrix_transvection r j i (ring_neg r c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `i:num`; `j:num`; `c:A`]
         RING_MATRIX_TRANSVECTION_WEYL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_mul r (ring_matrix_transvection r i j (ring_1 r))
     (ring_matrix_mul r
       (ring_matrix_transvection r j i (ring_neg r (ring_1 r)))
       (ring_matrix_transvection r i j (ring_1 r))):A^N^N IN
    group_carrier(special_linear_group r)`
  MP_TAC THENL
   [ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MUL;
                 RING_MATRIX_DET_MUL; RING_MATRIX_TRANSVECTION;
                 RING_MATRIX_DET_TRANSVECTION; RING_NEG; RING_1;
                 RING_MUL_LID];
    ALL_TAC] THEN
  SPEC_TAC
   (`ring_matrix_mul r (ring_matrix_transvection r i j (ring_1 r))
      (ring_matrix_mul r
        (ring_matrix_transvection r j i (ring_neg r (ring_1 r)))
        (ring_matrix_transvection r i j (ring_1 r))):A^N^N`,
    `w:A^N^N`) THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `w:A^N^N` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_transvection r i j c:A^N^N IN
    group_carrier(special_linear_group r) /\
    ring_matrix_transvection r j i (ring_neg r c):A^N^N IN
    group_carrier(special_linear_group r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_TRANSVECTION; RING_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group r) w (ring_matrix_transvection r i j c) =
    group_mul (special_linear_group r)
      (ring_matrix_transvection r j i (ring_neg r c)) (w:A^N^N)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[SPECIAL_LINEAR_GROUP]; ALL_TAC] THEN
  ASM_SIMP_TAC[group_conjugation; GROUP_MUL_ASSOC; GROUP_INV] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
               GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Upper and lower triangular matrices; the standard subgroups of GL_N(r):   *)
(* upper triangular (Borel), unipotent upper triangular, and diagonal.       *)
(* ------------------------------------------------------------------------- *)

let ring_matrix_upper = new_definition
 `ring_matrix_upper (r:A ring) (m:A^N^N) <=>
        !i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
              j < i
              ==> m$i$j = ring_0 r`;;

let ring_matrix_lower = new_definition
 `ring_matrix_lower (r:A ring) (m:A^N^N) <=>
        !i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
              i < j
              ==> m$i$j = ring_0 r`;;

let RING_MATRIX_UPPER_1 = prove
 (`!r:A ring. ring_matrix_upper r (ring_matrix_1 r:A^N^N)`,
  SIMP_TAC[ring_matrix_upper; RING_MATRIX_1_COMPONENT] THEN
  MESON_TAC[LT_REFL]);;

let RING_MATRIX_LOWER_1 = prove
 (`!r:A ring. ring_matrix_lower r (ring_matrix_1 r:A^N^N)`,
  SIMP_TAC[ring_matrix_lower; RING_MATRIX_1_COMPONENT] THEN
  MESON_TAC[LT_REFL]);;

let RING_MATRIX_UPPER_MUL = prove
 (`!r (m1:A^N^N) m2.
        ring_matrix r m1 /\ ring_matrix r m2 /\
        ring_matrix_upper r m1 /\ ring_matrix_upper r m2
        ==> ring_matrix_upper r (ring_matrix_mul r m1 m2) /\
            !i. 1 <= i /\ i <= dimindex(:N)
                ==> (ring_matrix_mul r m1 m2)$i$i =
                    ring_mul r (m1$i$i) (m2$i$i)`,
  REWRITE_TAC[ring_matrix; ring_matrix_upper] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT] THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `s:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_CASES_TAC `s:num < i` THEN ASM_SIMP_TAC[RING_MUL_LZERO] THEN
    SUBGOAL_THEN `(m2:A^N^N)$s$j = ring_0 r` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[RING_MUL_RZERO]];
    TRANS_TAC EQ_TRANS
     `ring_sum (r:A ring) (1..dimindex(:N))
       (\s. if s = i then ring_mul r ((m1:A^N^N)$i$i) ((m2:A^N^N)$i$i)
            else ring_0 r)` THEN
    CONJ_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; RING_MUL]] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_CASES_TAC `s:num = i` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP
     (ARITH_RULE `~(s:num = i) ==> s < i \/ i < s`)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO]]);;

let RING_MATRIX_LOWER_MUL = prove
 (`!r (m1:A^N^N) m2.
        ring_matrix r m1 /\ ring_matrix r m2 /\
        ring_matrix_lower r m1 /\ ring_matrix_lower r m2
        ==> ring_matrix_lower r (ring_matrix_mul r m1 m2) /\
            !i. 1 <= i /\ i <= dimindex(:N)
                ==> (ring_matrix_mul r m1 m2)$i$i =
                    ring_mul r (m1$i$i) (m2$i$i)`,
  REWRITE_TAC[ring_matrix; ring_matrix_lower] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT] THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `s:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_CASES_TAC `i:num < s` THEN ASM_SIMP_TAC[RING_MUL_LZERO] THEN
    SUBGOAL_THEN `(m2:A^N^N)$s$j = ring_0 r` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[RING_MUL_RZERO]];
    TRANS_TAC EQ_TRANS
     `ring_sum (r:A ring) (1..dimindex(:N))
       (\s. if s = i then ring_mul r ((m1:A^N^N)$i$i) ((m2:A^N^N)$i$i)
            else ring_0 r)` THEN
    CONJ_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; RING_MUL]] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_CASES_TAC `s:num = i` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP
     (ARITH_RULE `~(s:num = i) ==> s < i \/ i < s`)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO]]);;

let RING_MATRIX_DET_UPPER = prove
 (`!r (m:A^N^N).
        ring_matrix_upper r m
        ==> ring_matrix_det r m = ring_product r (1..dimindex(:N)) (\i. m$i$i)`,
  REWRITE_TAC[ring_matrix_upper; ring_matrix_det] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `\i j. (m:A^N^N)$i$j`]
                RING_DET_UPPERTRIANGULAR) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]);;

let RING_MATRIX_DET_LOWER = prove
 (`!r (m:A^N^N).
        ring_matrix_lower r m
        ==> ring_matrix_det r m = ring_product r (1..dimindex(:N)) (\i. m$i$i)`,
  REWRITE_TAC[ring_matrix_lower; ring_matrix_det] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `\i j. (m:A^N^N)$i$j`]
                RING_DET_LOWERTRIANGULAR) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]);;

let RING_MATRIX_UPPER_INV = prove
 (`!r (m:A^N^N).
        ring_matrix_upper r m ==> ring_matrix_upper r (ring_matrix_inv r m)`,
  REWRITE_TAC[ring_matrix_upper] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_COMPONENT] THEN
  SUBGOAL_THEN
   `ring_cofactor r (1..dimindex(:N)) (\i j. (m:A^N^N)$i$j) j i = ring_0 r`
   (fun th -> SIMP_TAC[th; RING_MUL_RZERO; RING_INV; RING_MATRIX_DET]) THEN
  REWRITE_TAC[ring_cofactor] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `1..dimindex(:N)`;
    `\k l. if k = j then if l = i then ring_1 r else ring_0 r
           else (m:A^N^N)$k$l`] RING_DET_UPPERTRIANGULAR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `j:num` THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let RING_MATRIX_LOWER_INV = prove
 (`!r (m:A^N^N).
        ring_matrix_lower r m ==> ring_matrix_lower r (ring_matrix_inv r m)`,
  REWRITE_TAC[ring_matrix_lower] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_COMPONENT] THEN
  SUBGOAL_THEN
   `ring_cofactor r (1..dimindex(:N)) (\i j. (m:A^N^N)$i$j) j i = ring_0 r`
   (fun th -> SIMP_TAC[th; RING_MUL_RZERO; RING_INV; RING_MATRIX_DET]) THEN
  REWRITE_TAC[ring_cofactor] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `1..dimindex(:N)`;
    `\k l. if k = j then if l = i then ring_1 r else ring_0 r
           else (m:A^N^N)$k$l`] RING_DET_LOWERTRIANGULAR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `j:num` THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;
let UPPER_TRIANGULAR_SUBGROUP = prove
 (`!r:A ring.
        {m:A^N^N | m IN group_carrier(general_linear_group r) /\
                   ring_matrix_upper r m}
        subgroup_of general_linear_group r`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_UPPER_1; RING_MATRIX_UPPER_INV; RING_MATRIX_UPPER_MUL]);;

let LOWER_TRIANGULAR_SUBGROUP = prove
 (`!r:A ring.
        {m:A^N^N | m IN group_carrier(general_linear_group r) /\
                   ring_matrix_lower r m}
        subgroup_of general_linear_group r`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_LOWER_1; RING_MATRIX_LOWER_INV; RING_MATRIX_LOWER_MUL]);;

let DIAGONAL_SUBGROUP = prove
 (`!r:A ring.
        {m:A^N^N | m IN group_carrier(general_linear_group r) /\
                   ring_matrix_upper r m /\ ring_matrix_lower r m}
        subgroup_of general_linear_group r`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_UPPER_1; RING_MATRIX_UPPER_INV; RING_MATRIX_UPPER_MUL;
           RING_MATRIX_LOWER_1; RING_MATRIX_LOWER_INV; RING_MATRIX_LOWER_MUL]);;

let UNIPOTENT_SUBGROUP = prove
 (`!r:A ring.
        {m:A^N^N | m IN group_carrier(general_linear_group r) /\
                   ring_matrix_upper r m /\
                   !i. 1 <= i /\ i <= dimindex(:N) ==> m$i$i = ring_1 r}
        subgroup_of general_linear_group r`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_UPPER_1; RING_MATRIX_UPPER_INV; RING_MATRIX_UPPER_MUL;
           RING_MATRIX_1_COMPONENT; RING_MUL_LID; RING_1] THEN
  X_GEN_TAC `m:A^N^N` THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_matrix_inv r (m:A^N^N)`; `m:A^N^N`]
                RING_MATRIX_UPPER_MUL) THEN
  ASM_SIMP_TAC[RING_MATRIX_INV; RING_MATRIX_UPPER_INV; RING_MATRIX_MUL_LINV;
               RING_MATRIX_1_COMPONENT; RING_MATRIX_UPPER_1] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^N^N`] RING_MATRIX_INV) THEN
  REWRITE_TAC[ring_matrix] THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`; `i:num`]) THEN
  ASM_SIMP_TAC[RING_MUL_RID] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Products of diagonal matrices, in general and for 2 x 2 matrices; ring    *)
(* products over 1..2.                                                       *)
(* ------------------------------------------------------------------------- *)

let RING_PRODUCT_NUMSEG_TWO = prove
 (`!r a b:A n.
        a IN ring_carrier r /\ b IN ring_carrier r /\ 2 <= n
        ==> ring_product r (1..n)
              (\i. if i = 1 then a else if i = 2 then b else ring_1 r) =
            ring_mul r a b`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_product r (1..n)
     (\i. ring_mul r (if i = 1 then a else ring_1 r)
                     (if i = 2 then b else ring_1 r)):A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    BETA_TAC THEN ASM_CASES_TAC `i = 1` THENL
     [ASM_REWRITE_TAC[ARITH] THEN ASM_SIMP_TAC[RING_MUL_RID];
      ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[ARITH] THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_1]];
    W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_MUL o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
      REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_1];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[RING_PRODUCT_DELTA; IN_NUMSEG; LE_REFL] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> 1 <= n`; ARITH]]);;

let RING_MATRIX_MUL_DIAGONAL = prove
 (`(!r (d:num->A) (m:A^N^N) p q.
        ring_matrix r m /\
        (!i. 1 <= i /\ i <= dimindex(:N) ==> d i IN ring_carrier r) /\
        1 <= p /\ p <= dimindex(:N) /\ 1 <= q /\ q <= dimindex(:N)
        ==> (ring_matrix_mul r
               ((lambda i j. if i = j then d i else ring_0 r):A^N^N) m)$p$q =
            ring_mul r (d p) (m$p$q)) /\
   (!r (d:num->A) (m:A^N^N) p q.
        ring_matrix r m /\
        (!i. 1 <= i /\ i <= dimindex(:N) ==> d i IN ring_carrier r) /\
        1 <= p /\ p <= dimindex(:N) /\ 1 <= q /\ q <= dimindex(:N)
        ==> (ring_matrix_mul r m
               ((lambda i j. if i = j then d i else ring_0 r):A^N^N))$p$q =
            ring_mul r (m$p$q) (d q))`,
  CONJ_TAC THEN REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT] THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum r (1..dimindex(:N))
       (\l. if l = p then ring_mul r ((d:num->A) p) ((m:A^N^N)$p$q)
            else ring_0 r)`;
    TRANS_TAC EQ_TRANS
     `ring_sum r (1..dimindex(:N))
       (\l. if l = q then ring_mul r ((m:A^N^N)$p$q) ((d:num->A) q)
            else ring_0 r)`] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
     REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA] THEN
     COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
     ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO] THEN ASM_MESON_TAC[];
     ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; RING_MUL]]));;

let RING_MATRIX_MUL_DIAGONAL_2 = prove
 (`(!r (x:A) y (m:A^N^N) p q.
        ring_matrix r m /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        1 <= p /\ p <= dimindex(:N) /\ 1 <= q /\ q <= dimindex(:N)
        ==> (ring_matrix_mul r
              ((lambda i j. if i = j then
                              (if i = 1 then x else if i = 2 then y
                               else ring_1 r)
                            else ring_0 r):A^N^N) m)$p$q =
            ring_mul r (if p = 1 then x else if p = 2 then y else ring_1 r)
                       (m$p$q)) /\
   (!r (x:A) y (m:A^N^N) p q.
        ring_matrix r m /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        1 <= p /\ p <= dimindex(:N) /\ 1 <= q /\ q <= dimindex(:N)
        ==> (ring_matrix_mul r m
              ((lambda i j. if i = j then
                              (if i = 1 then x else if i = 2 then y
                               else ring_1 r)
                            else ring_0 r):A^N^N))$p$q =
            ring_mul r (m$p$q)
                       (if q = 1 then x else if q = 2 then y else ring_1 r))`,
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `\i. if i = 1 then x else if i = 2 then y else ring_1 r:A`;
      `m:A^N^N`; `p:num`; `q:num`] (CONJUNCT1 RING_MATRIX_MUL_DIAGONAL));
    MP_TAC(ISPECL
     [`r:A ring`;
      `\i. if i = 1 then x else if i = 2 then y else ring_1 r:A`;
      `m:A^N^N`; `p:num`; `q:num`] (CONJUNCT2 RING_MATRIX_MUL_DIAGONAL))] THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The determinant maps GL_N(r) onto the unit group of r: a unit c is the    *)
(* determinant of a diagonal matrix.                                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_EPIMORPHISM_RING_MATRIX_DET = prove
 (`!r:A ring.
        group_epimorphism
         (general_linear_group r:(A^N^N)group,unit_group r)
         (ring_matrix_det r)`,
  GEN_TAC THEN
  REWRITE_TAC[group_epimorphism; GROUP_HOMOMORPHISM_RING_MATRIX_DET] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; UNIT_GROUP] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM]] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  EXISTS_TAC `(lambda i j. if i = j then (if i = 1 then c else ring_1 r)
                           else ring_0 r):A^N^N` THEN
  SUBGOAL_THEN
   `ring_matrix_det r
     ((lambda i j. if i = j then (if i = 1 then c else ring_1 r)
                   else ring_0 r):A^N^N) = c`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_DET_UPPER o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ring_matrix_upper] THEN
      SIMP_TAC[LAMBDA_BETA; ARITH_RULE `j < i ==> ~(i:num = j)`];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_product r (1..dimindex(:N))
                   (\i. if i = 1 then c else ring_1 r):A` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN SIMP_TAC[IN_NUMSEG; LAMBDA_BETA];
      ASM_REWRITE_TAC[RING_PRODUCT_DELTA; IN_NUMSEG; LE_REFL;
                      DIMINDEX_GE_1]];
    ASM_REWRITE_TAC[ring_matrix] THEN SIMP_TAC[LAMBDA_BETA] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[RING_0; RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* The orders of GL_2 and SL_2 over a finite field with q elements:          *)
(* (q^2 - 1) * (q^2 - q) and q * (q^2 - 1).                                  *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_MAT2_DEPENDENT = prove
 (`!(s:A^2^2->bool) P Q m n.
        (!a b c d. ring_mat2 a b c d IN s <=> P a b /\ Q a b c d) /\
        {(a,b) | P a b} HAS_SIZE m /\
        (!a b. P a b ==> {(c,d) | Q a b c d} HAS_SIZE n)
        ==> s HAS_SIZE (m * n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `s = IMAGE (\p:(A#A)#(A#A). ring_mat2 (FST(FST p)) (SND(FST p))
                                         (FST(SND p)) (SND(SND p)))
              {(x,y) | x IN {(a,b) | P a b} /\
                       y IN {(c,d) | Q (FST x) (SND x) c d}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_EQ; FST; SND] THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; RING_MAT2_EQ; PAIR_EQ] THEN SMT_TAC[];
      MATCH_MP_TAC HAS_SIZE_PRODUCT_DEPENDENT THEN
      ASM_SIMP_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM]]]);;

let FIELD_DET2_LINE = prove
 (`!f a b e:A.
        field f /\ FINITE(ring_carrier f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ e IN ring_carrier f /\
        ~(a = ring_0 f /\ b = ring_0 f)
        ==> {(c,d) | c IN ring_carrier f /\ d IN ring_carrier f /\
                     ring_sub f (ring_mul f a d) (ring_mul f b c) = e}
            HAS_SIZE CARD(ring_carrier f)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `a:A = ring_0 f` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    SUBGOAL_THEN
     `{(c,d) | c IN ring_carrier f /\ d IN ring_carrier f /\
               ring_sub f (ring_mul f (ring_0 f) d) (ring_mul f b c) = e} =
      IMAGE (\d:A. ring_neg f (ring_div f e b),d) (ring_carrier f)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_IMAGE;
                  PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`c:A`; `d:A`] THEN EQ_TAC THENL
       [STRIP_TAC THEN EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `ring_sub f (ring_mul f (ring_0 f) d) (ring_mul f b c) = (e:A)` THEN
        FIELD_TAC;
        DISCH_THEN(X_CHOOSE_THEN `x:A`
         (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)
                          ASSUME_TAC)) THEN
        ASM_SIMP_TAC[RING_NEG; RING_DIV] THEN FIELD_TAC];
      MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
      ASM_REWRITE_TAC[HAS_SIZE; PAIR_EQ] THEN MESON_TAC[]];
    SUBGOAL_THEN
     `{(c,d) | c IN ring_carrier f /\ d IN ring_carrier f /\
               ring_sub f (ring_mul f a d) (ring_mul f b c) = e} =
      IMAGE (\c:A. c,ring_div f (ring_add f e (ring_mul f b c)) a)
            (ring_carrier f)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_IMAGE;
                  PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`c:A`; `d:A`] THEN EQ_TAC THENL
       [STRIP_TAC THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `ring_sub f (ring_mul f a d) (ring_mul f b c) = (e:A)` THEN
        FIELD_TAC;
        DISCH_THEN(X_CHOOSE_THEN `x:A`
         (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)
                          ASSUME_TAC)) THEN
        ASM_SIMP_TAC[RING_DIV; RING_ADD; RING_MUL] THEN FIELD_TAC];
      MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
      ASM_REWRITE_TAC[HAS_SIZE; PAIR_EQ] THEN MESON_TAC[]]]);;

let FIELD_NONZERO_ROWS_2 = prove
 (`!f:A ring.
        FINITE(ring_carrier f)
        ==> {(a,b) | a IN ring_carrier f /\ b IN ring_carrier f /\
                     ~(a = ring_0 f /\ b = ring_0 f)}
            HAS_SIZE (CARD(ring_carrier f) EXP 2 - 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{(a,b) | a IN ring_carrier f /\ b IN ring_carrier f /\
             ~(a = ring_0 f /\ b = ring_0 f)} =
    {(a,b) | a IN ring_carrier f /\ b IN ring_carrier f} DIFF
    {(ring_0 f:A,ring_0 f:A)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_DIFF;
                IN_SING; PAIR_EQ] THEN MESON_TAC[];
    MATCH_MP_TAC HAS_SIZE_DIFF THEN
    ASM_SIMP_TAC[EXP_2; HAS_SIZE; FINITE_PRODUCT; CARD_PRODUCT; FINITE_SING;
                 CARD_SING; SING_SUBSET; IN_ELIM_PAIR_THM; RING_0]]);;

let HAS_SIZE_GENERAL_LINEAR_GROUP_2 = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> group_carrier(general_linear_group f:(A^2^2)group) HAS_SIZE
            (CARD(ring_carrier f) EXP 2 - 1) *
            (CARD(ring_carrier f) EXP 2 - CARD(ring_carrier f))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_SIZE_MAT2_DEPENDENT THEN
  EXISTS_TAC
   `\a b:A. a IN ring_carrier f /\ b IN ring_carrier f /\
            ~(a = ring_0 f /\ b = ring_0 f)` THEN
  EXISTS_TAC
   `\a b c d:A. c IN ring_carrier f /\ d IN ring_carrier f /\
                ~(ring_sub f (ring_mul f a d) (ring_mul f b c) = ring_0 f)` THEN
  ASM_SIMP_TAC[FIELD_NONZERO_ROWS_2] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; FIELD_UNIT] THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
    STRIP_TAC THEN
    UNDISCH_TAC
     `~(ring_sub f (ring_mul f a d) (ring_mul f b c) = ring_0 f:A)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_REFL; RING_0];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{(c,d) | c IN ring_carrier f /\ d IN ring_carrier f /\
               ~(ring_sub f (ring_mul f a d) (ring_mul f b c) = ring_0 f)} =
      {(c,d) | c IN ring_carrier f /\ d IN ring_carrier f} DIFF
      {(c,d) | c IN ring_carrier f /\ d IN ring_carrier f /\
               ring_sub f (ring_mul f a d) (ring_mul f b c) = ring_0 f:A}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_DIFF] THEN
      MESON_TAC[];
      MATCH_MP_TAC HAS_SIZE_DIFF THEN
      ASM_SIMP_TAC[EXP_2; FIELD_DET2_LINE; RING_0] THEN
      ASM_SIMP_TAC[HAS_SIZE; FINITE_PRODUCT; CARD_PRODUCT] THEN
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
      SIMP_TAC[]]]);;

let HAS_SIZE_SPECIAL_LINEAR_GROUP_2 = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> group_carrier(special_linear_group f:(A^2^2)group) HAS_SIZE
            CARD(ring_carrier f) * (CARD(ring_carrier f) EXP 2 - 1)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  MATCH_MP_TAC HAS_SIZE_MAT2_DEPENDENT THEN
  EXISTS_TAC
   `\a b:A. a IN ring_carrier f /\ b IN ring_carrier f /\
            ~(a = ring_0 f /\ b = ring_0 f)` THEN
  EXISTS_TAC
   `\a b c d:A. c IN ring_carrier f /\ d IN ring_carrier f /\
                ring_sub f (ring_mul f a d) (ring_mul f b c) = ring_1 f` THEN
  ASM_SIMP_TAC[FIELD_NONZERO_ROWS_2; FIELD_DET2_LINE; RING_1] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `ring_sub f (ring_mul f a d) (ring_mul f b c) = ring_1 f:A` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_REFL; RING_0] THEN
  ASM_MESON_TAC[FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* The upper triangular and unipotent subgroups of SL_N(r), and their orders *)
(* for 2 x 2 matrices over a finite field with q elements: (q - 1) * q and q *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_UPPER_TRIANGULAR_SUBGROUP = prove
 (`!r:A ring.
        {m:A^N^N | m IN group_carrier(special_linear_group r) /\
                   ring_matrix_upper r m}
        subgroup_of special_linear_group r`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_UPPER_1; RING_MATRIX_UPPER_INV; RING_MATRIX_UPPER_MUL]);;

let SPECIAL_UNIPOTENT_SUBGROUP = prove
 (`!r:A ring.
        {m:A^N^N | m IN group_carrier(special_linear_group r) /\
                   ring_matrix_upper r m /\
                   !i. 1 <= i /\ i <= dimindex(:N) ==> m$i$i = ring_1 r}
        subgroup_of special_linear_group r`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_UPPER_1; RING_MATRIX_UPPER_INV; RING_MATRIX_UPPER_MUL;
           RING_MATRIX_1_COMPONENT; RING_MUL_LID; RING_1] THEN
  X_GEN_TAC `m:A^N^N` THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_matrix_inv r (m:A^N^N)`; `m:A^N^N`]
                RING_MATRIX_UPPER_MUL) THEN
  ASM_SIMP_TAC[RING_MATRIX_INV; RING_MATRIX_UPPER_INV; RING_MATRIX_MUL_LINV;
               RING_UNIT_1; RING_MATRIX_1_COMPONENT; RING_MATRIX_UPPER_1] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^N^N`] RING_MATRIX_INV) THEN
  REWRITE_TAC[ring_matrix] THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`; `i:num`]) THEN
  ASM_SIMP_TAC[RING_MUL_RID] THEN MESON_TAC[]);;

let RING_MATRIX_UPPER_MAT2 = prove
 (`!r a b c d:A. ring_matrix_upper r (ring_mat2 a b c d) <=> c = ring_0 r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix_upper; DIMINDEX_2] THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPECL [`2`; `1`]) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[];
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    DISCH_THEN(fun th -> SUBGOAL_THEN `i = 2 /\ j = 1`
     (CONJUNCTS_THEN SUBST1_TAC) THENL [MP_TAC th THEN ARITH_TAC; ALL_TAC]) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT]]);;

let HAS_SIZE_SPECIAL_UPPER_TRIANGULAR_2 = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> {m | m IN group_carrier(special_linear_group f:(A^2^2)group) /\
                 ring_matrix_upper f m}
            HAS_SIZE (CARD(ring_carrier f) - 1) * CARD(ring_carrier f)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [ARITH_RULE `m:num = m * 1`] THEN
  MATCH_MP_TAC HAS_SIZE_MAT2_DEPENDENT THEN
  EXISTS_TAC
   `\a b:A. a IN ring_carrier f /\ ~(a = ring_0 f) /\ b IN ring_carrier f` THEN
  EXISTS_TAC `\(a:A) (b:A) (c:A) (d:A). c = ring_0 f /\ d = ring_inv f a` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SPECIAL_LINEAR_GROUP_MAT2;
                RING_MATRIX_UPPER_MAT2] THEN
    ASM_CASES_TAC `c:A = ring_0 f` THEN ASM_REWRITE_TAC[RING_0] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `~(a:A = ring_0 f)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC
         `ring_sub f (ring_mul f (ring_0 f) d) (ring_mul f b (ring_0 f)) =
          ring_1 f:A` THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_SUB_REFL; RING_0] THEN
        ASM_MESON_TAC[FIELD_NONTRIVIAL];
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `ring_sub f (ring_mul f a d) (ring_mul f b (ring_0 f)) =
          ring_1 f:A` THEN
        FIELD_TAC];
      ASM_SIMP_TAC[RING_INV; RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL;
                   RING_1; FIELD_MUL_RINV]];
    SUBGOAL_THEN
     `{(a,b) | a IN ring_carrier f /\ ~(a = ring_0 f) /\ b IN ring_carrier f} =
      {(a,b) | a IN ring_carrier f DELETE ring_0 f /\
               b IN ring_carrier(f:A ring)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[IN_DELETE; CONJ_ASSOC]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_SIZE_PRODUCT THEN
    ASM_SIMP_TAC[HAS_SIZE; FINITE_DELETE; CARD_DELETE; RING_0];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{(c,d) | c = ring_0 f /\ d = ring_inv f a} = {(ring_0 f:A,ring_inv f a)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_SING;
                  PAIR_EQ];
      REWRITE_TAC[HAS_SIZE; FINITE_SING; CARD_SING]]]);;

let HAS_SIZE_SPECIAL_UNIPOTENT_2 = prove
 (`!r:A ring.
        FINITE(ring_carrier r)
        ==> {m | m IN group_carrier(special_linear_group r:(A^2^2)group) /\
                 ring_matrix_upper r m /\
                 !i. 1 <= i /\ i <= dimindex(:2) ==> m$i$i = ring_1 r}
            HAS_SIZE CARD(ring_carrier r)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [ARITH_RULE `m:num = m * 1`] THEN
  MATCH_MP_TAC HAS_SIZE_MAT2_DEPENDENT THEN
  EXISTS_TAC `\a b:A. a = ring_1 r /\ b IN ring_carrier r` THEN
  EXISTS_TAC `\(a:A) (b:A) (c:A) (d:A). c = ring_0 r /\ d = ring_1 r` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SPECIAL_LINEAR_GROUP_MAT2;
                RING_MATRIX_UPPER_MAT2; DIMINDEX_2; FORALL_1_2;
                RING_MAT2_COMPONENT] THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_RZERO;
                 RING_SUB_RZERO];
    SUBGOAL_THEN
     `{(a,b) | a = ring_1 r /\ b IN ring_carrier(r:A ring)} =
      IMAGE (\b:A. ring_1 r,b) (ring_carrier r)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_IMAGE;
                  PAIR_EQ] THEN MESON_TAC[];
      MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
      ASM_REWRITE_TAC[HAS_SIZE; PAIR_EQ] THEN MESON_TAC[]];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{(c,d) | c = ring_0 r /\ d = ring_1(r:A ring)} =
      {(ring_0 r,ring_1 r)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_SING;
                  PAIR_EQ];
      REWRITE_TAC[HAS_SIZE; FINITE_SING; CARD_SING]]]);;

(* ------------------------------------------------------------------------- *)
(* The order of the upper triangular subgroup of SL_2 over any finite ring:  *)
(* the number of units times the number of elements.                         *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_SPECIAL_UPPER_TRIANGULAR_2_UNITS = prove
 (`!r:A ring.
        FINITE(ring_carrier r)
        ==> {m | m IN group_carrier(special_linear_group r:(A^2^2)group) /\
                 ring_matrix_upper r m}
            HAS_SIZE CARD {x | ring_unit r x} * CARD(ring_carrier r)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [ARITH_RULE `m:num = m * 1`] THEN
  MATCH_MP_TAC HAS_SIZE_MAT2_DEPENDENT THEN
  EXISTS_TAC `\a b:A. ring_unit r a /\ b IN ring_carrier r` THEN
  EXISTS_TAC `\(a:A) (b:A) (c:A) (d:A). c = ring_0 r /\ d = ring_inv r a` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SPECIAL_LINEAR_GROUP_MAT2;
                RING_MATRIX_UPPER_MAT2] THEN
    ASM_CASES_TAC `c:A = ring_0 r` THEN ASM_REWRITE_TAC[RING_0] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN EQ_TAC THEN STRIP_TAC THENL
     [SUBGOAL_THEN `ring_mul r a d = ring_1 r:A` ASSUME_TAC THENL
       [UNDISCH_TAC
         `ring_sub r (ring_mul r a d) (ring_mul r b (ring_0 r)) =
          ring_1 r:A` THEN
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL];
        ASM_REWRITE_TAC[ring_unit] THEN
        CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
        ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `ring_mul r a (ring_inv r a) = ring_1 r:A` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_MUL_RINV_EQ; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RZERO;
                   RING_SUB_RZERO; RING_1]];
    SUBGOAL_THEN
     `{(a,b) | ring_unit r a /\ b IN ring_carrier r} =
      {(a,b) | a IN {x | ring_unit r x} /\ b IN ring_carrier(r:A ring)}`
    SUBST1_TAC THENL [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_SIZE_PRODUCT THEN ASM_REWRITE_TAC[HAS_SIZE] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ring_carrier(r:A ring)` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[RING_UNIT_IN_CARRIER];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{(c,d) | c = ring_0 r /\ d = ring_inv r a} = {(ring_0 r:A,ring_inv r a)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_SING;
                  PAIR_EQ];
      REWRITE_TAC[HAS_SIZE; FINITE_SING; CARD_SING]]]);;

(* ------------------------------------------------------------------------- *)
(* Column vectors over a commutative ring as a module, matrices acting on    *)
(* them as module homomorphisms, and the general linear group GL_N(r) as the *)
(* automorphism group of the module r^N.                                     *)
(*                                                                           *)
(* Main results: MODULE_RING_VECTOR_MODULE, RING_MATRIX_VECTOR_MUL_ASSOC,    *)
(* MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL, GROUP_ACTION_GENERAL_LINEAR_  *)
(* GROUP, MODULE_HOMOMORPHISM_RING_VECTOR_EQ (homomorphisms out of r^N are   *)
(* determined by the standard basis), RING_MATRIX_VECTOR_MUL_MATRIX_OF       *)
(* (every homomorphism r^N -> r^M is a matrix), and                          *)
(* GROUP_ISOMORPHISM_GENERAL_LINEAR_GROUP_AUTOMORPHISM.                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Column vectors A^N with entries in a ring, as an abelian group and as a   *)
(* module, and the action of matrices on them.                               *)
(* ------------------------------------------------------------------------- *)

let ring_vector = new_definition
 `ring_vector (r:A ring) (v:A^N) <=>
        !i. 1 <= i /\ i <= dimindex(:N) ==> v$i IN ring_carrier r`;;

let ring_vector_group = new_definition
 `(ring_vector_group (r:A ring)):(A^N)group =
        group({v | ring_vector r v},
              (lambda i. ring_0 r),
              (\v. lambda i. ring_neg r (v$i)),
              (\v w. lambda i. ring_add r (v$i) (w$i)))`;;

let RING_VECTOR_GROUP = prove
 (`(!r:A ring. group_carrier(ring_vector_group r:(A^N)group) =
               {v | ring_vector r v}) /\
   (!r:A ring. group_id(ring_vector_group r:(A^N)group) =
               lambda i. ring_0 r) /\
   (!r:A ring. group_inv(ring_vector_group r:(A^N)group) =
               \v. lambda i. ring_neg r (v$i)) /\
   (!r:A ring. group_mul(ring_vector_group r:(A^N)group) =
               \v w. lambda i. ring_add r (v$i) (w$i))`,
  REWRITE_TAC[AND_FORALL_THM] THEN GEN_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl ring_vector_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM ring_vector_group] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; ring_vector] THEN
    SIMP_TAC[LAMBDA_BETA; CART_EQ; RING_0; RING_NEG; RING_ADD;
             RING_ADD_ASSOC; RING_ADD_LZERO; RING_ADD_RZERO;
             RING_ADD_LNEG; RING_ADD_RNEG];
    SIMP_TAC[group_carrier; group_id; group_inv; group_mul]]);;

let ABELIAN_RING_VECTOR_GROUP = prove
 (`!r:A ring. abelian_group(ring_vector_group r:(A^N)group)`,
  REWRITE_TAC[abelian_group; RING_VECTOR_GROUP; IN_ELIM_THM; ring_vector] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN MESON_TAC[RING_ADD_SYM]);;

let ring_vector_module = new_definition
 `ring_vector_module (r:A ring) =
        (ring_vector_group r:(A^N)group),
        (\a (v:A^N). (lambda i. ring_mul r a (v$i)):A^N)`;;

let MODULE_RING_VECTOR_MODULE = prove
 (`!r:A ring. module r (ring_vector_module r:(A^N)group#(A->A^N->A^N))`,
  GEN_TAC THEN
  REWRITE_TAC[ring_vector_module; module_def; ABELIAN_RING_VECTOR_GROUP] THEN
  REWRITE_TAC[RING_VECTOR_GROUP; IN_ELIM_THM; ring_vector] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MUL; RING_ADD_LDISTRIB;
           RING_ADD_RDISTRIB; RING_MUL_ASSOC; RING_MUL_LID]);;

let ring_matrix_vector_mul = new_definition
 `(ring_matrix_vector_mul (r:A ring) (m:A^N^M) (v:A^N)):A^M =
        lambda i. ring_sum r (1..dimindex(:N)) (\j. ring_mul r (m$i$j) (v$j))`;;

let RING_MATRIX_VECTOR_MUL_COMPONENT = prove
 (`!r (m:A^N^M) (v:A^N) i.
        1 <= i /\ i <= dimindex(:M)
        ==> (ring_matrix_vector_mul r m v)$i =
            ring_sum r (1..dimindex(:N)) (\j. ring_mul r (m$i$j) (v$j))`,
  SIMP_TAC[ring_matrix_vector_mul; LAMBDA_BETA]);;

let RING_VECTOR_MATRIX_VECTOR_MUL = prove
 (`!r (m:A^N^M) (v:A^N). ring_vector r (ring_matrix_vector_mul r m v)`,
  SIMP_TAC[ring_vector; RING_MATRIX_VECTOR_MUL_COMPONENT; RING_SUM]);;

let RING_MATRIX_VECTOR_MUL_1 = prove
 (`!r (v:A^N).
        ring_vector r v ==> ring_matrix_vector_mul r (ring_matrix_1 r) v = v`,
  REWRITE_TAC[ring_vector] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) (1..dimindex(:N))
      (\j. if j = i then (v:A^N)$i else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_1_COMPONENT] THEN
    ASM_CASES_TAC `j:num = i` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[RING_MUL_LID];
      SUBGOAL_THEN `~(i:num = j)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[]; ASM_SIMP_TAC[RING_MUL_LZERO]]];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG]]);;

let RING_MATRIX_VECTOR_MUL_ASSOC = prove
 (`!r (m1:A^N^M) (m2:A^P^N) (v:A^P).
        ring_matrix r m1 /\ ring_matrix r m2 /\ ring_vector r v
        ==> ring_matrix_vector_mul r (ring_matrix_mul r m1 m2) v =
            ring_matrix_vector_mul r m1 (ring_matrix_vector_mul r m2 v)`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) (1..dimindex(:P))
      (\l. ring_sum r (1..dimindex(:N))
             (\k. ring_mul r (ring_mul r ((m1:A^N^M)$i$k) ((m2:A^P^N)$k$l))
                             ((v:A^P)$l)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_SUM_RMUL THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\l k. ring_mul (r:A ring)
             (ring_mul r ((m1:A^N^M)$i$k) ((m2:A^P^N)$k$l)) ((v:A^P)$l)`;
    `1..dimindex(:P)`; `1..dimindex(:N)`] RING_SUM_SWAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) (1..dimindex(:P))
      (\l. ring_mul r ((m1:A^N^M)$i$k)
                      (ring_mul r ((m2:A^P^N)$k$l) ((v:A^P)$l)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:A ring) (ring_mul r x y) z =
      ring_mul r x (ring_mul r y z)`) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_SUM_LMUL THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL]]);;

let MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL = prove
 (`!r (m:A^N^M).
        ring_matrix r m
        ==> module_homomorphism r
             (ring_vector_module r:(A^N)group#(A->A^N->A^N),
              ring_vector_module r:(A^M)group#(A->A^M->A^M))
             (ring_matrix_vector_mul r m)`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_vector_module; module_homomorphism; GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[RING_VECTOR_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              RING_VECTOR_MATRIX_VECTOR_MUL] THEN
  REWRITE_TAC[ring_vector] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA] THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum (r:A ring) (1..dimindex(:N))
        (\j. ring_add r (ring_mul r ((m:A^N^M)$i$j) ((x:A^N)$j))
                        (ring_mul r (m$i$j) ((y:A^N)$j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_NUMSEG] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA; RING_ADD_LDISTRIB];
      MATCH_MP_TAC RING_SUM_ADD THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL]];
    TRANS_TAC EQ_TRANS
     `ring_sum (r:A ring) (1..dimindex(:N))
        (\j. ring_mul r a (ring_mul r ((m:A^N^M)$i$j) ((x:A^N)$j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_NUMSEG] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (r:A ring) m (ring_mul r a x) =
        ring_mul r a (ring_mul r m x)`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL]]]);;

let GROUP_ACTION_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        group_action (general_linear_group r:(A^N^N)group)
                     {v:A^N | ring_vector r v} (ring_matrix_vector_mul r)`,
  REWRITE_TAC[group_action; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_VECTOR_MATRIX_VECTOR_MUL; RING_MATRIX_VECTOR_MUL_1;
           RING_MATRIX_VECTOR_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The standard basis; homomorphisms out of r^N are determined by the basis  *)
(* (by transport from the free module on 1..N); every homomorphism between   *)
(* vector modules is a matrix; GL_N(r) is the automorphism group of r^N.     *)
(* ------------------------------------------------------------------------- *)

let ring_vector_basis = new_definition
 `(ring_vector_basis (r:A ring) j):A^N =
        lambda i. if i = j then ring_1 r else ring_0 r`;;

let RING_VECTOR_RING_VECTOR_BASIS = prove
 (`!(r:A ring) j. ring_vector r (ring_vector_basis r j:A^N)`,
  SIMP_TAC[ring_vector; ring_vector_basis; LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let RING_MATRIX_VECTOR_MUL_BASIS = prove
 (`!r (m:A^N^M) i j.
        ring_matrix r m /\
        1 <= i /\ i <= dimindex(:M) /\ 1 <= j /\ j <= dimindex(:N)
        ==> (ring_matrix_vector_mul r m (ring_vector_basis r j))$i = m$i$j`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) (1..dimindex(:N))
      (\k. if k = j then (m:A^N^M)$i$j else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG]]);;

let RING_MATRIX_EQ_VECTOR_MUL_BASIS = prove
 (`!r (m:A^N^M) m'.
        ring_matrix r m /\ ring_matrix r m' /\
        (!j. 1 <= j /\ j <= dimindex(:N)
             ==> ring_matrix_vector_mul r m (ring_vector_basis r j) =
                 ring_matrix_vector_mul r m' (ring_vector_basis r j))
        ==> m = m'`,
  REPEAT STRIP_TAC THEN SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\v:A^M. v$i`) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS]);;

let MODULE_HOMOMORPHISM_FREE_MODULE_RING_VECTOR = prove
 (`!r:A ring.
        module_homomorphism r
         (free_module r (1..dimindex(:N)),
          ring_vector_module r:(A^N)group#(A->A^N->A^N))
         (\x. lambda i. x i)`,
  GEN_TAC THEN
  REWRITE_TAC[FREE_MODULE; ring_vector_module; module_homomorphism] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; RING_VECTOR_GROUP;
              SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
              RING_ADDITIVE_GROUP] THEN
  SIMP_TAC[ring_vector; CART_EQ; LAMBDA_BETA; RESTRICTION; IN_NUMSEG]);;

let RING_VECTOR_FREE_MODULE_BASIS = prove
 (`!(r:A ring) j.
        (lambda i. free_module_basis r (1..dimindex(:N)) j i):A^N =
        ring_vector_basis r j`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_vector_basis; free_module_basis;
           RESTRICTION; IN_NUMSEG]);;

let RING_VECTOR_IN_FREE_MODULE_IMAGE = prove
 (`!r (v:A^N).
        ring_vector r v
        ==> RESTRICTION (1..dimindex(:N)) (\i. v$i) IN
              group_carrier(FST(free_module r (1..dimindex(:N)))) /\
            (lambda i. RESTRICTION (1..dimindex(:N)) (\i. v$i) i):A^N = v`,
  REWRITE_TAC[ring_vector; CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN
    ASM_SIMP_TAC[RESTRICTION; IN_NUMSEG];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `1..dimindex(:N)` THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN SET_TAC[];
    SIMP_TAC[CART_EQ; LAMBDA_BETA; RESTRICTION; IN_NUMSEG]]);;

let MODULE_HOMOMORPHISM_RING_VECTOR_EQ = prove
 (`!r (H:C group) (e:A->C->C) f g.
        module r (H,e) /\
        module_homomorphism r
         (ring_vector_module r:(A^N)group#(A->A^N->A^N),(H,e)) f /\
        module_homomorphism r
         (ring_vector_module r:(A^N)group#(A->A^N->A^N),(H,e)) g /\
        (!j. 1 <= j /\ j <= dimindex(:N)
             ==> f(ring_vector_basis r j) = g(ring_vector_basis r j))
        ==> !v. ring_vector r v ==> f v = g v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`; `(H:C group,e:A->C->C)`;
                 `(f:A^N->C) o (\x. lambda i. x i)`;
                 `(g:A^N->C) o (\x. lambda i. x i)`]
      MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM; RING_VECTOR_FREE_MODULE_BASIS; IN_NUMSEG] THEN
    MP_TAC(ISPEC `r:A ring` MODULE_HOMOMORPHISM_FREE_MODULE_RING_VECTOR) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector_module]) THEN
    REWRITE_TAC[FREE_MODULE; ring_vector_module] THEN DISCH_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(ring_vector_group r:(A^N)group,
                 \a (v:A^N). (lambda i. ring_mul (r:A ring) a (v$i)):A^N)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `v:A^N` THEN DISCH_TAC THEN
    MP_TAC(SPEC `RESTRICTION (1..dimindex(:N)) (\i. (v:A^N)$i)` th)) THEN
  MP_TAC(ISPECL [`r:A ring`; `v:A^N`] RING_VECTOR_IN_FREE_MODULE_IMAGE) THEN
  ASM_SIMP_TAC[o_THM]);;

let ring_matrix_of = new_definition
 `(ring_matrix_of (r:A ring) (f:A^N->A^M)):A^N^M =
        lambda i j. (f(ring_vector_basis r j))$i`;;

let RING_MATRIX_RING_MATRIX_OF = prove
 (`!r (f:A^N->A^M).
        module_homomorphism r
         (ring_vector_module r:(A^N)group#(A->A^N->A^N),
          ring_vector_module r:(A^M)group#(A->A^M->A^M)) f
        ==> ring_matrix r (ring_matrix_of r f)`,
  REWRITE_TAC[ring_vector_module; module_homomorphism; group_homomorphism;
              RING_VECTOR_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix] THEN
  SIMP_TAC[ring_matrix_of; LAMBDA_BETA] THEN
  ASM_SMT_TAC[ring_vector; RING_VECTOR_RING_VECTOR_BASIS]);;

let RING_MATRIX_VECTOR_MUL_MATRIX_OF = prove
 (`!r (f:A^N->A^M).
        module_homomorphism r
         (ring_vector_module r:(A^N)group#(A->A^N->A^N),
          ring_vector_module r:(A^M)group#(A->A^M->A^M)) f
        ==> !v. ring_vector r v
                ==> ring_matrix_vector_mul r (ring_matrix_of r f) v = f v`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MATRIX_RING_MATRIX_OF) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_vector_group r:(A^M)group`;
                 `\a (v:A^M). (lambda i. ring_mul (r:A ring) a (v$i)):A^M`;
                 `ring_matrix_vector_mul r (ring_matrix_of r (f:A^N->A^M))`;
                 `f:A^N->A^M`] MODULE_HOMOMORPHISM_RING_VECTOR_EQ) THEN
  REWRITE_TAC[GSYM ring_vector_module] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_RING_VECTOR_MODULE;
               MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL] THEN
  REPEAT STRIP_TAC THEN SIMP_TAC[CART_EQ] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS] THEN
  ASM_SIMP_TAC[ring_matrix_of; LAMBDA_BETA]);;

let RING_MATRIX_OF_MATRIX_VECTOR_MUL = prove
 (`!r (m:A^N^M).
        ring_matrix r m ==> ring_matrix_of r (ring_matrix_vector_mul r m) = m`,
  SIMP_TAC[CART_EQ; ring_matrix_of; LAMBDA_BETA;
           RING_MATRIX_VECTOR_MUL_BASIS]);;

let MODULE_ISOMORPHISM_RING_MATRIX_VECTOR_MUL = prove
 (`!r (m:A^N^N).
        m IN group_carrier(general_linear_group r)
        ==> module_isomorphism r
             (ring_vector_module r:(A^N)group#(A->A^N->A^N),
              ring_vector_module r)
             (ring_matrix_vector_mul r m)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^N^N`]
                MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_matrix_inv r (m:A^N^N)`]
                MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL) THEN
  ASM_REWRITE_TAC[RING_MATRIX_INV; ring_vector_module; module_isomorphism] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism]) THEN
  REWRITE_TAC[group_isomorphism] THEN
  EXISTS_TAC `ring_matrix_vector_mul r (ring_matrix_inv r (m:A^N^N))` THEN
  ASM_REWRITE_TAC[group_isomorphisms; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_INV;
               RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_RINV;
               RING_MATRIX_VECTOR_MUL_1]);;

let RING_MATRIX_OF_IN_GENERAL_LINEAR_GROUP = prove
 (`!r (f:A^N->A^N).
        module_isomorphism r
         (ring_vector_module r:(A^N)group#(A->A^N->A^N),ring_vector_module r) f
        ==> ring_matrix_of r f IN group_carrier(general_linear_group r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(REWRITE_RULE[ring_vector_module]
   (ISPEC `r:A ring` MODULE_RING_VECTOR_MODULE)) THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_ISOMORPHISM_CHOICE_INVERSE o
              REWRITE_RULE[ring_vector_module]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_vector_group r:(A^N)group`;
    `\a (v:A^N). (lambda i. ring_mul (r:A ring) a (v$i)):A^N`;
    `ring_vector_group r:(A^N)group`;
    `\a (v:A^N). (lambda i. ring_mul (r:A ring) a (v$i)):A^N`;
    `f:A^N->A^N`;
    `\y:A^N. @x. x IN group_carrier(ring_vector_group r) /\
                 (f:A^N->A^N) x = y`] MODULE_ISOMORPHISM_INVERSE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_vector_module]) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM ring_vector_module] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ring_vector_module]) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_MATRIX_RING_MATRIX_OF] THEN
  REWRITE_TAC[ring_unit; RING_MATRIX_DET] THEN
  EXISTS_TAC `ring_matrix_det r (ring_matrix_of r
    (\y:A^N. @x. x IN group_carrier(ring_vector_group r) /\
                 (f:A^N->A^N) x = y))` THEN
  REWRITE_TAC[RING_MATRIX_DET] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_DET_MUL; RING_MATRIX_RING_MATRIX_OF] THEN
  MATCH_MP_TAC(MESON[RING_MATRIX_DET_1]
   `m = ring_matrix_1 r ==> ring_matrix_det r (m:A^N^N) = ring_1 r`) THEN
  MATCH_MP_TAC RING_MATRIX_EQ_VECTOR_MUL_BASIS THEN EXISTS_TAC `r:A ring` THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_1; RING_MATRIX_RING_MATRIX_OF] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_RING_MATRIX_OF;
               RING_VECTOR_RING_VECTOR_BASIS; RING_MATRIX_VECTOR_MUL_1;
               RING_MATRIX_VECTOR_MUL_MATRIX_OF] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_VECTOR_GROUP; IN_ELIM_THM]) THEN
  REWRITE_TAC[RING_VECTOR_GROUP; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_MATRIX_OF;
               RING_VECTOR_RING_VECTOR_BASIS]);;

let GROUP_ISOMORPHISM_GENERAL_LINEAR_GROUP_AUTOMORPHISM = prove
 (`!r:A ring.
        group_isomorphism
         (general_linear_group r:(A^N^N)group,
          module_automorphism_group r
           (ring_vector_module r:(A^N)group#(A->A^N->A^N)))
         (\m. RESTRICTION {v | ring_vector r v} (ring_matrix_vector_mul r m))`,
  GEN_TAC THEN
  MP_TAC(REWRITE_RULE[ring_vector_module]
   (ISPEC `r:A ring` MODULE_RING_VECTOR_MODULE)) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_AUTOMORPHISM_GROUP) THEN
  REWRITE_TAC[ring_vector_module] THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[RING_VECTOR_GROUP] THEN
  SUBGOAL_THEN
   `!m:A^N^N.
        m IN group_carrier(general_linear_group r)
        ==> RESTRICTION {v | ring_vector r v} (ring_matrix_vector_mul r m) IN
            {f | EXTENSIONAL {v | ring_vector r v} f /\
                 module_isomorphism r
                  ((ring_vector_group r,
                    (\a (v:A^N). (lambda i. ring_mul r a (v$i)):A^N)),
                   ring_vector_group r,
                   (\a (v:A^N). (lambda i. ring_mul r a (v$i)):A^N)) f}`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:A^N^N` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_EQ THEN
    EXISTS_TAC `ring_matrix_vector_mul r (m:A^N^N)` THEN
    ASM_SIMP_TAC[REWRITE_RULE[ring_vector_module]
                  MODULE_ISOMORPHISM_RING_MATRIX_VECTOR_MUL] THEN
    SIMP_TAC[RESTRICTION; RING_VECTOR_GROUP];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `v:A^N` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_VECTOR_MATRIX_VECTOR_MUL;
                 RING_MATRIX_VECTOR_MUL_ASSOC];
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `f:A^N->A^N` THEN STRIP_TAC THEN
    EXISTS_TAC `ring_matrix_of r (f:A^N->A^N)` THEN
    MP_TAC(ISPECL [`r:A ring`; `f:A^N->A^N`]
           RING_MATRIX_OF_IN_GENERAL_LINEAR_GROUP) THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `ring_vector_module r:(A^N)group#(A->A^N->A^N)`;
                   `ring_vector_module r:(A^N)group#(A->A^N->A^N)`;
                   `f:A^N->A^N`] MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[ring_vector_module] THEN
    REWRITE_TAC[GSYM ring_vector_module] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    ASM_REWRITE_TAC[RESTRICTION_UNIQUE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_MATRIX_OF];
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RESTRICTION_EXTENSION] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_EQ_VECTOR_MUL_BASIS THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; RING_VECTOR_RING_VECTOR_BASIS]]);;

let ISOMORPHIC_GENERAL_LINEAR_GROUP_AUTOMORPHISM = prove
 (`!r:A ring.
        (general_linear_group r:(A^N^N)group) isomorphic_group
        module_automorphism_group r
         (ring_vector_module r:(A^N)group#(A->A^N->A^N))`,
  REWRITE_TAC[isomorphic_group] THEN
  MESON_TAC[GROUP_ISOMORPHISM_GENERAL_LINEAR_GROUP_AUTOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* Matrix-vector products, componentwise: of the zero vector, of differences *)
(* and scalar multiples, of nonzero vectors, and the columns of a matrix as  *)
(* the images of the basis vectors.                                          *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_VECTOR_MUL_0 = prove
 (`!r (m:A^N^M).
        ring_matrix r m
        ==> ring_matrix_vector_mul r m (lambda i. ring_0 r) =
            lambda i. ring_0 r`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_NUMSEG; LAMBDA_BETA; RING_MUL_RZERO]);;

let RING_MATRIX_VECTOR_MUL_SUB = prove
 (`!r (m:A^N^M) v w.
        ring_matrix r m /\ ring_vector r v /\ ring_vector r w
        ==> ring_matrix_vector_mul r m (lambda i. ring_sub r (v$i) (w$i)) =
            lambda i. ring_sub r ((ring_matrix_vector_mul r m v)$i)
                                 ((ring_matrix_vector_mul r m w)$i)`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA; RING_SUB_LDISTRIB]);;

let RING_MATRIX_VECTOR_MUL_LMUL = prove
 (`!r (m:A^N^M) c v.
        ring_matrix r m /\ c IN ring_carrier r /\ ring_vector r v
        ==> ring_matrix_vector_mul r m (lambda i. ring_mul r c (v$i)) =
            lambda i. ring_mul r c ((ring_matrix_vector_mul r m v)$i)`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN
  SUBGOAL_THEN `(m:A^N^M)$i$j IN ring_carrier r /\ (v:A^N)$j IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[RING_MUL_SYM]);;

let RING_MATRIX_VECTOR_MUL_SCALAR = prove
 (`!r c (v:A^N).
        c IN ring_carrier r /\ ring_vector r v
        ==> ring_matrix_vector_mul r (ring_matrix_scalar r c) v =
            lambda i. ring_mul r c (v$i)`,
  REWRITE_TAC[ring_vector] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (1..dimindex(:N))
     (\j. if j = i then ring_mul r c ((v:A^N)$i) else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT] THEN
    ASM_CASES_TAC `j:num = i` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; RING_MUL]]);;

let RING_MATRIX_VECTOR_MUL_NONZERO = prove
 (`!r (m:A^N^N) v.
        ring_matrix r m /\ ring_unit r (ring_matrix_det r m) /\
        ring_vector r v /\ ~(v = lambda i. ring_0 r)
        ==> ~(ring_matrix_vector_mul r m v = lambda i. ring_0 r)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~(v:A^N = lambda i. ring_0 r)` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_matrix_inv r (m:A^N^N)`; `m:A^N^N`;
                 `v:A^N`] RING_MATRIX_VECTOR_MUL_ASSOC) THEN
  ASM_SIMP_TAC[RING_MATRIX_INV; RING_MATRIX_MUL_LINV;
               RING_MATRIX_VECTOR_MUL_1; RING_MATRIX_VECTOR_MUL_0]);;

let RING_MATRIX_VECTOR_MUL_BASIS_COLUMN = prove
 (`!r (m:A^N^M) j.
        ring_matrix r m /\ 1 <= j /\ j <= dimindex(:N)
        ==> ring_matrix_vector_mul r m (ring_vector_basis r j) =
            lambda i. m$i$j`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_BASIS]);;

let RING_MATRIX_VECTOR_MUL_BASIS_ADD = prove
 (`!r (m:A^N^M) i j k.
        ring_matrix r m /\ 1 <= i /\ i <= dimindex(:N) /\
        1 <= j /\ j <= dimindex(:N) /\ ~(i = j) /\
        1 <= k /\ k <= dimindex(:M)
        ==> (ring_matrix_vector_mul r m
              ((lambda l. if l = i \/ l = j then ring_1 r
                          else ring_0 r):A^N))$k =
            ring_add r (m$k$i) (m$k$j)`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (1..dimindex(:N))
     (\l. ring_add r (if l = i then (m:A^N^M)$k$i else ring_0 r)
                     (if l = j then m$k$j else ring_0 r))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA] THEN
    ASM_CASES_TAC `l:num = i` THEN ASM_CASES_TAC `l:num = j` THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_LZERO;
                 RING_ADD_RZERO; RING_0] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates in r^N: components of finite sums, the standard basis vectors *)
(* and the expansion of a vector; the standard basis spans r^N, which is     *)
(* finitely generated. If b_1, ..., b_N span a module and are independent,   *)
(* v |-> sum_i v_i b_i is an isomorphism from r^N; and r^N is isomorphic to  *)
(* the free module on 1..N.                                                  *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_GROUP_SUM_COMPONENT = prove
 (`!r s (f:K->A^N) k.
        FINITE s /\ (!i. i IN s ==> ring_vector r (f i)) /\
        1 <= k /\ k <= dimindex(:N)
        ==> (group_sum (ring_vector_group r) s f)$k =
            ring_sum r s (\i. (f i)$k)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [SIMP_TAC[GROUP_SUM_CLAUSES_EXISTS; RING_SUM_CLAUSES; RING_VECTOR_GROUP;
             LAMBDA_BETA];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `s:K->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `f:K->A^N` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; ABELIAN_RING_VECTOR_GROUP;
               FINITE_RESTRICT; RING_SUM_CLAUSES] THEN
  REWRITE_TAC[RING_VECTOR_GROUP; IN_ELIM_THM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
  ASM_SIMP_TAC[ring_vector; LAMBDA_BETA]);;

let RING_VECTOR_BASIS_DOT = prove
 (`!r (w:A^N) i.
        ring_vector r w /\ 1 <= i /\ i <= dimindex(:N)
        ==> ring_sum r (1..dimindex(:N))
             (\k. ring_mul r ((ring_vector_basis r i:A^N)$k) (w$k)) =
            w$i`,
  REWRITE_TAC[ring_vector] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) (1..dimindex(:N))
      (\k. if k = i then (w:A^N)$i else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG]]);;

let RING_VECTOR_BASIS_EXPANSION = prove
 (`!r (v:A^N).
        ring_vector r v
        ==> group_sum (ring_vector_group r) (1..dimindex(:N))
             (\i. (lambda k. ring_mul r (v$i)
                     ((ring_vector_basis r i:A^N)$k)):A^N) = v`,
  REPEAT STRIP_TAC THEN SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_VECTOR_GROUP_SUM_COMPONENT o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
    SIMP_TAC[ring_vector; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN
    ASM_MESON_TAC[ring_vector; RING_VECTOR_RING_VECTOR_BASIS; IN_NUMSEG];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[LAMBDA_BETA] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r:A ring) (1..dimindex(:N))
      (\i. ring_mul r ((ring_vector_basis r k:A^N)$i) ((v:A^N)$i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA] THEN
    ASM_CASES_TAC `i:num = k` THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
    ASM_SIMP_TAC[RING_MUL_SYM; RING_1] THEN
    SUBGOAL_THEN `~(k:num = i)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[]; ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO]];
    ASM_SIMP_TAC[RING_VECTOR_BASIS_DOT]]);;

let RING_VECTOR_BASIS_EQ = prove
 (`!r i j.
        ~trivial_ring r /\
        1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
        ==> (ring_vector_basis r i:A^N = ring_vector_basis r j <=> i = j)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\v:A^N. v$i`) THEN
  ASM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA] THEN
  ASM_MESON_TAC[TRIVIAL_RING_10]);;

let MODULE_SPAN_RING_VECTOR_BASIS = prove
 (`!r:A ring.
        module_span r (ring_vector_module r)
          (IMAGE (ring_vector_basis r) (1..dimindex(:N))) =
        group_carrier(FST(ring_vector_module r:(A^N)group#(A->A^N->A^N)))`,
  GEN_TAC THEN MP_TAC(ISPEC `r:A ring` MODULE_RING_VECTOR_MODULE) THEN
  REWRITE_TAC[ring_vector_module] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
  REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
  X_GEN_TAC `v:A^N` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV
   [SYM(MATCH_MP RING_VECTOR_BASIS_EXPANSION th)]) THEN
  MATCH_MP_TAC IN_SUBGROUP_SUM THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `(ring_vector_group r:(A^N)group,
                   (\a (v:A^N). (lambda i. ring_mul r a (v$i)):A^N))`;
                 `IMAGE (ring_vector_basis r) (1..dimindex(:N)):A^N->bool`]
    SUBMODULE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[submodule] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(v:A^N)$i`; `ring_vector_basis r i:A^N`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ring_vector]; ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE `!s t x:A. x IN s /\ s SUBSET t ==> x IN t`) THEN
  EXISTS_TAC `IMAGE (ring_vector_basis r) (1..dimindex(:N)):A^N->bool` THEN
  CONJ_TAC THENL [ASM SET_TAC[IN_NUMSEG]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_VECTOR_GROUP; IN_ELIM_THM;
              RING_VECTOR_RING_VECTOR_BASIS]);;

let FINITELY_GENERATED_RING_VECTOR_MODULE = prove
 (`!r:A ring.
        finitely_generated_module r
         (ring_vector_module r:(A^N)group#(A->A^N->A^N))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (1..dimindex(:N))`;
                 `ring_vector_module r:(A^N)group#(A->A^N->A^N)`;
                 `\x:num->A. (lambda i. x i):A^N`]
    FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[MODULE_FREE_MODULE; MODULE_RING_VECTOR_MODULE;
           FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG] THEN
  MP_TAC(ISPEC `r:A ring` MODULE_HOMOMORPHISM_FREE_MODULE_RING_VECTOR) THEN
  REWRITE_TAC[FREE_MODULE; ring_vector_module; module_epimorphism] THEN
  SIMP_TAC[] THEN REWRITE_TAC[module_homomorphism] THEN
  SIMP_TAC[GROUP_EPIMORPHISM] THEN STRIP_TAC THEN
  REWRITE_TAC[group_image] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
  X_GEN_TAC `v:A^N` THEN DISCH_TAC THEN
  EXISTS_TAC `RESTRICTION (1..dimindex(:N)) (\i. (v:A^N)$i)` THEN
  MP_TAC(ISPECL [`r:A ring`; `v:A^N`] RING_VECTOR_IN_FREE_MODULE_IMAGE) THEN
  ASM_REWRITE_TAC[FREE_MODULE] THEN MESON_TAC[]);;

let GROUP_SUM_RING_VECTOR_BASIS = prove
 (`!r (M:B group#(A->B->B)) (b:num->B) j.
        module r M /\
        (!i. 1 <= i /\ i <= dimindex(:N) ==> b i IN group_carrier(FST M)) /\
        1 <= j /\ j <= dimindex(:N)
        ==> group_sum (FST M) (1..dimindex(:N))
             (\i. SND M ((ring_vector_basis r j:A^N)$i) (b i)) = b j`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `b:num->B`; `j:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_0_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_1_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum G {j}
     (\i. (e:A->B->B) ((ring_vector_basis r j:A^N)$i) (b i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    REWRITE_TAC[SING_SUBSET; IN_NUMSEG; IN_SING] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA];
    REWRITE_TAC[GROUP_SUM_SING] THEN
    ASM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA]]);;

let MODULE_HOMOMORPHISM_RING_VECTOR_SUM = prove
 (`!r (M:B group#(A->B->B)) (b:num->B).
        module r M /\
        (!i. 1 <= i /\ i <= dimindex(:N) ==> b i IN group_carrier(FST M))
        ==> module_homomorphism r
             (ring_vector_module r:(A^N)group#(A->A^N->A^N),M)
             (\v. group_sum (FST M) (1..dimindex(:N))
                    (\i. SND M (v$i) (b i)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `b:num->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_ADD_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_MUL_SMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[ring_vector_module; module_homomorphism; GROUP_HOMOMORPHISM;
              RING_VECTOR_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              ring_vector] THEN
  SIMP_TAC[GROUP_SUM] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:A^N`; `w:A^N`] THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_MUL o
      rand o snd) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG; IN_NUMSEG] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN
    ASM_SIMP_TAC[IN_NUMSEG; LAMBDA_BETA];
    MAP_EVERY X_GEN_TAC [`a:A`; `v:A^N`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `G:B group`; `(e:A->B->B) a`;
                   `1..dimindex(:N)`;
                   `\i. (e:A->B->B) ((v:A^N)$i) (b i)`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG; IN_NUMSEG] THEN
      ASM_SMT_TAC[MODULE_HOMOMORPHISM_SCALAR;
                    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN
    ASM_SIMP_TAC[IN_NUMSEG; LAMBDA_BETA; o_THM]]);;

let MODULE_ISOMORPHISM_RING_VECTOR_SUM = prove
 (`!r (M:B group#(A->B->B)) (b:num->B).
        module r M /\
        (!i. 1 <= i /\ i <= dimindex(:N) ==> b i IN group_carrier(FST M)) /\
        module_span r M (IMAGE b (1..dimindex(:N))) = group_carrier(FST M) /\
        (!v:A^N. ring_vector r v /\
                 group_sum (FST M) (1..dimindex(:N)) (\i. SND M (v$i) (b i)) =
                 group_id(FST M)
                 ==> v = lambda i. ring_0 r)
        ==> module_isomorphism r
             (ring_vector_module r:(A^N)group#(A->A^N->A^N),M)
             (\v. group_sum (FST M) (1..dimindex(:N))
                    (\i. SND M (v$i) (b i)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `b:num->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `b:num->B`]
    MODULE_HOMOMORPHISM_RING_VECTOR_SUM) THEN
  MP_TAC(ISPEC `r:A ring` MODULE_RING_VECTOR_MODULE) THEN
  ASM_REWRITE_TAC[FST; SND; ring_vector_module] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[module_isomorphism; GROUP_ISOMORPHISM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [SIMP_TAC[SUBSET; FORALL_IN_IMAGE; GROUP_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module_span r (G,e) (IMAGE (b:num->B) (1..dimindex(:N))) SUBSET
      IMAGE (\v:A^N. group_sum G (1..dimindex(:N))
                        (\i. (e:A->B->B) (v$i) (b i)))
            (group_carrier(ring_vector_group r))`
    MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `(ring_vector_group r:(A^N)group,
                   (\a (v:A^N). (lambda i. ring_mul r a (v$i)):A^N))` THEN
      ASM_SIMP_TAC[SUBMODULE_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_NUMSEG; RING_VECTOR_GROUP;
                IN_ELIM_THM] THEN
    X_GEN_TAC `y:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_vector_basis r j:A^N` THEN
    REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS] THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`; `b:num->B`;
                   `j:num`] GROUP_SUM_RING_VECTOR_BASIS) THEN
    ASM_SIMP_TAC[FST; SND];
    MP_TAC(ISPECL
     [`ring_vector_group r:(A^N)group`; `G:B group`;
      `\v:A^N. group_sum G (1..dimindex(:N)) (\i. (e:A->B->B) (v$i) (b i))`]
     GROUP_MONOMORPHISM_ALT) THEN
    ASM_REWRITE_TAC[group_monomorphism] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_VECTOR_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

let MODULE_ISOMORPHISM_FREE_MODULE_RING_VECTOR = prove
 (`!r:A ring.
        module_isomorphism r
         (free_module r (1..dimindex(:N)),
          ring_vector_module r:(A^N)group#(A->A^N->A^N))
         (\x. lambda i. x i)`,
  GEN_TAC THEN
  MP_TAC(ISPEC `r:A ring` MODULE_HOMOMORPHISM_FREE_MODULE_RING_VECTOR) THEN
  MP_TAC(ISPEC `r:A ring` RING_VECTOR_IN_FREE_MODULE_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`] CARRIER_FREE_MODULE) THEN
  REWRITE_TAC[FREE_MODULE; ring_vector_module; module_isomorphism] THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM; RING_VECTOR_GROUP] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      SIMP_TAC[ring_vector; LAMBDA_BETA; IN_NUMSEG];
      REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `v:A^N` THEN DISCH_TAC THEN
      EXISTS_TAC `RESTRICTION (1..dimindex(:N)) (\i. (v:A^N)$i)` THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `ring_vector r (v:A^N)`)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    REWRITE_TAC[IN_ELIM_THM; CART_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:num->A`; `y:num->A`] THEN BETA_TAC THEN
    STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `1..dimindex(:N)` THEN
    REWRITE_TAC[IN_NUMSEG] THEN REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[LAMBDA_BETA]]);;

(* ------------------------------------------------------------------------- *)
(* Iterated matrix-vector products, and similarity of matrices as an         *)
(* isomorphism of r^N intertwining them.                                     *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_ITER_MUL = prove
 (`!r (A:A^N^N) n v.
        ring_matrix r A /\ ring_vector r v
        ==> ring_matrix r (ITER n (ring_matrix_mul r A) (ring_matrix_1 r)) /\
            ring_matrix_vector_mul r
             (ITER n (ring_matrix_mul r A) (ring_matrix_1 r)) v =
            ITER n (ring_matrix_vector_mul r A) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[ITER; RING_MATRIX_1; RING_MATRIX_VECTOR_MUL_1; RING_MATRIX_MUL;
               RING_MATRIX_VECTOR_MUL_ASSOC]);;

let RING_MATRIX_SIMILAR_INTERTWINE = prove
 (`!r (A:A^N^N) B.
        ring_matrix r A /\ ring_matrix r B
        ==> ((?P. P IN group_carrier(general_linear_group r) /\
                  A = ring_matrix_mul r (ring_matrix_mul r P B)
                                        (ring_matrix_inv r P)) <=>
             (?g. module_isomorphism r
                   (ring_vector_module r,ring_vector_module r) g /\
                  !x. ring_vector r x
                      ==> g(ring_matrix_vector_mul r A x) =
                          ring_matrix_vector_mul r B (g x)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [EXISTS_TAC `ring_matrix_vector_mul r (ring_matrix_inv r (P:A^N^N))` THEN
    FIRST_ASSUM(MP_TAC o
      GEN_REWRITE_RULE RAND_CONV [GENERAL_LINEAR_GROUP]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_ISOMORPHISM_RING_MATRIX_VECTOR_MUL THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_INV;
                   RING_UNIT_MATRIX_DET_INV];
      X_GEN_TAC `x:A^N` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_INV;
                   RING_MATRIX_MUL; RING_VECTOR_MATRIX_VECTOR_MUL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV; RING_MATRIX_MUL;
                   RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_LID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `g:A^N->A^N`]
    RING_MATRIX_OF_IN_GENERAL_LINEAR_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `g:A^N->A^N`]
    RING_MATRIX_VECTOR_MUL_MATRIX_OF) THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  ABBREV_TAC `Q = ring_matrix_of r (g:A^N->A^N)` THEN
  REPEAT DISCH_TAC THEN
  EXISTS_TAC `ring_matrix_inv r (Q:A^N^N)` THEN
  MP_TAC(ISPECL [`general_linear_group r:(A^N^N)group`; `Q:A^N^N`]
    GROUP_INV_INV) THEN
  MP_TAC(ISPECL [`general_linear_group r:(A^N^N)group`; `Q:A^N^N`]
    GROUP_INV) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE RAND_CONV [GENERAL_LINEAR_GROUP]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul r (Q:A^N^N) (A:A^N^N) = ring_matrix_mul r (B:A^N^N) Q`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_EQ_VECTOR_MUL_BASIS THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[RING_MATRIX_MUL] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_VECTOR_RING_VECTOR_BASIS;
                 RING_VECTOR_MATRIX_VECTOR_MUL];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_mul r (ring_matrix_mul r (ring_matrix_inv r Q) Q)
                    (A:A^N^N)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_LID]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV]);;

(* ------------------------------------------------------------------------- *)
(* Orders of the general and special linear groups over a finite field.      *)
(*                                                                           *)
(* Over a finite ring a square matrix is invertible as soon as it kills no   *)
(* nonzero vector, because an injective map from the finite set of vectors   *)
(* to itself is surjective. Over a field with q elements, the N x N matrices *)
(* whose first k columns are independent and whose other columns are zero    *)
(* are counted by induction on k: the span of k independent columns has q^k  *)
(* elements, so there are q^N - q^k choices for column k + 1. Taking k = N   *)
(* gives |GL_N(F_q)| = prod_{i<N} (q^N - q^i). The determinant maps GL_N     *)
(* onto the q - 1 units with kernel SL_N, so |SL_N(F_q)| is |GL_N(F_q)|      *)
(* divided by q - 1.                                                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Matrix-vector multiplication is linear, componentwise; the effect of      *)
(* changing one column; and the number of vectors over a finite ring that    *)
(* vanish beyond the k-th coordinate.                                        *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_VECTOR_MUL_COLUMN_UPDATE = prove
 (`!r (m:A^N^N) (w:A^N) (v:A^N) c.
        ring_matrix r m /\ ring_vector r w /\ ring_vector r v /\
        1 <= c /\ c <= dimindex(:N)
        ==> ring_matrix_vector_mul r
              ((lambda i j. if j = c then w$i else m$i$j):A^N^N) v =
            lambda i. ring_add r
              ((ring_matrix_vector_mul r m
                 ((lambda j. if j = c then ring_0 r else v$j):A^N))$i)
              (ring_mul r (w$i) (v$c))`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (1..dimindex(:N))
      (\j. ring_add r
             (ring_mul r ((m:A^N^N)$i$j)
                (((lambda j. if j = c then ring_0 r else (v:A^N)$j):A^N)$j))
             (if j = c then ring_mul r ((w:A^N)$i) (v$c) else ring_0 r))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA] THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL];
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[LAMBDA_BETA] THEN REPEAT COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_0];
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; RING_MUL]]]);;

let RING_MATRIX_VECTOR_MUL_KERNEL_INJECTIVE = prove
 (`!r (m:A^N^M) s.
        ring_matrix r m /\
        (!v. v IN s ==> ring_vector r v) /\
        (!v w. v IN s /\ w IN s ==> (lambda i. ring_sub r (v$i) (w$i)) IN s) /\
        (!v. v IN s /\ ring_matrix_vector_mul r m v = (lambda i. ring_0 r)
             ==> v = lambda i. ring_0 r)
        ==> !v w. v IN s /\ w IN s /\
                  ring_matrix_vector_mul r m v = ring_matrix_vector_mul r m w
                  ==> v = w`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `(lambda i. ring_sub r ((v:A^N)$i) ((w:A^N)$i)):A^N`) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SUB] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^N^M`; `w:A^N`]
                RING_VECTOR_MATRIX_VECTOR_MUL) THEN
  SUBGOAL_THEN `ring_vector r (v:A^N) /\ ring_vector r (w:A^N)` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ring_vector; IMP_IMP] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
  MESON_TAC[RING_SUB_REFL; RING_SUB_EQ_0]);;

let HAS_SIZE_RING_VECTOR_SUPPORT = prove
 (`!r k. FINITE(ring_carrier r) /\ k <= dimindex(:N)
         ==> {v:A^N | ring_vector r v /\
                      !j. 1 <= j /\ j <= dimindex(:N) /\ k < j
                          ==> v$j = ring_0 r}
             HAS_SIZE CARD(ring_carrier r) EXP k`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC
   (INST_TYPE [`:num->A`,`:A`; `:A^N`,`:B`] BIJECTIONS_HAS_SIZE) THEN
  MAP_EVERY EXISTS_TAC
   [`{g:num->A | (!j. j IN 1..k ==> g j IN ring_carrier r) /\
                 (!j. ~(j IN 1..k) ==> g j = ring_0 r)}`;
    `\g:num->A. (lambda j. g j):A^N`;
    `\(v:A^N) j. if j IN 1..k then v$j else ring_0 r`] THEN
  REWRITE_TAC[IN_ELIM_THM; ring_vector; IN_NUMSEG] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:num->A` THEN STRIP_TAC THEN SIMP_TAC[LAMBDA_BETA] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_CASES_TAC `i:num <= k` THEN
      ASM_SIMP_TAC[RING_0];
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `k:num < j` THEN ARITH_TAC;
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN COND_CASES_TAC THENL
       [SUBGOAL_THEN `j <= dimindex(:N)`
         (fun th -> ASM_SIMP_TAC[th; LAMBDA_BETA]) THEN
        UNDISCH_TAC `k <= dimindex(:N)` THEN
        UNDISCH_TAC `1 <= j /\ j <= k` THEN ARITH_TAC;
        CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    X_GEN_TAC `v:A^N` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`1 <= j`; `j:num <= k`; `k <= dimindex(:N)`] THEN
      ARITH_TAC;
      SIMP_TAC[];
      SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      ASM_CASES_TAC `i:num <= k` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(i:num <= k)` THEN ARITH_TAC];
    MP_TAC(ISPECL [`ring_0 r:A`; `CARD(ring_carrier(r:A ring))`;
                   `ring_carrier(r:A ring)`; `k:num`; `1..k`]
                  HAS_SIZE_FUNSPACE) THEN
    REWRITE_TAC[HAS_SIZE_NUMSEG_1; IN_NUMSEG] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[HAS_SIZE]]);;

let HAS_SIZE_RING_VECTOR = prove
 (`!r. FINITE(ring_carrier r)
       ==> {v:A^N | ring_vector r v} HAS_SIZE
           CARD(ring_carrier r) EXP dimindex(:N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `dimindex(:N)`] HAS_SIZE_RING_VECTOR_SUPPORT) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  MESON_TAC[NOT_LT]);;

(* ------------------------------------------------------------------------- *)
(* Independent columns. Over a finite ring a matrix is invertible iff its    *)
(* kernel is trivial; over a field, putting w in column k+1 of a matrix      *)
(* whose first k columns are independent keeps them independent iff w is     *)
(* not in their span.                                                        *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_VECTOR_MUL_EQ = prove
 (`!r (m1:A^N^M) m2 v.
        ring_matrix r m1 /\ ring_matrix r m2 /\ ring_vector r v /\
        (!i j. 1 <= i /\ i <= dimindex(:M) /\ 1 <= j /\ j <= dimindex(:N) /\
               ~(m1$i$j = m2$i$j) ==> v$j = ring_0 r)
        ==> ring_matrix_vector_mul r m1 v = ring_matrix_vector_mul r m2 v`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(m1:A^N^M)$i$j = (m2:A^N^M)$i$j` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(v:A^N)$j = ring_0 r` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; ASM_SIMP_TAC[RING_MUL_RZERO]]);;

let IN_GENERAL_LINEAR_GROUP_FINITE = prove
 (`!r (m:A^N^N).
        FINITE(ring_carrier r)
        ==> (m IN group_carrier(general_linear_group r) <=>
             ring_matrix r m /\
             !v. ring_vector r v /\
                 ring_matrix_vector_mul r m v = (lambda i. ring_0 r)
                 ==> v = lambda i. ring_0 r)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix r (m:A^N^N)` ASSUME_TAC THENL
     [UNDISCH_TAC `(m:A^N^N) IN group_carrier(general_linear_group r)` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o
      MATCH_MP MODULE_ISOMORPHISM_RING_MATRIX_VECTOR_MUL) THEN
    REWRITE_TAC[ring_vector_module; module_isomorphism; GROUP_ISOMORPHISM;
                RING_VECTOR_GROUP; IN_ELIM_THM] THEN
    STRIP_TAC THEN X_GEN_TAC `v:A^N` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_0] THEN
    SIMP_TAC[ring_vector; LAMBDA_BETA; RING_0];
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!v w. ring_vector r v /\ ring_vector r w /\
            ring_matrix_vector_mul r (m:A^N^N) v = ring_matrix_vector_mul r m w
            ==> v = w`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `m:A^N^N`; `{v:A^N | ring_vector r v}`]
                    RING_MATRIX_VECTOR_MUL_KERNEL_INJECTIVE) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      SIMP_TAC[ring_vector; LAMBDA_BETA; RING_SUB];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_matrix_vector_mul r (m:A^N^N)`]
                  RING_MATRIX_OF_IN_GENERAL_LINEAR_GROUP) THEN
    ASM_SIMP_TAC[RING_MATRIX_OF_MATRIX_VECTOR_MUL] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A^N^N`]
                  MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL) THEN
    ASM_REWRITE_TAC[ring_vector_module; module_isomorphism] THEN
    SIMP_TAC[] THEN REWRITE_TAC[module_homomorphism] THEN
    SIMP_TAC[GROUP_ISOMORPHISM; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`{v:A^N | ring_vector r v}`;
                   `ring_matrix_vector_mul r (m:A^N^N)`]
                  SURJECTIVE_IFF_INJECTIVE) THEN
    UNDISCH_THEN
     `!v. ring_vector r v /\
          ring_matrix_vector_mul r (m:A^N^N) v = (lambda i. ring_0 r)
          ==> v = lambda i. ring_0 r` (fun tha ->
    UNDISCH_THEN
     `!v w. ring_vector r v /\ ring_vector r w /\
            ring_matrix_vector_mul r (m:A^N^N) v = ring_matrix_vector_mul r m w
            ==> v = w` (fun thb ->
      ASM_SIMP_TAC[REWRITE_RULE[HAS_SIZE] HAS_SIZE_RING_VECTOR; SUBSET;
                   FORALL_IN_IMAGE; IN_ELIM_THM;
                   RING_VECTOR_MATRIX_VECTOR_MUL] THEN
      ASSUME_TAC tha THEN ASSUME_TAC thb)) THEN
    MATCH_MP_TAC(TAUT `b /\ (a ==> c) ==> (a <=> b) ==> c`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:A^N` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL];
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `y:A^N`) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]]]);;

let FINITE_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        FINITE(ring_carrier r)
        ==> FINITE(group_carrier(general_linear_group r:(A^N^N)group))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {v:A^N | !k. 1 <= k /\ k <= dimindex(:N)
                        ==> (\k:num x:A. x IN ring_carrier r) k (v$k)}`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_CART THEN
    ASM_REWRITE_TAC[SET_RULE `{x:A | x IN s} = s`];
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `FINITE {m:A^N^N | !i. 1 <= i /\ i <= dimindex(:N)
                         ==> (\i:num v:A^N.
                                !k. 1 <= k /\ k <= dimindex(:N)
                                    ==> v$k IN ring_carrier r) i (m$i)}`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_CART THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; ring_matrix; SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let FIELD_INDEPENDENT_COLUMNS_LEMMA = prove
 (`!f x y a:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        a IN ring_carrier f /\ ~(a = ring_0 f) /\
        ring_add f x (ring_mul f y a) = ring_0 f
        ==> ring_mul f (ring_neg f (ring_inv f a)) x = y`,
  FIELD_TAC);;

let INDEPENDENT_COLUMNS_UPDATE = prove
 (`!f k (m:A^N^N) (w:A^N).
        field f /\ SUC k <= dimindex(:N) /\ ring_matrix f m /\
        (!v. ring_vector f v /\
             (!j. 1 <= j /\ j <= dimindex(:N) /\ k < j ==> v$j = ring_0 f) /\
             ring_matrix_vector_mul f m v = (lambda i. ring_0 f)
             ==> v = lambda i. ring_0 f) /\
        ring_vector f w
        ==> ((!v. ring_vector f v /\
                  (!j. 1 <= j /\ j <= dimindex(:N) /\ SUC k < j
                       ==> v$j = ring_0 f) /\
                  ring_matrix_vector_mul f
                   ((lambda i j. if j = SUC k then w$i else m$i$j):A^N^N) v =
                  (lambda i. ring_0 f)
                  ==> v = lambda i. ring_0 f) <=>
             ~(?y. ring_vector f y /\
                   (!j. 1 <= j /\ j <= dimindex(:N) /\ k < j
                        ==> y$j = ring_0 f) /\
                   ring_matrix_vector_mul f m y = w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= SUC k` ASSUME_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN DISCH_THEN(X_CHOOSE_THEN `y:A^N` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC
     `z:A^N = lambda j. if j = SUC k then ring_neg f (ring_1 f)
                    else (y:A^N)$j` THEN
    SUBGOAL_THEN `ring_vector f (z:A^N)` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN UNDISCH_TAC `ring_vector f (y:A^N)` THEN
      REWRITE_TAC[ring_vector] THEN SIMP_TAC[LAMBDA_BETA] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:A^N)$(SUC k) = ring_neg f (ring_1 f)` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN ASM_SIMP_TAC[LAMBDA_BETA]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(lambda j. if j = SUC k then ring_0 f else (z:A^N)$j):A^N = y`
    ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:A^N) = lambda i. ring_0 f` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "z" THEN SIMP_TAC[LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[ARITH_RULE `SUC k < j ==> ~(j = SUC k)`] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `SUC k < j` THEN ARITH_TAC;
        ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COLUMN_UPDATE] THEN
        UNDISCH_TAC `ring_vector f (w:A^N)` THEN REWRITE_TAC[ring_vector] THEN
        DISCH_TAC THEN SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[RING_MUL_RNEG; RING_MUL_RID; RING_ADD_RNEG; RING_1]];
      DISCH_THEN(MP_TAC o AP_TERM `\v:A^N. v$(SUC k)`) THEN
      ASM_SIMP_TAC[LAMBDA_BETA; RING_NEG_EQ_0; RING_1] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL]];
    DISCH_TAC THEN X_GEN_TAC `v:A^N` THEN STRIP_TAC THEN
    ABBREV_TAC `u:A^N = lambda j. if j = SUC k then ring_0 f
                             else (v:A^N)$j` THEN
    ABBREV_TAC `a = (v:A^N)$(SUC k)` THEN
    MP_TAC(ISPECL [`f:A ring`; `m:A^N^N`; `w:A^N`; `v:A^N`; `SUC k`]
                  RING_MATRIX_VECTOR_MUL_COLUMN_UPDATE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [CART_EQ] o SYM) THEN
    SIMP_TAC[LAMBDA_BETA] THEN DISCH_THEN(LABEL_TAC "H") THEN
    SUBGOAL_THEN
     `ring_vector f (u:A^N) /\
      (!j. 1 <= j /\ j <= dimindex(:N) /\ k < j ==> u$j = ring_0 f) /\
      (!j. 1 <= j /\ j <= dimindex(:N)
           ==> (v:A^N)$j = if j = SUC k then a else u$j) /\
      a IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["u"; "a"] THEN
      UNDISCH_TAC `ring_vector f (v:A^N)` THEN REWRITE_TAC[ring_vector] THEN
      DISCH_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA] THEN REPEAT CONJ_TAC THEN
      REPEAT STRIP_TAC THEN TRY COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`k:num < j`; `~(j = SUC k)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `(a:A) = ring_0 f` THENL
     [SUBGOAL_THEN `u:A^N = lambda i. ring_0 f` ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN X_GEN_TAC `i:num` THEN
        STRIP_TAC THEN
        SUBGOAL_THEN
         `(ring_matrix_vector_mul f (m:A^N^N) u)$i IN ring_carrier f /\
          (w:A^N)$i IN ring_carrier f`
        STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_VECTOR_MATRIX_VECTOR_MUL; ring_vector];
          ALL_TAC] THEN
        REMOVE_THEN "H" (MP_TAC o SPEC `i:num`) THEN
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO];
        SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN X_GEN_TAC `j:num` THEN
        STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA; COND_ID]];
      UNDISCH_TAC
       `~(?y. ring_vector f y /\
              (!j. 1 <= j /\ j <= dimindex(:N) /\ k < j
                   ==> y$j = ring_0 f) /\
              ring_matrix_vector_mul f (m:A^N^N) y = w)` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      EXISTS_TAC
       `(lambda j. ring_mul f (ring_neg f (ring_inv f a))
                             ((u:A^N)$j)):A^N` THEN
      REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `ring_vector f (u:A^N)` THEN REWRITE_TAC[ring_vector] THEN
        SIMP_TAC[LAMBDA_BETA] THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN
        STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
        ASM_SIMP_TAC[RING_NEG; RING_INV];
        SIMP_TAC[LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_NEG; RING_INV];
        ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_LMUL; RING_NEG; RING_INV] THEN
        SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN X_GEN_TAC `i:num` THEN
        STRIP_TAC THEN MATCH_MP_TAC FIELD_INDEPENDENT_COLUMNS_LEMMA THEN
        ASM_SIMP_TAC[] THEN
        ASM_SMT_TAC[RING_VECTOR_MATRIX_VECTOR_MUL; ring_vector]]]]);;

(* ------------------------------------------------------------------------- *)
(* Counting column by column: there are prod_(i<k) (q^N - q^i) matrices      *)
(* whose first k columns are independent and whose other columns are zero.   *)
(* For k = N these are GL_N(F_q).                                            *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_COLUMN_UPDATE = prove
 (`!r (m:A^N^N) (w:A^N) c.
        ring_matrix r m /\ ring_vector r w
        ==> ring_matrix r ((lambda i j. if j = c then w$i else m$i$j):A^N^N)`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN SIMP_TAC[LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let RING_MATRIX_COLUMN_ZERO = prove
 (`!r (m:A^N^N) c.
        ring_matrix r m
        ==> ring_matrix r
             ((lambda i j. if j = c then ring_0 r else m$i$j):A^N^N)`,
  REWRITE_TAC[ring_matrix] THEN SIMP_TAC[LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0]);;

let RING_VECTOR_MATRIX_COLUMN = prove
 (`!r (m:A^N^N) c.
        ring_matrix r m /\ 1 <= c /\ c <= dimindex(:N)
        ==> ring_vector r ((lambda i. m$i$c):A^N)`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN SIMP_TAC[LAMBDA_BETA]);;

let HAS_SIZE_INDEPENDENT_COLUMNS = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> !k. k <= dimindex(:N)
                ==> {m:A^N^N | ring_matrix f m /\
                               (!i j. 1 <= i /\ i <= dimindex(:N) /\
                                      1 <= j /\ j <= dimindex(:N) /\ k < j
                                      ==> m$i$j = ring_0 f) /\
                               (!v. ring_vector f v /\
                                    (!j. 1 <= j /\ j <= dimindex(:N) /\ k < j
                                         ==> v$j = ring_0 f) /\
                                    ring_matrix_vector_mul f m v =
                                    (lambda i. ring_0 f)
                                    ==> v = lambda i. ring_0 f)}
                    HAS_SIZE
                    nproduct {i | i < k}
                      (\i. CARD(ring_carrier f) EXP dimindex(:N) -
                           CARD(ring_carrier f) EXP i)`,
  GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; NPRODUCT_CLAUSES] THEN
    MATCH_MP_TAC(MESON[HAS_SIZE; FINITE_SING; CARD_SING]
     `!s (a:A^N^N). s = {a} ==> s HAS_SIZE 1`) THEN
    EXISTS_TAC `(lambda i j. ring_0 f):A^N^N` THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `m:A^N^N` THEN EQ_TAC THENL
     [STRIP_TAC THEN SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= j ==> 0 < j`];
      DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[ring_matrix; LAMBDA_BETA; RING_0] THEN
      X_GEN_TAC `v:A^N` THEN STRIP_TAC THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= j ==> 0 < j`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `{i | i < SUC k} = k INSERT {i | i < k}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
    SIMP_TAC[NPRODUCT_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL]] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `SUC k <= dimindex(:N)` THEN ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `1 <= SUC k` ASSUME_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC
   (INST_TYPE [`:A^N^N#A^N`,`:A`; `:A^N^N`,`:B`] BIJECTIONS_HAS_SIZE) THEN
  EXISTS_TAC
   `{(m,w) | m IN {m:A^N^N | ring_matrix f m /\
                             (!i j. 1 <= i /\ i <= dimindex(:N) /\
                                    1 <= j /\ j <= dimindex(:N) /\ k < j
                                    ==> m$i$j = ring_0 f) /\
                             (!v. ring_vector f v /\
                                  (!j. 1 <= j /\ j <= dimindex(:N) /\ k < j
                                       ==> v$j = ring_0 f) /\
                                  ring_matrix_vector_mul f m v =
                                  (lambda i. ring_0 f)
                                  ==> v = lambda i. ring_0 f)} /\
             w IN {w:A^N | ring_vector f w} DIFF
                  IMAGE (ring_matrix_vector_mul f m)
                        {v | ring_vector f v /\
                             (!j. 1 <= j /\ j <= dimindex(:N) /\ k < j
                                  ==> v$j = ring_0 f)}}` THEN
  EXISTS_TAC
   `\p:A^N^N#A^N.
      (lambda i j. if j = SUC k then (SND p)$i else (FST p)$i$j):A^N^N` THEN
  EXISTS_TAC
   `\n:A^N^N. ((lambda i j. if j = SUC k then ring_0 f else n$i$j):A^N^N),
              ((lambda i. n$i$(SUC k)):A^N)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM; IN_DIFF;
                IN_IMAGE; FST; SND; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`m:A^N^N`; `w:A^N`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(b /\ c) /\ a ==> a /\ b /\ c`) THEN CONJ_TAC THENL
     [CONJ_TAC THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; ASSUME `1 <= SUC k`;
               ASSUME `SUC k <= dimindex(:N)`] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_COLUMN_UPDATE THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `~(j = SUC k)` ASSUME_TAC THENL
         [UNDISCH_TAC `SUC k < j` THEN ARITH_TAC; ALL_TAC] THEN
        SIMP_TAC[LAMBDA_BETA; ASSUME `1 <= i`; ASSUME `i <= dimindex(:N)`;
                 ASSUME `1 <= j`; ASSUME `j <= dimindex(:N)`;
                 ASSUME `~(j = SUC k)`] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `SUC k < j` THEN ARITH_TAC;
        MP_TAC(ISPECL [`f:A ring`; `k:num`; `m:A^N^N`; `w:A^N`]
                      INDEPENDENT_COLUMNS_UPDATE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        UNDISCH_TAC
         `~(?x. (w:A^N) = ring_matrix_vector_mul f (m:A^N^N) x /\
                ring_vector f x /\
                (!j. 1 <= j /\ j <= dimindex(:N) /\ k < j
                     ==> x$j = ring_0 f))` THEN
        MESON_TAC[]]];
    X_GEN_TAC `n:A^N^N` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_IMAGE; FST; SND] THEN
    ABBREV_TAC
     `m:A^N^N = lambda i j. if j = SUC k then ring_0 f else (n:A^N^N)$i$j` THEN
    ABBREV_TAC `w:A^N = lambda i. (n:A^N^N)$i$(SUC k)` THEN
    SUBGOAL_THEN `ring_matrix f (m:A^N^N) /\ ring_vector f (w:A^N)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m"; "w"] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_COLUMN_ZERO;
        MATCH_MP_TAC RING_VECTOR_MATRIX_COLUMN] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(lambda i j. if j = SUC k then (w:A^N)$i else (m:A^N^N)$i$j):A^N^N = n`
    ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m"; "w"] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; ASSUME `1 <= SUC k`;
               ASSUME `SUC k <= dimindex(:N)`] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
            k < j ==> (m:A^N^N)$i$j = ring_0 f`
    ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN SIMP_TAC[LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`k:num < j`; `~(j = SUC k)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v. ring_vector f v /\
          (!j. 1 <= j /\ j <= dimindex(:N) /\ k < j ==> v$j = ring_0 f) /\
          ring_matrix_vector_mul f (m:A^N^N) v = (lambda i. ring_0 f)
          ==> v = lambda i. ring_0 f`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A^N` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `SUC k < j` THEN ARITH_TAC;
        TRANS_TAC EQ_TRANS `ring_matrix_vector_mul f (m:A^N^N) x` THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
        MATCH_MP_TAC RING_MATRIX_VECTOR_MUL_EQ THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `j = SUC k` SUBST_ALL_TAC THENL
         [UNDISCH_TAC `~((n:A^N^N)$i$j = (m:A^N^N)$i$j)` THEN
          EXPAND_TAC "m" THEN
          SIMP_TAC[LAMBDA_BETA; ASSUME `1 <= i`; ASSUME `i <= dimindex(:N)`;
                   ASSUME `1 <= j`; ASSUME `j <= dimindex(:N)`] THEN
          COND_CASES_TAC THEN REWRITE_TAC[];
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `k:num`; `m:A^N^N`; `w:A^N`]
                  INDEPENDENT_COLUMNS_UPDATE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MATCH_MP_TAC HAS_SIZE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:A^N^N` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_SIZE_DIFF THEN
    SIMP_TAC[HAS_SIZE_RING_VECTOR; ASSUME `FINITE(ring_carrier(f:A ring))`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
      SIMP_TAC[HAS_SIZE_RING_VECTOR_SUPPORT;
               ASSUME `FINITE(ring_carrier(f:A ring))`;
               ARITH_RULE `SUC k <= n ==> k <= n`;
               ASSUME `SUC k <= dimindex(:N)`] THEN
      MATCH_MP_TAC RING_MATRIX_VECTOR_MUL_KERNEL_INJECTIVE THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN SIMP_TAC[] THEN
      REWRITE_TAC[ring_vector] THEN SIMP_TAC[LAMBDA_BETA] THEN
      REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `(x:A^N)$j = ring_0 f /\ (y:A^N)$j = ring_0 f`
         (CONJUNCTS_THEN SUBST1_TAC)
        THENL
         [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          SIMP_TAC[RING_SUB_REFL; RING_0]]];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                  RING_VECTOR_MATRIX_VECTOR_MUL]]]);;

let HAS_SIZE_GENERAL_LINEAR_GROUP = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> group_carrier(general_linear_group f:(A^N^N)group) HAS_SIZE
            nproduct {i | i < dimindex(:N)}
              (\i. CARD(ring_carrier f) EXP dimindex(:N) -
                   CARD(ring_carrier f) EXP i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` HAS_SIZE_INDEPENDENT_COLUMNS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `dimindex(:N)`) THEN
  REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM;
              ARITH_RULE `!j n:num. j <= n /\ n < j <=> F`] THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* The order of SL_N over F_q, using GROUP_EPIMORPHISM_RING_MATRIX_DET.      *)
(* ------------------------------------------------------------------------- *)

let CARD_GENERAL_SPECIAL_LINEAR_GROUP = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> CARD(group_carrier(general_linear_group f:(A^N^N)group)) =
            (CARD(ring_carrier f) - 1) *
            CARD(group_carrier(special_linear_group f:(A^N^N)group))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` HAS_SIZE_GENERAL_LINEAR_GROUP) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `f:A ring` GROUP_EPIMORPHISM_RING_MATRIX_DET) THEN
  REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP CARD_EQ_GROUP_IMAGE_KERNEL) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[group_image; GROUP_KERNEL_RING_MATRIX_DET] THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] CARD_EQ_CARD_IMP)) THEN
  ASM_REWRITE_TAC[mul_c; GSYM CROSS] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `group_carrier(unit_group f:A group) = ring_carrier f DELETE ring_0 f`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; FIELD_UNIT; EXTENSION; IN_ELIM_THM; IN_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(special_linear_group f:(A^N^N)group))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(general_linear_group f:(A^N^N)group)` THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[SUBSET; SPECIAL_LINEAR_GROUP; GENERAL_LINEAR_GROUP; IN_ELIM_THM;
             RING_UNIT_1];
    ASM_SIMP_TAC[CARD_CROSS; FINITE_DELETE; CARD_DELETE; RING_0]]);;

let HAS_SIZE_SPECIAL_LINEAR_GROUP = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> group_carrier(special_linear_group f:(A^N^N)group) HAS_SIZE
            nproduct {i | i < dimindex(:N)}
              (\i. CARD(ring_carrier f) EXP dimindex(:N) -
                   CARD(ring_carrier f) EXP i) DIV
            (CARD(ring_carrier f) - 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(CARD(ring_carrier(f:A ring)) - 1 = 0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_0 f:A`; `ring_carrier(f:A ring)`] CARD_DELETE) THEN
    ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[CARD_EQ_0; FINITE_DELETE] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_DELETE] THEN
    EXISTS_TAC `ring_1 f:A` THEN ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:A ring` HAS_SIZE_GENERAL_LINEAR_GROUP) THEN
  MP_TAC(ISPEC `f:A ring` CARD_GENERAL_SPECIAL_LINEAR_GROUP) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN DISCH_THEN SUBST1_TAC THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(general_linear_group f:(A^N^N)group)` THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[SUBSET; SPECIAL_LINEAR_GROUP; GENERAL_LINEAR_GROUP; IN_ELIM_THM;
             RING_UNIT_1];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[DIV_MULT]]);;

(* ------------------------------------------------------------------------- *)
(* Transvections generate the special linear group over a field and over Z.  *)
(*                                                                           *)
(* A subgroup E of SL_N(r) that contains all the transvections contains each *)
(* matrix of SL_N(r) whose first k columns are those of the identity, by     *)
(* downward induction on k: if the pivot in column k + 1 is 1, then row      *)
(* operations clear the rest of that column; a pivot 1 can be made by row    *)
(* operations from a unit lower down in the column; and in the last column   *)
(* the pivot is the determinant. Over a field an invertible matrix whose     *)
(* first k columns are those of the identity has a nonzero entry below row k *)
(* in column k + 1 (compare row k + 1 of its inverse), so SL_N(F) is         *)
(* generated by the transvections. Over Z the entries below row k in that    *)
(* column generate the unit ideal (again from the inverse), and subtracting  *)
(* one of them from another of no smaller absolute value is a Euclidean      *)
(* algorithm that ends with a unit entry, so SL_N(Z) is also generated by    *)
(* the transvections.                                                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Row reduction by transvections inside a subgroup E of SL_N(r). We work    *)
(* downwards on the number k of leading columns that agree with those of     *)
(* the identity; the next column is cleared once its pivot is 1, and a       *)
(* pivot 1 can be made from a unit lower in the column.                      *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_OF_SPECIAL_LINEAR_GROUP = prove
 (`!r (E:(A^N^N)->bool).
        E subgroup_of special_linear_group r <=>
        (!x. x IN E ==> ring_matrix r x /\ ring_matrix_det r x = ring_1 r) /\
        ring_matrix_1 r IN E /\
        (!x. x IN E ==> ring_matrix_inv r x IN E) /\
        (!x y. x IN E /\ y IN E ==> ring_matrix_mul r x y IN E)`,
  REWRITE_TAC[subgroup_of; SPECIAL_LINEAR_GROUP; SUBSET; IN_ELIM_THM]);;

let SUBGROUP_OF_SPECIAL_LINEAR_MUL = prove
 (`!r (E:(A^N^N)->bool) t m.
        E subgroup_of special_linear_group r /\ t IN E /\
        m IN group_carrier(special_linear_group r)
        ==> ring_matrix_mul r t m IN group_carrier(special_linear_group r)`,
  REWRITE_TAC[subgroup_of; SUBSET] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 SPECIAL_LINEAR_GROUP)))] THEN
  MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[]);;

let SUBGROUP_OF_SPECIAL_LINEAR_LCANCEL = prove
 (`!r (E:(A^N^N)->bool) t m.
        E subgroup_of special_linear_group r /\ t IN E /\
        m IN group_carrier(special_linear_group r) /\
        ring_matrix_mul r t m IN E
        ==> m IN E`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [SUBGROUP_OF_SPECIAL_LINEAR_GROUP]) THEN
  UNDISCH_TAC `(m:A^N^N) IN group_carrier(special_linear_group r)` THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `m = ring_matrix_mul r (ring_matrix_inv r t) (ring_matrix_mul r t m):A^N^N`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV; RING_MATRIX_MUL_LINV;
                 RING_MATRIX_MUL_LID; RING_UNIT_1];
    ASM_SIMP_TAC[]]);;

let SPECIAL_LINEAR_TRANSVECTION_ROW_OP = prove
 (`!r (E:(A^N^N)->bool) k (m:A^N^N) p q x.
        E subgroup_of special_linear_group r /\
        (!i j c. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
                 ~(i = j) /\ c IN ring_carrier r
                 ==> ring_matrix_transvection r i j c IN E) /\
        m IN group_carrier(special_linear_group r) /\
        (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
               ==> m$i$j = if i = j then ring_1 r else ring_0 r) /\
        1 <= p /\ p <= dimindex(:N) /\ k < q /\ q <= dimindex(:N) /\
        ~(p = q) /\ x IN ring_carrier r
        ==> ring_matrix_transvection r p q x IN E /\
            ring_matrix_mul r (ring_matrix_transvection r p q x) m IN
            group_carrier(special_linear_group r) /\
            (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
                   ==> (ring_matrix_mul r (ring_matrix_transvection r p q x)
                                          m)$i$j =
                       if i = j then ring_1 r else ring_0 r) /\
            (!i j. 1 <= i /\ i <= dimindex(:N) /\
                   1 <= j /\ j <= dimindex(:N)
                   ==> (ring_matrix_mul r (ring_matrix_transvection r p q x)
                                          m)$i$j =
                       if i = p then ring_add r (m$i$j) (ring_mul r x (m$q$j))
                       else m$i$j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix r (m:A^N^N) /\ 1 <= q` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    UNDISCH_TAC `(m:A^N^N) IN group_carrier(special_linear_group r)` THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_transvection r p q x:A^N^N IN E` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
          ==> (ring_matrix_mul r (ring_matrix_transvection r p q x)
                                 m:A^N^N)$i$j =
              if i = p then ring_add r (m$i$j) (ring_mul r x (m$q$j))
              else m$i$j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(CONJUNCT2 RING_MATRIX_MUL_TRANSVECTION) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_SPECIAL_LINEAR_MUL THEN
    EXISTS_TAC `E:(A^N^N)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `j <= dimindex(:N) /\ ~(q:num = j)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `i:num = j` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_0; RING_1; COND_ID]);;

let RING_MATRIX_DET_LAST_COLUMN = prove
 (`!r (m:A^N^N).
        ring_matrix r m /\
        (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j < dimindex(:N)
               ==> m$i$j = if i = j then ring_1 r else ring_0 r)
        ==> ring_matrix_det r m = m$(dimindex(:N))$(dimindex(:N))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_DET_UPPER o
    lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ring_matrix_upper] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `j < dimindex(:N) /\ ~(i:num = j)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_product r (1..dimindex(:N))
     (\i. if i = dimindex(:N) then (m:A^N^N)$(dimindex(:N))$(dimindex(:N))
          else ring_1 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `i < dimindex(:N)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    REWRITE_TAC[RING_PRODUCT_DELTA; IN_NUMSEG; LE_REFL; DIMINDEX_GE_1] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
    ASM_SIMP_TAC[LE_REFL; DIMINDEX_GE_1]]);;

let SPECIAL_LINEAR_TRANSVECTION_CLEAR = prove
 (`!r (E:(A^N^N)->bool) k.
        E subgroup_of special_linear_group r /\
        (!i j c. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
                 ~(i = j) /\ c IN ring_carrier r
                 ==> ring_matrix_transvection r i j c IN E) /\
        k < dimindex(:N) /\
        (!m. m IN group_carrier(special_linear_group r) /\
             (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k + 1
                    ==> m$i$j = if i = j then ring_1 r else ring_0 r)
             ==> m IN E)
        ==> !m. m IN group_carrier(special_linear_group r) /\
                (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
                       ==> m$i$j = if i = j then ring_1 r else ring_0 r) /\
                m$(k+1)$(k+1) = ring_1 r
                ==> m IN E`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "next")))) THEN
  SUBGOAL_THEN
   `!s m. m IN group_carrier(special_linear_group r) /\
          (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
                 ==> (m:A^N^N)$i$j = if i = j then ring_1 r else ring_0 r) /\
          m$(k+1)$(k+1) = ring_1 r /\
          (!i. 1 <= i /\ i <= dimindex(:N) /\ s < i /\ ~(i = k + 1)
               ==> m$i$(k+1) = ring_0 r)
          ==> m IN E`
  (fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC(SPEC `dimindex(:N)` th) THEN
             ASM_REWRITE_TAC[] THEN MESON_TAC[NOT_LT]) THEN
  MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
   [X_GEN_TAC `m:A^N^N` THEN STRIP_TAC THEN
    REMOVE_THEN "next" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `j:num <= k` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `j = k + 1` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `i = k + 1` THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= i ==> 0 < i`];
    ALL_TAC] THEN
  X_GEN_TAC `s:num` THEN DISCH_THEN(LABEL_TAC "IH") THEN
  X_GEN_TAC `m:A^N^N` THEN STRIP_TAC THEN
  ASM_CASES_TAC `SUC s <= dimindex(:N) /\ ~(SUC s = k + 1)` THENL
   [ALL_TAC;
    REMOVE_THEN "IH" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `1 <= SUC s /\ k < k + 1 /\ k + 1 <= dimindex(:N) /\
                ~(k + 1 = SUC s) /\ 1 <= k + 1`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `a = (m:A^N^N)$(SUC s)$(k+1)` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    UNDISCH_TAC `(m:A^N^N) IN group_carrier(special_linear_group r)` THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `E:(A^N^N)->bool`; `k:num`; `m:A^N^N`;
                 `SUC s`; `k + 1`; `ring_neg r a:A`]
         SPECIAL_LINEAR_TRANSVECTION_ROW_OP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG]; STRIP_TAC] THEN
  MATCH_MP_TAC SUBGROUP_OF_SPECIAL_LINEAR_LCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `ring_matrix_transvection r (SUC s) (k + 1) (ring_neg r a):A^N^N`] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "IH" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `i = SUC s` THENL
   [ASM_SIMP_TAC[RING_MUL_RID; RING_ADD_RNEG; RING_NEG];
    SUBGOAL_THEN `SUC s < i` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]]]);;

let SPECIAL_LINEAR_TRANSVECTION_PIVOT = prove
 (`!r (E:(A^N^N)->bool) k.
        E subgroup_of special_linear_group r /\
        (!i j c. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
                 ~(i = j) /\ c IN ring_carrier r
                 ==> ring_matrix_transvection r i j c IN E) /\
        k + 1 < dimindex(:N) /\
        (!m. m IN group_carrier(special_linear_group r) /\
             (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
                    ==> m$i$j = if i = j then ring_1 r else ring_0 r) /\
             m$(k+1)$(k+1) = ring_1 r
             ==> m IN E)
        ==> !m l. m IN group_carrier(special_linear_group r) /\
                  (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
                         ==> m$i$j = if i = j then ring_1 r else ring_0 r) /\
                  k < l /\ l <= dimindex(:N) /\ ring_unit r (m$l$(k+1))
                  ==> m IN E`,
  let lemma = prove
   (`!r a u:A.
        a IN ring_carrier r /\ ring_unit r u
        ==> ring_add r a (ring_mul r (ring_mul r (ring_sub r (ring_1 r) a)
                                                 (ring_inv r u)) u) =
            ring_1 r`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_SUB; RING_1; RING_INV;
                 RING_MUL_LINV; RING_MUL_RID] THEN
    RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pivot")))) THEN
  SUBGOAL_THEN `1 <= k + 1 /\ k < k + 1 /\ k + 1 <= dimindex(:N) /\
                k < dimindex(:N) /\ ~(dimindex(:N) = k + 1) /\
                1 <= dimindex(:N)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[DIMINDEX_GE_1] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m l. m IN group_carrier(special_linear_group r) /\
          (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
                 ==> m$i$j = if i = j then ring_1 r else ring_0 r) /\
          k < l /\ l <= dimindex(:N) /\ ~(l = k + 1) /\
          ring_unit r ((m:A^N^N)$l$(k+1))
          ==> m IN E`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(k + 1 = l)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix r (m:A^N^N)` MP_TAC THENL
     [UNDISCH_TAC `(m:A^N^N) IN group_carrier(special_linear_group r)` THEN
      SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM];
      REWRITE_TAC[ring_matrix] THEN DISCH_TAC] THEN
    SUBGOAL_THEN `(m:A^N^N)$(k+1)$(k+1) IN ring_carrier r` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `E:(A^N^N)->bool`; `k:num`; `m:A^N^N`;
                   `k + 1`; `l:num`;
                   `ring_mul r (ring_sub r (ring_1 r) ((m:A^N^N)$(k+1)$(k+1)))
                               (ring_inv r (m$l$(k+1)))`]
           SPECIAL_LINEAR_TRANSVECTION_ROW_OP) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1; RING_INV;
                   RING_UNIT_IN_CARRIER];
      STRIP_TAC] THEN
    MATCH_MP_TAC SUBGROUP_OF_SPECIAL_LINEAR_LCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`;
      `ring_matrix_transvection r (k + 1) l
        (ring_mul r (ring_sub r (ring_1 r) ((m:A^N^N)$(k+1)$(k+1)))
                    (ring_inv r (m$l$(k+1)))):A^N^N`] THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "pivot" MATCH_MP_TAC THEN ASM_SIMP_TAC[lemma];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `l = k + 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `l:num` THEN
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ring_matrix r (m:A^N^N)` MP_TAC THENL
   [UNDISCH_TAC `(m:A^N^N) IN group_carrier(special_linear_group r)` THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM];
    REWRITE_TAC[ring_matrix] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `(m:A^N^N)$(dimindex(:N))$(k+1) IN ring_carrier r`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `E:(A^N^N)->bool`; `k:num`; `m:A^N^N`;
                 `dimindex(:N)`; `k + 1`;
                 `ring_mul r (ring_sub r (ring_1 r)
                                ((m:A^N^N)$(dimindex(:N))$(k+1)))
                             (ring_inv r (m$(k+1)$(k+1)))`]
         SPECIAL_LINEAR_TRANSVECTION_ROW_OP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1; RING_INV; LE_REFL;
                 RING_UNIT_IN_CARRIER];
    STRIP_TAC] THEN
  MATCH_MP_TAC SUBGROUP_OF_SPECIAL_LINEAR_LCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `ring_matrix_transvection r (dimindex(:N)) (k + 1)
      (ring_mul r (ring_sub r (ring_1 r) ((m:A^N^N)$(dimindex(:N))$(k+1)))
                  (ring_inv r (m$(k+1)$(k+1)))):A^N^N`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `dimindex(:N)` THEN
  ASM_SIMP_TAC[LE_REFL; lemma; RING_UNIT_1]);;

(* ------------------------------------------------------------------------- *)
(* Over a field, SL_N is generated by the transvections.                     *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_PIVOT_EXISTS = prove
 (`!r (m:A^N^N) k.
        ~(ring_1 r = ring_0 r) /\
        ring_matrix r m /\ ring_unit r (ring_matrix_det r m) /\
        k < dimindex(:N) /\
        (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
               ==> m$i$j = if i = j then ring_1 r else ring_0 r)
        ==> ?l. k < l /\ l <= dimindex(:N) /\ ~(m$l$(k+1) = ring_0 r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^N^N`] RING_MATRIX_MUL_LINV) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^N^N`] RING_MATRIX_INV) THEN
  SPEC_TAC(`ring_matrix_inv r (m:A^N^N)`,`n:A^N^N`) THEN
  X_GEN_TAC `n:A^N^N` THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "inv") THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
  SUBGOAL_THEN `1 <= k + 1 /\ k + 1 <= dimindex(:N)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!j. 1 <= j /\ j <= k ==> (n:A^N^N)$(k+1)$j = ring_0 r`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `j <= dimindex(:N) /\ ~(k + 1 = j)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "inv" (MP_TAC o AP_TERM `\x:A^N^N. x$(k+1)$j`) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT; RING_MATRIX_1_COMPONENT] THEN
    MATCH_MP_TAC(MESON[] `(a:A) = b ==> a = c ==> b = c`) THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (1..dimindex(:N))
        (\p. if p = j then (n:A^N^N)$(k+1)$j else ring_0 r)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
      ASM_CASES_TAC `p:num = j` THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG]];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b /\ ~c <=> ~(a /\ b ==> c)`] THEN
  REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(ring_1 r:A = ring_0 r)` THEN REWRITE_TAC[] THEN
  REMOVE_THEN "inv" (MP_TAC o AP_TERM `\x:A^N^N. x$(k+1)$(k+1)`) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT; RING_MATRIX_1_COMPONENT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `p:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
  ASM_CASES_TAC `p:num <= k` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; GSYM NOT_LE]);;

let SPECIAL_LINEAR_TRANSVECTION_SUBGROUP_REDUCTION = prove
 (`!r (E:(A^N^N)->bool).
        E subgroup_of special_linear_group r /\
        (!i j c. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
                 ~(i = j) /\ c IN ring_carrier r
                 ==> ring_matrix_transvection r i j c IN E) /\
        (!k (m:A^N^N).
               k + 1 < dimindex(:N) /\
               m IN group_carrier(special_linear_group r) /\
               (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
                      ==> m$i$j = if i = j then ring_1 r else ring_0 r)
               ==> ?l. k < l /\ l <= dimindex(:N) /\ ring_unit r (m$l$(k+1)))
        ==> group_carrier(special_linear_group r) SUBSET E`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "unit"))) THEN
  SUBGOAL_THEN
   `!d k. k + d = dimindex(:N)
          ==> !m. m IN group_carrier(special_linear_group r) /\
                  (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
                         ==> (m:A^N^N)$i$j =
                             if i = j then ring_1 r else ring_0 r)
                  ==> m IN E`
  (fun th -> REWRITE_TAC[SUBSET] THEN X_GEN_TAC `m:A^N^N` THEN DISCH_TAC THEN
             MATCH_MP_TAC(REWRITE_RULE[ADD_CLAUSES]
               (SPECL [`dimindex(:N)`; `0`] th)) THEN
             ASM_SIMP_TAC[ARITH_RULE `1 <= j /\ j <= 0 <=> F`]) THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `k:num` THEN REWRITE_TAC[ADD_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `m:A^N^N` THEN STRIP_TAC THEN
    SUBGOAL_THEN `m = ring_matrix_1 r:A^N^N` SUBST1_TAC THENL
     [ASM_SIMP_TAC[CART_EQ; RING_MATRIX_1_COMPONENT];
      ASM_SMT_TAC[SUBGROUP_OF_SPECIAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k + 1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `E:(A^N^N)->bool`; `k:num`]
         SPECIAL_LINEAR_TRANSVECTION_CLEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  X_GEN_TAC `m:A^N^N` THEN STRIP_TAC THEN
  ASM_CASES_TAC `k + 1 < dimindex(:N)` THENL
   [MP_TAC(ISPECL [`r:A ring`; `E:(A^N^N)->bool`; `k:num`]
           SPECIAL_LINEAR_TRANSVECTION_PIVOT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REMOVE_THEN "unit" (MP_TAC o SPECL [`k:num`; `m:A^N^N`]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `k + 1 = dimindex(:N)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `(m:A^N^N) IN group_carrier(special_linear_group r)` THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_MATRIX_DET_LAST_COLUMN THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let FIELD_SPECIAL_LINEAR_GENERATED_BY_TRANSVECTIONS = prove
 (`!f:A ring.
        field f
        ==> group_carrier
             (subgroup_generated (special_linear_group f)
               {ring_matrix_transvection f i j c:A^N^N | i,j,c |
                1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
                ~(i = j) /\ c IN ring_carrier f}) =
            group_carrier(special_linear_group f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
  MATCH_MP_TAC SPECIAL_LINEAR_TRANSVECTION_SUBGROUP_REDUCTION THEN
  REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_TRANSVECTION];
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`i:num`; `j:num`; `c:A`] THEN ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `m:A^N^N`; `k:num`]
           RING_MATRIX_PIVOT_EXISTS) THEN
    UNDISCH_TAC `(m:A^N^N) IN group_carrier(special_linear_group f)` THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_1; FIELD_NONTRIVIAL;
                 ARITH_RULE `k + 1 < n ==> k < n`] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let FIELD_SUBGROUP_GENERATED_TRANSVECTIONS = prove
 (`!f:A ring.
        field f
        ==> subgroup_generated (special_linear_group f)
              {ring_matrix_transvection f i j c:A^N^N | i,j,c |
               1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
               ~(i = j) /\ c IN ring_carrier f} =
            special_linear_group f`,
  SIMP_TAC[GROUPS_EQ; FIELD_SPECIAL_LINEAR_GENERATED_BY_TRANSVECTIONS] THEN
  REWRITE_TAC[SUBGROUP_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* Over the integers, SL_N(Z) is generated by the transvections: the unit    *)
(* pivot is made by a Euclidean algorithm on the column below the pivot.     *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_TRANSVECTION_SUBGROUP_REDUCTION_GEN = prove
 (`!r (E:(A^N^N)->bool).
        E subgroup_of special_linear_group r /\
        (!i j c. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
                 ~(i = j) /\ c IN ring_carrier r
                 ==> ring_matrix_transvection r i j c IN E) /\
        (!k. k + 1 < dimindex(:N) /\
             (!m. m IN group_carrier(special_linear_group r) /\
                  (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
                         ==> m$i$j = if i = j then ring_1 r else ring_0 r) /\
                  (?l. k < l /\ l <= dimindex(:N) /\ ring_unit r (m$l$(k+1)))
                  ==> m IN E)
             ==> !m. m IN group_carrier(special_linear_group r) /\
                     (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
                            ==> m$i$j = if i = j then ring_1 r else ring_0 r)
                     ==> m IN E)
        ==> group_carrier(special_linear_group r) SUBSET E`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "unit"))) THEN
  SUBGOAL_THEN
   `!d k. k + d = dimindex(:N)
          ==> !m. m IN group_carrier(special_linear_group r) /\
                  (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
                         ==> (m:A^N^N)$i$j =
                             if i = j then ring_1 r else ring_0 r)
                  ==> m IN E`
  (fun th -> REWRITE_TAC[SUBSET] THEN X_GEN_TAC `m:A^N^N` THEN DISCH_TAC THEN
             MATCH_MP_TAC(REWRITE_RULE[ADD_CLAUSES]
               (SPECL [`dimindex(:N)`; `0`] th)) THEN
             ASM_SIMP_TAC[ARITH_RULE `1 <= j /\ j <= 0 <=> F`]) THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `k:num` THEN REWRITE_TAC[ADD_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `m:A^N^N` THEN STRIP_TAC THEN
    SUBGOAL_THEN `m = ring_matrix_1 r:A^N^N` SUBST1_TAC THENL
     [ASM_SIMP_TAC[CART_EQ; RING_MATRIX_1_COMPONENT];
      ASM_SMT_TAC[SUBGROUP_OF_SPECIAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k + 1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `E:(A^N^N)->bool`; `k:num`]
         SPECIAL_LINEAR_TRANSVECTION_CLEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  X_GEN_TAC `m:A^N^N` THEN STRIP_TAC THEN
  ASM_CASES_TAC `k + 1 < dimindex(:N)` THENL
   [MP_TAC(ISPECL [`r:A ring`; `E:(A^N^N)->bool`; `k:num`]
           SPECIAL_LINEAR_TRANSVECTION_PIVOT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "unit" (MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `k + 1 = dimindex(:N)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `(m:A^N^N) IN group_carrier(special_linear_group r)` THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_MATRIX_DET_LAST_COLUMN THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let RING_MATRIX_COLUMN_BEZOUT = prove
 (`!r (m:A^N^N) k.
        ring_matrix r m /\ ring_unit r (ring_matrix_det r m) /\
        k < dimindex(:N) /\
        (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
               ==> m$i$j = if i = j then ring_1 r else ring_0 r)
        ==> ?x. (!l. k + 1 <= l /\ l <= dimindex(:N)
                     ==> x l IN ring_carrier r) /\
                ring_sum r (k+1..dimindex(:N))
                  (\l. ring_mul r (x l) (m$l$(k+1))) = ring_1 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^N^N`] RING_MATRIX_MUL_LINV) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^N^N`] RING_MATRIX_INV) THEN
  SPEC_TAC(`ring_matrix_inv r (m:A^N^N)`,`n:A^N^N`) THEN
  X_GEN_TAC `n:A^N^N` THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "inv") THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
  SUBGOAL_THEN `1 <= k + 1 /\ k + 1 <= dimindex(:N)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!j. 1 <= j /\ j <= k ==> (n:A^N^N)$(k+1)$j = ring_0 r`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `j <= dimindex(:N) /\ ~(k + 1 = j)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "inv" (MP_TAC o AP_TERM `\x:A^N^N. x$(k+1)$j`) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT; RING_MATRIX_1_COMPONENT] THEN
    MATCH_MP_TAC(MESON[] `(a:A) = b ==> a = c ==> b = c`) THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (1..dimindex(:N))
        (\p. if p = j then (n:A^N^N)$(k+1)$j else ring_0 r)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
      ASM_CASES_TAC `p:num = j` THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG]];
    ALL_TAC] THEN
  EXISTS_TAC `\l. (n:A^N^N)$(k+1)$l` THEN BETA_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "inv" (MP_TAC o AP_TERM `\x:A^N^N. x$(k+1)$(k+1)`) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT; RING_MATRIX_1_COMPONENT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_SUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_NUMSEG] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `l:num <= k` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[RING_MUL_LZERO]]);;

let INTEGER_SPECIAL_LINEAR_TRANSVECTION_EUCLID = prove
 (`!(E:(int^N^N)->bool) k.
        E subgroup_of special_linear_group integer_ring /\
        (!i j c. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
                 ~(i = j) /\ c IN ring_carrier integer_ring
                 ==> ring_matrix_transvection integer_ring i j c IN E) /\
        k + 1 < dimindex(:N) /\
        (!m. m IN group_carrier(special_linear_group integer_ring) /\
             (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
                    ==> m$i$j = if i = j then ring_1 integer_ring
                                else ring_0 integer_ring) /\
             (?l. k < l /\ l <= dimindex(:N) /\
                  ring_unit integer_ring (m$l$(k+1)))
             ==> m IN E)
        ==> !m. m IN group_carrier(special_linear_group integer_ring) /\
                (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
                       ==> m$i$j = if i = j then ring_1 integer_ring
                                   else ring_0 integer_ring)
                ==> m IN E`,
  let lemma = prove
   (`!a b:int.
        ~(b = &0) /\ abs b <= abs a
        ==> abs(a + (if (&0 <= a <=> &0 <= b) then --(&1) else &1) * b) <
            abs a`,
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN
    INT_ARITH_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "unit")))) THEN
  SUBGOAL_THEN `1 <= k + 1 /\ k + 1 <= dimindex(:N) /\ k < dimindex(:N)`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d m. m IN group_carrier(special_linear_group integer_ring) /\
          (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= k
                 ==> (m:int^N^N)$i$j = if i = j then ring_1 integer_ring
                                       else ring_0 integer_ring) /\
          nsum(k+1..dimindex(:N)) (\l. num_of_int(abs(m$l$(k+1)))) = d
          ==> m IN E`
  (fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC th THEN
             ASM_REWRITE_TAC[] THEN MESON_TAC[]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN
  DISCH_THEN(LABEL_TAC "IH") THEN X_GEN_TAC `m:int^N^N` THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `?l. k < l /\ l <= dimindex(:N) /\
        ring_unit integer_ring ((m:int^N^N)$l$(k+1))`
  THENL [REMOVE_THEN "unit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `?p q. k < p /\ p <= dimindex(:N) /\ k < q /\ q <= dimindex(:N) /\
          ~(p = q) /\ ~((m:int^N^N)$q$(k+1) = &0) /\
          abs(m$q$(k+1)) <= abs(m$p$(k+1))`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `q:num`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`integer_ring`; `E:(int^N^N)->bool`; `k:num`; `m:int^N^N`;
      `p:num`; `q:num`;
      `if (&0 <= (m:int^N^N)$p$(k+1) <=> &0 <= m$q$(k+1))
       then --(&1) else &1:int`]
     SPECIAL_LINEAR_TRANSVECTION_ROW_OP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
      ASM_ARITH_TAC;
      STRIP_TAC] THEN
    MATCH_MP_TAC SUBGROUP_OF_SPECIAL_LINEAR_LCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`integer_ring`;
      `ring_matrix_transvection integer_ring p q
        (if (&0 <= (m:int^N^N)$p$(k+1) <=> &0 <= m$q$(k+1))
         then --(&1) else &1:int):int^N^N`] THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "IH" (MP_TAC o SPEC
     `nsum(k+1..dimindex(:N))
       (\l. num_of_int(abs((ring_matrix_mul integer_ring
              (ring_matrix_transvection integer_ring p q
                (if (&0 <= (m:int^N^N)$p$(k+1) <=> &0 <= m$q$(k+1))
                 then --(&1) else &1:int)) m:int^N^N)$l$(k+1))))`) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl) o
        check (fun th -> rand(concl th) = `d:num`)) THEN
      MATCH_MP_TAC NSUM_LT THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
        SUBGOAL_THEN `1 <= l` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[INTEGER_RING] THEN COND_CASES_TAC THEN
        REWRITE_TAC[LE_REFL] THEN
        FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC LT_IMP_LE THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
        SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
        MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `p:num` THEN
        SUBGOAL_THEN `1 <= p /\ k + 1 <= p` STRIP_ASSUME_TAC THENL
         [ASM_ARITH_TAC; ASM_SIMP_TAC[INTEGER_RING]] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
        SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
        MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[]];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_EXISTS_THM]) THEN
  MP_TAC(ISPECL [`integer_ring`; `m:int^N^N`; `k:num`]
         RING_MATRIX_COLUMN_BEZOUT) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `(m:int^N^N) IN group_carrier(special_linear_group integer_ring)` THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; RING_UNIT_1] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[INTEGER_RING; IN_UNIV]] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->int` (LABEL_TAC "bez")) THEN
  ASM_CASES_TAC
   `?l. k < l /\ l <= dimindex(:N) /\ ~((m:int^N^N)$l$(k+1) = &0)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `l0:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!l. k + 1 <= l /\ l <= dimindex(:N) /\ ~(l = l0)
          ==> (m:int^N^N)$l$(k+1) = &0`
    ASSUME_TAC THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `k < l /\ ~(l0:num = l)` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`l0:num`; `l:num`]) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`l:num`; `l0:num`]) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l0:num` o check (is_forall o concl) o
      check (fun th -> can (find_term ((=) `ring_unit integer_ring`))
                           (concl th))) THEN
    ASM_REWRITE_TAC[INTEGER_RING_UNIT] THEN REMOVE_THEN "bez" MP_TAC THEN
    SUBGOAL_THEN
     `ring_sum integer_ring (k+1..dimindex(:N))
        (\l. y l * (m:int^N^N)$l$(k+1)) =
      ring_sum integer_ring (k+1..dimindex(:N))
        (\l. if l = l0 then y l0 * m$l0$(k+1) else &0)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN BETA_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[INTEGER_RING; INT_MUL_RZERO];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 INTEGER_RING))] THEN
    REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; INTEGER_RING; IN_UNIV] THEN
    SUBGOAL_THEN `k + 1 <= l0` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[INT_MUL_EQ_1]] THEN
    MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN
    DISCH_TAC THEN REMOVE_THEN "bez" MP_TAC THEN
    MATCH_MP_TAC(MESON[]
     `(a:int) = ring_0 integer_ring /\ ~(ring_0 integer_ring = c)
      ==> a = c ==> p`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `(m:int^N^N)$l$(k+1) = &0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        REWRITE_TAC[INTEGER_RING; INT_MUL_RZERO]];
      REWRITE_TAC[INTEGER_RING] THEN INT_ARITH_TAC]]);;

let INTEGER_SPECIAL_LINEAR_GENERATED_BY_TRANSVECTIONS = prove
 (`group_carrier
    (subgroup_generated (special_linear_group integer_ring)
      {ring_matrix_transvection integer_ring i j c:int^N^N | i,j,c |
       1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
       ~(i = j) /\ c IN ring_carrier integer_ring}) =
   group_carrier(special_linear_group integer_ring)`,
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
  SUBGOAL_THEN
   `!i j c. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
            ~(i = j) /\ c IN ring_carrier integer_ring
            ==> ring_matrix_transvection integer_ring i j c:int^N^N IN
                group_carrier
                 (subgroup_generated (special_linear_group integer_ring)
                   {ring_matrix_transvection integer_ring i j c:int^N^N |
                    i,j,c |
                    1 <= i /\ i <= dimindex(:N) /\
                    1 <= j /\ j <= dimindex(:N) /\
                    ~(i = j) /\ c IN ring_carrier integer_ring})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_TRANSVECTION];
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`i:num`; `j:num`; `c:int`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC SPECIAL_LINEAR_TRANSVECTION_SUBGROUP_REDUCTION_GEN THEN
  ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC INTEGER_SPECIAL_LINEAR_TRANSVECTION_EUCLID THEN
  ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED]);;

let INTEGER_SUBGROUP_GENERATED_TRANSVECTIONS = prove
 (`subgroup_generated (special_linear_group integer_ring)
     {ring_matrix_transvection integer_ring i j c:int^N^N | i,j,c |
      1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
      ~(i = j) /\ c IN ring_carrier integer_ring} =
   special_linear_group integer_ring`,
  REWRITE_TAC[GROUPS_EQ;
              INTEGER_SPECIAL_LINEAR_GENERATED_BY_TRANSVECTIONS] THEN
  REWRITE_TAC[SUBGROUP_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* Simplicity of PSL_n(F) by Iwasawa's criterion.                            *)
(*                                                                           *)
(* Iwasawa's lemma: if G acts 2-transitively on a set s, the stabilizer of   *)
(* a point has an abelian normal subgroup whose conjugates generate G, and   *)
(* G is generated by its commutators, then every normal subgroup of G acts   *)
(* trivially or is all of G, so G modulo the kernel of the action is simple. *)
(* It is applied to SL_n(F) acting on the lines {c v | c IN F} (v nonzero)   *)
(* of F^n: the action is 2-transitive for n >= 2 with the scalars as kernel, *)
(* the transvections with a fixed direction form an abelian normal subgroup  *)
(* of a point stabilizer whose conjugates generate SL_n(F), and SL_n(F) is   *)
(* perfect when n >= 3 or F has more than 3 elements. Finally the order of   *)
(* PSL_n(F_q) is the order of SL_n(F_q) divided by gcd(n,q-1).               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Lines: the sets {c v | c IN ring_carrier r} for nonzero vectors v. The    *)
(* invertible matrices act on them by images. Over a field the kernel of     *)
(* the action of SL_N is the group of scalars c with c^N = 1.                *)
(* ------------------------------------------------------------------------- *)

let ring_vector_line = new_definition
 `ring_vector_line (r:A ring) (v:A^N) =
        {(lambda i. ring_mul r c (v$i)):A^N | c | c IN ring_carrier r}`;;

let ring_lines = new_definition
 `(ring_lines (r:A ring)):(A^N->bool)->bool =
        {ring_vector_line r v | v |
         ring_vector r v /\ ~(v = lambda i. ring_0 r)}`;;

let IN_RING_VECTOR_LINE = prove
 (`!r (v:A^N) x.
        x IN ring_vector_line r v <=>
        ?c. c IN ring_carrier r /\ x = lambda i. ring_mul r c (v$i)`,
  REWRITE_TAC[ring_vector_line; IN_ELIM_THM]);;

let RING_VECTOR_LINE_SELF = prove
 (`!r (v:A^N). ring_vector r v ==> v IN ring_vector_line r v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
  EXISTS_TAC `ring_1 r:A` THEN REWRITE_TAC[RING_1] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN ASM_SIMP_TAC[RING_MUL_LID]);;

let RING_VECTOR_LINE_IMAGE = prove
 (`!r (m:A^N^M) (v:A^N).
        ring_matrix r m /\ ring_vector r v
        ==> IMAGE (ring_matrix_vector_mul r m) (ring_vector_line r v) =
            ring_vector_line r (ring_matrix_vector_mul r m v)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_RING_VECTOR_LINE] THEN
  ASM_MESON_TAC[RING_MATRIX_VECTOR_MUL_LMUL]);;

let RING_VECTOR_LINE_UNIT_MUL = prove
 (`!r c (v:A^N).
        ring_unit r c /\ ring_vector r v
        ==> ring_vector_line r (lambda i. ring_mul r c (v$i)) =
            ring_vector_line r v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `ring_mul r (ring_inv r c) c = ring_1 r:A` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_LINV]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
  REWRITE_TAC[EXTENSION; IN_RING_VECTOR_LINE] THEN X_GEN_TAC `x:A^N` THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `ring_mul r d c:A` THEN ASM_SIMP_TAC[RING_MUL; RING_MUL_ASSOC];
    EXISTS_TAC `ring_mul r d (ring_inv r c):A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(v:A^N)$i IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL; RING_INV] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LID] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_RID]]);;

let GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES = prove
 (`!r:A ring.
        group_action (general_linear_group r:(A^N^N)group) (ring_lines r)
                     (\m. IMAGE (ring_matrix_vector_mul r m))`,
  GEN_TAC THEN REWRITE_TAC[group_action; GENERAL_LINEAR_GROUP; ring_lines] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_IMAGE; RING_MATRIX_1; RING_MATRIX_MUL;
               RING_VECTOR_MATRIX_VECTOR_MUL; RING_MATRIX_VECTOR_MUL_1;
               RING_MATRIX_VECTOR_MUL_ASSOC] THEN
  EXISTS_TAC `ring_matrix_vector_mul r (m:A^N^N) (v:A^N)` THEN
  ASM_SIMP_TAC[RING_VECTOR_MATRIX_VECTOR_MUL; RING_MATRIX_VECTOR_MUL_NONZERO]);;

let GROUP_ACTION_SPECIAL_LINEAR_GROUP_LINES = prove
 (`!r:A ring.
        group_action (special_linear_group r:(A^N^N)group) (ring_lines r)
                     (\m. IMAGE (ring_matrix_vector_mul r m))`,
  GEN_TAC THEN REWRITE_TAC[special_linear_group] THEN
  MATCH_MP_TAC GROUP_ACTION_FROM_SUBGROUP THEN
  REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES]);;

let SPECIAL_LINEAR_GROUP_LINES_KERNEL = prove
 (`!f:A ring.
        field f
        ==> {g | g IN group_carrier(special_linear_group f) /\
                 !L. L IN ring_lines f
                     ==> IMAGE (ring_matrix_vector_mul f g) L = L} =
            {ring_matrix_scalar f c:A^N^N | c |
             c IN ring_carrier f /\ ring_pow f c (dimindex(:N)) = ring_1 f}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `c:A` THEN
    STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `f:A ring` SCALAR_NORMAL_SUBGROUP_SPECIAL_LINEAR_GROUP) THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
                 MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[ring_lines; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `v:A^N` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_VECTOR_LINE_IMAGE; RING_MATRIX_SCALAR_EQ;
                   RING_MATRIX_VECTOR_MUL_SCALAR] THEN
      MATCH_MP_TAC RING_VECTOR_LINE_UNIT_MUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `c:A`; `dimindex(:N)`] RING_UNIT_POW_EQ) THEN
      ASM_REWRITE_TAC[RING_UNIT_1; DIMINDEX_NONZERO]]] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `g:A^N^N` THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "fix")) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ring_matrix]) THEN
  SUBGOAL_THEN `~(ring_1 f:A = ring_0 f)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:A^N. ring_vector f v /\ ~(v = lambda i. ring_0 f)
            ==> ?c. c IN ring_carrier f /\
                    ring_matrix_vector_mul f (g:A^N^N) v =
                    lambda i. ring_mul f c (v$i)`
  (LABEL_TAC "eig") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IN_RING_VECTOR_LINE] THEN
    USE_THEN "fix" (MP_TAC o SPEC `ring_vector_line f (v:A^N)`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ring_lines; IN_ELIM_THM] THEN EXISTS_TAC `v:A^N` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `v:A^N` THEN ASM_SIMP_TAC[RING_VECTOR_LINE_SELF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i k. 1 <= i /\ i <= dimindex(:N) /\ 1 <= k /\ k <= dimindex(:N) /\
          ~(k = i)
          ==> (g:A^N^N)$k$i = ring_0 f`
  (LABEL_TAC "off") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "eig" (MP_TAC o SPEC `ring_vector_basis f i:A^N`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\x:A^N. x$i`) THEN
      ASM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o AP_TERM `\x:A^N. x$k`))) THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS; LAMBDA_BETA] THEN
    ASM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA; RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= dimindex(:N) ==> (g:A^N^N)$j$j = g$1$1`
  (LABEL_TAC "diag") THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `j = 1` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "eig" (MP_TAC o SPEC
     `(lambda l. if l = 1 \/ l = j then ring_1 f else ring_0 f):A^N`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ring_vector] THEN SIMP_TAC[LAMBDA_BETA] THEN
        REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
        DISCH_THEN(MP_TAC o AP_TERM `\x:A^N. x$1`) THEN
        SIMP_TAC[LAMBDA_BETA; LE_REFL; DIMINDEX_GE_1] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(fun th -> MP_TAC(AP_TERM `\x:A^N. x$1` th) THEN
                         MP_TAC(AP_TERM `\x:A^N. x$j` th)) THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS_ADD; LAMBDA_BETA; LE_REFL;
                 DIMINDEX_GE_1; RING_MUL_RID] THEN
    ASM_SIMP_TAC[LE_REFL; DIMINDEX_GE_1; RING_ADD_LZERO; RING_ADD_RZERO] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c = (g:A^N^N)$1$1` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[LE_REFL; DIMINDEX_GE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `g = ring_matrix_scalar f c:A^N^N` ASSUME_TAC THENL
   [SIMP_TAC[CART_EQ; RING_MATRIX_SCALAR_COMPONENT] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT] THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_SIMP_TAC[];
      USE_THEN "off" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_matrix_det f (g:A^N^N) = ring_1 f` THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR]);;

(* ------------------------------------------------------------------------- *)
(* SL_N(F) acts 2-transitively on the lines of F^N when N >= 2. Explicit     *)
(* lower triangular matrices (corrected by one transvection) give an element *)
(* with a prescribed first column, and an element fixing the line of e_1     *)
(* with a prescribed second column.                                          *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_GROUP_FIRST_COLUMN = prove
 (`!f (v:A^N).
        field f /\ 2 <= dimindex(:N) /\ ring_vector f v /\
        ~(v = lambda i. ring_0 f)
        ==> ?g:A^N^N. g IN group_carrier(special_linear_group f) /\
                !k. 1 <= k /\ k <= dimindex(:N) ==> g$k$1 = v$k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!w:A^N. ring_vector f w /\ ~(w$1 = ring_0 f)
            ==> ?g:A^N^N. g IN group_carrier(special_linear_group f) /\
                    !k. 1 <= k /\ k <= dimindex(:N) ==> g$k$1 = w$k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(w:A^N)$1 IN ring_carrier f /\ ring_unit f (w$1) /\
      ring_inv f (w$1) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_INV; LE_REFL; DIMINDEX_GE_1];
      ALL_TAC] THEN
    EXISTS_TAC
     `(lambda i j. if j = 1 then (w:A^N)$i
                   else if i = j then
                     (if j = 2 then ring_inv f (w$1) else ring_1 f)
                   else ring_0 f):A^N^N` THEN
    SIMP_TAC[LAMBDA_BETA; LE_REFL; DIMINDEX_GE_1] THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
      REWRITE_TAC[ring_matrix] THEN SIMP_TAC[LAMBDA_BETA] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_DET_LOWER o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ring_matrix_lower] THEN SIMP_TAC[LAMBDA_BETA] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `~(j = 1) /\ ~(i:num = j)` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_product f (1..dimindex(:N))
       (\i. if i = 1 then (w:A^N)$1
            else if i = 2 then ring_inv f (w$1) else ring_1 f)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA] THEN
      ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_PRODUCT_NUMSEG_TWO; RING_MUL_RINV]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(v:A^N)$1 = ring_0 f` THENL
   [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `?p. 1 <= p /\ p <= dimindex(:N) /\ ~((v:A^N)$p = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(v:A^N = lambda i. ring_0 f)` THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 1) /\ ~(1 = p)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `(lambda k. if k = 1 then (v:A^N)$p else v$k):A^N`) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
    ASM_SIMP_TAC[ring_vector; LAMBDA_BETA; LE_REFL; DIMINDEX_GE_1] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `g:A^N^N` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `ring_matrix f (g:A^N^N)` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:A^N^N) IN group_carrier(special_linear_group f)` THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_matrix_mul f (ring_matrix_transvection f 1 p (ring_neg f (ring_1 f)))
                      (g:A^N^N)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 SPECIAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC GROUP_MUL THEN
    ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_TRANSVECTION; RING_NEG; RING_1];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_TRANSVECTION; RING_NEG; RING_1; LE_REFL;
               DIMINDEX_GE_1] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; LE_REFL; DIMINDEX_GE_1] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
  ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_1; RING_ADD_RNEG]);;

let SPECIAL_LINEAR_GROUP_SECOND_COLUMN = prove
 (`!f (u:A^N).
        field f /\ 2 <= dimindex(:N) /\ ring_vector f u /\
        (?q. 2 <= q /\ q <= dimindex(:N) /\ ~(u$q = ring_0 f))
        ==> ?h:A^N^N.
              h IN group_carrier(special_linear_group f) /\
              (!k. 2 <= k /\ k <= dimindex(:N) ==> h$k$1 = ring_0 f) /\
              (!k. 1 <= k /\ k <= dimindex(:N) ==> h$k$2 = u$k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!w:A^N. ring_vector f w /\ ~(w$2 = ring_0 f)
            ==> ?h:A^N^N.
                  h IN group_carrier(special_linear_group f) /\
                  (!k. 2 <= k /\ k <= dimindex(:N) ==> h$k$1 = ring_0 f) /\
                  (!k. 1 <= k /\ k <= dimindex(:N) ==> h$k$2 = w$k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(w:A^N)$1 IN ring_carrier f /\ (w:A^N)$2 IN ring_carrier f /\
      ring_unit f (w$2) /\ ring_inv f (w$2) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_INV; LE_REFL; DIMINDEX_GE_1; ARITH];
      ALL_TAC] THEN
    ABBREV_TAC
     `K = (lambda i j. if j = 1 then
                         (if i = 1 then ring_inv f ((w:A^N)$2) else ring_0 f)
                       else if j = 2 then (if i = 1 then ring_0 f else w$i)
                       else if i = j then ring_1 f else ring_0 f):A^N^N` THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
            ==> (K:A^N^N)$i$j =
                if j = 1 then
                  (if i = 1 then ring_inv f ((w:A^N)$2) else ring_0 f)
                else if j = 2 then (if i = 1 then ring_0 f else w$i)
                else if i = j then ring_1 f else ring_0 f`
    (LABEL_TAC "K") THENL
     [EXPAND_TAC "K" THEN SIMP_TAC[LAMBDA_BETA]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix f (K:A^N^N)` ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
      ASM_SIMP_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
      REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `(K:A^N^N) IN group_carrier(special_linear_group f)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_DET_LOWER o
        lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[ring_matrix_lower] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN `~(j = 1) /\ ~(i:num = j) /\ (j = 2 ==> i = 1)`
        STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_product f (1..dimindex(:N))
         (\i. if i = 1 then ring_inv f ((w:A^N)$2)
              else if i = 2 then w$2 else ring_1 f)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
        ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[ARITH] THEN
        ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[ARITH];
        ASM_SIMP_TAC[RING_PRODUCT_NUMSEG_TWO; RING_MUL_LINV]];
      ALL_TAC] THEN
    EXISTS_TAC
     `ring_matrix_mul f
       (ring_matrix_transvection f 1 2
          (ring_mul f ((w:A^N)$1) (ring_inv f (w$2))))
       (K:A^N^N)` THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
        SPECIAL_LINEAR_GROUP)))] THEN
      MATCH_MP_TAC GROUP_MUL THEN
      ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_TRANSVECTION; RING_MUL; ARITH];
      X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_TRANSVECTION; RING_MUL; ARITH;
                   LE_REFL; DIMINDEX_GE_1;
                   ARITH_RULE `2 <= k ==> 1 <= k /\ ~(k = 1)`];
      X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_TRANSVECTION; RING_MUL; ARITH;
                   LE_REFL; DIMINDEX_GE_1] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[ARITH] THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV;
                   RING_MUL_RID; RING_ADD_LZERO; RING_MUL]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(u:A^N)$2 = ring_0 f` THENL
   [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~(q = 2) /\ ~(2 = q) /\ 1 <= q` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `2 <= q ==> 1 <= q`]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `(lambda k. if k = 2 then (u:A^N)$q else u$k):A^N`) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
    ASM_SIMP_TAC[ring_vector; LAMBDA_BETA; ARITH] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `h:A^N^N` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `ring_matrix f (h:A^N^N)` ASSUME_TAC THENL
   [UNDISCH_TAC `(h:A^N^N) IN group_carrier(special_linear_group f)` THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_matrix_mul f (ring_matrix_transvection f 2 q (ring_neg f (ring_1 f)))
                      (h:A^N^N)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 SPECIAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC GROUP_MUL THEN
    ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_TRANSVECTION; RING_NEG; RING_1];
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_TRANSVECTION; RING_NEG; RING_1; LE_REFL;
                 DIMINDEX_GE_1; ARITH_RULE `2 <= k ==> 1 <= k`] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_NEG; RING_1; RING_0];
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_TRANSVECTION; RING_NEG; RING_1; LE_REFL;
                 DIMINDEX_GE_1; ARITH] THEN
    ASM_SIMP_TAC[LAMBDA_BETA; ARITH] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
    ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_1; RING_ADD_RNEG]]);;

let SPECIAL_LINEAR_GROUP_LINES_STANDARD_PAIR = prove
 (`!f x y:A^N->bool.
        field f /\ 2 <= dimindex(:N) /\
        x IN ring_lines f /\ y IN ring_lines f /\ ~(x = y)
        ==> ?g. g IN group_carrier(special_linear_group f) /\
                IMAGE (ring_matrix_vector_mul f g)
                      (ring_vector_line f (ring_vector_basis f 1)) = x /\
                IMAGE (ring_matrix_vector_mul f g)
                      (ring_vector_line f (ring_vector_basis f 2)) = y`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `~(x:A^N->bool = y)` THEN
  UNDISCH_TAC `(y:A^N->bool) IN ring_lines f` THEN
  UNDISCH_TAC `(x:A^N->bool) IN ring_lines f` THEN
  REWRITE_TAC[ring_lines; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A^N`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A^N`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_1 f:A = ring_0 f)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `v:A^N`] SPECIAL_LINEAR_GROUP_FIRST_COLUMN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:A^N^N` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_matrix f (g1:A^N^N) /\ ring_matrix_det f g1 = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(g1:A^N^N) IN group_carrier(special_linear_group f)` THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_vector_mul f (g1:A^N^N) (ring_vector_basis f 1) = (v:A^N)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS_COLUMN; LE_REFL;
                 DIMINDEX_GE_1] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = ring_matrix_vector_mul f (ring_matrix_inv f (g1:A^N^N)) (w:A^N)` THEN
  SUBGOAL_THEN
   `ring_vector f (u:A^N) /\ ring_matrix_vector_mul f (g1:A^N^N) u = w`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_INV;
                 RING_MATRIX_MUL_RINV; RING_UNIT_1;
                 RING_MATRIX_VECTOR_MUL_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `?q. 2 <= q /\ q <= dimindex(:N) /\ ~((u:A^N)$q = ring_0 f)`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[TAUT `a /\ b /\ ~c <=> ~(a /\ b ==> c)`] THEN
    REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(u:A^N) =
      lambda i. ring_mul f (u$1) ((ring_vector_basis f 1:A^N)$i)`
    ASSUME_TAC THENL
     [SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_vector_basis] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
      COND_CASES_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_RID; LE_REFL; DIMINDEX_GE_1];
        ASM_SIMP_TAC[RING_MUL_RZERO; LE_REFL; DIMINDEX_GE_1] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:A^N) = lambda i. ring_mul f ((u:A^N)$1) ((v:A^N)$i)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_matrix_vector_mul f (g1:A^N^N) (u:A^N) = w` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
      ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_LMUL; RING_VECTOR_RING_VECTOR_BASIS;
                   LE_REFL; DIMINDEX_GE_1];
      ALL_TAC] THEN
    ASM_CASES_TAC `(u:A^N)$1 = ring_0 f` THENL
     [UNDISCH_TAC `~(w:A^N = lambda i. ring_0 f)` THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN ASM_SIMP_TAC[RING_MUL_LZERO];
      UNDISCH_TAC
       `~(ring_vector_line f (v:A^N) = ring_vector_line f w)` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_VECTOR_LINE_UNIT_MUL THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
      ASM_SIMP_TAC[FIELD_UNIT; LE_REFL; DIMINDEX_GE_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A^N`] SPECIAL_LINEAR_GROUP_SECOND_COLUMN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:A^N^N` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_matrix f (h:A^N^N) /\ ring_matrix_det f h = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(h:A^N^N) IN group_carrier(special_linear_group f)` THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  EXISTS_TAC `ring_matrix_mul f (g1:A^N^N) (h:A^N^N)` THEN
  SUBGOAL_THEN
   `!z:A^N. ring_vector f z
            ==> IMAGE (ring_matrix_vector_mul f
                        (ring_matrix_mul f (g1:A^N^N) h))
                      (ring_vector_line f z) =
                ring_vector_line f
                 (ring_matrix_vector_mul f g1 (ring_matrix_vector_mul f h z))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_VECTOR_LINE_IMAGE; RING_MATRIX_MUL;
                 RING_MATRIX_VECTOR_MUL_ASSOC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_VECTOR_RING_VECTOR_BASIS] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 SPECIAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC;
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS_COLUMN; ARITH] THEN
    AP_TERM_TAC THEN
    UNDISCH_TAC `ring_matrix_vector_mul f (g1:A^N^N) (u:A^N) = w` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `ring_matrix_vector_mul f h (ring_vector_basis f 1) =
    (lambda i. ring_mul f ((h:A^N^N)$1$1)
                          ((ring_vector_basis f 1:A^N)$i))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS_COLUMN; LE_REFL;
                 DIMINDEX_GE_1] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_vector_basis] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_RID; LE_REFL; DIMINDEX_GE_1];
      ASM_SIMP_TAC[RING_MUL_RZERO; LE_REFL; DIMINDEX_GE_1] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A^N^N)$1$1 IN ring_carrier f` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
    ASM_SIMP_TAC[LE_REFL; DIMINDEX_GE_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_LMUL; RING_VECTOR_RING_VECTOR_BASIS] THEN
  MATCH_MP_TAC RING_VECTOR_LINE_UNIT_MUL THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `h:A^N^N`; `ring_vector_basis f 1:A^N`]
         RING_MATRIX_VECTOR_MUL_NONZERO) THEN
  ASM_SIMP_TAC[RING_UNIT_1; RING_VECTOR_RING_VECTOR_BASIS] THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `\x:A^N. x$1`) THEN
    ASM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA; LE_REFL; DIMINDEX_GE_1];
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS_COLUMN; LE_REFL;
                 DIMINDEX_GE_1] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let RING_VECTOR_LINE_BASIS_IN_LINES = prove
 (`!f j. field f /\ 1 <= j /\ j <= dimindex(:N)
         ==> ring_vector_line f (ring_vector_basis f j:A^N) IN ring_lines f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_lines; IN_ELIM_THM] THEN
  EXISTS_TAC `ring_vector_basis f j:A^N` THEN
  REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x:A^N. x$j`) THEN
  ASM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA; FIELD_NONTRIVIAL]);;

let SPECIAL_LINEAR_GROUP_LINES_2_TRANSITIVE = prove
 (`!f x y x' y':A^N->bool.
        field f /\ 2 <= dimindex(:N) /\
        x IN ring_lines f /\ y IN ring_lines f /\
        x' IN ring_lines f /\ y' IN ring_lines f /\
        ~(x = y) /\ ~(x' = y')
        ==> ?g. g IN group_carrier(special_linear_group f) /\
                IMAGE (ring_matrix_vector_mul f g) x = x' /\
                IMAGE (ring_matrix_vector_mul f g) y = y'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `x:A^N->bool`; `y:A^N->bool`]
         SPECIAL_LINEAR_GROUP_LINES_STANDARD_PAIR) THEN
  MP_TAC(ISPECL [`f:A ring`; `x':A^N->bool`; `y':A^N->bool`]
         SPECIAL_LINEAR_GROUP_LINES_STANDARD_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':A^N^N` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A^N^N` STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (is_var o rand o concl))) THEN
  MP_TAC(ISPEC `f:A ring` GROUP_ACTION_SPECIAL_LINEAR_GROUP_LINES) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_vector_line f (ring_vector_basis f 1:A^N) IN ring_lines f /\
    ring_vector_line f (ring_vector_basis f 2:A^N) IN ring_lines f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_VECTOR_LINE_BASIS_IN_LINES; LE_REFL; ARITH;
                 DIMINDEX_GE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h z. h IN group_carrier(special_linear_group f) /\ z IN ring_lines f
          ==> IMAGE (ring_matrix_vector_mul f
                      (group_inv (special_linear_group f) h))
                    (IMAGE (ring_matrix_vector_mul f h) z) = (z:A^N->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`special_linear_group f:(A^N^N)group`;
                   `ring_lines f:(A^N->bool)->bool`;
                   `\m. IMAGE (ring_matrix_vector_mul f (m:A^N^N))`;
                   `h:A^N^N`; `z:A^N->bool`] GROUP_ACTION_LINV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h k z. h IN group_carrier(special_linear_group f) /\
            k IN group_carrier(special_linear_group f) /\ z IN ring_lines f
            ==> IMAGE (ring_matrix_vector_mul f
                        (group_mul (special_linear_group f) h k)) z =
                IMAGE (ring_matrix_vector_mul f h)
                      (IMAGE (ring_matrix_vector_mul f k) (z:A^N->bool))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`special_linear_group f:(A^N^N)group`;
                   `ring_lines f:(A^N->bool)->bool`;
                   `\m. IMAGE (ring_matrix_vector_mul f (m:A^N^N))`;
                   `h:A^N^N`; `k:A^N^N`; `z:A^N->bool`] GROUP_ACTION_MUL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `group_mul (special_linear_group f) g'
              (group_inv (special_linear_group f) g):A^N^N` THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* Transvections are commutators: for distinct i, j, k the commutator of     *)
(* T_ik(-c) and T_kj(-1) is T_ij(c), so SL_N(F) is perfect when N >= 3.      *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_GROUP_DIAGONAL_2 = prove
 (`!f a:A.
        field f /\ 2 <= dimindex(:N) /\ a IN ring_carrier f /\ ~(a = ring_0 f)
        ==> (lambda i j. if i = j then
                           (if i = 1 then a else if i = 2 then ring_inv f a
                            else ring_1 f)
                         else ring_0 f):A^N^N
            IN group_carrier(special_linear_group f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit f (a:A) /\ ring_inv f a IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_UNIT; RING_INV]; ALL_TAC] THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_matrix] THEN SIMP_TAC[LAMBDA_BETA] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_DET_UPPER o
    lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ring_matrix_upper] THEN
    SIMP_TAC[LAMBDA_BETA; ARITH_RULE `j < i ==> ~(i:num = j)`];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_product f (1..dimindex(:N))
     (\i. if i = 1 then a else if i = 2 then ring_inv f a else ring_1 f):A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN SIMP_TAC[IN_NUMSEG; LAMBDA_BETA];
    ASM_SIMP_TAC[RING_PRODUCT_NUMSEG_TWO; RING_MUL_RINV]]);;

let SPECIAL_LINEAR_GROUP_DIAGONAL_2_INV = prove
 (`!f a:A.
        field f /\ 2 <= dimindex(:N) /\ a IN ring_carrier f /\ ~(a = ring_0 f)
        ==> group_inv (special_linear_group f)
             ((lambda i j. if i = j then
                             (if i = 1 then a else if i = 2 then ring_inv f a
                              else ring_1 f)
                           else ring_0 f):A^N^N) =
            (lambda i j. if i = j then
                           (if i = 1 then ring_inv f a else if i = 2 then a
                            else ring_1 f)
                         else ring_0 f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit f (a:A) /\ ring_inv f a IN ring_carrier f /\
    ring_mul f a (ring_inv f a) = ring_1 f /\
    ring_mul f (ring_inv f a) a = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_INV; RING_MUL_RINV; RING_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(lambda i j. if i = j then
                   (if i = 1 then ring_inv f a else if i = 2 then a
                    else ring_1 f)
                 else ring_0 f):A^N^N
    IN group_carrier(special_linear_group f)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `ring_inv f a:A`]
      SPECIAL_LINEAR_GROUP_DIAGONAL_2) THEN
    ASM_SIMP_TAC[RING_INV_INV] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[RING_MUL_RZERO; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(lambda i j. if i = j then
                   (if i = 1 then a else if i = 2 then ring_inv f a
                    else ring_1 f)
                 else ring_0 f):A^N^N
    IN group_carrier(special_linear_group f)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_DIAGONAL_2]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`special_linear_group f:(A^N^N)group`;
    `(lambda i j. if i = j then
                   (if i = 1 then a else if i = 2 then ring_inv f a
                    else ring_1 f)
                 else ring_0 f):A^N^N`;
    `(lambda i j. if i = j then
                   (if i = 1 then ring_inv f a else if i = 2 then a
                    else ring_1 f)
                 else ring_0 f):A^N^N`] GROUP_LINV_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; CART_EQ] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix f ((lambda i j. if i = j then
                   (if i = 1 then ring_inv f a else if i = 2 then a
                    else ring_1 f)
                 else ring_0 f):A^N^N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix] THEN SIMP_TAC[LAMBDA_BETA] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `ring_inv f a:A`;
                 `(lambda i j. if i = j then
                   (if i = 1 then ring_inv f a else if i = 2 then a
                    else ring_1 f)
                 else ring_0 f):A^N^N`;
                 `p:num`; `q:num`] (CONJUNCT1 RING_MATRIX_MUL_DIAGONAL_2)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; RING_MATRIX_1_COMPONENT] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LID; RING_1] THEN
  ASM_SMT_TAC[]);;

let RING_MATRIX_COMMUTATOR_DIAGONAL_2 = prove
 (`!f a b:A.
        field f /\ dimindex(:N) = 2 /\ a IN ring_carrier f /\
        ~(a = ring_0 f) /\ b IN ring_carrier f
        ==> ring_matrix_mul f
             ((lambda i j. if i = j then
                             (if i = 1 then ring_inv f a else if i = 2 then a
                              else ring_1 f)
                           else ring_0 f):A^N^N)
             (ring_matrix_mul f
               (ring_matrix_transvection f 1 2 (ring_neg f b))
               (ring_matrix_mul f
                 ((lambda i j. if i = j then
                                 (if i = 1 then a
                                  else if i = 2 then ring_inv f a
                                  else ring_1 f)
                               else ring_0 f):A^N^N)
                 (ring_matrix_transvection f 1 2 b))) =
            ring_matrix_transvection f 1 2
             (ring_mul f (ring_sub f (ring_1 f)
                                     (ring_mul f (ring_inv f a) (ring_inv f a)))
                         b) /\
            ring_matrix_mul f
             ((lambda i j. if i = j then
                             (if i = 1 then ring_inv f a else if i = 2 then a
                              else ring_1 f)
                           else ring_0 f):A^N^N)
             (ring_matrix_mul f
               (ring_matrix_transvection f 2 1 (ring_neg f b))
               (ring_matrix_mul f
                 ((lambda i j. if i = j then
                                 (if i = 1 then a
                                  else if i = 2 then ring_inv f a
                                  else ring_1 f)
                               else ring_0 f):A^N^N)
                 (ring_matrix_transvection f 2 1 b))) =
            ring_matrix_transvection f 2 1
             (ring_mul f (ring_sub f (ring_1 f) (ring_mul f a a)) b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv f (a:A) IN ring_carrier f /\
    ring_mul f a (ring_inv f a) = ring_1 f /\
    ring_mul f (ring_inv f a) a = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_INV; RING_MUL_RINV; RING_MUL_LINV];
    ALL_TAC] THEN
  REWRITE_TAC[CART_EQ] THEN ASM_REWRITE_TAC[FORALL_1_2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_DIAGONAL_2; RING_MATRIX_MUL;
               RING_MATRIX_MUL_TRANSVECTION; RING_MATRIX_TRANSVECTION;
               RING_NEG; RING_MUL; RING_SUB; RING_1; ARITH] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_COMPONENT; ARITH] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO; RING_ADD_LZERO;
               RING_MUL_LZERO; RING_MUL_LID; RING_0; RING_1; RING_NEG;
               RING_INV; RING_MUL; RING_SUB] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let SPECIAL_LINEAR_GROUP_PERFECT = prove
 (`!f:A ring.
        field f /\
        (3 <= dimindex(:N) \/
         dimindex(:N) = 2 /\
         ?a. a IN ring_carrier f /\ ~(a = ring_0 f) /\
             ~(ring_mul f a a = ring_1 f))
        ==> group_carrier
             (subgroup_generated (special_linear_group f)
               {group_mul (special_linear_group f)
                  (group_inv (special_linear_group f) x)
                  (group_mul (special_linear_group f)
                     (group_inv (special_linear_group f) y)
                     (group_mul (special_linear_group f) x y)) |
                x,y | x IN group_carrier(special_linear_group f) /\
                      y IN group_carrier(special_linear_group f)}) =
            group_carrier(special_linear_group f:(A^N^N)group)`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dim")) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV
   [GSYM(MATCH_MP FIELD_SPECIAL_LINEAR_GENERATED_BY_TRANSVECTIONS th)]) THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
  REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `c:A`] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN SIMP_TAC[GROUP_MUL; GROUP_INV];
    REWRITE_TAC[IN_ELIM_THM]] THEN
  REMOVE_THEN "dim" DISJ_CASES_TAC THENL
   [SUBGOAL_THEN
     `?k. 1 <= k /\ k <= dimindex(:N) /\ ~(i = k) /\ ~(j = k) /\
          ~(k = i) /\ ~(k = j)`
    STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `~(i = 1) /\ ~(j = 1)` THENL
       [EXISTS_TAC `1` THEN ASM_MESON_TAC[LE_REFL; DIMINDEX_GE_1]; ALL_TAC] THEN
      ASM_CASES_TAC `~(i = 2) /\ ~(j = 2)` THENL
       [EXISTS_TAC `2` THEN ASM_ARITH_TAC; ALL_TAC] THEN
      EXISTS_TAC `3` THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_matrix_transvection f i k (ring_neg f c):A^N^N`;
      `ring_matrix_transvection f k j (ring_neg f (ring_1 f)):A^N^N`] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_TRANSVECTION; RING_NEG; RING_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INV_TRANSVECTION; RING_NEG; RING_1;
                 RING_NEG_NEG] THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_COMMUTATOR];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_inv f (a:A) IN ring_carrier f /\
    ring_mul f a (ring_inv f a) = ring_1 f /\
    ring_mul f (ring_inv f a) a = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_INV; RING_MUL_RINV; RING_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= dimindex(:N)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit f (ring_sub f (ring_1 f)
                  (ring_mul f (ring_inv f (a:A)) (ring_inv f a))) /\
    ring_unit f (ring_sub f (ring_1 f) (ring_mul f a a))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_1; RING_MUL; RING_INV] THEN
    CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_mul f a a:A = ring_1 f)` THEN
    REWRITE_TAC[] THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`] SPECIAL_LINEAR_GROUP_DIAGONAL_2) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`] SPECIAL_LINEAR_GROUP_DIAGONAL_2_INV) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`] RING_MATRIX_COMMUTATOR_DIAGONAL_2) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `d1 = (lambda i j. if i = j then
                        (if i = 1 then a else if i = 2 then ring_inv f a
                         else ring_1 f)
                      else ring_0 f):A^N^N` THEN
  ABBREV_TAC
   `d2 = (lambda i j. if i = j then
                        (if i = 1 then ring_inv f a else if i = 2 then a
                         else ring_1 f)
                      else ring_0 f):A^N^N` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `i = 1 /\ j = 2 \/ i = 2 /\ j = 1` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [SUBGOAL_THEN
     `?b:A. b IN ring_carrier f /\
            ring_mul f (ring_sub f (ring_1 f)
                         (ring_mul f (ring_inv f a) (ring_inv f a))) b = c`
    (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC
       `ring_mul f (ring_inv f (ring_sub f (ring_1 f)
                     (ring_mul f (ring_inv f a) (ring_inv f a)))) (c:A)` THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; RING_UNIT_IN_CARRIER;
                   RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_LID];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`d1:A^N^N`; `ring_matrix_transvection f 1 2 (b:A):A^N^N`];
    SUBGOAL_THEN
     `?b:A. b IN ring_carrier f /\
            ring_mul f (ring_sub f (ring_1 f) (ring_mul f a a)) b = c`
    (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC
       `ring_mul f (ring_inv f (ring_sub f (ring_1 f) (ring_mul f a a)))
                   (c:A)` THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; RING_UNIT_IN_CARRIER;
                   RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_LID];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`d1:A^N^N`; `ring_matrix_transvection f 2 1 (b:A):A^N^N`]] THEN
  ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_TRANSVECTION;
               SPECIAL_LINEAR_GROUP_INV_TRANSVECTION; ARITH] THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The transvections with direction e_1: the matrices of SL_N fixing e_1     *)
(* and acting as the identity modulo the line of e_1, i.e. I + e_1 w^T with  *)
(* w_1 = 0. They form an abelian subgroup of the stabilizer of the line of   *)
(* e_1, normal in that stabilizer.                                           *)
(* ------------------------------------------------------------------------- *)

let e1_transvection_group = new_definition
 `(e1_transvection_group (r:A ring)):(A^N^N)->bool =
        {m | m IN group_carrier(special_linear_group r) /\
             ring_matrix_vector_mul r m (ring_vector_basis r 1) =
             ring_vector_basis r 1 /\
             !v. ring_vector r v
                 ==> !i. 2 <= i /\ i <= dimindex(:N)
                         ==> (ring_matrix_vector_mul r m v)$i = v$i}`;;

let IN_E1_TRANSVECTION_GROUP_ENTRIES = prove
 (`!r (m:A^N^N).
        m IN e1_transvection_group r <=>
        m IN group_carrier(special_linear_group r) /\
        m$1$1 = ring_1 r /\
        !i j. 2 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
              ==> m$i$j = if i = j then ring_1 r else ring_0 r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[e1_transvection_group; IN_ELIM_THM] THEN
  ASM_CASES_TAC `(m:A^N^N) IN group_carrier(special_linear_group r)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_matrix r (m:A^N^N)` ASSUME_TAC THENL
   [UNDISCH_TAC `(m:A^N^N) IN group_carrier(special_linear_group r)` THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS_COLUMN; LE_REFL; DIMINDEX_GE_1] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_vector_basis] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "row")) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
      REWRITE_TAC[LE_REFL; DIMINDEX_GE_1];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "row" (MP_TAC o SPEC `ring_vector_basis r j:A^N`) THEN
    REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS; ring_vector_basis; LAMBDA_BETA;
                 ARITH_RULE `2 <= i ==> 1 <= i`];
    STRIP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_CASES_TAC `i = 1` THENL
       [ASM_REWRITE_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    X_GEN_TAC `v:A^N` THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT;
                 ARITH_RULE `2 <= i ==> 1 <= i`] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (1..dimindex(:N))
        (\l. if l = i then (v:A^N)$i else ring_0 r)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
      ASM_SIMP_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
      ASM_CASES_TAC `i:num = l` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO] THEN ASM_MESON_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG;
                   ARITH_RULE `2 <= i ==> 1 <= i`]]]);;

let E1_TRANSVECTION_GROUP_SUBGROUP = prove
 (`!r:A ring.
        e1_transvection_group r subgroup_of
        special_linear_group r:(A^N^N)group`,
  GEN_TAC THEN REWRITE_TAC[SUBGROUP_OF_SPECIAL_LINEAR_GROUP] THEN
  REWRITE_TAC[e1_transvection_group; IN_ELIM_THM] THEN
  SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_1; RING_MATRIX_DET_1; RING_MATRIX_VECTOR_MUL_1;
           RING_VECTOR_RING_VECTOR_BASIS] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_INV; RING_MATRIX_MUL; RING_MATRIX_DET_INV;
               RING_MATRIX_DET_MUL; RING_UNIT_1; RING_INV_1; RING_MUL_LID;
               RING_1] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_INV;
               RING_VECTOR_RING_VECTOR_BASIS;
               RING_VECTOR_MATRIX_VECTOR_MUL] THEN
  REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_INV;
                 RING_VECTOR_RING_VECTOR_BASIS; RING_MATRIX_MUL_LINV;
                 RING_UNIT_1; RING_MATRIX_VECTOR_MUL_1];
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_matrix_vector_mul r (ring_matrix_inv r (x:A^N^N)) (v:A^N)`) THEN
    ASM_SIMP_TAC[RING_VECTOR_MATRIX_VECTOR_MUL] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_INV;
                 RING_MATRIX_MUL_RINV; RING_UNIT_1;
                 RING_MATRIX_VECTOR_MUL_1] THEN
    MESON_TAC[]]);;

let E1_TRANSVECTION_GROUP_STABILIZER = prove
 (`!r:A ring.
        e1_transvection_group r SUBSET
        group_stabilizer (special_linear_group r:(A^N^N)group)
          (\m. IMAGE (ring_matrix_vector_mul r m))
          (ring_vector_line r (ring_vector_basis r 1))`,
  GEN_TAC THEN
  REWRITE_TAC[SUBSET; e1_transvection_group; group_stabilizer; IN_ELIM_THM] THEN
  X_GEN_TAC `m:A^N^N` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_matrix r (m:A^N^N)` ASSUME_TAC THENL
   [UNDISCH_TAC `(m:A^N^N) IN group_carrier(special_linear_group r)` THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM];
    ASM_SIMP_TAC[RING_VECTOR_LINE_IMAGE; RING_VECTOR_RING_VECTOR_BASIS]]);;

let E1_TRANSVECTION_GROUP_MUL_COMPONENT = prove
 (`!r x y:A^N^N p q.
        x IN e1_transvection_group r /\ y IN e1_transvection_group r /\
        1 <= p /\ p <= dimindex(:N) /\ 1 <= q /\ q <= dimindex(:N)
        ==> (ring_matrix_mul r x y)$p$q =
            if p = 1 then
              (if q = 1 then ring_1 r else ring_add r (y$1$q) (x$1$q))
            else if p = q then ring_1 r else ring_0 r`,
  REWRITE_TAC[IN_E1_TRANSVECTION_GROUP_ENTRIES; SPECIAL_LINEAR_GROUP;
              IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT] THEN
  ASM_CASES_TAC `p = 1` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_CASES_TAC `q = 1` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      TRANS_TAC EQ_TRANS
       `ring_sum r (1..dimindex(:N))
          (\l. if l = 1 then ring_1 r else ring_0 r):A`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
        REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
        ASM_CASES_TAC `l = 1` THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_1];
          SUBGOAL_THEN `2 <= l /\ ~(l = 1)` STRIP_ASSUME_TAC THENL
           [MAP_EVERY UNDISCH_TAC [`1 <= l`; `~(l = 1)`] THEN ARITH_TAC;
            ASM_SIMP_TAC[RING_MUL_RZERO; LE_REFL; DIMINDEX_GE_1]]];
        ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_REFL; DIMINDEX_GE_1;
                     RING_1]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (1..dimindex(:N))
        (\l. ring_add r (if l = 1 then (y:A^N^N)$1$q else ring_0 r)
                        (if l = q then (x:A^N^N)$1$q else ring_0 r))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
      ASM_CASES_TAC `l = 1` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        SUBGOAL_THEN `~(1 = q)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MUL_LID; RING_ADD_RZERO; LE_REFL; DIMINDEX_GE_1];
        ALL_TAC] THEN
      SUBGOAL_THEN `2 <= l` ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`1 <= l`; `~(l = 1)`] THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN ASM_CASES_TAC `l:num = q` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        ASM_SIMP_TAC[RING_MUL_RID; RING_ADD_LZERO; LE_REFL; DIMINDEX_GE_1];
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_0; LE_REFL;
                     DIMINDEX_GE_1]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      REPEAT COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_0; LE_REFL; DIMINDEX_GE_1];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_REFL; DIMINDEX_GE_1];
    SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`1 <= p`; `~(p = 1)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (1..dimindex(:N))
        (\l. if l = p then (y:A^N^N)$p$q else ring_0 r)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
      ASM_CASES_TAC `l:num = p` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[RING_MUL_LID] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_1; RING_0];
        SUBGOAL_THEN `~(p:num = l)` ASSUME_TAC THENL
         [ASM_MESON_TAC[]; ASM_SIMP_TAC[RING_MUL_LZERO]]];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG]]]);;

let E1_TRANSVECTION_GROUP_ABELIAN = prove
 (`!r u w:A^N^N.
        u IN e1_transvection_group r /\ w IN e1_transvection_group r
        ==> ring_matrix_mul r u w = ring_matrix_mul r w u`,
  REPEAT STRIP_TAC THEN SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[E1_TRANSVECTION_GROUP_MUL_COMPONENT] THEN
  REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN
  MATCH_MP_TAC RING_ADD_SYM THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_E1_TRANSVECTION_GROUP_ENTRIES;
                              SPECIAL_LINEAR_GROUP; IN_ELIM_THM;
                              ring_matrix]) THEN
  ASM_SIMP_TAC[LE_REFL; DIMINDEX_GE_1]);;
let RING_VECTOR_LINE_STABILIZER = prove
 (`!r (g:A^N^N) v.
        ring_matrix r g /\ ring_unit r (ring_matrix_det r g) /\
        ring_vector r v /\
        IMAGE (ring_matrix_vector_mul r g) (ring_vector_line r v) =
        ring_vector_line r v
        ==> (?a. a IN ring_carrier r /\
                 ring_matrix_vector_mul r g v = lambda i. ring_mul r a (v$i)) /\
            (?b. b IN ring_carrier r /\
                 ring_matrix_vector_mul r (ring_matrix_inv r g) v =
                 lambda i. ring_mul r b (v$i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM IN_RING_VECTOR_LINE] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[RING_VECTOR_LINE_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:A^N) IN IMAGE (ring_matrix_vector_mul r g) (ring_vector_line r v)`
  MP_TAC THENL [ASM_SIMP_TAC[RING_VECTOR_LINE_SELF]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A^N` (CONJUNCTS_THEN2
    (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_vector r (w:A^N)` ASSUME_TAC THENL
   [UNDISCH_TAC `(w:A^N) IN ring_vector_line r v` THEN
    REWRITE_TAC[IN_RING_VECTOR_LINE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ring_vector] THEN SIMP_TAC[LAMBDA_BETA] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN ASM_SIMP_TAC[RING_MUL];
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_INV;
                 RING_MATRIX_MUL_LINV; RING_MATRIX_VECTOR_MUL_1]]);;

let E1_TRANSVECTION_GROUP_NORMAL = prove
 (`!r g u:A^N^N.
        g IN group_stabilizer (special_linear_group r)
               (\m. IMAGE (ring_matrix_vector_mul r m))
               (ring_vector_line r (ring_vector_basis r 1)) /\
        u IN e1_transvection_group r
        ==> group_conjugation (special_linear_group r) g u IN
            e1_transvection_group r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[e1_transvection_group; group_stabilizer; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_CONJUGATION] THEN
  REWRITE_TAC[group_conjugation; SPECIAL_LINEAR_GROUP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SPECIAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
  MP_TAC(ISPECL [`r:A ring`; `g:A^N^N`; `ring_vector_basis r 1:A^N`]
         RING_VECTOR_LINE_STABILIZER) THEN
  ASM_REWRITE_TAC[RING_UNIT_1; RING_VECTOR_RING_VECTOR_BASIS] THEN
  DISCH_THEN(LABEL_TAC "line") THEN
  SUBGOAL_THEN
   `ring_matrix r (ring_matrix_inv r g:A^N^N) /\
    ring_matrix_mul r g (ring_matrix_inv r g) = ring_matrix_1 r`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_INV; RING_MATRIX_MUL_RINV; RING_UNIT_1];
    ALL_TAC] THEN
  ABBREV_TAC `h = ring_matrix_inv r (g:A^N^N)` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v:A^N. ring_vector r v
            ==> ring_matrix_vector_mul r (g:A^N^N)
                 (ring_matrix_vector_mul r (h:A^N^N) v) = v`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC;
                 RING_MATRIX_VECTOR_MUL_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_vector_mul r (u:A^N^N)
     (ring_matrix_vector_mul r (h:A^N^N) (ring_vector_basis r 1)) =
    ring_matrix_vector_mul r h (ring_vector_basis r 1:A^N)`
  ASSUME_TAC THENL
   [USE_THEN "line" (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_LMUL; RING_VECTOR_RING_VECTOR_BASIS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A^N. ring_vector r x
            ==> !i. 2 <= i /\ i <= dimindex(:N)
                    ==> (ring_matrix_vector_mul r (g:A^N^N)
                          (ring_matrix_vector_mul r (u:A^N^N) x))$i =
                        (ring_matrix_vector_mul r g x)$i`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A^N` THEN DISCH_TAC THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    USE_THEN "line" (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `ring_sub r ((ring_matrix_vector_mul r (u:A^N^N) x)$1) ((x:A^N)$1) IN
      ring_carrier r`
    MP_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN
      MP_TAC(ISPECL [`r:A ring`; `u:A^N^N`; `x:A^N`]
        RING_VECTOR_MATRIX_VECTOR_MUL) THEN
      UNDISCH_TAC `ring_vector r (x:A^N)` THEN
      REWRITE_TAC[ring_vector] THEN
      MESON_TAC[LE_REFL; DIMINDEX_GE_1];
      ALL_TAC] THEN
    ABBREV_TAC
     `d = ring_sub r ((ring_matrix_vector_mul r (u:A^N^N) x)$1)
                    ((x:A^N)$1)` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_vector_mul r (g:A^N^N)
       ((lambda j. ring_sub r ((ring_matrix_vector_mul r (u:A^N^N) x)$j)
                              ((x:A^N)$j)):A^N) =
      ring_matrix_vector_mul r g
       ((lambda j. ring_mul r d ((ring_vector_basis r 1:A^N)$j)):A^N)`
    MP_TAC THENL
     [AP_TERM_TAC THEN SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_vector_basis] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      ASM_CASES_TAC `j = 1` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[RING_MUL_RID];
        ALL_TAC] THEN
      SUBGOAL_THEN `2 <= j` ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`1 <= j`; `~(j = 1)`] THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(x:A^N)$j IN ring_carrier r` ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_vector]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_RZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SUB; RING_MATRIX_VECTOR_MUL_LMUL;
                 RING_VECTOR_MATRIX_VECTOR_MUL;
                 RING_VECTOR_RING_VECTOR_BASIS] THEN
    REWRITE_TAC[CART_EQ] THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
    ASM_SIMP_TAC[LAMBDA_BETA; ARITH_RULE `2 <= i ==> 1 <= i`;
                 ARITH_RULE `2 <= i ==> ~(i = 1)`; ring_vector_basis;
                 RING_MUL_RZERO; RING_0] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC RING_SUB_EQ_0 THEN
    MP_TAC(ISPECL [`r:A ring`; `g:A^N^N`]
      RING_VECTOR_MATRIX_VECTOR_MUL) THEN
    REWRITE_TAC[ring_vector] THEN
    ASM_SMT_TAC[ARITH_RULE `2 <= i ==> 1 <= i`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_MUL;
               RING_VECTOR_MATRIX_VECTOR_MUL;
               RING_VECTOR_RING_VECTOR_BASIS]);;

(* ------------------------------------------------------------------------- *)
(* The conjugates of the transvections with direction e_1 generate SL_N(F).  *)
(* The Weyl element T_ij(1) T_ji(-1) T_ij(1) conjugates T_ij(c) to T_ji(-c), *)
(* and the remaining transvections T_ij(c) with i, j >= 2 are commutators    *)
(* of the T_i1 and T_1j.                                                     *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_GROUP_GENERATED_E1_CONJUGATES = prove
 (`!f:A ring.
        field f
        ==> group_carrier
             (subgroup_generated (special_linear_group f)
               (UNIONS {IMAGE (group_conjugation (special_linear_group f) g)
                              (e1_transvection_group f) |
                        g | g IN group_carrier(special_linear_group f)})) =
            group_carrier(special_linear_group f:(A^N^N)group)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `h = group_carrier
         (subgroup_generated (special_linear_group f)
           (UNIONS {IMAGE (group_conjugation (special_linear_group f) g)
                          (e1_transvection_group f:A^N^N->bool) |
                    g | g IN group_carrier(special_linear_group f)}))` THEN
  SUBGOAL_THEN `h subgroup_of (special_linear_group f:(A^N^N)group)`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g u. g IN group_carrier(special_linear_group f) /\
          u IN e1_transvection_group f
          ==> group_conjugation (special_linear_group f) g u IN
              (h:A^N^N->bool)`
  (LABEL_TAC "conj") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "h" THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN CONJ_TAC THENL
     [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_CONJUGATION THEN
      ASM_MESON_TAC[E1_TRANSVECTION_GROUP_SUBGROUP; subgroup_of; SUBSET];
      REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC] THEN
      EXISTS_TAC `g:A^N^N` THEN ASM_SIMP_TAC[FUN_IN_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j c. 2 <= j /\ j <= dimindex(:N) /\ c IN ring_carrier f
          ==> ring_matrix_transvection f 1 j c:A^N^N IN
              e1_transvection_group f`
  (LABEL_TAC "t1k") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[IN_E1_TRANSVECTION_GROUP_ENTRIES] THEN
    SUBGOAL_THEN `~(1 = j)` ASSUME_TAC THENL
     [UNDISCH_TAC `2 <= j` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_TRANSVECTION;
                 RING_MATRIX_TRANSVECTION_COMPONENT; LE_REFL;
                 DIMINDEX_GE_1] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `q:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `1 <= p /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `2 <= p` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j c. 2 <= j /\ j <= dimindex(:N) /\ c IN ring_carrier f
          ==> ring_matrix_transvection f 1 j c:A^N^N IN h`
  (LABEL_TAC "t1j") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`special_linear_group f:(A^N^N)group`;
                   `ring_matrix_transvection f 1 j c:A^N^N`]
           GROUP_CONJUGATION_BY_ID) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC IN_SPECIAL_LINEAR_GROUP_TRANSVECTION THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `2 <= j` THEN ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "conj" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i c. 2 <= i /\ i <= dimindex(:N) /\ c IN ring_carrier f
          ==> ring_matrix_transvection f i 1 c:A^N^N IN h`
  (LABEL_TAC "ti1") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `1 <= i /\ ~(1 = i)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `2 <= i` THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `1`; `i:num`; `ring_neg f c:A`]
      SPECIAL_LINEAR_GROUP_TRANSVECTION_CONJUGATE) THEN
    ASM_SIMP_TAC[RING_NEG; RING_NEG_NEG; LE_REFL; DIMINDEX_GE_1] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A^N^N` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    USE_THEN "conj" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A^N^N. x IN h /\ y IN h ==> ring_matrix_mul f x y IN h`
  (LABEL_TAC "mul") THENL
   [UNDISCH_TAC `h subgroup_of (special_linear_group f:(A^N^N)group)` THEN
    REWRITE_TAC[subgroup_of; SPECIAL_LINEAR_GROUP] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j c. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N) /\
            ~(i = j) /\ c IN ring_carrier f
            ==> ring_matrix_transvection f i j c:A^N^N IN h`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `i = 1` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN USE_THEN "t1j" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`1 <= j`; `~(1 = j)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `j = 1` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN USE_THEN "ti1" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`1 <= i`; `~(i = 1)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `2 <= i /\ 2 <= j` STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`1 <= i`; `1 <= j`; `~(i = 1)`; `~(j = 1)`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `i:num`; `j:num`; `1`; `c:A`]
      RING_MATRIX_TRANSVECTION_COMMUTATOR) THEN
    ASM_REWRITE_TAC[LE_REFL; DIMINDEX_GE_1] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REPEAT(USE_THEN "mul" MATCH_MP_TAC THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[RING_NEG; RING_1];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV
   [SYM(MATCH_MP FIELD_SPECIAL_LINEAR_GENERATED_BY_TRANSVECTIONS th)]) THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Simplicity of PSL_N(F) for N >= 3, or for N = 2 when F has more than 3    *)
(* elements: Iwasawa's criterion for the action of SL_N(F) on the lines.     *)
(* ------------------------------------------------------------------------- *)

let PROJECTIVE_SPECIAL_LINEAR_GROUP_SIMPLE = prove
 (`!f:A ring.
        field f /\
        (3 <= dimindex(:N) \/
         dimindex(:N) = 2 /\
         (INFINITE(ring_carrier f) \/ 3 < CARD(ring_carrier f)))
        ==> !h. h normal_subgroup_of
                  (projective_special_linear_group f:((A^N^N)->bool)group)
                ==> h = {group_id(projective_special_linear_group f)} \/
                    h = group_carrier(projective_special_linear_group f)`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `2 <= dimindex(:N)` ASSUME_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_THEN MP_TAC o check (is_disj o concl)) THENL
     [ARITH_TAC; SIMP_TAC[LE_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`special_linear_group f:(A^N^N)group`;
    `ring_lines f:(A^N->bool)->bool`;
    `\m:A^N^N. IMAGE (ring_matrix_vector_mul f m)`;
    `ring_vector_line f (ring_vector_basis f 1:A^N)`;
    `e1_transvection_group f:A^N^N->bool`] IWASAWA_SIMPLE) THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP SPECIAL_LINEAR_GROUP_LINES_KERNEL th]) THEN
  REWRITE_TAC[GSYM projective_special_linear_group] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GROUP_ACTION_SPECIAL_LINEAR_GROUP_LINES;
              E1_TRANSVECTION_GROUP_SUBGROUP;
              E1_TRANSVECTION_GROUP_STABILIZER;
              E1_TRANSVECTION_GROUP_NORMAL] THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_LINES_2_TRANSITIVE;
               RING_VECTOR_LINE_BASIS_IN_LINES; LE_REFL; DIMINDEX_GE_1;
               SPECIAL_LINEAR_GROUP_GENERATED_E1_CONJUGATES] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SPECIAL_LINEAR_GROUP; E1_TRANSVECTION_GROUP_ABELIAN];
    MATCH_MP_TAC SPECIAL_LINEAR_GROUP_PERFECT THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
      check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[ARITH] THEN MATCH_MP_TAC FIELD_NONZERO_NONINVOLUTION THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The order of PSL_N(F_q): the scalar matrices in SL_N(F_q) correspond to   *)
(* the N-th roots of unity in the cyclic group F_q^*, and there are exactly  *)
(* gcd(N,q-1) of those.                                                      *)
(* ------------------------------------------------------------------------- *)

let CARD_SCALAR_NORMAL_SUBGROUP_SPECIAL_LINEAR_GROUP = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> CARD {ring_matrix_scalar f c:A^N^N | c |
                  c IN ring_carrier f /\
                  ring_pow f c (dimindex(:N)) = ring_1 f} =
            gcd(dimindex(:N),CARD(ring_carrier f) - 1)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SIMPLE_IMAGE_GEN] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\m:A^N^N. m$1$1`) THEN
    SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; LE_REFL; DIMINDEX_GE_1];
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC FINITE_FIELD_CARD_ROOTS_OF_UNITY THEN
    ASM_REWRITE_TAC[DIMINDEX_GE_1]]);;

let CARD_PROJECTIVE_SPECIAL_LINEAR_GROUP_MUL = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> CARD(group_carrier(projective_special_linear_group f:
                                ((A^N^N)->bool)group)) *
            gcd(dimindex(:N),CARD(ring_carrier f) - 1) =
            CARD(group_carrier(special_linear_group f:(A^N^N)group))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM CARD_SCALAR_NORMAL_SUBGROUP_SPECIAL_LINEAR_GROUP] THEN
  REWRITE_TAC[projective_special_linear_group] THEN
  SIMP_TAC[QUOTIENT_GROUP; SCALAR_NORMAL_SUBGROUP_SPECIAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC LAGRANGE_THEOREM_RIGHT THEN
  SIMP_TAC[SCALAR_NORMAL_SUBGROUP_SPECIAL_LINEAR_GROUP;
           NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
  MP_TAC(ISPEC `f:A ring` HAS_SIZE_SPECIAL_LINEAR_GROUP) THEN
  ASM_SIMP_TAC[HAS_SIZE]);;

let CARD_PROJECTIVE_SPECIAL_LINEAR_GROUP = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> CARD(group_carrier(projective_special_linear_group f:
                                ((A^N^N)->bool)group)) =
            CARD(group_carrier(special_linear_group f:(A^N^N)group)) DIV
            gcd(dimindex(:N),CARD(ring_carrier f) - 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` CARD_PROJECTIVE_SPECIAL_LINEAR_GROUP_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_MULT THEN
  REWRITE_TAC[NUMBER_RULE `gcd(n,m) = 0 <=> n = 0 /\ m = 0`] THEN
  REWRITE_TAC[DIMINDEX_NONZERO]);;

let HAS_SIZE_PROJECTIVE_SPECIAL_LINEAR_GROUP = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> group_carrier(projective_special_linear_group f:
                           ((A^N^N)->bool)group) HAS_SIZE
            (nproduct {i | i < dimindex(:N)}
               (\i. CARD(ring_carrier f) EXP dimindex(:N) -
                    CARD(ring_carrier f) EXP i) DIV
             (CARD(ring_carrier f) - 1)) DIV
            gcd(dimindex(:N),CARD(ring_carrier f) - 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_SIZE] THEN
  ASM_SIMP_TAC[CARD_PROJECTIVE_SPECIAL_LINEAR_GROUP] THEN
  MP_TAC(ISPEC `f:A ring` HAS_SIZE_SPECIAL_LINEAR_GROUP) THEN
  ASM_SIMP_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  REWRITE_TAC[projective_special_linear_group] THEN
  ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP;
               SCALAR_NORMAL_SUBGROUP_SPECIAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* PSL_N(F) is nontrivial for N >= 2 (T_12(1) is not scalar), so under the   *)
(* hypotheses above it is simple in the usual sense.                         *)
(* ------------------------------------------------------------------------- *)

let PROJECTIVE_SPECIAL_LINEAR_GROUP_NONTRIVIAL = prove
 (`!f:A ring.
        field f /\ 2 <= dimindex(:N)
        ==> ~(group_carrier(projective_special_linear_group f:
                              ((A^N^N)->bool)group) =
              {group_id(projective_special_linear_group f)})`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM trivial_group; projective_special_linear_group] THEN
  SIMP_TAC[TRIVIAL_QUOTIENT_GROUP_EQ;
           SCALAR_NORMAL_SUBGROUP_SPECIAL_LINEAR_GROUP] THEN
  REWRITE_TAC[EXTENSION; NOT_FORALL_THM] THEN
  EXISTS_TAC `ring_matrix_transvection f 1 2 (ring_1 f):A^N^N` THEN
  SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_TRANSVECTION; RING_1; ARITH_EQ] THEN
  REWRITE_TAC[IN_ELIM_THM; NOT_EXISTS_THM] THEN X_GEN_TAC `c:A` THEN
  DISCH_THEN(MP_TAC o AP_TERM `\m:A^N^N. m$1$2` o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRANSVECTION_COMPONENT; FIELD_NONTRIVIAL;
               RING_MATRIX_SCALAR_COMPONENT; LE_REFL; DIMINDEX_GE_1;
               ARITH]);;

let PROJECTIVE_SPECIAL_LINEAR_GROUP_SIMPLE_NONTRIVIAL = prove
 (`!f:A ring.
        field f /\
        (3 <= dimindex(:N) \/
         dimindex(:N) = 2 /\
         (INFINITE(ring_carrier f) \/ 3 < CARD(ring_carrier f)))
        ==> ~(group_carrier(projective_special_linear_group f:
                              ((A^N^N)->bool)group) =
              {group_id(projective_special_linear_group f)}) /\
            !h. h normal_subgroup_of
                  (projective_special_linear_group f:((A^N^N)->bool)group)
                ==> h = {group_id(projective_special_linear_group f)} \/
                    h = group_carrier(projective_special_linear_group f)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC PROJECTIVE_SPECIAL_LINEAR_GROUP_SIMPLE THEN
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC PROJECTIVE_SPECIAL_LINEAR_GROUP_NONTRIVIAL THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [ARITH_TAC; SIMP_TAC[LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The bound on |F| is needed: PSL_2(F_2) and PSL_2(F_3), of orders 6 and    *)
(* 12, are not simple, since by Sylow's theorems every group of order 6 or   *)
(* 12 has a normal subgroup of order 3 or 4. (GROUP_ORDER_6_NORMAL_SUBGROUP  *)
(* and GROUP_ORDER_12_NORMAL_SUBGROUP are in grouptheory.ml.)                *)
(* ------------------------------------------------------------------------- *)

let PROJECTIVE_SPECIAL_LINEAR_GROUP_2_MOD_2_NOT_SIMPLE = prove
 (`?h. h normal_subgroup_of
         (projective_special_linear_group (integer_mod_ring 2):
            ((int^2^2)->bool)group) /\
       ~(h = {group_id(projective_special_linear_group (integer_mod_ring 2):
                        ((int^2^2)->bool)group)}) /\
       ~(h = group_carrier(projective_special_linear_group
                             (integer_mod_ring 2):((int^2^2)->bool)group))`,
  MP_TAC(ISPEC `integer_mod_ring 2`
   (INST_TYPE [`:2`,`:N`] HAS_SIZE_PROJECTIVE_SPECIAL_LINEAR_GROUP)) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING; PRIME_2;
              DIMINDEX_2; ARITH_EQ] THEN
  SIMP_TAC[CARD_INTEGER_MOD_RING; ARITH_EQ] THEN
  REWRITE_TAC[NUMSEG_LT] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV NUMSEG_CONV) THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY; ARITH_EQ; GCD_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `projective_special_linear_group (integer_mod_ring 2):
                  ((int^2^2)->bool)group` GROUP_ORDER_6_NORMAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `h:(int^2^2->bool)->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `CARD:((int^2^2->bool)->bool)->num`) THEN
  ASM_REWRITE_TAC[CARD_SING; ARITH_EQ]);;

let PROJECTIVE_SPECIAL_LINEAR_GROUP_2_MOD_3_NOT_SIMPLE = prove
 (`?h. h normal_subgroup_of
         (projective_special_linear_group (integer_mod_ring 3):
            ((int^2^2)->bool)group) /\
       ~(h = {group_id(projective_special_linear_group (integer_mod_ring 3):
                        ((int^2^2)->bool)group)}) /\
       ~(h = group_carrier(projective_special_linear_group
                             (integer_mod_ring 3):((int^2^2)->bool)group))`,
  ASSUME_TAC PRIME_3 THEN
  MP_TAC(ISPEC `integer_mod_ring 3`
   (INST_TYPE [`:2`,`:N`] HAS_SIZE_PROJECTIVE_SPECIAL_LINEAR_GROUP)) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                  DIMINDEX_2; ARITH_EQ] THEN
  SIMP_TAC[CARD_INTEGER_MOD_RING; ARITH_EQ] THEN
  REWRITE_TAC[NUMSEG_LT] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV NUMSEG_CONV) THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY; ARITH_EQ; GCD_REFL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `projective_special_linear_group (integer_mod_ring 3):
                  ((int^2^2)->bool)group` GROUP_ORDER_12_NORMAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `h:(int^2^2->bool)->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `CARD:((int^2^2->bool)->bool)->num`) THEN
  ASM_REWRITE_TAC[CARD_SING; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Small linear groups. The group-theoretic input to the                     *)
(* Langlands-Tunnell step of the 3-5 switch: the image of a mod-3            *)
(* representation, and its projective image, are solvable. Every group of    *)
(* order 4 is abelian and every group of order 6 or 12 is solvable (from the *)
(* normal subgroups of grouptheory.ml). For any ring, GL_N/SL_N is abelian,  *)
(* so GL_N is solvable exactly when SL_N is, SL_N is solvable when PSL_N is  *)
(* (the scalars are central) and then so is PGL_N. Since PSL_2(F_3) has      *)
(* order 12, GL_2(F_3), SL_2(F_3), PGL_2(F_3) and all their subgroups are    *)
(* solvable; likewise GL_2(F_2) and PGL_2(F_2). Over a field F, PGL_N(F)     *)
(* acts faithfully on the lines of F^N; over F_q there are (q^N - 1)/(q - 1) *)
(* lines and |PGL_N(F_q)| = |SL_N(F_q)|. For N = 2 and q = 2 or 3 the orders *)
(* q(q^2 - 1) and (q + 1)! agree, so PGL_2(F_3) is the symmetric group of    *)
(* the 4 points of P^1(F_3), and PGL_2(F_2) that of the 3 points of          *)
(* P^1(F_2). Since symmetric groups of sets of the same finite size are      *)
(* isomorphic, PGL_2(F_3) is isomorphic to S_4 and PGL_2(F_2) to S_3, and    *)
(* the symmetric group of a finite set is solvable exactly when the set has  *)
(* at most 4 elements.                                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Groups of small order: order 4 is abelian (an element of order 4 makes    *)
(* the group cyclic, and otherwise every element is its own inverse), prime  *)
(* order is abelian, and orders 6 and 12 are solvable, since such a group    *)
(* has a normal subgroup of order 3, or of order 3 or 4                      *)
(* (GROUP_ORDER_6_NORMAL_SUBGROUP, GROUP_ORDER_12_NORMAL_SUBGROUP) whose     *)
(* quotient has order 2, 4 or 3.                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_ORDER_4_ABELIAN = prove
 (`!G:A group.
        FINITE(group_carrier G) /\ CARD(group_carrier G) = 4
        ==> abelian_group G`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `?a:A. a IN group_carrier G /\ group_element_order G a = 4`
  THENL
   [MATCH_MP_TAC CYCLIC_IMP_ABELIAN_GROUP THEN
    ASM_SIMP_TAC[CYCLIC_GROUP_ELEMENT_ORDER];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G ==> group_inv G x = x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[GROUP_LINV_EQ] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`; `2`] GROUP_POW_EQ_ID) THEN
    ASM_SIMP_TAC[GROUP_POW_2] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(MESON[]
     `(!d. d divides 4 /\ ~(d = 4) ==> d divides 2) /\
      e divides 4 /\ ~(e = 4) ==> e divides 2`) THEN
    CONJ_TAC THENL
     [GEN_TAC THEN ASM_CASES_TAC `d <= 4` THENL
       [POP_ASSUM MP_TAC THEN SPEC_TAC(`d:num`,`d:num`) THEN
        REWRITE_TAC[ARITH_RULE `d <= 4 <=> d < 5`] THEN
        CONV_TAC EXPAND_CASES_CONV THEN
        CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
        CONV_TAC NUM_REDUCE_CONV;
        DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE o CONJUNCT1) THEN
        ASM_ARITH_TAC];
      ASM_MESON_TAC[GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ABELIAN_GROUP_HOMOMORPHISM_INVERSION] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_ID; GROUP_INV]);;

let GROUP_PRIME_ORDER_ABELIAN = prove
 (`!G:A group p.
        FINITE(group_carrier G) /\ CARD(group_carrier G) = p /\ prime p
        ==> abelian_group G`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CYCLIC_IMP_ABELIAN_GROUP THEN
  MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN ASM_REWRITE_TAC[]);;

let GROUP_ORDER_6_SOLVABLE = prove
 (`!G:A group.
        FINITE(group_carrier G) /\ CARD(group_carrier G) = 6
        ==> solvable_group G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `G:A group` GROUP_ORDER_6_NORMAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SOLVABLE_GROUP_SOLVABLE_QUOTIENT THEN
  EXISTS_TAC `n:A->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(n:A->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(subgroup_generated G (n:A->bool))) /\
    group_carrier(subgroup_generated G n) = n /\
    FINITE(group_carrier(quotient_group G n)) /\
    CARD(group_carrier(quotient_group G n)) * 3 = 6`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `n:A->bool`] LAGRANGE_THEOREM_RIGHT) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC ABELIAN_IMP_SOLVABLE_GROUP THEN
  MATCH_MP_TAC GROUP_PRIME_ORDER_ABELIAN THENL
   [EXISTS_TAC `3` THEN ASM_REWRITE_TAC[PRIME_3];
    EXISTS_TAC `2` THEN ASM_REWRITE_TAC[PRIME_2] THEN ASM_ARITH_TAC]);;

let GROUP_ORDER_12_SOLVABLE = prove
 (`!G:A group.
        FINITE(group_carrier G) /\ CARD(group_carrier G) = 12
        ==> solvable_group G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `G:A group` GROUP_ORDER_12_NORMAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:A->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC SOLVABLE_GROUP_SOLVABLE_QUOTIENT THEN
  EXISTS_TAC `n:A->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(n:A->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(subgroup_generated G (n:A->bool))) /\
    group_carrier(subgroup_generated G n) = n /\
    FINITE(group_carrier(quotient_group G n)) /\
    CARD(group_carrier(quotient_group G n)) * CARD n =
    CARD(group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `n:A->bool`] LAGRANGE_THEOREM_RIGHT) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC ABELIAN_IMP_SOLVABLE_GROUP THEN
  FIRST_ASSUM(DISJ_CASES_THEN (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) o
    check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST
   [MATCH_MP_TAC GROUP_ORDER_4_ABELIAN THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    MATCH_MP_TAC GROUP_PRIME_ORDER_ABELIAN THEN EXISTS_TAC `3` THEN
    ASM_REWRITE_TAC[PRIME_3] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Solvability of linear groups over a ring: GL_N/SL_N is abelian, since     *)
(* commutators have determinant 1; SL_N is an extension of PSL_N by the      *)
(* central scalars; PGL_N is a quotient of GL_N.                             *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_QUOTIENT_GENERAL_LINEAR_GROUP = prove
 (`!r:A ring.
        abelian_group
         (quotient_group (general_linear_group r:(A^N^N)group)
                         (group_carrier(special_linear_group r)))`,
  GEN_TAC THEN MATCH_MP_TAC COMMUTATOR_IMP_ABELIAN_QUOTIENT THEN
  REWRITE_TAC[SPECIAL_LINEAR_NORMAL_SUBGROUP] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A^N^N`; `y:A^N^N`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_INV; RING_MATRIX_DET_MUL;
               RING_MATRIX_DET_INV] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_mul (r:A ring) ia a = ring_1 r /\ ring_mul r ib b = ring_1 r
    ==> ring_mul r ia (ring_mul r ib (ring_mul r a b)) = ring_1 r`)) THEN
  ASM_MESON_TAC[RING_INV; RING_MUL_LINV; ring_unit]);;

let SOLVABLE_GENERAL_LINEAR_GROUP_EQ_SPECIAL = prove
 (`!r:A ring.
        solvable_group(general_linear_group r:(A^N^N)group) <=>
        solvable_group(special_linear_group r:(A^N^N)group)`,
  GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[special_linear_group] THEN
    MATCH_MP_TAC SOLVABLE_GROUP_SUBGROUP THEN
    ASM_REWRITE_TAC[SPECIAL_LINEAR_SUBGROUP];
    MATCH_MP_TAC SOLVABLE_GROUP_SOLVABLE_QUOTIENT THEN
    EXISTS_TAC `group_carrier(special_linear_group r:(A^N^N)group)` THEN
    REWRITE_TAC[SPECIAL_LINEAR_NORMAL_SUBGROUP] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th))) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[SPECIAL_LINEAR_GROUP] THEN
      REWRITE_TAC[special_linear_group];
      MATCH_MP_TAC ABELIAN_IMP_SOLVABLE_GROUP THEN
      REWRITE_TAC[ABELIAN_QUOTIENT_GENERAL_LINEAR_GROUP]]]);;

let SOLVABLE_SPECIAL_LINEAR_GROUP_PROJECTIVE = prove
 (`!r:A ring.
        solvable_group(projective_special_linear_group r:((A^N^N)->bool)group)
        ==> solvable_group(special_linear_group r:(A^N^N)group)`,
  GEN_TAC THEN REWRITE_TAC[projective_special_linear_group] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOLVABLE_GROUP_SOLVABLE_QUOTIENT THEN
  EXISTS_TAC
   `{ring_matrix_scalar r c:A^N^N | c |
     c IN ring_carrier r /\ ring_pow r c (dimindex(:N)) = ring_1 r}` THEN
  ASM_REWRITE_TAC[SCALAR_NORMAL_SUBGROUP_SPECIAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC ABELIAN_IMP_SOLVABLE_GROUP THEN REWRITE_TAC[abelian_group] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; NORMAL_SUBGROUP_IMP_SUBGROUP;
           SCALAR_NORMAL_SUBGROUP_SPECIAL_LINEAR_GROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED; SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR]);;

let SOLVABLE_LINEAR_GROUPS_FROM_PROJECTIVE_SPECIAL = prove
 (`!r:A ring.
        solvable_group(projective_special_linear_group r:((A^N^N)->bool)group)
        ==> solvable_group(special_linear_group r:(A^N^N)group) /\
            solvable_group(general_linear_group r:(A^N^N)group) /\
            solvable_group(projective_general_linear_group r:
                             ((A^N^N)->bool)group)`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOLVABLE_SPECIAL_LINEAR_GROUP_PROJECTIVE THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SOLVABLE_GENERAL_LINEAR_GROUP_EQ_SPECIAL];
    DISCH_TAC THEN REWRITE_TAC[projective_general_linear_group] THEN
    MATCH_MP_TAC SOLVABLE_GROUP_QUOTIENT THEN
    ASM_REWRITE_TAC[SCALAR_NORMAL_SUBGROUP_GENERAL_LINEAR_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* Any action of a group on a set s gives a homomorphism to the symmetric    *)
(* group of s. For the action of GL_N(F) on the lines of F^N (pslsimple.ml)  *)
(* over a field the kernel is the group of nonzero scalars, so PGL_N(F)      *)
(* embeds in the symmetric group of the lines, by the map induced by the     *)
(* action.                                                                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_SYMMETRIC_GROUP_HOMOMORPHISM = prove
 (`!G s (a:A->X->X).
        group_action G s a
        ==> group_homomorphism (G,symmetric_group s)
              (\g y. if y IN s then a g y else y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; SYMMETRIC_GROUP] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    REWRITE_TAC[PERMUTES_INVERSE_FUNCTION] THEN
    EXISTS_TAC `(a:A->X->X) (group_inv G g)` THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    ASM_SMT_TAC[GROUP_ACTION_LINV; GROUP_ACTION_RINV];
    MAP_EVERY X_GEN_TAC [`g:A`; `h:A`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `y:X` THEN
    ASM_CASES_TAC `(y:X) IN s` THEN ASM_SIMP_TAC[]]);;

let GENERAL_LINEAR_GROUP_LINES_KERNEL = prove
 (`!f:A ring.
        field f
        ==> {g | g IN group_carrier(general_linear_group f) /\
                 !L. L IN ring_lines f
                     ==> IMAGE (ring_matrix_vector_mul f g) L = L} =
            {ring_matrix_scalar f c:A^N^N | c | ring_unit f c}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `c:A` THEN
    STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
      REWRITE_TAC[ring_lines; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `v:A^N` THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_SIMP_TAC[RING_VECTOR_LINE_IMAGE; RING_MATRIX_SCALAR_EQ;
                   RING_MATRIX_VECTOR_MUL_SCALAR] THEN
      MATCH_MP_TAC RING_VECTOR_LINE_UNIT_MUL THEN ASM_REWRITE_TAC[]]] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `g:A^N^N` THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "fix")) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ring_matrix]) THEN
  SUBGOAL_THEN `~(ring_1 f:A = ring_0 f)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:A^N. ring_vector f v /\ ~(v = lambda i. ring_0 f)
            ==> ?c. c IN ring_carrier f /\
                    ring_matrix_vector_mul f (g:A^N^N) v =
                    lambda i. ring_mul f c (v$i)`
  (LABEL_TAC "eig") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IN_RING_VECTOR_LINE] THEN
    USE_THEN "fix" (MP_TAC o SPEC `ring_vector_line f (v:A^N)`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ring_lines; IN_ELIM_THM] THEN EXISTS_TAC `v:A^N` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `v:A^N` THEN ASM_SIMP_TAC[RING_VECTOR_LINE_SELF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i k. 1 <= i /\ i <= dimindex(:N) /\ 1 <= k /\ k <= dimindex(:N) /\
          ~(k = i)
          ==> (g:A^N^N)$k$i = ring_0 f`
  (LABEL_TAC "off") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "eig" (MP_TAC o SPEC `ring_vector_basis f i:A^N`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\x:A^N. x$i`) THEN
      ASM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o AP_TERM `\x:A^N. x$k`))) THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS; LAMBDA_BETA] THEN
    ASM_SIMP_TAC[ring_vector_basis; LAMBDA_BETA; RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= dimindex(:N) ==> (g:A^N^N)$j$j = g$1$1`
  (LABEL_TAC "diag") THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `j = 1` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "eig" (MP_TAC o SPEC
     `(lambda l. if l = 1 \/ l = j then ring_1 f else ring_0 f):A^N`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ring_vector] THEN SIMP_TAC[LAMBDA_BETA] THEN
        REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
        DISCH_THEN(MP_TAC o AP_TERM `\x:A^N. x$1`) THEN
        SIMP_TAC[LAMBDA_BETA; LE_REFL; DIMINDEX_GE_1] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(fun th -> MP_TAC(AP_TERM `\x:A^N. x$1` th) THEN
                         MP_TAC(AP_TERM `\x:A^N. x$j` th)) THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS_ADD; LAMBDA_BETA; LE_REFL;
                 DIMINDEX_GE_1; RING_MUL_RID] THEN
    ASM_SIMP_TAC[LE_REFL; DIMINDEX_GE_1; RING_ADD_LZERO; RING_ADD_RZERO] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c = (g:A^N^N)$1$1` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[LE_REFL; DIMINDEX_GE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `g = ring_matrix_scalar f c:A^N^N` ASSUME_TAC THENL
   [SIMP_TAC[CART_EQ; RING_MATRIX_SCALAR_COMPONENT] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT] THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_SIMP_TAC[];
      USE_THEN "off" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_unit f (ring_matrix_det f (g:A^N^N))` THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; RING_UNIT_POW_EQ; DIMINDEX_NONZERO]);;

let PROJECTIVE_GENERAL_LINEAR_GROUP_LINES_MONOMORPHISM = prove
 (`!f:A ring.
        field f
        ==> ?h. group_monomorphism
                 (projective_general_linear_group f:((A^N^N)->bool)group,
                  symmetric_group(ring_lines f:(A^N->bool)->bool)) h /\
                !m. m IN group_carrier(general_linear_group f)
                    ==> h(right_coset (general_linear_group f)
                           {ring_matrix_scalar f c | c | ring_unit f c} m) =
                        \L. if L IN ring_lines f
                            then IMAGE (ring_matrix_vector_mul f m) L else L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` GROUP_ACTION_GENERAL_LINEAR_GROUP_LINES) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_ACTION_SYMMETRIC_GROUP_HOMOMORPHISM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP FIRST_GROUP_ISOMORPHISM_THEOREM_EXPLICIT) THEN
  SUBGOAL_THEN
   `group_kernel (general_linear_group f:(A^N^N)group,
                  symmetric_group(ring_lines f:(A^N->bool)->bool))
                 (\g y. if y IN ring_lines f
                        then (\m. IMAGE (ring_matrix_vector_mul f m)) g y
                        else y) =
    {ring_matrix_scalar f c | c | ring_unit f c}`
  SUBST1_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o
      MATCH_MP GENERAL_LINEAR_GROUP_LINES_KERNEL) THEN
    REWRITE_TAC[group_kernel; SYMMETRIC_GROUP; EXTENSION; IN_ELIM_THM;
                FUN_EQ_THM; I_THM] THEN
    MESON_TAC[];
    REWRITE_TAC[GSYM projective_general_linear_group]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `h:((A^N^N)->bool)->(A^N->bool)->(A^N->bool)` THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; group_monomorphism;
              GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Over F_q the nonzero scalars have q - 1 elements, so |PGL_N(F_q)| =       *)
(* |GL_N(F_q)|/(q - 1) = |SL_N(F_q)|; each line has q - 1 nonzero vectors,   *)
(* so there are (q^N - 1)/(q - 1) lines, and q + 1 when N = 2. For q <= 3    *)
(* the orders |PGL_2(F_q)| = q(q^2 - 1) and (q + 1)! agree, so the embedding *)
(* of PGL_2(F_q) in the symmetric group of the lines is an isomorphism.      *)
(* ------------------------------------------------------------------------- *)

let CARD_SCALAR_NORMAL_SUBGROUP_GENERAL_LINEAR_GROUP = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> CARD {ring_matrix_scalar f c:A^N^N | c | ring_unit f c} =
            CARD(ring_carrier f) - 1`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SIMPLE_IMAGE_GEN] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\m:A^N^N. m$1$1`) THEN
    SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; LE_REFL; DIMINDEX_GE_1];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SET_RULE `{x:A | x IN s /\ ~(x = a)} = s DELETE a`] THEN
    ASM_SIMP_TAC[CARD_DELETE; RING_0]]);;

let CARD_PROJECTIVE_GENERAL_LINEAR_GROUP = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> CARD(group_carrier(projective_general_linear_group f:
                                ((A^N^N)->bool)group)) =
            CARD(group_carrier(special_linear_group f:(A^N^N)group))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(CARD(ring_carrier(f:A ring)) - 1 = 0)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `f:A ring` FINITE_FIELD_CARD_GE_2) THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(projective_general_linear_group f:
                        ((A^N^N)->bool)group)) *
    CARD {ring_matrix_scalar f c:A^N^N | c | ring_unit f c} =
    CARD(group_carrier(general_linear_group f:(A^N^N)group))`
  MP_TAC THENL
   [REWRITE_TAC[projective_general_linear_group] THEN
    SIMP_TAC[QUOTIENT_GROUP; SCALAR_NORMAL_SUBGROUP_GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC LAGRANGE_THEOREM_RIGHT THEN
    SIMP_TAC[SCALAR_NORMAL_SUBGROUP_GENERAL_LINEAR_GROUP;
             NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
    MP_TAC(ISPEC `f:A ring` HAS_SIZE_GENERAL_LINEAR_GROUP) THEN
    ASM_SIMP_TAC[HAS_SIZE];
    ASM_SIMP_TAC[CARD_SCALAR_NORMAL_SUBGROUP_GENERAL_LINEAR_GROUP;
                 CARD_GENERAL_SPECIAL_LINEAR_GROUP] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM] THEN
    ASM_REWRITE_TAC[EQ_MULT_RCANCEL]]);;

let HAS_SIZE_PROJECTIVE_GENERAL_LINEAR_GROUP = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> group_carrier(projective_general_linear_group f:
                           ((A^N^N)->bool)group) HAS_SIZE
            nproduct {i | i < dimindex(:N)}
              (\i. CARD(ring_carrier f) EXP dimindex(:N) -
                   CARD(ring_carrier f) EXP i) DIV
            (CARD(ring_carrier f) - 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_SIZE] THEN
  ASM_SIMP_TAC[CARD_PROJECTIVE_GENERAL_LINEAR_GROUP] THEN
  MP_TAC(ISPEC `f:A ring` HAS_SIZE_SPECIAL_LINEAR_GROUP) THEN
  MP_TAC(ISPEC `f:A ring` HAS_SIZE_GENERAL_LINEAR_GROUP) THEN
  ASM_SIMP_TAC[HAS_SIZE] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[projective_general_linear_group] THEN
  ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP;
               SCALAR_NORMAL_SUBGROUP_GENERAL_LINEAR_GROUP]);;

let HAS_SIZE_RING_VECTOR_LINE_NONZERO = prove
 (`!f v:A^N.
        field f /\ FINITE(ring_carrier f) /\
        ring_vector f v /\ ~(v = lambda i. ring_0 f)
        ==> {w | ring_vector f w /\ ~(w = lambda i. ring_0 f) /\
                 ring_vector_line f w = ring_vector_line f v}
            HAS_SIZE (CARD(ring_carrier f) - 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `?i. 1 <= i /\ i <= dimindex(:N) /\ ~((v:A^N)$i = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(v:A^N = lambda i. ring_0 f)` THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ring_vector]) THEN
  SUBGOAL_THEN
   `{w | ring_vector f w /\ ~(w = lambda i. ring_0 f) /\
         ring_vector_line f w = ring_vector_line f v} =
    IMAGE (\c. (lambda j. ring_mul f c ((v:A^N)$j)):A^N)
          (ring_carrier f DELETE ring_0 f)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_DELETE] THEN
    X_GEN_TAC `w:A^N` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `(w:A^N) IN ring_vector_line f v` MP_TAC THENL
       [ASM_MESON_TAC[RING_VECTOR_LINE_SELF]; ALL_TAC] THEN
      REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(w:A^N = lambda i. ring_0 f)` THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN ASM_SIMP_TAC[RING_MUL_LZERO];
      DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ring_vector] THEN SIMP_TAC[LAMBDA_BETA] THEN
        ASM_SIMP_TAC[RING_MUL];
        DISCH_THEN(MP_TAC o AP_TERM `\x:A^N. x$i`) THEN
        ASM_SIMP_TAC[LAMBDA_BETA; INTEGRAL_DOMAIN_MUL_EQ_0];
        MATCH_MP_TAC RING_VECTOR_LINE_UNIT_MUL THEN
        ASM_SIMP_TAC[FIELD_UNIT]]];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    ASM_SIMP_TAC[HAS_SIZE; FINITE_DELETE; CARD_DELETE; RING_0] THEN
    REWRITE_TAC[IN_DELETE] THEN MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o AP_TERM `\x:A^N. x$i`) THEN
    ASM_SIMP_TAC[LAMBDA_BETA] THEN
    ASM_MESON_TAC[INTEGRAL_DOMAIN_MUL_RCANCEL]]);;

let CARD_RING_LINES_MUL = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> FINITE(ring_lines f:(A^N->bool)->bool) /\
            CARD(ring_lines f:(A^N->bool)->bool) *
            (CARD(ring_carrier f) - 1) =
            CARD(ring_carrier f) EXP dimindex(:N) - 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `s = {v:A^N | ring_vector f v /\ ~(v = lambda i. ring_0 f)}` THEN
  SUBGOAL_THEN `ring_lines f:(A^N->bool)->bool = IMAGE (ring_vector_line f) s`
  SUBST1_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[ring_lines] THEN
    GEN_REWRITE_TAC LAND_CONV [SIMPLE_IMAGE_GEN] THEN REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:A^N->bool) HAS_SIZE CARD(ring_carrier(f:A ring)) EXP dimindex(:N) - 1`
  MP_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[SET_RULE
     `{v:A^N | P v /\ ~(v = z)} = {v | P v} DELETE z`] THEN
    MP_TAC(ISPEC `f:A ring` HAS_SIZE_RING_VECTOR) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `((lambda i. ring_0 f):A^N) IN {v | ring_vector f v}`
    MP_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; ring_vector] THEN SIMP_TAC[LAMBDA_BETA; RING_0];
      SIMP_TAC[HAS_SIZE; FINITE_DELETE; CARD_DELETE]];
    REWRITE_TAC[HAS_SIZE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  SUBGOAL_THEN
   `CARD(s:A^N->bool) =
    nsum (IMAGE (ring_vector_line f) s)
         (\L. CARD {x | x IN s /\ ring_vector_line f x = L})`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`ring_vector_line f:A^N->A^N->bool`; `(\x. 1):A^N->num`;
                   `s:A^N->bool`] NSUM_IMAGE_GEN) THEN
    ASM_SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_RESTRICT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM NSUM_CONST; FINITE_IMAGE] THEN
  MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `v:A^N` THEN EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MP_TAC(ISPECL [`f:A ring`; `v:A^N`] HAS_SIZE_RING_VECTOR_LINE_NONZERO) THEN
  ASM_SIMP_TAC[HAS_SIZE]);;

let HAS_SIZE_RING_LINES = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> ring_lines f:(A^N->bool)->bool HAS_SIZE
            (CARD(ring_carrier f) EXP dimindex(:N) - 1) DIV
            (CARD(ring_carrier f) - 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` CARD_RING_LINES_MUL) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC DIV_MULT THEN
  MP_TAC(ISPEC `f:A ring` FINITE_FIELD_CARD_GE_2) THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let HAS_SIZE_RING_LINES_2 = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> ring_lines f:(A^2->bool)->bool HAS_SIZE CARD(ring_carrier f) + 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` (INST_TYPE [`:2`,`:N`] CARD_RING_LINES_MUL)) THEN
  ASM_REWRITE_TAC[HAS_SIZE; DIMINDEX_2] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `f:A ring` FINITE_FIELD_CARD_GE_2) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `CARD(ring_lines f:(A^2->bool)->bool) * (CARD(ring_carrier f) - 1) =
    CARD(ring_carrier(f:A ring)) EXP 2 - 1` THEN
  SPEC_TAC(`CARD(ring_lines f:(A^2->bool)->bool)`,`n:num`) THEN
  SPEC_TAC(`CARD(ring_carrier(f:A ring))`,`q:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ARITH_RULE `~(2 <= 0)`; SUC_SUB1] THEN
  REWRITE_TAC[EXP_2; ARITH_RULE `SUC q * SUC q - 1 = (SUC q + 1) * q`] THEN
  REWRITE_TAC[EQ_MULT_RCANCEL] THEN ARITH_TAC);;

let PROJECTIVE_GENERAL_LINEAR_GROUP_2_LINES_ISOMORPHISM = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f) /\ CARD(ring_carrier f) <= 3
        ==> ?h. group_isomorphism
                 (projective_general_linear_group f:((A^2^2)->bool)group,
                  symmetric_group(ring_lines f:(A^2->bool)->bool)) h /\
                !m. m IN group_carrier(general_linear_group f)
                    ==> h(right_coset (general_linear_group f)
                           {ring_matrix_scalar f c | c | ring_unit f c} m) =
                        \L. if L IN ring_lines f
                            then IMAGE (ring_matrix_vector_mul f m) L else L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` (INST_TYPE [`:2`,`:N`]
    PROJECTIVE_GENERAL_LINEAR_GROUP_LINES_MONOMORPHISM)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `h:((A^2^2)->bool)->(A^2->bool)->(A^2->bool)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`projective_general_linear_group f:((A^2^2)->bool)group`;
    `symmetric_group(ring_lines f:(A^2->bool)->bool)`;
    `h:((A^2^2)->bool)->(A^2->bool)->(A^2->bool)`]
   GROUP_ISOMORPHISM_EQ_MONOMORPHISM_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPEC `f:A ring` HAS_SIZE_RING_LINES_2) THEN
  MP_TAC(ISPEC `f:A ring`
   (INST_TYPE [`:2`,`:N`] HAS_SIZE_PROJECTIVE_GENERAL_LINEAR_GROUP)) THEN
  ASM_SIMP_TAC[HAS_SIZE; FINITE_SYMMETRIC_GROUP; CARD_SYMMETRIC_GROUP;
               DIMINDEX_2] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPEC `f:A ring` FINITE_FIELD_CARD_GE_2) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `CARD(ring_carrier(f:A ring)) <= 3` THEN
  SPEC_TAC(`CARD(ring_carrier(f:A ring))`,`q:num`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `q = 2 \/ q = 3` MP_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC)] THEN
  REWRITE_TAC[NUMSEG_LT] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV NUMSEG_CONV) THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY; ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The linear groups of degree 2 over F_3 and F_2. Over F_3, GL_2, SL_2,     *)
(* PGL_2 and PSL_2 have orders 48, 24, 24 and 12, so they and all their      *)
(* subgroups are solvable (as needed for the image of a mod-3 representation *)
(* and its projective image), and PGL_2(F_3) is the symmetric group of the 4 *)
(* lines of F_3^2. Over F_2 all four have order 6, and PGL_2(F_2) is the     *)
(* symmetric group of the 3 lines of F_2^2.                                  *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_LINEAR_GROUPS_2_MOD_3 = prove
 (`group_carrier(general_linear_group (integer_mod_ring 3):(int^2^2)group)
   HAS_SIZE 48 /\
   group_carrier(special_linear_group (integer_mod_ring 3):(int^2^2)group)
   HAS_SIZE 24 /\
   group_carrier(projective_general_linear_group (integer_mod_ring 3):
                   ((int^2^2)->bool)group) HAS_SIZE 24 /\
   group_carrier(projective_special_linear_group (integer_mod_ring 3):
                   ((int^2^2)->bool)group) HAS_SIZE 12`,
  ASSUME_TAC PRIME_3 THEN
  MAP_EVERY (MP_TAC o ISPEC `integer_mod_ring 3` o INST_TYPE [`:2`,`:N`])
   [HAS_SIZE_GENERAL_LINEAR_GROUP; HAS_SIZE_SPECIAL_LINEAR_GROUP;
    HAS_SIZE_PROJECTIVE_GENERAL_LINEAR_GROUP;
    HAS_SIZE_PROJECTIVE_SPECIAL_LINEAR_GROUP] THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                  DIMINDEX_2; ARITH_EQ] THEN
  SIMP_TAC[CARD_INTEGER_MOD_RING; ARITH_EQ] THEN
  REWRITE_TAC[NUMSEG_LT] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV NUMSEG_CONV) THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY; ARITH_EQ; GCD_REFL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

let SOLVABLE_LINEAR_GROUPS_2_MOD_3 = prove
 (`solvable_group(projective_special_linear_group (integer_mod_ring 3):
                    ((int^2^2)->bool)group) /\
   solvable_group(special_linear_group (integer_mod_ring 3):(int^2^2)group) /\
   solvable_group(general_linear_group (integer_mod_ring 3):(int^2^2)group) /\
   solvable_group(projective_general_linear_group (integer_mod_ring 3):
                    ((int^2^2)->bool)group)`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ORDER_12_SOLVABLE THEN
    REWRITE_TAC[REWRITE_RULE[HAS_SIZE] HAS_SIZE_LINEAR_GROUPS_2_MOD_3];
    REWRITE_TAC[SOLVABLE_LINEAR_GROUPS_FROM_PROJECTIVE_SPECIAL]]);;

let SOLVABLE_SUBGROUPS_LINEAR_GROUPS_2_MOD_3 = prove
 (`(!h. h subgroup_of
          (general_linear_group (integer_mod_ring 3):(int^2^2)group)
        ==> solvable_group
             (subgroup_generated (general_linear_group (integer_mod_ring 3)) h))
   /\
   (!h. h subgroup_of
          (projective_general_linear_group (integer_mod_ring 3):
             ((int^2^2)->bool)group)
        ==> solvable_group
             (subgroup_generated
               (projective_general_linear_group (integer_mod_ring 3)) h))`,
  MP_TAC SOLVABLE_LINEAR_GROUPS_2_MOD_3 THEN
  SIMP_TAC[SOLVABLE_GROUP_SUBGROUP]);;

let PROJECTIVE_GENERAL_LINEAR_GROUP_2_MOD_3_SYMMETRIC = prove
 (`ring_lines (integer_mod_ring 3):(int^2->bool)->bool HAS_SIZE 4 /\
   projective_general_linear_group (integer_mod_ring 3):((int^2^2)->bool)group
   isomorphic_group
   symmetric_group(ring_lines (integer_mod_ring 3):(int^2->bool)->bool)`,
  ASSUME_TAC PRIME_3 THEN
  MP_TAC(ISPEC `integer_mod_ring 3`
    PROJECTIVE_GENERAL_LINEAR_GROUP_2_LINES_ISOMORPHISM) THEN
  MP_TAC(ISPEC `integer_mod_ring 3` HAS_SIZE_RING_LINES_2) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                  ARITH_EQ] THEN
  SIMP_TAC[CARD_INTEGER_MOD_RING; ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[isomorphic_group] THEN
  MESON_TAC[]);;

let HAS_SIZE_LINEAR_GROUPS_2_MOD_2 = prove
 (`group_carrier(general_linear_group (integer_mod_ring 2):(int^2^2)group)
   HAS_SIZE 6 /\
   group_carrier(special_linear_group (integer_mod_ring 2):(int^2^2)group)
   HAS_SIZE 6 /\
   group_carrier(projective_general_linear_group (integer_mod_ring 2):
                   ((int^2^2)->bool)group) HAS_SIZE 6 /\
   group_carrier(projective_special_linear_group (integer_mod_ring 2):
                   ((int^2^2)->bool)group) HAS_SIZE 6`,
  MAP_EVERY (MP_TAC o ISPEC `integer_mod_ring 2` o INST_TYPE [`:2`,`:N`])
   [HAS_SIZE_GENERAL_LINEAR_GROUP; HAS_SIZE_SPECIAL_LINEAR_GROUP;
    HAS_SIZE_PROJECTIVE_GENERAL_LINEAR_GROUP;
    HAS_SIZE_PROJECTIVE_SPECIAL_LINEAR_GROUP] THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING; PRIME_2;
              DIMINDEX_2; ARITH_EQ] THEN
  SIMP_TAC[CARD_INTEGER_MOD_RING; ARITH_EQ] THEN
  REWRITE_TAC[NUMSEG_LT] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV NUMSEG_CONV) THEN
  SIMP_TAC[NPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY; ARITH_EQ; GCD_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

let SOLVABLE_LINEAR_GROUPS_2_MOD_2 = prove
 (`solvable_group(general_linear_group (integer_mod_ring 2):(int^2^2)group) /\
   solvable_group(projective_general_linear_group (integer_mod_ring 2):
                    ((int^2^2)->bool)group)`,
  CONJ_TAC THEN MATCH_MP_TAC GROUP_ORDER_6_SOLVABLE THEN
  REWRITE_TAC[REWRITE_RULE[HAS_SIZE] HAS_SIZE_LINEAR_GROUPS_2_MOD_2]);;

let PROJECTIVE_GENERAL_LINEAR_GROUP_2_MOD_2_SYMMETRIC = prove
 (`ring_lines (integer_mod_ring 2):(int^2->bool)->bool HAS_SIZE 3 /\
   projective_general_linear_group (integer_mod_ring 2):((int^2^2)->bool)group
   isomorphic_group
   symmetric_group(ring_lines (integer_mod_ring 2):(int^2->bool)->bool)`,
  MP_TAC(ISPEC `integer_mod_ring 2`
    PROJECTIVE_GENERAL_LINEAR_GROUP_2_LINES_ISOMORPHISM) THEN
  MP_TAC(ISPEC `integer_mod_ring 2` HAS_SIZE_RING_LINES_2) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING; PRIME_2;
              ARITH_EQ] THEN
  SIMP_TAC[CARD_INTEGER_MOD_RING; ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[isomorphic_group] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Symmetric groups of finite sets of the same size are isomorphic (a        *)
(* bijection b: s -> t gives an action of Sym(s) on t, and hence a           *)
(* monomorphism to Sym(t), between groups of the same finite order). So      *)
(* PGL_2(F_3) is isomorphic to S_4 = Sym{1,...,4} and PGL_2(F_2) to S_3.     *)
(* With NOT_SOLVABLE_SYMMETRIC_GROUP, the symmetric group of a finite set s  *)
(* is solvable iff s has at most 4 elements: of order 1, 2 or 6 when s has   *)
(* at most 3, and isomorphic to PGL_2(F_3) when s has 4.                     *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_SYMMETRIC_GROUPS = prove
 (`!(s:A->bool) (t:B->bool) n.
        s HAS_SIZE n /\ t HAS_SIZE n
        ==> symmetric_group s isomorphic_group symmetric_group t`,
  REWRITE_TAC[HAS_SIZE] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `t:B->bool`] CARD_EQ_BIJECTIONS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:A->B`; `c:B->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_action (symmetric_group s) (t:B->bool) (\p y. b((p:A->A)(c y)))`
  MP_TAC THENL
   [REWRITE_TAC[group_action; SYMMETRIC_GROUP; IN_ELIM_THM; I_THM; o_THM] THEN
    ASM_MESON_TAC[PERMUTES_IN_IMAGE];
    DISCH_THEN(ASSUME_TAC o BETA_RULE o
      MATCH_MP GROUP_ACTION_SYMMETRIC_GROUP_HOMOMORPHISM)] THEN
  REWRITE_TAC[isomorphic_group] THEN
  EXISTS_TAC `\p:A->A y:B. if y IN t then b(p(c y):A) else y` THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    GROUP_ISOMORPHISM_EQ_MONOMORPHISM_FINITE o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_SYMMETRIC_GROUP; CARD_SYMMETRIC_GROUP];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[group_monomorphism; SYMMETRIC_GROUP; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:A->A`; `q:A->A`] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN s` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(b:A->B) x` o REWRITE_RULE[FUN_EQ_THM]) THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[PERMUTES_IN_IMAGE];
    ASM_SMT_TAC[permutes]]);;

let PROJECTIVE_GENERAL_LINEAR_GROUP_2_MOD_3_ISOMORPHIC_S4 = prove
 (`projective_general_linear_group (integer_mod_ring 3):((int^2^2)->bool)group
   isomorphic_group symmetric_group(1..4)`,
  MATCH_MP_TAC(INST_TYPE [`:(int^2->bool)->int^2->bool`,`:B`]
    ISOMORPHIC_GROUP_TRANS) THEN
  EXISTS_TAC
   `symmetric_group(ring_lines (integer_mod_ring 3):(int^2->bool)->bool)` THEN
  REWRITE_TAC[PROJECTIVE_GENERAL_LINEAR_GROUP_2_MOD_3_SYMMETRIC] THEN
  MATCH_MP_TAC ISOMORPHIC_SYMMETRIC_GROUPS THEN EXISTS_TAC `4` THEN
  REWRITE_TAC[PROJECTIVE_GENERAL_LINEAR_GROUP_2_MOD_3_SYMMETRIC;
              HAS_SIZE_NUMSEG_1]);;

let PROJECTIVE_GENERAL_LINEAR_GROUP_2_MOD_2_ISOMORPHIC_S3 = prove
 (`projective_general_linear_group (integer_mod_ring 2):((int^2^2)->bool)group
   isomorphic_group symmetric_group(1..3)`,
  MATCH_MP_TAC(INST_TYPE [`:(int^2->bool)->int^2->bool`,`:B`]
    ISOMORPHIC_GROUP_TRANS) THEN
  EXISTS_TAC
   `symmetric_group(ring_lines (integer_mod_ring 2):(int^2->bool)->bool)` THEN
  REWRITE_TAC[PROJECTIVE_GENERAL_LINEAR_GROUP_2_MOD_2_SYMMETRIC] THEN
  MATCH_MP_TAC ISOMORPHIC_SYMMETRIC_GROUPS THEN EXISTS_TAC `3` THEN
  REWRITE_TAC[PROJECTIVE_GENERAL_LINEAR_GROUP_2_MOD_2_SYMMETRIC;
              HAS_SIZE_NUMSEG_1]);;

let SOLVABLE_SYMMETRIC_GROUP = prove
 (`!s:A->bool.
        FINITE s ==> (solvable_group(symmetric_group s) <=> CARD s <= 4)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LE] THEN
    DISCH_TAC THEN MATCH_MP_TAC NOT_SOLVABLE_SYMMETRIC_GROUP THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN `CARD(s:A->bool) <= 2 \/ CARD s = 3 \/ CARD s = 4`
  STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;
    SUBGOAL_THEN
     `CARD(group_carrier(symmetric_group(s:A->bool))) = 1 \/
      CARD(group_carrier(symmetric_group s)) = 2`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARD_SYMMETRIC_GROUP] THEN
      UNDISCH_TAC `CARD(s:A->bool) <= 2` THEN
      SPEC_TAC(`CARD(s:A->bool)`,`n:num`) THEN
      REWRITE_TAC[ARITH_RULE `n <= 2 <=> n = 0 \/ n = 1 \/ n = 2`] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC TRIVIAL_IMP_SOLVABLE_GROUP THEN
      ASM_SIMP_TAC[TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE;
                   FINITE_SYMMETRIC_GROUP];
      MATCH_MP_TAC ABELIAN_IMP_SOLVABLE_GROUP THEN
      MATCH_MP_TAC GROUP_PRIME_ORDER_ABELIAN THEN EXISTS_TAC `2` THEN
      ASM_SIMP_TAC[FINITE_SYMMETRIC_GROUP; PRIME_2]];
    MATCH_MP_TAC GROUP_ORDER_6_SOLVABLE THEN
    ASM_SIMP_TAC[FINITE_SYMMETRIC_GROUP; CARD_SYMMETRIC_GROUP] THEN
    CONV_TAC NUM_REDUCE_CONV;
    SUBGOAL_THEN
     `symmetric_group(s:A->bool) isomorphic_group
      projective_general_linear_group (integer_mod_ring 3):
        ((int^2^2)->bool)group`
    MP_TAC THENL
     [ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
      MATCH_MP_TAC(INST_TYPE [`:num->num`,`:B`] ISOMORPHIC_GROUP_TRANS) THEN
      EXISTS_TAC `symmetric_group(1..4)` THEN
      REWRITE_TAC[PROJECTIVE_GENERAL_LINEAR_GROUP_2_MOD_3_ISOMORPHIC_S4] THEN
      MATCH_MP_TAC ISOMORPHIC_SYMMETRIC_GROUPS THEN EXISTS_TAC `4` THEN
      ASM_REWRITE_TAC[HAS_SIZE_NUMSEG_1; HAS_SIZE];
      DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_GROUP_SOLVABILITY) THEN
      REWRITE_TAC[SOLVABLE_LINEAR_GROUPS_2_MOD_3]]]);;

(* ========================================================================= *)
(* Supplements: membership in the                                            *)
(* general linear group, matrix maps (inverses, pairs, evaluation), the      *)
(* inverse of diag(a,1), determinants of matrices with entries in a subring, *)
(* a nonzero bottom row extends to an invertible 2 x 2 matrix over a field,  *)
(* and eigenvalues as the zeros of det(Y - c) and, for 2 x 2 matrices, of    *)
(* the characteristic polynomial.                                            *)
(* ========================================================================= *)

let IN_GENERAL_LINEAR_GROUP = prove
 (`!(r:A ring) (m:A^N^N).
        m IN group_carrier(general_linear_group r) <=>
        ring_matrix r m /\ ring_unit r (ring_matrix_det r m)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

let RING_MATRIX_MAP_INV = prove
 (`!(R:B ring) (K:C ring) (h:B->C) (m:B^N^N).
        ring_homomorphism(R,K) h /\ m IN group_carrier(general_linear_group R)
        ==> ring_matrix_map h (ring_matrix_inv R m) =
            ring_matrix_inv K (ring_matrix_map h m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:B^N^N` o MATCH_MP GROUP_HOMOMORPHISM_INV o
    MATCH_MP GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let RING_MATRIX_MAP_FST_SND_LAMBDA = prove
 (`!(m1:A^N^M) (m2:B^N^M).
        ring_matrix_map FST ((lambda i j. m1$i$j,m2$i$j):(A#B)^N^M) = m1 /\
        ring_matrix_map SND ((lambda i j. m1$i$j,m2$i$j):(A#B)^N^M) = m2`,
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA]);;

let RING_MATRIX_MAP_EVAL_LAMBDA = prove
 (`!(m:(B->C)^N^M) (P:B).
     ((lambda i j. (m$i$j) P):C^N^M) = ring_matrix_map (\x. x P) m`,
  REWRITE_TAC[ring_matrix_map] THEN BETA_TAC THEN REFL_TAC);;

let RING_MATRIX_INV_MAT2_DIAG = prove
 (`!(R:B ring) a.
        ring_unit R a
        ==> ring_matrix_inv R
              (ring_mat2 a (ring_0 R) (ring_0 R) (ring_1 R)) =
            ring_mat2 (ring_inv R a) (ring_0 R) (ring_0 R) (ring_1 R)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `ring_inv R (a:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_0; RING_1; RING_MUL_RID;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_SUB_RZERO; RING_NEG_0;
               RING_MUL_LINV]);;

let RING_MATRIX_DET_IN_SUBRING = prove
 (`!(r:A ring) (s:A->bool) (m:A^N^N).
     s subring_of r /\
     (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
            ==> m$i$j IN s)
     ==> ring_matrix_det r m IN s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det r (m:A^N^N) = ring_matrix_det (subring_generated r s) m`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`subring_generated r (s:A->bool)`; `r:A ring`;
                   `\x:A. x`; `m:A^N^N`] RING_MATRIX_DET_MAP) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION; RING_MATRIX_MAP_ID] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ring_matrix; CARRIER_SUBRING_GENERATED_SUBRING];
    MP_TAC(ISPECL [`subring_generated r (s:A->bool)`; `m:A^N^N`]
      RING_MATRIX_DET) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]]);;

let GENERAL_LINEAR_GROUP_MAT2_EXISTS_BOTTOM_ROW = prove
 (`!(k:A ring) (p:A) (q:A).
    field k /\ p IN ring_carrier k /\ q IN ring_carrier k /\
    ~(p = ring_0 k /\ q = ring_0 k)
    ==> ?g:A^2^2. g IN group_carrier(general_linear_group k) /\
                  g$2$1 = p /\ g$2$2 = q`,
  (REPEAT STRIP_TAC THEN ASM_CASES_TAC `q:A = ring_0 k` THENL
   [EXISTS_TAC `ring_mat2 (ring_0 k) (ring_1 k) (p:A) (q:A)` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; RING_MUL_LID;
                 RING_SUB_LZERO; RING_UNIT_NEG; RING_NEG; RING_NEG_EQ_0;
                 FIELD_UNIT] THEN
    ASM_MESON_TAC[];
    EXISTS_TAC `ring_mat2 (ring_1 k) (ring_0 k) (p:A) (q:A)` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; RING_MUL_LID;
                 RING_SUB_RZERO; FIELD_UNIT]]));;

let RING_MATRIX_EIGENVALUE_DET = prove
 (`!(r:A ring) (Y:A^N^N) (c:A).
        field r /\ ring_matrix r Y /\ c IN ring_carrier r
        ==> (ring_matrix_det r
               (ring_matrix_add r (ring_matrix_scalar r (ring_neg r c)) Y) =
             ring_0 r <=>
             ?w. ring_vector r w /\ ~(w = lambda i. ring_0 r) /\
                 ring_matrix_vector_mul r Y w = lambda i. ring_mul r c (w$i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ring_matrix]) THEN
  SUBGOAL_THEN
   `!(u:num->A) i.
      (!j. 1 <= j /\ j <= dimindex(:N) ==> u j IN ring_carrier r) /\
      1 <= i /\ i <= dimindex(:N)
      ==> ring_sum r (1..dimindex(:N))
            (\j. ring_mul r
                   ((ring_matrix_add r (ring_matrix_scalar r (ring_neg r c))
                      (Y:A^N^N))$i$j) (u j)) =
          ring_sub r
            (ring_sum r (1..dimindex(:N)) (\j. ring_mul r (Y$i$j) (u j)))
            (ring_mul r c (u i))`
  (LABEL_TAC "sid") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (1..dimindex(:N))
        (\j. ring_sub r (ring_mul r ((Y:A^N^N)$i$j) ((u:num->A) j))
               (if j = i then ring_mul r c (u i) else ring_0 r))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT;
                   RING_MATRIX_SCALAR_COMPONENT] THEN
      SUBGOAL_THEN
       `(Y:A^N^N)$i$j IN ring_carrier r /\ (u:num->A) j IN ring_carrier r`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `j:num = i` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN RING_TAC;
        SUBGOAL_THEN `~(i:num = j)` ASSUME_TAC THENL
         [ASM_MESON_TAC[]; ASM_REWRITE_TAC[] THEN RING_TAC]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `\j. ring_mul r ((Y:A^N^N)$i$j) ((u:num->A) j)`;
                   `\j. if j = i then ring_mul r c ((u:num->A) i)
                        else ring_0 r`;
                   `1..dimindex(:N)`] RING_SUM_SUB) THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN TRY COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; RING_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[ring_matrix_det] THEN
  MP_TAC(ISPECL [`r:A ring`; `1..dimindex(:N)`;
    `\i j. (ring_matrix_add r (ring_matrix_scalar r (ring_neg r c))
              (Y:A^N^N))$i$j`] RING_DET_EQ_0_COLUMNS) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MATRIX_SCALAR_COMPONENT] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_NEG; RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:num->A` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC)
                       (LABEL_TAC "kz")))) THEN
    EXISTS_TAC `(lambda j. (u:num->A) j):A^N` THEN
    SIMP_TAC[ring_vector; CART_EQ; LAMBDA_BETA] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SMT_TAC[];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum r (1..dimindex(:N))
          (\j. ring_mul r ((Y:A^N^N)$i$j) ((u:num->A) j))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_NUMSEG; LAMBDA_BETA];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul r c ((u:num->A) i) IN ring_carrier r`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      REMOVE_THEN "kz" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "sid" (MP_TAC o SPECL [`u:num->A`; `i:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_SUM]];
    DISCH_THEN(X_CHOOSE_THEN `w:A^N` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ring_vector] o check
      (fun th -> concl th = `ring_vector r (w:A^N)`)) THEN
    EXISTS_TAC `\j. (w:A^N)$j` THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      UNDISCH_TAC `~(w:A^N = lambda i. ring_0 r)` THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN MESON_TAC[];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_mul r c ((w:A^N)$i) IN ring_carrier r` ASSUME_TAC
      THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      USE_THEN "sid" (MP_TAC o SPECL [`\j. (w:A^N)$j`; `i:num`]) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      UNDISCH_TAC
       `ring_matrix_vector_mul r (Y:A^N^N) w = lambda i. ring_mul r c (w$i)`
      THEN DISCH_THEN(MP_TAC o AP_TERM `\v:A^N. v$i`) THEN
      ASM_SIMP_TAC[LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_COMPONENT;
                   RING_SUB_REFL]]]);;

let RING_MAT2_EIGENVECTOR_CHARPOLY = prove
 (`!(r:A ring) (W:A^2^2) (a:A).
        field r /\ ring_matrix r W /\ a IN ring_carrier r
        ==> ((?w. ring_vector r w /\ ~(w = lambda i. ring_0 r) /\
                  ring_matrix_vector_mul r W w =
                  lambda i. ring_mul r a (w$i)) <=>
             ring_add r
               (ring_sub r (ring_mul r a a)
                  (ring_mul r (ring_matrix_trace r W) a))
               (ring_matrix_det r W) = ring_0 r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `W:A^2^2`; `a:A`] RING_MATRIX_EIGENVALUE_DET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`;
    `ring_matrix_add r (ring_matrix_scalar r (ring_neg r a)) (W:A^2^2)`]
    RING_MATRIX_TRACE_DET_2) THEN
  MP_TAC(ISPECL [`r:A ring`; `W:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
  ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR; RING_NEG] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MATRIX_SCALAR_COMPONENT;
           DIMINDEX_2; ARITH] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DIMINDEX_2; FORALL_1_2_2] o
    GEN_REWRITE_RULE I [ring_matrix]) THEN
  MATCH_MP_TAC(MESON[] `(x:A) = y ==> (x = z <=> y = z)`) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Supplements.                                                              *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_VECTOR_MUL_MAT2 = prove
 (`!(K:A ring) a b c d (v:A^2).
        a IN ring_carrier K /\ b IN ring_carrier K /\
        c IN ring_carrier K /\ d IN ring_carrier K /\ ring_vector K v
        ==> ring_matrix_vector_mul K (ring_mat2 a b c d) v =
            (lambda i. if i = 1
                       then ring_add K (ring_mul K a (v$1)) (ring_mul K b (v$2))
                       else ring_add K (ring_mul K c (v$1))
                                       (ring_mul K d (v$2))):A^2`,
  REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; RING_MAT2_COMPONENT]);;

let RING_MATRIX_VECTOR_MUL_SCALAR_BASIS = prove
 (`!(K:A ring) c j.
        c IN ring_carrier K
        ==> ring_matrix_vector_mul K (ring_matrix_scalar K c)
              (ring_vector_basis K j):A^N =
            lambda i. if i = j then c else ring_0 K`,
  SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR; RING_VECTOR_RING_VECTOR_BASIS] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_vector_basis] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO]);;

let FORALL_MAT2_ENTRIES = prove
 (`!P a b c d:A.
        (!i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
               ==> P((ring_mat2 a b c d)$i$j)) <=>
        P a /\ P b /\ P c /\ P d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DIMINDEX_2] THEN
  MP_TAC(BETA_RULE(ISPEC
   `\i j. (P:A->bool)((ring_mat2 a b c d:A^2^2)$i$j)` FORALL_1_2_2)) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_MAT2_COMPONENT]);;

let RING_MATRIX_MUL_GENERAL_LINEAR_GROUP = prove
 (`!(K:A ring) (g:A^N^N) g'.
        g IN group_carrier(general_linear_group K) /\
        g' IN group_carrier(general_linear_group K)
        ==> ring_matrix_mul K g g' IN group_carrier(general_linear_group K)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`general_linear_group K:(A^N^N)group`; `g:A^N^N`;
                 `g':A^N^N`] GROUP_MUL) THEN
  ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))]);;

let RING_MATRIX_VECTOR_MUL_COMPONENTS_2 = prove
 (`!(a:R ring) (M:R^2^2) (x:R^2).
        ring_matrix a M /\ ring_vector a x
        ==> ring_matrix_vector_mul a M x$1 =
            ring_add a (ring_mul a (M$1$1) (x$1))
                       (ring_mul a (M$1$2) (x$2)) /\
            ring_matrix_vector_mul a M x$2 =
            ring_add a (ring_mul a (M$2$1) (x$1))
                       (ring_mul a (M$2$2) (x$2))`,
  REWRITE_TAC[ring_matrix; ring_vector; DIMINDEX_2; FORALL_1_2;
              FORALL_1_2_2] THEN
  REPEAT STRIP_TAC THEN
  SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL]);;

let SUBMODULE_RING_VECTOR_MODULE = prove
 (`!(a:R ring) (t:R^N->bool).
        submodule a (ring_vector_module a) t <=>
        (!x. x IN t ==> ring_vector a x) /\
        (lambda i. ring_0 a) IN t /\
        (!x y. x IN t /\ y IN t
               ==> (lambda i. ring_add a (x$i) (y$i)) IN t) /\
        (!c x. c IN ring_carrier a /\ x IN t
               ==> (lambda i. ring_mul a c (x$i)) IN t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[submodule; ring_vector_module; subgroup_of; RING_VECTOR_GROUP;
              SUBSET; IN_ELIM_THM] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `x:R^N` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(lambda i. ring_neg a ((x:R^N)$i)):R^N =
    lambda i. ring_mul a (ring_neg a (ring_1 a)) (x$i)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_vector a (x:R^N)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SIMP_TAC[ring_vector; CART_EQ; LAMBDA_BETA] THEN
    SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_1];
    ASM_SIMP_TAC[RING_NEG; RING_1]]);;

let RING_VECTOR_LAMBDA_SUB = prove
 (`!(a:R ring) (x:R^N) (y:R^N).
        ring_vector a x /\ ring_vector a y
        ==> ring_vector a ((lambda i. ring_sub a (x$i) (y$i)):R^N)`,
  SIMP_TAC[ring_vector; LAMBDA_BETA; RING_SUB]);;

let RING_VECTOR_MODULE_FST_SND = prove
 (`!K:A ring.
        FST(ring_vector_module K:(A^N)group#(A->A^N->A^N)) =
        ring_vector_group K /\
        SND(ring_vector_module K:(A^N)group#(A->A^N->A^N)) =
        (\a (v:A^N). (lambda i. ring_mul K a (v$i)):A^N)`,
  REWRITE_TAC[ring_vector_module; FST; SND]);;

let RING_MATRIX_GENERAL_LINEAR_GROUP = prove
 (`!(K:A ring) (g:A^N^N).
        g IN group_carrier(general_linear_group K) ==> ring_matrix K g`,
  SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

let RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP = prove
 (`!(K:A ring) c.
        ring_unit K c
        ==> (ring_matrix_scalar K c:A^N^N) IN
            group_carrier(general_linear_group K)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_DET_SCALAR; RING_UNIT_POW;
           RING_UNIT_IN_CARRIER]);;

let SCALAR_SUBGROUP_GENERAL_LINEAR_GROUP = prove
 (`!K:A ring.
        {ring_matrix_scalar K c:A^N^N | c | ring_unit K c}
        subgroup_of general_linear_group K`,
  SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP;
           SCALAR_NORMAL_SUBGROUP_GENERAL_LINEAR_GROUP]);;

let IMAGE_RING_MATRIX_VECTOR_MUL_GENERAL_LINEAR_GROUP = prove
 (`!(K:A ring) (g:A^N^N).
        g IN group_carrier(general_linear_group K)
        ==> IMAGE (ring_matrix_vector_mul K g)
                  (group_carrier(ring_vector_group K)) =
            group_carrier(ring_vector_group K)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_VECTOR_GROUP] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              RING_VECTOR_MATRIX_VECTOR_MUL] THEN
  X_GEN_TAC `v:A^N` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC `ring_matrix_vector_mul K
               (group_inv (general_linear_group K) g) (v:A^N)` THEN
  REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_ACTION_RINV THEN
  EXISTS_TAC `{v:A^N | ring_vector K v}` THEN
  ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

let RING_MATRIX_VECTOR_MUL_LCANCEL = prove
 (`!(K:A ring) (g:A^N^N) v w.
        g IN group_carrier(general_linear_group K) /\
        ring_vector K v /\ ring_vector K w
        ==> (ring_matrix_vector_mul K g v = ring_matrix_vector_mul K g w <=>
             v = w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`v:A^N`,`x:A^N`; `w:A^N`,`y:A^N`]
   (ISPECL [`general_linear_group K:(A^N^N)group`;
            `{v:A^N | ring_vector K v}`;
            `ring_matrix_vector_mul K:A^N^N->A^N->A^N`]
           GROUP_ACTION_INJECTIVE)) THEN
  ASM_REWRITE_TAC[GROUP_ACTION_GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

let IMAGE_RING_MATRIX_VECTOR_MUL_1 = prove
 (`!(K:A ring) (L:A^N->bool).
        L SUBSET group_carrier(ring_vector_group K)
        ==> IMAGE (ring_matrix_vector_mul K (ring_matrix_1 K)) L = L`,
  REWRITE_TAC[RING_VECTOR_GROUP; SUBSET; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(SET_RULE
   `(!x:A^N. x IN s ==> f x = x) ==> IMAGE f s = s`) THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_1]);;

let IMAGE_RING_MATRIX_VECTOR_MUL_MUL = prove
 (`!(K:A ring) (g:A^N^N) (g':A^N^N) L.
        ring_matrix K g /\ ring_matrix K g' /\
        L SUBSET group_carrier(ring_vector_group K)
        ==> IMAGE (ring_matrix_vector_mul K g)
                  (IMAGE (ring_matrix_vector_mul K g') L) =
            IMAGE (ring_matrix_vector_mul K (ring_matrix_mul K g g')) L`,
  REWRITE_TAC[RING_VECTOR_GROUP; SUBSET; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC IMAGE_EQ THEN
  ASM_SIMP_TAC[o_THM; RING_MATRIX_VECTOR_MUL_ASSOC]);;

let RING_MATRIX_MAP_SCALAR = prove
 (`!r r' (f:A->B) c.
        ring_homomorphism(r,r') f
        ==> ring_matrix_map f (ring_matrix_scalar r c:A^N^N) =
            ring_matrix_scalar r' (f c)`,
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; RING_MATRIX_SCALAR_COMPONENT;
           LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_0]);;

let RING_MAT2_EQ_SCALAR = prove
 (`!r a b c d s:A.
        ring_mat2 a b c d = ring_matrix_scalar r s <=>
        a = s /\ b = ring_0 r /\ c = ring_0 r /\ d = s`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_scalar r s:A^2^2 = ring_mat2 s (ring_0 r) (ring_0 r) s`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; ring_matrix_scalar; ring_mat2;
             LAMBDA_BETA; ARITH];
    REWRITE_TAC[RING_MAT2_EQ]]);;

let RING_MAT2_EXISTS_SCALAR = prove
 (`!r a b c d:A.
        (?x. ring_mat2 a b c d = ring_matrix_scalar r x) <=>
        b = ring_0 r /\ c = ring_0 r /\ d = a`,
  REWRITE_TAC[RING_MAT2_EQ_SCALAR] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Supplements: the trace is in the carrier; ring_matrix_map of a            *)
(* homomorphism preserves sums; trace and determinant of a scalar            *)
(* multiple; isomorphic rings have isomorphic general linear groups;         *)
(* invertible matrices lift along a surjective homomorphism that reflects    *)
(* units; and a matrix congruent to the identity modulo an ideal inside      *)
(* the Jacobson radical has a unit determinant.                              *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_TRACE_IN_CARRIER = prove
 (`!(a:A ring) (m:A^N^N). ring_matrix_trace a m IN ring_carrier a`,
  REWRITE_TAC[ring_matrix_trace; RING_SUM]);;

let RING_MATRIX_MAP_ADD = prove
 (`!r r' (f:A->B) (m1:A^N^M) m2.
        ring_homomorphism(r,r') f /\ ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_map f (ring_matrix_add r m1 m2) =
            ring_matrix_add r' (ring_matrix_map f m1) (ring_matrix_map f m2)`,
  REWRITE_TAC[ring_matrix; ring_homomorphism] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; RING_MATRIX_ADD_COMPONENT] THEN
  ASM_SIMP_TAC[]);;

let RING_MATRIX_TRACE_SCALAR_MUL = prove
 (`!(r:A ring) c (m:A^N^N).
        c IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_trace r
              (ring_matrix_mul r (ring_matrix_scalar r c) m) =
            ring_mul r c (ring_matrix_trace r m)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR; ring_matrix_trace] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (1..dimindex(:N)) (\i. ring_mul r c ((m:A^N^N)$i$i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_NUMSEG; LAMBDA_BETA];
    MATCH_MP_TAC RING_SUM_LMUL THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN ASM_SIMP_TAC[]]);;

let RING_MATRIX_DET_SCALAR_MUL = prove
 (`!(r:A ring) c (m:A^N^N).
        c IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_det r (ring_matrix_mul r (ring_matrix_scalar r c) m) =
            ring_mul r (ring_pow r c (dimindex(:N))) (ring_matrix_det r m)`,
  SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_SCALAR; RING_MATRIX_DET_SCALAR]);;

let GROUP_ISOMORPHISMS_GENERAL_LINEAR_GROUP = prove
 (`!(r:A ring) (r':B ring) f g.
        ring_isomorphisms (r,r') (f,g)
        ==> group_isomorphisms
             (general_linear_group r:(A^N^N)group,general_linear_group r')
             (ring_matrix_map f,ring_matrix_map g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphisms; group_isomorphisms] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP] THEN
  CONJ_TAC THEN GEN_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
  STRIP_TAC THEN SIMP_TAC[ring_matrix_map; CART_EQ; LAMBDA_BETA] THEN
  ASM_SIMP_TAC[]);;

let RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_LIFT = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (m:B^N^N).
        ring_homomorphism(r,r') f /\
        IMAGE f (ring_carrier r) = ring_carrier r' /\
        (!x. x IN ring_carrier r /\ ring_unit r' (f x) ==> ring_unit r x) /\
        m IN group_carrier(general_linear_group r')
        ==> ?g. g IN group_carrier(general_linear_group r) /\
                ring_matrix_map f g = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix r' (m:B^N^N) /\
                ring_unit r' (ring_matrix_det r' m)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(m:B^N^N) IN group_carrier(general_linear_group r')` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `g:A^N^N = lambda i j. @x. x IN ring_carrier r /\
                                        (f:A->B) x = (m:B^N^N)$i$j` THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
          ==> (g:A^N^N)$i$j IN ring_carrier r /\
              (f:A->B)(g$i$j) = (m:B^N^N)$i$j`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "g" THEN
    ASM_SIMP_TAC[LAMBDA_BETA] THEN CONV_TAC SELECT_CONV THEN
    UNDISCH_TAC `IMAGE (f:A->B) (ring_carrier r) = ring_carrier r'` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `(m:B^N^N)$i$j`) THEN
    UNDISCH_TAC `ring_matrix r' (m:B^N^N)` THEN REWRITE_TAC[ring_matrix] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`]) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix r (g:A^N^N)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_map (f:A->B) (g:A^N^N) = (m:B^N^N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix_map] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit r' ((f:A->B)(ring_matrix_det r (g:A^N^N)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`; `g:A^N^N`]
      RING_MATRIX_DET_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `g:A^N^N` THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_MATRIX_DET]);;

let RING_MATRIX_DET_UNIT_JACOBSON_RADICAL = prove
 (`!r j (m:A^N^N).
        ring_ideal r j /\ j SUBSET jacobson_radical r /\ ring_matrix r m /\
        (!i k. 1 <= i /\ i <= dimindex(:N) /\ 1 <= k /\ k <= dimindex(:N)
               ==> ring_sub r (m$i$k) ((ring_matrix_1 r:A^N^N)$i$k) IN j)
        ==> ring_unit r (ring_matrix_det r m)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_UNIT_LIFT_JACOBSON_RADICAL THEN
  EXISTS_TAC `j:A->bool` THEN ASM_REWRITE_TAC[RING_MATRIX_DET] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_coset r j) (m:A^N^N) =
    ring_matrix_1 (quotient_ring r (j:A->bool))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_1 th)]) THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map] THEN
    REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_COSET_EQ o snd) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[ring_matrix; RING_MATRIX_1]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (j:A->bool)`;
                   `ring_coset r (j:A->bool)`; `m:A^N^N`]
                    RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET_1] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_UNIT_1]]);;

(* ------------------------------------------------------------------------- *)
(* Supplements: membership in SL_N(r), and the identity matrix as an element *)
(* of GL_N(r) and SL_N(r); for 2 x 2 matrices: scalar matrices and matrix    *)
(* maps written with ring_mat2, the triangular elements of GL_2 and SL_2,    *)
(* products with diagonal matrices, with [1 u; 0 1] and with the Weyl        *)
(* element [0 1; -1 0], and the Bruhat and LDU decompositions in SL_2.       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The elements of SL_N(r) are the matrices of determinant 1; they are       *)
(* matrices over r and closed under products; the identity matrix is in      *)
(* GL_N(r) and in SL_N(r).                                                   *)
(* ------------------------------------------------------------------------- *)

let IN_SPECIAL_LINEAR_GROUP = prove
 (`!(r:A ring) (m:A^N^N).
        m IN group_carrier(special_linear_group r) <=>
        ring_matrix r m /\ ring_matrix_det r m = ring_1 r`,
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM]);;

let RING_MATRIX_SPECIAL_LINEAR_GROUP = prove
 (`!(r:A ring) (m:A^N^N).
        m IN group_carrier(special_linear_group r) ==> ring_matrix r m`,
  SIMP_TAC[IN_SPECIAL_LINEAR_GROUP]);;

let RING_MATRIX_MUL_SPECIAL_LINEAR_GROUP = prove
 (`!(r:A ring) (m1:A^N^N) m2.
        m1 IN group_carrier(special_linear_group r) /\
        m2 IN group_carrier(special_linear_group r)
        ==> ring_matrix_mul r m1 m2 IN group_carrier(special_linear_group r)`,
  SIMP_TAC[IN_SPECIAL_LINEAR_GROUP; RING_MATRIX_MUL; RING_MATRIX_DET_MUL;
           RING_MUL_LID; RING_1]);;

let IN_GENERAL_LINEAR_GROUP_1 = prove
 (`!r:A ring.
        ring_matrix_1 r:A^N^N IN group_carrier(general_linear_group r)`,
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; RING_MATRIX_1; RING_MATRIX_DET_1;
              RING_UNIT_1]);;

let IN_SPECIAL_LINEAR_GROUP_1 = prove
 (`!r:A ring.
        ring_matrix_1 r:A^N^N IN group_carrier(special_linear_group r)`,
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP; RING_MATRIX_1; RING_MATRIX_DET_1]);;

(* ------------------------------------------------------------------------- *)
(* The scalar 2 x 2 matrix and the image of a 2 x 2 matrix under an          *)
(* entrywise map, written with ring_mat2.                                    *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_SCALAR_EQ_MAT2 = prove
 (`!(r:A ring) c.
        ring_matrix_scalar r c:A^2^2 = ring_mat2 c (ring_0 r) (ring_0 r) c`,
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[RING_MAT2_EQ_SCALAR]);;

let RING_MATRIX_MAP_MAT2_EXPAND = prove
 (`!(f:A->B) (g:A^2^2).
        ring_matrix_map f g =
        ring_mat2 (f(g$1$1)) (f(g$1$2)) (f(g$2$1)) (f(g$2$2))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2]);;

(* ------------------------------------------------------------------------- *)
(* Triangular 2 x 2 matrices: [a b; 0 d] and [a 0; c d] are in GL_2(r) iff   *)
(* a and d are units, and in SL_2(r) iff a is a unit and d is its inverse.   *)
(* ------------------------------------------------------------------------- *)

let IN_GENERAL_LINEAR_GROUP_MAT2_UPPER = prove
 (`!r a b d:A.
        ring_mat2 a b (ring_0 r) d IN
        group_carrier(general_linear_group r) <=>
        ring_unit r a /\ b IN ring_carrier r /\ ring_unit r d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0] THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THENL
   [ALL_TAC; ASM_MESON_TAC[RING_UNIT_IN_CARRIER]] THEN
  ASM_CASES_TAC `(d:A) IN ring_carrier r` THENL
   [ALL_TAC; ASM_MESON_TAC[RING_UNIT_IN_CARRIER]] THEN
  ASM_CASES_TAC `(b:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL; RING_UNIT_MUL_EQ]);;

let IN_GENERAL_LINEAR_GROUP_MAT2_LOWER = prove
 (`!r a c d:A.
        ring_mat2 a (ring_0 r) c d IN
        group_carrier(general_linear_group r) <=>
        ring_unit r a /\ c IN ring_carrier r /\ ring_unit r d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0] THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THENL
   [ALL_TAC; ASM_MESON_TAC[RING_UNIT_IN_CARRIER]] THEN
  ASM_CASES_TAC `(d:A) IN ring_carrier r` THENL
   [ALL_TAC; ASM_MESON_TAC[RING_UNIT_IN_CARRIER]] THEN
  ASM_CASES_TAC `(c:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_RZERO; RING_MUL; RING_UNIT_MUL_EQ]);;

let IN_SPECIAL_LINEAR_GROUP_MAT2_UPPER = prove
 (`!r a b d:A.
        ring_mat2 a b (ring_0 r) d IN
        group_carrier(special_linear_group r) <=>
        ring_unit r a /\ b IN ring_carrier r /\ d = ring_inv r a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; RING_0] THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THENL
   [ALL_TAC; ASM_MESON_TAC[RING_UNIT_IN_CARRIER]] THEN
  ASM_CASES_TAC `(b:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_unit] THEN ASM_MESON_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL;
                 RING_MUL_RINV; RING_1]]);;

let IN_SPECIAL_LINEAR_GROUP_MAT2_LOWER = prove
 (`!r a c d:A.
        ring_mat2 a (ring_0 r) c d IN
        group_carrier(special_linear_group r) <=>
        ring_unit r a /\ c IN ring_carrier r /\ d = ring_inv r a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; RING_0] THEN
  ASM_CASES_TAC `(a:A) IN ring_carrier r` THENL
   [ALL_TAC; ASM_MESON_TAC[RING_UNIT_IN_CARRIER]] THEN
  ASM_CASES_TAC `(c:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_RZERO; RING_MUL] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_unit] THEN ASM_MESON_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_LZERO; RING_SUB_RZERO; RING_MUL;
                 RING_MUL_RINV; RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* Products of a 2 x 2 matrix, on the left and on the right, with a diagonal *)
(* matrix [p 0; 0 q], with the unipotent matrix [1 u; 0 1] and with the Weyl *)
(* element [0 1; -1 0]; and [a 0; 0 1] [1 u; 0 1] = [1 a u; 0 1] [a 0; 0 1]. *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MUL_MAT2_DIAGONAL = prove
 (`(!r p q a b c d:A.
        p IN ring_carrier r /\ q IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r (ring_mat2 p (ring_0 r) (ring_0 r) q)
                              (ring_mat2 a b c d) =
            ring_mat2 (ring_mul r p a) (ring_mul r p b)
                      (ring_mul r q c) (ring_mul r q d)) /\
   (!r p q a b c d:A.
        p IN ring_carrier r /\ q IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r (ring_mat2 a b c d)
                              (ring_mat2 p (ring_0 r) (ring_0 r) q) =
            ring_mat2 (ring_mul r a p) (ring_mul r b q)
                      (ring_mul r c p) (ring_mul r d q))`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ; RING_MUL;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
               RING_ADD_RZERO]);;

let RING_MATRIX_MUL_MAT2_UNIPOTENT = prove
 (`(!r u a b c d:A.
        u IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r (ring_mat2 (ring_1 r) u (ring_0 r) (ring_1 r))
                              (ring_mat2 a b c d) =
            ring_mat2 (ring_add r a (ring_mul r u c))
                      (ring_add r b (ring_mul r u d)) c d) /\
   (!r u a b c d:A.
        u IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r (ring_mat2 a b c d)
                              (ring_mat2 (ring_1 r) u (ring_0 r) (ring_1 r)) =
            ring_mat2 a (ring_add r (ring_mul r a u) b)
                      c (ring_add r (ring_mul r c u) d))`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ; RING_MUL;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
               RING_ADD_LZERO; RING_ADD_RZERO]);;

let RING_MATRIX_MUL_MAT2_WEYL = prove
 (`(!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 (ring_0 r) (ring_1 r) (ring_neg r (ring_1 r))
                         (ring_0 r))
              (ring_mat2 a b c d) =
            ring_mat2 c d (ring_neg r a) (ring_neg r b)) /\
   (!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 a b c d)
              (ring_mat2 (ring_0 r) (ring_1 r) (ring_neg r (ring_1 r))
                         (ring_0 r)) =
            ring_mat2 (ring_neg r b) a (ring_neg r d) c)`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG; RING_MAT2_EQ;
               RING_MUL; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID;
               RING_MUL_RID; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL_LNEG;
               RING_MUL_RNEG]);;

let RING_MAT2_DIAG_UNIPOTENT_COMMUTE = prove
 (`!r a u:A.
        a IN ring_carrier r /\ u IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 a (ring_0 r) (ring_0 r) (ring_1 r))
              (ring_mat2 (ring_1 r) u (ring_0 r) (ring_1 r)) =
            ring_matrix_mul r
              (ring_mat2 (ring_1 r) (ring_mul r a u) (ring_0 r) (ring_1 r))
              (ring_mat2 a (ring_0 r) (ring_0 r) (ring_1 r))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ; RING_MUL;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
               RING_ADD_LZERO; RING_ADD_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The Weyl element [0 1; -1 0] and its inverse are in SL_2(k), and they     *)
(* conjugate the upper unipotent matrices to the lower ones.                 *)
(* ------------------------------------------------------------------------- *)

let IN_SPECIAL_LINEAR_GROUP_MAT2_WEYL = prove
 (`!(k:A ring).
        ring_mat2 (ring_0 k) (ring_1 k) (ring_neg k (ring_1 k)) (ring_0 k) IN
        group_carrier(special_linear_group k) /\
        ring_mat2 (ring_0 k) (ring_neg k (ring_1 k)) (ring_1 k) (ring_0 k) IN
        group_carrier(special_linear_group k)`,
  GEN_TAC THEN REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
  SIMP_TAC[RING_0; RING_1; RING_NEG] THEN CONJ_TAC THEN RING_TAC);;

let RING_MAT2_LOWER_UNIPOTENT_WEYL = prove
 (`!(k:A ring) u.
        u IN ring_carrier k
        ==> ring_mat2 (ring_1 k) (ring_0 k) u (ring_1 k) =
            ring_matrix_mul k
              (ring_mat2 (ring_0 k) (ring_neg k (ring_1 k))
                         (ring_1 k) (ring_0 k))
              (ring_matrix_mul k
                 (ring_mat2 (ring_1 k) (ring_neg k u) (ring_0 k) (ring_1 k))
                 (ring_mat2 (ring_0 k) (ring_1 k)
                            (ring_neg k (ring_1 k)) (ring_0 k)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG; RING_MUL;
               RING_ADD; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID;
               RING_MUL_RID; RING_ADD_LZERO; RING_ADD_RZERO] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
  RING_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Bruhat normal form in SL_2(r): an upper triangular element is         *)
(* [1 a b; 0 1] [a 0; 0 1/a], and an element [a b; c d] with c a unit is     *)
(* [1 a/c; 0 1] [-1/c 0; 0 -c] [0 1; -1 0] [1 d/c; 0 1]. The LDU form: if a  *)
(* is a unit, [a b; c d] = [1 0; c/a 1] [a 0; 0 1/a] [1 b/a; 0 1].           *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_LINEAR_GROUP_MAT2_BRUHAT = prove
 (`!r a b c d:A.
        ring_mat2 a b c d IN group_carrier(special_linear_group r)
        ==> (c = ring_0 r
             ==> ring_mat2 a b c d =
                 ring_matrix_mul r
                   (ring_mat2 (ring_1 r) (ring_mul r a b)
                              (ring_0 r) (ring_1 r))
                   (ring_mat2 a (ring_0 r) (ring_0 r) (ring_inv r a))) /\
            (ring_unit r c
             ==> ring_mat2 a b c d =
                 ring_matrix_mul r
                   (ring_mat2 (ring_1 r) (ring_div r a c)
                              (ring_0 r) (ring_1 r))
                   (ring_matrix_mul r
                     (ring_mat2 (ring_neg r (ring_inv r c)) (ring_0 r)
                                (ring_0 r) (ring_neg r c))
                     (ring_matrix_mul r
                       (ring_mat2 (ring_0 r) (ring_1 r)
                                  (ring_neg r (ring_1 r)) (ring_0 r))
                       (ring_mat2 (ring_1 r) (ring_div r d c)
                                  (ring_0 r) (ring_1 r)))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_SPECIAL_LINEAR_GROUP_MAT2_UPPER]) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    SUBGOAL_THEN
     `ring_inv r a IN ring_carrier r /\
      ring_mul r a (ring_inv r a):A = ring_1 r`
    MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
    SPEC_TAC(`ring_inv r a:A`,`e:A`);
    DISCH_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_SPECIAL_LINEAR_GROUP_MAT2]) THEN
    SUBGOAL_THEN
     `ring_inv r c IN ring_carrier r /\
      ring_mul r c (ring_inv r c):A = ring_1 r`
    MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN SPEC_TAC(`ring_inv r c:A`,`e:A`)] THEN
  GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG; RING_MUL;
               RING_ADD; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID;
               RING_MUL_RID; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL_LNEG;
               RING_MUL_RNEG; RING_NEG_NEG] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
  RING_TAC THEN ASM_REWRITE_TAC[]);;

let SPECIAL_LINEAR_GROUP_MAT2_LDU = prove
 (`!r a b c d:A.
        ring_mat2 a b c d IN group_carrier(special_linear_group r) /\
        ring_unit r a
        ==> ring_mat2 a b c d =
            ring_matrix_mul r
              (ring_mat2 (ring_1 r) (ring_0 r) (ring_div r c a) (ring_1 r))
              (ring_matrix_mul r
                 (ring_mat2 a (ring_0 r) (ring_0 r) (ring_inv r a))
                 (ring_mat2 (ring_1 r) (ring_div r b a)
                            (ring_0 r) (ring_1 r)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv r a IN ring_carrier r /\
    ring_mul r a (ring_inv r a):A = ring_1 r`
  MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN SPEC_TAC(`ring_inv r a:A`,`e:A`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG; RING_MUL;
               RING_ADD; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID;
               RING_MUL_RID; RING_ADD_LZERO; RING_ADD_RZERO] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
  RING_TAC THEN ASM_REWRITE_TAC[]);;
