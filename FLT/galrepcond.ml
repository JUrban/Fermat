(* ========================================================================= *)
(* Local conditions for adic Galois representations. In galrep.ml's form a   *)
(* representation is r : Gal(l/k) -> GL_N(a), with j the ideal of the        *)
(* topology; a place over q is a pair (v,m) with valuation_lies_over l (v,m) *)
(* q, its inertia group is inertia_group(k,l) h (subring_generated l v) m    *)
(* and its decomposition group is decomposition_group(k,l) h (m INTER        *)
(* ring_carrier(ring_of_integers l)). The constants are                      *)
(* galois_rep_unipotent_on_inertia_at (every inertia element has the         *)
(* characteristic polynomial of the identity), galois_rep_ordinary_at and    *)
(* galois_rep_strict_ordinary_at (in rank 2, the basis being a matrix P of   *)
(* unit determinant whose first column spans the line),                      *)
(* galois_rep_ordinary_condition, galois_rep_strict_ordinary_condition and   *)
(* galois_rep_flat_condition (the determinant is cyclotomic at p, the local  *)
(* condition holds at p, and r is unramified at every prime outside S), and  *)
(* deligne_ordinary_shape. All of them pass along a local base change of the *)
(* coefficients (the _BASE_CHANGE theorems) and are invariant under          *)
(* equivalence of representations (the _EQUIV theorems); unramified implies  *)
(* unipotent on inertia, and strict ordinary implies ordinary. Conversely,   *)
(* unramified and unipotent on inertia follow from the same condition for    *)
(* two jointly injective base changes (the _JOINT theorems), unramified also *)
(* from the condition for a jointly injective family                         *)
(* (GALOIS_REP_UNRAMIFIED_AT_POINTS), and both from the condition for the    *)
(* quotients by the powers of j over a local Noetherian ring (the _QUOTIENTS *)
(* theorems).                                                                *)
(*                                                                           *)
(* galois_rep_flat_condition and GALOIS_REP_FLAT_CONDITION_BASE_CHANGE are   *)
(* in FLT/galrepflatcond.ml, which loads this file and flatrep.ml, so        *)
(* that the other conditions load without flatrep.ml.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 38 theorems of this file are kept.  *)

needs "FLT/galrep.ml";;

(* ------------------------------------------------------------------------- *)
(* Lines in a^2 through the first column b0 of a matrix P with unit          *)
(* determinant. A vector w is on the line iff det(b0,w) = 0                  *)
(* (IN_RING_VECTOR_LINE_COLUMN_2). So the line is m-stable iff det(b0,m b0)  *)
(* = 0, and m acts on a^2/line as the scalar z iff two polynomials in the    *)
(* entries of P, m and z vanish (RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR). For  *)
(* a stable line that scalar exists and is unique. As the conditions are     *)
(* polynomial, a ring homomorphism f carries them to the line of f(b0) under *)
(* f(m), and a quotient scalar z' for f(m) is f z for the scalar z of m. The *)
(* matrix image of a unit-determinant matrix has unit determinant            *)
(* (RING_MATRIX_MAP_UNIT_DET), and f commutes with matrix-vector products    *)
(* (RING_MATRIX_VECTOR_MUL_MAP). The first column of c P is c b0             *)
(* (RING_MATRIX_MUL_COLUMN), and conjugation by an invertible c carries the  *)
(* line conditions for m and b0, including the line and quotient scalars, to *)
(* those for c m c^-1 and c b0 (RING_VECTOR_LINE_CONJUGATE).                 *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MAP_UNIT_DET = prove
 (`!(a:R ring) (b:S ring) (f:R->S) (P:R^N^N).
        ring_homomorphism(a,b) f /\ ring_matrix a P /\
        ring_unit a (ring_matrix_det a P)
        ==> ring_matrix b (ring_matrix_map f P) /\
            ring_unit b (ring_matrix_det b (ring_matrix_map f P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `b:S ring`; `f:R->S`; `P:R^N^N`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SMT_TAC[RING_MATRIX_MAP; RING_UNIT_HOMOMORPHIC_IMAGE]);;

let RING_MATRIX_VECTOR_MUL_MAP = prove
 (`!(a:R ring) (b:S ring) (f:R->S) (m:R^N^M) (v:R^N).
        ring_homomorphism(a,b) f /\ ring_matrix a m /\ ring_vector a v
        ==> ring_matrix_vector_mul b (ring_matrix_map f m)
              ((lambda i. f(v$i)):S^N) =
            (lambda i. f(ring_matrix_vector_mul a m v$i))`,
  REWRITE_TAC[ring_matrix; ring_vector] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM th) o
      rand o snd)) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN ASM_SIMP_TAC[]);;

let RING_VECTOR_LAMBDA_SUB_MUL_1 = prove
 (`!(r:A ring) (u:A^N) (x:A^N).
        ring_vector r x
        ==> (lambda i. ring_sub r (u$i) (ring_mul r (ring_1 r) (x$i))):A^N =
            (lambda i. ring_sub r (u$i) (x$i))`,
  SIMP_TAC[ring_vector; CART_EQ; LAMBDA_BETA; RING_MUL_LID]);;

let IN_RING_VECTOR_LINE_COLUMN_2 = prove
 (`!(r:A ring) (P:A^2^2) (v:A^2).
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\ ring_vector r v
        ==> (v IN ring_vector_line r (lambda i. P$i$1) <=>
             ring_sub r (ring_mul r (P$1$1) (v$2)) (ring_mul r (P$2$1) (v$1)) =
             ring_0 r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; ring_vector; DIMINDEX_2; FORALL_1_2;
              FORALL_1_2_2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[ring_matrix_det; DIMINDEX_2; RING_DET_NUMSEG_2] THEN
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[IN_RING_VECTOR_LINE; CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN RING_TAC;
    DISCH_TAC THEN
    EXISTS_TAC `ring_mul r (ring_sub r (ring_mul r ((v:A^2)$1) ((P:A^2^2)$2$2))
                                    (ring_mul r (v$2) (P$1$2))) e` THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
    UNDISCH_TAC `ring_sub r (ring_mul r ((P:A^2^2)$1$1) ((v:A^2)$2))
                            (ring_mul r (P$2$1) (v$1)) = ring_0 r` THEN
    UNDISCH_TAC `ring_mul r (ring_sub r (ring_mul r ((P:A^2^2)$1$1) (P$2$2))
                                        (ring_mul r (P$1$2) (P$2$1))) e =
                 ring_1 r` THEN
    RING_TAC]);;

let RING_VECTOR_LINE_COLUMN_2_STABLE = prove
 (`!(r:A ring) (P:A^2^2) (m:A^2^2).
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
        ring_matrix r m
        ==> (ring_matrix_vector_mul r m (lambda i. P$i$1) IN
             ring_vector_line r (lambda i. P$i$1) <=>
             ring_sub r
              (ring_mul r (P$1$1)
                (ring_add r (ring_mul r (m$2$1) (P$1$1))
                            (ring_mul r (m$2$2) (P$2$1))))
              (ring_mul r (P$2$1)
                (ring_add r (ring_mul r (m$1$1) (P$1$1))
                            (ring_mul r (m$1$2) (P$2$1)))) =
             ring_0 r)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IN_RING_VECTOR_LINE_COLUMN_2;
               RING_VECTOR_MATRIX_VECTOR_MUL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
  SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; LAMBDA_BETA; DIMINDEX_2; ARITH]);;

let RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR = prove
 (`!(r:A ring) (P:A^2^2) (m:A^2^2) z.
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
        ring_matrix r m /\ z IN ring_carrier r
        ==> ((!x:A^2. ring_vector r x
                      ==> ((lambda i. ring_sub r
                                       (ring_matrix_vector_mul r m x$i)
                                       (ring_mul r z (x$i))):A^2) IN
                          ring_vector_line r (lambda i. P$i$1)) <=>
             ring_sub r (ring_mul r (P$1$1) (m$2$1))
                        (ring_mul r (P$2$1) (ring_sub r (m$1$1) z)) =
             ring_0 r /\
             ring_sub r (ring_mul r (P$1$1) (ring_sub r (m$2$2) z))
                        (ring_mul r (P$2$1) (m$1$2)) =
             ring_0 r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(P:A^2^2)$1$1 IN ring_carrier r /\ P$1$2 IN ring_carrier r /\
    P$2$1 IN ring_carrier r /\ P$2$2 IN ring_carrier r /\
    (m:A^2^2)$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
    m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A^2. ring_vector r x
            ==> (((lambda i. ring_sub r
                              (ring_matrix_vector_mul r (m:A^2^2) x$i)
                              (ring_mul r z (x$i))):A^2) IN
                 ring_vector_line r (lambda i. (P:A^2^2)$i$1) <=>
                 ring_add r
                  (ring_mul r (x$1)
                    (ring_sub r (ring_mul r (P$1$1) (m$2$1))
                       (ring_mul r (P$2$1) (ring_sub r (m$1$1) z))))
                  (ring_mul r (x$2)
                    (ring_sub r (ring_mul r (P$1$1) (ring_sub r (m$2$2) z))
                       (ring_mul r (P$2$1) (m$1$2)))) = ring_0 r)`
  (fun th -> SIMP_TAC[th]) THENL
   [X_GEN_TAC `x:A^2` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) IN_RING_VECTOR_LINE_COLUMN_2 o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SIMP_TAC[ring_vector; LAMBDA_BETA; RING_SUB; RING_MUL] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
      ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_MATRIX_VECTOR_MUL_COMPONENT;
                   RING_SUM];
      DISCH_THEN SUBST1_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector; DIMINDEX_2; FORALL_1_2]) THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH;
             RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
    ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_mul r ((P:A^2^2)$1$1) ((m:A^2^2)$2$1))
               (ring_mul r (P$2$1) (ring_sub r (m$1$1) z)) IN
    ring_carrier r /\
    ring_sub r (ring_mul r (P$1$1) (ring_sub r (m$2$2) z))
               (ring_mul r (P$2$1) (m$1$2)) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(fun th ->
      MP_TAC(SPEC `(lambda i. if i = 1 then ring_1 r else ring_0 r):A^2`
                  th) THEN
      MP_TAC(SPEC `(lambda i. if i = 1 then ring_0 r else ring_1 r):A^2`
                  th)) THEN
    REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_0; RING_1] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_LID; RING_ADD_LZERO;
                 RING_ADD_RZERO];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_0]]);;

let RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_UNIQUE = prove
 (`!(r:A ring) (P:A^2^2) (m:A^2^2) z1 z2.
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
        ring_matrix r m /\ z1 IN ring_carrier r /\ z2 IN ring_carrier r /\
        (!x:A^2. ring_vector r x
                 ==> ((lambda i. ring_sub r (ring_matrix_vector_mul r m x$i)
                                            (ring_mul r z1 (x$i))):A^2) IN
                     ring_vector_line r (lambda i. P$i$1)) /\
        (!x:A^2. ring_vector r x
                 ==> ((lambda i. ring_sub r (ring_matrix_vector_mul r m x$i)
                                            (ring_mul r z2 (x$i))):A^2) IN
                     ring_vector_line r (lambda i. P$i$1))
        ==> z1 = z2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A^2^2`; `m:A^2^2`; `z1:A`]
    RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A^2^2`; `m:A^2^2`; `z2:A`]
    RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
  UNDISCH_TAC `ring_unit r (ring_matrix_det r (P:A^2^2))` THEN
  ASM_SIMP_TAC[ring_matrix_det; DIMINDEX_2; RING_DET_NUMSEG_2] THEN
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  RING_TAC);;

let RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_EXISTS = prove
 (`!(r:A ring) (P:A^2^2) (m:A^2^2).
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
        ring_matrix r m /\
        ring_matrix_vector_mul r m (lambda i. P$i$1) IN
        ring_vector_line r (lambda i. P$i$1)
        ==> ?z. z IN ring_carrier r /\
                !x:A^2. ring_vector r x
                        ==> ((lambda i. ring_sub r
                                         (ring_matrix_vector_mul r m x$i)
                                         (ring_mul r z (x$i))):A^2) IN
                            ring_vector_line r (lambda i. P$i$1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_matrix_vector_mul r (m:A^2^2) (lambda i. (P:A^2^2)$i$1) IN
               ring_vector_line r (lambda i. P$i$1)` THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_STABLE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(P:A^2^2)$1$1 IN ring_carrier r /\ P$1$2 IN ring_carrier r /\
    P$2$1 IN ring_carrier r /\ P$2$2 IN ring_carrier r /\
    (m:A^2^2)$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
    m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?e. e IN ring_carrier r /\
        ring_mul r (ring_sub r (ring_mul r ((P:A^2^2)$1$1) (P$2$2))
                               (ring_mul r (P$1$2) (P$2$1))) e = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit r (ring_matrix_det r (P:A^2^2))` THEN
    ASM_SIMP_TAC[ring_matrix_det; DIMINDEX_2; RING_DET_NUMSEG_2] THEN
    SIMP_TAC[ring_unit];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul r
     (ring_sub r
       (ring_mul r ((P:A^2^2)$1$1)
         (ring_add r (ring_mul r ((m:A^2^2)$2$1) (P$1$2))
                     (ring_mul r (m$2$2) (P$2$2))))
       (ring_mul r (P$2$1)
         (ring_add r (ring_mul r (m$1$1) (P$1$2))
                     (ring_mul r (m$1$2) (P$2$2))))) e` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM (CONV_TAC o GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 6)
      [RING_MUL; RING_SUB; RING_ADD];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR] THEN
  CONJ_TAC THEN RING_TAC);;

let RING_VECTOR_LINE_COLUMN_2_STABLE_MAP = prove
 (`!(a:R ring) (b:S ring) (f:R->S) (P:R^2^2) (m:R^2^2).
        ring_homomorphism(a,b) f /\
        ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
        ring_matrix a m /\
        ring_matrix_vector_mul a m (lambda i. P$i$1) IN
        ring_vector_line a (lambda i. P$i$1)
        ==> ring_matrix_vector_mul b (ring_matrix_map f m)
              (lambda i. ring_matrix_map f P$i$1) IN
            ring_vector_line b (lambda i. ring_matrix_map f P$i$1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix b (ring_matrix_map (f:R->S) (P:R^2^2)) /\
    ring_unit b (ring_matrix_det b (ring_matrix_map f P)) /\
    ring_matrix b (ring_matrix_map f (m:R^2^2))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_MAP_UNIT_DET; RING_MATRIX_MAP]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_STABLE] THEN
  UNDISCH_TAC
   `ring_matrix_vector_mul a (m:R^2^2) (lambda i. (P:R^2^2)$i$1) IN
    ring_vector_line a (lambda i. P$i$1)` THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_STABLE] THEN
  DISCH_THEN(MP_TAC o AP_TERM `f:R->S`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  FIRST_ASSUM(fun th ->
    ASM (CONV_TAC o GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 6)
     [MATCH_MP RING_HOMOMORPHISM_SUB th; MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_ADD th; MATCH_MP RING_HOMOMORPHISM_0 th;
      RING_SUB; RING_MUL; RING_ADD]));;

let RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_MAP = prove
 (`!(a:R ring) (b:S ring) (f:R->S) (P:R^2^2) (m:R^2^2) z.
        ring_homomorphism(a,b) f /\
        ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
        ring_matrix a m /\ z IN ring_carrier a /\
        (!x:R^2. ring_vector a x
                 ==> ((lambda i. ring_sub a (ring_matrix_vector_mul a m x$i)
                                            (ring_mul a z (x$i))):R^2) IN
                     ring_vector_line a (lambda i. P$i$1))
        ==> !y:S^2. ring_vector b y
                    ==> ((lambda i. ring_sub b
                                     (ring_matrix_vector_mul b
                                       (ring_matrix_map f m) y$i)
                                     (ring_mul b (f z) (y$i))):S^2) IN
                        ring_vector_line b
                          (lambda i. ring_matrix_map f P$i$1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix b (ring_matrix_map (f:R->S) (P:R^2^2)) /\
    ring_unit b (ring_matrix_det b (ring_matrix_map f P)) /\
    ring_matrix b (ring_matrix_map f (m:R^2^2)) /\
    f z IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_MAP_UNIT_DET; RING_MATRIX_MAP;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR] THEN
  DISCH_THEN(CONJUNCTS_THEN (MP_TAC o AP_TERM `f:R->S`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  FIRST_ASSUM(fun th ->
    ASM (CONV_TAC o GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 6)
     [MATCH_MP RING_HOMOMORPHISM_SUB th; MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_ADD th; MATCH_MP RING_HOMOMORPHISM_0 th;
      RING_SUB; RING_MUL; RING_ADD]));;

let RING_VECTOR_LINE_COLUMN_2_SUB_1_MAP = prove
 (`!(a:R ring) (b:S ring) (f:R->S) (P:R^2^2) (m:R^2^2).
        ring_homomorphism(a,b) f /\
        ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
        ring_matrix a m /\
        (!x:R^2. ring_vector a x
                 ==> ((lambda i. ring_sub a (ring_matrix_vector_mul a m x$i)
                                            (x$i)):R^2) IN
                     ring_vector_line a (lambda i. P$i$1))
        ==> !y:S^2. ring_vector b y
                    ==> ((lambda i. ring_sub b
                                     (ring_matrix_vector_mul b
                                       (ring_matrix_map f m) y$i)
                                     (y$i)):S^2) IN
                        ring_vector_line b
                          (lambda i. ring_matrix_map f P$i$1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `b:S ring`; `f:R->S`; `P:R^2^2`; `m:R^2^2`;
                 `ring_1 a:R`] RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_MAP) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB_MUL_1; RING_1]);;

let RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_LIFT = prove
 (`!(a:R ring) (b:S ring) (f:R->S) (P:R^2^2) (m:R^2^2) z'.
        ring_homomorphism(a,b) f /\
        ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
        ring_matrix a m /\
        ring_matrix_vector_mul a m (lambda i. P$i$1) IN
        ring_vector_line a (lambda i. P$i$1) /\
        z' IN ring_carrier b /\
        (!y:S^2. ring_vector b y
                 ==> ((lambda i. ring_sub b
                                  (ring_matrix_vector_mul b
                                    (ring_matrix_map f m) y$i)
                                  (ring_mul b z' (y$i))):S^2) IN
                     ring_vector_line b (lambda i. ring_matrix_map f P$i$1))
        ==> ?z. z IN ring_carrier a /\
                (!x:R^2. ring_vector a x
                         ==> ((lambda i. ring_sub a
                                          (ring_matrix_vector_mul a m x$i)
                                          (ring_mul a z (x$i))):R^2) IN
                             ring_vector_line a (lambda i. P$i$1)) /\
                f z = z'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `P:R^2^2`; `m:R^2^2`]
    RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:R` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`b:S ring`; `ring_matrix_map (f:R->S) (P:R^2^2)`;
    `ring_matrix_map (f:R->S) (m:R^2^2)`] THEN
  SUBGOAL_THEN
   `ring_matrix b (ring_matrix_map (f:R->S) (P:R^2^2)) /\
    ring_unit b (ring_matrix_det b (ring_matrix_map f P)) /\
    ring_matrix b (ring_matrix_map f (m:R^2^2)) /\
    f z IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_MAP_UNIT_DET; RING_MATRIX_MAP;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_MAP THEN
  EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[]);;

let RING_MATRIX_MUL_COLUMN = prove
 (`!(a:A ring) (c:A^N^N) (P:A^N^N) j.
        1 <= j /\ j <= dimindex(:N)
        ==> ((lambda i. (ring_matrix_mul a c P)$i$j):A^N) =
            ring_matrix_vector_mul a c (lambda i. P$i$j)`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MUL_COMPONENT;
           RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  SIMP_TAC[IN_NUMSEG; LAMBDA_BETA]);;

let RING_VECTOR_LINE_CONJUGATE = prove
 (`!(a:A ring) (c:A^N^N) (m:A^N^N) m' (w:A^N).
        c IN group_carrier(general_linear_group a) /\ ring_matrix a m /\
        m' = ring_matrix_mul a c (ring_matrix_mul a m (ring_matrix_inv a c)) /\
        ring_vector a w
        ==> (ring_matrix_vector_mul a m w IN ring_vector_line a w
             ==> ring_matrix_vector_mul a m' (ring_matrix_vector_mul a c w) IN
                 ring_vector_line a (ring_matrix_vector_mul a c w)) /\
            (!x. x IN ring_carrier a /\
                 ring_matrix_vector_mul a m w = (lambda i. ring_mul a x (w$i))
                 ==> ring_matrix_vector_mul a m'
                       (ring_matrix_vector_mul a c w) =
                     (lambda i. ring_mul a x
                                  ((ring_matrix_vector_mul a c w)$i))) /\
            ((!y. ring_vector a y
                  ==> ((lambda i. ring_sub a (ring_matrix_vector_mul a m y$i)
                                    (y$i)):A^N) IN
                      ring_vector_line a w)
             ==> (!x. ring_vector a x
                      ==> ((lambda i. ring_sub a
                              (ring_matrix_vector_mul a m' x$i)
                              (x$i)):A^N) IN
                          ring_vector_line a (ring_matrix_vector_mul a c w))) /\
            (!z. z IN ring_carrier a /\
                 (!y. ring_vector a y
                      ==> ((lambda i. ring_sub a
                              (ring_matrix_vector_mul a m y$i)
                              (ring_mul a z (y$i))):A^N) IN
                          ring_vector_line a w)
                 ==> (!x. ring_vector a x
                          ==> ((lambda i. ring_sub a
                                  (ring_matrix_vector_mul a m' x$i)
                                  (ring_mul a z (x$i))):A^N) IN
                              ring_vector_line a
                               (ring_matrix_vector_mul a c w)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix a (ring_matrix_inv a (c:A^N^N))` ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A^N. ring_vector a y
            ==> ring_matrix_vector_mul a (m':A^N^N)
                  (ring_matrix_vector_mul a (c:A^N^N) y) =
                ring_matrix_vector_mul a c
                  (ring_matrix_vector_mul a (m:A^N^N) y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A^N` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_MUL;
                 RING_VECTOR_MATRIX_VECTOR_MUL] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_MUL_LINV;
                 RING_MATRIX_VECTOR_MUL_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `m':A^N^N`)) THEN
  SUBGOAL_THEN
   `!x:A^N. ring_vector a x
            ==> ?y. ring_vector a y /\ x = ring_matrix_vector_mul a (c:A^N^N) y`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A^N` THEN DISCH_TAC THEN
    EXISTS_TAC
     `ring_matrix_vector_mul a (ring_matrix_inv a (c:A^N^N)) (x:A^N)` THEN
    REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_MUL_RINV;
                 RING_MATRIX_VECTOR_MUL_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:A^N. u IN ring_vector_line a (w:A^N)
            ==> ring_matrix_vector_mul a (c:A^N^N) u IN
                ring_vector_line a (ring_matrix_vector_mul a (c:A^N^N) w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:A^N` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:A ring`; `c:A^N^N`; `w:A^N`] RING_VECTOR_LINE_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z y:A^N. z IN ring_carrier a /\ ring_vector a y
              ==> ((lambda i. ring_sub a
                      (ring_matrix_vector_mul a (m':A^N^N)
                        (ring_matrix_vector_mul a (c:A^N^N) y)$i)
                      (ring_mul a z
                         ((ring_matrix_vector_mul a (c:A^N^N) y)$i))):A^N) =
                  ring_matrix_vector_mul a (c:A^N^N)
                   (lambda i. ring_sub a
                                (ring_matrix_vector_mul a (m:A^N^N) y$i)
                                (ring_mul a z (y$i)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `((lambda i. ring_sub a (ring_matrix_vector_mul a (m:A^N^N) y$i)
                             (ring_mul a z ((y:A^N)$i))):A^N) =
      (lambda i. ring_sub a (ring_matrix_vector_mul a (m:A^N^N) y$i)
                            (((lambda i. ring_mul a z (y$i)):A^N)$i))`
    SUBST1_TAC THENL [SIMP_TAC[CART_EQ; LAMBDA_BETA]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_vector a ((lambda i. ring_mul a z ((y:A^N)$i)):A^N)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_vector a (y:A^N)` THEN
      ASM_SIMP_TAC[ring_vector; LAMBDA_BETA; RING_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SUB; RING_VECTOR_MATRIX_VECTOR_MUL;
                 RING_MATRIX_VECTOR_MUL_LMUL] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_LMUL];
    DISCH_TAC THEN X_GEN_TAC `x:A^N` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `ring_vector a (x:A^N)`) o
      SPEC `x:A^N` o check (fun th ->
      try let _,bd = dest_forall(concl th) in is_exists(rand bd)
      with Failure _ -> false)) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A^N`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_SUB;
                 RING_VECTOR_MATRIX_VECTOR_MUL];
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `ring_vector a (x:A^N)`) o
      SPEC `x:A^N` o check (fun th ->
      try let _,bd = dest_forall(concl th) in is_exists(rand bd)
      with Failure _ -> false)) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A^N`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Unramified at q from base changes (galrep.ml's galois_rep_unramified_at). *)
(* Ring homomorphisms f1 and f2 on a are jointly injective when f1 x = 0 and *)
(* f2 x = 0 only for x = 0; then f1 x = f1 y and f2 x = f2 y give x = y      *)
(* (RING_HOMOMORPHISM_JOINT_EQ), and likewise for a jointly injective family *)
(* of homomorphisms f i, i IN t (RING_HOMOMORPHISM_POINTS_EQ). Over a local  *)
(* Noetherian ring, elements with the same cosets modulo every power j^(m+1) *)
(* of a proper ideal are equal, by the Krull intersection theorem            *)
(* (RING_COSET_IDEAL_POW_EQ).                                                *)
(* Applied to the entries of r(g) and of the identity, they make r           *)
(* unramified at q when it is so after two jointly injective base changes    *)
(* (GALOIS_REP_UNRAMIFIED_AT_JOINT), after each base change of a jointly     *)
(* injective family (GALOIS_REP_UNRAMIFIED_AT_POINTS), or modulo every power *)
(* of j (GALOIS_REP_UNRAMIFIED_AT_QUOTIENTS).                                *)
(* If r modulo an ideal J is unramified at q, the entries of r(g) - 1 lie in *)
(* J for every g in an inertia group at a place over q                       *)
(* (GALOIS_REP_UNRAMIFIED_AT_QUOTIENT_ENTRIES).                              *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_JOINT_EQ = prove
 (`!(a:R ring) (b1:S ring) (f1:R->S) (b2:T ring) (f2:R->T) x y.
        ring_homomorphism(a,b1) f1 /\ ring_homomorphism(a,b2) f2 /\
        (!z. z IN ring_carrier a /\ f1 z = ring_0 b1 /\ f2 z = ring_0 b2
             ==> z = ring_0 a) /\
        x IN ring_carrier a /\ y IN ring_carrier a /\
        f1 x = f1 y /\ f2 x = f2 y
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_sub a x y = ring_0 (a:R ring)` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB] THEN
    MP_TAC(ISPECL [`a:R ring`; `b1:S ring`; `f1:R->S`]
      RING_HOMOMORPHISM_SUB) THEN
    MP_TAC(ISPECL [`a:R ring`; `b2:T ring`; `f2:R->T`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SMT_TAC[RING_SUB_REFL; RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SIMP_TAC[RING_SUB_EQ_0]]);;

let RING_COSET_IDEAL_POW_EQ = prove
 (`!(a:R ring) j x y.
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        x IN ring_carrier a /\ y IN ring_carrier a /\
        (!m. ring_coset a (ideal_pow a j (m + 1)) x =
             ring_coset a (ideal_pow a j (m + 1)) y)
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_sub a x y IN {ring_0 (a:R ring)}` MP_TAC THENL
   [MP_TAC(ISPECL [`a:R ring`; `j:R->bool`] KRULL_INTERSECTION_RING_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    X_GEN_TAC `n:num` THEN
    STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THENL
     [ASM_SIMP_TAC[IDEAL_POW_0; RING_SUB]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n':num`) THEN
    REWRITE_TAC[ADD1] THEN
    ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_POW];
    ASM_SIMP_TAC[IN_SING; RING_SUB_EQ_0]]);;

let GALOIS_REP_UNRAMIFIED_AT_JOINT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (b1:S ring) (f1:R->S)
    (b2:T ring) (f2:R->T) (r:(B->B)->R^N^N) q.
        ring_homomorphism(a,b1) f1 /\ ring_homomorphism(a,b2) f2 /\
        (!x. x IN ring_carrier a /\ f1 x = ring_0 b1 /\ f2 x = ring_0 b2
             ==> x = ring_0 a) /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_unramified_at (k,l) h (general_linear_group b1)
          (\g. ring_matrix_map f1 (r g)) q /\
        galois_rep_unramified_at (k,l) h (general_linear_group b2)
          (\g. ring_matrix_map f2 (r g)) q
        ==> galois_rep_unramified_at (k,l) h (general_linear_group a) r q`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_unramified_at; GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`; `g:B->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix a ((r:(B->B)->R^N^N) g)` ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(g:B->B) IN group_carrier
        (inertia_group(k:A ring,l:B ring) h (subring_generated l v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`; `g:B->B`] o
    check (fun th -> is_forall(concl th) &&
                     can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "inertia_group")) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_1
   (ASSUME `ring_homomorphism(a:R ring,b1:S ring) f1`))] THEN
  REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_1
   (ASSUME `ring_homomorphism(a:R ring,b2:T ring) f2`))] THEN
  MP_TAC(ISPEC `a:R ring` RING_MATRIX_1) THEN
  UNDISCH_TAC `ring_matrix a ((r:(B->B)->R^N^N) g)` THEN
  REWRITE_TAC[ring_matrix] THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN
  REPEAT DISCH_TAC THEN
  X_GEN_TAC `n1:num` THEN DISCH_TAC THEN X_GEN_TAC `n2:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_JOINT_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`a:R ring`; `b1:S ring`; `f1:R->S`; `b2:T ring`; `f2:R->T`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Unipotent on inertia at q: each inertia element at a place over q has the *)
(* characteristic polynomial of the identity. Unramified at q implies it     *)
(* (GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_OF_UNRAMIFIED_AT), and it is          *)
(* preserved by base change (GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_BASE_CHANGE; *)
(* RING_MATRIX_CHARPOLY_MAP). It depends only on the characteristic          *)
(* polynomials on G (GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_CHARPOLY_EQ), so it  *)
(* is invariant under equivalence (GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_EQUIV; *)
(* GALOIS_REP_EQUIV_CHARPOLY), and, comparing coefficients with              *)
(* RING_HOMOMORPHISM_JOINT_EQ and RING_COSET_IDEAL_POW_EQ, it follows from   *)
(* unipotence for two jointly injective base changes                         *)
(* (GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_JOINT) and for the quotients by the   *)
(* powers of j (GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_QUOTIENTS).               *)
(* ------------------------------------------------------------------------- *)

let galois_rep_unipotent_on_inertia_at = new_definition
 `galois_rep_unipotent_on_inertia_at (k:A ring,l:B ring) (h:A->B) (a:R ring)
                                     (r:(B->B)->R^N^N) q <=>
        !v m g. valuation_lies_over l (v,m) q /\
                g IN group_carrier
                      (inertia_group(k,l) h (subring_generated l v) m)
                ==> ring_matrix_charpoly a (r g) =
                    ring_matrix_charpoly a (ring_matrix_1 a:R^N^N)`;;

let GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_OF_UNRAMIFIED_AT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r:(B->B)->R^N^N) q.
        galois_rep_unramified_at (k,l) h (general_linear_group a) r q
        ==> galois_rep_unipotent_on_inertia_at (k,l) h a r q`,
  REWRITE_TAC[galois_rep_unramified_at; galois_rep_unipotent_on_inertia_at;
              GENERAL_LINEAR_GROUP] THEN
  MESON_TAC[]);;

let GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (b:S ring) (f:R->S)
    (r:(B->B)->R^N^N) q.
        ring_homomorphism(a,b) f /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_unipotent_on_inertia_at (k,l) h a r q
        ==> galois_rep_unipotent_on_inertia_at (k,l) h b
              (\g. ring_matrix_map f (r g)) q`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_unipotent_on_inertia_at] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`; `g:B->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:B->B) IN group_carrier(galois_group(k:A ring,l:B ring)
    (h:A->B))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(g:B->B) IN group_carrier
      (inertia_group(k:A ring,l:B ring) (h:A->B) (subring_generated l
        (v:B->bool))
        (m:B->bool))` THEN
    REWRITE_TAC[inertia_group] THEN
    MATCH_MP_TAC(SET_RULE `(s:(B->B)->bool) SUBSET t ==> x IN s ==>
      x IN t`) THEN
    REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (a:R ring) ((r:(B->B)->R^N^N) g)` ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(k:A ring,l:B ring) (h:A->B)` THEN
      ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_CHARPOLY_MAP] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`; `g:B->B`] o
    check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_1 th)]) THEN
  ASM_SIMP_TAC[RING_MATRIX_CHARPOLY_MAP; RING_MATRIX_1]);;

let GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_CHARPOLY_EQ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r1:(B->B)->R^N^N)
    (r2:(B->B)->R^N^N) q.
        (!g. g IN group_carrier(galois_group(k,l) h)
             ==> ring_matrix_charpoly a (r1 g) = ring_matrix_charpoly a (r2 g))
        ==> (galois_rep_unipotent_on_inertia_at (k,l) h a r1 q <=>
             galois_rep_unipotent_on_inertia_at (k,l) h a r2 q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[galois_rep_unipotent_on_inertia_at] THEN
  SUBGOAL_THEN
   `!v m g. g IN group_carrier
                  (inertia_group(k,l) h (subring_generated l v) m)
            ==> g IN group_carrier(galois_group(k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [REWRITE_TAC[inertia_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ASM_MESON_TAC[]]);;

let GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_EQUIV = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r1:(B->B)->R^N^N) r2 q.
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        galois_rep_equiv (k,l) h a r1 r2 /\
        galois_rep_unipotent_on_inertia_at (k,l) h a r1 q
        ==> galois_rep_unipotent_on_inertia_at (k,l) h a r2 q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:R ring`;
                 `r1:(B->B)->R^N^N`; `r2:(B->B)->R^N^N`; `q:num`]
    GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_CHARPOLY_EQ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GALOIS_REP_EQUIV_CHARPOLY]; ASM_MESON_TAC[]]);;

let GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_JOINT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (b1:S ring) (f1:R->S)
    (b2:T ring) (f2:R->T) (r:(B->B)->R^N^N) q.
        ring_homomorphism(a,b1) f1 /\ ring_homomorphism(a,b2) f2 /\
        (!x. x IN ring_carrier a /\ f1 x = ring_0 b1 /\ f2 x = ring_0 b2
             ==> x = ring_0 a) /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_unipotent_on_inertia_at (k,l) h b1
          (\g. ring_matrix_map f1 (r g)) q /\
        galois_rep_unipotent_on_inertia_at (k,l) h b2
          (\g. ring_matrix_map f2 (r g)) q
        ==> galois_rep_unipotent_on_inertia_at (k,l) h a r q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_unipotent_on_inertia_at] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`; `g:B->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix a ((r:(B->B)->R^N^N) g)` ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(g:B->B) IN group_carrier
        (inertia_group(k:A ring,l:B ring) h (subring_generated l v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:R^N^N) (u:1->num). ring_matrix_charpoly a x u IN ring_carrier a`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `1..dimindex(:N)`; `\i j. (x:R^N^N)$i$j`]
      RING_CHARPOLY) THEN
    REWRITE_TAC[ring_matrix_charpoly; POLY_RING; IN_ELIM_THM;
                ring_polynomial; ring_powerseries] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`; `g:B->B`] o
    check (fun th -> is_forall(concl th) &&
                     can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "inertia_group")) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_1
   (ASSUME `ring_homomorphism(a:R ring,b1:S ring) f1`))] THEN
  REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_1
   (ASSUME `ring_homomorphism(a:R ring,b2:T ring) f2`))] THEN
  ASM_SIMP_TAC[RING_MATRIX_CHARPOLY_MAP; RING_MATRIX_1] THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN REPEAT DISCH_TAC THEN
  X_GEN_TAC `u:1->num` THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_JOINT_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`a:R ring`; `b1:S ring`; `f1:R->S`; `b2:T ring`; `f2:R->T`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Ordinary and strict ordinary at p, in the basis form. At each place over  *)
(* p some basis P has its first-column line stable under the decomposition   *)
(* group, with inertia trivial on the quotient. Strict ordinary adds p IN j  *)
(* and, for each decomposition element g, line and quotient scalars x and z  *)
(* with x - c z IN (p^n) whenever g acts on the p^n-th roots of unity as y   *)
(* |-> y^c; it implies ordinary                                              *)
(* (GALOIS_REP_STRICT_ORDINARY_AT_IMP_ORDINARY_AT).                          *)
(* Base change along a ring homomorphism f uses the basis f(P)               *)
(* (GALOIS_REP_ORDINARY_LINE_BASE_CHANGE;                                    *)
(* GALOIS_REP_ORDINARY_AT_BASE_CHANGE); strict ordinary also needs IMAGE f j *)
(* SUBSET j' (GALOIS_REP_STRICT_ORDINARY_AT_BASE_CHANGE).                    *)
(* For an equivalence r2 = c r1 c^-1 the basis c P serves, with the same     *)
(* scalars (GALOIS_REP_ORDINARY_AT_EQUIV;                                    *)
(* GALOIS_REP_STRICT_ORDINARY_AT_EQUIV).                                     *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ORDINARY_LINE_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (b:S ring) (f:R->S)
    (r:(B->B)->R^2^2) v m (P:R^2^2).
        ring_homomorphism(a,b) f /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
        (!g. g IN group_carrier
                   (decomposition_group(k,l) h
                     (m INTER ring_carrier(ring_of_integers l)))
             ==> ring_matrix_vector_mul a (r g) (lambda i. P$i$1) IN
                 ring_vector_line a (lambda i. P$i$1)) /\
        (!g x. g IN group_carrier
                     (inertia_group(k,l) h (subring_generated l v) m) /\
               ring_vector a x
               ==> ((lambda i. ring_sub a (ring_matrix_vector_mul a (r g) x$i)
                                          (x$i)):R^2) IN
                   ring_vector_line a (lambda i. P$i$1))
        ==> ring_matrix b (ring_matrix_map f P) /\
            ring_unit b (ring_matrix_det b (ring_matrix_map f P)) /\
            (!g. g IN group_carrier
                       (decomposition_group(k,l) h
                         (m INTER ring_carrier(ring_of_integers l)))
                 ==> ring_matrix_vector_mul b (ring_matrix_map f (r g))
                       (lambda i. ring_matrix_map f P$i$1) IN
                     ring_vector_line b (lambda i. ring_matrix_map f P$i$1)) /\
            (!g y. g IN group_carrier
                         (inertia_group(k,l) h (subring_generated l v) m) /\
                   ring_vector b y
                   ==> ((lambda i. ring_sub b
                                    (ring_matrix_vector_mul b
                                      (ring_matrix_map f (r g)) y$i)
                                    (y$i)):S^2) IN
                       ring_vector_line b
                         (lambda i. ring_matrix_map f P$i$1)) /\
            (!g z. g IN group_carrier
                         (decomposition_group(k,l) h
                           (m INTER ring_carrier(ring_of_integers l))) /\
                   z IN ring_carrier a /\
                   (!x. ring_vector a x
                        ==> ((lambda i. ring_sub a
                                         (ring_matrix_vector_mul a (r g) x$i)
                                         (ring_mul a z (x$i))):R^2) IN
                            ring_vector_line a (lambda i. P$i$1))
                   ==> !y. ring_vector b y
                           ==> ((lambda i. ring_sub b
                                            (ring_matrix_vector_mul b
                                              (ring_matrix_map f (r g)) y$i)
                                            (ring_mul b (f z) (y$i))):S^2) IN
                               ring_vector_line b
                                 (lambda i. ring_matrix_map f P$i$1)) /\
            (!g z'. g IN group_carrier
                          (decomposition_group(k,l) h
                            (m INTER ring_carrier(ring_of_integers l))) /\
                    z' IN ring_carrier b /\
                    (!y. ring_vector b y
                         ==> ((lambda i. ring_sub b
                                          (ring_matrix_vector_mul b
                                            (ring_matrix_map f (r g)) y$i)
                                          (ring_mul b z' (y$i))):S^2) IN
                             ring_vector_line b
                               (lambda i. ring_matrix_map f P$i$1))
                    ==> ?z. z IN ring_carrier a /\
                            (!x. ring_vector a x
                                 ==> ((lambda i. ring_sub a
                                         (ring_matrix_vector_mul a (r g) x$i)
                                         (ring_mul a z (x$i))):R^2) IN
                                     ring_vector_line a (lambda i. P$i$1)) /\
                            f z = z')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
                (m INTER ring_carrier(ring_of_integers l))) \/
        g IN group_carrier(inertia_group(k,l) h (subring_generated l v) m)
        ==> ring_matrix (a:R ring) ((r:(B->B)->R^2^2) g)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(k:A ring,l:B ring) (h:A->B)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    REWRITE_TAC[decomposition_group; inertia_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `b:S ring`; `f:R->S`; `P:R^2^2`]
    RING_MATRIX_MAP_UNIT_DET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_VECTOR_LINE_COLUMN_2_STABLE_MAP THEN
    EXISTS_TAC `a:R ring` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `g:B->B` THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    DISCH_TAC THEN MATCH_MP_TAC RING_VECTOR_LINE_COLUMN_2_SUB_1_MAP THEN
    EXISTS_TAC `a:R ring` THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_MAP THEN
    EXISTS_TAC `a:R ring` THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_LIFT THEN
    EXISTS_TAC `b:S ring` THEN ASM_SIMP_TAC[]]);;

let galois_rep_ordinary_at = new_definition
 `galois_rep_ordinary_at (k:A ring,l:B ring) (h:A->B) (a:R ring)
                         (r:(B->B)->R^2^2) p <=>
        !v m. valuation_lies_over l (v,m) p
              ==> ?P:R^2^2.
                   ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
                   (!g. g IN group_carrier
                              (decomposition_group(k,l) h
                                (m INTER ring_carrier(ring_of_integers l)))
                        ==> ring_matrix_vector_mul a (r g) (lambda i. P$i$1) IN
                            ring_vector_line a (lambda i. P$i$1)) /\
                   (!g x. g IN group_carrier
                                (inertia_group(k,l) h (subring_generated l v)
                                   m) /\
                          ring_vector a x
                          ==> ((lambda i. ring_sub a
                                  (ring_matrix_vector_mul a (r g) x$i)
                                  (x$i)):R^2) IN
                              ring_vector_line a (lambda i. P$i$1))`;;

let galois_rep_strict_ordinary_at = new_definition
 `galois_rep_strict_ordinary_at (k:A ring,l:B ring) (h:A->B) (a:R ring) j
                                (r:(B->B)->R^2^2) p <=>
        ring_of_num a p IN j /\
        !v m. valuation_lies_over l (v,m) p
              ==> ?P:R^2^2.
                   ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
                   (!g. g IN group_carrier
                              (decomposition_group(k,l) h
                                (m INTER ring_carrier(ring_of_integers l)))
                        ==> ring_matrix_vector_mul a (r g) (lambda i. P$i$1) IN
                            ring_vector_line a (lambda i. P$i$1)) /\
                   (!g x. g IN group_carrier
                                (inertia_group(k,l) h (subring_generated l v)
                                   m) /\
                          ring_vector a x
                          ==> ((lambda i. ring_sub a
                                  (ring_matrix_vector_mul a (r g) x$i)
                                  (x$i)):R^2) IN
                              ring_vector_line a (lambda i. P$i$1)) /\
                   (!g. g IN group_carrier
                              (decomposition_group(k,l) h
                                (m INTER ring_carrier(ring_of_integers l)))
                        ==> ?x z. x IN ring_carrier a /\ z IN ring_carrier a /\
                                  ring_matrix_vector_mul a (r g)
                                    (lambda i. P$i$1) =
                                  (lambda i. ring_mul a x (P$i$1)) /\
                                  (!w. ring_vector a w
                                       ==> ((lambda i. ring_sub a
                                               (ring_matrix_vector_mul a (r g)
                                                  w$i)
                                               (ring_mul a z (w$i))):R^2) IN
                                           ring_vector_line a
                                             (lambda i. P$i$1)) /\
                                  (!n c. (!y. y IN ring_carrier l /\
                                              ring_pow l y (p EXP n) =
                                              ring_1 l
                                              ==> g y = ring_pow l y c)
                                         ==> ring_sub a x
                                               (ring_mul a (ring_of_num a c) z)
                                             IN ideal_generated a
                                                 {ring_of_num a (p EXP n)}))`;;

let GALOIS_REP_STRICT_ORDINARY_AT_IMP_ORDINARY_AT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r:(B->B)->R^2^2) p.
        galois_rep_strict_ordinary_at (k,l) h a j r p
        ==> galois_rep_ordinary_at (k,l) h a r p`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_strict_ordinary_at; galois_rep_ordinary_at] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`v:B->bool`; `m:B->bool`] (CONJUNCT2 th))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

let GALOIS_REP_ORDINARY_AT_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (b:S ring) (f:R->S)
    (r:(B->B)->R^2^2) p.
        ring_homomorphism(a,b) f /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_ordinary_at (k,l) h a r p
        ==> galois_rep_ordinary_at (k,l) h b (\g. ring_matrix_map f (r g)) p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_ordinary_at] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:R^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_matrix_map (f:R->S) (P:R^2^2)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:R ring`; `b:S ring`;
                 `f:R->S`; `r:(B->B)->R^2^2`; `v:B->bool`; `m:B->bool`;
                 `P:R^2^2`] GALOIS_REP_ORDINARY_LINE_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let GALOIS_REP_STRICT_ORDINARY_AT_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (b:S ring) j' (f:R->S)
    (r:(B->B)->R^2^2) p.
        ring_homomorphism(a,b) f /\ IMAGE f j SUBSET j' /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_strict_ordinary_at (k,l) h a j r p
        ==> galois_rep_strict_ordinary_at (k,l) h b j'
              (\g. ring_matrix_map f (r g)) p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_strict_ordinary_at] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:R^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_matrix_map (f:R->S) (P:R^2^2)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:R ring`; `b:S ring`;
                 `f:R->S`; `r:(B->B)->R^2^2`; `v:B->bool`; `m:B->bool`;
                 `P:R^2^2`] GALOIS_REP_ORDINARY_LINE_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:B->B` o check (fun th ->
    try let _,bd = dest_forall(concl th) in
        let _,c = dest_imp bd in
        is_exists c && is_exists(snd(dest_exists c))
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:R` (X_CHOOSE_THEN `z:R` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`(f:R->S) x`; `(f:R->S) z`] THEN
  SUBGOAL_THEN `ring_matrix a ((r:(B->B)->R^2^2) g)` ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(k:A ring,l:B ring) (h:A->B)` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:B->B) IN group_carrier
      (decomposition_group(k:A ring,l:B ring) (h:A->B)
        (m INTER ring_carrier(ring_of_integers l)))` THEN
    REWRITE_TAC[decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:R->S) x IN ring_carrier b /\ (f:R->S) z IN ring_carrier b`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `ring_vector a ((lambda i. (P:R^2^2)$i$1):R^2)`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `ring_matrix a (P:R^2^2)`) THEN
      SIMP_TAC[ring_matrix; ring_vector; LAMBDA_BETA; DIMINDEX_2; ARITH;
               FORALL_1_2; FORALL_1_2_2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(lambda i. ring_matrix_map (f:R->S) (P:R^2^2)$i$1):S^2 =
      lambda i. f(((lambda i. P$i$1):R^2)$i)`
    SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT; DIMINDEX_2;
               ARITH];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:R ring`; `b:S ring`; `f:R->S`;
                   `(r:(B->B)->R^2^2) g`; `(lambda i. (P:R^2^2)$i$1):R^2`]
      RING_MATRIX_VECTOR_MUL_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH]);
    MATCH_MP_TAC RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_MAP THEN
    EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`n:num`; `c:num`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `c:num`] o check (fun th ->
      try let _,bd = dest_forall(concl th) in
          let _,bd' = dest_forall bd in is_imp bd'
      with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
      GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th); RING_OF_NUM; RING_MUL]) THEN
    SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_OF_NUM] THEN
    DISCH_TAC THEN MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
    MATCH_MP_TAC RING_DIVIDES_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[]]);;

let GALOIS_REP_ORDINARY_AT_EQUIV = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r1:(B->B)->R^2^2) r2 p.
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        galois_rep_equiv (k,l) h a r1 r2 /\
        galois_rep_ordinary_at (k,l) h a r1 p
        ==> galois_rep_ordinary_at (k,l) h a r2 p`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_ordinary_at; galois_rep_equiv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `c:R^2^2` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:R^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_matrix_mul a (c:R^2^2) (P:R^2^2)` THEN
  SUBGOAL_THEN `ring_matrix a (c:R^2^2) /\ ring_unit a (ring_matrix_det a c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:R^2^2) IN group_carrier(general_linear_group a)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(decomposition_group(k,l) h
                (m INTER ring_carrier(ring_of_integers l))) \/
        g IN group_carrier(inertia_group(k,l) h (subring_generated l v) m)
        ==> g IN group_carrier(galois_group(k:A ring,l:B ring) h) /\
            ring_matrix (a:R ring) ((r1:(B->B)->R^2^2) g)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC(TAUT `(p ==> q) /\ (q ==> r) ==> p ==> q /\ r`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[decomposition_group; inertia_group] THEN
      SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      DISCH_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_vector a ((lambda i. (P:R^2^2)$i$1):R^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_VECTOR_MATRIX_COLUMN THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_DET_MUL; RING_UNIT_MUL] THEN
  MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `P:R^2^2`; `1`]
    RING_MATRIX_MUL_COLUMN) THEN
  REWRITE_TAC[DIMINDEX_2; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `(r1:(B->B)->R^2^2) g`;
                   `(r2:(B->B)->R^2^2) g`; `(lambda i. (P:R^2^2)$i$1):R^2`]
      RING_VECTOR_LINE_CONJUGATE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `g:B->B` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `(r1:(B->B)->R^2^2) g`;
                   `(r2:(B->B)->R^2^2) g`; `(lambda i. (P:R^2^2)$i$1):R^2`]
      RING_VECTOR_LINE_CONJUGATE) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[]]);;

let GALOIS_REP_STRICT_ORDINARY_AT_EQUIV = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r1:(B->B)->R^2^2) r2 p.
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        galois_rep_equiv (k,l) h a r1 r2 /\
        galois_rep_strict_ordinary_at (k,l) h a j r1 p
        ==> galois_rep_strict_ordinary_at (k,l) h a j r2 p`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_strict_ordinary_at; galois_rep_equiv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `c:R^2^2` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:R^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_matrix_mul a (c:R^2^2) (P:R^2^2)` THEN
  SUBGOAL_THEN `ring_matrix a (c:R^2^2) /\ ring_unit a (ring_matrix_det a c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:R^2^2) IN group_carrier(general_linear_group a)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(decomposition_group(k,l) h
                (m INTER ring_carrier(ring_of_integers l))) \/
        g IN group_carrier(inertia_group(k,l) h (subring_generated l v) m)
        ==> g IN group_carrier(galois_group(k:A ring,l:B ring) h) /\
            ring_matrix (a:R ring) ((r1:(B->B)->R^2^2) g)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC(TAUT `(p ==> q) /\ (q ==> r) ==> p ==> q /\ r`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[decomposition_group; inertia_group] THEN
      SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      DISCH_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_vector a ((lambda i. (P:R^2^2)$i$1):R^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_VECTOR_MATRIX_COLUMN THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_DET_MUL; RING_UNIT_MUL] THEN
  MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `P:R^2^2`; `1`]
    RING_MATRIX_MUL_COLUMN) THEN
  REWRITE_TAC[DIMINDEX_2; ARITH] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `(r1:(B->B)->R^2^2) g`;
                   `(r2:(B->B)->R^2^2) g`; `(lambda i. (P:R^2^2)$i$1):R^2`]
      RING_VECTOR_LINE_CONJUGATE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `g:B->B` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `(r1:(B->B)->R^2^2) g`;
                   `(r2:(B->B)->R^2^2) g`; `(lambda i. (P:R^2^2)$i$1):R^2`]
      RING_VECTOR_LINE_CONJUGATE) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:B->B` o check (fun th ->
      try let _,bd = dest_forall(concl th) in
          let _,cc = dest_imp bd in
          is_exists cc && is_exists(snd(dest_exists cc))
      with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:R` (X_CHOOSE_THEN `z:R` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`x:R`; `z:R`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`a:R ring`; `c:R^2^2`; `(r1:(B->B)->R^2^2) g`;
                   `ring_matrix_mul a (c:R^2^2)
                     (ring_matrix_mul a ((r1:(B->B)->R^2^2) g)
                       (ring_matrix_inv a c))`;
                   `(lambda i. (P:R^2^2)$i$1):R^2`]
      RING_VECTOR_LINE_CONJUGATE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(lambda i. ring_mul a x
          ((ring_matrix_vector_mul a (c:R^2^2)
             (lambda i. (P:R^2^2)$i$1))$i)):R^2` THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          try let v,_ = dest_forall(concl th) in fst(dest_var v) = "x"
          with Failure _ -> false)) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA];
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) &&
          lhs(concl th) =
          `(lambda i. (ring_matrix_mul a (c:R^2^2) (P:R^2^2))$i$1):R^2`)) THEN
        SIMP_TAC[CART_EQ; LAMBDA_BETA]];
      FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `z:R` o check (fun th ->
        try let v,_ = dest_forall(concl th) in fst(dest_var v) = "z"
        with Failure _ -> false)) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The global conditions (galois_rep_flat_condition is in                    *)
(* FLT/galrepflatcond.ml): the determinant is cyclotomic at p, the local     *)
(* condition holds at p, and r is unramified at every prime q outside S.     *)
(* Strict ordinary implies ordinary                                          *)
(* (GALOIS_REP_STRICT_ORDINARY_CONDITION_IMP_ORDINARY_CONDITION).            *)
(* The conditions pass along a local base change, local being                *)
(* ring_homomorphism(a,b) f /\ IMAGE f j SUBSET j'                           *)
(* (GALOIS_REP_ORDINARY_CONDITION_BASE_CHANGE,                               *)
(* GALOIS_REP_STRICT_ORDINARY_CONDITION_BASE_CHANGE), and they are invariant *)
(* under equivalence, with GALOIS_REP_DET_CYCLOTOMIC_EQUIV and               *)
(* GALOIS_REP_UNRAMIFIED_AT_EQUIV (GALOIS_REP_ORDINARY_CONDITION_EQUIV;      *)
(* GALOIS_REP_STRICT_ORDINARY_CONDITION_EQUIV).                              *)
(* ------------------------------------------------------------------------- *)

let galois_rep_ordinary_condition = new_definition
 `galois_rep_ordinary_condition (k:A ring,l:B ring) (h:A->B) (a:R ring) j
                                (r:(B->B)->R^2^2) p S <=>
        galois_rep_det_cyclotomic (k,l) h a j r p /\
        galois_rep_ordinary_at (k,l) h a r p /\
        !q. prime q /\ ~(q IN S)
            ==> galois_rep_unramified_at (k,l) h (general_linear_group a) r q`;;

let galois_rep_strict_ordinary_condition = new_definition
 `galois_rep_strict_ordinary_condition (k:A ring,l:B ring) (h:A->B)
    (a:R ring) j (r:(B->B)->R^2^2) p S <=>
        galois_rep_det_cyclotomic (k,l) h a j r p /\
        galois_rep_strict_ordinary_at (k,l) h a j r p /\
        !q. prime q /\ ~(q IN S)
            ==> galois_rep_unramified_at (k,l) h (general_linear_group a) r q`;;

let GALOIS_REP_ORDINARY_CONDITION_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (b:S ring) j' (f:R->S)
    (r:(B->B)->R^2^2) p S.
        ring_homomorphism(a,b) f /\ IMAGE f j SUBSET j' /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_ordinary_condition (k,l) h a j r p S
        ==> galois_rep_ordinary_condition (k,l) h b j'
              (\g. ring_matrix_map f (r g)) p S`,
  REWRITE_TAC[galois_rep_ordinary_condition] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`a:R ring`; `j:R->bool`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_BASE_CHANGE THEN
    EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE THEN
    EXISTS_TAC `a:R ring` THEN ASM_SIMP_TAC[]]);;

let GALOIS_REP_STRICT_ORDINARY_CONDITION_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (b:S ring) j' (f:R->S)
    (r:(B->B)->R^2^2) p S.
        ring_homomorphism(a,b) f /\ IMAGE f j SUBSET j' /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_strict_ordinary_condition (k,l) h a j r p S
        ==> galois_rep_strict_ordinary_condition (k,l) h b j'
              (\g. ring_matrix_map f (r g)) p S`,
  REWRITE_TAC[galois_rep_strict_ordinary_condition] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`a:R ring`; `j:R->bool`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GALOIS_REP_STRICT_ORDINARY_AT_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`a:R ring`; `j:R->bool`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE THEN
    EXISTS_TAC `a:R ring` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Deligne's ordinary shape for a map r of a group H into the 2 x 2 matrices *)
(* over a, a subset iner of H, an element frob, a map chi : H -> a, a number *)
(* k and elements ap, ep: some invertible c conjugates every r s to an upper *)
(* triangular matrix, with lower-right entry 1 on iner and ap at frob,       *)
(* upper-left entry chi(s)^(k-1) on iner, and ap times the upper-left entry  *)
(* at frob equal to chi(frob)^(k-1) ep. The homomorphism properties of r and *)
(* chi are not part of the definition.                                       *)
(* ------------------------------------------------------------------------- *)

let deligne_ordinary_shape = new_definition
 `deligne_ordinary_shape (H:C group) (a:R ring) (r:C->R^2^2) (iner:C->bool)
                         (frob:C) (chi:C->R) k ap ep <=>
        ?c:R^2^2.
          c IN group_carrier(general_linear_group a) /\
          (!s. s IN group_carrier H
               ==> (ring_matrix_mul a c
                     (ring_matrix_mul a (r s) (ring_matrix_inv a c)))$2$1 =
                   ring_0 a) /\
          (!s. s IN iner
               ==> (ring_matrix_mul a c
                     (ring_matrix_mul a (r s) (ring_matrix_inv a c)))$2$2 =
                   ring_1 a) /\
          (ring_matrix_mul a c
            (ring_matrix_mul a (r frob) (ring_matrix_inv a c)))$2$2 = ap /\
          (!s. s IN iner
               ==> (ring_matrix_mul a c
                     (ring_matrix_mul a (r s) (ring_matrix_inv a c)))$1$1 =
                   ring_pow a (chi s) (k - 1)) /\
          ring_mul a ap
           ((ring_matrix_mul a c
              (ring_matrix_mul a (r frob) (ring_matrix_inv a c)))$1$1) =
          ring_mul a (ring_pow a (chi frob) (k - 1)) ep`;;
