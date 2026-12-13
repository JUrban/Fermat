(* ========================================================================= *)
(* The line condition with a pinned Frobenius value on lifts of a            *)
(* two-dimensional representation: the definition and its matrix form.       *)
(*                                                                           *)
(* ml_line_frob_condition D N f z0 (a,h,p) rho: the lift rho over the test   *)
(* ring a has a line a u, u with a unit coordinate, stable under D, on whose *)
(* quotient N acts trivially and the one element f acts by a scalar z with   *)
(* residue z0. In use D is the decomposition group at a prime t other than p *)
(* at which the residual representation is unramified, N its inertia group,  *)
(* f a Frobenius element and z0 one of the two eigenvalues of the residual   *)
(* representation at f. The argument h is not used, so that the condition    *)
(* has the type of a condition on lifts.                                     *)
(*                                                                           *)
(*  RESIDUE_MAP_QUADRATIC_ROOT_UNIQUE                                        *)
(*      two roots of a monic quadratic polynomial over a local ring that     *)
(*      have the same residue are equal when the residue is a simple root    *)
(*  RING_VECTOR_LINE_MATRIX_ACTION_2                                         *)
(*      for a 2 by 2 matrix r g over a ring: 'r g maps w into its line' and  *)
(*      'r g - z maps into the line of w' as statements on the free module   *)
(*      of rank 2 through matrix_action and unshift_vector                   *)
(*  ML_LINE_CONDITION_OF_MATRIX_LINE                                         *)
(*      the matrix form: if the first column of a matrix P of unit           *)
(*      determinant over a local ring spans a line stable under D, modulo    *)
(*      which N acts trivially and f acts by a scalar z with residue z0,     *)
(*      then the lift has the line condition                                 *)
(*                                                                           *)
(* The definition and the theorems are those of FLT/ml_rt_line.ml and        *)
(* (the second theorem) of FLT/ordline.ml, with the same names,              *)
(* statements and proofs; here they need the files on residue maps of local  *)
(* rings and on the action of matrices on free modules only.                 *)
(* ========================================================================= *)

let ml_rt_linecond_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/artinlocal.ml";;
type_invention_error := false;;
needs "FLT/matrixdeformations.ml";;
type_invention_error := false;;
needs "FLT/universalrep.ml";;
type_invention_error := false;;
needs "FLT/ordinary.ml";;
type_invention_error := ml_rt_linecond_saved_tie;;

let ml_rt_linecond_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A simple root of a monic quadratic polynomial z^2 - t z + d over the      *)
(* residue field of a local ring has at most one lift to a root: for two     *)
(* lifts z, z' the difference of the two equations is (z - z') (z + z' - t)  *)
(* = 0, and z + z' - t is a unit, its residue being 2 z0 - t0.               *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_MAP_QUADRATIC_ROOT_UNIQUE = prove
 (`!(r:A ring) (k:K ring) (p:A->K) t d z z'.
        residue_map (r,k) p /\
        t IN ring_carrier r /\ d IN ring_carrier r /\
        z IN ring_carrier r /\ z' IN ring_carrier r /\
        ring_add r (ring_sub r (ring_mul r z z) (ring_mul r t z)) d =
        ring_0 r /\
        ring_add r (ring_sub r (ring_mul r z' z') (ring_mul r t z')) d =
        ring_0 r /\
        p z = p z' /\ ~(ring_add k (p z) (p z) = p t)
        ==> z = z'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,k:K ring) p` ASSUME_TAC THENL
   [ASM_MESON_TAC[RESIDUE_MAP_IMP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  RING_HOMOMORPHISMS_FACTS_TAC THEN
  SUBGOAL_THEN `ring_unit r (ring_sub r (ring_add r z z') t:A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `p:A->K`;
                   `ring_sub r (ring_add r z z') t:A`] RESIDUE_MAP_UNIT) THEN
    ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_SUB_EQ_0] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(p:A->K) z`)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_LINV) THEN
  UNDISCH_TAC
   `ring_add r (ring_sub r (ring_mul r z' z') (ring_mul r t z')) d =
    ring_0 r:A` THEN
  UNDISCH_TAC
   `ring_add r (ring_sub r (ring_mul r z z) (ring_mul r t z)) d =
    ring_0 r:A` THEN
  RING_ATOMS_TAC THEN ASM_SIMP_TAC[RING_INV; RING_ADD; RING_SUB]);;

(* ------------------------------------------------------------------------- *)
(* The condition.                                                            *)
(* ------------------------------------------------------------------------- *)

let ml_line_frob_condition = new_definition
 `ml_line_frob_condition (D:E->bool) (N:E->bool) (f:E) (z0:K)
      (a:A ring,h:L->A,p:A->K) (rho:E->(num->A)->num->A) <=>
    ?u z. u IN group_carrier(FST(free_module a {i:num | i < 2})) /\
          (ring_unit a (u 0) \/ ring_unit a (u 1)) /\
          (!s. s IN D
               ==> ?c. c IN ring_carrier a /\
                       rho s u = SND(free_module a {i:num | i < 2}) c u) /\
          (!s v. s IN N /\
                 v IN group_carrier(FST(free_module a {i:num | i < 2}))
                 ==> ?c. c IN ring_carrier a /\
                         rho s v =
                         group_mul (FST(free_module a {i:num | i < 2})) v
                           (SND(free_module a {i:num | i < 2}) c u)) /\
          z IN ring_carrier a /\ p z = z0 /\
          (!v. v IN group_carrier(FST(free_module a {i:num | i < 2}))
               ==> ?c. c IN ring_carrier a /\
                       rho f v =
                       group_mul (FST(free_module a {i:num | i < 2}))
                         (SND(free_module a {i:num | i < 2}) z v)
                         (SND(free_module a {i:num | i < 2}) c u))`;;

(* ------------------------------------------------------------------------- *)
(* The vector forms of 'r g maps w into its line' and 'r g - z maps into     *)
(* the line of w' for a family r of 2 by 2 matrices over A, as statements on *)
(* free_module A {j | j < 2} through matrix_action and unshift_vector; and   *)
(* the determinant of a 2 by 2 matrix in the entries of its two columns.     *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_LINE_MATRIX_ACTION_2 = prove
 (`(!(A:R ring) (r:E->R^2^2) (g:E) (w:R^2) (z:R).
        ring_matrix A (r g) /\ ring_vector A w /\ z IN ring_carrier A
        ==> unshift_vector w IN
            group_carrier(FST(free_module A {j:num | j < 2})) /\
            (ring_matrix_vector_mul A (r g) w IN ring_vector_line A w <=>
             ?y. y IN ring_carrier A /\
                 matrix_action A r g (unshift_vector w) =
                 SND(free_module A {j:num | j < 2}) y (unshift_vector w)) /\
            ((!x. ring_vector A x
                  ==> ((lambda i. ring_sub A
                          (ring_matrix_vector_mul A (r g) x$i)
                          (ring_mul A z (x$i))):R^2) IN
                      ring_vector_line A w) <=>
             (!v. v IN group_carrier(FST(free_module A {j:num | j < 2}))
                  ==> ?c. c IN ring_carrier A /\
                          matrix_action A r g v =
                          group_mul (FST(free_module A {j:num | j < 2}))
                            (SND(free_module A {j:num | j < 2}) z v)
                            (SND(free_module A {j:num | j < 2}) c
                               (unshift_vector w))))) /\
   (!(A:R ring) (P:R^2^2).
        ring_matrix A P
        ==> ring_sub A
              (ring_mul A (unshift_vector((lambda i. P$i$1):R^2) 0)
                          (unshift_vector((lambda i. P$i$2):R^2) 1))
              (ring_mul A (unshift_vector((lambda i. P$i$1):R^2) 1)
                          (unshift_vector((lambda i. P$i$2):R^2) 0)) =
            ring_matrix_det A P)`,
  let K3_LOCAL_U1 = prove
   (`!x y:A^N. unshift_vector x = unshift_vector y <=> x = y`,
    REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `shift_vector:(num->A)->A^N`) THEN
    REWRITE_TAC[SHIFT_VECTOR_UNSHIFT_VECTOR]) in
  let K3_LOCAL_U2 = prove
   (`!(a:A ring) z c (x:A^N) (y:A^N).
          group_mul (FST(free_module a {i | i < dimindex(:N)}))
            (SND(free_module a {i | i < dimindex(:N)}) z (unshift_vector x))
            (SND(free_module a {i | i < dimindex(:N)}) c (unshift_vector y)) =
          unshift_vector((lambda i. ring_add a (ring_mul a z (x$i))
                                               (ring_mul a c (y$i))):A^N)`,
    REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[unshift_vector; FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[LAMBDA_BETA; ARITH_RULE `1 <= i + 1`;
                 ARITH_RULE `i < n ==> i + 1 <= n`]) in
  let K3_LOCAL_U3 = prove
   (`!(a:A ring) (P:(num->A)->bool).
          (!v. v IN group_carrier(FST(free_module a {i | i < dimindex(:N)}))
               ==> P v) <=>
          (!x:A^N. ring_vector a x ==> P(unshift_vector x))`,
    REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [ASM_MESON_TAC[UNSHIFT_VECTOR_IN_FREE_MODULE]; ALL_TAC] THEN
    X_GEN_TAC `v:num->A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `shift_vector v:A^N`) THEN
    ASM_SIMP_TAC[SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE] THEN
    FIRST_ASSUM(SUBST1_TAC o
      MATCH_MP UNSHIFT_VECTOR_SHIFT_VECTOR_FREE_MODULE) THEN
    REWRITE_TAC[]) in
  let K3_LOCAL_U4 = prove
   (`!(a:A ring) c (x:A^N).
          SND(free_module a {i | i < dimindex(:N)}) c (unshift_vector x) =
          unshift_vector((lambda i. ring_mul a c (x$i)):A^N)`,
    REWRITE_TAC[FREE_MODULE] THEN
    REWRITE_TAC[unshift_vector; FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[LAMBDA_BETA; ARITH_RULE `1 <= i + 1`;
                 ARITH_RULE `i < n ==> i + 1 <= n`]) in
  let K3_LOCAL_SUBEQ = RING_RULE
   `ring_sub (r:A ring) u x = y <=> u = ring_add r x y` in
  SUBGOAL_THEN `{j:num | j < 2} = {i | i < dimindex(:2)}` SUBST1_TAC THENL
   [REWRITE_TAC[DIMINDEX_2]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[UNSHIFT_VECTOR_IN_FREE_MODULE] THEN
    REWRITE_TAC[K3_LOCAL_U3; matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR;
                K3_LOCAL_U2; K3_LOCAL_U4; K3_LOCAL_U1; IN_RING_VECTOR_LINE]
                  THEN
    EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:R^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:R^2`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:R` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector; DIMINDEX_2; FORALL_1_2;
                                ARITH]) THEN
    MP_TAC(ISPECL [`A:R ring`; `(r:E->R^2^2) g`; `x:R^2`]
      RING_VECTOR_MATRIX_VECTOR_MUL) THEN
    REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2; ARITH] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[K3_LOCAL_SUBEQ; RING_MUL; RING_ADD];
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [RING_MAT2_EXPAND]) THEN
    REWRITE_TAC[RING_MATRIX_MAT2] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN
    REWRITE_TAC[unshift_vector; RESTRICTION; IN_ELIM_THM; DIMINDEX_2;
                ARITH] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* From matrices to the condition: the first column of a matrix P of unit    *)
(* determinant spans a line stable under D, modulo which N acts trivially    *)
(* and f acts by the scalar z. One coordinate of the column is a unit        *)
(* because the ring is local and the determinant is a unit.                  *)
(* ------------------------------------------------------------------------- *)

let ML_LINE_CONDITION_OF_MATRIX_LINE = prove
 (`!(b:B ring) (rho:E->(num->B)->num->B) (r:E->B^2^2) (D:E->bool) (N:E->bool)
    (f:E) (z0:K) (hb:L->B) (pb:B->K) (P:B^2^2) z.
        local_ring b /\ ring_matrix b P /\ ring_unit b (ring_matrix_det b P) /\
        (!s. s IN D \/ s IN N
             ==> ring_matrix b (r s) /\
                 !v. v IN group_carrier(FST(free_module b {i:num | i < 2}))
                     ==> rho s v = matrix_action b r s v) /\
        (!s. s IN D
             ==> ring_matrix_vector_mul b (r s) (lambda i. P$i$1) IN
                 ring_vector_line b (lambda i. P$i$1)) /\
        (!s x. s IN N /\ ring_vector b x
               ==> ((lambda i. ring_sub b (ring_matrix_vector_mul b (r s) x$i)
                                        (x$i)):B^2) IN
                   ring_vector_line b (lambda i. P$i$1)) /\
        ring_matrix b (r f) /\
        (!v. v IN group_carrier(FST(free_module b {i:num | i < 2}))
             ==> rho f v = matrix_action b r f v) /\
        z IN ring_carrier b /\ pb z = z0 /\
        (!x. ring_vector b x
             ==> ((lambda i. ring_sub b (ring_matrix_vector_mul b (r f) x$i)
                                      (ring_mul b z (x$i))):B^2) IN
                 ring_vector_line b (lambda i. P$i$1))
        ==> ml_line_frob_condition D N f z0 (b,hb,pb) rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ml_line_frob_condition] THEN
  ABBREV_TAC `pcol = (lambda i. (P:B^2^2)$i$1):B^2` THEN
  SUBGOAL_THEN `ring_vector (b:B ring) (pcol:B^2)` ASSUME_TAC THENL
   [EXPAND_TAC "pcol" THEN REWRITE_TAC[ring_vector; DIMINDEX_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ring_matrix; DIMINDEX_2] o
                check (fun th ->
      concl th = `ring_matrix (b:B ring) (P:B^2^2)`)) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:B^2^2)$1$1 IN ring_carrier(b:B ring) /\ P$1$2 IN
                ring_carrier b /\
                P$2$1 IN ring_carrier b /\ P$2$2 IN ring_carrier b`
                  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ring_matrix; DIMINDEX_2] o
                check (fun th ->
      concl th = `ring_matrix (b:B ring) (P:B^2^2)`)) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `unshift_vector (pcol:B^2) IN
                group_carrier(FST(free_module (b:B ring) {i:num | i < 2}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL [`b:B ring`; `pcol:B^2`]
      UNSHIFT_VECTOR_IN_FREE_MODULE)) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`unshift_vector(pcol:B^2)`; `z:B`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
  [SUBGOAL_THEN `unshift_vector (pcol:B^2) 0 = (P:B^2^2)$1$1 /\ unshift_vector
                 pcol 1 = P$2$1`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
    [EXPAND_TAC "pcol" THEN
     REWRITE_TAC[unshift_vector; RESTRICTION; IN_ELIM_THM; DIMINDEX_2] THEN
     CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
     ALL_TAC] THEN
   REWRITE_TAC[TAUT `p \/ q <=> ~(~p /\ ~q)`] THEN STRIP_TAC THEN
   FIRST_ASSUM(MP_TAC o check
               (fun th -> concl th =
                `ring_unit (b:B ring) (ring_matrix_det b (P:B^2^2))`)) THEN
   SUBGOAL_THEN `ring_matrix_det (b:B ring) (P:B^2^2) =
                 ring_sub b (ring_mul b (P$1$1) (P$2$2))
                   (ring_mul b (P$1$2) (P$2$1))` SUBST1_TAC THENL
    [REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
     MATCH_MP_TAC(ISPECL [`b:B ring`; `\i j. (P:B^2^2)$i$j`] RING_DET_NUMSEG_2
                  |> BETA_RULE) THEN
     REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     ALL_TAC] THEN
   FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LOCAL_RING_IDEAL_NONUNITS] o
               check (fun th ->
     concl th = `local_ring (b:B ring)`)) THEN
   DISCH_TAC THEN
   SUBGOAL_THEN `ring_sub (b:B ring) (ring_mul b ((P:B^2^2)$1$1) (P$2$2))
                 (ring_mul b (P$1$2) (P$2$1)) IN
                 {x | x IN ring_carrier b /\ ~ring_unit b x}` MP_TAC THENL
    [MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
      [MATCH_MP_TAC IN_RING_IDEAL_RMUL; MATCH_MP_TAC IN_RING_IDEAL_LMUL] THEN
     ASM_REWRITE_TAC[IN_ELIM_THM];
     REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]];
   ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:E` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `s:E` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) "matrix_action" o name_of)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `s:E` o check (fun th -> is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) "ring_vector_line" o name_of)) (concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ring_vector_line; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:B` THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FREE_MODULE; unshift_vector; FUN_EQ_THM; RESTRICTION;
                IN_ELIM_THM; DIMINDEX_2] THEN
    X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH_RULE
                 `i < 2 ==> 1 <= i + 1 /\ i + 1 <= 2`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:E`; `v:num->B`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `s:E` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) "matrix_action" o name_of)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `ring_vector (b:B ring) (shift_vector v:B^2)` ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL [`b:B ring`; `v:num->B`]
        (INST_TYPE [`:2`,`:N`] SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`s:E`; `shift_vector v:B^2`] o check
                (fun th -> is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) "ring_vector_line" o name_of)) (concl th))) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ring_vector_line; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:B` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `!i. i < 2 ==> (v:num->B) i IN ring_carrier (b:B ring)`
      ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th -> aconv (concl th)
        `(v:num->B) IN group_carrier
         (FST (free_module (b:B ring) {i | i < 2}))`)) THEN
      REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; IN_ELIM_THM;
                  cartesian_product;
                  RING_ADDITIVE_GROUP] THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[matrix_action; FREE_MODULE; SUM_GROUP_CLAUSES;
                RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[unshift_vector; FUN_EQ_THM; RESTRICTION; IN_ELIM_THM;
                DIMINDEX_2] THEN
    X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix_vector_mul (b:B ring) ((r:E->B^2^2) s)
                  (shift_vector v:B^2)$(i + 1)
                    IN ring_carrier b /\
                  (pcol:B^2)$(i + 1) IN ring_carrier b` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`b:B ring`; `(r:E->B^2^2) s`; `shift_vector v:B^2`]
               RING_VECTOR_MATRIX_VECTOR_MUL);
        FIRST_ASSUM(MP_TAC o check
                    (fun th -> aconv (concl th)
                     `ring_vector (b:B ring) (pcol:B^2)`))] THEN
      REWRITE_TAC[ring_vector; DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i + 1` o REWRITE_RULE[CART_EQ; DIMINDEX_2] o
                  check (fun th ->
      is_eq(concl th) && can (find_term ((=) `c:B`)) (concl th) &&
      can (find_term ((=) "ring_sub" o name_of)) (concl th))) THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH_RULE
                 `i < 2 ==> 1 <= i + 1 /\ i + 1 <= 2`] THEN
    ASM_SIMP_TAC[SHIFT_VECTOR_COMPONENT; DIMINDEX_2; ADD_SUB;
                 ARITH_RULE `i < 2 ==> 1 <= i + 1 /\ i + 1 <= 2`] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`b:B ring`;
                   `ring_matrix_vector_mul (b:B ring) ((r:E->B^2^2) s)
                    (shift_vector v:B^2)$(i + 1)`;
                   `(v:num->B) i`;
                   `ring_mul (b:B ring) c ((pcol:B^2)$(i + 1))`]
                     RING_EQ_SUB_RADD) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:num->B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`b:B ring`; `r:E->B^2^2`; `f:E`; `pcol:B^2`; `z:B`]
    (CONJUNCT1 RING_VECTOR_LINE_MATRIX_ACTION_2)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := ml_rt_linecond_saved_interface;;
type_invention_error := ml_rt_linecond_saved_tie;;
