(* ========================================================================= *)
(* Flat implies ordinary at p.                                               *)
(*                                                                           *)
(* GALOIS_REP_ORDINARY_AT_OF_FLAT_AT: qb is algebraically closed of          *)
(* characteristic 0 and Galois over its prime field, p is an odd prime, a is *)
(* a noetherian local ring with maximal ideal j, adically complete at j, and *)
(* r : Gal(qb) -> GL_2(a) has cyclotomic determinant                         *)
(* (galois_rep_det_cyclotomic) and is flat at p (galois_rep_flat_at); if r   *)
(* mod j is ordinary at p then r is ordinary at p (galois_rep_ordinary_at).  *)
(* GALOIS_REP_ORDINARY_AT_OF_FLAT_AT_FINITE is the same for a finite local   *)
(* ring a, with no noetherian or completeness hypothesis.                    *)
(*                                                                           *)
(* Route (the proof of the finite form, per place (v,m) over p):             *)
(* J is the span of the inertia displacements (r s - 1) x; it is stable      *)
(* under the decomposition group, since inertia is normal in it. FO3: an     *)
(* inertia element s0 with det(r s0) - 1 off j (from the cyclotomic          *)
(* determinant: GALOIS_REP_DET_CYCLOTOMIC_RESIDUAL_INERTIA_DET_NE_1) and the *)
(* residual line lifted to a unit-det frame P0 over a. FO2: the flat level   *)
(* identity O1 (in the p-adic setting): an element of the subgroup generated *)
(* by the inertia displacements of a flat Galois module whose own inertia    *)
(* displacements lie in a Galois-stable subgroup N lies in N (by the         *)
(* reduction kernel HOPF_POINTS_PADIC_REDUCTION_KERNEL and                   *)
(* HOPF_POINTS_PADIC_INERTIA_QUOTIENT_TRIVIAL, FLT/flatordinary.ml); so an   *)
(* x in J with coordinates in j^n is, modulo j^(n+1), in the span of the     *)
(* inertia displacements of the vectors with coordinates in j^n. FO4: for x  *)
(* in J with coordinates in j^n, r s0 x - det(r s0) x has coordinates in     *)
(* j^(n+1). FO1: j is nilpotent in a finite local ring, so r s0 - 1 is       *)
(* injective on J, and the split lemma gives the ordinary line. FO5 is the   *)
(* finite case. FO6 applies FO5 at every level a/j^(n+1) and passes to a by  *)
(* the Krull intersection theorem (adically_complete is not used).           *)
(*                                                                           *)
(* HOPF_POINTS_PADIC_REDUCTION_KERNEL is the proof of                        *)
(* HOPF_POINTS_PADIC_REDUCTION (FLT/flatcases.ml) with the kernel made       *)
(* explicit and the end adapted.                                             *)
(*                                                                           *)
(* needs FLT/flattangent.ml, FLT/flatrep_padic.ml, FLT/galrepcond.ml and     *)
(* FLT/cycloinertia.ml. No definitions, no constants.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 39 of the 41 theorems of this file are kept.  *)

needs "FLT/flattangent.ml";;
needs "FLT/flatrep_padic.ml";;
needs "FLT/galrepcond.ml";;
needs "FLT/cycloinertia.ml";;

(* ------------------------------------------------------------------------- *)
(* FO1: algebra over a local ring a with V = a^2: the split lemma and the    *)
(* nilpotent induction (j is nilpotent when a is finite).                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_LOCAL_RING_IDEAL_POW_ZERO = prove
 (`!(a:R ring) (j:R->bool).
        local_ring a /\ maximal_ideal a j /\ FINITE(ring_carrier a)
        ==> ?n. ideal_pow a j n = {ring_0 a}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `{ring_0 a:R}`]
    IDEAL_POW_SUBSET_FINITE_QUOTIENT) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; RING_IDEAL_0] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[noetherian_ring; finitely_generated_ideal] THEN
      X_GEN_TAC `i:R->bool` THEN DISCH_TAC THEN EXISTS_TAC `i:R->bool` THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_RING_IDEAL_EQ; RING_IDEAL_IMP_SUBSET] THEN
      ASM_MESON_TAC[FINITE_SUBSET; RING_IDEAL_IMP_SUBSET];
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_0; SIMPLE_IMAGE;
                   FINITE_IMAGE]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; SING_SUBSET] THEN
    MATCH_MP_TAC IN_RING_IDEAL_0 THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW]]);;

let RING_VECTOR_UNIMODULAR_COLUMN_2 = prove
 (`!(a:R ring) (j:R->bool) (x:R^2).
        local_ring a /\ maximal_ideal a j /\ ring_vector a x /\
        ~(x$1 IN j /\ x$2 IN j)
        ==> ?P:R^2^2. ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
                      (lambda i. P$i$1) = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!y:R. y IN ring_carrier a /\ ~(y IN j) ==> ring_unit a y`
  ASSUME_TAC THENL
   [UNDISCH_TAC `maximal_ideal a (j:R->bool)` THEN
    ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN
    DISCH_THEN SUBST1_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[DE_MORGAN_THM]) THENL
   [EXISTS_TAC `(lambda i k. if k = 1 then (x:R^2)$i
                             else if i = 1 then ring_0 a
                             else ring_1 a):R^2^2`;
    EXISTS_TAC `(lambda i k. if k = 1 then (x:R^2)$i
                             else if i = 1 then ring_1 a
                             else ring_0 a):R^2^2`] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH] THEN
  ASM_SIMP_TAC[ring_matrix; ring_matrix_det; DIMINDEX_2; FORALL_1_2_2;
               LAMBDA_BETA; ARITH; RING_0; RING_1; RING_DET_NUMSEG_2] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_LZERO;
               RING_SUB_RZERO; RING_SUB_LZERO; RING_UNIT_NEG_EQ]);;

let FINITE_INJECTION_SCALED_FORM_ZERO = prove
 (`!(a:R ring) (s:A->bool) (f:A->A) (d:A->A->R) (c:R) (n:num).
        FINITE s /\
        (!x. x IN s ==> f x IN s) /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
        (!x y. x IN s /\ y IN s
               ==> d x y IN ring_carrier a /\
                   d (f x) (f y) = ring_mul a c (d x y)) /\
        c IN ring_carrier a /\ ring_pow a c n = ring_0 a
        ==> !x y. x IN s /\ y IN s ==> d x y = ring_0 a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `f:A->A`] SURJECTIVE_IFF_INJECTIVE) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!m x y. x IN s /\ y IN s
            ==> ?u v. u IN s /\ v IN s /\
                      (d:A->A->R) x y = ring_mul a (ring_pow a c m) (d u v)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REPEAT STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN
      ASM_SIMP_TAC[RING_POW_0; RING_MUL_LID];
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `?u'. u' IN s /\ (f:A->A) u' = u`
       (X_CHOOSE_THEN `u':A`
         (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))
      THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `?v'. v' IN s /\ (f:A->A) v' = v`
       (X_CHOOSE_THEN `v':A`
         (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))
      THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`u':A`; `v':A`] THEN ASM_SIMP_TAC[ring_pow] THEN
      SUBGOAL_THEN
       `ring_pow a c m IN ring_carrier a /\
        (d:A->A->R) u' v' IN ring_carrier a`
      MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
      UNDISCH_TAC `(c:R) IN ring_carrier a` THEN
      SPEC_TAC(`ring_pow a c m:R`,`w:R`) THEN
      SPEC_TAC(`(d:A->A->R) u' v'`,`e:R`) THEN
      SPEC_TAC(`c:R`,`k:R`) THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:A`; `y:A`]) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LZERO]);;

let RING_VECTOR_FIXED_ZERO_IDEAL_POW_2 = prove
 (`!(a:R ring) (j:R->bool) (J:R^2->bool) (M:R^2^2) (z:R).
        local_ring a /\ maximal_ideal a j /\ FINITE(ring_carrier a) /\
        z IN ring_carrier a /\ ring_unit a (ring_sub a (ring_1 a) z) /\
        (!x. x IN J ==> ring_vector a x) /\
        (!n x. x IN J /\ x$1 IN ideal_pow a j n /\ x$2 IN ideal_pow a j n
               ==> ring_sub a (ring_matrix_vector_mul a M x$1)
                              (ring_mul a z (x$1)) IN ideal_pow a j (n + 1) /\
                   ring_sub a (ring_matrix_vector_mul a M x$2)
                              (ring_mul a z (x$2)) IN ideal_pow a j (n + 1))
        ==> !x. x IN J /\ ring_matrix_vector_mul a M x = x
                ==> x = lambda i. ring_0 a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:R^2` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:R^2)$1 IN ring_carrier a /\ x$2 IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_vector a (x:R^2)` MP_TAC THENL
     [ASM_MESON_TAC[]; SIMP_TAC[ring_vector; DIMINDEX_2; FORALL_1_2]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w:R. w IN ring_carrier a /\
          ring_mul a w (ring_sub a (ring_1 a) z) = ring_1 a`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_inv a (ring_sub a (ring_1 a) z):R` THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; RING_SUB; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(y:R) n. y IN ring_carrier a /\
              ring_sub a y (ring_mul a z y) IN ideal_pow a j (n + 1)
              ==> y IN ideal_pow a j (n + 1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `y = ring_mul a w (ring_sub a y (ring_mul a z y)):R`
    SUBST1_TAC THENL
     [UNDISCH_TAC `ring_mul a w (ring_sub a (ring_1 a) z) = ring_1 a:R` THEN
      MAP_EVERY UNDISCH_TAC
       [`(w:R) IN ring_carrier a`; `(z:R) IN ring_carrier a`;
        `(y:R) IN ring_carrier a`] THEN
      REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ASM_SIMP_TAC[IN_RING_IDEAL_LMUL; RING_IDEAL_IDEAL_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (x:R^2)$1 IN ideal_pow a j n /\ x$2 IN ideal_pow a j n`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[IDEAL_POW_0] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `x:R^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ADD1] THEN STRIP_TAC THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`] FINITE_LOCAL_RING_IDEAL_POW_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `r:num`) THEN
  UNDISCH_TAC `!n. (x:R^2)$1 IN ideal_pow a j n /\ x$2 IN ideal_pow a j n` THEN
  DISCH_THEN(MP_TAC o SPEC `r:num`) THEN ASM_REWRITE_TAC[IN_SING] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH]);;

let RING_VECTOR_SUBMODULE_LINE_COLUMN_2 = prove
 (`!(a:R ring) (j:R->bool) (J:R^2->bool) (M:R^2^2).
        local_ring a /\ maximal_ideal a j /\ FINITE(ring_carrier a) /\
        submodule a (ring_vector_module a) J /\ ring_matrix a M /\
        (!x. ring_vector a x
             ==> (lambda i. ring_sub a (ring_matrix_vector_mul a M x$i)
                                     (x$i)) IN J) /\
        (!x. x IN J /\ ring_matrix_vector_mul a M x = x
             ==> x = lambda i. ring_0 a) /\
        (?x. x IN J /\ ~(x$1 IN j /\ x$2 IN j)) /\
        (!x y. x IN J /\ y IN J
               ==> ring_sub a (ring_mul a (x$1) (y$2))
                              (ring_mul a (x$2) (y$1)) IN j)
        ==> ?P:R^2^2. ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
                      J = ring_vector_line a (lambda i. P$i$1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[submodule; ring_vector_module; subgroup_of; RING_VECTOR_GROUP;
              SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:R^2` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  SUBGOAL_THEN
   `!x:R^2. x IN J /\ ~(x = lambda i. ring_0 a)
            ==> ~(ring_matrix_vector_mul a (M:R^2^2) x = x)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `!x:R^2. x IN J /\ ring_matrix_vector_mul a (M:R^2^2) x = x
            ==> x = lambda i. ring_0 a` THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `(M:R^2^2)$1$1 IN ring_carrier a /\ M$1$2 IN ring_carrier a /\
    M$2$1 IN ring_carrier a /\ M$2$2 IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix a (M:R^2^2)` THEN
    SIMP_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:R^2. x IN J /\ y IN J
              ==> (lambda i. ring_sub a (x$i) (y$i)):R^2 IN J`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(lambda i. ring_sub a ((x:R^2)$i) ((y:R^2)$i)):R^2 =
      (lambda i. ring_add a (x$i) (((lambda i. ring_neg a (y$i)):R^2)$i))`
    SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_sub]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = \x:R^2. (lambda i. ring_sub a (ring_matrix_vector_mul a (M:R^2^2) x$i)
                                    (x$i)):R^2` THEN
  SUBGOAL_THEN `!x:R^2. ring_vector a x ==> (f:R^2->R^2) x IN J`
  ASSUME_TAC THENL [EXPAND_TAC "f" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:R^2.
      ring_vector a x
      ==> ((f:R^2->R^2) x)$1 =
          ring_sub a (ring_add a (ring_mul a ((M:R^2^2)$1$1) (x$1))
                                 (ring_mul a (M$1$2) (x$2))) (x$1) /\
          (f x)$2 =
          ring_sub a (ring_add a (ring_mul a (M$2$1) (x$1))
                                 (ring_mul a (M$2$2) (x$2))) (x$2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENTS_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:R^2. x IN J /\ y IN J /\ ~(x = y) ==> ~((f:R^2->R^2) x = f y)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:R^2)$1 IN ring_carrier a /\ x$2 IN ring_carrier a /\
      (y:R^2)$1 IN ring_carrier a /\ y$2 IN ring_carrier a`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_vector a (x:R^2) /\ ring_vector a (y:R^2)` MP_TAC
      THENL [ASM_SIMP_TAC[]; SIMP_TAC[ring_vector; DIMINDEX_2; FORALL_1_2]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [CART_EQ]) THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_1_2] THEN ASM_SIMP_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC `(lambda i. ring_sub a ((x:R^2)$i) ((y:R^2)$i)):R^2`
     (ASSUME `!x:R^2. x IN J /\ ~(x = lambda i. ring_0 a)
                      ==> ~(ring_matrix_vector_mul a (M:R^2^2) x = x)`)) THEN
    MATCH_MP_TAC(TAUT `p /\ q /\ r ==> (p /\ q ==> ~r) ==> F`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      UNDISCH_TAC `~(x:R^2 = y)` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH] THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0];
      SUBGOAL_THEN
       `ring_vector a ((lambda i. ring_sub a ((x:R^2)$i) ((y:R^2)$i)):R^2)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
      ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENTS_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_eq(concl th) && type_of(lhs(concl th)) <> `:R`))) THEN
      CONJ_TAC THEN RING_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = ring_sub a (ring_mul a (ring_sub a ((M:R^2^2)$1$1) (ring_1 a))
                              (ring_sub a (M$2$2) (ring_1 a)))
                   (ring_mul a (M$1$2) (M$2$1)):R` THEN
  SUBGOAL_THEN `(c:R) IN ring_carrier a` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:R^2.
      ring_vector a x /\ ring_vector a y
      ==> ring_sub a (ring_mul a (((f:R^2->R^2) x)$1) ((f y)$2))
                     (ring_mul a ((f x)$2) ((f y)$1)) =
          ring_mul a c (ring_sub a (ring_mul a (x$1) (y$2))
                                   (ring_mul a (x$2) (y$1)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `ring_vector a (y:R^2)` THEN
    UNDISCH_TAC `ring_vector a (x:R^2)` THEN
    REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) <> `:R`))) THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:R) IN j` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(ring_vector_basis a 1:R^2)$1 = ring_1 a /\
      (ring_vector_basis a 1:R^2)$2 = ring_0 a /\
      (ring_vector_basis a 2:R^2)$1 = ring_0 a /\
      (ring_vector_basis a 2:R^2)$2 = ring_1 a`
    STRIP_ASSUME_TAC THENL
     [SIMP_TAC[ring_vector_basis; LAMBDA_BETA; DIMINDEX_2; ARITH];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`ring_vector_basis a 1:R^2`;
                                `ring_vector_basis a 2:R^2`] o
      check (fun th -> is_forall(concl th) && free_in `c:R` (concl th))) THEN
    REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_SUB_RZERO; RING_1;
                 RING_0; RING_MUL_RID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_VECTOR_RING_VECTOR_BASIS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`] FINITE_LOCAL_RING_IDEAL_POW_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `r:num`) THEN
  SUBGOAL_THEN `ring_pow a c r = ring_0 a:R` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `c:R`; `r:num`]
      RING_POW_IN_IDEAL_POW) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; IN_SING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `J:R^2->bool`; `f:R^2->R^2`;
                 `\(x:R^2) (y:R^2). ring_sub a (ring_mul a (x$1) (y$2))
                                          (ring_mul a (x$2) (y$1))`;
                 `c:R`; `r:num`] FINITE_INJECTION_SCALED_FORM_ZERO) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{x:R^2 | ring_vector a x}` THEN
      ASM_SIMP_TAC[SUBSET; IN_ELIM_THM] THEN
      MP_TAC(ISPEC `\i:num (x:R). x IN ring_carrier a`
        (INST_TYPE [`:2`,`:N`; `:R`,`:A`] FINITE_CART)) THEN
      ASM_REWRITE_TAC[SET_RULE `!s:R->bool. {x | x IN s} = s`; ring_vector];
      ASM_SIMP_TAC[];
      ASM_SMT_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_vector a (x:R^2) /\ ring_vector a (y:R^2)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `ring_vector a (y:R^2)` THEN
        UNDISCH_TAC `ring_vector a (x:R^2)` THEN
        REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
        SIMP_TAC[RING_SUB; RING_MUL];
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) && free_in `c:R` (concl th))) THEN
        ASM_REWRITE_TAC[]]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `b:R^2`]
    RING_VECTOR_UNIMODULAR_COLUMN_2) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:R^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `P:R^2^2` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(P:R^2^2)$1$1 = (b:R^2)$1 /\ P$2$1 = b$2`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(lambda i. (P:R^2^2)$i$1):R^2 = b` THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `y:R^2` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `P:R^2^2`; `y:R^2`]
      IN_RING_VECTOR_LINE_COLUMN_2) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[IN_RING_VECTOR_LINE] THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let RING_VECTOR_DET_2_IN_MAXIMAL_IDEAL = prove
 (`!(a:R ring) (j:R->bool) (b:R^2) (u:R^2) (v:R^2).
        maximal_ideal a j /\
        ring_vector a b /\ ring_vector a u /\ ring_vector a v /\
        ~(b$1 IN j /\ b$2 IN j) /\
        ring_sub a (ring_mul a (b$1) (u$2)) (ring_mul a (b$2) (u$1)) IN j /\
        ring_sub a (ring_mul a (b$1) (v$2)) (ring_mul a (b$2) (v$1)) IN j
        ==> ring_sub a (ring_mul a (u$1) (v$2)) (ring_mul a (u$2) (v$1))
            IN j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `ring_mul a ((b:R^2)$1) (ring_sub a (ring_mul a ((u:R^2)$1) ((v:R^2)$2))
                                       (ring_mul a (u$2) (v$1))) =
    ring_sub a (ring_mul a (u$1) (ring_sub a (ring_mul a (b$1) (v$2))
                                             (ring_mul a (b$2) (v$1))))
               (ring_mul a (v$1) (ring_sub a (ring_mul a (b$1) (u$2))
                                             (ring_mul a (b$2) (u$1)))) /\
    ring_mul a (b$2) (ring_sub a (ring_mul a (u$1) (v$2))
                                 (ring_mul a (u$2) (v$1))) =
    ring_sub a (ring_mul a (u$2) (ring_sub a (ring_mul a (b$1) (v$2))
                                             (ring_mul a (b$2) (v$1))))
               (ring_mul a (v$2) (ring_sub a (ring_mul a (b$1) (u$2))
                                             (ring_mul a (b$2) (u$1))))`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul a ((b:R^2)$1) (ring_sub a (ring_mul a ((u:R^2)$1) ((v:R^2)$2))
                                       (ring_mul a (u$2) (v$1))) IN j /\
    ring_mul a (b$2) (ring_sub a (ring_mul a (u$1) (v$2))
                                 (ring_mul a (u$2) (v$1))) IN j`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_LMUL];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[prime_ideal] o
    MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL [`(b:R^2)$1`;
                   `ring_sub a (ring_mul a ((u:R^2)$1) ((v:R^2)$2))
                               (ring_mul a (u$2) (v$1))`] th) THEN
    MP_TAC(ISPECL [`(b:R^2)$2`;
                   `ring_sub a (ring_mul a ((u:R^2)$1) ((v:R^2)$2))
                               (ring_mul a (u$2) (v$1))`] th)) THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN ASM_SMT_TAC[]);;

let RING_MATRIX_DET_SUB_1_UNIMODULAR_2 = prove
 (`!(a:R ring) (j:R->bool) (M:R^2^2).
        ring_ideal a j /\ ring_matrix a M /\
        ~(ring_sub a (ring_matrix_det a M) (ring_1 a) IN j)
        ==> ?x. ring_vector a x /\
                ~(ring_sub a (ring_matrix_vector_mul a M x$1) (x$1) IN j /\
                  ring_sub a (ring_matrix_vector_mul a M x$2) (x$2) IN j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TAUT `p /\ ~q <=> ~(p ==> q)`; GSYM NOT_FORALL_THM] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(M:R^2^2)$1$1 IN ring_carrier a /\ M$1$2 IN ring_carrier a /\
    M$2$1 IN ring_carrier a /\ M$2$2 IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix a (M:R^2^2)` THEN
    SIMP_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub a ((M:R^2^2)$1$1) (ring_1 a) IN j /\ M$2$1 IN j /\
    M$1$2 IN j /\ ring_sub a (M$2$2) (ring_1 a) IN j`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `ring_vector_basis a 1:R^2` th) THEN
      MP_TAC(SPEC `ring_vector_basis a 2:R^2` th)) THEN
    REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENTS_2;
                 RING_VECTOR_RING_VECTOR_BASIS] THEN
    SIMP_TAC[ring_vector_basis; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
                 RING_ADD_LZERO; RING_SUB_RZERO] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `~(ring_sub a (ring_matrix_det a (M:R^2^2)) (ring_1 a) IN j)` THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ring_matrix_det; DIMINDEX_2; RING_DET_NUMSEG_2] THEN
  SUBGOAL_THEN
   `ring_sub a (ring_sub a (ring_mul a ((M:R^2^2)$1$1) (M$2$2))
                           (ring_mul a (M$1$2) (M$2$1))) (ring_1 a) =
    ring_sub a (ring_add a (ring_mul a (ring_sub a (M$1$1) (ring_1 a))
                                       (M$2$2))
                           (ring_sub a (M$2$2) (ring_1 a)))
               (ring_mul a (M$1$2) (M$2$1))`
  SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[IN_RING_IDEAL_RMUL];
    ASM_SIMP_TAC[IN_RING_IDEAL_RMUL]]);;

let RING_VECTOR_MODULE_SPAN = prove
 (`!(a:R ring) (s:R^N->bool) (J:R^N->bool).
        (!y. y IN s ==> ring_vector a y) /\
        J = module_span a (ring_vector_module a) s
        ==> submodule a (ring_vector_module a) J /\ s SUBSET J /\
            (!t. submodule a (ring_vector_module a) t /\ s SUBSET t
                 ==> J SUBSET t)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  SIMP_TAC[SUBMODULE_MODULE_SPAN; MODULE_RING_VECTOR_MODULE] THEN
  REWRITE_TAC[ring_vector_module] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
    ASM_REWRITE_TAC[RING_VECTOR_GROUP; SUBSET; IN_ELIM_THM];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]);;

let RING_VECTOR_PREIMAGE_SUBMODULE_2 = prove
 (`!(a:R ring) (M:R^2^2) (J:R^2->bool).
        ring_matrix a M /\ submodule a (ring_vector_module a) J
        ==> submodule a (ring_vector_module a)
             {x | ring_vector a x /\ ring_matrix_vector_mul a M x IN J}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBMODULE_RING_VECTOR_MODULE] THEN
  STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_0] THEN
  SUBGOAL_THEN
   `ring_vector a ((lambda i. ring_0 a):R^2) /\
    (!(x:R^2) (y:R^2). ring_vector a x /\ ring_vector a y
               ==> ring_vector a ((lambda i. ring_add a (x$i) (y$i)):R^2)) /\
    (!c x:R^2. c IN ring_carrier a /\ ring_vector a x
               ==> ring_vector a ((lambda i. ring_mul a c (x$i)):R^2))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[ring_vector; LAMBDA_BETA; RING_0; RING_ADD; RING_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN
     `ring_matrix_vector_mul a (M:R^2^2)
        (lambda i. ring_add a ((x:R^2)$i) ((y:R^2)$i)) =
      lambda i. ring_add a ((ring_matrix_vector_mul a M x)$i)
                           ((ring_matrix_vector_mul a M y)$i)`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`a:R ring`; `M:R^2^2`;
                   `(lambda i. ring_add a ((x:R^2)$i) ((y:R^2)$i)):R^2`]
      RING_MATRIX_VECTOR_MUL_COMPONENTS_2) THEN
    MP_TAC(ISPECL [`a:R ring`; `M:R^2^2`; `x:R^2`]
      RING_MATRIX_VECTOR_MUL_COMPONENTS_2) THEN
    MP_TAC(ISPECL [`a:R ring`; `M:R^2^2`; `y:R^2`]
      RING_MATRIX_VECTOR_MUL_COMPONENTS_2) THEN
    ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; LAMBDA_BETA; ARITH] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    UNDISCH_TAC `ring_matrix a (M:R^2^2)` THEN
    UNDISCH_TAC `ring_vector a (y:R^2)` THEN
    UNDISCH_TAC `ring_vector a (x:R^2)` THEN
    REWRITE_TAC[ring_vector; ring_matrix; DIMINDEX_2; FORALL_1_2;
                FORALL_1_2_2] THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_LMUL]]);;

let RING_VECTOR_SPAN_DISPLACEMENTS_STABLE_2 = prove
 (`!(a:R ring) (D:X->bool) (H:X->bool) (r:X->R^2^2) (J:R^2->bool) (d:X).
        (!g. g IN D ==> ring_matrix a (r g)) /\ H SUBSET D /\
        (!d s. d IN D /\ s IN H
               ==> ?s'. s' IN H /\
                        ring_matrix_mul a (r d) (r s) =
                        ring_matrix_mul a (r s') (r d)) /\
        J = module_span a (ring_vector_module a)
              {(lambda i. ring_sub a (ring_matrix_vector_mul a (r g) x$i)
                                     (x$i)):R^2 |
               g,x | g IN H /\ ring_vector a x} /\
        d IN D
        ==> !x. x IN J ==> ring_matrix_vector_mul a (r d) x IN J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:R ring`;
    `{(lambda i. ring_sub a (ring_matrix_vector_mul a ((r:X->R^2^2) g) x$i)
                           (x$i)):R^2 | g,x | g IN H /\ ring_vector a x}`;
    `J:R^2->bool`] RING_VECTOR_MODULE_SPAN) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN
    SIMP_TAC[RING_VECTOR_LAMBDA_SUB; RING_VECTOR_MATRIX_VECTOR_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `J:R^2->bool`)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(MP_TAC o SPEC
   `{x:R^2 | ring_vector a x /\
             ring_matrix_vector_mul a ((r:X->R^2^2) d) x IN J}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_VECTOR_PREIMAGE_SUBMODULE_2 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:X`; `x:R^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:X) IN D /\ ring_matrix a ((r:X->R^2^2) g) /\
                ring_matrix a ((r:X->R^2^2) d)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB; RING_VECTOR_MATRIX_VECTOR_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`d:X`; `g:X`] o
    check (fun th -> is_forall(concl th) &&
                     can (find_term (fun t -> is_const t &&
                            fst(dest_const t) = "ring_matrix_mul"))
                         (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':X` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_matrix_vector_mul a ((r:X->R^2^2) d)
      (lambda i. ring_sub a (ring_matrix_vector_mul a (r g) x$i) (x$i)) =
    (lambda i. ring_sub a
       (ring_matrix_vector_mul a (r g')
          (ring_matrix_vector_mul a (r d) x)$i)
       ((ring_matrix_vector_mul a (r d) x)$i)):R^2`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SUB; RING_VECTOR_MATRIX_VECTOR_MUL;
                 GSYM RING_MATRIX_VECTOR_MUL_ASSOC] THEN
    SUBGOAL_THEN `(g':X) IN D` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC;
                 RING_VECTOR_MATRIX_VECTOR_MUL];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL]]);;

let RING_VECTOR_SPAN_RESIDUAL_DET_2 = prove
 (`!(a:R ring) (j:R->bool) (H:X->bool) (r:X->R^2^2) (J:R^2->bool)
    (P0:R^2^2).
        maximal_ideal a j /\
        J = module_span a (ring_vector_module a)
              {(lambda i. ring_sub a (ring_matrix_vector_mul a (r g) x$i)
                                     (x$i)):R^2 |
               g,x | g IN H /\ ring_vector a x} /\
        ring_matrix a P0 /\ ring_unit a (ring_matrix_det a P0) /\
        (!g x. g IN H /\ ring_vector a x
               ==> ring_sub a
                    (ring_mul a (P0$1$1)
                      (ring_sub a (ring_matrix_vector_mul a (r g) x$2) (x$2)))
                    (ring_mul a (P0$2$1)
                      (ring_sub a (ring_matrix_vector_mul a (r g) x$1) (x$1)))
                   IN j)
        ==> !u v. u IN J /\ v IN J
                  ==> ring_sub a (ring_mul a (u$1) (v$2))
                                 (ring_mul a (u$2) (v$1)) IN j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `(P0:R^2^2)$1$1 IN ring_carrier a /\ P0$1$2 IN ring_carrier a /\
    P0$2$1 IN ring_carrier a /\ P0$2$2 IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix a (P0:R^2^2)` THEN
    SIMP_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`a:R ring`;
    `{(lambda i. ring_sub a (ring_matrix_vector_mul a ((r:X->R^2^2) g) x$i)
                           (x$i)):R^2 | g,x | g IN H /\ ring_vector a x}`;
    `J:R^2->bool`] RING_VECTOR_MODULE_SPAN) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN
    SIMP_TAC[RING_VECTOR_LAMBDA_SUB; RING_VECTOR_MATRIX_VECTOR_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `J:R^2->bool`)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(MP_TAC o SPEC
   `{u:R^2 | ring_vector a u /\
             ring_sub a (ring_mul a ((P0:R^2^2)$1$1) (u$2))
                        (ring_mul a (P0$2$1) (u$1)) IN j}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBMODULE_RING_VECTOR_MODULE; IN_ELIM_THM] THEN
      SIMP_TAC[] THEN
      SIMP_TAC[ring_vector; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH] THEN
      ASM_SIMP_TAC[RING_0; RING_ADD; RING_MUL; RING_MUL_RZERO;
                   RING_SUB_REFL] THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_0] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_MUL] THENL
       [SUBGOAL_THEN
         `ring_sub a (ring_mul a ((P0:R^2^2)$1$1)
                        (ring_add a ((x:R^2)$2) ((y:R^2)$2)))
                     (ring_mul a (P0$2$1) (ring_add a (x$1) (y$1))) =
          ring_add a (ring_sub a (ring_mul a (P0$1$1) (x$2))
                                 (ring_mul a (P0$2$1) (x$1)))
                     (ring_sub a (ring_mul a (P0$1$1) (y$2))
                                 (ring_mul a (P0$2$1) (y$1)))`
        SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[IN_RING_IDEAL_ADD]];
        SUBGOAL_THEN
         `ring_sub a (ring_mul a ((P0:R^2^2)$1$1)
                        (ring_mul a c ((x:R^2)$2)))
                     (ring_mul a (P0$2$1) (ring_mul a c (x$1))) =
          ring_mul a c (ring_sub a (ring_mul a (P0$1$1) (x$2))
                                   (ring_mul a (P0$2$1) (x$1)))`
        SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[IN_RING_IDEAL_LMUL]]];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB; RING_VECTOR_MATRIX_VECTOR_MUL] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN `~((P0:R^2^2)$1$1 IN j /\ P0$2$1 IN j)` ASSUME_TAC THENL
   [STRIP_TAC THEN
    UNDISCH_TAC `ring_unit a (ring_matrix_det a (P0:R^2^2))` THEN
    ASM_SIMP_TAC[ring_matrix_det; DIMINDEX_2; RING_DET_NUMSEG_2] THEN
    MATCH_MP_TAC(SET_RULE
     `!u:R. u IN j /\ DISJOINT j {x | ring_unit (a:R ring) x}
           ==> ~(ring_unit a u)`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_RMUL; IN_RING_IDEAL_LMUL];
      ASM_SMT_TAC[PROPER_IDEAL_UNIT; MAXIMAL_IMP_PROPER_IDEAL]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:R^2`; `v:R^2`] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_VECTOR_DET_2_IN_MAXIMAL_IDEAL THEN
  EXISTS_TAC `(lambda i. (P0:R^2^2)$i$1):R^2` THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN ASM_REWRITE_TAC[]);;

let RING_VECTOR_SPAN_ORDINARY_LINE_2 = prove
 (`!(a:R ring) (j:R->bool) (D:X->bool) (H:X->bool) (r:X->R^2^2)
    (J:R^2->bool) (s0:X) (z:R) (P0:R^2^2).
        local_ring a /\ maximal_ideal a j /\ FINITE(ring_carrier a) /\
        (!g. g IN D ==> ring_matrix a (r g)) /\ H SUBSET D /\
        (!d s. d IN D /\ s IN H
               ==> ?s'. s' IN H /\
                        ring_matrix_mul a (r d) (r s) =
                        ring_matrix_mul a (r s') (r d)) /\
        J = module_span a (ring_vector_module a)
              {(lambda i. ring_sub a (ring_matrix_vector_mul a (r g) x$i)
                                     (x$i)):R^2 |
               g,x | g IN H /\ ring_vector a x} /\
        ring_matrix a P0 /\ ring_unit a (ring_matrix_det a P0) /\
        (!g x. g IN H /\ ring_vector a x
               ==> ring_sub a
                    (ring_mul a (P0$1$1)
                      (ring_sub a (ring_matrix_vector_mul a (r g) x$2) (x$2)))
                    (ring_mul a (P0$2$1)
                      (ring_sub a (ring_matrix_vector_mul a (r g) x$1) (x$1)))
                   IN j) /\
        s0 IN H /\
        ~(ring_sub a (ring_matrix_det a (r s0)) (ring_1 a) IN j) /\
        z IN ring_carrier a /\ ring_unit a (ring_sub a (ring_1 a) z) /\
        (!n x. x IN J /\ x$1 IN ideal_pow a j n /\ x$2 IN ideal_pow a j n
               ==> ring_sub a (ring_matrix_vector_mul a (r s0) x$1)
                              (ring_mul a z (x$1)) IN ideal_pow a j (n + 1) /\
                   ring_sub a (ring_matrix_vector_mul a (r s0) x$2)
                              (ring_mul a z (x$2)) IN ideal_pow a j (n + 1))
        ==> ?P:R^2^2.
              ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
              J = ring_vector_line a (lambda i. P$i$1) /\
              (!g. g IN D
                   ==> ring_matrix_vector_mul a (r g) (lambda i. P$i$1) IN
                       ring_vector_line a (lambda i. P$i$1)) /\
              (!g x. g IN H /\ ring_vector a x
                     ==> (lambda i. ring_sub a
                                     (ring_matrix_vector_mul a (r g) x$i)
                                     (x$i)):R^2 IN
                         ring_vector_line a (lambda i. P$i$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!d x:R^2. d IN D /\ x IN J
              ==> ring_matrix_vector_mul a ((r:X->R^2^2) d) x IN J`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `D:X->bool`; `H:X->bool`; `r:X->R^2^2`;
                   `J:R^2->bool`; `d:X`]
      RING_VECTOR_SPAN_DISPLACEMENTS_STABLE_2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v:R^2. u IN J /\ v IN J
              ==> ring_sub a (ring_mul a (u$1) (v$2))
                             (ring_mul a (u$2) (v$1)) IN j`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_VECTOR_SPAN_RESIDUAL_DET_2 THEN
    MAP_EVERY EXISTS_TAC [`H:X->bool`; `r:X->R^2^2`; `P0:R^2^2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`a:R ring`;
    `{(lambda i. ring_sub a (ring_matrix_vector_mul a ((r:X->R^2^2) g) x$i)
                           (x$i)):R^2 | g,x | g IN H /\ ring_vector a x}`;
    `J:R^2->bool`] RING_VECTOR_MODULE_SPAN) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN
    SIMP_TAC[RING_VECTOR_LAMBDA_SUB; RING_VECTOR_MATRIX_VECTOR_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `J:R^2->bool`)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN `ring_matrix a ((r:X->R^2^2) s0)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:R^2. x IN J ==> ring_vector a x` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_RING_VECTOR_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `J:R^2->bool`;
                 `(r:X->R^2^2) s0`; `z:R`]
    RING_VECTOR_FIXED_ZERO_IDEAL_POW_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `(r:X->R^2^2) s0`]
    RING_MATRIX_DET_SUB_1_UNIMODULAR_2) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:R^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x:R^2. ring_vector a x
            ==> (lambda i. ring_sub a
                   (ring_matrix_vector_mul a ((r:X->R^2^2) s0) x$i)
                   (x$i)):R^2 IN J`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?x:R^2. x IN J /\ ~(x$1 IN j /\ x$2 IN j)` ASSUME_TAC THENL
   [EXISTS_TAC
     `(lambda i. ring_sub a
         (ring_matrix_vector_mul a ((r:X->R^2^2) s0) x0$i)
         ((x0:R^2)$i)):R^2` THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `J:R^2->bool`;
                 `(r:X->R^2^2) s0`] RING_VECTOR_SUBMODULE_LINE_COLUMN_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:R^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `P:R^2^2` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(lambda i. (P:R^2^2)$i$1):R^2 IN J` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `J:R^2->bool`)) THEN
    MATCH_MP_TAC RING_VECTOR_LINE_SELF THEN
    UNDISCH_TAC `ring_matrix a (P:R^2^2)` THEN
    SIMP_TAC[ring_matrix; ring_vector; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2;
             FORALL_1_2_2; ARITH];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `J:R^2->bool`)) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* FO3 and FO4: the residual facts at a place (the residual line lifted to a *)
(* unit-det frame, inertia normal in the decomposition group) and the step   *)
(* from level n to level n + 1.                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A unit-det Q over a/j whose first column holds every residual inertia     *)
(* displacement lifts to a unit-det P0 over a (a local, j maximal) with the  *)
(* displacement determinants against the first column of P0 in j.           *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_LINE_RESIDUAL_LIFT_2 = prove
 (`!(a:R ring) (j:R->bool) (H:X->bool) (r:X->R^2^2) (Q:(R->bool)^2^2).
        local_ring a /\ maximal_ideal a j /\
        (!g. g IN H ==> ring_matrix a (r g)) /\
        ring_matrix (quotient_ring a j) Q /\
        ring_unit (quotient_ring a j)
          (ring_matrix_det (quotient_ring a j) Q) /\
        (!g y. g IN H /\ ring_vector (quotient_ring a j) y
               ==> (lambda i. ring_sub (quotient_ring a j)
                      (ring_matrix_vector_mul (quotient_ring a j)
                         (ring_matrix_map (ring_coset a j) (r g)) y$i)
                      (y$i)):(R->bool)^2 IN
                   ring_vector_line (quotient_ring a j) (lambda i. Q$i$1))
        ==> ?P0:R^2^2.
              ring_matrix a P0 /\ ring_unit a (ring_matrix_det a P0) /\
              ring_matrix_map (ring_coset a j) P0 = Q /\
              (!g x. g IN H /\ ring_vector a x
                     ==> ring_sub a
                          (ring_mul a (P0$1$1)
                            (ring_sub a (ring_matrix_vector_mul a (r g) x$2)
                                        (x$2)))
                          (ring_mul a (P0$2$1)
                            (ring_sub a (ring_matrix_vector_mul a (r g) x$1)
                                        (x$1)))
                         IN j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(quotient_ring a j)
        ==> ?x:R. x IN ring_carrier a /\ ring_coset a j x = y`
  MP_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC] THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `w:(R->bool)->R` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  EXISTS_TAC
   `(lambda i k. (w:(R->bool)->R) ((Q:(R->bool)^2^2)$i$k)):R^2^2` THEN
  ABBREV_TAC
   `P0:R^2^2 = lambda i k. (w:(R->bool)->R) ((Q:(R->bool)^2^2)$i$k)` THEN
  SUBGOAL_THEN
   `ring_matrix a (P0:R^2^2) /\ ring_matrix_map (ring_coset a j) P0 = Q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P0" THEN
    UNDISCH_TAC `ring_matrix (quotient_ring a j) (Q:(R->bool)^2^2)` THEN
    REWRITE_TAC[ring_matrix; CART_EQ; DIMINDEX_2; FORALL_1_2;
                FORALL_1_2_2] THEN
    SIMP_TAC[ring_matrix_map; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`a:R ring`; `quotient_ring a (j:R->bool)`;
                   `ring_coset a (j:R->bool)`; `P0:R^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ring_unit (quotient_ring a j)
        (ring_matrix_det (quotient_ring a j) (Q:(R->bool)^2^2))` THEN
    ASM_SIMP_TAC[RING_UNIT_QUOTIENT_RING_MAXIMAL; RING_MATRIX_DET] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `j:R->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_matrix_det a (P0:R^2^2)`) THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:X`; `x:R^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix a ((r:X->R^2^2) g)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`g:X`; `(lambda i. ring_coset a j ((x:R^2)$i)):(R->bool)^2`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ring_vector a (x:R^2)` THEN
    REWRITE_TAC[ring_vector] THEN SIMP_TAC[LAMBDA_BETA] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `quotient_ring a (j:R->bool)`;
                 `ring_coset a (j:R->bool)`; `(r:X->R^2^2) g`; `x:R^2`]
    RING_MATRIX_VECTOR_MUL_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_RING_VECTOR_LINE; CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:R->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(P0:R^2^2)$1$1 IN ring_carrier a /\ P0$2$1 IN ring_carrier a /\
    (x:R^2)$1 IN ring_carrier a /\ x$2 IN ring_carrier a /\
    ring_matrix_vector_mul a ((r:X->R^2^2) g) x$1 IN ring_carrier a /\
    ring_matrix_vector_mul a (r g) x$2 IN ring_carrier a /\
    (Q:(R->bool)^2^2)$1$1 IN ring_carrier(quotient_ring a j) /\
    Q$2$1 IN ring_carrier(quotient_ring a j)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:R ring`; `(r:X->R^2^2) g`; `x:R^2`]
      RING_VECTOR_MATRIX_VECTOR_MUL) THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_vector a (x:R^2)`; `ring_matrix a (P0:R^2^2)`;
      `ring_matrix (quotient_ring a j) (Q:(R->bool)^2^2)`] THEN
    REWRITE_TAC[ring_matrix; ring_vector; DIMINDEX_2; FORALL_1_2;
                FORALL_1_2_2] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset a j ((P0:R^2^2)$1$1) = (Q:(R->bool)^2^2)$1$1 /\
    ring_coset a j (P0$2$1) = Q$2$1`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `Q:(R->bool)^2^2`)) THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset a j
     (ring_sub a
       (ring_mul a ((P0:R^2^2)$1$1)
         (ring_sub a (ring_matrix_vector_mul a ((r:X->R^2^2) g) x$2)
                     ((x:R^2)$2)))
       (ring_mul a (P0$2$1)
         (ring_sub a (ring_matrix_vector_mul a (r g) x$1) (x$1)))) =
    ring_0 (quotient_ring a j)`
  MP_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th; RING_SUB; RING_MUL]) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub (s:(R->bool)ring) (ring_mul s b1 (ring_mul s c b2))
        (ring_mul s b2 (ring_mul s c b1)) = ring_0 s`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[QUOTIENT_RING_0] THEN DISCH_TAC THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; lhand w]
      RING_COSET_EQ_IDEAL)) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* FO3a: the residual ordinary condition at (v,m) gives P0 over a.           *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ORDINARY_AT_RESIDUAL_LIFT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (j:R->bool)
    (r:(B->B)->R^2^2) p v m.
        local_ring a /\ maximal_ideal a j /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_ordinary_at (k,l) h (quotient_ring a j)
          (\g. ring_matrix_map (ring_coset a j) (r g)) p /\
        valuation_lies_over l (v,m) p
        ==> ?P0:R^2^2.
              ring_matrix a P0 /\ ring_unit a (ring_matrix_det a P0) /\
              (!g x. g IN group_carrier
                           (inertia_group(k,l) h (subring_generated l v) m) /\
                     ring_vector a x
                     ==> ring_sub a
                          (ring_mul a (P0$1$1)
                            (ring_sub a (ring_matrix_vector_mul a (r g) x$2)
                                        (x$2)))
                          (ring_mul a (P0$2$1)
                            (ring_sub a (ring_matrix_vector_mul a (r g) x$1)
                                        (x$1)))
                         IN j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`] o
    GEN_REWRITE_RULE I [galois_rep_ordinary_at]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(R->bool)^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`a:R ring`; `j:R->bool`;
    `group_carrier(inertia_group(k,l) (h:A->B) (subring_generated l v) m)`;
    `r:(B->B)->R^2^2`; `Q:(R->bool)^2^2`]
   RING_VECTOR_LINE_RESIDUAL_LIFT_2) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC BETA_RULE THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[inertia_group] THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `g:B->B`) THEN ANTS_TAC THENL
     [ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      SIMP_TAC[]];
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The conjugation hypothesis of FO5's local core.                           *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_NORMAL_SUBGROUP_MATRIX_CONJUGATE = prove
 (`!(G:A group) (a:R ring) (r:A->R^N^N) (n:A->bool).
        group_homomorphism(G,general_linear_group a) r /\
        n normal_subgroup_of G
        ==> !d s. d IN group_carrier G /\ s IN n
                  ==> ?s'. s' IN n /\
                           ring_matrix_mul a (r d) (r s) =
                           ring_matrix_mul a (r s') (r d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`d:A`; `s:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORMAL_SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `group_conjugation G (d:A) s` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [NORMAL_SUBGROUP_CONJUGATION]) THEN
    DISCH_THEN(MP_TAC o SPEC `d:A`) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_conjugation G (d:A) s IN group_carrier G` ASSUME_TAC
  THENL [ASM_SIMP_TAC[group_conjugation; GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[group_conjugation; GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
               GROUP_MUL_LINV; GROUP_MUL_RID]);;

let QBAR_INERTIA_GROUP_NORMAL_DECOMPOSITION_GROUP = prove
 (`!(l:B ring) v m.
        ring_char l = 0 /\
        algebraic_extension(subfield_generated l {},l) I /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m
        ==> group_carrier
             (inertia_group(subfield_generated l {},l) I
               (subring_generated l v) m) normal_subgroup_of
            decomposition_group(subfield_generated l {},l) I
              (m INTER ring_carrier(ring_of_integers l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC INERTIA_GROUP_NORMAL_SUBGROUP THEN
  REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS] THEN
  MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
  MATCH_MP_TAC VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS THEN
  EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[]);;

let GALOIS_REP_DECOMPOSITION_INERTIA_CONJUGATE = prove
 (`!(l:B ring) (a:R ring) (r:(B->B)->R^N^N) v m.
        ring_char l = 0 /\
        algebraic_extension(subfield_generated l {},l) I /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        group_homomorphism(galois_group(subfield_generated l {},l) I,
                           general_linear_group a) r
        ==> (!g. g IN group_carrier
                       (decomposition_group(subfield_generated l {},l)
                          I (m INTER ring_carrier(ring_of_integers l)))
                 ==> ring_matrix a (r g)) /\
            group_carrier
             (inertia_group(subfield_generated l {},l) I
               (subring_generated l v) m) SUBSET
            group_carrier
             (decomposition_group(subfield_generated l {},l) I
               (m INTER ring_carrier(ring_of_integers l))) /\
            (!d s. d IN group_carrier
                         (decomposition_group
                           (subfield_generated l {},l) I
                           (m INTER ring_carrier(ring_of_integers l))) /\
                   s IN group_carrier
                         (inertia_group(subfield_generated l {},l) I
                            (subring_generated l v) m)
                   ==> ?s'. s' IN group_carrier
                                (inertia_group
                                  (subfield_generated l {},l) I
                                  (subring_generated l v) m) /\
                            ring_matrix_mul a (r d) (r s) =
                            ring_matrix_mul a (r s') (r d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
    QBAR_INERTIA_GROUP_NORMAL_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `g:B->B`) THEN ASM_SIMP_TAC[];
    ASM_MESON_TAC[NORMAL_SUBGROUP_OF_IMP_SUBSET];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_NORMAL_SUBGROUP_MATRIX_CONJUGATE THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[decomposition_group] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[]]);;

let GALOIS_REP_ORDINARY_LINE_OF_INERTIA_STEP = prove
 (`!(l:B ring) (a:R ring) (j:R->bool) (r:(B->B)->R^2^2) p v m
    (J:R^2->bool) (s0:B->B) (z:R).
        ring_char l = 0 /\
        algebraic_extension(subfield_generated l {},l) I /\
        local_ring a /\ maximal_ideal a j /\ FINITE(ring_carrier a) /\
        group_homomorphism(galois_group(subfield_generated l {},l) I,
                           general_linear_group a) r /\
        galois_rep_ordinary_at (subfield_generated l {},l) I
          (quotient_ring a j) (\g. ring_matrix_map (ring_coset a j) (r g))
          p /\
        valuation_lies_over l (v,m) p /\
        J = module_span a (ring_vector_module a)
              {(lambda i. ring_sub a (ring_matrix_vector_mul a (r g) x$i)
                                     (x$i)):R^2 |
               g,x | g IN group_carrier
                            (inertia_group(subfield_generated l {},l)
                               I (subring_generated l v) m) /\
                     ring_vector a x} /\
        s0 IN group_carrier
               (inertia_group(subfield_generated l {},l) I
                  (subring_generated l v) m) /\
        ~(ring_sub a (ring_matrix_det a (r s0)) (ring_1 a) IN j) /\
        z IN ring_carrier a /\ ring_unit a (ring_sub a (ring_1 a) z) /\
        (!n x. x IN J /\ x$1 IN ideal_pow a j n /\ x$2 IN ideal_pow a j n
               ==> ring_sub a (ring_matrix_vector_mul a (r s0) x$1)
                              (ring_mul a z (x$1)) IN ideal_pow a j (n + 1) /\
                   ring_sub a (ring_matrix_vector_mul a (r s0) x$2)
                              (ring_mul a z (x$2)) IN ideal_pow a j (n + 1))
        ==> ?P:R^2^2.
              ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
              (!g. g IN group_carrier
                         (decomposition_group
                           (subfield_generated l {},l) I
                           (m INTER ring_carrier(ring_of_integers l)))
                   ==> ring_matrix_vector_mul a (r g) (lambda i. P$i$1) IN
                       ring_vector_line a (lambda i. P$i$1)) /\
              (!g x. g IN group_carrier
                           (inertia_group(subfield_generated l {},l)
                              I (subring_generated l v) m) /\
                     ring_vector a x
                     ==> ((lambda i. ring_sub a
                             (ring_matrix_vector_mul a (r g) x$i)
                             (x$i)):R^2) IN
                         ring_vector_line a (lambda i. P$i$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL
   [`subfield_generated l {}:B ring`; `l:B ring`; `I:B->B`;
    `a:R ring`; `j:R->bool`; `r:(B->B)->R^2^2`; `p:num`; `v:B->bool`;
    `m:B->bool`] GALOIS_REP_ORDINARY_AT_RESIDUAL_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:R^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `a:R ring`; `r:(B->B)->R^2^2`; `v:B->bool`;
                 `m:B->bool`] GALOIS_REP_DECOMPOSITION_INERTIA_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:R ring`; `j:R->bool`;
    `group_carrier(decomposition_group(subfield_generated l {},l)
       (I:B->B) (m INTER ring_carrier(ring_of_integers l)))`;
    `group_carrier(inertia_group(subfield_generated l {},l)
       (I:B->B) (subring_generated l v) m)`;
    `r:(B->B)->R^2^2`; `J:R^2->bool`; `s0:B->B`; `z:R`; `P0:R^2^2`]
   RING_VECTOR_SPAN_ORDINARY_LINE_2) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* FO3c: if M - 1 maps every vector into the line of the first column b of   *)
(* a unit-det P0 modulo j, and u lies on that line modulo j, then M u is     *)
(* det(M) u modulo j. With N = M - 1: M u - det(M) u = -M adj(N) u, and      *)
(* det(P0) adj(N) u is a combination of the residual determinants of b       *)
(* against N e1, N e2 and u.                                                 *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_RESIDUAL_LINE_DET_EIGEN_2 = prove
 (`!(a:R ring) (j:R->bool) (P0:R^2^2) (M:R^2^2) (u:R^2).
        ring_ideal a j /\ ring_matrix a P0 /\
        ring_unit a (ring_matrix_det a P0) /\
        ring_matrix a M /\ ring_vector a u /\
        ring_sub a (ring_mul a (P0$1$1) (u$2)) (ring_mul a (P0$2$1) (u$1))
        IN j /\
        (!y. ring_vector a y
             ==> ring_sub a
                  (ring_mul a (P0$1$1)
                    (ring_sub a (ring_matrix_vector_mul a M y$2) (y$2)))
                  (ring_mul a (P0$2$1)
                    (ring_sub a (ring_matrix_vector_mul a M y$1) (y$1)))
                 IN j)
        ==> ring_sub a (ring_matrix_vector_mul a M u$1)
                       (ring_mul a (ring_matrix_det a M) (u$1)) IN j /\
            ring_sub a (ring_matrix_vector_mul a M u$2)
                       (ring_mul a (ring_matrix_det a M) (u$2)) IN j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(P0:R^2^2)$1$1 IN ring_carrier a /\ P0$1$2 IN ring_carrier a /\
    P0$2$1 IN ring_carrier a /\ P0$2$2 IN ring_carrier a /\
    (M:R^2^2)$1$1 IN ring_carrier a /\ M$1$2 IN ring_carrier a /\
    M$2$1 IN ring_carrier a /\ M$2$2 IN ring_carrier a /\
    (u:R^2)$1 IN ring_carrier a /\ u$2 IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_matrix a (P0:R^2^2)`; `ring_matrix a (M:R^2^2)`;
      `ring_vector a (u:R^2)`] THEN
    SIMP_TAC[ring_matrix; ring_vector; DIMINDEX_2; FORALL_1_2;
             FORALL_1_2_2];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `ring_vector_basis a 1:R^2` th) THEN
    MP_TAC(SPEC `ring_vector_basis a 2:R^2` th)) THEN
  REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENTS_2;
               RING_VECTOR_RING_VECTOR_BASIS] THEN
  SIMP_TAC[ring_vector_basis; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
               RING_ADD_LZERO; RING_SUB_RZERO] THEN
  REPEAT DISCH_TAC THEN
  UNDISCH_TAC `ring_unit a (ring_matrix_det a (P0:R^2^2))` THEN
  ASM_SIMP_TAC[ring_matrix_det; DIMINDEX_2; RING_DET_NUMSEG_2] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!b1 b2 c1 c2 m11 m12 m21 m22 u1 u2:R.
        ring_ideal a j /\
        b1 IN ring_carrier a /\ b2 IN ring_carrier a /\
        c1 IN ring_carrier a /\ c2 IN ring_carrier a /\
        m11 IN ring_carrier a /\ m12 IN ring_carrier a /\
        m21 IN ring_carrier a /\ m22 IN ring_carrier a /\
        u1 IN ring_carrier a /\ u2 IN ring_carrier a /\
        ring_unit a (ring_sub a (ring_mul a b1 c2) (ring_mul a c1 b2)) /\
        ring_sub a (ring_mul a b1 m21)
                   (ring_mul a b2 (ring_sub a m11 (ring_1 a))) IN j /\
        ring_sub a (ring_mul a b1 (ring_sub a m22 (ring_1 a)))
                   (ring_mul a b2 m12) IN j /\
        ring_sub a (ring_mul a b1 u2) (ring_mul a b2 u1) IN j
        ==> ring_sub a (ring_add a (ring_mul a m11 u1) (ring_mul a m12 u2))
             (ring_mul a (ring_sub a (ring_mul a m11 m22)
                                     (ring_mul a m12 m21)) u1) IN j /\
            ring_sub a (ring_add a (ring_mul a m21 u1) (ring_mul a m22 u2))
             (ring_mul a (ring_sub a (ring_mul a m11 m22)
                                     (ring_mul a m12 m21)) u2) IN j`
  (MP_TAC o SPECL
    [`(P0:R^2^2)$1$1`; `(P0:R^2^2)$2$1`; `(P0:R^2^2)$1$2`;
     `(P0:R^2^2)$2$2`; `(M:R^2^2)$1$1`; `(M:R^2^2)$1$2`;
     `(M:R^2^2)$2$1`; `(M:R^2^2)$2$2`; `(u:R^2)$1`; `(u:R^2)$2`]) THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!d x:R. ring_unit a d /\ x IN ring_carrier a /\ ring_mul a d x IN j
            ==> x IN j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `x:R = ring_mul a (ring_inv a d) (ring_mul a d x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LINV; RING_INV;
                   RING_UNIT_IN_CARRIER; RING_MUL_LID];
      ASM_SIMP_TAC[IN_RING_IDEAL_LMUL; RING_INV; RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub a (ring_mul a (ring_sub a (m22:R) (ring_1 a)) u1)
               (ring_mul a m12 u2) IN j /\
    ring_sub a (ring_mul a (ring_sub a m11 (ring_1 a)) u2)
               (ring_mul a m21 u1) IN j`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `ring_sub a (ring_mul a b1 c2) (ring_mul a c1 b2):R` THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1] THENL
     [W(fun (asl,w) -> SUBGOAL_THEN (mk_eq(lhand w,
       `ring_add a
         (ring_mul a (ring_sub a (ring_mul a c2 u1) (ring_mul a c1 u2))
           (ring_sub a (ring_mul a b1 (ring_sub a m22 (ring_1 a)))
                       (ring_mul a b2 (m12:R))))
         (ring_mul a
           (ring_sub a (ring_mul a c1 (ring_sub a m22 (ring_1 a)))
                       (ring_mul a c2 m12))
           (ring_sub a (ring_mul a b1 u2) (ring_mul a b2 u1)))`))
       SUBST1_TAC) THENL
       [RING_TAC;
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
        ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1]];
      W(fun (asl,w) -> SUBGOAL_THEN (mk_eq(lhand w,
       `ring_add a
         (ring_mul a
           (ring_sub a (ring_mul a c2 (ring_sub a m11 (ring_1 a)))
                       (ring_mul a c1 (m21:R)))
           (ring_sub a (ring_mul a b1 u2) (ring_mul a b2 u1)))
         (ring_mul a (ring_sub a (ring_mul a c1 u2) (ring_mul a c2 u1))
           (ring_sub a (ring_mul a b1 m21)
                       (ring_mul a b2 (ring_sub a m11 (ring_1 a)))))`))
       SUBST1_TAC) THENL
       [RING_TAC;
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
        ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [W(fun (asl,w) -> SUBGOAL_THEN (mk_eq(lhand w,
     `ring_neg a
       (ring_add a
         (ring_mul a (m11:R)
           (ring_sub a (ring_mul a (ring_sub a m22 (ring_1 a)) u1)
                       (ring_mul a m12 u2)))
         (ring_mul a m12
           (ring_sub a (ring_mul a (ring_sub a m11 (ring_1 a)) u2)
                       (ring_mul a m21 u1))))`))
     SUBST1_TAC) THENL
     [RING_TAC;
      ASM_SIMP_TAC[IN_RING_IDEAL_NEG; IN_RING_IDEAL_ADD;
                   IN_RING_IDEAL_LMUL]];
    W(fun (asl,w) -> SUBGOAL_THEN (mk_eq(lhand w,
     `ring_neg a
       (ring_add a
         (ring_mul a (m21:R)
           (ring_sub a (ring_mul a (ring_sub a m22 (ring_1 a)) u1)
                       (ring_mul a m12 u2)))
         (ring_mul a m22
           (ring_sub a (ring_mul a (ring_sub a m11 (ring_1 a)) u2)
                       (ring_mul a m21 u1))))`))
     SUBST1_TAC) THENL
     [RING_TAC;
      ASM_SIMP_TAC[IN_RING_IDEAL_NEG; IN_RING_IDEAL_ADD;
                   IN_RING_IDEAL_LMUL]]]);;

(* ------------------------------------------------------------------------- *)
(* The kill at level n: for M0, G with the residual line condition and y with *)
(* coordinates in j^n, (M0 - det M0)(G - 1) y has coordinates in j^(n+1).     *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_RESIDUAL_DISPLACEMENT_KILL_2 = prove
 (`!(a:R ring) (j:R->bool) (P0:R^2^2) (M0:R^2^2) (G:R^2^2) (y:R^2) n.
        ring_ideal a j /\ ring_matrix a P0 /\
        ring_unit a (ring_matrix_det a P0) /\
        ring_matrix a M0 /\ ring_matrix a G /\
        (!x. ring_vector a x
             ==> ring_sub a
                  (ring_mul a (P0$1$1)
                    (ring_sub a (ring_matrix_vector_mul a M0 x$2) (x$2)))
                  (ring_mul a (P0$2$1)
                    (ring_sub a (ring_matrix_vector_mul a M0 x$1) (x$1)))
                 IN j) /\
        (!x. ring_vector a x
             ==> ring_sub a
                  (ring_mul a (P0$1$1)
                    (ring_sub a (ring_matrix_vector_mul a G x$2) (x$2)))
                  (ring_mul a (P0$2$1)
                    (ring_sub a (ring_matrix_vector_mul a G x$1) (x$1)))
                 IN j) /\
        ring_vector a y /\
        y$1 IN ideal_pow a j n /\ y$2 IN ideal_pow a j n
        ==> ring_sub a
             (ring_matrix_vector_mul a M0
               ((lambda i. ring_sub a (ring_matrix_vector_mul a G y$i)
                                      (y$i)):R^2)$1)
             (ring_mul a (ring_matrix_det a M0)
               (ring_sub a (ring_matrix_vector_mul a G y$1) (y$1)))
            IN ideal_pow a j (n + 1) /\
            ring_sub a
             (ring_matrix_vector_mul a M0
               ((lambda i. ring_sub a (ring_matrix_vector_mul a G y$i)
                                      (y$i)):R^2)$2)
             (ring_mul a (ring_matrix_det a M0)
               (ring_sub a (ring_matrix_vector_mul a G y$2) (y$2)))
            IN ideal_pow a j (n + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(M0:R^2^2)$1$1 IN ring_carrier a /\ M0$1$2 IN ring_carrier a /\
    M0$2$1 IN ring_carrier a /\ M0$2$2 IN ring_carrier a /\
    (G:R^2^2)$1$1 IN ring_carrier a /\ G$1$2 IN ring_carrier a /\
    G$2$1 IN ring_carrier a /\ G$2$2 IN ring_carrier a /\
    (y:R^2)$1 IN ring_carrier a /\ y$2 IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_matrix a (M0:R^2^2)`; `ring_matrix a (G:R^2^2)`;
      `ring_vector a (y:R^2)`] THEN
    SIMP_TAC[ring_matrix; ring_vector; DIMINDEX_2; FORALL_1_2;
             FORALL_1_2_2];
    ALL_TAC] THEN
  ASSUME_TAC(ISPECL [`a:R ring`; `M0:R^2^2`] RING_MATRIX_DET) THEN
  SUBGOAL_THEN
   `ring_sub a
     (ring_add a (ring_mul a ((M0:R^2^2)$1$1)
                             (ring_sub a ((G:R^2^2)$1$1) (ring_1 a)))
                 (ring_mul a (M0$1$2) (G$2$1)))
     (ring_mul a (ring_matrix_det a M0) (ring_sub a (G$1$1) (ring_1 a)))
    IN j /\
    ring_sub a
     (ring_add a (ring_mul a (M0$2$1) (ring_sub a (G$1$1) (ring_1 a)))
                 (ring_mul a (M0$2$2) (G$2$1)))
     (ring_mul a (ring_matrix_det a M0) (G$2$1)) IN j /\
    ring_sub a
     (ring_add a (ring_mul a (M0$1$1) (G$1$2))
                 (ring_mul a (M0$1$2) (ring_sub a (G$2$2) (ring_1 a))))
     (ring_mul a (ring_matrix_det a M0) (G$1$2)) IN j /\
    ring_sub a
     (ring_add a (ring_mul a (M0$2$1) (G$1$2))
                 (ring_mul a (M0$2$2) (ring_sub a (G$2$2) (ring_1 a))))
     (ring_mul a (ring_matrix_det a M0) (ring_sub a (G$2$2) (ring_1 a)))
    IN j`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `P0:R^2^2`; `M0:R^2^2`;
     `(lambda i. ring_sub a
         (ring_matrix_vector_mul a (G:R^2^2) (ring_vector_basis a 1) $i)
         ((ring_vector_basis a 1:R^2)$i)):R^2`]
     RING_VECTOR_RESIDUAL_LINE_DET_EIGEN_2) THEN
    MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `P0:R^2^2`; `M0:R^2^2`;
     `(lambda i. ring_sub a
         (ring_matrix_vector_mul a (G:R^2^2) (ring_vector_basis a 2) $i)
         ((ring_vector_basis a 2:R^2)$i)):R^2`]
     RING_VECTOR_RESIDUAL_LINE_DET_EIGEN_2) THEN
    ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB; RING_VECTOR_MATRIX_VECTOR_MUL;
                 RING_VECTOR_RING_VECTOR_BASIS; LAMBDA_BETA; DIMINDEX_2;
                 ARITH] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENTS_2;
                 RING_VECTOR_LAMBDA_SUB; RING_VECTOR_MATRIX_VECTOR_MUL;
                 RING_VECTOR_RING_VECTOR_BASIS; LAMBDA_BETA; DIMINDEX_2;
                 ARITH] THEN
    SIMP_TAC[ring_vector_basis; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
                 RING_ADD_LZERO; RING_SUB_RZERO];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [W(fun (asl,w) -> SUBGOAL_THEN (mk_eq(lhand w,
     `ring_add a
       (ring_mul a ((y:R^2)$1)
         (ring_sub a
           (ring_add a (ring_mul a ((M0:R^2^2)$1$1)
                                   (ring_sub a ((G:R^2^2)$1$1) (ring_1 a)))
                       (ring_mul a (M0$1$2) (G$2$1)))
           (ring_mul a (ring_matrix_det a M0)
                       (ring_sub a (G$1$1) (ring_1 a)))))
       (ring_mul a (y$2)
         (ring_sub a
           (ring_add a (ring_mul a (M0$1$1) (G$1$2))
                       (ring_mul a (M0$1$2) (ring_sub a (G$2$2) (ring_1 a))))
           (ring_mul a (ring_matrix_det a M0) (G$1$2))))`))
     SUBST1_TAC);
    W(fun (asl,w) -> SUBGOAL_THEN (mk_eq(lhand w,
     `ring_add a
       (ring_mul a ((y:R^2)$1)
         (ring_sub a
           (ring_add a (ring_mul a ((M0:R^2^2)$2$1)
                                   (ring_sub a ((G:R^2^2)$1$1) (ring_1 a)))
                       (ring_mul a (M0$2$2) (G$2$1)))
           (ring_mul a (ring_matrix_det a M0) (G$2$1))))
       (ring_mul a (y$2)
         (ring_sub a
           (ring_add a (ring_mul a (M0$2$1) (G$1$2))
                       (ring_mul a (M0$2$2) (ring_sub a (G$2$2) (ring_1 a))))
           (ring_mul a (ring_matrix_det a M0)
                       (ring_sub a (G$2$2) (ring_1 a)))))`))
     SUBST1_TAC)] THEN
  TRY(ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENTS_2;
                   RING_VECTOR_LAMBDA_SUB; RING_VECTOR_MATRIX_VECTOR_MUL;
                   LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      RING_TAC THEN NO_TAC) THEN
  ASM_SIMP_TAC[IN_RING_IDEAL_ADD; RING_IDEAL_IDEAL_POW;
               RING_MUL_IN_IDEAL_POW; IDEAL_POW_1; RING_IDEAL_IMP_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The vectors w with (M0 w - z w) in the ideal h coordinatewise form a       *)
(* submodule.                                                                *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_SCALAR_SHIFT_PREIMAGE_SUBMODULE_2 = prove
 (`!(a:R ring) (M0:R^2^2) (z:R) (h:R->bool).
        ring_matrix a M0 /\ z IN ring_carrier a /\ ring_ideal a h
        ==> submodule a (ring_vector_module a)
             {w:R^2 | ring_vector a w /\
                      ring_sub a (ring_matrix_vector_mul a M0 w$1)
                                 (ring_mul a z (w$1)) IN h /\
                      ring_sub a (ring_matrix_vector_mul a M0 w$2)
                                 (ring_mul a z (w$2)) IN h}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(M0:R^2^2)$1$1 IN ring_carrier a /\ M0$1$2 IN ring_carrier a /\
    M0$2$1 IN ring_carrier a /\ M0$2$2 IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix a (M0:R^2^2)` THEN
    SIMP_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2];
    ALL_TAC] THEN
  REWRITE_TAC[SUBMODULE_RING_VECTOR_MODULE; IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `ring_vector a ((lambda i. ring_0 a):R^2)` ASSUME_TAC
    THENL [SIMP_TAC[ring_vector; LAMBDA_BETA; RING_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENTS_2; LAMBDA_BETA;
                 DIMINDEX_2; ARITH; RING_MUL_RZERO; RING_ADD_RZERO;
                 RING_SUB_REFL; RING_0; IN_RING_IDEAL_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:R^2`; `y:R^2`] THEN
    MATCH_MP_TAC(MESON[IN_RING_IDEAL_ADD]
     `!vx vy vs (p1:R) p2 q1 q2 s1 s2.
        ring_ideal a h /\
        (vx /\ vy ==> vs /\ s1 = ring_add a p1 q1 /\ s2 = ring_add a p2 q2)
        ==> (vx /\ p1 IN h /\ p2 IN h) /\ (vy /\ q1 IN h /\ q2 IN h)
            ==> vs /\ s1 IN h /\ s2 IN h`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:R^2)$1 IN ring_carrier a /\ x$2 IN ring_carrier a /\
      (y:R^2)$1 IN ring_carrier a /\ y$2 IN ring_carrier a /\
      ring_vector a ((lambda i. ring_add a (x$i) (y$i)):R^2)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`ring_vector a (x:R^2)`; `ring_vector a (y:R^2)`] THEN
      SIMP_TAC[ring_vector; DIMINDEX_2; FORALL_1_2; LAMBDA_BETA;
               RING_ADD; ARITH];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENTS_2; LAMBDA_BETA;
                 DIMINDEX_2; ARITH] THEN
    CONJ_TAC THEN RING_TAC;
    MAP_EVERY X_GEN_TAC [`c:R`; `x:R^2`] THEN
    MATCH_MP_TAC(MESON[IN_RING_IDEAL_LMUL]
     `!vx vs (c:R) p1 p2 s1 s2.
        ring_ideal a h /\
        (c IN ring_carrier a /\ vx
         ==> vs /\ s1 = ring_mul a c p1 /\ s2 = ring_mul a c p2)
        ==> c IN ring_carrier a /\ vx /\ p1 IN h /\ p2 IN h
            ==> vs /\ s1 IN h /\ s2 IN h`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:R^2)$1 IN ring_carrier a /\ x$2 IN ring_carrier a /\
      ring_vector a ((lambda i. ring_mul a c (x$i)):R^2)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_vector a (x:R^2)` THEN
      ASM_SIMP_TAC[ring_vector; DIMINDEX_2; FORALL_1_2; LAMBDA_BETA;
                   RING_MUL; ARITH];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENTS_2; LAMBDA_BETA;
                 DIMINDEX_2; ARITH] THEN
    CONJ_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* FO4 algebra: the kf_step on the inertia span J with z = det(r s0), from   *)
(* the residual line condition (FO3a) and the flat input O1 at level n.      *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_SPAN_ORDINARY_STEP_2 = prove
 (`!(a:R ring) (j:R->bool) (H:X->bool) (r:X->R^2^2) (P0:R^2^2)
    (J:R^2->bool) (s0:X).
        ring_ideal a j /\ (!g. g IN H ==> ring_matrix a (r g)) /\
        ring_matrix a P0 /\ ring_unit a (ring_matrix_det a P0) /\
        (!g x. g IN H /\ ring_vector a x
               ==> ring_sub a
                    (ring_mul a (P0$1$1)
                      (ring_sub a (ring_matrix_vector_mul a (r g) x$2) (x$2)))
                    (ring_mul a (P0$2$1)
                      (ring_sub a (ring_matrix_vector_mul a (r g) x$1) (x$1)))
                   IN j) /\
        s0 IN H /\
        J = module_span a (ring_vector_module a)
              {(lambda i. ring_sub a (ring_matrix_vector_mul a (r g) x$i)
                                     (x$i)):R^2 |
               g,x | g IN H /\ ring_vector a x} /\
        (!n x. x IN J /\ x$1 IN ideal_pow a j n /\ x$2 IN ideal_pow a j n
               ==> ?u. u IN module_span a (ring_vector_module a)
                         {(lambda i. ring_sub a
                             (ring_matrix_vector_mul a (r g) y$i)
                             (y$i)):R^2 |
                          g,y | g IN H /\ ring_vector a y /\
                                y$1 IN ideal_pow a j n /\
                                y$2 IN ideal_pow a j n} /\
                       ring_sub a (x$1) (u$1) IN ideal_pow a j (n + 1) /\
                       ring_sub a (x$2) (u$2) IN ideal_pow a j (n + 1))
        ==> !n x. x IN J /\ x$1 IN ideal_pow a j n /\
                  x$2 IN ideal_pow a j n
                  ==> ring_sub a (ring_matrix_vector_mul a (r s0) x$1)
                        (ring_mul a (ring_matrix_det a (r s0)) (x$1))
                      IN ideal_pow a j (n + 1) /\
                      ring_sub a (ring_matrix_vector_mul a (r s0) x$2)
                        (ring_mul a (ring_matrix_det a (r s0)) (x$2))
                      IN ideal_pow a j (n + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:R^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix a ((r:X->R^2^2) s0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    RING_VECTOR_MODULE_SPAN) o check (is_eq o concl)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN
    ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB; RING_VECTOR_MATRIX_VECTOR_MUL];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[SUBMODULE_RING_VECTOR_MODULE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:R^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:R^2`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:R^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`a:R ring`; `(r:X->R^2^2) s0`;
    `ring_matrix_det a ((r:X->R^2^2) s0)`;
    `ideal_pow a (j:R->bool) (n + 1)`]
    RING_VECTOR_SCALAR_SHIFT_PREIMAGE_SUBMODULE_2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_DET; RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o SPEC (rand(concl th)) o
      MATCH_MP (MESON[RING_VECTOR_MODULE_SPAN; SUBSET]
       `!s (u:R^2). u IN module_span a (ring_vector_module a) s
          ==> !t. (!y. y IN s ==> ring_vector a y) /\
                  submodule a (ring_vector_module a) t /\ s SUBSET t
                  ==> u IN t`)) THEN
    ASSUME_TAC th) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`g:X`; `y:R^2`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB; RING_VECTOR_MATRIX_VECTOR_MUL] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    MATCH_MP_TAC RING_VECTOR_RESIDUAL_DISPLACEMENT_KILL_2 THEN
    EXISTS_TAC `P0:R^2^2` THEN ASM_SIMP_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `(x:R^2)$1 IN ring_carrier a /\ x$2 IN ring_carrier a /\
    (u:R^2)$1 IN ring_carrier a /\ u$2 IN ring_carrier a /\
    ((r:X->R^2^2) s0)$1$1 IN ring_carrier a /\
    (r s0)$1$2 IN ring_carrier a /\
    (r s0)$2$1 IN ring_carrier a /\ (r s0)$2$2 IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_vector a (x:R^2)`; `ring_vector a (u:R^2)`;
      `ring_matrix a ((r:X->R^2^2) s0)`] THEN
    SIMP_TAC[ring_matrix; ring_vector; DIMINDEX_2; FORALL_1_2;
             FORALL_1_2_2];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPECL
    [`u:R^2`; `(lambda k. ring_sub a ((x:R^2)$k) ((u:R^2)$k)):R^2`]
    (CONJUNCT1(CONJUNCT2(CONJUNCT2
      (REWRITE_RULE[SUBMODULE_RING_VECTOR_MODULE] th)))))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB; RING_MATRIX_VECTOR_MUL_COMPONENTS_2;
                 LAMBDA_BETA; DIMINDEX_2; ARITH; IN_RING_IDEAL_SUB;
                 IN_RING_IDEAL_ADD; IN_RING_IDEAL_LMUL; RING_IDEAL_IDEAL_POW;
                 RING_MATRIX_DET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(lambda i. ring_add a ((u:R^2)$i)
      (((lambda k. ring_sub a ((x:R^2)$k) (u$k)):R^2)$i)):R^2 = x`
  SUBST1_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(RING_RULE `ring_add (s:R ring) q (ring_sub s p q) = p`) THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

let GALOIS_REP_ORDINARY_LINE_OF_INERTIA_LEVELS = prove
 (`!(l:B ring) (a:R ring) (j:R->bool) (r:(B->B)->R^2^2) p v m
    (J:R^2->bool) (s0:B->B).
        ring_char l = 0 /\
        algebraic_extension(subfield_generated l {},l) I /\
        local_ring a /\ maximal_ideal a j /\ FINITE(ring_carrier a) /\
        group_homomorphism(galois_group(subfield_generated l {},l) I,
                           general_linear_group a) r /\
        galois_rep_ordinary_at (subfield_generated l {},l) I
          (quotient_ring a j) (\g. ring_matrix_map (ring_coset a j) (r g))
          p /\
        valuation_lies_over l (v,m) p /\
        J = module_span a (ring_vector_module a)
              {(lambda i. ring_sub a (ring_matrix_vector_mul a (r g) x$i)
                                     (x$i)):R^2 |
               g,x | g IN group_carrier
                            (inertia_group(subfield_generated l {},l)
                               I (subring_generated l v) m) /\
                     ring_vector a x} /\
        s0 IN group_carrier
               (inertia_group(subfield_generated l {},l) I
                  (subring_generated l v) m) /\
        ~(ring_sub a (ring_matrix_det a (r s0)) (ring_1 a) IN j) /\
        (!n x. x IN J /\ x$1 IN ideal_pow a j n /\ x$2 IN ideal_pow a j n
               ==> ?u. u IN module_span a (ring_vector_module a)
                         {(lambda i. ring_sub a
                             (ring_matrix_vector_mul a (r g) y$i)
                             (y$i)):R^2 |
                          g,y | g IN group_carrier
                                  (inertia_group
                                    (subfield_generated l {},l) I
                                    (subring_generated l v) m) /\
                                ring_vector a y /\
                                y$1 IN ideal_pow a j n /\
                                y$2 IN ideal_pow a j n} /\
                       ring_sub a (x$1) (u$1) IN ideal_pow a j (n + 1) /\
                       ring_sub a (x$2) (u$2) IN ideal_pow a j (n + 1))
        ==> ?P:R^2^2.
              ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
              (!g. g IN group_carrier
                         (decomposition_group
                           (subfield_generated l {},l) I
                           (m INTER ring_carrier(ring_of_integers l)))
                   ==> ring_matrix_vector_mul a (r g) (lambda i. P$i$1) IN
                       ring_vector_line a (lambda i. P$i$1)) /\
              (!g x. g IN group_carrier
                           (inertia_group(subfield_generated l {},l)
                              I (subring_generated l v) m) /\
                     ring_vector a x
                     ==> ((lambda i. ring_sub a
                             (ring_matrix_vector_mul a (r g) x$i)
                             (x$i)):R^2) IN
                         ring_vector_line a (lambda i. P$i$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_eq o concl)) THEN
  MP_TAC(ISPECL
   [`subfield_generated l {}:B ring`; `l:B ring`; `I:B->B`;
    `a:R ring`; `j:R->bool`; `r:(B->B)->R^2^2`; `p:num`; `v:B->bool`;
    `m:B->bool`] GALOIS_REP_ORDINARY_AT_RESIDUAL_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:R^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (inertia_group(subfield_generated l {},l) I
                 (subring_generated l v) m)
        ==> ring_matrix a ((r:(B->B)->R^2^2) g)`
  ASSUME_TAC THENL
   [REWRITE_TAC[inertia_group] THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `g:B->B`) THEN ANTS_TAC THENL
     [ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_REP_ORDINARY_LINE_OF_INERTIA_STEP THEN
  MAP_EVERY EXISTS_TAC
   [`j:R->bool`; `p:num`; `J:R^2->bool`; `s0:B->B`;
    `ring_matrix_det a ((r:(B->B)->R^2^2) s0)`] THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `~(ring_sub a (ring_1 a) (ring_matrix_det a ((r:(B->B)->R^2^2) s0))
        IN j)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `ring_1 a:R`;
        `ring_matrix_det a ((r:(B->B)->R^2^2) s0)`] IN_RING_IDEAL_SUB_SYM) THEN
      ASM_SIMP_TAC[RING_1; RING_MATRIX_DET; MAXIMAL_IMP_RING_IDEAL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:R ring`; `j:R->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[RING_SUB; RING_1; RING_MATRIX_DET];
    MATCH_MP_TAC RING_VECTOR_SPAN_ORDINARY_STEP_2 THEN
    MAP_EVERY EXISTS_TAC
     [`group_carrier(inertia_group(subfield_generated l {},l)
                       (I:B->B) (subring_generated l v) m)`;
      `P0:R^2^2`] THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]]);;

(* ------------------------------------------------------------------------- *)
(* The algebra of FO6: a line over a from compatible lines at every level    *)
(* a/j^(n+1) (Krull), and the ordinary condition from its quotient levels.   *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_LINE_OF_LEVEL_DETS_2 = prove
 (`!(a:R ring) (j:R->bool) (s:R^2->bool) (w:R^2).
        local_ring a /\ noetherian_ring a /\ maximal_ideal a j /\
        ring_vector a w /\ ~(w$1 IN j /\ w$2 IN j) /\
        (!y. y IN s ==> ring_vector a y) /\
        (!n. ?b:R^2. ring_vector a b /\ ~(b$1 IN j /\ b$2 IN j) /\
                 ring_sub a (ring_mul a (b$1) (w$2)) (ring_mul a (b$2) (w$1))
                 IN ideal_pow a j (n + 1) /\
                 (!y. y IN s
                      ==> ring_sub a (ring_mul a (b$1) (y$2))
                                     (ring_mul a (b$2) (y$1))
                          IN ideal_pow a j (n + 1)))
        ==> !y. y IN s ==> y IN ring_vector_line a w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:R^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_vector a (y:R^2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:R. z IN ring_carrier a /\ ~(z IN j) ==> ring_unit a z`
  ASSUME_TAC THENL
   [UNDISCH_TAC `maximal_ideal a (j:R->bool)` THEN
    ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN
    DISCH_THEN SUBST1_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:R^2)$1 IN ring_carrier a /\ w$2 IN ring_carrier a /\
    (y:R^2)$1 IN ring_carrier a /\ y$2 IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_vector a (w:R^2)`; `ring_vector a (y:R^2)`] THEN
    SIMP_TAC[ring_vector; DIMINDEX_2; FORALL_1_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub a (ring_mul a ((w:R^2)$1) ((y:R^2)$2)) (ring_mul a (w$2) (y$1)) =
    ring_0 a`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:R ring`; `j:R->bool`] KRULL_INTERSECTION_RING_LOCAL) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL] THEN
    REWRITE_TAC[EXTENSION; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_SING] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    INDUCT_TAC THENL
     [ASM_SIMP_TAC[IDEAL_POW_0; RING_SUB; RING_MUL]; ALL_TAC] THEN
    REWRITE_TAC[ADD1] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `b:R^2` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    SUBGOAL_THEN `(b:R^2)$1 IN ring_carrier a /\ b$2 IN ring_carrier a`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_vector a (b:R^2)` THEN
      SIMP_TAC[ring_vector; DIMINDEX_2; FORALL_1_2];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:R^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    ASM_CASES_TAC `(b:R^2)$1 IN j` THENL
     [SUBGOAL_THEN `ring_unit a ((b:R^2)$2)` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MUL_LINV) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_INV o
                  MATCH_MP RING_UNIT_IN_CARRIER) THEN
      W(fun (asl,w) -> SUBGOAL_THEN (mk_eq(lhand w,
       `ring_mul a (ring_inv a ((b:R^2)$2))
         (ring_sub a
           (ring_mul a (ring_sub a (ring_mul a (b$1) ((y:R^2)$2))
                                   (ring_mul a (b$2) (y$1)))
                       ((w:R^2)$2))
           (ring_mul a (ring_sub a (ring_mul a (b$1) (w$2))
                                   (ring_mul a (b$2) (w$1)))
                       (y$2)))`)) SUBST1_TAC);
      SUBGOAL_THEN `ring_unit a ((b:R^2)$1)` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MUL_LINV) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_INV o
                  MATCH_MP RING_UNIT_IN_CARRIER) THEN
      W(fun (asl,w) -> SUBGOAL_THEN (mk_eq(lhand w,
       `ring_mul a (ring_inv a ((b:R^2)$1))
         (ring_sub a
           (ring_mul a (ring_sub a (ring_mul a (b$1) ((y:R^2)$2))
                                   (ring_mul a (b$2) (y$1)))
                       ((w:R^2)$1))
           (ring_mul a (ring_sub a (ring_mul a (b$1) (w$2))
                                   (ring_mul a (b$2) (w$1)))
                       (y$1)))`)) SUBST1_TAC)] THEN
    TRY(RING_TAC THEN NO_TAC) THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_LMUL; IN_RING_IDEAL_SUB; IN_RING_IDEAL_RMUL;
                 RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  REWRITE_TAC[ring_vector_line; IN_ELIM_THM] THEN
  ASM_CASES_TAC `(w:R^2)$1 IN j` THENL
   [SUBGOAL_THEN `ring_unit a ((w:R^2)$2)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul a ((y:R^2)$2) (ring_inv a ((w:R^2)$2))`;
    SUBGOAL_THEN `ring_unit a ((w:R^2)$1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul a ((y:R^2)$1) (ring_inv a ((w:R^2)$1))`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MUL_LINV) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_INV o
              MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A unit-det Q over a/q (q SUBSET j) whose first column holds every         *)
(* residual displacement lifts to a unit-det P0 over a with the displacement *)
(* determinants against the first column of P0 in q.                        *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_LINE_QUOTIENT_LIFT_2 = prove
 (`!(a:R ring) (j:R->bool) (q:R->bool) (H:X->bool) (r:X->R^2^2)
    (Q:(R->bool)^2^2).
        local_ring a /\ maximal_ideal a j /\ ring_ideal a q /\ q SUBSET j /\
        (!g. g IN H ==> ring_matrix a (r g)) /\
        ring_matrix (quotient_ring a q) Q /\
        ring_unit (quotient_ring a q)
          (ring_matrix_det (quotient_ring a q) Q) /\
        (!g y. g IN H /\ ring_vector (quotient_ring a q) y
               ==> (lambda i. ring_sub (quotient_ring a q)
                      (ring_matrix_vector_mul (quotient_ring a q)
                         (ring_matrix_map (ring_coset a q) (r g)) y$i)
                      (y$i)):(R->bool)^2 IN
                   ring_vector_line (quotient_ring a q) (lambda i. Q$i$1))
        ==> ?P0:R^2^2.
              ring_matrix a P0 /\ ring_unit a (ring_matrix_det a P0) /\
              ring_matrix_map (ring_coset a q) P0 = Q /\
              (!g x. g IN H /\ ring_vector a x
                     ==> ring_sub a
                          (ring_mul a (P0$1$1)
                            (ring_sub a (ring_matrix_vector_mul a (r g) x$2)
                                        (x$2)))
                          (ring_mul a (P0$2$1)
                            (ring_sub a (ring_matrix_vector_mul a (r g) x$1)
                                        (x$1)))
                         IN q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `q:R->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(quotient_ring a q)
        ==> ?x:R. x IN ring_carrier a /\ ring_coset a q x = y`
  MP_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC] THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `w:(R->bool)->R` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  EXISTS_TAC
   `(lambda i k. (w:(R->bool)->R) ((Q:(R->bool)^2^2)$i$k)):R^2^2` THEN
  ABBREV_TAC
   `P0:R^2^2 = lambda i k. (w:(R->bool)->R) ((Q:(R->bool)^2^2)$i$k)` THEN
  SUBGOAL_THEN
   `ring_matrix a (P0:R^2^2) /\ ring_matrix_map (ring_coset a q) P0 = Q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P0" THEN
    UNDISCH_TAC `ring_matrix (quotient_ring a q) (Q:(R->bool)^2^2)` THEN
    REWRITE_TAC[ring_matrix; CART_EQ; DIMINDEX_2; FORALL_1_2;
                FORALL_1_2_2] THEN
    SIMP_TAC[ring_matrix_map; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`a:R ring`; `quotient_ring a (q:R->bool)`;
                   `ring_coset a (q:R->bool)`; `P0:R^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ring_unit (quotient_ring a q)
        (ring_matrix_det (quotient_ring a q) (Q:(R->bool)^2^2))` THEN
    ASM_SIMP_TAC[RING_UNIT_QUOTIENT_RING_COSET; RING_MATRIX_DET] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:R` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(ring_matrix_det a (P0:R^2^2) IN j)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_sub a (ring_mul a (ring_matrix_det a (P0:R^2^2)) y)
          (ring_sub a (ring_mul a (ring_matrix_det a P0) y) (ring_1 a))
        IN j`
      MP_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
        ASM_SIMP_TAC[IN_RING_IDEAL_RMUL; MAXIMAL_IMP_RING_IDEAL] THEN
        ASM_SMT_TAC[SUBSET];
        ASM_SIMP_TAC[RING_MATRIX_DET; RING_RULE
         `ring_sub (r:R ring) (ring_mul r (x:R) y) (ring_sub r (ring_mul r x y)
            (ring_1 r)) = ring_1 r`] THEN
        ASM_SMT_TAC[MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:R ring`; `j:R->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_matrix_det a (P0:R^2^2)`) THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:X`; `x:R^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix a ((r:X->R^2^2) g)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`g:X`; `(lambda i. ring_coset a q ((x:R^2)$i)):(R->bool)^2`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ring_vector a (x:R^2)` THEN
    REWRITE_TAC[ring_vector] THEN SIMP_TAC[LAMBDA_BETA] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `quotient_ring a (q:R->bool)`;
                 `ring_coset a (q:R->bool)`; `(r:X->R^2^2) g`; `x:R^2`]
    RING_MATRIX_VECTOR_MUL_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_RING_VECTOR_LINE; CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:R->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(P0:R^2^2)$1$1 IN ring_carrier a /\ P0$2$1 IN ring_carrier a /\
    (x:R^2)$1 IN ring_carrier a /\ x$2 IN ring_carrier a /\
    ring_matrix_vector_mul a ((r:X->R^2^2) g) x$1 IN ring_carrier a /\
    ring_matrix_vector_mul a (r g) x$2 IN ring_carrier a /\
    (Q:(R->bool)^2^2)$1$1 IN ring_carrier(quotient_ring a q) /\
    Q$2$1 IN ring_carrier(quotient_ring a q)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:R ring`; `(r:X->R^2^2) g`; `x:R^2`]
      RING_VECTOR_MATRIX_VECTOR_MUL) THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_vector a (x:R^2)`; `ring_matrix a (P0:R^2^2)`;
      `ring_matrix (quotient_ring a q) (Q:(R->bool)^2^2)`] THEN
    REWRITE_TAC[ring_matrix; ring_vector; DIMINDEX_2; FORALL_1_2;
                FORALL_1_2_2] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset a q ((P0:R^2^2)$1$1) = (Q:(R->bool)^2^2)$1$1 /\
    ring_coset a q (P0$2$1) = Q$2$1`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `Q:(R->bool)^2^2`)) THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset a q
     (ring_sub a
       (ring_mul a ((P0:R^2^2)$1$1)
         (ring_sub a (ring_matrix_vector_mul a ((r:X->R^2^2) g) x$2)
                     ((x:R^2)$2)))
       (ring_mul a (P0$2$1)
         (ring_sub a (ring_matrix_vector_mul a (r g) x$1) (x$1)))) =
    ring_0 (quotient_ring a q)`
  MP_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th; RING_SUB; RING_MUL]) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub (s:(R->bool)ring) (ring_mul s b1 (ring_mul s c b2))
        (ring_mul s b2 (ring_mul s c b1)) = ring_0 s`) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[QUOTIENT_RING_0] THEN DISCH_TAC THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [`a:R ring`; `q:R->bool`; lhand w]
      RING_COSET_EQ_IDEAL)) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Its Galois-level form: ordinary over a/q at (v,m) gives P0 over a.        *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ORDINARY_AT_QUOTIENT_LIFT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (j:R->bool) (q:R->bool)
    (r:(B->B)->R^2^2) p v m.
        local_ring a /\ maximal_ideal a j /\ ring_ideal a q /\ q SUBSET j /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_ordinary_at (k,l) h (quotient_ring a q)
          (\g. ring_matrix_map (ring_coset a q) (r g)) p /\
        valuation_lies_over l (v,m) p
        ==> ?P0:R^2^2.
              ring_matrix a P0 /\ ring_unit a (ring_matrix_det a P0) /\
              (!g x. g IN group_carrier
                           (inertia_group(k,l) h (subring_generated l v) m) /\
                     ring_vector a x
                     ==> ring_sub a
                          (ring_mul a (P0$1$1)
                            (ring_sub a (ring_matrix_vector_mul a (r g) x$2)
                                        (x$2)))
                          (ring_mul a (P0$2$1)
                            (ring_sub a (ring_matrix_vector_mul a (r g) x$1)
                                        (x$1)))
                         IN q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`] o
    GEN_REWRITE_RULE I [galois_rep_ordinary_at]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(R->bool)^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`a:R ring`; `j:R->bool`; `q:R->bool`;
    `group_carrier(inertia_group(k,l) (h:A->B) (subring_generated l v) m)`;
    `r:(B->B)->R^2^2`; `Q:(R->bool)^2^2`]
   RING_VECTOR_LINE_QUOTIENT_LIFT_2) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC BETA_RULE THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[inertia_group] THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `g:B->B`) THEN ANTS_TAC THENL
     [ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      SIMP_TAC[]];
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* FO6 per place, algebra: unit-det P0s at every level j^(n+1) and a        *)
(* displacement of s0 off j give the D-stable line holding every H-          *)
(* displacement (a local noetherian; Krull, no completeness).                *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_ORDINARY_LINE_OF_LEVELS_2 = prove
 (`!(a:R ring) (j:R->bool) (D:X->bool) (H:X->bool) (r:X->R^2^2) (s0:X).
        local_ring a /\ noetherian_ring a /\ maximal_ideal a j /\
        (!g. g IN D ==> ring_matrix a (r g)) /\ H SUBSET D /\
        (!d s. d IN D /\ s IN H
               ==> ?s'. s' IN H /\
                        ring_matrix_mul a (r d) (r s) =
                        ring_matrix_mul a (r s') (r d)) /\
        s0 IN H /\
        ~(ring_sub a (ring_matrix_det a (r s0)) (ring_1 a) IN j) /\
        (!n. ?P0:R^2^2.
               ring_matrix a P0 /\ ring_unit a (ring_matrix_det a P0) /\
               (!g x. g IN H /\ ring_vector a x
                      ==> ring_sub a
                           (ring_mul a (P0$1$1)
                             (ring_sub a (ring_matrix_vector_mul a (r g) x$2)
                                         (x$2)))
                           (ring_mul a (P0$2$1)
                             (ring_sub a (ring_matrix_vector_mul a (r g) x$1)
                                         (x$1)))
                          IN ideal_pow a j (n + 1)))
        ==> ?P:R^2^2.
              ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
              (!g. g IN D
                   ==> ring_matrix_vector_mul a (r g) (lambda i. P$i$1) IN
                       ring_vector_line a (lambda i. P$i$1)) /\
              (!g x. g IN H /\ ring_vector a x
                     ==> ((lambda i. ring_sub a
                             (ring_matrix_vector_mul a (r g) x$i)
                             (x$i)):R^2) IN
                         ring_vector_line a (lambda i. P$i$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `!g. g IN H ==> ring_matrix a ((r:X->R^2^2) g)` ASSUME_TAC
  THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `(r:X->R^2^2) s0`]
    RING_MATRIX_DET_SUB_1_UNIMODULAR_2) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:R^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`a:R ring`; `j:R->bool`;
    `{(lambda i. ring_sub a (ring_matrix_vector_mul a ((r:X->R^2^2) g) x$i)
                            (x$i)):R^2 | g,x | g IN H /\ ring_vector a x}`;
    `(lambda i. ring_sub a (ring_matrix_vector_mul a ((r:X->R^2^2) s0) x0$i)
                           ((x0:R^2)$i)):R^2`]
   RING_VECTOR_LINE_OF_LEVEL_DETS_2) THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB; RING_VECTOR_MATRIX_VECTOR_MUL] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `P0:R^2^2` STRIP_ASSUME_TAC o
      SPEC `n:num`) THEN
    EXISTS_TAC `(lambda i. (P0:R^2^2)$i$1):R^2` THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    SUBGOAL_THEN
     `(P0:R^2^2)$1$1 IN ring_carrier a /\ P0$1$2 IN ring_carrier a /\
      P0$2$1 IN ring_carrier a /\ P0$2$2 IN ring_carrier a`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_matrix a (P0:R^2^2)` THEN
      REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2; FORALL_1_2_2] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ring_vector; DIMINDEX_2; FORALL_1_2; LAMBDA_BETA; ARITH] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix_det a (P0:R^2^2) IN j` MP_TAC THENL
     [ASM_SIMP_TAC[ring_matrix_det; DIMINDEX_2; RING_DET_NUMSEG_2] THEN
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_LMUL; IN_RING_IDEAL_RMUL];
      MP_TAC(ISPECL [`a:R ring`; `j:R->bool`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN D
        ==> ring_matrix_vector_mul a ((r:X->R^2^2) d)
             ((lambda i. ring_sub a (ring_matrix_vector_mul a (r s0) x0$i)
                                    ((x0:R^2)$i)):R^2) IN
            ring_vector_line a
             ((lambda i. ring_sub a (ring_matrix_vector_mul a (r s0) x0$i)
                                    (x0$i)):R^2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:X` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`d:X`; `s0:X`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s1:X` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_matrix a ((r:X->R^2^2) d) /\ ring_matrix a (r s0) /\
      ring_matrix a (r s1)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_vector_mul a ((r:X->R^2^2) d)
        ((lambda i. ring_sub a (ring_matrix_vector_mul a (r s0) x0$i)
                               ((x0:R^2)$i)):R^2) =
      (lambda i. ring_sub a
         (ring_matrix_vector_mul a (r s1)
            (ring_matrix_vector_mul a (r d) x0)$i)
         ((ring_matrix_vector_mul a (r d) x0)$i)):R^2`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SUB; RING_VECTOR_MATRIX_VECTOR_MUL;
                   GSYM RING_MATRIX_VECTOR_MUL_ASSOC];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`;
     `(lambda i. ring_sub a (ring_matrix_vector_mul a ((r:X->R^2^2) s0) x0$i)
                            ((x0:R^2)$i)):R^2`]
    RING_VECTOR_UNIMODULAR_COLUMN_2) THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB; RING_VECTOR_MATRIX_VECTOR_MUL] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `P:R^2^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* FO6 per place: ordinary at every level a/j^(n+1) and an inertia s0 with   *)
(* det(r s0) - 1 off j ==> the per-place body of galois_rep_ordinary_at.     *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ORDINARY_LINE_OF_QUOTIENT_LEVELS = prove
 (`!(l:B ring) (a:R ring) (j:R->bool) (r:(B->B)->R^2^2) p v m (s0:B->B).
        ring_char l = 0 /\
        algebraic_extension(subfield_generated l {},l) I /\
        local_ring a /\ noetherian_ring a /\ maximal_ideal a j /\
        group_homomorphism(galois_group(subfield_generated l {},l) I,
                           general_linear_group a) r /\
        (!n. galois_rep_ordinary_at (subfield_generated l {},l) I
               (quotient_ring a (ideal_pow a j (n + 1)))
               (\g. ring_matrix_map (ring_coset a (ideal_pow a j (n + 1)))
                                    (r g))
               p) /\
        valuation_lies_over l (v,m) p /\
        s0 IN group_carrier
               (inertia_group(subfield_generated l {},l) I
                  (subring_generated l v) m) /\
        ~(ring_sub a (ring_matrix_det a (r s0)) (ring_1 a) IN j)
        ==> ?P:R^2^2.
              ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
              (!g. g IN group_carrier
                         (decomposition_group
                           (subfield_generated l {},l) I
                           (m INTER ring_carrier(ring_of_integers l)))
                   ==> ring_matrix_vector_mul a (r g) (lambda i. P$i$1) IN
                       ring_vector_line a (lambda i. P$i$1)) /\
              (!g x. g IN group_carrier
                           (inertia_group(subfield_generated l {},l)
                              I (subring_generated l v) m) /\
                     ring_vector a x
                     ==> ((lambda i. ring_sub a
                             (ring_matrix_vector_mul a (r g) x$i)
                             (x$i)):R^2) IN
                         ring_vector_line a (lambda i. P$i$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`l:B ring`; `a:R ring`; `r:(B->B)->R^2^2`; `v:B->bool`;
                 `m:B->bool`] GALOIS_REP_DECOMPOSITION_INERTIA_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:R ring`; `j:R->bool`;
    `group_carrier(decomposition_group(subfield_generated l {},l)
       (I:B->B) (m INTER ring_carrier(ring_of_integers l)))`;
    `group_carrier(inertia_group(subfield_generated l {},l)
       (I:B->B) (subring_generated l v) m)`;
    `r:(B->B)->R^2^2`; `s0:B->B`]
   RING_VECTOR_ORDINARY_LINE_OF_LEVELS_2) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`subfield_generated l {}:B ring`; `l:B ring`; `I:B->B`;
      `a:R ring`; `j:R->bool`; `ideal_pow a (j:R->bool) (n + 1)`;
      `r:(B->B)->R^2^2`; `p:num`; `v:B->bool`; `m:B->bool`]
     GALOIS_REP_ORDINARY_AT_QUOTIENT_LIFT) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `1`; `n + 1`]
        IDEAL_POW_ANTIMONO) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; MAXIMAL_IMP_RING_IDEAL] THEN
        ARITH_TAC;
        ASM_SIMP_TAC[IDEAL_POW_1; MAXIMAL_IMP_RING_IDEAL]];
      SIMP_TAC[]];
    SIMP_TAC[]]);;

let GALOIS_REP_ORDINARY_AT_OF_QUOTIENT_LEVELS = prove
 (`!(l:B ring) (a:R ring) (j:R->bool) (r:(B->B)->R^2^2) p.
        ring_char l = 0 /\
        algebraic_extension(subfield_generated l {},l) I /\
        local_ring a /\ noetherian_ring a /\ maximal_ideal a j /\
        group_homomorphism(galois_group(subfield_generated l {},l) I,
                           general_linear_group a) r /\
        (!n. galois_rep_ordinary_at (subfield_generated l {},l) I
               (quotient_ring a (ideal_pow a j (n + 1)))
               (\g. ring_matrix_map (ring_coset a (ideal_pow a j (n + 1)))
                                    (r g))
               p) /\
        (!v m. valuation_lies_over l (v,m) p
               ==> ?s0. s0 IN group_carrier
                          (inertia_group(subfield_generated l {},l) I
                             (subring_generated l v) m) /\
                        ~(ring_sub a (ring_matrix_det a (r s0)) (ring_1 a)
                          IN j))
        ==> galois_rep_ordinary_at (subfield_generated l {},l) I a r p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [galois_rep_ordinary_at] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `a:R ring`; `j:R->bool`; `r:(B->B)->R^2^2`;
                 `p:num`; `v:B->bool`; `m:B->bool`; `s0:B->B`]
    GALOIS_REP_ORDINARY_LINE_OF_QUOTIENT_LEVELS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

let GALOIS_REP_ORDINARY_AT_RESIDUAL_QUOTIENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (j:R->bool) (q:R->bool)
    (r:(B->B)->R^2^2) p.
        ring_ideal a j /\ ring_ideal a q /\ q SUBSET j /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_ordinary_at (k,l) h (quotient_ring a j)
          (\g. ring_matrix_map (ring_coset a j) (r g)) p
        ==> galois_rep_ordinary_at (k,l) h
              (quotient_ring (quotient_ring a q) (IMAGE (ring_coset a q) j))
              (\g. ring_matrix_map
                    (ring_coset (quotient_ring a q) (IMAGE (ring_coset a q) j))
                    (ring_matrix_map (ring_coset a q) (r g))) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `q:R->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_ideal (quotient_ring a q) (IMAGE (ring_coset a q) (j:R->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_EPIMORPHIC_IMAGE THEN
    EXISTS_TAC `a:R ring` THEN ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring a (q:R->bool)`;
                 `IMAGE (ring_coset a q) (j:R->bool)`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`a:R ring`;
    `quotient_ring (quotient_ring a q) (IMAGE (ring_coset a q) (j:R->bool))`;
    `j:R->bool`;
    `ring_coset (quotient_ring a q) (IMAGE (ring_coset a q) (j:R->bool)) o
     ring_coset a (q:R->bool)`]
   QUOTIENT_RING_UNIVERSAL_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `quotient_ring a (q:R->bool)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:R`; `y:R`] THEN STRIP_TAC THEN
    REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `ring_sub a x y IN (j:R->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_COSET_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_coset a q (x:R) IN ring_carrier(quotient_ring a q) /\
      ring_coset a q (y:R) IN ring_carrier(quotient_ring a q)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`quotient_ring a (q:R->bool)`; `IMAGE (ring_coset a q) (j:R->bool)`;
      `ring_coset a q (x:R)`; `ring_coset a q (y:R)`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `quotient_ring a (q:R->bool)`;
                   `ring_coset a (q:R->bool)`] RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:R`; `y:R`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `fq:(R->bool)->((R->bool)->bool)`
      STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `group_homomorphism(galois_group(k,l) (h:A->B),
                       general_linear_group(quotient_ring a (j:R->bool)))
                      (\g. ring_matrix_map (ring_coset a j)
                             ((r:(B->B)->R^2^2) g))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\g. ring_matrix_map (ring_coset a j) ((r:(B->B)->R^2^2) g)) =
      ring_matrix_map (ring_coset a (j:R->bool)) o r`
    SUBST1_TAC THENL [SIMP_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `general_linear_group(a:R ring):(R^2^2)group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(galois_group(k,l) (h:A->B),
      general_linear_group(quotient_ring (quotient_ring a q)
                            (IMAGE (ring_coset a q) (j:R->bool))))
     (\g. ring_matrix_map (fq:(R->bool)->((R->bool)->bool))
            (ring_matrix_map (ring_coset a j) ((r:(B->B)->R^2^2) g)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\g. ring_matrix_map (fq:(R->bool)->((R->bool)->bool))
            (ring_matrix_map (ring_coset a j) ((r:(B->B)->R^2^2) g))) =
      ring_matrix_map fq o
      (\g. ring_matrix_map (ring_coset a (j:R->bool)) (r g))`
    SUBST1_TAC THENL [SIMP_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `general_linear_group(quotient_ring a (j:R->bool)):
      ((R->bool)^2^2)group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `quotient_ring a (j:R->bool)`;
    `quotient_ring (quotient_ring a q) (IMAGE (ring_coset a q) (j:R->bool))`;
    `fq:(R->bool)->((R->bool)->bool)`;
    `\g. ring_matrix_map (ring_coset a (j:R->bool)) ((r:(B->B)->R^2^2) g)`;
    `p:num`]
   GALOIS_REP_ORDINARY_AT_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_EQUIV THEN
  EXISTS_TAC
   `\g. ring_matrix_map (fq:(R->bool)->((R->bool)->bool))
          (ring_matrix_map (ring_coset a (j:R->bool))
             ((r:(B->B)->R^2^2) g))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `quotient_ring (quotient_ring a q) (IMAGE (ring_coset a q) (j:R->bool))`;
    `\g. ring_matrix_map (fq:(R->bool)->((R->bool)->bool))
          (ring_matrix_map (ring_coset a (j:R->bool))
             ((r:(B->B)->R^2^2) g))`]
   GALOIS_REP_EQUIV_REFL) THEN
  ASM_REWRITE_TAC[galois_rep_equiv] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:((R->bool)->bool)^2^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:B->B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `ring_matrix a ((r:(B->B)->R^2^2) g)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism(galois_group(k,l) (h:A->B),general_linear_group a)
                        (r:(B->B)->R^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `g:B->B` o CONJUNCT1) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_matrix_map
     (ring_coset (quotient_ring a q) (IMAGE (ring_coset a q) (j:R->bool)) o
      ring_coset a (q:R->bool))
     ((r:(B->B)->R^2^2) g)` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
  EXISTS_TAC `a:R ring` THEN ASM_SIMP_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* FO2: the flat level identity O1, first in the p-adic setting (the         *)
(* reduction kernel, the inertia quotient), then at every level of a         *)
(* representation flat at p.                                                 *)
(* ------------------------------------------------------------------------- *)

let HOPF_POINTS_PADIC_REDUCTION_KERNEL = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs
        ==> {q | q IN hopf_points (padic_integer_ring p,s,c)
                        (hs,h o padic_integer_inclusion p) /\
                 !x. x IN ring_carrier s
                     ==> ring_sub c (q x) ((h o padic_integer_inclusion p)(e x))
                         IN {y | y IN ring_carrier c /\ g y < &1}}
            subgroup_of
            hopf_point_group (padic_integer_ring p,s,c)
             (hs,h o padic_integer_inclusion p) (d,e,i) /\
            (!t q. t IN group_carrier
                         (galois_group(padic_integer_ring p,c)
                                      (h o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ g y <= &1
                        ==> g(ring_sub c (t y) y) < &1) /\
                   q IN hopf_points (padic_integer_ring p,s,c)
                         (hs,h o padic_integer_inclusion p)
                   ==> group_div
                        (hopf_point_group (padic_integer_ring p,s,c)
                          (hs,h o padic_integer_inclusion p) (d,e,i))
                        (hopf_point_action s t q) q IN
                       {q | q IN hopf_points (padic_integer_ring p,s,c)
                               (hs,h o padic_integer_inclusion p) /\
                            !x. x IN ring_carrier s
                                ==> ring_sub c (q x)
                                     ((h o padic_integer_inclusion p)(e x))
                                    IN {y | y IN ring_carrier c /\
                                            g y < &1}})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN
   `padic_integer_map p (&p) = ring_of_num (padic_integer_ring p) p`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `p:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
        concl th = `ring_monomorphism(integer_ring,padic_integer_ring p)
                                     (padic_integer_map p)`)) THEN
    REWRITE_TAC[INTEGER_RING_OF_NUM];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  ABBREV_TAC
   `m0 = ideal_generated (padic_integer_ring p)
          {padic_integer_map p (&p)}` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th =
      `ring_monomorphism(padic_integer_ring p,c:C ring) u`)) THEN
  SUBGOAL_THEN
   `(u:(num->int->bool)->C)(ring_of_num (padic_integer_ring p) p) =
    ring_of_num c p`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
  ABBREV_TAC `oc = {y | y IN ring_carrier c /\ (g:C->real) y <= &1}` THEN
  ABBREV_TAC `mc = {y | y IN ring_carrier c /\ (g:C->real) y < &1}` THEN
  SUBGOAL_THEN
   `(oc:C->bool) subring_of c /\
    maximal_ideal (subring_generated c oc) (mc:C->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["oc"; "mc"] THEN
    ASM_SIMP_TAC[NONARCHIMEDEAN_UNIT_BALL_MAXIMAL_IDEAL] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`]
      NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING) THEN
    ASM_SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | integral_element (padic_integer_ring p,c)
           (u:(num->int->bool)->C) y} = oc`
  ASSUME_TAC THENL
   [EXPAND_TAC "oc" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (u:(num->int->bool)->C) (ring_carrier(padic_integer_ring p))
    SUBSET oc`
  ASSUME_TAC THENL
   [UNDISCH_THEN
     `{y | integral_element (padic_integer_ring p,c)
             (u:(num->int->bool)->C) y} = oc`
     (fun th -> SUBST1_TAC(SYM th) THEN ASSUME_TAC th) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[INTEGRAL_ELEMENT_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN oc <=> y IN ring_carrier c /\ (g:C->real) y <= &1`
  ASSUME_TAC THENL
   [UNDISCH_THEN `{y | y IN ring_carrier c /\ (g:C->real) y <= &1} = oc`
     (fun th -> REWRITE_TAC[GSYM th] THEN ASSUME_TAC th) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,s) (hs:(num->int->bool)->B) /\
    ring_homomorphism(s,padic_integer_ring p) (e:B->(num->int->bool))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `hopf_algebra (padic_integer_ring p,s) (hs:(num->int->bool)->B)
                   (d,e,i)` THEN
    SIMP_TAC[hopf_algebra; algebra_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `PID(padic_integer_ring p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`] FINITE_FLAT_ALGEBRA_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!q x. q IN hopf_points (padic_integer_ring p,s,c) (hs,u) /\
          x IN ring_carrier s
          ==> (q:B->C) x IN oc`
  (LABEL_TAC "inoc") THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_THEN
     `{y | integral_element (padic_integer_ring p,c)
             (u:(num->int->bool)->C) y} = oc`
     (fun th -> SUBST1_TAC(SYM th) THEN ASSUME_TAC th) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC [`s:B ring`; `hs:(num->int->bool)->B`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,subring_generated c oc)
                     (u:(num->int->bool)->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num c p IN (mc:C->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `mc:C->bool`; `p:num`]
      PADIC_INTEGRAL_CLOSURE_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(padic_integer_ring p)
        ==> ((u:(num->int->bool)->C) a IN mc <=> a IN m0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{a | a IN ring_carrier(padic_integer_ring p) /\
           (u:(num->int->bool)->C) a IN mc} = m0`
    MP_TAC THENL
     [ALL_TAC; REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `subring_generated c (oc:C->bool)`;
                   `u:(num->int->bool)->C`; `mc:C->bool`]
      PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `m0 SUBSET {a | a IN ring_carrier(padic_integer_ring p) /\
                     (u:(num->int->bool)->C) a IN mc}`
    MP_TAC THENL
     [UNDISCH_THEN
       `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)} =
        m0` (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_ELIM_THM; RING_OF_NUM];
      ALL_TAC] THEN
    UNDISCH_TAC `maximal_ideal (padic_integer_ring p) m0` THEN
    REWRITE_TAC[maximal_ideal; PSUBSET] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                       (u:(num->int->bool)->C))
        ==> ring_homomorphism(c,c) t /\
            (!a. a IN ring_carrier(padic_integer_ring p) ==> t(u a) = u a) /\
            (!y. y IN ring_carrier c
                 ==> t y IN ring_carrier c /\
                     ((g:C->real)(t y) < &1 <=> g y < &1))`
  (LABEL_TAC "galois") THENL
   [X_GEN_TAC `t:C->C` THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_AUTOMORPHISM_UNIT_BALL THEN
    EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:C->C) z IN ring_carrier c` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated c oc) (mc:C->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q x. q IN hopf_points (padic_integer_ring p,s,c) (hs,u) /\
          x IN ring_carrier s
          ==> e x IN ring_carrier(padic_integer_ring p) /\
              (u:(num->int->bool)->C)(e x) IN ring_carrier c /\
              (q:B->C) x IN ring_carrier c /\ (g:C->real)(q x) <= &1`
  (LABEL_TAC "carr") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(e:B->(num->int->bool)) x IN
                  ring_carrier(padic_integer_ring p)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(q:B->C) x IN oc` MP_TAC THENL
       [USE_THEN "inoc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOPF_POINTS_REDUCTION_SUBGROUP THEN
    EXISTS_TAC `oc:C->bool` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`t:C->C`; `q:B->C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `hopf_point_action (s:B ring) (t:C->C) (q:B->C) IN
      hopf_points (padic_integer_ring p,s,c)
                  (hs:(num->int->bool)->B,u:(num->int->bool)->C)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOPF_POINT_ACTION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->(num->int->bool))->bool`;
                   `e:B->(num->int->bool)`; `i:B->B`]
      HOPF_POINT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `group_div (hopf_point_group (padic_integer_ring p,s,c)
                    (hs,u) (d,e,i))
                  (hopf_point_action s (t:C->C) (q:B->C)) q IN
        group_carrier (hopf_point_group (padic_integer_ring p,s,c)
                        (hs,(u:(num->int->bool)->C)) (d,e,i))`
      MP_TAC THENL
       [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[group_div] THEN BETA_TAC THEN
    MATCH_MP_TAC HOPF_POINTS_REDUCTION_CONGRUENT THEN
    EXISTS_TAC `oc:C->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[hopf_point_action; RESTRICTION; o_THM] THEN
    USE_THEN "galois" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "carr" (MP_TAC o SPECL [`q:B->C`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    EXPAND_TAC "mc" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_SUB]]);;

let FLAT_GALOIS_MODULE_PADIC_INERTIA_QUOTIENT = prove
 (`!p (c:C ring) h g (M:V group) (act:(C->C)->V->V) k N x.
        prime p /\ 3 <= p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        flat_galois_module (padic_integer_ring p,c)
          (h o padic_integer_inclusion p) M act /\
        (!y. y IN group_carrier M
             ==> group_pow M y (p EXP k) = group_id M) /\
        N subgroup_of M /\
        (!t y. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               y IN N
               ==> act t y IN N) /\
        x IN group_carrier
              (subgroup_generated M
                {group_div M (act t y) y | t,y |
                 t IN group_carrier(galois_group(padic_integer_ring p,c)
                                     (h o padic_integer_inclusion p)) /\
                 (!z. z IN ring_carrier c /\ g z <= &1
                      ==> g(ring_sub c (t z) z) < &1) /\
                 y IN group_carrier M}) /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p)) /\
             (!z. z IN ring_carrier c /\ g z <= &1
                  ==> g(ring_sub c (t z) z) < &1)
             ==> group_div M (act t x) x IN N)
        ==> x IN N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `PID(padic_integer_ring p)` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
    ASM_SIMP_TAC[DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1 o CONJUNCT2) THEN
  UNDISCH_TAC
   `flat_galois_module (padic_integer_ring p,c)
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p) (M:V group) (act:(C->C)->V->V)` THEN
  REWRITE_TAC[flat_galois_module] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(num->num->int->bool) ring`
   (X_CHOOSE_THEN `hs:(num->int->bool)->num->num->int->bool`
   (X_CHOOSE_THEN
     `d:(num->num->int->bool)->
        ((num->num->int->bool)#(num->num->int->bool)->num->int->bool)->bool`
   (X_CHOOSE_THEN `e:(num->num->int->bool)->num->int->bool`
   (X_CHOOSE_THEN `i:(num->num->int->bool)->num->num->int->bool`
   (X_CHOOSE_THEN `f:((num->num->int->bool)->C)->V`
     STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_algebra] o
    check (fun th -> is_const(fst(strip_comb(concl th))) &&
                     fst(dest_const(fst(strip_comb(concl th)))) =
                     "hopf_algebra")) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:(num->num->int->bool) ring`;
                 `hs:(num->int->bool)->num->num->int->bool`]
    FINITE_FLAT_ALGEBRA_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(num->num->int->bool)->bool` STRIP_ASSUME_TAC)
      THEN
  ABBREV_TAC
   `H = hopf_point_group (padic_integer_ring p,s,c)
          (hs:(num->int->bool)->num->num->int->bool,
           (h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p)
          (d:(num->num->int->bool)->
             ((num->num->int->bool)#(num->num->int->bool)->num->int->bool)->
             bool,
           e:(num->num->int->bool)->num->int->bool,
           i:(num->num->int->bool)->num->num->int->bool)` THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:(num->num->int->bool) ring`;
                 `c:C ring`; `hs:(num->int->bool)->num->num->int->bool`;
                 `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                  padic_integer_inclusion p`;
                 `d:(num->num->int->bool)->
                    ((num->num->int->bool)#(num->num->int->bool)->
                     num->int->bool)->bool`;
                 `e:(num->num->int->bool)->num->int->bool`;
                 `i:(num->num->int->bool)->num->num->int->bool`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
    check (fun th -> is_comb(concl th) &&
                     is_const(fst(strip_comb(concl th))) &&
                     fst(dest_const(fst(strip_comb(concl th)))) =
                     "group_isomorphism")) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fhom")
    (CONJUNCTS_THEN2 (LABEL_TAC "fimg") (LABEL_TAC "finj"))) THEN
  ABBREV_TAC
   `P = hopf_points (padic_integer_ring p,s,c)
          (hs:(num->int->bool)->num->num->int->bool,
           (h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p)` THEN
  SUBGOAL_THEN
   `!q:(num->num->int->bool)->C. q IN P ==> f q IN group_carrier(M:V group)`
  (LABEL_TAC "fcar") THENL
   [USE_THEN "fimg" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  (* x has a preimage q0 *)
  SUBGOAL_THEN `(x:V) IN group_carrier M` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `?q0:(num->num->int->bool)->C. q0 IN P /\ f q0 = (x:V)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "fimg" (MP_TAC o SYM) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:V`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* torsion of the points *)
  SUBGOAL_THEN
   `!q:(num->num->int->bool)->C.
        q IN P ==> group_pow H q (p EXP k) = group_id H`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(num->num->int->bool)->C` THEN DISCH_TAC THEN
    USE_THEN "finj" MATCH_MP_TAC THEN
    SUBGOAL_THEN `group_id H IN (P:((num->num->int->bool)->C)->bool) /\
                  group_pow H (q:(num->num->int->bool)->C) (p EXP k) IN P`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_ID; GROUP_POW]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "fhom" (fun th ->
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW th) THEN
      STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [group_homomorphism] th)) THEN
    DISCH_THEN(MP_TAC o SPECL [`q:(num->num->int->bool)->C`; `p EXP k`]) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the preimage of N *)
  ABBREV_TAC
   `NH = {q | q IN group_carrier H /\
              (f:((num->num->int->bool)->C)->V) q IN N}` THEN
  SUBGOAL_THEN `(NH:((num->num->int->bool)->C)->bool) subgroup_of H`
  ASSUME_TAC THENL
   [EXPAND_TAC "NH" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `M:V group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the reduction kernel *)
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:(num->num->int->bool) ring`;
                 `hs:(num->int->bool)->num->num->int->bool`;
                 `d:(num->num->int->bool)->
                    ((num->num->int->bool)#(num->num->int->bool)->
                     num->int->bool)->bool`;
                 `e:(num->num->int->bool)->num->int->bool`;
                 `i:(num->num->int->bool)->num->num->int->bool`]
    HOPF_POINTS_PADIC_REDUCTION_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `R = {q | q IN (P:((num->num->int->bool)->C)->bool) /\
             !x. x IN ring_carrier s
                 ==> ring_sub c (q x)
                      (((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                        padic_integer_inclusion p)
                       ((e:(num->num->int->bool)->num->int->bool) x))
                     IN {y | y IN ring_carrier c /\ (g:C->real) y < &1}}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "RD")) THEN
  SUBGOAL_THEN `(x:V) IN IMAGE (f:((num->num->int->bool)->C)->V) R`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`M:V group`; `IMAGE (f:((num->num->int->bool)->C)->V) R`;
      `{group_div M ((act:(C->C)->V->V) t y) y | t,y |
        t IN group_carrier(galois_group(padic_integer_ring p,c)
                            ((h:((num->int->bool)#(num->int->bool)->bool)->C)
                             o padic_integer_inclusion p)) /\
        (!z. z IN ring_carrier c /\ (g:C->real) z <= &1
             ==> g(ring_sub c (t z) z) < &1) /\
        y IN group_carrier M}`] SUBGROUP_GENERATED_MINIMAL) THEN
    ANTS_TAC THENL
     [ALL_TAC; ASM_SMT_TAC[SUBSET]] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `H:((num->num->int->bool)->C) group` THEN
      ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `w:V` THEN
    DISCH_THEN(X_CHOOSE_THEN `t:C->C` (X_CHOOSE_THEN `y:V`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
    SUBGOAL_THEN `?q:(num->num->int->bool)->C. q IN P /\ f q = (y:V)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "fimg" (MP_TAC o SYM) THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `y:V`) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `group_div H (hopf_point_action (s:(num->num->int->bool) ring) (t:C->C)
                    (q:(num->num->int->bool)->C)) q` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      USE_THEN "RD" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `hopf_point_action (s:(num->num->int->bool) ring) (t:C->C)
        (q:(num->num->int->bool)->C) IN P`
    ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC HOPF_POINT_ACTION THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "fhom" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`hopf_point_action (s:(num->num->int->bool) ring) (t:C->C)
        (q:(num->num->int->bool)->C)`; `q:(num->num->int->bool)->C`]) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term (fun u -> is_const u &&
                         fst(dest_const u) = "hopf_point_action")) (concl th)
         && can (find_term (fun u -> u = `act:(C->C)->V->V`)) (concl th)
      then MP_TAC(SPECL [`t:C->C`; `q:(num->num->int->bool)->C`] th)
      else failwith "no") THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:(num->num->int->bool)->C`
    (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  SUBGOAL_THEN `(q1:(num->num->int->bool)->C) = q0` SUBST_ALL_TAC THENL
   [USE_THEN "finj" MATCH_MP_TAC THEN
    UNDISCH_TAC `(q1:(num->num->int->bool)->C) IN R` THEN
    EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* The quotient lemma *)
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:(num->num->int->bool) ring`;
                 `hs:(num->int->bool)->num->num->int->bool`;
                 `d:(num->num->int->bool)->
                    ((num->num->int->bool)#(num->num->int->bool)->
                     num->int->bool)->bool`;
                 `e:(num->num->int->bool)->num->int->bool`;
                 `i:(num->num->int->bool)->num->num->int->bool`;
                 `b:(num->num->int->bool)->bool`; `k:num`;
                 `NH:((num->num->int->bool)->C)->bool`;
                 `q0:(num->num->int->bool)->C`]
    HOPF_POINTS_PADIC_INERTIA_QUOTIENT_TRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "NH" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [(* Galois-stable *)
    MAP_EVERY X_GEN_TAC [`t:C->C`; `q:(num->num->int->bool)->C`] THEN
    EXPAND_TAC "NH" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `hopf_point_action (s:(num->num->int->bool) ring) (t:C->C)
        (q:(num->num->int->bool)->C) IN P`
    ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC HOPF_POINT_ACTION THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term (fun u -> is_const u &&
                         fst(dest_const u) = "hopf_point_action")) (concl th)
         && can (find_term (fun u -> u = `act:(C->C)->V->V`)) (concl th)
      then MP_TAC(SPECL [`t:C->C`; `q:(num->num->int->bool)->C`] th)
      else failwith "no") THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[];
    (* q0 reduces to the counit *)
    UNDISCH_TAC `(q0:(num->num->int->bool)->C) IN R` THEN
    EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    (* displacements of q0 *)
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `hopf_point_action (s:(num->num->int->bool) ring) (t:C->C)
        (q0:(num->num->int->bool)->C) IN P`
    ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC HOPF_POINT_ACTION THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "NH" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_DIV]; ALL_TAC] THEN
    USE_THEN "fhom" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`hopf_point_action (s:(num->num->int->bool) ring) (t:C->C)
        (q0:(num->num->int->bool)->C)`; `q0:(num->num->int->bool)->C`]) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term (fun u -> is_const u &&
                         fst(dest_const u) = "hopf_point_action")) (concl th)
         && can (find_term (fun u -> u = `act:(C->C)->V->V`)) (concl th)
      then MP_TAC(SPECL [`t:C->C`; `q0:(num->num->int->bool)->C`] th)
      else failwith "no") THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[]]);;

let RING_VECTOR_SPAN_DISPLACEMENTS_STABLE_W_2 = prove
 (`!(a:R ring) (D:X->bool) (H:X->bool) (r:X->R^2^2) (W:R^2->bool)
    (J:R^2->bool) (d:X).
        (!g. g IN D ==> ring_matrix a (r g)) /\ H SUBSET D /\
        (!d s. d IN D /\ s IN H
               ==> ?s'. s' IN H /\
                        ring_matrix_mul a (r d) (r s) =
                        ring_matrix_mul a (r s') (r d)) /\
        (!y. y IN W ==> ring_vector a y) /\
        (!g y. g IN D /\ y IN W ==> ring_matrix_vector_mul a (r g) y IN W) /\
        J = module_span a (ring_vector_module a)
              {(lambda i. ring_sub a (ring_matrix_vector_mul a (r g) x$i)
                                     (x$i)):R^2 |
               g,x | g IN H /\ x IN W} /\
        d IN D
        ==> !x. x IN J ==> ring_matrix_vector_mul a (r d) x IN J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:R ring`;
    `{(lambda i. ring_sub a (ring_matrix_vector_mul a ((r:X->R^2^2) g) x$i)
                           (x$i)):R^2 | g,x | g IN H /\ (x:R^2) IN W}`;
    `J:R^2->bool`] RING_VECTOR_MODULE_SPAN) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN
    ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB; RING_VECTOR_MATRIX_VECTOR_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `J:R^2->bool`)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(MP_TAC o SPEC
   `{x:R^2 | ring_vector a x /\
             ring_matrix_vector_mul a ((r:X->R^2^2) d) x IN J}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_VECTOR_PREIMAGE_SUBMODULE_2 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:X`; `x:R^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:X) IN D /\ ring_matrix a ((r:X->R^2^2) g) /\
                ring_matrix a ((r:X->R^2^2) d) /\ ring_vector a (x:R^2)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB; RING_VECTOR_MATRIX_VECTOR_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`d:X`; `g:X`] o
    check (fun th -> is_forall(concl th) &&
                     can (find_term (fun t -> is_const t &&
                            fst(dest_const t) = "ring_matrix_mul"))
                         (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':X` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_matrix_vector_mul a ((r:X->R^2^2) d)
      (lambda i. ring_sub a (ring_matrix_vector_mul a (r g) x$i) (x$i)) =
    (lambda i. ring_sub a
       (ring_matrix_vector_mul a (r g')
          (ring_matrix_vector_mul a (r d) x)$i)
       ((ring_matrix_vector_mul a (r d) x)$i)):R^2`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_SUB; RING_VECTOR_MATRIX_VECTOR_MUL;
                 GSYM RING_MATRIX_VECTOR_MUL_ASSOC] THEN
    SUBGOAL_THEN `(g':X) IN D` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC;
                 RING_VECTOR_MATRIX_VECTOR_MUL];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

let RING_VECTOR_QUOTIENT_FREE_MODULE_2 = prove
 (`!(a:R ring) (q:R->bool).
        ring_ideal a q
        ==> group_homomorphism
             (ring_vector_group a:(R^2)group,
              FST(free_module (quotient_ring a q) {i | i < dimindex(:2)}))
             (residue_vector (dimindex(:2)) (ring_coset a q) o
              (unshift_vector:R^2->num->R)) /\
            (!(r:H->R^2^2) g (x:R^2).
                ring_matrix a (r g) /\ ring_vector a x
                ==> matrix_action (quotient_ring a q)
                      (\g. ring_matrix_map (ring_coset a q) (r g)) g
                      ((residue_vector (dimindex(:2)) (ring_coset a q) o
                        unshift_vector) x) =
                    (residue_vector (dimindex(:2)) (ring_coset a q) o
                     unshift_vector) (ring_matrix_vector_mul a (r g) x)) /\
            (!(x:R^2) (y:R^2).
                ring_vector a x /\ ring_vector a y
                ==> ((residue_vector (dimindex(:2)) (ring_coset a q) o
                      unshift_vector) x =
                     (residue_vector (dimindex(:2)) (ring_coset a q) o
                      unshift_vector) y <=>
                     ring_sub a (x$1) (y$1) IN q /\
                     ring_sub a (x$2) (y$2) IN q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FREE_MODULE; FST; SND] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `sum_group {i | i < dimindex(:2)} (\i. ring_additive_group (a:R ring))`
    THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `a:R ring`
       (INST_TYPE [`:2`,`:N`] MODULE_HOMOMORPHISM_UNSHIFT_VECTOR)) THEN
      REWRITE_TAC[FREE_MODULE; ring_vector_module; FST; SND] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)
      THEN REWRITE_TAC[];
      MP_TAC(ISPECL [`dimindex(:2)`; `a:R ring`; `quotient_ring (a:R ring) q`;
                     `ring_coset (a:R ring) q`]
        RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[FREE_MODULE; FST; SND] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM o
        CONJUNCT1) THEN
      REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`r:H->R^2^2`; `g:H`; `x:R^2`] THEN STRIP_TAC THEN
    REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`a:R ring`; `quotient_ring (a:R ring) q`;
                   `ring_coset (a:R ring) q`; `r:H->R^2^2`; `g:H`;
                   `unshift_vector(x:R^2)`] MATRIX_ACTION_RESIDUE) THEN
    ASM_SIMP_TAC[UNSHIFT_VECTOR_IN_FREE_MODULE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR];
    MAP_EVERY X_GEN_TAC [`x:R^2`; `y:R^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:R^2)$1 IN ring_carrier a /\ x$2 IN ring_carrier a /\
      (y:R^2)$1 IN ring_carrier a /\ y$2 IN ring_carrier a`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_vector; DIMINDEX_2]) THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= 1 /\ 1 <= 2 /\ 2 <= 2`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_COSET_EQ] THEN
    REWRITE_TAC[o_THM; RESIDUE_VECTOR_EQ; unshift_vector; RESTRICTION;
                IN_ELIM_THM; DIMINDEX_2] THEN
    EQ_TAC THENL
     [DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th)) THEN
      CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
      STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `i = 0 \/ i = 1` MP_TAC THENL
       [ASM_ARITH_TAC;
        DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]]]]);;

let GALOIS_REP_FLAT_AT_INERTIA_LEVELS_PADIC = prove
 (`!(l:B ring) (a:R ring) (j:R->bool) (r:(B->B)->R^2^2) p v m
    (c:C ring) hc gc (e:B->C).
        ring_char l = 0 /\ algebraically_closed_field l /\
        galois_extension(subfield_generated l {},l) I /\
        prime p /\ 3 <= p /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) hc /\
        nonarchimedean_absolute_value c gc /\
        (!x. x IN ring_carrier c
             ==> (gc x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (hc o padic_integer_inclusion p) x)) /\
        ring_monomorphism(l,c) e /\
        {x | x IN ring_carrier l /\
             integral_element (padic_integer_ring p,c)
              (hc o padic_integer_inclusion p) (e x)} = v /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        ring_ideal a j /\ FINITE(ring_carrier a) /\ ring_of_num a p IN j /\
        group_homomorphism(galois_group(subfield_generated l {},l) I,
                           general_linear_group a) r /\
        galois_rep_flat_at (subfield_generated l {},l) I a j r p
        ==> !n x. x IN module_span a (ring_vector_module a)
                         {(lambda i. ring_sub a
                             (ring_matrix_vector_mul a (r g) y$i)
                             (y$i)):R^2 |
                          g,y | g IN group_carrier
                                  (inertia_group
                                    (subfield_generated l {},l) I
                                    (subring_generated l v) m) /\
                                ring_vector a y} /\
                  x$1 IN ideal_pow a j n /\ x$2 IN ideal_pow a j n
                  ==> ?u. u IN module_span a (ring_vector_module a)
                            {(lambda i. ring_sub a
                                (ring_matrix_vector_mul a (r g) y$i)
                                (y$i)):R^2 |
                             g,y | g IN group_carrier
                                     (inertia_group
                                       (subfield_generated l {},l) I
                                       (subring_generated l v) m) /\
                                   ring_vector a y /\
                                   y$1 IN ideal_pow a j n /\
                                   y$2 IN ideal_pow a j n} /\
                          ring_sub a (x$1) (u$1) IN ideal_pow a j (n + 1) /\
                          ring_sub a (x$2) (u$2) IN ideal_pow a j (n + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:R^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring) /\ field(c:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,c)
     (hc:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,c)
     ((hc:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p) =
    galois_group(padic_number_field p,c) hc`
  (LABEL_TAC "GcEq") THENL
   [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(LABEL_TAC "IEq" o CONJUNCT2) THEN
  (* local and global Galois elements *)
  SUBGOAL_THEN
   `!t. t IN group_carrier
              (galois_group(padic_integer_ring p,c)
                ((hc:((num->int->bool)#(num->int->bool)->bool)->C) o
                 padic_integer_inclusion p))
        ==> local_galois_to_global (l,c) (e:B->C) t IN
            group_carrier
             (galois_group(subfield_generated l {},l) I) /\
            local_galois_to_global (l,c) e t IN
            group_carrier
             (decomposition_group(subfield_generated l {},l) I
               (m INTER ring_carrier(ring_of_integers l)))`
  (LABEL_TAC "L2Gd") THENL
   [GEN_TAC THEN USE_THEN "GcEq" SUBST1_TAC THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `c:C ring`; `e:B->C`; `t:C->C`]
        LOCAL_GALOIS_TO_GLOBAL) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(t:C->C) IN group_carrier
          (galois_group(padic_number_field p,c)
            (hc:((num->int->bool)#(num->int->bool)->bool)->C))` THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`p:num`; `c:C ring`;
                     `hc:((num->int->bool)#(num->int->bool)->bool)->C`;
                     `l:B ring`; `e:B->C`; `t:C->C`; `m:B->bool`]
        LOCAL_GALOIS_TO_GLOBAL_DECOMPOSITION) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier
              (galois_group(padic_integer_ring p,c)
                ((hc:((num->int->bool)#(num->int->bool)->bool)->C) o
                 padic_integer_inclusion p)) /\
        (!z. z IN ring_carrier c /\ (gc:C->real) z <= &1
             ==> gc(ring_sub c (t z) z) < &1)
        ==> local_galois_to_global (l,c) (e:B->C) t IN
            group_carrier
             (inertia_group(subfield_generated l {},l) I
               (subring_generated l v) m)`
  (LABEL_TAC "L2Gi") THENL
   [GEN_TAC THEN USE_THEN "GcEq" SUBST1_TAC THEN STRIP_TAC THEN
    USE_THEN "IEq" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `hc:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `l:B ring`; `e:B->C`; `gc:C->real`; `m:B->bool`;
                   `t:C->C`] LOCAL_GALOIS_TO_GLOBAL_INERTIA) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (inertia_group(subfield_generated l {},l) I
                 (subring_generated l v) m)
        ==> ?t. t IN group_carrier
                      (galois_group(padic_integer_ring p,c)
                        ((hc:((num->int->bool)#(num->int->bool)->bool)->C) o
                         padic_integer_inclusion p)) /\
                (!z. z IN ring_carrier c /\ (gc:C->real) z <= &1
                     ==> gc(ring_sub c (t z) z) < &1) /\
                local_galois_to_global (l,c) (e:B->C) t = g`
  (LABEL_TAC "L2Gs") THENL
   [GEN_TAC THEN USE_THEN "IEq" (SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `hc:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `l:B ring`; `e:B->C`; `gc:C->real`; `m:B->bool`;
                   `g:B->B`] LOCAL_GALOIS_TO_GLOBAL_INERTIA_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:C->C` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:C->C` THEN USE_THEN "GcEq" SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `local_galois_to_global (l,c) (e:B->C) t IN
      group_carrier(galois_group(subfield_generated l {},l) I) /\
      (g:B->B) IN
      group_carrier(galois_group(subfield_generated l {},l) I)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `c:C ring`; `e:B->C`; `t:C->C`]
          LOCAL_GALOIS_TO_GLOBAL) THEN
        ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `(t:C->C) IN group_carrier
            (galois_group(padic_number_field p,c)
              (hc:((num->int->bool)#(num->int->bool)->bool)->C))` THEN
        REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
        UNDISCH_TAC
         `(g:B->B) IN group_carrier
            (inertia_group(subfield_generated l {},l) I
              (ring_of_integers l)
              (m INTER ring_carrier(ring_of_integers l)))` THEN
        REWRITE_TAC[inertia_group] THEN
        MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]];
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; permutes] THEN STRIP_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
      ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subfield_generated l {},l) I)
        ==> ring_matrix a ((r:(B->B)->R^2^2) g)`
  (LABEL_TAC "rmat") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated l {},(l:B ring)) I`
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* spans are sets of vectors *)
  SUBGOAL_THEN
   `!s. module_span a (ring_vector_module a) s SUBSET
        {w:R^2 | ring_vector a w}`
  (LABEL_TAC "spanvec") THENL
   [GEN_TAC THEN
    MP_TAC(ISPEC `a:R ring`
      (INST_TYPE [`:2`,`:N`] MODULE_RING_VECTOR_MODULE)) THEN
    REWRITE_TAC[ring_vector_module] THEN
    DISCH_THEN(MP_TAC o SPEC `s:R^2->bool` o MATCH_MP MODULE_SPAN_SUBSET)
    THEN REWRITE_TAC[RING_VECTOR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_vector a (x:R^2)` ASSUME_TAC THENL
   [USE_THEN "spanvec" (MP_TAC o SPEC
     `{(lambda i. ring_sub a
          (ring_matrix_vector_mul a ((r:(B->B)->R^2^2) g) y$i)
          (y$i)):R^2 |
       g,y | g IN group_carrier
               (inertia_group(subfield_generated l {},l) I
                 (subring_generated l v) m) /\
             ring_vector a y}`) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  (* the level q *)
  ABBREV_TAC `q = ideal_pow (a:R ring) j (n + 1)` THEN
  SUBGOAL_THEN `ring_ideal a (q:R->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ring_carrier(quotient_ring a (q:R->bool)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING; SIMPLE_IMAGE; FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `flat_galois_module (padic_integer_ring p,c)
     ((hc:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p)
     (FST(free_module (quotient_ring a q) {i | i < dimindex(:2)}))
     (\t. matrix_action (quotient_ring a q)
            (\g. ring_matrix_map (ring_coset a q) ((r:(B->B)->R^2^2) g))
            (local_galois_to_global (l,c) (e:B->C) t))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FLAT_GALOIS_MODULE_IMP_PADIC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `galois_rep_flat_at (subfield_generated l {},l) I
        (a:R ring) j (r:(B->B)->R^2^2) p` THEN
    REWRITE_TAC[galois_rep_flat_at] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* torsion: p^(n+1) kills the level *)
  SUBGOAL_THEN `ring_of_num a (p EXP (n + 1)) IN (q:R->bool)` ASSUME_TAC
  THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[RING_OF_NUM_EXP] THEN
    MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier
              (FST(free_module (quotient_ring a q) {i | i < dimindex(:2)}))
        ==> group_pow
              (FST(free_module (quotient_ring a q) {i | i < dimindex(:2)}))
              y (p EXP (n + 1)) =
            group_id
              (FST(free_module (quotient_ring (a:R ring) q)
                               {i | i < dimindex(:2)}))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:num->R->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`quotient_ring (a:R ring) q`;
      `FST(free_module (quotient_ring (a:R ring) q) {i | i < dimindex(:2)})`;
      `SND(free_module (quotient_ring (a:R ring) q) {i | i < dimindex(:2)})`]
     MODULE_OF_NUM_SMUL) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN
    DISCH_THEN(MP_TAC o SPECL [`p EXP (n + 1)`; `y:num->R->bool`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_of_num (quotient_ring a q) (p EXP (n + 1)) =
      ring_0 (quotient_ring (a:R ring) q)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`a:R ring`; `quotient_ring (a:R ring) q`;
                     `ring_coset (a:R ring) q`]
        RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      ASM_SIMP_TAC[QUOTIENT_RING] THEN
      ASM_SIMP_TAC[RING_COSET_EQ; RING_OF_NUM; RING_0; RING_SUB_RZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`quotient_ring (a:R ring) q`;
      `FST(free_module (quotient_ring (a:R ring) q) {i | i < dimindex(:2)})`;
      `SND(free_module (quotient_ring (a:R ring) q) {i | i < dimindex(:2)})`]
     MODULE_0_SMUL) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the map piq *)
  MP_TAC(INST_TYPE [`:B->B`,`:H`]
   (ISPECL [`a:R ring`; `q:R->bool`] RING_VECTOR_QUOTIENT_FREE_MODULE_2))
  THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `piq = residue_vector (dimindex(:2)) (ring_coset (a:R ring) q) o
         (unshift_vector:R^2->num->R)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pihom")
   (CONJUNCTS_THEN2 (LABEL_TAC "piact") (LABEL_TAC "piker"))) THEN
  (* group_div of vectors *)
  SUBGOAL_THEN
   `!(y:R^2) (z:R^2). group_div (ring_vector_group a) y z =
              lambda i. ring_sub a (y$i) (z$i)`
  (LABEL_TAC "vdiv") THENL
   [REWRITE_TAC[group_div; RING_VECTOR_GROUP; ring_sub] THEN BETA_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA];
    ALL_TAC] THEN
  (* the span of the level displacements, a subgroup *)
  ABBREV_TAC
   `Dn = {(lambda i. ring_sub a
             (ring_matrix_vector_mul a ((r:(B->B)->R^2^2) g) y$i)
             (y$i)):R^2 |
          g,y | g IN group_carrier
                  (inertia_group(subfield_generated l {},l) I
                    (subring_generated l v) m) /\
                ring_vector a y /\
                y$1 IN ideal_pow a j n /\ y$2 IN ideal_pow a j n}` THEN
  SUBGOAL_THEN
   `module_span a (ring_vector_module a) Dn subgroup_of
    (ring_vector_group a:(R^2)group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:R ring`;
                   `ring_vector_module (a:R ring):(R^2)group#(R->R^2->R^2)`;
                   `Dn:R^2->bool`] SUBMODULE_MODULE_SPAN) THEN
    REWRITE_TAC[MODULE_RING_VECTOR_MODULE] THEN
    REWRITE_TAC[ring_vector_module] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Dn:R^2->bool) SUBSET module_span a (ring_vector_module a) Dn`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_vector_module] THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
    REWRITE_TAC[RING_VECTOR_GROUP; SUBSET; IN_ELIM_THM] THEN
    EXPAND_TAC "Dn" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    SIMP_TAC[RING_VECTOR_LAMBDA_SUB; RING_VECTOR_MATRIX_VECTOR_MUL];
    ALL_TAC] THEN
  (* apply the local O1 *)
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`;
    `hc:((num->int->bool)#(num->int->bool)->bool)->C`; `gc:C->real`;
    `FST(free_module (quotient_ring (a:R ring) q) {i | i < dimindex(:2)})`;
    `\t. matrix_action (quotient_ring a q)
           (\g. ring_matrix_map (ring_coset a q) ((r:(B->B)->R^2^2) g))
           (local_galois_to_global (l,c) (e:B->C) t)`;
    `n + 1`;
    `IMAGE (piq:R^2->num->R->bool) (module_span a (ring_vector_module a) Dn)`;
    `(piq:R^2->num->R->bool) x`] FLAT_GALOIS_MODULE_PADIC_INERTIA_QUOTIENT)
  THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:R^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:R^2` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_vector a (u:R^2)` ASSUME_TAC THENL
     [USE_THEN "spanvec" (MP_TAC o SPEC `Dn:R^2->bool`) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    USE_THEN "piker" (MP_TAC o SPECL [`x:R^2`; `u:R^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [(* N a subgroup *)
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ring_vector_group (a:R ring):(R^2)group` THEN
    ASM_REWRITE_TAC[];
    (* N Galois-stable *)
    MAP_EVERY X_GEN_TAC [`t:C->C`; `w:num->R->bool`] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:R^2` STRIP_ASSUME_TAC)) THEN
    USE_THEN "L2Gd" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `ring_vector a (u:R^2)` ASSUME_TAC THENL
     [USE_THEN "spanvec" (MP_TAC o SPEC `Dn:R^2->bool`) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `ring_matrix_vector_mul a
        ((r:(B->B)->R^2^2) (local_galois_to_global (l,c) (e:B->C) t)) u` THEN
    CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "piact" (MP_TAC o ISPECL
       [`r:(B->B)->R^2^2`; `local_galois_to_global (l,c) (e:B->C) t`;
        `u:R^2`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `a:R ring`; `r:(B->B)->R^2^2`;
                   `v:B->bool`; `m:B->bool`]
      GALOIS_REP_DECOMPOSITION_INERTIA_CONJUGATE) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1")
     (CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "c3"))) THEN
    MP_TAC(ISPECL
     [`a:R ring`;
      `group_carrier
        (decomposition_group(subfield_generated l {},(l:B ring)) I
          (m INTER ring_carrier(ring_of_integers l)))`;
      `group_carrier
        (inertia_group(subfield_generated l {},(l:B ring)) I
          (subring_generated l v) m)`;
      `r:(B->B)->R^2^2`;
      `{y:R^2 | ring_vector a y /\
                y$1 IN ideal_pow a j n /\ y$2 IN ideal_pow a j n}`;
      `module_span (a:R ring) (ring_vector_module a) (Dn:R^2->bool)`;
      `local_galois_to_global (l,c) (e:B->C) t`]
     RING_VECTOR_SPAN_DISPLACEMENTS_STABLE_W_2) THEN
    ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "c1" ACCEPT_TAC;
      USE_THEN "c2" ACCEPT_TAC;
      USE_THEN "c3" ACCEPT_TAC;
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC;
      EXPAND_TAC "Dn" THEN REWRITE_TAC[IN_ELIM_THM];
      ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`g:B->B`; `y:R^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix a ((r:(B->B)->R^2^2) g)` ASSUME_TAC THENL
     [USE_THEN "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_VECTOR_MATRIX_VECTOR_MUL;
                 RING_MATRIX_VECTOR_MUL_COMPONENTS_2] THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    UNDISCH_TAC `ring_matrix a ((r:(B->B)->R^2^2) g)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    (* piq x is in the subgroup generated by the local displacements *)
    ALL_TAC;
    (* the local displacements of piq x lie in N *)
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "L2Gd" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "L2Gi" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    BETA_TAC THEN
    USE_THEN "piact" (MP_TAC o ISPECL
     [`r:(B->B)->R^2^2`; `local_galois_to_global (l,c) (e:B->C) t`;
      `x:R^2`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pihom" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_matrix_vector_mul a
        ((r:(B->B)->R^2^2) (local_galois_to_global (l,c) (e:B->C) t)) x`;
      `x:R^2`]) THEN
    ASM_SIMP_TAC[RING_VECTOR_GROUP; IN_ELIM_THM;
                 RING_VECTOR_MATRIX_VECTOR_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    UNDISCH_TAC
     `(Dn:R^2->bool) SUBSET module_span a (ring_vector_module a) Dn` THEN
    MATCH_MP_TAC(SET_RULE `(z:R^2) IN s ==> s SUBSET t ==> z IN t`) THEN
    EXPAND_TAC "Dn" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`local_galois_to_global (l,c) (e:B->C) t`; `x:R^2`] THEN
    ASM_REWRITE_TAC[]] THEN
  (* the remaining goal: piq x in the subgroup generated by displacements *)
  ABBREV_TAC
   `D = {(lambda i. ring_sub a
            (ring_matrix_vector_mul a ((r:(B->B)->R^2^2) g) y$i)
            (y$i)):R^2 |
         g,y | g IN group_carrier
                 (inertia_group(subfield_generated l {},l) I
                   (subring_generated l v) m) /\
               ring_vector a y}` THEN
  BETA_TAC THEN
  SUBGOAL_THEN
   `!g:B->B. g IN group_carrier
                (inertia_group(subfield_generated l {},l) I
                  (subring_generated l v) m)
          ==> g IN group_carrier
                    (galois_group(subfield_generated l {},l) I)`
  (LABEL_TAC "IGsub") THENL
   [REWRITE_TAC[inertia_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:R^2->bool) SUBSET {w:R^2 | ring_vector a w}`
  ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    SIMP_TAC[RING_VECTOR_LAMBDA_SUB; RING_VECTOR_MATRIX_VECTOR_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span a (ring_vector_module a) D =
    group_carrier(subgroup_generated (ring_vector_group a) (D:R^2->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_vector_module] THEN
    MATCH_MP_TAC MODULE_SPAN_SCALAR_CLOSED_SUBGROUP THEN
    REWRITE_TAC[GSYM ring_vector_module; MODULE_RING_VECTOR_MODULE] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[RING_VECTOR_GROUP]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c1:R`; `w:R^2`] THEN BETA_TAC THEN
    EXPAND_TAC "D" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `g:B->B` (X_CHOOSE_THEN `y:R^2`
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))) THEN
    MAP_EVERY EXISTS_TAC
     [`g:B->B`; `(lambda i. ring_mul a c1 ((y:R^2)$i)):R^2`] THEN
    SUBGOAL_THEN `ring_matrix a ((r:(B->B)->R^2^2) g)` ASSUME_TAC THENL
     [USE_THEN "rmat" MATCH_MP_TAC THEN USE_THEN "IGsub" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_vector a ((lambda i. ring_mul a c1 ((y:R^2)$i)):R^2)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_vector a (y:R^2)` THEN
      SIMP_TAC[ring_vector; LAMBDA_BETA] THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_LMUL] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_SUB_LDISTRIB THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`a:R ring`; `(r:(B->B)->R^2^2) g`; `y:R^2`]
        RING_VECTOR_MATRIX_VECTOR_MUL) THEN
      REWRITE_TAC[ring_vector] THEN ASM_SIMP_TAC[];
      UNDISCH_TAC `ring_vector a (y:R^2)` THEN
      REWRITE_TAC[ring_vector] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(piq:R^2->num->R->bool) x IN
    group_carrier
     (subgroup_generated
       (FST(free_module (quotient_ring a q) {i | i < dimindex(:2)}))
       (IMAGE piq D))`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`ring_vector_group (a:R ring):(R^2)group`;
      `FST(free_module (quotient_ring (a:R ring) q) {i | i < dimindex(:2)})`;
      `piq:R^2->num->R->bool`; `D:R^2->bool`]
     SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[RING_VECTOR_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      can (find_term (fun u -> u = `D:R^2->bool`)) (lhs(concl th)) &&
      can (find_term (fun u -> is_const u &&
                      fst(dest_const u) = "module_span")) (lhs(concl th))))
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (z:num->R->bool) IN s ==> z IN t`)
  THEN MATCH_MP_TAC SUBGROUP_GENERATED_MONO THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EXPAND_TAC "D" THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`g:B->B`; `y:R^2`] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  USE_THEN "L2Gs" (MP_TAC o SPEC `g:B->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "GcEq" (fun gth -> DISCH_THEN(X_CHOOSE_THEN `t:C->C`
    (STRIP_ASSUME_TAC o REWRITE_RULE[gth]))) THEN
  MAP_EVERY EXISTS_TAC [`t:C->C`; `(piq:R^2->num->R->bool) y`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_matrix a ((r:(B->B)->R^2^2) g)` ASSUME_TAC THENL
   [USE_THEN "rmat" MATCH_MP_TAC THEN USE_THEN "IGsub" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "pihom" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "piact" (MP_TAC o ISPECL
   [`r:(B->B)->R^2^2`; `g:B->B`; `y:R^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "pihom" (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_matrix_vector_mul a ((r:(B->B)->R^2^2) g) y`; `y:R^2`]) THEN
  ASM_SIMP_TAC[RING_VECTOR_GROUP; IN_ELIM_THM;
               RING_VECTOR_MATRIX_VECTOR_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let GALOIS_REP_FLAT_AT_INERTIA_LEVELS = prove
 (`!(l:B ring) (a:R ring) (j:R->bool) (r:(B->B)->R^2^2) p v m.
        ring_char l = 0 /\ algebraically_closed_field l /\
        galois_extension(subfield_generated l {},l) I /\
        prime p /\ 3 <= p /\
        ring_ideal a j /\ FINITE(ring_carrier a) /\ ring_of_num a p IN j /\
        group_homomorphism(galois_group(subfield_generated l {},l) I,
                           general_linear_group a) r /\
        galois_rep_flat_at (subfield_generated l {},l) I a j r p /\
        valuation_lies_over l (v,m) p
        ==> !n x. x IN module_span a (ring_vector_module a)
                         {(lambda i. ring_sub a
                             (ring_matrix_vector_mul a (r g) y$i)
                             (y$i)):R^2 |
                          g,y | g IN group_carrier
                                  (inertia_group
                                    (subfield_generated l {},l) I
                                    (subring_generated l v) m) /\
                                ring_vector a y} /\
                  x$1 IN ideal_pow a j n /\ x$2 IN ideal_pow a j n
                  ==> ?u. u IN module_span a (ring_vector_module a)
                            {(lambda i. ring_sub a
                                (ring_matrix_vector_mul a (r g) y$i)
                                (y$i)):R^2 |
                             g,y | g IN group_carrier
                                     (inertia_group
                                       (subfield_generated l {},l) I
                                       (subring_generated l v) m) /\
                                   ring_vector a y /\
                                   y$1 IN ideal_pow a j n /\
                                   y$2 IN ideal_pow a j n} /\
                          ring_sub a (x$1) (u$1) IN ideal_pow a j (n + 1) /\
                          ring_sub a (x$2) (u$2) IN ideal_pow a j (n + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`; `v:B->bool`; `m:B->bool`]
    PADIC_EMBEDDING_OVER_PLACE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       (((num->int->bool)#(num->int->bool)->bool)#num)`;
    `g:(((num->int->bool)#(num->int->bool)->bool)#num)->real`;
    `e:B->(((num->int->bool)#(num->int->bool)->bool)#num)`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE
   [`:(((num->int->bool)#(num->int->bool)->bool)#num)`,`:C`]
   GALOIS_REP_FLAT_AT_INERTIA_LEVELS_PADIC) THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `c:(((num->int->bool)#(num->int->bool)->bool)#num) ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->
       (((num->int->bool)#(num->int->bool)->bool)#num)`;
    `g:(((num->int->bool)#(num->int->bool)->bool)#num)->real`;
    `e:B->(((num->int->bool)#(num->int->bool)->bool)#num)`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* FO5: the finite case, GALOIS_REP_ORDINARY_AT_OF_FLAT_AT_FINITE, with      *)
(* an inertia element whose determinant is not 1 modulo j.                   *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_DET_CYCLOTOMIC_RESIDUAL_INERTIA_DET_NE_1 = prove
 (`!(k:A ring) (a:R ring) J (r:(A->A)->R^N^N) p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        proper_ideal a J /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r /\
        prime p /\ ~(p = 2) /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I
          a J r p /\
        valuation_lies_over k (v,m) p
        ==> ?g. g IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (subring_generated k v) m) /\
                ~(ring_sub a (ring_matrix_det a (r g)) (ring_1 a) IN J)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[proper_ideal]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `1`;
                 `&2:int`] QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER) THEN
  ASM_REWRITE_TAC[EXP_1; NUM_OF_INT_OF_NUM] THEN ANTS_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                IN_INTEGER_MOD_RING_CARRIER; GSYM num_coprime] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LE; INT_OF_NUM_LT] THEN
    SUBGOAL_THEN `2 < p` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[ARITH_LE]] THEN
    MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(g:A->A) IN group_carrier
      (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:A->A) IN group_carrier
        (inertia_group(subfield_generated k {},k) I
          (subring_generated k v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  UNDISCH_TAC
   `galois_rep_det_cyclotomic (subfield_generated k {},k) I
      (a:R ring) J (r:(A->A)->R^N^N) p` THEN
  REWRITE_TAC[galois_rep_det_cyclotomic] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL
   [`1`; `g:A->A`; `2`])) THEN
  ASM_REWRITE_TAC[EXP_1] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub a (ring_matrix_det a ((r:(A->A)->R^N^N) g)) (ring_of_num a 2)
    IN J`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:R ring`; `J:R->bool`; `{ring_of_num (a:R ring) p}`]
      IDEAL_GENERATED_MINIMAL) THEN
    ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_1 a IN (J:R->bool)` MP_TAC THENL
   [MP_TAC(ISPECL [`a:R ring`; `ring_matrix_det a ((r:(A->A)->R^N^N) g)`]
     (RING_RULE
       `!r d:R. d IN ring_carrier r
                ==> ring_sub r (ring_sub r d (ring_1 r))
                               (ring_sub r d (ring_of_num r 2)) =
                    ring_1 r`)) THEN
    REWRITE_TAC[RING_MATRIX_DET] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_SUB];
    ASM_MESON_TAC[PROPER_IDEAL]]);;

let GALOIS_REP_ORDINARY_AT_OF_FLAT_AT_FINITE = prove
 (`!(qb:B ring) (a:R ring) j (r:(B->B)->R^2^2) p.
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\ ~(p = 2) /\
        local_ring a /\ maximal_ideal a j /\ FINITE(ring_carrier a) /\
        group_homomorphism(galois_group(subfield_generated qb {},qb) I,
                           general_linear_group a) r /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I a j r
          p /\
        galois_rep_flat_at (subfield_generated qb {},qb) I a j r p /\
        galois_rep_ordinary_at (subfield_generated qb {},qb) I
          (quotient_ring a j)
          (\g. ring_matrix_map (ring_coset a j) (r g)) p
        ==> galois_rep_ordinary_at (subfield_generated qb {},qb) I a r
          p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num a p IN (j:R->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[galois_rep_det_cyclotomic]; ALL_TAC] THEN
  REWRITE_TAC[galois_rep_ordinary_at] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`qb:B ring`; `a:R ring`; `j:R->bool`; `r:(B->B)->R^2^2`;
                 `p:num`; `v:B->bool`; `m:B->bool`]
    GALOIS_REP_DET_CYCLOTOMIC_RESIDUAL_INERTIA_DET_NE_1) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION; MAXIMAL_IMP_PROPER_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`qb:B ring`; `a:R ring`; `j:R->bool`; `r:(B->B)->R^2^2`;
                 `p:num`; `v:B->bool`; `m:B->bool`]
    GALOIS_REP_FLAT_AT_INERTIA_LEVELS) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN DISCH_TAC THEN
  MATCH_MP_TAC GALOIS_REP_ORDINARY_LINE_OF_INERTIA_LEVELS THEN
  MAP_EVERY EXISTS_TAC
   [`j:R->bool`; `p:num`;
    `module_span (a:R ring) (ring_vector_module a)
      {(lambda i. ring_sub a
          (ring_matrix_vector_mul a ((r:(B->B)->R^2^2) g) x$i)
          (x$i)):R^2 |
       g,x | g IN group_carrier
               (inertia_group(subfield_generated qb {},qb) I
                  (subring_generated qb v) m) /\
             ring_vector a x}`;
    `s0:B->B`] THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]);;

(* ------------------------------------------------------------------------- *)
(* FO6: GALOIS_REP_ORDINARY_AT_OF_FLAT_AT.                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* FO6: flat and residually ordinary over a noetherian local a ==> ordinary  *)
(* (FO5 at every level a/j^(n+1); Krull; adically_complete is not used).     *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ORDINARY_AT_OF_FLAT_AT = prove
 (`!(qb:B ring) (a:R ring) j (r:(B->B)->R^2^2) p.
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\ ~(p = 2) /\
        local_ring a /\ maximal_ideal a j /\ noetherian_ring a /\
        adically_complete a j /\
        group_homomorphism(galois_group(subfield_generated qb {},qb) I,
                           general_linear_group a) r /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I a j r
          p /\
        galois_rep_flat_at (subfield_generated qb {},qb) I a j r p /\
        galois_rep_ordinary_at (subfield_generated qb {},qb) I
          (quotient_ring a j)
          (\g. ring_matrix_map (ring_coset a j) (r g)) p
        ==> galois_rep_ordinary_at (subfield_generated qb {},qb) I a r
          p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `FINITE(ring_carrier(quotient_ring a (j:R->bool)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [galois_rep_flat_at]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_extension(subfield_generated qb {},qb) (I:B->B)`
  ASSUME_TAC THENL [ASM_MESON_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subring_generated qb (rat_localized_at qb p),qb)
                 (\x:B. x))
        ==> ring_matrix a ((r:(B->B)->R^2^2) g)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`qb:B ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC
     `galois_group(subfield_generated qb {},qb) (I:B->B)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. ring_ideal a q /\ q SUBSET (j:R->bool) /\
        FINITE(ring_carrier(quotient_ring a q))
        ==> galois_rep_ordinary_at (subfield_generated qb {},qb) I
              (quotient_ring a q)
              (\g. ring_matrix_map (ring_coset a q) ((r:(B->B)->R^2^2) g)) p`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:R->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `q:R->bool`]
      NOETHERIAN_LOCAL_QUOTIENT_RING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `q:R->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `FINITE(ring_carrier(quotient_ring (quotient_ring a q)
                            (IMAGE (ring_coset a q) (j:R->bool))))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`a:R ring`; `q:R->bool`; `j:R->bool`]
        THIRD_RING_ISOMORPHISM_THEOREM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism
       (galois_group(subfield_generated qb {},qb) (I:B->B),
        general_linear_group(quotient_ring a (q:R->bool)))
       (\g. ring_matrix_map (ring_coset a q) ((r:(B->B)->R^2^2) g))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\g. ring_matrix_map (ring_coset a q) ((r:(B->B)->R^2^2) g)) =
        ring_matrix_map (ring_coset a (q:R->bool)) o r`
      SUBST1_TAC THENL [SIMP_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `general_linear_group(a:R ring):(R^2^2)group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `galois_rep_det_cyclotomic (subfield_generated qb {},qb) I
        (quotient_ring a q) (IMAGE (ring_coset a q) (j:R->bool))
        (\g. ring_matrix_map (ring_coset a q) ((r:(B->B)->R^2^2) g)) p`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE THEN
      MAP_EVERY EXISTS_TAC [`a:R ring`; `j:R->bool`] THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `galois_rep_flat_at (subfield_generated qb {},qb) I
        (quotient_ring a q) (IMAGE (ring_coset a q) (j:R->bool))
        (\g. ring_matrix_map (ring_coset a q) ((r:(B->B)->R^2^2) g)) p`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GALOIS_REP_FLAT_AT_BASE_CHANGE THEN
      MAP_EVERY EXISTS_TAC [`a:R ring`; `j:R->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated qb {}:B ring`; `qb:B ring`; `I:B->B`;
      `a:R ring`; `j:R->bool`; `q:R->bool`; `r:(B->B)->R^2^2`; `p:num`]
     GALOIS_REP_ORDINARY_AT_RESIDUAL_QUOTIENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_OF_FLAT_AT_FINITE THEN
    EXISTS_TAC `IMAGE (ring_coset a q) (j:R->bool)` THEN
    BETA_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_OF_QUOTIENT_LEVELS THEN
  EXISTS_TAC `j:R->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `1`; `n + 1`]
        IDEAL_POW_ANTIMONO) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN ARITH_TAC;
        ASM_SIMP_TAC[IDEAL_POW_1]];
      MATCH_MP_TAC FINITE_QUOTIENT_RING_IDEAL_POW THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
    MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_RESIDUAL_INERTIA_DET_NE_1 THEN
    EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL]]);;
