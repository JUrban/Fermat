(* ========================================================================= *)
(* The vector fixed by inertia in the norm-free part of the rational Tate    *)
(* module of J_1(M) at a prime q that divides M once, with its Frobenius     *)
(* eigenvalue.                                                               *)
(*                                                                           *)
(* This is the second of three files (FLT/mg_jone_fixed_half.ml is the       *)
(* first, FLT/mg_jone_fixed_point.ml the third). The theorems of the         *)
(* last section rest on two theorems about the geometry of X_1(M) at q, of   *)
(* FLT/mg_g6_end.ml: G6_I_A (the elements of the norm-free part fixed        *)
(* by the inertia group at a place over q have at least half its dimension)  *)
(* and G6_I_B (Frobenius after T_q is multiplication by q on the fixed       *)
(* elements of the norm-free part of the Tate module).                       *)
(*                                                                           *)
(* The statement (JONE_FIXED_VECTOR). Let q || M with 5 <= M DIV q, p a      *)
(* prime other than q, (v,m) a place over q, and lam a ring homomorphism of  *)
(* the rational Hecke algebra hk of J_1(M) into a field that kills the sum   *)
(* of the diamond operators <d>, d = 1 modulo M DIV q. Then the rational     *)
(* p-adic Tate module V has an element y of the norm-free part, fixed by     *)
(* the inertia group at (v,m), outside (kernel of lam) V, with               *)
(* Frobenius (T_q y) = q y for every Frobenius element at (v,m).             *)
(*                                                                           *)
(* How the proof goes. J_1(M) is not the trivial group, since its rational   *)
(* Hecke algebra has a ring homomorphism into a field                        *)
(* (JFH_HECKE_POINT_NONTRIVIAL), so that the first file gives its setting.   *)
(* With the upper half of the count of the first file,                       *)
(* G6_I_A gives equality: the fixed part of the norm-free part nf = j V is   *)
(* the kernel of sg0 - 1 on j V for the one element sg0 of the inertia       *)
(* group of the first file, and its dimension is half that of j V. In the    *)
(* case of equality the determinant of the matrix of sg0 - 1 kills the       *)
(* ideal j, so the columns of the adjugate matrix, multiplied by an element  *)
(* of j, lie in the kernel; if all of them lay in P V for an ideal P that    *)
(* does not contain j, the four entries would kill j modulo P, against the   *)
(* element of the ideal of the entries that acts as the identity on j. For   *)
(* P the kernel of lam the ideal j is not inside P: <d0> - 1 lies in j, and  *)
(* lam(<d0>) is not 1 since lam kills the sum of the powers of <d0>.         *)
(*                                                                           *)
(* The first section has the general lemmas; they continue the first         *)
(* section of the first file.                                                *)
(*                                                                           *)
(* Loading. type_invention_error is switched off before the needs lines and  *)
(* put back after them. For its own text the file calls prioritize_int,      *)
(* _real, _complex, _num (num on top) with type_invention_error on, and      *)
(* restores the interface and the flag at the end.                           *)
(* ========================================================================= *)

let mg_jone_fixed_count_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_red_frobquadend.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g6_end.ml";;
type_invention_error := false;;
needs "FLT/mg_jone_fixed_half.ml";;
type_invention_error := false;;
needs "FLT/mg_det_inertia_tate.ml";;
type_invention_error := false;;
needs "FLT/mg_top_ranktwo.ml";;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/toricdichotomy.ml";;
type_invention_error := false;;
needs "FLT/galrepcond.ml";;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgebra.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_transport.ml";;
type_invention_error := false;;
needs "FLT/mf_newformnotions.ml";;
type_invention_error := false;;
needs "Library/tensor.ml";;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;
type_invention_error := false;;
needs "FLT/mg_red_tate.ml";;
type_invention_error := mg_jone_fixed_count_saved_tie;;

let mg_jone_fixed_count_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* The case of equality in the count.                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Coordinates in a basis of two elements: the zero element, and the kernel  *)
(* of an endomorphism given by its matrix.                                   *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_PAIR_EQ_ID = prove
 (`!r (G:B group) (ac:R->B->B) b0 b1 x0 x1.
        module r (G,ac) /\ module_basis r (G,ac) {b0,b1} /\ ~(b0 = b1) /\
        x0 IN ring_carrier r /\ x1 IN ring_carrier r
        ==> (group_mul G (ac x0 b0) (ac x1 b1) = group_id G <=>
             x0 = ring_0 r /\ x1 = ring_0 r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`]
    MODULE_BASIS_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPECL [`x0:R`; `x1:R`; `ring_0 r:R`; `ring_0 r:R`] o
    CONJUNCT2))) THEN
  SUBGOAL_THEN
   `group_mul G ((ac:R->B->B) (ring_0 r) b0) (ac (ring_0 r) b1) =
    group_id G`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> JFH_ASM_SIMP_TAC
     [MATCH_MP MODULE_0_SMUL th; GROUP_MUL_LID; GROUP_ID]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_TAC THEN EQ_TAC THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let MODULE_BASIS_PAIR_KERNEL_COORDINATES = prove
 (`!r (G:B group) (ac:R->B->B) b0 b1 f m00 m01 m10 m11 x0 x1.
        module r (G,ac) /\ module_basis r (G,ac) {b0,b1} /\ ~(b0 = b1) /\
        module_homomorphism r ((G,ac),(G,ac)) f /\
        m00 IN ring_carrier r /\ m01 IN ring_carrier r /\
        m10 IN ring_carrier r /\ m11 IN ring_carrier r /\
        f b0 = group_mul G (ac m00 b0) (ac m10 b1) /\
        f b1 = group_mul G (ac m01 b0) (ac m11 b1) /\
        x0 IN ring_carrier r /\ x1 IN ring_carrier r
        ==> (f (group_mul G (ac x0 b0) (ac x1 b1)) = group_id G <=>
             ring_add r (ring_mul r m00 x0) (ring_mul r m01 x1) =
             ring_0 r /\
             ring_add r (ring_mul r m10 x0) (ring_mul r m11 x1) =
             ring_0 r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`]
    MODULE_BASIS_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `G:B group`; `ac:R->B->B`; `G:B group`; `ac:R->B->B`;
    `f:B->B`; `b0:B`; `b1:B`; `x0:R`; `x1:R`]
   MODULE_HOMOMORPHISM_PAIR_COMBINATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`; `m00:R`; `m01:R`;
    `m10:R`; `m11:R`; `x0:R`; `x1:R`] MODULE_PAIR_MATRIX_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC MODULE_BASIS_PAIR_EQ_ID THEN
  JFH_ASM_SIMP_TAC[RING_ADD; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Two linear equations in two unknowns over a commutative ring: the         *)
(* determinant kills every solution.                                         *)
(* ------------------------------------------------------------------------- *)

let RING_PAIR_KERNEL_DET = prove
 (`!r (m00:A) m01 m10 m11 x0 x1.
        m00 IN ring_carrier r /\ m01 IN ring_carrier r /\
        m10 IN ring_carrier r /\ m11 IN ring_carrier r /\
        x0 IN ring_carrier r /\ x1 IN ring_carrier r /\
        ring_add r (ring_mul r m00 x0) (ring_mul r m01 x1) = ring_0 r /\
        ring_add r (ring_mul r m10 x0) (ring_mul r m11 x1) = ring_0 r
        ==> ring_mul r (ring_sub r (ring_mul r m00 m11) (ring_mul r m01 m10))
                     x0 = ring_0 r /\
            ring_mul r (ring_sub r (ring_mul r m00 m11) (ring_mul r m01 m10))
                     x1 = ring_0 r`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Membership in j V by coordinates, for an ideal j and a basis of two       *)
(* elements.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MODULE_IDEAL_PRODUCT_BASIS_PAIR_COORDINATES = prove
 (`!r (G:B group) (ac:R->B->B) b0 b1 j x0 x1.
        module r (G,ac) /\ module_basis r (G,ac) {b0,b1} /\ ~(b0 = b1) /\
        ring_ideal r j /\ x0 IN ring_carrier r /\ x1 IN ring_carrier r
        ==> (group_mul G (ac x0 b0) (ac x1 b1) IN
             module_ideal_product r (G,ac) j (group_carrier G) <=>
             x0 IN j /\ x1 IN j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`;
                 `j:R->bool`] MODULE_IDEAL_PRODUCT_BASIS_PAIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z0:R` (X_CHOOSE_THEN `z1:R`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`]
      MODULE_BASIS_PAIR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x0:R`; `x1:R`; `z0:R`; `z1:R`] o
      CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ASM_MESON_TAC[]];
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`x0:R`; `x1:R`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel on j V of an endomorphism with the matrix (m00 m01; m10 m11)   *)
(* lies in j' V, for j' the elements of j killed by the determinant.         *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_PAIR_KERNEL_SUBSET_DET = prove
 (`!r (G:B group) (ac:R->B->B) b0 b1 f m00 m01 m10 m11 j y.
        module r (G,ac) /\ module_basis r (G,ac) {b0,b1} /\ ~(b0 = b1) /\
        module_homomorphism r ((G,ac),(G,ac)) f /\
        m00 IN ring_carrier r /\ m01 IN ring_carrier r /\
        m10 IN ring_carrier r /\ m11 IN ring_carrier r /\
        f b0 = group_mul G (ac m00 b0) (ac m10 b1) /\
        f b1 = group_mul G (ac m01 b0) (ac m11 b1) /\
        ring_ideal r j /\
        y IN module_ideal_product r (G,ac) j (group_carrier G) /\
        f y = group_id G
        ==> y IN module_ideal_product r (G,ac)
                  (j INTER
                   {x | x IN ring_carrier r /\
                        ring_mul r (ring_sub r (ring_mul r m00 m11)
                                               (ring_mul r m01 m10)) x =
                        ring_0 r})
                  (group_carrier G)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  UNDISCH_TAC
   `(y:B) IN module_ideal_product r (G,ac:R->B->B) j (group_carrier G)` THEN
  MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`;
                 `j:R->bool`] MODULE_IDEAL_PRODUCT_BASIS_PAIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:R` (X_CHOOSE_THEN `x1:R`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `(x0:R) IN ring_carrier r /\ (x1:R) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`; `f:B->B`;
    `m00:R`; `m01:R`; `m10:R`; `m11:R`; `x0:R`; `x1:R`]
   MODULE_BASIS_PAIR_KERNEL_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `m00:R`; `m01:R`; `m10:R`; `m11:R`; `x0:R`;
                 `x1:R`] RING_PAIR_KERNEL_DET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`;
    `j INTER
     {x:R | x IN ring_carrier r /\
            ring_mul r (ring_sub r (ring_mul r m00 m11)
                                   (ring_mul r m01 m10)) x =
            ring_0 r}`;
    `x0:R`; `x1:R`] MODULE_IDEAL_PRODUCT_BASIS_PAIR_COORDINATES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_IDEAL_INTER THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_IDEAL_ANNIHILATOR_ELEMENT THEN
    JFH_ASM_SIMP_TAC[RING_SUB; RING_MUL];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* THE CASE OF EQUALITY. In the setting of MODULE_BASIS_PAIR_KERNEL_         *)
(* DIMENSION_LE let the kernel of f on j V have at least (so exactly) half   *)
(* the dimension of j V. First: j b0 has at most the dimension of j' b0,     *)
(* for j' the elements of j killed by the determinant (the kernel lies in    *)
(* j' V, and the count applies to j').                                       *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_PAIR_KERNEL_EQUALITY_AXIS = prove
 (`!k r (i:K->R) (G:B group) e ac b0 b1 f m00 m01 m10 m11 u j j2.
        field k /\ ring_homomorphism (k,r) i /\
        module r (G,ac) /\ module k (G,e) /\
        finitely_generated_module k (G,e) /\
        (!c x. c IN ring_carrier k /\ x IN group_carrier G
               ==> e c x = ac (i c) x) /\
        module_basis r (G,ac) {b0,b1} /\ ~(b0 = b1) /\
        module_homomorphism r ((G,ac),(G,ac)) f /\
        m00 IN ring_carrier r /\ m01 IN ring_carrier r /\
        m10 IN ring_carrier r /\ m11 IN ring_carrier r /\
        f b0 = group_mul G (ac m00 b0) (ac m10 b1) /\
        f b1 = group_mul G (ac m01 b0) (ac m11 b1) /\
        ring_ideal r j /\
        u IN ideal_generated r {m00,m01,m10,m11} /\
        (!x. x IN j ==> ring_mul r u x = x) /\
        j2 = j INTER
             {x | x IN ring_carrier r /\
                  ring_mul r (ring_sub r (ring_mul r m00 m11)
                                         (ring_mul r m01 m10)) x =
                  ring_0 r} /\
        module_dimension k (submodule_generated k (G,e)
          (module_ideal_product r (G,ac) j (group_carrier G))) <=
        2 * module_dimension k (submodule_generated k (G,e)
              {y | y IN module_ideal_product r (G,ac) j (group_carrier G) /\
                   f y = group_id G})
        ==> ring_ideal r j2 /\ j2 SUBSET j /\
            module_dimension k (submodule_generated k (G,e)
              {ac x b0 | x IN j}) <=
            module_dimension k (submodule_generated k (G,e)
              {ac x b0 | x IN j2})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM(LABEL_TAC "eq") THEN
  SUBGOAL_THEN `ring_ideal r (j2:R->bool) /\ j2 SUBSET j`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC RING_IDEAL_INTER THEN
    JFH_ASM_SIMP_TAC[RING_IDEAL_ANNIHILATOR_ELEMENT; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN module_ideal_product r (G,ac:R->B->B) j (group_carrier G) /\
          f y = group_id G
          ==> y IN module_ideal_product r (G,ac) j2 (group_carrier G)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
    MATCH_MP_TAC MODULE_BASIS_PAIR_KERNEL_SUBSET_DET THEN
    MAP_EVERY EXISTS_TAC [`b0:B`; `b1:B`; `f:B->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `!x:R. x IN j2 ==> ring_mul r u x = x` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!ja. ring_ideal r ja
         ==> submodule k (G,e:K->B->B)
              {y:B | y IN module_ideal_product r (G,ac:R->B->B) ja
                            (group_carrier G) /\
                     f y = group_id G}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBMODULE_ALGEBRA_SCALARS THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `i:K->R`; `ac:R->B->B`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBMODULE_KERNEL_RESTRICT THEN
    JFH_ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `r:R ring`; `i:K->R`; `G:B group`; `e:K->B->B`;
    `ac:R->B->B`; `b0:B`; `b1:B`; `f:B->B`; `m00:R`; `m01:R`; `m10:R`;
    `m11:R`; `u:R`; `j2:R->bool`] MODULE_BASIS_PAIR_KERNEL_DIMENSION_LE) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `r:R ring`; `i:K->R`; `G:B group`; `e:K->B->B`;
    `ac:R->B->B`; `b0:B`; `b1:B`; `j:R->bool`]
   MODULE_IDEAL_PRODUCT_BASIS_PAIR_DIMENSION) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `r:R ring`; `i:K->R`; `G:B group`; `e:K->B->B`;
    `ac:R->B->B`; `b0:B`; `b1:B`; `j2:R->bool`]
   MODULE_IDEAL_PRODUCT_BASIS_PAIR_DIMENSION) THEN
  REMOVE_THEN "eq" MP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `(G:B group,e:K->B->B)`;
    `{y:B | y IN module_ideal_product r (G,ac:R->B->B) j
                  (group_carrier G) /\
            f y = group_id G}`;
    `{y:B | y IN module_ideal_product r (G,ac:R->B->B) j2
                  (group_carrier G) /\
            f y = group_id G}`] SUBMODULE_DIMENSION_LE) THEN
  JFH_ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]; ARITH_TAC]);;

(* So in the case of equality the determinant kills j: j' b0 is a subspace   *)
(* of j b0 of the same dimension, and coordinates are unique.                *)

let MODULE_BASIS_PAIR_KERNEL_DET_ZERO = prove
 (`!k r (i:K->R) (G:B group) e ac b0 b1 f m00 m01 m10 m11 u j.
        field k /\ ring_homomorphism (k,r) i /\
        module r (G,ac) /\ module k (G,e) /\
        finitely_generated_module k (G,e) /\
        (!c x. c IN ring_carrier k /\ x IN group_carrier G
               ==> e c x = ac (i c) x) /\
        module_basis r (G,ac) {b0,b1} /\ ~(b0 = b1) /\
        module_homomorphism r ((G,ac),(G,ac)) f /\
        m00 IN ring_carrier r /\ m01 IN ring_carrier r /\
        m10 IN ring_carrier r /\ m11 IN ring_carrier r /\
        f b0 = group_mul G (ac m00 b0) (ac m10 b1) /\
        f b1 = group_mul G (ac m01 b0) (ac m11 b1) /\
        ring_ideal r j /\
        u IN ideal_generated r {m00,m01,m10,m11} /\
        (!x. x IN j ==> ring_mul r u x = x) /\
        module_dimension k (submodule_generated k (G,e)
          (module_ideal_product r (G,ac) j (group_carrier G))) <=
        2 * module_dimension k (submodule_generated k (G,e)
              {y | y IN module_ideal_product r (G,ac) j (group_carrier G) /\
                   f y = group_id G})
        ==> !x. x IN j
                ==> ring_mul r (ring_sub r (ring_mul r m00 m11)
                                           (ring_mul r m01 m10)) x =
                    ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `r:R ring`; `i:K->R`; `G:B group`; `e:K->B->B`;
    `ac:R->B->B`; `b0:B`; `b1:B`; `f:B->B`; `m00:R`; `m01:R`; `m10:R`;
    `m11:R`; `u:R`; `j:R->bool`;
    `j INTER
     {x:R | x IN ring_carrier r /\
            ring_mul r (ring_sub r (ring_mul r m00 m11)
                                   (ring_mul r m01 m10)) x =
            ring_0 r}`] MODULE_BASIS_PAIR_KERNEL_EQUALITY_AXIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `j2 = j INTER
         {x:R | x IN ring_carrier r /\
                ring_mul r (ring_sub r (ring_mul r m00 m11)
                                       (ring_mul r m01 m10)) x =
                ring_0 r}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `j:R->bool`] RING_IDEAL_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`]
    MODULE_BASIS_PAIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `(G:B group,e:K->B->B)`;
    `{(ac:R->B->B) x b0 | x IN j2}`; `{(ac:R->B->B) x b0 | x IN j}`]
   SUBMODULE_EQ_BY_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_ALGEBRA_SCALARS THEN
      MAP_EVERY EXISTS_TAC [`r:R ring`; `i:K->R`; `ac:R->B->B`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBMODULE_IDEAL_SMUL THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBMODULE_ALGEBRA_SCALARS THEN
      MAP_EVERY EXISTS_TAC [`r:R ring`; `i:K->R`; `ac:R->B->B`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBMODULE_IDEAL_SMUL THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET]];
    DISCH_TAC] THEN
  X_GEN_TAC `x:R` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(ac:R->B->B) x b0 IN {ac x b0 | x IN j2}` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `x:R` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:R` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`;
                 `x:R`; `z:R`] MODULE_BASIS_PAIR_SMUL_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `(z:R) IN j2` THEN EXPAND_TAC "j2" THEN
  SIMP_TAC[IN_INTER; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* An ideal contains x when it contains -x.                                  *)
(* ------------------------------------------------------------------------- *)

let IN_RING_IDEAL_NEG_IMP = prove
 (`!r h x:A.
        ring_ideal r h /\ x IN ring_carrier r /\ ring_neg r x IN h
        ==> x IN h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x:A = ring_neg r (ring_neg r x)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_NEG_NEG];
    MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The columns of the adjugate matrix, multiplied by an element that the     *)
(* determinant kills, solve the two equations.                               *)
(* ------------------------------------------------------------------------- *)

let RING_PAIR_ADJUGATE_KERNEL = prove
 (`!r (m00:A) m01 m10 m11 x.
        m00 IN ring_carrier r /\ m01 IN ring_carrier r /\
        m10 IN ring_carrier r /\ m11 IN ring_carrier r /\
        x IN ring_carrier r /\
        ring_mul r (ring_sub r (ring_mul r m00 m11) (ring_mul r m01 m10)) x =
        ring_0 r
        ==> ring_add r (ring_mul r m00 (ring_mul r x m11))
                       (ring_mul r m01 (ring_neg r (ring_mul r x m10))) =
            ring_0 r /\
            ring_add r (ring_mul r m10 (ring_mul r x m11))
                       (ring_mul r m11 (ring_neg r (ring_mul r x m10))) =
            ring_0 r /\
            ring_add r (ring_mul r m00 (ring_neg r (ring_mul r x m01)))
                       (ring_mul r m01 (ring_mul r x m00)) =
            ring_0 r /\
            ring_add r (ring_mul r m10 (ring_neg r (ring_mul r x m01)))
                       (ring_mul r m11 (ring_mul r x m00)) =
            ring_0 r`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A solution of the two equations with coordinates in j, not both in an     *)
(* ideal P, is an element of the kernel on j V outside P V.                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_PAIR_KERNEL_WITNESS = prove
 (`!r (G:B group) (ac:R->B->B) b0 b1 f m00 m01 m10 m11 j pj x0 x1.
        module r (G,ac) /\ module_basis r (G,ac) {b0,b1} /\ ~(b0 = b1) /\
        module_homomorphism r ((G,ac),(G,ac)) f /\
        m00 IN ring_carrier r /\ m01 IN ring_carrier r /\
        m10 IN ring_carrier r /\ m11 IN ring_carrier r /\
        f b0 = group_mul G (ac m00 b0) (ac m10 b1) /\
        f b1 = group_mul G (ac m01 b0) (ac m11 b1) /\
        ring_ideal r j /\ ring_ideal r pj /\ x0 IN j /\ x1 IN j /\
        ring_add r (ring_mul r m00 x0) (ring_mul r m01 x1) = ring_0 r /\
        ring_add r (ring_mul r m10 x0) (ring_mul r m11 x1) = ring_0 r /\
        ~(x0 IN pj /\ x1 IN pj)
        ==> ?y. y IN module_ideal_product r (G,ac) j (group_carrier G) /\
                f y = group_id G /\
                ~(y IN module_ideal_product r (G,ac) pj (group_carrier G))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `j:R->bool`] RING_IDEAL_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x0:R) IN ring_carrier r /\ (x1:R) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `group_mul G ((ac:R->B->B) x0 b0) (ac x1 b1)` THEN
  MP_TAC(ISPECL
   [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`; `f:B->B`;
    `m00:R`; `m01:R`; `m10:R`; `m11:R`; `x0:R`; `x1:R`]
   MODULE_BASIS_PAIR_KERNEL_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`;
                 `j:R->bool`; `x0:R`; `x1:R`]
    MODULE_IDEAL_PRODUCT_BASIS_PAIR_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`;
                 `pj:R->bool`; `x0:R`; `x1:R`]
    MODULE_IDEAL_PRODUCT_BASIS_PAIR_COORDINATES) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE CASE OF EQUALITY, the vector: for an ideal P that does not contain j  *)
(* the kernel of f on j V does not lie in P V. For eps in j outside P one of *)
(* the two columns of the adjugate matrix times eps is such an element:      *)
(* else eps times each of the four entries would lie in P, so eps u would,   *)
(* and u eps = eps.                                                          *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_PAIR_KERNEL_NOT_IN_IDEAL_PRODUCT = prove
 (`!k r (i:K->R) (G:B group) e ac b0 b1 f m00 m01 m10 m11 u j pj eps.
        field k /\ ring_homomorphism (k,r) i /\
        module r (G,ac) /\ module k (G,e) /\
        finitely_generated_module k (G,e) /\
        (!c x. c IN ring_carrier k /\ x IN group_carrier G
               ==> e c x = ac (i c) x) /\
        module_basis r (G,ac) {b0,b1} /\ ~(b0 = b1) /\
        module_homomorphism r ((G,ac),(G,ac)) f /\
        m00 IN ring_carrier r /\ m01 IN ring_carrier r /\
        m10 IN ring_carrier r /\ m11 IN ring_carrier r /\
        f b0 = group_mul G (ac m00 b0) (ac m10 b1) /\
        f b1 = group_mul G (ac m01 b0) (ac m11 b1) /\
        ring_ideal r j /\
        u IN ideal_generated r {m00,m01,m10,m11} /\
        (!x. x IN j ==> ring_mul r u x = x) /\
        ring_ideal r pj /\ eps IN j /\ ~(eps IN pj) /\
        module_dimension k (submodule_generated k (G,e)
          (module_ideal_product r (G,ac) j (group_carrier G))) <=
        2 * module_dimension k (submodule_generated k (G,e)
              {y | y IN module_ideal_product r (G,ac) j (group_carrier G) /\
                   f y = group_id G})
        ==> ?y. y IN module_ideal_product r (G,ac) j (group_carrier G) /\
                f y = group_id G /\
                ~(y IN module_ideal_product r (G,ac) pj (group_carrier G))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `r:R ring`; `i:K->R`; `G:B group`; `e:K->B->B`;
    `ac:R->B->B`; `b0:B`; `b1:B`; `f:B->B`; `m00:R`; `m01:R`; `m10:R`;
    `m11:R`; `u:R`; `j:R->bool`] MODULE_BASIS_PAIR_KERNEL_DET_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `eps:R`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `j:R->bool`] RING_IDEAL_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(eps:R) IN ring_carrier r /\ (u:R) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `ideal_generated r {m00:R,m01,m10,m11}`]
      RING_IDEAL_IMP_SUBSET) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `m00:R`; `m01:R`; `m10:R`; `m11:R`; `eps:R`]
    RING_PAIR_ADJUGATE_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul r eps m11 IN j /\ ring_neg r (ring_mul r eps m10) IN j /\
    ring_neg r (ring_mul r eps m01) IN j /\ ring_mul r eps (m00:R) IN j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RING_IDEAL_RMUL; IN_RING_IDEAL_NEG]; ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_mul r eps m11 IN pj /\ ring_neg r (ring_mul r eps (m10:R)) IN pj`
  THENL
   [ALL_TAC;
    MATCH_MP_TAC MODULE_BASIS_PAIR_KERNEL_WITNESS THEN
    MAP_EVERY EXISTS_TAC
     [`b0:B`; `b1:B`; `m00:R`; `m01:R`; `m10:R`; `m11:R`;
      `ring_mul r eps m11:R`; `ring_neg r (ring_mul r eps m10):R`] THEN
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC
   `ring_neg r (ring_mul r eps m01) IN pj /\ ring_mul r eps (m00:R) IN pj`
  THENL
   [ALL_TAC;
    MATCH_MP_TAC MODULE_BASIS_PAIR_KERNEL_WITNESS THEN
    MAP_EVERY EXISTS_TAC
     [`b0:B`; `b1:B`; `m00:R`; `m01:R`; `m10:R`; `m11:R`;
      `ring_neg r (ring_mul r eps m01):R`; `ring_mul r eps m00:R`] THEN
    ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC `~((eps:R) IN pj)` THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  MP_TAC(ISPECL [`r:R ring`; `pj:R->bool`; `eps:R`]
    RING_IDEAL_COLON_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `{t:R | t IN ring_carrier r /\ ring_mul r eps t IN pj}`;
    `{m00:R,m01,m10,m11}`] IDEAL_GENERATED_MINIMAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_NEG_IMP THEN EXISTS_TAC `r:R ring` THEN
    JFH_ASM_SIMP_TAC[RING_MUL];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `u:R`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_mul r eps u:R = eps`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[RING_MUL_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* The common fixed points, in a submodule, of a family of endomorphisms     *)
(* form a submodule.                                                         *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_FIXED_POINTS = prove
 (`!r (G:B group) (e:A->B->B) s (t:C->bool) (gg:C->B->B).
        submodule r (G,e) s /\
        (!c. c IN t ==> module_homomorphism r ((G,e),(G,e)) (gg c))
        ==> submodule r (G,e) {y | y IN s /\ !c. c IN t ==> gg c y = y}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[submodule; module_homomorphism; subgroup_of;
              group_homomorphism; SUBSET; IN_ELIM_THM] THEN
  STRIP_TAC THEN REPEAT STRIP_TAC THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism into a nontrivial ring does not kill a unit; and an   *)
(* identity for an element nd with nd * nd = c * nd.                         *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_UNIT_NONZERO = prove
 (`!r r' (f:A->B) v x.
        ring_homomorphism (r,r') f /\ ~(ring_1 r' = ring_0 r') /\
        v IN ring_carrier r /\ x IN ring_carrier r /\
        ring_mul r v x = ring_1 r
        ==> ~(f x = ring_0 r')`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `~(ring_1 r' = ring_0 (r':B ring))` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_1 r':B = ring_mul r' ((f:A->B) v) (f x)` SUBST1_TAC
  THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_RZERO THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

let RING_NORM_COMPLEMENT = prove
 (`!r (nd:A) c.
        nd IN ring_carrier r /\ c IN ring_carrier r /\
        ring_mul r nd nd = ring_mul r c nd
        ==> ring_mul r nd (ring_sub r c nd) = ring_0 r`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE COUNT IN GENERAL FORM, the case of equality. The setting of           *)
(* MODULE_BASIS_PAIR_FIXED_DIMENSION_LE_ALT (an endomorphism gf over r with  *)
(* wd times the determinant of gf equal to 1, and wd - 1 invertible on the   *)
(* annihilator of nd) gives the data of the kernel theorems for f = gf - 1:  *)
(* a matrix of f, and an element u of the ideal of its entries that acts as  *)
(* the identity on the annihilator of nd.                                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_PAIR_FIXED_SETTING = prove
 (`!r (G:B group) (ac:R->B->B) b0 b1 gf nd wd w.
        module r (G,ac) /\
        module_basis r (G,ac) {b0,b1} /\ ~(b0 = b1) /\
        module_homomorphism r ((G,ac),(G,ac)) gf /\
        nd IN ring_carrier r /\ wd IN ring_carrier r /\
        w IN ring_carrier r /\
        (!a b c d.
            a IN ring_carrier r /\ b IN ring_carrier r /\
            c IN ring_carrier r /\ d IN ring_carrier r /\
            gf b0 = group_mul G (ac a b0) (ac c b1) /\
            gf b1 = group_mul G (ac b b0) (ac d b1)
            ==> ring_mul r wd
                 (ring_sub r (ring_mul r a d) (ring_mul r b c)) = ring_1 r) /\
        (!x. x IN ring_carrier r /\ ring_mul r nd x = ring_0 r
             ==> ring_mul r w (ring_mul r (ring_sub r wd (ring_1 r)) x) = x)
        ==> ?f m00 m01 m10 m11 u.
              module_homomorphism r ((G,ac),(G,ac)) f /\
              m00 IN ring_carrier r /\ m01 IN ring_carrier r /\
              m10 IN ring_carrier r /\ m11 IN ring_carrier r /\
              f b0 = group_mul G (ac m00 b0) (ac m10 b1) /\
              f b1 = group_mul G (ac m01 b0) (ac m11 b1) /\
              u IN ideal_generated r {m00,m01,m10,m11} /\
              (!x. x IN ring_carrier r /\ ring_mul r nd x = ring_0 r
                   ==> ring_mul r u x = x) /\
              (!y. y IN group_carrier G ==> (f y = group_id G <=> gf y = y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`]
    MODULE_BASIS_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1))) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `(gf:B->B) b0` th) THEN MP_TAC(SPEC `(gf:B->B) b1` th)) THEN
  SUBGOAL_THEN
   `(gf:B->B) b0 IN group_carrier G /\ gf b1 IN group_carrier G /\
    (!y. y IN group_carrier G ==> gf y IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `module_homomorphism r ((G,ac:R->B->B),(G,ac)) (gf:B->B)` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism] THEN
    ASM SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:R` (X_CHOOSE_THEN `d:R` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:R` (X_CHOOSE_THEN `c:R` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_mul r wd (ring_sub r (ring_mul r a d) (ring_mul r b c)):R =
    ring_1 r`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\y:B. group_div G ((gf:B->B) y) y`;
    `ring_sub r a (ring_1 r):R`; `b:R`; `c:R`;
    `ring_sub r d (ring_1 r):R`;
    `ring_mul r (ring_neg r (ring_mul r w wd))
       (ring_add r
         (ring_add r (ring_sub r a (ring_1 r)) (ring_sub r d (ring_1 r)))
         (ring_sub r
           (ring_mul r (ring_sub r a (ring_1 r)) (ring_sub r d (ring_1 r)))
           (ring_mul r b c))):R`] THEN
  REWRITE_TAC[] THEN JFH_ASM_SIMP_TAC[RING_SUB; RING_1] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:R ring`; `G:B group`; `ac:R->B->B`; `G:B group`; `ac:R->B->B`;
      `gf:B->B`; `\x:B. x`] MODULE_HOMOMORPHISM_GROUP_DIV) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID];
    MP_TAC(ISPECL
     [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`; `a:R`; `b:R`;
      `c:R`; `d:R`] MODULE_BASIS_PAIR_SUB_ID) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MP_TAC(ISPECL
     [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`; `a:R`; `b:R`;
      `c:R`; `d:R`] MODULE_BASIS_PAIR_SUB_ID) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MATCH_MP_TAC IDEAL_GENERATED_TRACE_DET THEN
    JFH_ASM_SIMP_TAC[RING_SUB; RING_1; RING_NEG; RING_MUL];
    X_GEN_TAC `x:R` THEN STRIP_TAC THEN
    MATCH_MP_TAC JFH_RING_DET_LEMMA THEN JFH_ASM_SIMP_TAC[];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_DIV_EQ_ID THEN
    JFH_ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE COUNT IN GENERAL FORM, the vector. In the setting of MODULE_BASIS_    *)
(* PAIR_FIXED_DIMENSION_LE_ALT let the elements killed by nd and fixed by gf *)
(* have at least (so exactly) half the dimension of the elements killed by   *)
(* nd. Then for every ideal P and every eps outside P with nd eps = 0 some   *)
(* element killed by nd and fixed by gf lies outside P V.                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_PAIR_FIXED_VECTOR = prove
 (`!k r (i:K->R) (G:B group) e ac b0 b1 gf nd wd w pj eps.
        field k /\ ring_homomorphism (k,r) i /\
        module r (G,ac) /\ module k (G,e) /\
        finitely_generated_module k (G,e) /\
        (!t x. t IN ring_carrier k /\ x IN group_carrier G
               ==> e t x = ac (i t) x) /\
        module_basis r (G,ac) {b0,b1} /\ ~(b0 = b1) /\
        module_homomorphism r ((G,ac),(G,ac)) gf /\
        nd IN ring_carrier r /\ wd IN ring_carrier r /\
        w IN ring_carrier r /\
        (!a b c d.
            a IN ring_carrier r /\ b IN ring_carrier r /\
            c IN ring_carrier r /\ d IN ring_carrier r /\
            gf b0 = group_mul G (ac a b0) (ac c b1) /\
            gf b1 = group_mul G (ac b b0) (ac d b1)
            ==> ring_mul r wd
                 (ring_sub r (ring_mul r a d) (ring_mul r b c)) = ring_1 r) /\
        (!x. x IN ring_carrier r /\ ring_mul r nd x = ring_0 r
             ==> ring_mul r w (ring_mul r (ring_sub r wd (ring_1 r)) x) =
                 x) /\
        ring_ideal r pj /\ eps IN ring_carrier r /\
        ring_mul r nd eps = ring_0 r /\ ~(eps IN pj) /\
        module_dimension k (submodule_generated k (G,e)
              {y | y IN group_carrier G /\ ac nd y = group_id G}) <=
        2 * module_dimension k (submodule_generated k (G,e)
              {y | y IN group_carrier G /\ ac nd y = group_id G /\
                   gf y = y})
        ==> ?y. y IN group_carrier G /\ ac nd y = group_id G /\ gf y = y /\
                ~(y IN module_ideal_product r (G,ac) pj (group_carrier G))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`; `gf:B->B`;
    `nd:R`; `wd:R`; `w:R`] MODULE_BASIS_PAIR_FIXED_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->B` (X_CHOOSE_THEN `m00:R`
   (X_CHOOSE_THEN `m01:R` (X_CHOOSE_THEN `m10:R` (X_CHOOSE_THEN `m11:R`
     (X_CHOOSE_THEN `u:R` STRIP_ASSUME_TAC)))))) THEN
  ABBREV_TAC
   `j = {x:R | x IN ring_carrier r /\ ring_mul r nd x = ring_0 r}` THEN
  SUBGOAL_THEN `ring_ideal r (j:R->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN MATCH_MP_TAC RING_IDEAL_ANNIHILATOR_ELEMENT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:R. x IN j ==> ring_mul r u x = x) /\ (eps:R) IN j`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,ac:R->B->B) j (group_carrier G) =
    {y:B | y IN group_carrier G /\ ac nd y = group_id G}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`;
                   `nd:R`] MODULE_BASIS_PAIR_ANNIHILATOR_PRODUCT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y:B | y IN group_carrier G /\ (ac:R->B->B) nd y = group_id G /\
           (f:B->B) y = group_id G} =
    {y | y IN group_carrier G /\ ac nd y = group_id G /\ (gf:B->B) y = y}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
    ASM_CASES_TAC `(y:B) IN group_carrier G` THEN JFH_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `r:R ring`; `i:K->R`; `G:B group`; `e:K->B->B`;
    `ac:R->B->B`; `b0:B`; `b1:B`; `f:B->B`; `m00:R`; `m01:R`; `m10:R`;
    `m11:R`; `u:R`; `j:R->bool`; `pj:R->bool`; `eps:R`]
   MODULE_BASIS_PAIR_KERNEL_NOT_IN_IDEAL_PRODUCT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(f:B->B) y = group_id G` THEN JFH_ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* The fixed vector on J_1(M).                                               *)
(* ========================================================================= *)

new_type_abbrev("jfc_tate",
 `:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`);;

(* ------------------------------------------------------------------------- *)
(* The diamond operators in the rational Hecke algebra hk of J_1(M): they    *)
(* are elements, multiplicative modulo M; the sum nd of the diamonds of the  *)
(* norm-free representatives absorbs each of them.                           *)
(* ------------------------------------------------------------------------- *)

let JFC_DIAMOND_RING = (CONV_RULE(TOP_DEPTH_CONV let_CONV) o prove)
 (`!(k:B ring) (h:real->B) (M:num) (p:num).
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        prime p
        ==> let hk = rational_hecke_algebra_one (jone k h M) p
                       (hecke_module_one_bar k h M)
            and dia = rational_diamond_one (jone k h M) p
                        (hecke_module_one_bar k h M) in
            (!d. dia d IN ring_carrier hk) /\
            (!d d' n. coprime(d,M) /\ coprime(d',M) /\
                      (d * d' == n) (mod M)
                      ==> ring_mul hk (dia d) (dia d') = dia n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `module hecke_alg_one
      (jone (k:B ring) (h:real->B) M,hecke_module_one_bar k h M)`
  ASSUME_TAC THENL
   [JFH_ASM_SIMP_TAC[MODULE_HECKE_MODULE_ONE_BAR]; ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RATIONAL_DIAMOND_ONE_IN_HECKE_ALGEBRA THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    JFH_ASM_SIMP_TAC[RATIONAL_DIAMOND_ONE_JONE_MUL] THEN
    MATCH_MP_TAC RATIONAL_DIAMOND_ONE_JONE_CONG THEN ASM_REWRITE_TAC[]]);;

let JFC_DIAMOND_SUM_ABSORB = (CONV_RULE(TOP_DEPTH_CONV let_CONV) o prove)
 (`!(k:B ring) (h:real->B) (M:num) (q:num) (p:num) a.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        prime p /\ prime q /\ q divides M /\ a IN norm_free_reps_at M q
        ==> let hk = rational_hecke_algebra_one (jone k h M) p
                       (hecke_module_one_bar k h M)
            and dia = rational_diamond_one (jone k h M) p
                        (hecke_module_one_bar k h M) in
            ring_mul hk (ring_sum hk (norm_free_reps_at M q) dia) (dia a) =
            ring_sum hk (norm_free_reps_at M q) dia`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPECL [`M:num`; `q:num`] JFH_NORM_FREE_REPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "inj")))) THEN
  MP_TAC(SPECL [`M:num`; `q:num`; `a:num`] JFH_NORM_FREE_REPS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!d. d IN norm_free_reps_at M q ==> coprime(d,M)`
  ASSUME_TAC THENL
   [SIMP_TAC[norm_free_reps_at; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    JFC_DIAMOND_RING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `hk = rational_hecke_algebra_one (jone (k:B ring) (h:real->B) M) p
           (hecke_module_one_bar k h M)` THEN
  ABBREV_TAC
   `dia = rational_diamond_one (jone (k:B ring) (h:real->B) M) p
            (hecke_module_one_bar k h M)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mul")) THEN
  MP_TAC(ISPECL
   [`hk:(jfc_tate->jfc_tate)ring`; `dia:num->jfc_tate->jfc_tate`;
    `(dia:num->jfc_tate->jfc_tate) a`; `norm_free_reps_at M q`]
   RING_SUM_RMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (hk:(jfc_tate->jfc_tate)ring) (norm_free_reps_at M q)
      ((dia:num->jfc_tate->jfc_tate) o (\d. (a * d) MOD M))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN USE_THEN "mul" MATCH_MP_TAC THEN
    JFH_ASM_SIMP_TAC[] THEN MESON_TAC[CONG_RMOD; MULT_SYM; CONG_REFL];
    MP_TAC(ISPECL
     [`hk:(jfc_tate->jfc_tate)ring`; `\d:num. (a * d) MOD M`;
      `dia:num->jfc_tate->jfc_tate`; `norm_free_reps_at M q`]
     RING_SUM_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
      EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* So nd * nd = c * nd for the number c of the representatives: the element  *)
(* c - nd is killed by nd; and a ring homomorphism lam of hk into a field    *)
(* that kills nd does not kill c - nd, since c is invertible in hk.          *)
(* ------------------------------------------------------------------------- *)

let JFC_DIAMOND_SUM_COMPLEMENT =
 (CONV_RULE(TOP_DEPTH_CONV let_CONV) o prove)
 (`!(k:B ring) (h:real->B) (M:num) (q:num) (p:num).
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        prime p /\ prime q /\ q divides M
        ==> let hk = rational_hecke_algebra_one (jone k h M) p
                       (hecke_module_one_bar k h M)
            and dia = rational_diamond_one (jone k h M) p
                        (hecke_module_one_bar k h M) in
            let nd = ring_sum hk (norm_free_reps_at M q) dia in
            nd IN ring_carrier hk /\
            ring_sub hk (ring_of_num hk (CARD (norm_free_reps_at M q))) nd IN
            ring_carrier hk /\
            ring_mul hk nd
             (ring_sub hk (ring_of_num hk (CARD (norm_free_reps_at M q)))
                          nd) =
            ring_0 hk`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPECL [`M:num`; `q:num`] JFH_NORM_FREE_REPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(GEN `a:num` (ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `p:num`; `a:num`]
   JFC_DIAMOND_SUM_ABSORB)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    JFC_DIAMOND_RING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `hk = rational_hecke_algebra_one (jone (k:B ring) (h:real->B) M) p
           (hecke_module_one_bar k h M)` THEN
  ABBREV_TAC
   `dia = rational_diamond_one (jone (k:B ring) (h:real->B) M) p
            (hecke_module_one_bar k h M)` THEN
  ABBREV_TAC
   `nd:jfc_tate->jfc_tate = ring_sum hk (norm_free_reps_at M q) dia` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(nd:jfc_tate->jfc_tate) IN ring_carrier hk` ASSUME_TAC THENL
   [EXPAND_TAC "nd" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  JFH_ASM_SIMP_TAC[RING_SUB; RING_OF_NUM] THEN
  MATCH_MP_TAC RING_NORM_COMPLEMENT THEN ASM_REWRITE_TAC[RING_OF_NUM] THEN
  MP_TAC(ISPECL
   [`hk:(jfc_tate->jfc_tate)ring`; `dia:num->jfc_tate->jfc_tate`;
    `nd:jfc_tate->jfc_tate`; `norm_free_reps_at M q`] RING_SUM_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (hk:(jfc_tate->jfc_tate)ring) (norm_free_reps_at M q)
      (\d:num. (nd:jfc_tate->jfc_tate))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN JFH_ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_SUM_CONST THEN ASM_REWRITE_TAC[]]);;

let JFC_DIAMOND_SUM_COMPLEMENT_NONZERO =
 (CONV_RULE(TOP_DEPTH_CONV let_CONV) o prove)
 (`!(k:B ring) (h:real->B) (fK:C ring) (M:num) (q:num) (p:num) lam.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        prime p /\ prime q /\ q divides M /\ field fK
        ==> let hk = rational_hecke_algebra_one (jone k h M) p
                       (hecke_module_one_bar k h M)
            and dia = rational_diamond_one (jone k h M) p
                        (hecke_module_one_bar k h M) in
            let nd = ring_sum hk (norm_free_reps_at M q) dia in
            ring_homomorphism (hk,fK) lam /\ lam nd = ring_0 fK
            ==> ~(ring_sub hk
                    (ring_of_num hk (CARD (norm_free_reps_at M q))) nd IN
                  ring_kernel (hk,fK) lam)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPECL [`M:num`; `q:num`] JFH_NORM_FREE_REPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `~(CARD (norm_free_reps_at M q) = 0)` ASSUME_TAC THENL
   [JFH_ASM_SIMP_TAC[CARD_EQ_0] THEN
    UNDISCH_TAC `1 IN norm_free_reps_at M q` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module hecke_alg_one
      (jone (k:B ring) (h:real->B) M,hecke_module_one_bar k h M)`
  ASSUME_TAC THENL
   [JFH_ASM_SIMP_TAC[MODULE_HECKE_MODULE_ONE_BAR]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) (h:real->B) M`; `p:num`;
    `hecke_module_one_bar (k:B ring) (h:real->B) M`;
    `CARD (norm_free_reps_at M q)`]
   JFH_RATIONAL_HECKE_ALGEBRA_ONE_OF_NUM_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `hk = rational_hecke_algebra_one (jone (k:B ring) (h:real->B) M) p
           (hecke_module_one_bar k h M)` THEN
  ABBREV_TAC
   `nd:jfc_tate->jfc_tate =
    ring_sum hk (norm_free_reps_at M q)
      (rational_diamond_one (jone (k:B ring) (h:real->B) M) p
        (hecke_module_one_bar k h M))` THEN
  DISCH_THEN(X_CHOOSE_THEN `iv:jfc_tate->jfc_tate` STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(nd:jfc_tate->jfc_tate) IN ring_carrier hk` ASSUME_TAC THENL
   [EXPAND_TAC "nd" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  REWRITE_TAC[ring_kernel; IN_ELIM_THM; DE_MORGAN_THM] THEN DISJ2_TAC THEN
  MP_TAC(ISPECL
   [`hk:(jfc_tate->jfc_tate)ring`; `fK:C ring`;
    `lam:(jfc_tate->jfc_tate)->C`; `iv:jfc_tate->jfc_tate`;
    `ring_of_num (hk:(jfc_tate->jfc_tate)ring)
       (CARD (norm_free_reps_at M q))`]
   RING_HOMOMORPHISM_UNIT_NONZERO) THEN
  JFH_ASM_SIMP_TAC
   [RING_OF_NUM; FIELD_NONTRIVIAL; RING_SUB_RZERO;
    MATCH_MP RING_HOMOMORPHISM_SUB
     (ASSUME `ring_homomorphism
               (hk:(jfc_tate->jfc_tate)ring,fK:C ring) lam`);
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism
               (hk:(jfc_tate->jfc_tate)ring,fK:C ring) lam`)]);;

(* ------------------------------------------------------------------------- *)
(* The elements of the norm-free part nf fixed by the inertia group at       *)
(* (v,m) form a subspace of the rational Tate module (the Galois action is   *)
(* linear over the p-adic numbers).                                          *)
(* ------------------------------------------------------------------------- *)

let JFC_FIXED_SUBMODULE = (CONV_RULE(TOP_DEPTH_CONV let_CONV) o prove)
 (`!(k:B ring) (h:real->B) (M:num) (q:num) (p:num) v m.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ prime p
    ==> let vm = rational_tate_module (jone k h M) p
        and qp = padic_number_field p in
        let nf = {y | y IN group_carrier(FST vm) /\
                      !n. y n IN norm_free_part_at k h M q} in
        submodule qp vm nf
        ==> submodule qp vm
             {y | y IN nf /\
                  !sg. sg IN group_carrier
                              (inertia_group (rational_field,k) h
                                 (subring_generated k v) m)
                       ==> (\n. IMAGE (frag_extend (frag_of o
                                  IMAGE (laurent_coeffmap (k,k) sg)))
                                 (y n)) = y}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`] JFH_RATIONAL_ALGEBRAIC_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  ABBREV_TAC
   `nf = {y | y IN group_carrier(FST(rational_tate_module
                 (jone (k:B ring) (h:real->B) M) p)) /\
              !n. y n IN norm_free_part_at k h M q}` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`padic_number_field p`;
    `FST(rational_tate_module (jone (k:B ring) (h:real->B) M) p)`;
    `SND(rational_tate_module (jone (k:B ring) (h:real->B) M) p)`;
    `nf:jfc_tate->bool`;
    `group_carrier(inertia_group (rational_field,k:B ring) h
                     (subring_generated k v) m)`;
    `(rational_galois_rep
       (\sg. IMAGE (frag_extend (frag_of o
               IMAGE (laurent_coeffmap (k:B ring,k) sg))))):
     (B->B)->jfc_tate->jfc_tate`]
   SUBMODULE_FIXED_POINTS) THEN
  ASM_REWRITE_TAC[PAIR] THEN REWRITE_TAC[rational_galois_rep] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`; `sg:B->B`]
    JFH_GALOIS_HECKE_LINEAR) THEN
  ASM_REWRITE_TAC[rational_galois_rep] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `(sg:B->B) IN group_carrier
        (inertia_group (rational_field,k) h (subring_generated k v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Equality in the count. By G6_I_A the fixed part fx of nf has at least     *)
(* half the dimension of nf; it lies in the kernel w0 of sg0 - 1 on nf, for  *)
(* every sg0 of the inertia group. So nf has at most twice the dimension of  *)
(* w0, and when w0 has at most half the dimension of nf then w0 = fx: the    *)
(* elements of nf fixed by sg0 are fixed by the whole inertia group.         *)
(* ------------------------------------------------------------------------- *)

let JFC_FIXED_EQUALITY = (CONV_RULE(TOP_DEPTH_CONV let_CONV) o prove)
 (`!(k:B ring) (h:real->B) (M:num) (q:num) (p:num) v m sg0.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ prime p /\ prime q /\ q divides M /\
    ~(q EXP 2 divides M) /\ 5 <= M DIV q /\ ~(p = q) /\
    valuation_lies_over k (v,m) q /\
    sg0 IN group_carrier(inertia_group (rational_field,k) h
                           (subring_generated k v) m)
    ==> let vm = rational_tate_module (jone k h M) p
        and qp = padic_number_field p
        and act = \sg. IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg))) in
        let nf = {y | y IN group_carrier(FST vm) /\
                      !n. y n IN norm_free_part_at k h M q} in
        let w0 = {y | y IN nf /\ rational_galois_rep act sg0 y = y} in
        submodule qp vm nf /\ submodule qp vm w0
        ==> module_dimension qp (submodule_generated qp vm nf) <=
            2 * module_dimension qp (submodule_generated qp vm w0) /\
            (2 * module_dimension qp (submodule_generated qp vm w0) <=
             module_dimension qp (submodule_generated qp vm nf)
             ==> !y sg. y IN w0 /\
                        sg IN group_carrier
                               (inertia_group (rational_field,k) h
                                  (subring_generated k v) m)
                        ==> rational_galois_rep act sg y = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`] JFH_RATIONAL_ALGEBRAIC_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    JFH_RATIONAL_TATE_MODULE_JONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `p:num`;
                 `v:B->bool`; `m:B->bool`] JFC_FIXED_SUBMODULE) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `p:num`;
                 `v:B->bool`; `m:B->bool`] G6_I_A) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC
   `nf = {y | y IN group_carrier(FST(rational_tate_module
                 (jone (k:B ring) (h:real->B) M) p)) /\
              !n. y n IN norm_free_part_at k h M q}` THEN
  ABBREV_TAC
   `fx = {y:jfc_tate |
            y IN nf /\
            !sg. sg IN group_carrier
                        (inertia_group (rational_field,k:B ring) h
                           (subring_generated k v) m)
                 ==> (\n. IMAGE (frag_extend (frag_of o
                            IMAGE (laurent_coeffmap (k,k) sg)))
                           (y n)) = y}` THEN
  ABBREV_TAC
   `w0 = {y:jfc_tate |
            y IN nf /\
            rational_galois_rep
             (\sg. IMAGE (frag_extend (frag_of o
                     IMAGE (laurent_coeffmap (k:B ring,k) sg))))
             (sg0:B->B) y = y}` THEN
  ABBREV_TAC
   `dn = module_dimension (padic_number_field p)
          (submodule_generated (padic_number_field p)
            (rational_tate_module (jone (k:B ring) (h:real->B) M) p)
            (nf:jfc_tate->bool))` THEN
  ABBREV_TAC
   `dw = module_dimension (padic_number_field p)
          (submodule_generated (padic_number_field p)
            (rational_tate_module (jone (k:B ring) (h:real->B) M) p)
            (w0:jfc_tate->bool))` THEN
  ABBREV_TAC
   `df = module_dimension (padic_number_field p)
          (submodule_generated (padic_number_field p)
            (rational_tate_module (jone (k:B ring) (h:real->B) M) p)
            (fx:jfc_tate->bool))` THEN
  DISCH_THEN(LABEL_TAC "ia") THEN DISCH_THEN(LABEL_TAC "fxs") THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `submodule (padic_number_field p)
      (rational_tate_module (jone (k:B ring) (h:real->B) M) p)
      (fx:jfc_tate->bool)`
  ASSUME_TAC THENL
   [REMOVE_THEN "fxs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(fx:jfc_tate->bool) SUBSET w0` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["fx"; "w0"] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; rational_galois_rep] THEN
    X_GEN_TAC `y:jfc_tate` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_number_field p`;
    `rational_tate_module (jone (k:B ring) (h:real->B) M) p`;
    `nf:jfc_tate->bool`] SUBMODULE_EXISTS_INDEPENDENT_CARD_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:jfc_tate->bool` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "ia" (MP_TAC o SPEC `bs:jfc_tate->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:jfc_tate->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`padic_number_field p`;
    `rational_tate_module (jone (k:B ring) (h:real->B) M) p`;
    `fx:jfc_tate->bool`; `cs:jfc_tate->bool`]
   MODULE_INDEPENDENT_CARD_LE_SUBMODULE_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`padic_number_field p`;
    `rational_tate_module (jone (k:B ring) (h:real->B) M) p`;
    `fx:jfc_tate->bool`; `w0:jfc_tate->bool`] SUBMODULE_DIMENSION_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`dn <= 2 * CARD(cs:jfc_tate->bool)`;
      `CARD(cs:jfc_tate->bool) <= df`; `df <= dw`] THEN
    ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`padic_number_field p`;
    `rational_tate_module (jone (k:B ring) (h:real->B) M) p`;
    `fx:jfc_tate->bool`; `w0:jfc_tate->bool`] SUBMODULE_EQ_BY_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`2 * dw <= dn`; `dn <= 2 * CARD(cs:jfc_tate->bool)`;
      `CARD(cs:jfc_tate->bool) <= df`] THEN
    ARITH_TAC;
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
  EXPAND_TAC "fx" THEN REWRITE_TAC[IN_ELIM_THM; rational_galois_rep] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator T_l at a prime l in the rational Hecke algebra of a    *)
(* Hecke module, and its values. (General, as the lemmas on the diamond      *)
(* operators.)                                                               *)
(* ------------------------------------------------------------------------- *)

let JFC_HECKE_GEN_ONE = prove
 (`!l. prime l ==> hecke_gen_one l IN ring_carrier hecke_alg_one`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_gen_one; hecke_alg_one; POLY_VAR; IN_UNION;
              IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let JFC_RATIONAL_HECKE_ONE_IN_HECKE_ALGEBRA = prove
 (`!(gp:A group) p (e:(((num+num)->num)->int)->A->A) l.
        prime p /\ module hecke_alg_one (gp,e) /\ prime l
        ==> rational_hecke_one gp p e l IN
            ring_carrier(rational_hecke_algebra_one gp p e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`gp:A group`; `p:num`; `e:(((num+num)->num)->int)->A->A`]
    RATIONAL_HECKE_ALGEBRA_ONE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[rational_hecke_one] THEN
  DISCH_THEN(MATCH_MP_TAC o el 7 o CONJUNCTS) THEN
  JFH_ASM_SIMP_TAC[JFC_HECKE_GEN_ONE]);;

let JFC_RATIONAL_HECKE_ONE_APPLY = prove
 (`!(gp:A group) p (e:(((num+num)->num)->int)->A->A) l y.
        y IN group_carrier(FST(rational_tate_module gp p))
        ==> rational_hecke_one gp p e l y =
            (\n. e (hecke_gen_one l) (y n))`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rational_hecke_one; RESTRICTION; rational_hecke_rep_one]);;

(* ------------------------------------------------------------------------- *)
(* The norm-free part of the rational Tate module is closed under powers     *)
(* (it is the kernel of the sum of the diamonds, an element of hk).          *)
(* ------------------------------------------------------------------------- *)

let JFC_NORM_FREE_POW = prove
 (`!(k:B ring) (h:real->B) M q p y a.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        prime p /\ prime q /\ q divides M /\
        y IN group_carrier(FST(rational_tate_module (jone k h M) p)) /\
        (!n. y n IN norm_free_part_at k h M q)
        ==> !n. group_pow (jone k h M) (y n) a IN norm_free_part_at k h M q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module hecke_alg_one
      (jone (k:B ring) (h:real->B) M,hecke_module_one_bar k h M)`
  ASSUME_TAC THENL
   [JFH_ASM_SIMP_TAC[MODULE_HECKE_MODULE_ONE_BAR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `p:num`;
                 `y:jfc_tate`] JFH_NORM_FREE_KERNEL) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `p:num`;
    `group_pow (FST(rational_tate_module (jone (k:B ring) (h:real->B) M) p))
               y a`] JFH_NORM_FREE_KERNEL) THEN
  MP_TAC(SPECL
   [`ring_sum (rational_hecke_algebra_one (jone (k:B ring) (h:real->B) M) p
                (hecke_module_one_bar k h M))
              (norm_free_reps_at M q)
              (rational_diamond_one (jone k h M) p
                (hecke_module_one_bar k h M))`;
    `y:jfc_tate`; `a:num`]
   (el 8 (CONJUNCTS(MATCH_MP RATIONAL_HECKE_ALGEBRA_ONE_APPLY
     (CONJ (ASSUME `prime p`)
           (ASSUME `module hecke_alg_one
                     (jone (k:B ring) (h:real->B) M,
                      hecke_module_one_bar k h M)`)))))) THEN
  JFH_ASM_SIMP_TAC[GROUP_POW; RING_SUM] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. group_pow (FST(rational_tate_module (jone (k:B ring) (h:real->B) M)
                    p)) y a n IN
        norm_free_part_at k h M q`
  MP_TAC THENL
   [ASM_REWRITE_TAC[GROUP_POW_ID];
    REWRITE_TAC[RATIONAL_TATE_MODULE_POW]]);;

(* ------------------------------------------------------------------------- *)
(* An element y of the rational Tate module of J_1(M) that is norm-free and  *)
(* fixed by the inertia group at (v,m) has a multiple p^c y in the Tate      *)
(* module with the same two properties.                                      *)
(* ------------------------------------------------------------------------- *)

let JFC_TATE_MULTIPLE = prove
 (`!(k:B ring) (h:real->B) M q p v m y.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ prime p /\ prime q /\ q divides M /\
        y IN group_carrier(FST(rational_tate_module (jone k h M) p)) /\
        (!n. y n IN norm_free_part_at k h M q) /\
        (!sg. sg IN group_carrier(inertia_group (rational_field,k) h
                                    (subring_generated k v) m)
              ==> (\n. IMAGE (frag_extend (frag_of o
                         IMAGE (laurent_coeffmap (k,k) sg))) (y n)) = y)
        ==> ?c. (\n. group_pow (jone k h M) (y n) (p EXP c)) IN
                group_carrier(tate_module (jone k h M) p) /\
                (!n. group_pow (jone k h M) (y n) (p EXP c) IN
                     norm_free_part_at k h M q) /\
                (!sg. sg IN group_carrier
                             (inertia_group (rational_field,k) h
                                (subring_generated k v) m)
                      ==> (\n. IMAGE (frag_extend (frag_of o
                                 IMAGE (laurent_coeffmap (k,k) sg)))
                               (group_pow (jone k h M) (y n) (p EXP c))) =
                          (\n. group_pow (jone k h M) (y n) (p EXP c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`] JFH_RATIONAL_ALGEBRAIC_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `abelian_group (jone (k:B ring) (h:real->B) M)`
  ASSUME_TAC THENL
   [JFH_ASM_SIMP_TAC[ABELIAN_GROUP_JONE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`jone (k:B ring) (h:real->B) M`; `p:num`; `y:jfc_tate`]
    IN_RATIONAL_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `c:num`)) THEN
  EXISTS_TAC `c:num` THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`jone (k:B ring) (h:real->B) M`; `p:num`; `y:jfc_tate`;
                   `c:num`] RATIONAL_TATE_MODULE_PRIME_POWER_MULTIPLE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MATCH_MP_TAC JFC_NORM_FREE_POW THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(sg:B->B) IN group_carrier(galois_group (rational_field,k) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(sg:B->B) IN group_carrier
        (inertia_group (rational_field,k) h (subring_generated k v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `sg:B->B`]
    JFH_GALOIS_ACTION_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`(y:jfc_tate) n`; `p EXP c`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sg:B->B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o C AP_THM `n:num`) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius clause. For y in the rational Tate module, norm-free and    *)
(* fixed by the inertia group at (v,m): first, by G6_I_B at the multiple     *)
(* p^c y in the Tate module, component by component.                         *)
(* ------------------------------------------------------------------------- *)

let JFC_FROBENIUS_COMPONENT = prove
 (`!(k:B ring) (h:real->B) (M:num) (q:num) (p:num) v m fb y.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ prime p /\ prime q /\ q divides M /\
    ~(q EXP 2 divides M) /\ 5 <= M DIV q /\ ~(p = q) /\
    valuation_lies_over k (v,m) q /\
    is_frobenius_at (rational_field,k) h (v,m) q fb /\
    y IN group_carrier(FST(rational_tate_module (jone k h M) p)) /\
    (!n. y n IN norm_free_part_at k h M q) /\
    (!sg. sg IN group_carrier(inertia_group (rational_field,k) h
                                (subring_generated k v) m)
          ==> (\n. IMAGE (frag_extend (frag_of o
                     IMAGE (laurent_coeffmap (k,k) sg))) (y n)) = y)
    ==> ?c. !n. group_mul (jone k h M)
                 (IMAGE (frag_extend (frag_of o
                    IMAGE (laurent_coeffmap (k,k) fb)))
                   (hecke_module_one_bar k h M (hecke_gen_one q)
                     (group_pow (jone k h M) (y n) (p EXP c))))
                 (group_inv (jone k h M)
                   (group_pow (jone k h M)
                     (group_pow (jone k h M) (y n) (p EXP c)) q)) =
                group_id (jone k h M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `p:num`;
                 `v:B->bool`; `m:B->bool`; `y:jfc_tate`]
    JFC_TATE_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `p:num`; `v:B->bool`;
    `m:B->bool`; `fb:B->B`;
    `\n:num. group_pow (jone (k:B ring) (h:real->B) M)
                       ((y:jfc_tate) n) (p EXP c)`] G6_I_B) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[TATE_MODULE_MUL_ID; TATE_MODULE_INV; TATE_MODULE_POW;
              tate_hecke_rep_one] THEN
  GEN_REWRITE_TAC LAND_CONV [FUN_EQ_THM] THEN REWRITE_TAC[]);;

(* Then for y itself: both sides lie in the rational Tate module, and their  *)
(* p^c-th powers agree (the Galois action and T_q are homomorphisms of       *)
(* J_1(M)); the rational Tate module is torsion-free.                        *)

let JFC_FROBENIUS_FIXED = prove
 (`!(k:B ring) (h:real->B) (M:num) (q:num) (p:num) v m fb y.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ prime p /\ prime q /\ q divides M /\
    ~(q EXP 2 divides M) /\ 5 <= M DIV q /\ ~(p = q) /\
    valuation_lies_over k (v,m) q /\
    is_frobenius_at (rational_field,k) h (v,m) q fb /\
    y IN group_carrier(FST(rational_tate_module (jone k h M) p)) /\
    (!n. y n IN norm_free_part_at k h M q) /\
    (!sg. sg IN group_carrier(inertia_group (rational_field,k) h
                                (subring_generated k v) m)
          ==> (\n. IMAGE (frag_extend (frag_of o
                     IMAGE (laurent_coeffmap (k,k) sg))) (y n)) = y)
    ==> (\n. IMAGE (frag_extend (frag_of o
               IMAGE (laurent_coeffmap (k,k) fb)))
             (hecke_module_one_bar k h M (hecke_gen_one q) (y n))) =
        group_pow (FST(rational_tate_module (jone k h M) p)) y q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `p:num`;
                 `v:B->bool`; `m:B->bool`; `fb:B->B`; `y:jfc_tate`]
    JFC_FROBENIUS_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (LABEL_TAC "ib")) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`] JFH_RATIONAL_ALGEBRAIC_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `abelian_group (jone (k:B ring) (h:real->B) M) /\
    module hecke_alg_one (jone k h M,hecke_module_one_bar k h M) /\
    hecke_gen_one q IN ring_carrier hecke_alg_one`
  STRIP_ASSUME_TAC THENL
   [JFH_ASM_SIMP_TAC[ABELIAN_GROUP_JONE; MODULE_HECKE_MODULE_ONE_BAR;
                     JFC_HECKE_GEN_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(fb:B->B) IN group_carrier(galois_group (rational_field,k) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `is_frobenius_at (rational_field,k:B ring) h (v,m) q fb` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `fb:B->B`]
    JFH_GALOIS_ACTION_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier (jone (k:B ring) (h:real->B) M)
        ==> IMAGE (frag_extend (frag_of o
              IMAGE (laurent_coeffmap (k,k) (fb:B->B)))) x IN
            group_carrier (jone k h M)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`jone (k:B ring) (h:real->B) M`; `p:num`; `y:jfc_tate`]
    IN_RATIONAL_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o GEN `n:num` o CONJUNCT1 o SPEC `n:num` o
    CONJUNCT1) THEN
  MATCH_MP_TAC RATIONAL_TATE_MODULE_POW_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`jone (k:B ring) (h:real->B) M`; `p:num`; `p EXP c`] THEN
  JFH_ASM_SIMP_TAC[GROUP_POW; EXP_EQ_0; PRIME_IMP_NZ] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\n. hecke_module_one_bar (k:B ring) (h:real->B) M (hecke_gen_one q)
             ((y:jfc_tate) n)) IN
      group_carrier(FST(rational_tate_module (jone k h M) p))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`jone (k:B ring) (h:real->B) M`; `p:num`;
        `hecke_module_one_bar (k:B ring) (h:real->B) M`; `q:num`;
        `y:jfc_tate`] JFC_RATIONAL_HECKE_ONE_APPLY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(el 0 (CONJUNCTS(MATCH_MP
        RATIONAL_HECKE_ALGEBRA_ONE_APPLY
        (CONJ (ASSUME `prime p`)
              (ASSUME `module hecke_alg_one
                        (jone (k:B ring) (h:real->B) M,
                         hecke_module_one_bar k h M)`))))) THEN
      JFH_ASM_SIMP_TAC[JFC_RATIONAL_HECKE_ONE_IN_HECKE_ALGEBRA];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`; `fb:B->B`]
      JFH_GALOIS_HECKE_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE; rational_galois_rep] THEN
    DISCH_THEN(MP_TAC o SPEC
     `\n:num. hecke_module_one_bar (k:B ring) (h:real->B) M
                (hecke_gen_one q) ((y:jfc_tate) n)` o
     CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RATIONAL_TATE_MODULE_POW] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `hecke_module_one_bar (k:B ring) (h:real->B) M (hecke_gen_one q)
      ((y:jfc_tate) n) IN group_carrier (jone k h M) /\
    group_pow (jone k h M) (y n) (p EXP c) IN group_carrier (jone k h M)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    JFH_ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
  FIRST_ASSUM(fun th ->
    JFH_ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_SMUL_POW th)]) THEN
  TRANS_TAC EQ_TRANS
   `group_pow (jone (k:B ring) (h:real->B) M)
      (group_pow (jone k h M) ((y:jfc_tate) n) (p EXP c)) q` THEN
  CONJ_TAC THENL
   [REMOVE_THEN "ib" (MP_TAC o SPEC `n:num`) THEN
    MATCH_MP_TAC EQ_IMP THEN
    MATCH_MP_TAC(REWRITE_RULE[group_div] GROUP_DIV_EQ_ID) THEN
    JFH_ASM_SIMP_TAC
     [GROUP_POW;
      MATCH_MP MODULE_SMUL
       (ASSUME `module hecke_alg_one
                 (jone (k:B ring) (h:real->B) M,
                  hecke_module_one_bar k h M)`)];
    JFH_ASM_SIMP_TAC[GROUP_POW_POW] THEN AP_TERM_TAC THEN
    MATCH_ACCEPT_TAC MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Equality in the count for the element sg0 of the inertia group of         *)
(* JFH_INERTIA_SETTING, in the terms of the abstract theorems: nd the sum    *)
(* of the diamonds; the elements killed by nd and fixed by sg0 have exactly  *)
(* half the dimension of the elements killed by nd, and they are fixed by    *)
(* the whole inertia group.                                                  *)
(* ------------------------------------------------------------------------- *)

let JFC_COUNT_EQUALITY = (CONV_RULE(TOP_DEPTH_CONV let_CONV) o prove)
 (`!(k:B ring) (h:real->B) (M:num) (q:num) (p:num) v m sg0 b0 b1 d0 w.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ prime p /\ prime q /\ q divides M /\
    ~(q EXP 2 divides M) /\ 5 <= M DIV q /\ ~(p = q) /\
    valuation_lies_over k (v,m) q
    ==> let ee = hecke_module_one_bar k h M
        and jm = jone k h M
        and act = \sg. IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg))) in
        let hk = rational_hecke_algebra_one jm p ee
        and vm = rational_tate_module jm p
        and dia = rational_diamond_one jm p ee
        and qp = padic_number_field p in
        let vg = FST vm
        and nd = ring_sum hk (norm_free_reps_at M q) dia in
        sg0 IN group_carrier(inertia_group (rational_field,k) h
                               (subring_generated k v) m) /\
        ~(b0 = b1) /\
        module_basis hk (vg,(\t y. t y)) {b0,b1} /\
        module_homomorphism hk ((vg,(\t y. t y)),(vg,(\t y. t y)))
          (rational_galois_rep act sg0) /\
        dia d0 IN ring_carrier hk /\ w IN ring_carrier hk /\
        (!a b c d.
            a IN ring_carrier hk /\ b IN ring_carrier hk /\
            c IN ring_carrier hk /\ d IN ring_carrier hk /\
            rational_galois_rep act sg0 b0 = group_mul vg (a b0) (c b1) /\
            rational_galois_rep act sg0 b1 = group_mul vg (b b0) (d b1)
            ==> ring_mul hk (dia d0)
                 (ring_sub hk (ring_mul hk a d) (ring_mul hk b c)) =
                ring_1 hk) /\
        (!x. x IN ring_carrier hk /\ ring_mul hk nd x = ring_0 hk
             ==> ring_mul hk w
                  (ring_mul hk (ring_sub hk (dia d0) (ring_1 hk)) x) = x)
        ==> module_dimension qp (submodule_generated qp vm
              {y | y IN group_carrier vg /\ nd y = group_id vg}) <=
            2 * module_dimension qp (submodule_generated qp vm
                  {y | y IN group_carrier vg /\ nd y = group_id vg /\
                       rational_galois_rep act sg0 y = y}) /\
            (!y sg. y IN group_carrier vg /\ nd y = group_id vg /\
                    rational_galois_rep act sg0 y = y /\
                    sg IN group_carrier
                           (inertia_group (rational_field,k) h
                              (subring_generated k v) m)
                    ==> rational_galois_rep act sg y = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`] JFH_RATIONAL_ALGEBRAIC_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    JFH_HECKE_FRAME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`padic_number_field p`;
    `rational_hecke_algebra_one (jone (k:B ring) (h:real->B) M) p
       (hecke_module_one_bar k h M)`;
    `\c. RESTRICTION
          (group_carrier(FST(rational_tate_module
             (jone (k:B ring) (h:real->B) M) p)))
          (SND(rational_tate_module (jone k h M) p) c)`;
    `FST(rational_tate_module (jone (k:B ring) (h:real->B) M) p)`;
    `SND(rational_tate_module (jone (k:B ring) (h:real->B) M) p)`;
    `\(t:jfc_tate->jfc_tate) (y:jfc_tate). t y`;
    `b0:jfc_tate`; `b1:jfc_tate`;
    `(rational_galois_rep
       (\sg. IMAGE (frag_extend (frag_of o
               IMAGE (laurent_coeffmap (k:B ring,k) sg))))
       (sg0:B->B)):jfc_tate->jfc_tate`;
    `ring_sum (rational_hecke_algebra_one (jone (k:B ring) (h:real->B) M) p
                (hecke_module_one_bar k h M))
              (norm_free_reps_at M q)
              (rational_diamond_one (jone k h M) p
                (hecke_module_one_bar k h M))`;
    `rational_diamond_one (jone (k:B ring) (h:real->B) M) p
       (hecke_module_one_bar k h M) d0`;
    `w:jfc_tate->jfc_tate`]
   MODULE_BASIS_PAIR_FIXED_DIMENSION_LE_ALT) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[RING_SUM] THEN REWRITE_TAC[PAIR] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `p:num`;
                 `v:B->bool`; `m:B->bool`; `sg0:B->B`]
    JFC_FIXED_EQUALITY) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{y | y IN group_carrier(FST(rational_tate_module
                              (jone (k:B ring) (h:real->B) M) p)) /\
         !n. y n IN norm_free_part_at k h M q} =
    {y | y IN group_carrier(FST(rational_tate_module (jone k h M) p)) /\
         ring_sum (rational_hecke_algebra_one (jone k h M) p
                    (hecke_module_one_bar k h M))
                  (norm_free_reps_at M q)
                  (rational_diamond_one (jone k h M) p
                    (hecke_module_one_bar k h M)) y =
         group_id(FST(rational_tate_module (jone k h M) p))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:jfc_tate` THEN
    ASM_CASES_TAC
     `(y:jfc_tate) IN group_carrier(FST(rational_tate_module
        (jone (k:B ring) (h:real->B) M) p))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC JFH_NORM_FREE_KERNEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE FIXED VECTOR: for a ring homomorphism lam of the rational Hecke       *)
(* algebra hk of J_1(M) into a field that kills the sum of the diamond       *)
(* operators <d>, d = 1 modulo M DIV q, an element y of the rational Tate    *)
(* module, norm-free, fixed by the inertia group at (v,m), outside           *)
(* (kernel of lam) V, with Frobenius (T_q y) = q y for every Frobenius       *)
(* element at (v,m). The homomorphism lam into a field shows that J_1(M) is  *)
(* not the trivial group, as JFH_INERTIA_SETTING asks. (The count over the   *)
(* Hecke algebra is proved here directly.)                                   *)
(* ------------------------------------------------------------------------- *)

let JONE_FIXED_VECTOR = prove
 (`!(k:B ring) (h:real->B) (fK:C ring) (M:num) (q:num) (p:num) lam v m.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ prime p /\ prime q /\ q divides M /\
    ~(q EXP 2 divides M) /\ 5 <= M DIV q /\ ~(p = q) /\
    field fK /\ valuation_lies_over k (v,m) q
    ==> let ee = hecke_module_one_bar k h M
        and jm = jone k h M
        and act = \sg. IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg)))
        and ds = {d:num | d < M /\ coprime(d,M) /\
                          (d == 1) (mod (M DIV q))} in
        let hk = rational_hecke_algebra_one jm p ee
        and vg = FST(rational_tate_module jm p)
        and dia = rational_diamond_one jm p ee
        and tl = rational_hecke_one jm p ee in
        ring_homomorphism(hk,fK) lam /\
        lam (ring_sum hk ds dia) = ring_0 fK
        ==> ?y. y IN group_carrier vg /\
                (!n. y n IN norm_free_part_at k h M q) /\
                (!sg. sg IN group_carrier
                             (inertia_group (rational_field,k) h
                                (subring_generated k v) m)
                      ==> rational_galois_rep act sg y = y) /\
                ~(y IN module_ideal_product hk (vg,(\t z. t z))
                         (ring_kernel (hk,fK) lam) (group_carrier vg)) /\
                (!fb. is_frobenius_at (rational_field,k) h (v,m) q fb
                      ==> rational_galois_rep act fb (tl q y) =
                          group_pow vg y q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[GSYM norm_free_reps_at] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`] JFH_RATIONAL_ALGEBRAIC_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    JFH_HECKE_FRAME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `fK:C ring`; `M:num`; `p:num`;
    `lam:(jfc_tate->jfc_tate)->C`] JFH_HECKE_POINT_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `p:num`;
                 `v:B->bool`; `m:B->bool`] JFH_INERTIA_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg0:B->B` (X_CHOOSE_THEN `b0:jfc_tate`
   (X_CHOOSE_THEN `b1:jfc_tate` (X_CHOOSE_THEN `d0:num`
     (X_CHOOSE_THEN `w:jfc_tate->jfc_tate` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `p:num`; `v:B->bool`;
    `m:B->bool`; `sg0:B->B`; `b0:jfc_tate`; `b1:jfc_tate`; `d0:num`;
    `w:jfc_tate->jfc_tate`] JFC_COUNT_EQUALITY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `p:num`]
    JFC_DIAMOND_SUM_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `fK:C ring`; `M:num`; `q:num`; `p:num`;
    `lam:(jfc_tate->jfc_tate)->C`] JFC_DIAMOND_SUM_COMPLEMENT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_ideal
     (rational_hecke_algebra_one (jone (k:B ring) (h:real->B) M) p
       (hecke_module_one_bar k h M))
     (ring_kernel
       (rational_hecke_algebra_one (jone k h M) p
         (hecke_module_one_bar k h M),fK:C ring) lam)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_number_field p`;
    `rational_hecke_algebra_one (jone (k:B ring) (h:real->B) M) p
       (hecke_module_one_bar k h M)`;
    `\c. RESTRICTION
          (group_carrier(FST(rational_tate_module
             (jone (k:B ring) (h:real->B) M) p)))
          (SND(rational_tate_module (jone k h M) p) c)`;
    `FST(rational_tate_module (jone (k:B ring) (h:real->B) M) p)`;
    `SND(rational_tate_module (jone (k:B ring) (h:real->B) M) p)`;
    `\(t:jfc_tate->jfc_tate) (y:jfc_tate). t y`;
    `b0:jfc_tate`; `b1:jfc_tate`;
    `(rational_galois_rep
       (\sg. IMAGE (frag_extend (frag_of o
               IMAGE (laurent_coeffmap (k:B ring,k) sg))))
       (sg0:B->B)):jfc_tate->jfc_tate`;
    `ring_sum (rational_hecke_algebra_one (jone (k:B ring) (h:real->B) M) p
                (hecke_module_one_bar k h M))
              (norm_free_reps_at M q)
              (rational_diamond_one (jone k h M) p
                (hecke_module_one_bar k h M))`;
    `rational_diamond_one (jone (k:B ring) (h:real->B) M) p
       (hecke_module_one_bar k h M) d0`;
    `w:jfc_tate->jfc_tate`;
    `ring_kernel
      (rational_hecke_algebra_one (jone (k:B ring) (h:real->B) M) p
        (hecke_module_one_bar k h M),fK:C ring) lam`;
    `ring_sub (rational_hecke_algebra_one (jone (k:B ring) (h:real->B) M) p
                (hecke_module_one_bar k h M))
       (ring_of_num (rational_hecke_algebra_one (jone k h M) p
                      (hecke_module_one_bar k h M))
                    (CARD (norm_free_reps_at M q)))
       (ring_sum (rational_hecke_algebra_one (jone k h M) p
                   (hecke_module_one_bar k h M))
                 (norm_free_reps_at M q)
                 (rational_diamond_one (jone k h M) p
                   (hecke_module_one_bar k h M)))`]
   MODULE_BASIS_PAIR_FIXED_VECTOR) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[PAIR; RING_SUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:jfc_tate` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:jfc_tate` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n. (y:jfc_tate) n IN norm_free_part_at (k:B ring) h M q`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `p:num`;
                   `y:jfc_tate`] JFH_NORM_FREE_KERNEL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
                (inertia_group (rational_field,k:B ring) h
                   (subring_generated k v) m)
         ==> rational_galois_rep
              (\sg. IMAGE (frag_extend (frag_of o
                      IMAGE (laurent_coeffmap (k,k) sg)))) sg
              (y:jfc_tate) = y`
  ASSUME_TAC THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `fb:B->B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `p:num`;
                 `v:B->bool`; `m:B->bool`; `fb:B->B`; `y:jfc_tate`]
    JFC_FROBENIUS_FIXED) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `sg:B->B`) THEN
    ASM_REWRITE_TAC[rational_galois_rep];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[rational_galois_rep] THEN
    JFH_ASM_SIMP_TAC[JFC_RATIONAL_HECKE_ONE_APPLY]]);;

remove_type_abbrev "jfc_tate";;
the_interface := mg_jone_fixed_count_saved_interface;;
type_invention_error := mg_jone_fixed_count_saved_tie;;
