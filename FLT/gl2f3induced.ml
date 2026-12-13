(* ========================================================================= *)
(* GL2(F3) and its lifts to GL2(Z[sqrt(-2)]): the trace of any section psi   *)
(* of reduction GL2(Z[sqrt(-2)]) -> GL2(F3), under any embedding iota of     *)
(* Z[sqrt(-2)] in C, is Ind_ZU psi1 - Ind_C8 theta for a character theta of  *)
(* order 8 of the non-split torus C8 = F9^* and a character psi1 of order 6  *)
(* of ZU = {+/-1} x U (U the unipotent upper triangular group), both with    *)
(* values in the unit group of C. The trace table of psi is                  *)
(* LT_SECTION_TRACE_EXPLICIT.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;
needs "Library/matrix_groups.ml";;
type_invention_error := true;;
needs "FLT/ltlift.ml";;

(* ------------------------------------------------------------------------- *)
(* The subgroups ZU = {+/-1} x U and C8 = F9^* of GL2(F3) and the induced    *)
(* class function.                                                           *)
(* ------------------------------------------------------------------------- *)

let gl2_f3_zu = new_definition
 `gl2_f3_zu =
    {x:int^2^2 | x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
                 x$2$1 = &0 /\ x$1$1 = x$2$2}`;;

let gl2_f3_c8 = new_definition
 `gl2_f3_c8 =
    {x:int^2^2 | x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
                 x$1$1 = x$2$2 /\
                 x$1$2 = ring_neg (integer_mod_ring 3) (x$2$1)}`;;

let induced_class_function = new_definition
 `induced_class_function (G:A group) (H:A->bool) (c:A->complex) (g:A) =
    Cx(inv(&(CARD H))) *
    vsum (group_carrier G)
         (\x. if group_conjugation G (group_inv G x) g IN H
              then c(group_conjugation G (group_inv G x) g) else Cx(&0))`;;

(* ------------------------------------------------------------------------- *)
(* GL2(F3) explicitly; ZU and C8 are subgroups.                              *)
(* ------------------------------------------------------------------------- *)

let GL2_F3_CARRIER_EXPLICIT = prove
 (`group_carrier(general_linear_group(integer_mod_ring 3)):int^2^2->bool =
   {ring_mat2 (&0) (&1) (&1) (&0), ring_mat2 (&0) (&1) (&1) (&1),
    ring_mat2 (&0) (&1) (&1) (&2), ring_mat2 (&0) (&1) (&2) (&0),
    ring_mat2 (&0) (&1) (&2) (&1), ring_mat2 (&0) (&1) (&2) (&2),
    ring_mat2 (&0) (&2) (&1) (&0), ring_mat2 (&0) (&2) (&1) (&1),
    ring_mat2 (&0) (&2) (&1) (&2), ring_mat2 (&0) (&2) (&2) (&0),
    ring_mat2 (&0) (&2) (&2) (&1), ring_mat2 (&0) (&2) (&2) (&2),
    ring_mat2 (&1) (&0) (&0) (&1), ring_mat2 (&1) (&0) (&0) (&2),
    ring_mat2 (&1) (&0) (&1) (&1), ring_mat2 (&1) (&0) (&1) (&2),
    ring_mat2 (&1) (&0) (&2) (&1), ring_mat2 (&1) (&0) (&2) (&2),
    ring_mat2 (&1) (&1) (&0) (&1), ring_mat2 (&1) (&1) (&0) (&2),
    ring_mat2 (&1) (&1) (&1) (&0), ring_mat2 (&1) (&1) (&1) (&2),
    ring_mat2 (&1) (&1) (&2) (&0), ring_mat2 (&1) (&1) (&2) (&1),
    ring_mat2 (&1) (&2) (&0) (&1), ring_mat2 (&1) (&2) (&0) (&2),
    ring_mat2 (&1) (&2) (&1) (&0), ring_mat2 (&1) (&2) (&1) (&1),
    ring_mat2 (&1) (&2) (&2) (&0), ring_mat2 (&1) (&2) (&2) (&2),
    ring_mat2 (&2) (&0) (&0) (&1), ring_mat2 (&2) (&0) (&0) (&2),
    ring_mat2 (&2) (&0) (&1) (&1), ring_mat2 (&2) (&0) (&1) (&2),
    ring_mat2 (&2) (&0) (&2) (&1), ring_mat2 (&2) (&0) (&2) (&2),
    ring_mat2 (&2) (&1) (&0) (&1), ring_mat2 (&2) (&1) (&0) (&2),
    ring_mat2 (&2) (&1) (&1) (&0), ring_mat2 (&2) (&1) (&1) (&1),
    ring_mat2 (&2) (&1) (&2) (&0), ring_mat2 (&2) (&1) (&2) (&2),
    ring_mat2 (&2) (&2) (&0) (&1), ring_mat2 (&2) (&2) (&0) (&2),
    ring_mat2 (&2) (&2) (&1) (&0), ring_mat2 (&2) (&2) (&1) (&2),
    ring_mat2 (&2) (&2) (&2) (&0), ring_mat2 (&2) (&2) (&2) (&1)}`,
  REWRITE_TAC[EXTENSION; FORALL_RING_MAT2; GENERAL_LINEAR_GROUP; IN_ELIM_THM;
              RING_MATRIX_MAT2; IN_INSERT; NOT_IN_EMPTY; RING_MAT2_EQ] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  EQ_TAC THENL
   [REWRITE_TAC[LT_Z3_CARRIER_CASES; IMP_CONJ] THEN
    REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
    REWRITE_TAC[LT_Z3_UNIT_CASES; ring_sub; INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
    REWRITE_TAC[LT_Z3_UNIT_CASES; LT_Z3_CARRIER_CASES; ring_sub;
                INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV]);;
let GL2_F3_ZU_EXPLICIT = prove
 (`gl2_f3_zu =
   {ring_mat2 (&1) (&0) (&0) (&1), ring_mat2 (&1) (&1) (&0) (&1),
    ring_mat2 (&1) (&2) (&0) (&1), ring_mat2 (&2) (&0) (&0) (&2),
    ring_mat2 (&2) (&1) (&0) (&2), ring_mat2 (&2) (&2) (&0) (&2)}`,
  REWRITE_TAC[gl2_f3_zu; GL2_F3_CARRIER_EXPLICIT; EXTENSION; IN_ELIM_THM;
              IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `x:int^2^2` THEN EQ_TAC THENL
   [REWRITE_TAC[IMP_CONJ] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC);
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; RING_MAT2_EQ; INTEGER_MOD_RING] THEN
  CONV_TAC INT_REDUCE_CONV);;

let GL2_F3_SUBGROUP_TAC th =
  SIMP_TAC[th; FINITE_SUBGROUP_OF_SETWISE; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[NOT_INSERT_EMPTY; INSERT_SUBSET; EMPTY_SUBSET] THEN
  REWRITE_TAC[SUBSET; group_setmul; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT;
              NOT_IN_EMPTY] THEN
  REWRITE_TAC[GL2_F3_CARRIER_EXPLICIT] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; RING_MAT2_EQ] THEN
  CONV_TAC INT_REDUCE_CONV;;

let GL2_F3_C8_EXPLICIT = prove
 (`gl2_f3_c8 =
   {ring_mat2 (&1) (&0) (&0) (&1), ring_mat2 (&1) (&2) (&1) (&1),
    ring_mat2 (&0) (&1) (&2) (&0), ring_mat2 (&1) (&1) (&2) (&1),
    ring_mat2 (&2) (&0) (&0) (&2), ring_mat2 (&2) (&1) (&2) (&2),
    ring_mat2 (&0) (&2) (&1) (&0), ring_mat2 (&2) (&2) (&1) (&2)}`,
  REWRITE_TAC[gl2_f3_c8; GL2_F3_CARRIER_EXPLICIT; EXTENSION; IN_ELIM_THM;
              IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `x:int^2^2` THEN EQ_TAC THENL
   [REWRITE_TAC[IMP_CONJ] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC);
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; RING_MAT2_EQ; INTEGER_MOD_RING] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* A character of order 8 on C8 and one of order 6 on ZU.                    *)
(* ------------------------------------------------------------------------- *)

let GL2_F3_CHAR_TAC subth expth =
  REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; subth] THEN
  REWRITE_TAC[SUBGROUP_GENERATED; expth; GENERAL_LINEAR_GROUP] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT;
              NOT_IN_EMPTY] THEN
  CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* Sums over GL2(F3), inverses and the orders of ZU and C8.                  *)
(* ------------------------------------------------------------------------- *)

let GL2_F3_INSERT_CLAUSES_CONV clauses =
  let c0,c1 = CONJ_PAIR clauses in
  let mconv = REWRITE_CONV[IN_INSERT; NOT_IN_EMPTY; RING_MAT2_EQ;
                           INT_OF_NUM_EQ; ARITH_EQ] in
  let rec conv tm =
    try REWR_CONV c0 tm with Failure _ ->
    let th = PART_MATCH (lhs o rand) c1 tm in
    let fth = EQT_ELIM(REWRITE_CONV[FINITE_INSERT; FINITE_EMPTY]
                                   (lhand(concl th))) in
    let th1 = MP th fth in
    let c = rand(rator(rator(rand(concl th1)))) in
    let th2 = REWRITE_RULE[mconv c; COND_CLAUSES] th1 in
    CONV_RULE(RAND_CONV(RAND_CONV conv)) th2 in
  conv;;

let GL2_F3_INV_TABLE = prove
 (`group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&0) (&1) (&1) (&0)) =
    ring_mat2 (&0) (&1) (&1) (&0) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&0) (&1) (&1) (&1)) =
    ring_mat2 (&2) (&1) (&1) (&0) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&0) (&1) (&1) (&2)) =
    ring_mat2 (&1) (&1) (&1) (&0) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&0) (&1) (&2) (&0)) =
    ring_mat2 (&0) (&2) (&1) (&0) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&0) (&1) (&2) (&1)) =
    ring_mat2 (&1) (&2) (&1) (&0) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&0) (&1) (&2) (&2)) =
    ring_mat2 (&2) (&2) (&1) (&0) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&0) (&2) (&1) (&0)) =
    ring_mat2 (&0) (&1) (&2) (&0) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&0) (&2) (&1) (&1)) =
    ring_mat2 (&1) (&1) (&2) (&0) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&0) (&2) (&1) (&2)) =
    ring_mat2 (&2) (&1) (&2) (&0) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&0) (&2) (&2) (&0)) =
    ring_mat2 (&0) (&2) (&2) (&0) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&0) (&2) (&2) (&1)) =
    ring_mat2 (&2) (&2) (&2) (&0) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&0) (&2) (&2) (&2)) =
    ring_mat2 (&1) (&2) (&2) (&0) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&0) (&0) (&1)) =
    ring_mat2 (&1) (&0) (&0) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&0) (&0) (&2)) =
    ring_mat2 (&1) (&0) (&0) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&0) (&1) (&1)) =
    ring_mat2 (&1) (&0) (&2) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&0) (&1) (&2)) =
    ring_mat2 (&1) (&0) (&1) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&0) (&2) (&1)) =
    ring_mat2 (&1) (&0) (&1) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&0) (&2) (&2)) =
    ring_mat2 (&1) (&0) (&2) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&1) (&0) (&1)) =
    ring_mat2 (&1) (&2) (&0) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&1) (&0) (&2)) =
    ring_mat2 (&1) (&1) (&0) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&1) (&1) (&0)) =
    ring_mat2 (&0) (&1) (&1) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&1) (&1) (&2)) =
    ring_mat2 (&2) (&2) (&2) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&1) (&2) (&0)) =
    ring_mat2 (&0) (&2) (&1) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&1) (&2) (&1)) =
    ring_mat2 (&2) (&1) (&2) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&2) (&0) (&1)) =
    ring_mat2 (&1) (&1) (&0) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&2) (&0) (&2)) =
    ring_mat2 (&1) (&2) (&0) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&2) (&1) (&0)) =
    ring_mat2 (&0) (&1) (&2) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&2) (&1) (&1)) =
    ring_mat2 (&2) (&2) (&1) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&2) (&2) (&0)) =
    ring_mat2 (&0) (&2) (&2) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1) (&2) (&2) (&2)) =
    ring_mat2 (&2) (&1) (&1) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&0) (&0) (&1)) =
    ring_mat2 (&2) (&0) (&0) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&0) (&0) (&2)) =
    ring_mat2 (&2) (&0) (&0) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&0) (&1) (&1)) =
    ring_mat2 (&2) (&0) (&1) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&0) (&1) (&2)) =
    ring_mat2 (&2) (&0) (&2) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&0) (&2) (&1)) =
    ring_mat2 (&2) (&0) (&2) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&0) (&2) (&2)) =
    ring_mat2 (&2) (&0) (&1) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&1) (&0) (&1)) =
    ring_mat2 (&2) (&1) (&0) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&1) (&0) (&2)) =
    ring_mat2 (&2) (&2) (&0) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&1) (&1) (&0)) =
    ring_mat2 (&0) (&1) (&1) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&1) (&1) (&1)) =
    ring_mat2 (&1) (&2) (&2) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&1) (&2) (&0)) =
    ring_mat2 (&0) (&2) (&1) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&1) (&2) (&2)) =
    ring_mat2 (&1) (&1) (&2) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&2) (&0) (&1)) =
    ring_mat2 (&2) (&2) (&0) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&2) (&0) (&2)) =
    ring_mat2 (&2) (&1) (&0) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&2) (&1) (&0)) =
    ring_mat2 (&0) (&1) (&2) (&2) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&2) (&1) (&2)) =
    ring_mat2 (&1) (&2) (&1) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&2) (&2) (&0)) =
    ring_mat2 (&0) (&2) (&2) (&1) /\
   group_inv(general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&2) (&2) (&2) (&1)) =
    ring_mat2 (&1) (&1) (&1) (&2)`,
  REPEAT CONJ_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
    [`general_linear_group(integer_mod_ring 3):(int^2^2)group`;
     rand(lhs w); rhs w] GROUP_LINV_EQ)) THEN
  REWRITE_TAC[GL2_F3_CARRIER_EXPLICIT; IN_INSERT; NOT_IN_EMPTY; RING_MAT2_EQ;
              INT_OF_NUM_EQ; ARITH_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
  REWRITE_TAC[LT_GL2_F3_ID]);;

(* ------------------------------------------------------------------------- *)
(* Induced class functions on GL2(F3): reduction to the companion            *)
(* matrices of the classes and evaluation there.                             *)
(* ------------------------------------------------------------------------- *)

let GL2_F3_IND_CONV =
  let GL2_F3_VSUM = prove
   (`!f:int^2^2->complex.
       vsum (group_carrier(general_linear_group(integer_mod_ring 3))) f =
         f(ring_mat2 (&0) (&1) (&1) (&0)) +
         f(ring_mat2 (&0) (&1) (&1) (&1)) +
         f(ring_mat2 (&0) (&1) (&1) (&2)) +
         f(ring_mat2 (&0) (&1) (&2) (&0)) +
         f(ring_mat2 (&0) (&1) (&2) (&1)) +
         f(ring_mat2 (&0) (&1) (&2) (&2)) +
         f(ring_mat2 (&0) (&2) (&1) (&0)) +
         f(ring_mat2 (&0) (&2) (&1) (&1)) +
         f(ring_mat2 (&0) (&2) (&1) (&2)) +
         f(ring_mat2 (&0) (&2) (&2) (&0)) +
         f(ring_mat2 (&0) (&2) (&2) (&1)) +
         f(ring_mat2 (&0) (&2) (&2) (&2)) +
         f(ring_mat2 (&1) (&0) (&0) (&1)) +
         f(ring_mat2 (&1) (&0) (&0) (&2)) +
         f(ring_mat2 (&1) (&0) (&1) (&1)) +
         f(ring_mat2 (&1) (&0) (&1) (&2)) +
         f(ring_mat2 (&1) (&0) (&2) (&1)) +
         f(ring_mat2 (&1) (&0) (&2) (&2)) +
         f(ring_mat2 (&1) (&1) (&0) (&1)) +
         f(ring_mat2 (&1) (&1) (&0) (&2)) +
         f(ring_mat2 (&1) (&1) (&1) (&0)) +
         f(ring_mat2 (&1) (&1) (&1) (&2)) +
         f(ring_mat2 (&1) (&1) (&2) (&0)) +
         f(ring_mat2 (&1) (&1) (&2) (&1)) +
         f(ring_mat2 (&1) (&2) (&0) (&1)) +
         f(ring_mat2 (&1) (&2) (&0) (&2)) +
         f(ring_mat2 (&1) (&2) (&1) (&0)) +
         f(ring_mat2 (&1) (&2) (&1) (&1)) +
         f(ring_mat2 (&1) (&2) (&2) (&0)) +
         f(ring_mat2 (&1) (&2) (&2) (&2)) +
         f(ring_mat2 (&2) (&0) (&0) (&1)) +
         f(ring_mat2 (&2) (&0) (&0) (&2)) +
         f(ring_mat2 (&2) (&0) (&1) (&1)) +
         f(ring_mat2 (&2) (&0) (&1) (&2)) +
         f(ring_mat2 (&2) (&0) (&2) (&1)) +
         f(ring_mat2 (&2) (&0) (&2) (&2)) +
         f(ring_mat2 (&2) (&1) (&0) (&1)) +
         f(ring_mat2 (&2) (&1) (&0) (&2)) +
         f(ring_mat2 (&2) (&1) (&1) (&0)) +
         f(ring_mat2 (&2) (&1) (&1) (&1)) +
         f(ring_mat2 (&2) (&1) (&2) (&0)) +
         f(ring_mat2 (&2) (&1) (&2) (&2)) +
         f(ring_mat2 (&2) (&2) (&0) (&1)) +
         f(ring_mat2 (&2) (&2) (&0) (&2)) +
         f(ring_mat2 (&2) (&2) (&1) (&0)) +
         f(ring_mat2 (&2) (&2) (&1) (&2)) +
         f(ring_mat2 (&2) (&2) (&2) (&0)) +
         f(ring_mat2 (&2) (&2) (&2) (&1))`,
    GEN_TAC THEN REWRITE_TAC[GL2_F3_CARRIER_EXPLICIT] THEN
    CONV_TAC(LAND_CONV(GL2_F3_INSERT_CLAUSES_CONV VSUM_CLAUSES THENC
                        REWRITE_CONV[VECTOR_ADD_RID])) THEN REWRITE_TAC[]) in
  fun expth cardth ->
  REWRITE_CONV[induced_class_function; GL2_F3_VSUM; cardth] THENC
  REWRITE_CONV[group_conjugation; GL2_F3_INV_TABLE] THENC
  REWRITE_CONV[GENERAL_LINEAR_GROUP] THENC
  DEPTH_CONV LT_Z3_MAT2_MUL_CONV THENC
  REWRITE_CONV[expth; IN_INSERT; NOT_IN_EMPTY; RING_MAT2_EQ; INT_OF_NUM_EQ;
               ARITH_EQ; COMPLEX_ADD_LID; COMPLEX_ADD_RID];;

let GL2_F3_IND_CLASS_TAC =
  let INDUCED_CLASS_FUNCTION_CONJUGATION = prove
   (`!G H (c:A->complex) y g.
       y IN group_carrier G /\ g IN group_carrier G
       ==> induced_class_function G H c (group_conjugation G y g) =
           induced_class_function G H c g`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[induced_class_function] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`\x:A. if group_conjugation G (group_inv G x) g IN H
             then (c:A->complex)(group_conjugation G (group_inv G x) g)
             else Cx(&0)`;
      `\x:A. group_mul G (group_inv G y) x`;
      `group_carrier G:A->bool`] VSUM_BIJECTION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN X_GEN_TAC `z:A` THEN
      DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
       [EXISTS_TAC `group_mul G y z:A` THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_LID];
        ASM_MESON_TAC[GROUP_MUL_LCANCEL; GROUP_INV]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN
     `group_conjugation G (group_inv G x) (group_conjugation G y g):A =
      group_conjugation G (group_inv G (group_mul G (group_inv G y) x)) g`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_CONJUGATION; GROUP_INV; GROUP_INV_MUL;
                 GROUP_INV_INV; GROUP_MUL]) in
  fun y ->
  W(fun (asl,w) -> MP_TAC(ISPECL
   [`general_linear_group(integer_mod_ring 3):(int^2^2)group`;
    `H:int^2^2->bool`; `c:int^2^2->complex`; y; rand(lhs w)]
   INDUCED_CLASS_FUNCTION_CONJUGATION)) THEN
  REWRITE_TAC[GL2_F3_CARRIER_EXPLICIT; IN_INSERT; NOT_IN_EMPTY; RING_MAT2_EQ;
              INT_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[group_conjugation; GL2_F3_INV_TABLE] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
  DISCH_THEN(ACCEPT_TAC o SYM);;

let GL2_F3_IND_ANY_CONV =
  let GL2_F3_ZU_CARD = prove
   (`CARD gl2_f3_zu = 6`,
    REWRITE_TAC[GL2_F3_ZU_EXPLICIT] THEN
    CONV_TAC(LAND_CONV(GL2_F3_INSERT_CLAUSES_CONV CARD_CLAUSES)) THEN
    CONV_TAC NUM_REDUCE_CONV) in
  let GL2_F3_C8_CARD = prove
   (`CARD gl2_f3_c8 = 8`,
    REWRITE_TAC[GL2_F3_C8_EXPLICIT] THEN
    CONV_TAC(LAND_CONV(GL2_F3_INSERT_CLAUSES_CONV CARD_CLAUSES)) THEN
    CONV_TAC NUM_REDUCE_CONV) in
  fun tm ->
  let h = rand(rator(rator tm)) in
  if h = `gl2_f3_zu` then GL2_F3_IND_CONV GL2_F3_ZU_EXPLICIT GL2_F3_ZU_CARD tm
  else if h = `gl2_f3_c8` then
    GL2_F3_IND_CONV GL2_F3_C8_EXPLICIT GL2_F3_C8_CARD tm
  else failwith "GL2_F3_IND_ANY_CONV";;

(* ------------------------------------------------------------------------- *)
(* The trace of a lift of GL2(F3) to GL2(Z[sqrt(-2)]) is a difference of     *)
(* two induced characters.                                                   *)
(* ------------------------------------------------------------------------- *)

let GL2_F3_TRACE_LIFT_INDUCED_SUB_INDUCED =
  let GL2_F3_C8_CHAR =
    let GL2_F3_C8_SUBGROUP = prove
     (`gl2_f3_c8 subgroup_of general_linear_group(integer_mod_ring 3)`,
      GL2_F3_SUBGROUP_TAC GL2_F3_C8_EXPLICIT) in
   prove
   (`!z. z pow 4 = --Cx(&1)
         ==> group_homomorphism
              (subgroup_generated (general_linear_group(integer_mod_ring 3))
                 gl2_f3_c8,
               unit_group complex_ring)
              (\x. if x = ring_mat2 (&1) (&2) (&1) (&1) then z
                   else if x = ring_mat2 (&0) (&1) (&2) (&0) then z pow 2
                   else if x = ring_mat2 (&1) (&1) (&2) (&1) then z pow 3
                   else if x = ring_mat2 (&2) (&0) (&0) (&2) then z pow 4
                   else if x = ring_mat2 (&2) (&1) (&2) (&2) then z pow 5
                   else if x = ring_mat2 (&0) (&2) (&1) (&0) then z pow 6
                   else if x = ring_mat2 (&2) (&2) (&1) (&2) then z pow 7
                   else Cx(&1))`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    GL2_F3_CHAR_TAC GL2_F3_C8_SUBGROUP GL2_F3_C8_EXPLICIT THEN
    REPEAT CONJ_TAC THEN
    TRY(ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_NEG_EQ_0; CX_INJ;
                        REAL_OF_NUM_EQ; ARITH_EQ] THEN NO_TAC) THEN
    UNDISCH_TAC `z pow 4 = --Cx(&1)` THEN CONV_TAC COMPLEX_RING) in
  let GL2_F3_ZU_CHAR =
    let GL2_F3_ZU_SUBGROUP = prove
     (`gl2_f3_zu subgroup_of general_linear_group(integer_mod_ring 3)`,
      GL2_F3_SUBGROUP_TAC GL2_F3_ZU_EXPLICIT) in
   prove
   (`!w. w pow 2 + w + Cx(&1) = Cx(&0)
         ==> group_homomorphism
              (subgroup_generated (general_linear_group(integer_mod_ring 3))
                 gl2_f3_zu,
               unit_group complex_ring)
              (\x. if x = ring_mat2 (&1) (&1) (&0) (&1) then w
                   else if x = ring_mat2 (&1) (&2) (&0) (&1) then w pow 2
                   else if x = ring_mat2 (&2) (&0) (&0) (&2) then --Cx(&1)
                   else if x = ring_mat2 (&2) (&1) (&0) (&2) then --(w pow 2)
                   else if x = ring_mat2 (&2) (&2) (&0) (&2) then --w
                   else Cx(&1))`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(w = Cx(&0))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    GL2_F3_CHAR_TAC GL2_F3_ZU_SUBGROUP GL2_F3_ZU_EXPLICIT THEN
    REPEAT CONJ_TAC THEN
    TRY(ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_NEG_EQ_0; CX_INJ;
                        REAL_OF_NUM_EQ; ARITH_EQ] THEN NO_TAC) THEN
    UNDISCH_TAC `w pow 2 + w + Cx(&1) = Cx(&0)` THEN CONV_TAC COMPLEX_RING) in
  let GL2_F3_IOTA_VALUES = prove
   (`!iota:int#int->complex.
       ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota
       ==> iota(&0,&0) = Cx(&0) /\ iota(&1,&0) = Cx(&1) /\
           iota(&2,&0) = Cx(&2) /\ iota(--(&1),&0) = --Cx(&1) /\
           iota(--(&2),&0) = --Cx(&2) /\ iota(&0,--(&1)) = --iota(&0,&1)`,
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`(&1,&0):int#int`; `(&1,&0):int#int`] o
                MATCH_MP RING_HOMOMORPHISM_ADD) THEN
    FIRST_ASSUM(MP_TAC o SPEC `(&1,&0):int#int` o
                MATCH_MP RING_HOMOMORPHISM_NEG) THEN
    FIRST_ASSUM(MP_TAC o SPEC `(&2,&0):int#int` o
                MATCH_MP RING_HOMOMORPHISM_NEG) THEN
    FIRST_ASSUM(MP_TAC o SPEC `(&0,&1):int#int` o
                MATCH_MP RING_HOMOMORPHISM_NEG) THEN
    REWRITE_TAC[ZSQRTD_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    CONV_TAC INT_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING) in
  let GL2_F3_IOTA_SQRT = prove
   (`!iota:int#int->complex.
       ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota
       ==> iota(&0,&1) pow 2 = --Cx(&2)`,
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
                CONJUNCT2 o MATCH_MP GL2_F3_IOTA_VALUES) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`(&0,&1):int#int`; `(&0,&1):int#int`] o
                MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    REWRITE_TAC[ZSQRTD_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    CONV_TAC INT_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_POW_2] THEN ASM_MESON_TAC[]) in
  let GL2_F3_ZETA_EXISTS = prove
   (`!s. s pow 2 = --Cx(&2) ==> ?z. z pow 4 = --Cx(&1) /\ z + z pow 3 = --s`,
    GEN_TAC THEN DISCH_TAC THEN
    EXISTS_TAC `inv(Cx(sqrt(&2))) - s / Cx(&2)` THEN
    MP_TAC(SPEC `&2:real` SQRT_POW_2) THEN REWRITE_TAC[REAL_POS] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN REWRITE_TAC[CX_POW] THEN
    SPEC_TAC(`Cx(sqrt(&2))`,`r:complex`) THEN GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(r = Cx(&0))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
      CONV_TAC COMPLEX_RING;
      REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_FIELD]) in
  let GL2_F3_CUBE_ROOT_EXISTS = prove
   (`?w. w pow 2 + w + Cx(&1) = Cx(&0)`,
    EXISTS_TAC `(--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)` THEN
    MP_TAC(SPEC `&3:real` SQRT_POW_2) THEN REWRITE_TAC[REAL_POS] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN REWRITE_TAC[CX_POW] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD) in
  let GL2_F3_IND_DIFF =
    let GL2_F3_IND_CLASS = prove
     (`!(H:int^2^2->bool) (c:int^2^2->complex) g.
         g IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
         ~(g = ring_mat2 (&1) (&0) (&0) (&1)) /\
         ~(g = ring_mat2 (&2) (&0) (&0) (&2))
         ==> induced_class_function (general_linear_group(integer_mod_ring 3))
               H c g =
             induced_class_function (general_linear_group(integer_mod_ring 3))
               H c (ring_mat2 (&0) (&1)
                     (ring_neg (integer_mod_ring 3)
                       (ring_matrix_det (integer_mod_ring 3) g))
                     (ring_matrix_trace (integer_mod_ring 3) g))`,
      GEN_TAC THEN GEN_TAC THEN
      REWRITE_TAC[GL2_F3_CARRIER_EXPLICIT; IN_INSERT; NOT_IN_EMPTY] THEN
      GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      REWRITE_TAC[RING_MAT2_EQ; INT_OF_NUM_EQ; ARITH_EQ] THEN
      SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_TRACE_MAT2;
               LT_Z3_CARRIER_CASES] THEN
      REWRITE_TAC[ring_sub; INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV THEN
      REWRITE_TAC[] THENL
       [GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&1) (&0)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&1) (&1)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&1) (&2)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&2) (&0)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&2) (&1)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&2) (&2)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&1:int) (&1) (&1) (&2)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&1) (&1)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&1) (&2)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&2) (&1)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&2) (&2)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&1:int) (&0) (&1) (&1)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&1:int) (&0) (&1) (&1)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&1) (&0)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&1) (&2)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&2) (&0)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&2) (&1)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&1:int) (&0) (&1) (&2)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&1:int) (&0) (&1) (&2)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&1) (&0)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&1) (&1)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&2) (&0)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&2) (&2)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&1:int) (&1) (&2) (&1)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&1) (&1)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&1) (&2)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&2) (&1)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&2) (&2)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&1:int) (&0) (&2) (&1)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&1:int) (&0) (&2) (&1)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&1) (&0)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&1) (&1)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&2) (&0)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&2) (&2)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&1:int) (&0) (&2) (&2)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&1:int) (&0) (&2) (&2)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&1) (&0)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&1) (&2)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&2) (&0)`;
        GL2_F3_IND_CLASS_TAC `ring_mat2 (&0:int) (&1) (&2) (&1)`]) in
    let GL2_F3_IND_REP_VALUES = prove
     (`!w z s (theta:int^2^2->complex) (psi1:int^2^2->complex).
         w pow 2 + w + Cx(&1) = Cx(&0) /\ z pow 4 = --Cx(&1) /\
         z + z pow 3 = --s /\
         theta = (\x. if x = ring_mat2 (&1) (&2) (&1) (&1) then z
                      else if x = ring_mat2 (&0) (&1) (&2) (&0) then z pow 2
                      else if x = ring_mat2 (&1) (&1) (&2) (&1) then z pow 3
                      else if x = ring_mat2 (&2) (&0) (&0) (&2) then z pow 4
                      else if x = ring_mat2 (&2) (&1) (&2) (&2) then z pow 5
                      else if x = ring_mat2 (&0) (&2) (&1) (&0) then z pow 6
                      else if x = ring_mat2 (&2) (&2) (&1) (&2) then z pow 7
                      else Cx(&1)) /\
         psi1 = (\x. if x = ring_mat2 (&1) (&1) (&0) (&1) then w
                     else if x = ring_mat2 (&1) (&2) (&0) (&1) then w pow 2
                     else if x = ring_mat2 (&2) (&0) (&0) (&2) then --Cx(&1)
                     else if x = ring_mat2 (&2) (&1) (&0) (&2) then --(w pow 2)
                     else if x = ring_mat2 (&2) (&2) (&0) (&2) then --w
                     else Cx(&1))
         ==> !g. g IN {ring_mat2 (&1) (&0) (&0) (&1),
                       ring_mat2 (&2) (&0) (&0) (&2),
                       ring_mat2 (&0) (&1) (&1) (&0),
                       ring_mat2 (&0) (&1) (&1) (&1),
                       ring_mat2 (&0) (&1) (&1) (&2),
                       ring_mat2 (&0) (&1) (&2) (&0),
                       ring_mat2 (&0) (&1) (&2) (&1),
                       ring_mat2 (&0) (&1) (&2) (&2)}
                 ==> induced_class_function
                       (general_linear_group(integer_mod_ring 3)) gl2_f3_zu
                       psi1 g -
                     induced_class_function
                       (general_linear_group(integer_mod_ring 3)) gl2_f3_c8
                       theta g =
                     if g = ring_mat2 (&1) (&0) (&0) (&1) then Cx(&2)
                     else if g = ring_mat2 (&2) (&0) (&0) (&2) then --Cx(&2)
                     else if g = ring_mat2 (&0) (&1) (&1) (&1) then --s
                     else if g = ring_mat2 (&0) (&1) (&1) (&2) then s
                     else if g = ring_mat2 (&0) (&1) (&2) (&1) then Cx(&1)
                     else if g = ring_mat2 (&0) (&1) (&2) (&2) then --Cx(&1)
                     else Cx(&0)`,
      REPEAT GEN_TAC THEN
      REPLICATE_TAC 3 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
      REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
      CONV_TAC(ONCE_DEPTH_CONV GL2_F3_IND_ANY_CONV) THEN
      REWRITE_TAC[RING_MAT2_EQ; INT_OF_NUM_EQ; ARITH_EQ; CX_INV] THEN
      REPEAT CONJ_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC COMPLEX_FIELD) in
    let GL2_F3_DET_TRACE_CASES = prove
     (`!g:int^2^2.
         g IN group_carrier(general_linear_group(integer_mod_ring 3))
         ==> (ring_matrix_det (integer_mod_ring 3) g = &1 \/
              ring_matrix_det (integer_mod_ring 3) g = &2) /\
             (ring_matrix_trace (integer_mod_ring 3) g = &0 \/
              ring_matrix_trace (integer_mod_ring 3) g = &1 \/
              ring_matrix_trace (integer_mod_ring 3) g = &2)`,
      REWRITE_TAC[GL2_F3_CARRIER_EXPLICIT; IN_INSERT; NOT_IN_EMPTY] THEN
      GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_TRACE_MAT2;
               LT_Z3_CARRIER_CASES] THEN
      REWRITE_TAC[ring_sub; INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV) in
   prove
   (`!w z s (theta:int^2^2->complex) (psi1:int^2^2->complex).
       w pow 2 + w + Cx(&1) = Cx(&0) /\ z pow 4 = --Cx(&1) /\
       z + z pow 3 = --s /\
       theta = (\x. if x = ring_mat2 (&1) (&2) (&1) (&1) then z
                    else if x = ring_mat2 (&0) (&1) (&2) (&0) then z pow 2
                    else if x = ring_mat2 (&1) (&1) (&2) (&1) then z pow 3
                    else if x = ring_mat2 (&2) (&0) (&0) (&2) then z pow 4
                    else if x = ring_mat2 (&2) (&1) (&2) (&2) then z pow 5
                    else if x = ring_mat2 (&0) (&2) (&1) (&0) then z pow 6
                    else if x = ring_mat2 (&2) (&2) (&1) (&2) then z pow 7
                    else Cx(&1)) /\
       psi1 = (\x. if x = ring_mat2 (&1) (&1) (&0) (&1) then w
                   else if x = ring_mat2 (&1) (&2) (&0) (&1) then w pow 2
                   else if x = ring_mat2 (&2) (&0) (&0) (&2) then --Cx(&1)
                   else if x = ring_mat2 (&2) (&1) (&0) (&2) then --(w pow 2)
                   else if x = ring_mat2 (&2) (&2) (&0) (&2) then --w
                   else Cx(&1))
       ==> !g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
               ==> induced_class_function
                     (general_linear_group(integer_mod_ring 3)) gl2_f3_zu
                     psi1 g -
                   induced_class_function
                     (general_linear_group(integer_mod_ring 3)) gl2_f3_c8
                     theta g =
                   if g = ring_mat2 (&1) (&0) (&0) (&1) then Cx(&2)
                   else if g = ring_mat2 (&2) (&0) (&0) (&2) then --Cx(&2)
                   else if ring_matrix_trace (integer_mod_ring 3) g = &0
                   then Cx(&0)
                   else if ring_matrix_det (integer_mod_ring 3) g = &1
                   then (if ring_matrix_trace (integer_mod_ring 3) g = &1
                         then Cx(&1) else --Cx(&1))
                   else (if ring_matrix_trace (integer_mod_ring 3) g = &1
                         then --s else s)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP GL2_F3_IND_REP_VALUES) THEN DISCH_TAC THEN
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    ASM_CASES_TAC `g = ring_mat2 (&1:int) (&0) (&0) (&1)` THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN
      ASM_SIMP_TAC[IN_INSERT; NOT_IN_EMPTY; RING_MAT2_EQ; INT_OF_NUM_EQ;
                   ARITH_EQ];
      ALL_TAC] THEN
    ASM_CASES_TAC `g = ring_mat2 (&2:int) (&0) (&0) (&2)` THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN
      ASM_SIMP_TAC[IN_INSERT; NOT_IN_EMPTY; RING_MAT2_EQ; INT_OF_NUM_EQ;
                   ARITH_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`gl2_f3_zu`; `psi1:int^2^2->complex`; `g:int^2^2`]
           GL2_F3_IND_CLASS) THEN
    MP_TAC(ISPECL [`gl2_f3_c8`; `theta:int^2^2->complex`; `g:int^2^2`]
           GL2_F3_IND_CLASS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP GL2_F3_DET_TRACE_CASES) THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (DISJ_CASES_THEN SUBST1_TAC) (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
    REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV THEN
    ASM_SIMP_TAC[IN_INSERT; NOT_IN_EMPTY; RING_MAT2_EQ; INT_OF_NUM_EQ;
                 ARITH_EQ]) in
 prove
 (`!(iota:int#int->complex) (psi:int^2^2->(int#int)^2^2).
    ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
    group_homomorphism (general_linear_group(integer_mod_ring 3),
                        general_linear_group(zsqrtd_ring(--(&2)))) psi /\
    (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
         ==> ring_matrix_map lt_red (psi x) = x)
    ==> ?(theta:int^2^2->complex) (psi1:int^2^2->complex).
          group_homomorphism
           (subgroup_generated (general_linear_group(integer_mod_ring 3))
              gl2_f3_c8,
            unit_group complex_ring) theta /\
          group_homomorphism
           (subgroup_generated (general_linear_group(integer_mod_ring 3))
              gl2_f3_zu,
            unit_group complex_ring) psi1 /\
          ~(!x. x IN gl2_f3_c8 ==> theta x = Cx(&1)) /\
          ~(!x. x IN gl2_f3_zu ==> psi1 x = Cx(&1)) /\
          (!x. x IN gl2_f3_zu UNION gl2_f3_c8 /\
               group_mul (general_linear_group(integer_mod_ring 3)) x x =
               ring_matrix_1 (integer_mod_ring 3)
               ==> x = ring_matrix_1 (integer_mod_ring 3) \/
                   x = ring_mat2 (&2) (&0) (&0) (&2)) /\
          !g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
              ==> iota(ring_matrix_trace (zsqrtd_ring(--(&2))) (psi g)) =
                  induced_class_function
                   (general_linear_group(integer_mod_ring 3)) gl2_f3_zu
                   psi1 g -
                  induced_class_function
                   (general_linear_group(integer_mod_ring 3)) gl2_f3_c8
                   theta g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GL2_F3_IOTA_VALUES) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GL2_F3_IOTA_SQRT) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC o
             MATCH_MP GL2_F3_ZETA_EXISTS) THEN
  X_CHOOSE_TAC `w:complex` GL2_F3_CUBE_ROOT_EXISTS THEN
  MAP_EVERY EXISTS_TAC
   [`(\x:int^2^2. if x = ring_mat2 (&1) (&2) (&1) (&1) then z
                  else if x = ring_mat2 (&0) (&1) (&2) (&0) then z pow 2
                  else if x = ring_mat2 (&1) (&1) (&2) (&1) then z pow 3
                  else if x = ring_mat2 (&2) (&0) (&0) (&2) then z pow 4
                  else if x = ring_mat2 (&2) (&1) (&2) (&2) then z pow 5
                  else if x = ring_mat2 (&0) (&2) (&1) (&0) then z pow 6
                  else if x = ring_mat2 (&2) (&2) (&1) (&2) then z pow 7
                  else Cx(&1))`;
    `(\x:int^2^2. if x = ring_mat2 (&1) (&1) (&0) (&1) then w
                 else if x = ring_mat2 (&1) (&2) (&0) (&1) then w pow 2
                 else if x = ring_mat2 (&2) (&0) (&0) (&2) then --Cx(&1)
                 else if x = ring_mat2 (&2) (&1) (&0) (&2) then --(w pow 2)
                 else if x = ring_mat2 (&2) (&2) (&0) (&2) then --w
                 else Cx(&1))`] THEN
  MP_TAC(ISPECL [`w:complex`; `z:complex`;
                 `(iota:int#int->complex)(&0,&1)`;
                 `(\x:int^2^2. if x = ring_mat2 (&1) (&2) (&1) (&1) then z
                  else if x = ring_mat2 (&0) (&1) (&2) (&0) then z pow 2
                  else if x = ring_mat2 (&1) (&1) (&2) (&1) then z pow 3
                  else if x = ring_mat2 (&2) (&0) (&0) (&2) then z pow 4
                  else if x = ring_mat2 (&2) (&1) (&2) (&2) then z pow 5
                  else if x = ring_mat2 (&0) (&2) (&1) (&0) then z pow 6
                  else if x = ring_mat2 (&2) (&2) (&1) (&2) then z pow 7
                  else Cx(&1))`;
                 `(\x:int^2^2. if x = ring_mat2 (&1) (&1) (&0) (&1) then w
                 else if x = ring_mat2 (&1) (&2) (&0) (&1) then w pow 2
                 else if x = ring_mat2 (&2) (&0) (&0) (&2) then --Cx(&1)
                 else if x = ring_mat2 (&2) (&1) (&0) (&2) then --(w pow 2)
                 else if x = ring_mat2 (&2) (&2) (&0) (&2) then --w
                 else Cx(&1))`]
         GL2_F3_IND_DIFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GL2_F3_C8_CHAR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GL2_F3_ZU_CHAR THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    EXISTS_TAC `ring_mat2 (&1:int) (&2) (&1) (&1)` THEN
    REWRITE_TAC[GL2_F3_C8_EXPLICIT; IN_INSERT; RING_MAT2_EQ; INT_OF_NUM_EQ;
                ARITH_EQ] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `Cx(&1) pow 4 = --Cx(&1)` THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    EXISTS_TAC `ring_mat2 (&1:int) (&1) (&0) (&1)` THEN
    REWRITE_TAC[GL2_F3_ZU_EXPLICIT; IN_INSERT; RING_MAT2_EQ; INT_OF_NUM_EQ;
                ARITH_EQ] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `Cx(&1) pow 2 + Cx(&1) + Cx(&1) = Cx(&0)` THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[GL2_F3_ZU_EXPLICIT; GL2_F3_C8_EXPLICIT; IN_UNION; IN_INSERT;
                NOT_IN_EMPTY] THEN
    GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; LT_GL2_F3_ID] THEN
    CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
    REWRITE_TAC[RING_MAT2_EQ; INT_OF_NUM_EQ; ARITH_EQ];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `g:int^2^2`]
           LT_SECTION_TRACE_EXPLICIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[])]);;
