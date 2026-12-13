(* ========================================================================= *)
(* The groups SL2(Z/3) and GL2(Z/3).                                         *)
(*                                                                           *)
(* The 24 elements of SL2(Z/3) and its quaternion subgroup Q, the 8 elements *)
(* x with x^4 = 1 (SL2_MOD_3_ELEMENTS, SL2_MOD_3_QUATERNION_ELEMENTS,        *)
(* SL2_MOD_3_QUATERNION_HAS_SIZE, SL2_MOD_3_QUATERNION_SUBGROUP). A          *)
(* non-abelian subgroup of SL2(Z/3) contains Q, so it is Q or SL2(Z/3)       *)
(* (SL2_MOD_3_NONABELIAN_SUBGROUP_QUATERNION,                                *)
(* SL2_MOD_3_NONABELIAN_SUBGROUP).                                           *)
(* In GL2(Z/3) an element of determinant -1 and trace other than 0 has order *)
(* 8, and every coset x Q with det x = -1 contains one                       *)
(* (GL2_MOD_3_ELEMENT_ORDER_8, GL2_MOD_3_QUATERNION_COSET_ORDER_8). A        *)
(* subgroup of GL_n(Z/3) with an element of determinant other than 1 has     *)
(* twice as many elements as its intersection with SL_n(Z/3)                 *)
(* (CARD_SUBGROUP_GL_MOD_3_INTER_SL). Hence                                  *)
(*                                                                           *)
(*   GL2_MOD_3_EQ_INDEX_2_NONABELIAN: a subgroup h of GL2(Z/3) that contains *)
(*   an element of determinant other than 1 and has no abelian subgroup k    *)
(*   with CARD h = 2 * CARD k is GL2(Z/3).                                   *)
(*                                                                           *)
(* The proofs are by computation with explicit matrices                      *)
(* ring_mat2 (&a) (&b) (&c) (&d), a, b, c, d among 0, 1, 2:                  *)
(* RING_MAT2_MOD_3_CONV evaluates products, determinants and traces,         *)
(* GROUP_POW_NUMERAL_CONV writes group_pow G x n for a numeral n as an       *)
(* iterated product, and RING_MAT2_MOD_3_TAC decides goals built from such   *)
(* matrices. The statements do not depend on the numeral priorities in       *)
(* force.                                                                    *)
(* ========================================================================= *)

needs "Library/matrix_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* The ring Z/3 and explicit 2 x 2 matrices over it.                         *)
(* ------------------------------------------------------------------------- *)

let IN_INTEGER_MOD_RING_3_CARRIER = prove
 (`!a:int. a IN ring_carrier(integer_mod_ring 3) <=>
           a = &0 \/ a = &1 \/ a = &2`,
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER] THEN INT_ARITH_TAC);;

let RING_UNIT_INTEGER_MOD_RING_3 = prove
 (`!a:int. ring_unit (integer_mod_ring 3) a <=> a = &1 \/ a = &2`,
  GEN_TAC THEN REWRITE_TAC[ring_unit; IN_INTEGER_MOD_RING_3_CARRIER;
                           INTEGER_MOD_RING_CLAUSES] THEN
  EQ_TAC THENL
   [REWRITE_TAC[IMP_CONJ] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[INT_MUL_LZERO] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[];
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC INT_REDUCE_CONV THENL
     [EXISTS_TAC `&1:int`; EXISTS_TAC `&2:int`] THEN
    CONV_TAC INT_REDUCE_CONV]);;

let RING_MAT2_MOD_3_ARITH = prove
 (`!a b c d a' b' c' d':int.
        a IN ring_carrier(integer_mod_ring 3) /\
        b IN ring_carrier(integer_mod_ring 3) /\
        c IN ring_carrier(integer_mod_ring 3) /\
        d IN ring_carrier(integer_mod_ring 3) /\
        a' IN ring_carrier(integer_mod_ring 3) /\
        b' IN ring_carrier(integer_mod_ring 3) /\
        c' IN ring_carrier(integer_mod_ring 3) /\
        d' IN ring_carrier(integer_mod_ring 3)
        ==> ring_matrix_mul (integer_mod_ring 3)
              (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
            ring_mat2 ((a * a' + b * c') rem &3) ((a * b' + b * d') rem &3)
                      ((c * a' + d * c') rem &3) ((c * b' + d * d') rem &3) /\
            ring_matrix_det (integer_mod_ring 3) (ring_mat2 a b c d) =
            (a * d - b * c) rem &3 /\
            ring_matrix_trace (integer_mod_ring 3) (ring_mat2 a b c d) =
            (a + d) rem &3`,
  SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_DET_MAT2;
           RING_MATRIX_TRACE_MAT2] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; RING_MAT2_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REM_DOWN_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* RING_MAT2_MOD_3_CONV evaluates the product, the determinant or the trace  *)
(* of matrices ring_mat2 (&a) (&b) (&c) (&d) over Z/3 with a, b, c, d among  *)
(* 0, 1, 2. GROUP_POW_NUMERAL_CONV writes group_pow G x n, n a numeral, as   *)
(* an iterated product. RING_MAT2_MOD_3_TAC decides a goal built from such   *)
(* matrices by products and powers in GL2(Z/3) or SL2(Z/3), determinants,    *)
(* traces, equations and membership in finite sets.                          *)
(* ------------------------------------------------------------------------- *)

let RING_MAT2_MOD_3_CONV =
  let cths = CONJUNCTS(prove
   (`(&0:int) IN ring_carrier(integer_mod_ring 3) /\
     (&1:int) IN ring_carrier(integer_mod_ring 3) /\
     (&2:int) IN ring_carrier(integer_mod_ring 3)`,
    REWRITE_TAC[IN_INTEGER_MOD_RING_3_CARRIER] THEN
    CONV_TAC INT_REDUCE_CONV)) in
  let pth_mul = prove
   (`!a b c d a' b' c' d':int.
        a IN ring_carrier(integer_mod_ring 3) /\
        b IN ring_carrier(integer_mod_ring 3) /\
        c IN ring_carrier(integer_mod_ring 3) /\
        d IN ring_carrier(integer_mod_ring 3) /\
        a' IN ring_carrier(integer_mod_ring 3) /\
        b' IN ring_carrier(integer_mod_ring 3) /\
        c' IN ring_carrier(integer_mod_ring 3) /\
        d' IN ring_carrier(integer_mod_ring 3)
        ==> ring_matrix_mul (integer_mod_ring 3)
              (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
            ring_mat2 ((a * a' + b * c') rem &3) ((a * b' + b * d') rem &3)
                      ((c * a' + d * c') rem &3) ((c * b' + d * d') rem &3)`,
    SIMP_TAC[RING_MAT2_MOD_3_ARITH])
  and pth_det = prove
   (`!a b c d:int.
        a IN ring_carrier(integer_mod_ring 3) /\
        b IN ring_carrier(integer_mod_ring 3) /\
        c IN ring_carrier(integer_mod_ring 3) /\
        d IN ring_carrier(integer_mod_ring 3)
        ==> ring_matrix_det (integer_mod_ring 3) (ring_mat2 a b c d) =
            (a * d - b * c) rem &3`,
    SIMP_TAC[RING_MAT2_MOD_3_ARITH])
  and pth_tr = prove
   (`!a b c d:int.
        a IN ring_carrier(integer_mod_ring 3) /\
        b IN ring_carrier(integer_mod_ring 3) /\
        c IN ring_carrier(integer_mod_ring 3) /\
        d IN ring_carrier(integer_mod_ring 3)
        ==> ring_matrix_trace (integer_mod_ring 3) (ring_mat2 a b c d) =
            (a + d) rem &3`,
    SIMP_TAC[RING_MAT2_MOD_3_ARITH]) in
  let rule pth tm =
    let th = PART_MATCH (lhs o rand) pth tm in
    let hth = end_itlist CONJ
      (map (fun h -> find (fun c -> concl c = h) cths)
           (conjuncts(lhand(concl th)))) in
    CONV_RULE(RAND_CONV INT_REDUCE_CONV) (MP th hth) in
  fun tm ->
    match tm with
      Comb(Comb(Comb(Const("ring_matrix_mul",_),_),_),_) -> rule pth_mul tm
    | Comb(Comb(Const("ring_matrix_det",_),_),_) -> rule pth_det tm
    | Comb(Comb(Const("ring_matrix_trace",_),_),_) -> rule pth_tr tm
    | _ -> failwith "RING_MAT2_MOD_3_CONV";;

let GROUP_POW_NUMERAL_CONV =
  let th0,th1 = CONJ_PAIR group_pow in
  let rec conv tm =
    match tm with
      Comb(Comb(Comb(Const("group_pow",_),_),_),n) when is_numeral n ->
        if dest_small_numeral n = 0 then REWR_CONV th0 tm
        else (RAND_CONV num_CONV THENC REWR_CONV th1 THENC
              RAND_CONV conv) tm
    | _ -> failwith "GROUP_POW_NUMERAL_CONV" in
  conv;;

let RING_MAT2_MOD_3_TAC =
  CONV_TAC(ONCE_DEPTH_CONV GROUP_POW_NUMERAL_CONV) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP; GENERAL_LINEAR_GROUP;
              RING_MATRIX_1_MAT2; INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV RING_MAT2_MOD_3_CONV) THEN
  REWRITE_TAC[RING_MAT2_EQ; INTEGER_MOD_RING_CLAUSES;
              IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The 24 elements of SL2(Z/3), and the quaternion group: the 8 elements x   *)
(* of SL2(Z/3) with x^4 = 1, a subgroup.                                     *)
(* ------------------------------------------------------------------------- *)

let SL2_MOD_3_ELEMENTS = prove
 (`group_carrier(special_linear_group(integer_mod_ring 3):(int^2^2)group) =
   {ring_mat2 (&0) (&1) (&2) (&0), ring_mat2 (&0) (&1) (&2) (&1),
    ring_mat2 (&0) (&1) (&2) (&2), ring_mat2 (&0) (&2) (&1) (&0),
    ring_mat2 (&0) (&2) (&1) (&1), ring_mat2 (&0) (&2) (&1) (&2),
    ring_mat2 (&1) (&0) (&0) (&1), ring_mat2 (&1) (&0) (&1) (&1),
    ring_mat2 (&1) (&0) (&2) (&1), ring_mat2 (&1) (&1) (&0) (&1),
    ring_mat2 (&1) (&1) (&1) (&2), ring_mat2 (&1) (&1) (&2) (&0),
    ring_mat2 (&1) (&2) (&0) (&1), ring_mat2 (&1) (&2) (&1) (&0),
    ring_mat2 (&1) (&2) (&2) (&2), ring_mat2 (&2) (&0) (&0) (&2),
    ring_mat2 (&2) (&0) (&1) (&2), ring_mat2 (&2) (&0) (&2) (&2),
    ring_mat2 (&2) (&1) (&0) (&2), ring_mat2 (&2) (&1) (&1) (&1),
    ring_mat2 (&2) (&1) (&2) (&0), ring_mat2 (&2) (&2) (&0) (&2),
    ring_mat2 (&2) (&2) (&1) (&0), ring_mat2 (&2) (&2) (&2) (&1)}`,
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
    REWRITE_TAC[IN_INTEGER_MOD_RING_3_CARRIER; IMP_CONJ] THEN
    REPEAT GEN_TAC THEN
    REPLICATE_TAC 4 (DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; IN_INSERT; NOT_IN_EMPTY;
                RING_MAT2_EQ] THEN
    CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY;
                IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
    REWRITE_TAC[IN_INTEGER_MOD_RING_3_CARRIER; INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REDUCE_CONV]);;

let SL2_MOD_3_QUATERNION_ELEMENTS = prove
 (`{x:int^2^2 | x IN group_carrier(special_linear_group(integer_mod_ring 3)) /\
                group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                group_id (special_linear_group(integer_mod_ring 3))} =
   {ring_mat2 (&0) (&1) (&2) (&0), ring_mat2 (&0) (&2) (&1) (&0),
    ring_mat2 (&1) (&0) (&0) (&1), ring_mat2 (&1) (&1) (&1) (&2),
    ring_mat2 (&1) (&2) (&2) (&2), ring_mat2 (&2) (&0) (&0) (&2),
    ring_mat2 (&2) (&1) (&1) (&1), ring_mat2 (&2) (&2) (&2) (&1)}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  REWRITE_TAC[TAUT `(p <=> q) <=> (p ==> q) /\ (q ==> p)`] THEN
  REWRITE_TAC[FORALL_AND_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; SL2_MOD_3_ELEMENTS; FORALL_IN_INSERT;
                NOT_IN_EMPTY];
    REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; SL2_MOD_3_ELEMENTS]] THEN
  RING_MAT2_MOD_3_TAC);;

let SL2_MOD_3_QUATERNION_HAS_SIZE = prove
 (`{x:int^2^2 | x IN group_carrier(special_linear_group(integer_mod_ring 3)) /\
                group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                group_id (special_linear_group(integer_mod_ring 3))}
   HAS_SIZE 8`,
  REWRITE_TAC[SL2_MOD_3_QUATERNION_ELEMENTS] THEN
  MP_TAC(ISPEC
   `[ring_mat2 (&0) (&1) (&2) (&0):int^2^2; ring_mat2 (&0) (&2) (&1) (&0);
     ring_mat2 (&1) (&0) (&0) (&1); ring_mat2 (&1) (&1) (&1) (&2);
     ring_mat2 (&1) (&2) (&2) (&2); ring_mat2 (&2) (&0) (&0) (&2);
     ring_mat2 (&2) (&1) (&1) (&1); ring_mat2 (&2) (&2) (&2) (&1)]`
   HAS_SIZE_SET_OF_LIST) THEN
  REWRITE_TAC[set_of_list; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[PAIRWISE; ALL; RING_MAT2_EQ] THEN
  CONV_TAC INT_REDUCE_CONV);;

let SL2_MOD_3_QUATERNION_SUBGROUP = prove
 (`{x:int^2^2 | x IN group_carrier(special_linear_group(integer_mod_ring 3)) /\
                group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                group_id (special_linear_group(integer_mod_ring 3))}
   subgroup_of special_linear_group(integer_mod_ring 3)`,
  REWRITE_TAC[subgroup_of] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[IN_ELIM_THM; GROUP_ID; GROUP_POW_ID];
    REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[GROUP_INV; GSYM GROUP_INV_POW; GROUP_INV_ID];
    REWRITE_TAC[SL2_MOD_3_QUATERNION_ELEMENTS] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT;
                NOT_IN_EMPTY] THEN
    RING_MAT2_MOD_3_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Three facts about elements, by computation. Of two elements x, y of       *)
(* SL2(Z/3) that do not commute, one of x, y, x y, x y y has trace 0; an     *)
(* element a of trace 0 lies in the quaternion group, and for z outside the  *)
(* quaternion group z a z z lies in it and does not commute with a; and two  *)
(* elements a, b of the quaternion group that do not commute generate it.    *)
(* ------------------------------------------------------------------------- *)

let SL2_MOD_3_NONCOMMUTING_TRACE_0 = prove
 (`!x y:int^2^2.
        x IN group_carrier(special_linear_group(integer_mod_ring 3)) /\
        y IN group_carrier(special_linear_group(integer_mod_ring 3)) /\
        ~(ring_matrix_mul (integer_mod_ring 3) x y =
          ring_matrix_mul (integer_mod_ring 3) y x)
        ==> ring_matrix_trace (integer_mod_ring 3) x = &0 \/
            ring_matrix_trace (integer_mod_ring 3) y = &0 \/
            ring_matrix_trace (integer_mod_ring 3)
              (ring_matrix_mul (integer_mod_ring 3) x y) = &0 \/
            ring_matrix_trace (integer_mod_ring 3)
              (ring_matrix_mul (integer_mod_ring 3) x
                 (ring_matrix_mul (integer_mod_ring 3) y y)) = &0`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; SL2_MOD_3_ELEMENTS;
              FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  RING_MAT2_MOD_3_TAC);;

let SL2_MOD_3_TRACE_0_CONJUGATE = prove
 (`!a z:int^2^2.
        a IN group_carrier(special_linear_group(integer_mod_ring 3)) /\
        ring_matrix_trace (integer_mod_ring 3) a = &0 /\
        z IN group_carrier(special_linear_group(integer_mod_ring 3)) /\
        ~(z IN {x | x IN group_carrier
                          (special_linear_group(integer_mod_ring 3)) /\
                    group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                    group_id (special_linear_group(integer_mod_ring 3))})
        ==> a IN {x | x IN group_carrier
                          (special_linear_group(integer_mod_ring 3)) /\
                    group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                    group_id (special_linear_group(integer_mod_ring 3))} /\
            ring_matrix_mul (integer_mod_ring 3) z
             (ring_matrix_mul (integer_mod_ring 3) a
               (ring_matrix_mul (integer_mod_ring 3) z z)) IN
            {x | x IN group_carrier
                          (special_linear_group(integer_mod_ring 3)) /\
                 group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                 group_id (special_linear_group(integer_mod_ring 3))} /\
            ~(ring_matrix_mul (integer_mod_ring 3) a
               (ring_matrix_mul (integer_mod_ring 3) z
                 (ring_matrix_mul (integer_mod_ring 3) a
                   (ring_matrix_mul (integer_mod_ring 3) z z))) =
              ring_matrix_mul (integer_mod_ring 3)
               (ring_matrix_mul (integer_mod_ring 3) z
                 (ring_matrix_mul (integer_mod_ring 3) a
                   (ring_matrix_mul (integer_mod_ring 3) z z))) a)`,
  REWRITE_TAC[SL2_MOD_3_QUATERNION_ELEMENTS] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV)
   [SL2_MOD_3_ELEMENTS] THEN
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC(DEPTH_CONV RING_MAT2_MOD_3_CONV) THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[] THEN
  REWRITE_TAC[SL2_MOD_3_ELEMENTS; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  RING_MAT2_MOD_3_TAC);;

let SL2_MOD_3_QUATERNION_GENERATORS = prove
 (`!a b:int^2^2.
        a IN {x | x IN group_carrier
                          (special_linear_group(integer_mod_ring 3)) /\
                  group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                  group_id (special_linear_group(integer_mod_ring 3))} /\
        b IN {x | x IN group_carrier
                          (special_linear_group(integer_mod_ring 3)) /\
                  group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                  group_id (special_linear_group(integer_mod_ring 3))} /\
        ~(ring_matrix_mul (integer_mod_ring 3) a b =
          ring_matrix_mul (integer_mod_ring 3) b a)
        ==> {x | x IN group_carrier
                          (special_linear_group(integer_mod_ring 3)) /\
                 group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                 group_id (special_linear_group(integer_mod_ring 3))} SUBSET
            {a,
             ring_matrix_mul (integer_mod_ring 3) a a,
             ring_matrix_mul (integer_mod_ring 3) a
              (ring_matrix_mul (integer_mod_ring 3) a a),
             ring_matrix_mul (integer_mod_ring 3) a
              (ring_matrix_mul (integer_mod_ring 3) a
                (ring_matrix_mul (integer_mod_ring 3) a a)),
             b,
             ring_matrix_mul (integer_mod_ring 3) a b,
             ring_matrix_mul (integer_mod_ring 3) a
              (ring_matrix_mul (integer_mod_ring 3) a b),
             ring_matrix_mul (integer_mod_ring 3) a
              (ring_matrix_mul (integer_mod_ring 3) a
                (ring_matrix_mul (integer_mod_ring 3) a b))}`,
  REWRITE_TAC[SL2_MOD_3_QUATERNION_ELEMENTS] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT;
              NOT_IN_EMPTY] THEN
  CONV_TAC(DEPTH_CONV RING_MAT2_MOD_3_CONV) THEN
  REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
  RING_MAT2_MOD_3_TAC);;

(* ------------------------------------------------------------------------- *)
(* A non-abelian subgroup of SL2(Z/3) contains the quaternion group, and so  *)
(* it is the quaternion group or SL2(Z/3) (Lagrange: its order is a multiple *)
(* of 8 that divides 24).                                                    *)
(* ------------------------------------------------------------------------- *)

let SL2_MOD_3_NONABELIAN_SUBGROUP_QUATERNION = prove
 (`!k:(int^2^2)->bool.
        k subgroup_of special_linear_group(integer_mod_ring 3) /\
        ~abelian_group
          (subgroup_generated (special_linear_group(integer_mod_ring 3)) k)
        ==> {x | x IN group_carrier
                        (special_linear_group(integer_mod_ring 3)) /\
                 group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                 group_id (special_linear_group(integer_mod_ring 3))}
            SUBSET k`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[abelian_group; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 SPECIAL_LINEAR_GROUP))] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2`; `y:int^2^2`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!u v:int^2^2.
        u IN k /\ v IN k ==> ring_matrix_mul (integer_mod_ring 3) u v IN k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`special_linear_group(integer_mod_ring 3):(int^2^2)group`;
      `k:(int^2^2)->bool`; `u:int^2^2`; `v:int^2^2`] IN_SUBGROUP_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 SPECIAL_LINEAR_GROUP))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:int^2^2.
        a IN k /\ b IN k /\
        a IN {x | x IN group_carrier
                        (special_linear_group(integer_mod_ring 3)) /\
                  group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                  group_id (special_linear_group(integer_mod_ring 3))} /\
        b IN {x | x IN group_carrier
                        (special_linear_group(integer_mod_ring 3)) /\
                  group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                  group_id (special_linear_group(integer_mod_ring 3))} /\
        ~(ring_matrix_mul (integer_mod_ring 3) a b =
          ring_matrix_mul (integer_mod_ring 3) b a)
        ==> {x | x IN group_carrier
                        (special_linear_group(integer_mod_ring 3)) /\
                 group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                 group_id (special_linear_group(integer_mod_ring 3))}
            SUBSET k`
  (LABEL_TAC "gen") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`a:int^2^2`; `b:int^2^2`]
      SL2_MOD_3_QUATERNION_GENERATORS) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
     `t SUBSET k ==> s SUBSET t ==> s SUBSET (k:(int^2^2)->bool)`) THEN
    REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `(x:int^2^2) IN
    {x | x IN group_carrier(special_linear_group(integer_mod_ring 3)) /\
         group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
         group_id (special_linear_group(integer_mod_ring 3))} /\
    (y:int^2^2) IN
    {x | x IN group_carrier(special_linear_group(integer_mod_ring 3)) /\
         group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
         group_id (special_linear_group(integer_mod_ring 3))}`
  THENL
   [REMOVE_THEN "gen" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:int^2^2`; `y:int^2^2`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z:int^2^2.
        z IN k /\
        ~(z IN {x | x IN group_carrier
                          (special_linear_group(integer_mod_ring 3)) /\
                    group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                    group_id (special_linear_group(integer_mod_ring 3))})`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?a:int^2^2.
        a IN k /\ ring_matrix_trace (integer_mod_ring 3) a = &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:int^2^2`; `y:int^2^2`]
      SL2_MOD_3_NONCOMMUTING_TRACE_0) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    STRIP_TAC THENL
     [EXISTS_TAC `x:int^2^2`;
      EXISTS_TAC `y:int^2^2`;
      EXISTS_TAC `ring_matrix_mul (integer_mod_ring 3)
                   (x:int^2^2) (y:int^2^2)`;
      EXISTS_TAC `ring_matrix_mul (integer_mod_ring 3) (x:int^2^2)
                   (ring_matrix_mul (integer_mod_ring 3)
                     (y:int^2^2) (y:int^2^2))`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:int^2^2`; `z:int^2^2`]
    SL2_MOD_3_TRACE_0_CONJUGATE) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; STRIP_TAC] THEN
  REMOVE_THEN "gen" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`a:int^2^2`;
    `ring_matrix_mul (integer_mod_ring 3) (z:int^2^2)
      (ring_matrix_mul (integer_mod_ring 3) (a:int^2^2)
        (ring_matrix_mul (integer_mod_ring 3) (z:int^2^2) (z:int^2^2)))`] THEN
  ASM_SIMP_TAC[]);;

let SL2_MOD_3_NONABELIAN_SUBGROUP = prove
 (`!k:(int^2^2)->bool.
        k subgroup_of special_linear_group(integer_mod_ring 3) /\
        ~abelian_group
          (subgroup_generated (special_linear_group(integer_mod_ring 3)) k)
        ==> k = {x | x IN group_carrier
                            (special_linear_group(integer_mod_ring 3)) /\
                     group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                     group_id (special_linear_group(integer_mod_ring 3))} \/
            k = group_carrier(special_linear_group(integer_mod_ring 3))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:(int^2^2)->bool`
    SL2_MOD_3_NONABELIAN_SUBGROUP_QUATERNION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(CONJUNCT1(CONJUNCT2 HAS_SIZE_LINEAR_GROUPS_2_MOD_3)) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC SL2_MOD_3_QUATERNION_HAS_SIZE THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(k:(int^2^2)->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`special_linear_group(integer_mod_ring 3):(int^2^2)group`;
    `k:(int^2^2)->bool`] LAGRANGE_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group(integer_mod_ring 3))
                        (k:(int^2^2)->bool)`;
    `{x:int^2^2 | x IN group_carrier
                        (special_linear_group(integer_mod_ring 3)) /\
                  group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                  group_id (special_linear_group(integer_mod_ring 3))}`]
   LAGRANGE_THEOREM) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[SL2_MOD_3_QUATERNION_SUBGROUP];
    DISCH_TAC] THEN
  SUBGOAL_THEN `CARD(k:(int^2^2)->bool) = 8 \/ CARD k = 24`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `8 divides CARD(k:(int^2^2)->bool)` THEN
    UNDISCH_TAC `CARD(k:(int^2^2)->bool) divides 24` THEN
    SPEC_TAC(`CARD(k:(int^2^2)->bool)`,`n:num`) THEN GEN_TAC THEN
    ASM_CASES_TAC `n < 25` THENL
     [POP_ASSUM MP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
      CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[DIVIDES_MOD] THEN
      CONV_TAC NUM_REDUCE_CONV;
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC];
    DISJ1_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_REWRITE_TAC[];
    DISJ2_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Elements of determinant -1 of GL2(Z/3): those of trace <> 0 have order 8, *)
(* and every coset x Q of the quaternion group Q with det x = -1 contains    *)
(* one of them.                                                              *)
(* ------------------------------------------------------------------------- *)

let GL2_MOD_3_ELEMENT_ORDER_8 = prove
 (`!x:int^2^2.
        x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ring_matrix_det (integer_mod_ring 3) x = &2 /\
        ~(ring_matrix_trace (integer_mod_ring 3) x = &0)
        ==> group_element_order (general_linear_group(integer_mod_ring 3)) x =
            8`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow (general_linear_group(integer_mod_ring 3)) (x:int^2^2) 8 =
    group_id (general_linear_group(integer_mod_ring 3)) /\
    ~(group_pow (general_linear_group(integer_mod_ring 3)) (x:int^2^2) 4 =
      group_id (general_linear_group(integer_mod_ring 3)))`
  MP_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN SPEC_TAC(`x:int^2^2`,`x:int^2^2`) THEN
    REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    REWRITE_TAC[IN_INTEGER_MOD_RING_3_CARRIER; IMP_CONJ] THEN
    REPEAT GEN_TAC THEN
    REPLICATE_TAC 4 (DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
    REWRITE_TAC[RING_UNIT_INTEGER_MOD_RING_3] THEN
    RING_MAT2_MOD_3_TAC;
    ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
    SPEC_TAC(`group_element_order (general_linear_group(integer_mod_ring 3))
                                  (x:int^2^2)`,`n:num`) THEN
    GEN_TAC THEN ASM_CASES_TAC `n < 9` THENL
     [POP_ASSUM MP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
      CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[DIVIDES_MOD] THEN
      CONV_TAC NUM_REDUCE_CONV;
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE o CONJUNCT1) THEN
      ASM_ARITH_TAC]]);;

let GL2_MOD_3_QUATERNION_COSET_ORDER_8 = prove
 (`!x:int^2^2.
        x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ring_matrix_det (integer_mod_ring 3) x = &2
        ==> ?q. q IN
                {x | x IN group_carrier
                            (special_linear_group(integer_mod_ring 3)) /\
                     group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                     group_id (special_linear_group(integer_mod_ring 3))} /\
                group_element_order (general_linear_group(integer_mod_ring 3))
                  (ring_matrix_mul (integer_mod_ring 3) x q) = 8`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?q:int^2^2.
        q IN {x | x IN group_carrier
                        (special_linear_group(integer_mod_ring 3)) /\
                  group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                  group_id (special_linear_group(integer_mod_ring 3))} /\
        ~(ring_matrix_trace (integer_mod_ring 3)
            (ring_matrix_mul (integer_mod_ring 3) (x:int^2^2) q) = &0)`
  MP_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN SPEC_TAC(`x:int^2^2`,`x:int^2^2`) THEN
    REWRITE_TAC[SL2_MOD_3_QUATERNION_ELEMENTS; EXISTS_IN_INSERT;
                NOT_IN_EMPTY] THEN
    REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    REWRITE_TAC[IN_INTEGER_MOD_RING_3_CARRIER; IMP_CONJ] THEN
    REPEAT GEN_TAC THEN
    REPLICATE_TAC 4 (DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
    REWRITE_TAC[RING_UNIT_INTEGER_MOD_RING_3] THEN
    RING_MAT2_MOD_3_TAC;
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:int^2^2` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GL2_MOD_3_ELEMENT_ORDER_8 THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(q:int^2^2) IN
      group_carrier(special_linear_group(integer_mod_ring 3))` THEN
    UNDISCH_TAC
     `(x:int^2^2) IN
      group_carrier(general_linear_group(integer_mod_ring 3))` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; SPECIAL_LINEAR_GROUP;
                IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_DET_MUL] THEN
    REWRITE_TAC[RING_UNIT_INTEGER_MOD_RING_3;
                INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* A subgroup h of GL_n(Z/3) with an element of determinant <> 1 has twice   *)
(* as many elements as its intersection with SL_n(Z/3) (the kernel and the   *)
(* image {1,2} of the determinant on h).                                     *)
(* ------------------------------------------------------------------------- *)

let CARD_SUBGROUP_GL_MOD_3_INTER_SL = prove
 (`!h:(int^N^N)->bool.
        h subgroup_of general_linear_group(integer_mod_ring 3) /\
        (?x. x IN h /\ ~(ring_matrix_det (integer_mod_ring 3) x = &1))
        ==> CARD h =
            2 * CARD(h INTER
                     group_carrier(special_linear_group(integer_mod_ring 3)))`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:int^N^N` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `FINITE(h:(int^N^N)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(general_linear_group(integer_mod_ring 3):
                              (int^N^N)group)` THEN
    ASM_SIMP_TAC[FINITE_GENERAL_LINEAR_GROUP; FINITE_INTEGER_MOD_RING;
                 ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(integer_mod_ring 3):(int^N^N)group`;
    `unit_group(integer_mod_ring 3)`;
    `ring_matrix_det(integer_mod_ring 3):int^N^N->int`;
    `h:(int^N^N)->bool`] CARD_IMAGE_SUBGROUP_KERNEL) THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_RING_MATRIX_DET;
                  GROUP_KERNEL_RING_MATRIX_DET] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_det(integer_mod_ring 3)) (h:(int^N^N)->bool) =
    {&1,&2}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:int^N^N` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(y:int^N^N) IN
        group_carrier(general_linear_group(integer_mod_ring 3))`
      MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP; RING_UNIT_INTEGER_MOD_RING_3];
      EXISTS_TAC `group_id(general_linear_group(integer_mod_ring 3)):
                  int^N^N` THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_DET_1;
                  INTEGER_MOD_RING_CLAUSES] THEN
      CONV_TAC INT_REDUCE_CONV;
      EXISTS_TAC `x:int^N^N` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(x:int^N^N) IN
        group_carrier(general_linear_group(integer_mod_ring 3))`
      MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP;
                      RING_UNIT_INTEGER_MOD_RING_3] THEN
      MESON_TAC[]];
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY] THEN
    CONV_TAC INT_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The theorem: a subgroup h of GL2(Z/3) that contains an element of         *)
(* determinant -1 and all of whose subgroups of index 2 are non-abelian is   *)
(* GL2(Z/3). For k0 = h INTER SL2(Z/3) has index 2 in h, so it is the        *)
(* quaternion group Q or SL2(Z/3). If k0 = Q then h has 16 elements, and for *)
(* x in h of determinant -1 some x q with q in Q has order 8, so that h has  *)
(* a cyclic subgroup of index 2. Hence k0 = SL2(Z/3) and h has 48 elements.  *)
(* ------------------------------------------------------------------------- *)

let GL2_MOD_3_EQ_INDEX_2_NONABELIAN = prove
 (`!h:(int^2^2)->bool.
        h subgroup_of general_linear_group(integer_mod_ring 3) /\
        (?x. x IN h /\ ~(ring_matrix_det (integer_mod_ring 3) x = &1)) /\
        (!k. k subgroup_of
               subgroup_generated
                 (general_linear_group(integer_mod_ring 3)) h /\
             CARD h = 2 * CARD k
             ==> ~abelian_group
                   (subgroup_generated
                     (general_linear_group(integer_mod_ring 3)) k))
        ==> h = group_carrier(general_linear_group(integer_mod_ring 3))`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "idx"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(ISPEC `h:(int^2^2)->bool` CARD_SUBGROUP_GL_MOD_3_INTER_SL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `k0 = h INTER
         group_carrier(special_linear_group(integer_mod_ring 3):
                       (int^2^2)group)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(k0:(int^2^2)->bool) subgroup_of
    general_linear_group(integer_mod_ring 3)`
  ASSUME_TAC THENL
   [EXPAND_TAC "k0" THEN MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NORMAL_SUBGROUP_IMP_SUBGROUP THEN
    REWRITE_TAC[SPECIAL_LINEAR_NORMAL_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(k0:(int^2^2)->bool) subgroup_of
    special_linear_group(integer_mod_ring 3)`
  ASSUME_TAC THENL
   [REWRITE_TAC[special_linear_group] THEN
    MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "k0" THEN REWRITE_TAC[SPECIAL_LINEAR_GROUP; INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(k0:(int^2^2)->bool) SUBSET h` ASSUME_TAC THENL
   [EXPAND_TAC "k0" THEN REWRITE_TAC[INTER_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~abelian_group
      (subgroup_generated (special_linear_group(integer_mod_ring 3))
                          (k0:(int^2^2)->bool))`
  ASSUME_TAC THENL
   [USE_THEN "idx" (MP_TAC o SPEC `k0:(int^2^2)->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[abelian_group; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
      REWRITE_TAC[SPECIAL_LINEAR_GROUP; GENERAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1 HAS_SIZE_LINEAR_GROUPS_2_MOD_3) THEN
  MP_TAC(CONJUNCT1(CONJUNCT2 HAS_SIZE_LINEAR_GROUPS_2_MOD_3)) THEN
  REWRITE_TAC[HAS_SIZE] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k0:(int^2^2)->bool` SL2_MOD_3_NONABELIAN_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV] THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  SUBGOAL_THEN
   `(x:int^2^2) IN group_carrier(general_linear_group(integer_mod_ring 3))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `x:int^2^2` GL2_MOD_3_QUATERNION_COSET_ORDER_8) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(x:int^2^2) IN
      group_carrier(general_linear_group(integer_mod_ring 3))` THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP;
                    RING_UNIT_INTEGER_MOD_RING_3] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:int^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `c = ring_matrix_mul (integer_mod_ring 3) (x:int^2^2) (q:int^2^2)` THEN
  SUBGOAL_THEN `(c:int^2^2) IN h` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    MP_TAC(ISPECL
     [`general_linear_group(integer_mod_ring 3):(int^2^2)group`;
      `h:(int^2^2)->bool`; `x:int^2^2`; `q:int^2^2`] IN_SUBGROUP_MUL) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:int^2^2) IN group_carrier(general_linear_group(integer_mod_ring 3))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  USE_THEN "idx" (MP_TAC o SPEC
   `group_carrier(subgroup_generated
      (general_linear_group(integer_mod_ring 3)) {c:int^2^2})`) THEN
  REWRITE_TAC[SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED; NOT_IMP] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET];
    MP_TAC(ISPECL
     [`general_linear_group(integer_mod_ring 3):(int^2^2)group`;
      `c:int^2^2`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_SIMP_TAC[FINITE_SUBGROUP_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC SL2_MOD_3_QUATERNION_HAS_SIZE THEN
    SIMP_TAC[HAS_SIZE] THEN DISCH_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC CYCLIC_IMP_ABELIAN_GROUP THEN
    REWRITE_TAC[CYCLIC_GROUP_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* Supplements: the structure of the quaternion group Q, by computation. An  *)
(* element of Q other than 1 and -1 has square -1 and trace 0; of two        *)
(* elements a, x of Q, either x is a power of a or x a = a^3 x (x conjugates *)
(* a to its inverse); and if a is not 1 or -1, the product of two elements   *)
(* of Q that are not powers of a is a power of a.                            *)
(* ------------------------------------------------------------------------- *)

let SL2_MOD_3_QUATERNION_NONCENTRAL = prove
 (`!x:int^2^2.
        x IN {x | x IN group_carrier
                         (special_linear_group(integer_mod_ring 3)) /\
                  group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                  group_id (special_linear_group(integer_mod_ring 3))} /\
        ~(x = ring_mat2 (&1) (&0) (&0) (&1)) /\
        ~(x = ring_mat2 (&2) (&0) (&0) (&2))
        ==> ring_matrix_mul (integer_mod_ring 3) x x =
            ring_mat2 (&2) (&0) (&0) (&2) /\
            ring_matrix_trace (integer_mod_ring 3) x = &0`,
  REWRITE_TAC[SL2_MOD_3_QUATERNION_ELEMENTS] THEN
  REWRITE_TAC[IMP_CONJ; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  RING_MAT2_MOD_3_TAC);;

let SL2_MOD_3_QUATERNION_COMMUTE_OR_INVERT = prove
 (`!a x:int^2^2.
        a IN {x | x IN group_carrier
                         (special_linear_group(integer_mod_ring 3)) /\
                  group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                  group_id (special_linear_group(integer_mod_ring 3))} /\
        x IN {x | x IN group_carrier
                         (special_linear_group(integer_mod_ring 3)) /\
                  group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                  group_id (special_linear_group(integer_mod_ring 3))}
        ==> x IN {ring_mat2 (&1) (&0) (&0) (&1),
                  a,
                  ring_matrix_mul (integer_mod_ring 3) a a,
                  ring_matrix_mul (integer_mod_ring 3) a
                   (ring_matrix_mul (integer_mod_ring 3) a a)} \/
            ring_matrix_mul (integer_mod_ring 3) x a =
            ring_matrix_mul (integer_mod_ring 3)
             (ring_matrix_mul (integer_mod_ring 3) a
               (ring_matrix_mul (integer_mod_ring 3) a a)) x`,
  REWRITE_TAC[SL2_MOD_3_QUATERNION_ELEMENTS] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT;
              NOT_IN_EMPTY] THEN
  RING_MAT2_MOD_3_TAC);;

let SL2_MOD_3_QUATERNION_OUTSIDE_CYCLIC_MUL = prove
 (`!a x y:int^2^2.
        a IN {x | x IN group_carrier
                         (special_linear_group(integer_mod_ring 3)) /\
                  group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                  group_id (special_linear_group(integer_mod_ring 3))} /\
        x IN {x | x IN group_carrier
                         (special_linear_group(integer_mod_ring 3)) /\
                  group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                  group_id (special_linear_group(integer_mod_ring 3))} /\
        y IN {x | x IN group_carrier
                         (special_linear_group(integer_mod_ring 3)) /\
                  group_pow (special_linear_group(integer_mod_ring 3)) x 4 =
                  group_id (special_linear_group(integer_mod_ring 3))} /\
        ~(a = ring_mat2 (&1) (&0) (&0) (&1)) /\
        ~(a = ring_mat2 (&2) (&0) (&0) (&2)) /\
        ~(x IN {ring_mat2 (&1) (&0) (&0) (&1),
                a,
                ring_matrix_mul (integer_mod_ring 3) a a,
                ring_matrix_mul (integer_mod_ring 3) a
                 (ring_matrix_mul (integer_mod_ring 3) a a)}) /\
        ~(y IN {ring_mat2 (&1) (&0) (&0) (&1),
                a,
                ring_matrix_mul (integer_mod_ring 3) a a,
                ring_matrix_mul (integer_mod_ring 3) a
                 (ring_matrix_mul (integer_mod_ring 3) a a)})
        ==> ring_matrix_mul (integer_mod_ring 3) x y IN
            {ring_mat2 (&1) (&0) (&0) (&1),
             a,
             ring_matrix_mul (integer_mod_ring 3) a a,
             ring_matrix_mul (integer_mod_ring 3) a
              (ring_matrix_mul (integer_mod_ring 3) a a)}`,
  REWRITE_TAC[SL2_MOD_3_QUATERNION_ELEMENTS] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT;
              NOT_IN_EMPTY] THEN
  RING_MAT2_MOD_3_TAC);;
