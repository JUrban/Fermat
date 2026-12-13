(* ========================================================================= *)
(* The modular group SL_2(Z) acting on the upper half-plane.                 *)
(*                                                                           *)
(*   modular_group      = special_linear_group integer_ring as a group of    *)
(*                        matrices of type int^2^2 (Library/matrix_groups.ml *)
(*                        and Library/sl2z.ml, which has the generators      *)
(*                        sl2_s and sl2_t and the congruence subgroups).     *)
(*   upper_halfplane    = {z | &0 < Im z}.                                   *)
(*   fractional_linear g z = (a z + b) / (c z + d) and                       *)
(*   automorphy_factor g z = c z + d for g = ring_mat2 a b c d, any integer  *)
(*                        matrix (matrices of positive determinant map the   *)
(*                        upper half-plane to itself).                       *)
(*   modular_fundamental_domain = {z | &0 < Im z /\ abs(Re z) <= &1 / &2 /\  *)
(*                        &1 <= norm z}.                                     *)
(*                                                                           *)
(* Main results:                                                             *)
(*   IM_FRACTIONAL_LINEAR: Im(g z) = det(g) Im(z) / |c z + d|^2.             *)
(*   AUTOMORPHY_FACTOR_MUL, FRACTIONAL_LINEAR_MUL: the cocycle relation      *)
(*     j(g h,z) = j(g,h z) j(h,z) and (g h) z = g(h z), for products of      *)
(*     integer matrices; GROUP_ACTION_FRACTIONAL_LINEAR: the modular group   *)
(*     acts on the upper half-plane.                                         *)
(*   MODULAR_GROUP_INDUCT: induction over the modular group from the         *)
(*     generators S and T (SL2_INTEGER_GENERATED_BY_S_T in Library/sl2z.ml), *)
(*     with FRACTIONAL_LINEAR_S (z |-> -1/z), FRACTIONAL_LINEAR_T            *)
(*     (z |-> z + 1) and FRACTIONAL_LINEAR_TRANSLATION.                      *)
(*   MODULAR_FIXED_POINT: at a fixed point z0 of g the automorphy factor has *)
(*     norm 1, and g is the identity matrix if it is 1;                      *)
(*     FINITE_MODULAR_STABILIZER: stabilizers of points are finite.          *)
(*   MODULAR_FUNDAMENTAL_DOMAIN_EXISTS: every orbit meets the fundamental    *)
(*     domain (by maximizing Im over the orbit, Serre, A Course in           *)
(*     Arithmetic, VII.1.2); MODULAR_FUNDAMENTAL_DOMAIN_IM_POW2: Im z is at  *)
(*     least sqrt(3)/2 there.                                                *)
(*   CLOSED_MODULAR_FUNDAMENTAL_DOMAIN,                                      *)
(*     COMPACT_MODULAR_FUNDAMENTAL_DOMAIN_IM_LE: the fundamental domain is   *)
(*     closed, and its part Im z <= t is compact.                            *)
(*   NORM_AUTOMORPHY_FACTOR_LOWER_BOUND: the automorphy factor of a matrix   *)
(*     of the modular group has norm at least min(1, Im z).                  *)
(*   IMAGE_FRACTIONAL_LINEAR_SUBSET_UPPER_HALFPLANE,                         *)
(*     IMAGE_FRACTIONAL_LINEAR_MUL,                                          *)
(*     IMAGE_FRACTIONAL_LINEAR_UPPER_HALFPLANE_POS: images of subsets of the *)
(*     upper half-plane under integer matrices of positive determinant lie   *)
(*     in the upper half-plane, the image under a product is the image of    *)
(*     the image, and the upper half-plane is mapped onto itself.            *)
(*   MODULAR_GROUP_MUL_COMPONENT, MODULAR_GROUP_INV_COMPONENT: the entries   *)
(*     of products and inverses in the modular group; MODULAR_GROUP_NEG_1,   *)
(*     MODULAR_GROUP_NEG_1_MUL: -I is in the group, and the product with it  *)
(*     negates all entries.                                                  *)
(*   MODULAR_GROUP_LOWER_ROW_MOD, MODULAR_GROUP_FIRST_COLUMN_MOD: (c,d) is   *)
(*     congruent mod n to the lower row of an element of the modular group   *)
(*     iff gcd(c,d) is coprime to n, and for c other than 0 and a coprime to *)
(*     m there is an element with the entry c at (2,1) whose upper left      *)
(*     entry is congruent to a mod m.                                        *)
(*   GROUP_HOMOMORPHISM_MODULAR_TRANSLATION, MODULAR_GROUP_ZPOW_T,           *)
(*     MODULAR_GROUP_POW_T: n |-> ring_mat2 (&1) n (&0) (&1) is a            *)
(*     homomorphism of the integers into the modular group, and these        *)
(*     matrices are the powers of sl2_t. MODULAR_GROUP_MUL_CONJUGATION_INV:  *)
(*     g (g^-1 x g) = x g.                                                   *)
(*   HAS_COMPLEX_DERIVATIVE_AUTOMORPHY_FACTOR: the derivative of c z + d is  *)
(*     c.                                                                    *)
(*   MODULAR_GROUP_CONJUGATION_MUL, MODULAR_GROUP_MATRIX_MUL_CANCEL,         *)
(*     FRACTIONAL_LINEAR_MODULAR_INV: for g and x in the modular group,      *)
(*     (g x g^-1) g = g x as matrices; g and g^-1 cancel in products with    *)
(*     arbitrary integer matrices, on either side, and in the action on the  *)
(*     upper half-plane.                                                     *)
(*   MODULAR_GROUP_ZPOW_LOWER_TRIANGULAR: the n-th power of the matrix with  *)
(*     the rows (1,0), (c,1) has the rows (1,0), (c n,1), for every integer  *)
(*     n.                                                                    *)
(*   ANALYTIC_CONTINUATION_UPPER_HALFPLANE_II_CX,                            *)
(*     TRANSLATION_IN_UPPER_HALFPLANE: two holomorphic functions on the      *)
(*     upper half-plane that agree on the imaginary axis agree everywhere,   *)
(*     and real translations map the upper half-plane to itself.             *)
(*   INTEGER_MATRIX_ELLIPTIC_FIXED_POINT: an integer matrix x with           *)
(*     (trace x)^2 < 4 det x fixes a point of the upper half-plane, where    *)
(*     its automorphy factor J satisfies J + cnj J = trace x and             *)
(*     J cnj J = det x, so that J is an eigenvalue of x.                     *)
(* ========================================================================= *)

needs "Library/sl2z.ml";;
needs "Multivariate/cauchy.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Integer 2x2 matrices: products and determinants in terms of the entries.  *)
(* ------------------------------------------------------------------------- *)

let INTEGER_MATRIX_MUL_MAT2 = prove
 (`!a b c d a' b' c' d':int.
        ring_matrix_mul integer_ring
          (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
        ring_mat2 (a * a' + b * c') (a * b' + b * d')
                  (c * a' + d * c') (c * b' + d * d')`,
  SIMP_TAC[RING_MATRIX_MUL_MAT2; INTEGER_RING; IN_UNIV]);;

let INTEGER_MATRIX_DET_MAT2 = prove
 (`!a b c d:int.
        ring_matrix_det integer_ring (ring_mat2 a b c d) = a * d - b * c`,
  SIMP_TAC[RING_MATRIX_DET_MAT2; INTEGER_RING; IN_UNIV; INTEGER_RING_SUB]);;

let INTEGER_MATRIX_1_MAT2 = prove
 (`ring_matrix_1 integer_ring:int^2^2 = ring_mat2 (&1) (&0) (&0) (&1)`,
  REWRITE_TAC[RING_MATRIX_1_MAT2; INTEGER_RING]);;

let INTEGER_MATRIX_SCALAR_MUL_MAT2 = prove
 (`!k a b c d:int.
        ring_matrix_mul integer_ring
          (ring_matrix_scalar integer_ring k) (ring_mat2 a b c d) =
        ring_mat2 (k * a) (k * b) (k * c) (k * d)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_scalar integer_ring k:int^2^2 = ring_mat2 k (&0) (&0) k`
  SUBST1_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; RING_MAT2_COMPONENT] THEN
    SIMP_TAC[ring_matrix_scalar; LAMBDA_BETA; DIMINDEX_2; ARITH;
             INTEGER_RING];
    REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    INT_ARITH_TAC]);;

let INTEGER_MATRIX_DET_MUL = prove
 (`!g h:int^2^2.
        ring_matrix_det integer_ring (ring_matrix_mul integer_ring g h) =
        ring_matrix_det integer_ring g * ring_matrix_det integer_ring h`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2;
              INTEGER_MATRIX_DET_MAT2] THEN
  REPEAT GEN_TAC THEN CONV_TAC INT_RING);;

let INTEGER_MATRIX_MUL_ASSOC = prove
 (`!(g:int^2^2) (h:int^2^2) (k:int^2^2).
        ring_matrix_mul integer_ring g (ring_matrix_mul integer_ring h k) =
        ring_matrix_mul integer_ring (ring_matrix_mul integer_ring g h) k`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The modular group SL_2(Z), as a group of matrices of type int^2^2.        *)
(* ------------------------------------------------------------------------- *)

let modular_group = new_definition
 `modular_group = special_linear_group integer_ring:(int^2^2)group`;;

let IN_MODULAR_GROUP_MAT2 = prove
 (`!a b c d:int.
        ring_mat2 a b c d IN group_carrier modular_group <=>
        a * d - b * c = &1`,
  REWRITE_TAC[modular_group; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2]);;

let IN_MODULAR_GROUP = prove
 (`!g:int^2^2.
        g IN group_carrier modular_group <=>
        ring_matrix_det integer_ring g = &1`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
              INTEGER_MATRIX_DET_MAT2]);;

let MODULAR_GROUP = prove
 (`group_id modular_group = ring_mat2 (&1) (&0) (&0) (&1) /\
   (!a b c d.
        a * d - b * c = &1
        ==> group_inv modular_group (ring_mat2 a b c d) =
            ring_mat2 d (--b) (--c) a) /\
   (!a b c d a' b' c' d'.
        group_mul modular_group (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
        ring_mat2 (a * a' + b * c') (a * b' + b * d')
                  (c * a' + d * c') (c * b' + d * d'))`,
  REWRITE_TAC[modular_group; SPECIAL_LINEAR_GROUP_INTEGER_MAT2]);;

let MODULAR_GROUP_MUL = prove
 (`group_mul modular_group = ring_matrix_mul integer_ring`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_RING_MAT2; MODULAR_GROUP;
              INTEGER_MATRIX_MUL_MAT2]);;

let MODULAR_GROUP_ID = prove
 (`group_id modular_group = ring_matrix_1 integer_ring`,
  REWRITE_TAC[MODULAR_GROUP; INTEGER_MATRIX_1_MAT2]);;

let MODULAR_GROUP_GENERATORS = prove
 (`sl2_s IN group_carrier modular_group /\
   sl2_t IN group_carrier modular_group`,
  REWRITE_TAC[modular_group; SL2_S_T]);;

let MODULAR_GROUP_GENERATED = prove
 (`subgroup_generated modular_group {sl2_s,sl2_t} = modular_group`,
  REWRITE_TAC[modular_group; SUBGROUP_GENERATED_SL2_S_T]);;

let MODULAR_GROUP_INDUCT = prove
 (`!P. P sl2_s /\ P sl2_t /\
       (!g. g IN group_carrier modular_group /\ P g
            ==> P(group_inv modular_group g)) /\
       (!g h. g IN group_carrier modular_group /\
              h IN group_carrier modular_group /\ P g /\ P h
              ==> P(group_mul modular_group g h))
       ==> !g. g IN group_carrier modular_group ==> P g`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`modular_group`; `P:int^2^2->bool`; `{sl2_s,sl2_t}`]
    SUBGROUP_GENERATED_INDUCT_STRONG) THEN
  REWRITE_TAC[MODULAR_GROUP_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];
    MP_TAC(ISPECL [`modular_group`; `sl2_s`] GROUP_MUL_RINV) THEN
    REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV; MODULAR_GROUP_GENERATORS]]);;

let MODULAR_GROUP_TRANSLATION = prove
 (`!n:int. ring_mat2 (&1) n (&0) (&1) IN group_carrier modular_group`,
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN INT_ARITH_TAC);;

let MODULAR_GROUP_NEG = prove
 (`!a b c d:int.
        ring_mat2 (--a) (--b) (--c) (--d) IN group_carrier modular_group <=>
        ring_mat2 a b c d IN group_carrier modular_group`,
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The upper half-plane.                                                     *)
(* ------------------------------------------------------------------------- *)

let upper_halfplane = new_definition
 `upper_halfplane = {z:complex | &0 < Im z}`;;

let IN_UPPER_HALFPLANE = prove
 (`!z. z IN upper_halfplane <=> &0 < Im z`,
  REWRITE_TAC[upper_halfplane; IN_ELIM_THM]);;

let OPEN_UPPER_HALFPLANE = prove
 (`open upper_halfplane`,
  REWRITE_TAC[upper_halfplane; GSYM real_gt; OPEN_HALFSPACE_IM_GT]);;

let CONVEX_UPPER_HALFPLANE = prove
 (`convex upper_halfplane`,
  REWRITE_TAC[upper_halfplane; GSYM real_gt; CONVEX_HALFSPACE_IM_GT]);;

let CONNECTED_UPPER_HALFPLANE = prove
 (`connected upper_halfplane`,
  SIMP_TAC[CONVEX_CONNECTED; CONVEX_UPPER_HALFPLANE]);;

let II_IN_UPPER_HALFPLANE = prove
 (`ii IN upper_halfplane`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01]);;

let UPPER_HALFPLANE_NONZERO = prove
 (`!z. z IN upper_halfplane ==> ~(z = Cx(&0))`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN GEN_TAC THEN
  REPEAT DISCH_TAC THEN UNDISCH_TAC `&0 < Im z` THEN
  ASM_REWRITE_TAC[IM_CX; REAL_LT_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The action of integer matrices by fractional linear transformations and   *)
(* the automorphy factor c z + d.                                            *)
(* ------------------------------------------------------------------------- *)

let automorphy_factor = new_definition
 `automorphy_factor (g:int^2^2) z =
        Cx(real_of_int(g$2$1)) * z + Cx(real_of_int(g$2$2))`;;

let fractional_linear = new_definition
 `fractional_linear (g:int^2^2) z =
        (Cx(real_of_int(g$1$1)) * z + Cx(real_of_int(g$1$2))) /
        (Cx(real_of_int(g$2$1)) * z + Cx(real_of_int(g$2$2)))`;;

let AUTOMORPHY_FACTOR_MAT2 = prove
 (`!a b c d z.
        automorphy_factor (ring_mat2 a b c d) z =
        Cx(real_of_int c) * z + Cx(real_of_int d)`,
  REWRITE_TAC[automorphy_factor; RING_MAT2_COMPONENT]);;

let FRACTIONAL_LINEAR_MAT2 = prove
 (`!a b c d z.
        fractional_linear (ring_mat2 a b c d) z =
        (Cx(real_of_int a) * z + Cx(real_of_int b)) /
        (Cx(real_of_int c) * z + Cx(real_of_int d))`,
  REWRITE_TAC[fractional_linear; RING_MAT2_COMPONENT]);;

let FRACTIONAL_LINEAR_AUTOMORPHY_FACTOR = prove
 (`!g z. fractional_linear g z =
         (Cx(real_of_int(g$1$1)) * z + Cx(real_of_int(g$1$2))) /
         automorphy_factor g z`,
  REWRITE_TAC[fractional_linear; automorphy_factor]);;

let AUTOMORPHY_FACTOR_NONZERO = prove
 (`!g z. ~(ring_matrix_det integer_ring g = &0) /\ &0 < Im z
         ==> ~(automorphy_factor g z = Cx(&0))`,
  REWRITE_TAC[FORALL_RING_MAT2; AUTOMORPHY_FACTOR_MAT2;
              INTEGER_MATRIX_DET_MAT2] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX;
              RE_CX; IM_CX] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `real_of_int c = &0` ASSUME_TAC THENL
   [UNDISCH_TAC `real_of_int c * Im z + &0 = &0` THEN
    REWRITE_TAC[REAL_ADD_RID; REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `real_of_int d = &0` ASSUME_TAC THENL
   [UNDISCH_TAC `real_of_int c * Re z + real_of_int d = &0` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[REAL_OF_INT_CLAUSES]) THEN
  UNDISCH_TAC `~(a * d - b * c:int = &0)` THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO; INT_SUB_REFL]);;

let AUTOMORPHY_FACTOR_NONZERO_MODULAR = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> ~(automorphy_factor g z = Cx(&0))`,
  REWRITE_TAC[IN_MODULAR_GROUP; IN_UPPER_HALFPLANE] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`g:int^2^2`; `z:complex`] AUTOMORPHY_FACTOR_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let IM_FRACTIONAL_LINEAR = prove
 (`!g z. Im(fractional_linear g z) =
         real_of_int(ring_matrix_det integer_ring g) * Im z /
         norm(automorphy_factor g z) pow 2`,
  REWRITE_TAC[FORALL_RING_MAT2; FRACTIONAL_LINEAR_MAT2;
              AUTOMORPHY_FACTOR_MAT2; INTEGER_MATRIX_DET_MAT2] THEN
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[COMPLEX_DIV_CNJ] THEN
  REWRITE_TAC[GSYM CX_POW; IM_DIV_CX] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[complex_mul; cnj; RE; IM; RE_ADD; IM_ADD; RE_CX; IM_CX;
              int_sub_th; int_mul_th] THEN
  CONV_TAC REAL_RING);;

let IM_FRACTIONAL_LINEAR_MODULAR = prove
 (`!g z. g IN group_carrier modular_group
         ==> Im(fractional_linear g z) =
             Im z / norm(automorphy_factor g z) pow 2`,
  SIMP_TAC[IN_MODULAR_GROUP; IM_FRACTIONAL_LINEAR; int_of_num_th;
           REAL_MUL_LID]);;

let FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE = prove
 (`!g z. &0 < ring_matrix_det integer_ring g /\ z IN upper_halfplane
         ==> fractional_linear g z IN upper_halfplane`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_FRACTIONAL_LINEAR] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES];
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[COMPLEX_NORM_NZ] THEN
    MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[INT_LT_REFL]]);;

let FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> fractional_linear g z IN upper_halfplane`,
  REWRITE_TAC[IN_MODULAR_GROUP] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let AUTOMORPHY_FACTOR_MUL = prove
 (`!g h z.
        ~(automorphy_factor h z = Cx(&0))
        ==> automorphy_factor (ring_matrix_mul integer_ring g h) z =
            automorphy_factor g (fractional_linear h z) *
            automorphy_factor h z`,
  REWRITE_TAC[FORALL_RING_MAT2; AUTOMORPHY_FACTOR_MAT2;
              FRACTIONAL_LINEAR_MAT2; INTEGER_MATRIX_MUL_MAT2] THEN
  REWRITE_TAC[int_add_th; int_mul_th; CX_ADD; CX_MUL] THEN
  CONV_TAC COMPLEX_FIELD);;

let FRACTIONAL_LINEAR_MUL = prove
 (`!g h z.
        ~(automorphy_factor h z = Cx(&0)) /\
        ~(automorphy_factor g (fractional_linear h z) = Cx(&0))
        ==> fractional_linear (ring_matrix_mul integer_ring g h) z =
            fractional_linear g (fractional_linear h z)`,
  REWRITE_TAC[FORALL_RING_MAT2; AUTOMORPHY_FACTOR_MAT2;
              FRACTIONAL_LINEAR_MAT2; INTEGER_MATRIX_MUL_MAT2] THEN
  REWRITE_TAC[int_add_th; int_mul_th; CX_ADD; CX_MUL] THEN
  CONV_TAC COMPLEX_FIELD);;

let AUTOMORPHY_FACTOR_MUL_POS = prove
 (`!g h z.
        ~(ring_matrix_det integer_ring g = &0) /\
        &0 < ring_matrix_det integer_ring h /\ z IN upper_halfplane
        ==> automorphy_factor (ring_matrix_mul integer_ring g h) z =
            automorphy_factor g (fractional_linear h z) *
            automorphy_factor h z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC AUTOMORPHY_FACTOR_MUL THEN
  MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
  ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
  ASM_MESON_TAC[INT_LT_REFL]);;

let FRACTIONAL_LINEAR_MUL_POS = prove
 (`!g h z.
        ~(ring_matrix_det integer_ring g = &0) /\
        &0 < ring_matrix_det integer_ring h /\ z IN upper_halfplane
        ==> fractional_linear (ring_matrix_mul integer_ring g h) z =
            fractional_linear g (fractional_linear h z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FRACTIONAL_LINEAR_MUL THEN CONJ_TAC THEN
  MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
  REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE] THEN
  ASM_MESON_TAC[INT_LT_REFL; IN_UPPER_HALFPLANE]);;

let FRACTIONAL_LINEAR_ID = prove
 (`!z. fractional_linear (ring_matrix_1 integer_ring) z = z`,
  REWRITE_TAC[INTEGER_MATRIX_1_MAT2; FRACTIONAL_LINEAR_MAT2;
              int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID;
              COMPLEX_ADD_LID; COMPLEX_DIV_1]);;

let AUTOMORPHY_FACTOR_ID = prove
 (`!z. automorphy_factor (ring_matrix_1 integer_ring) z = Cx(&1)`,
  REWRITE_TAC[INTEGER_MATRIX_1_MAT2; AUTOMORPHY_FACTOR_MAT2;
              int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID]);;

let FRACTIONAL_LINEAR_SCALAR_MUL = prove
 (`!k g z.
        ~(k = &0)
        ==> fractional_linear
             (ring_matrix_mul integer_ring
               (ring_matrix_scalar integer_ring k) g) z =
            fractional_linear g z`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_SCALAR_MUL_MAT2;
              FRACTIONAL_LINEAR_MAT2] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[int_eq; int_mul_th; int_of_num_th; CX_MUL;
              GSYM COMPLEX_MUL_ASSOC; GSYM COMPLEX_ADD_LDISTRIB] THEN
  REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

let AUTOMORPHY_FACTOR_SCALAR_MUL = prove
 (`!k g z.
        automorphy_factor
         (ring_matrix_mul integer_ring (ring_matrix_scalar integer_ring k) g)
         z =
        Cx(real_of_int k) * automorphy_factor g z`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_SCALAR_MUL_MAT2;
              AUTOMORPHY_FACTOR_MAT2] THEN
  REWRITE_TAC[int_mul_th; CX_MUL] THEN CONV_TAC COMPLEX_RING);;

let FRACTIONAL_LINEAR_NEG = prove
 (`!a b c d z.
        fractional_linear (ring_mat2 (--a) (--b) (--c) (--d)) z =
        fractional_linear (ring_mat2 a b c d) z`,
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_neg_th; CX_NEG] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_div] THEN
  REWRITE_TAC[COMPLEX_MUL_LNEG; GSYM COMPLEX_NEG_ADD; COMPLEX_INV_NEG] THEN
  REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG; COMPLEX_NEG_NEG]);;

let AUTOMORPHY_FACTOR_NEG = prove
 (`!a b c d z.
        automorphy_factor (ring_mat2 (--a) (--b) (--c) (--d)) z =
        --(automorphy_factor (ring_mat2 a b c d) z)`,
  REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; int_neg_th; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

let FRACTIONAL_LINEAR_TRANSLATION = prove
 (`!n z. fractional_linear (ring_mat2 (&1) n (&0) (&1)) z =
         z + Cx(real_of_int n)`,
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
              COMPLEX_DIV_1]);;

let AUTOMORPHY_FACTOR_TRANSLATION = prove
 (`!n z. automorphy_factor (ring_mat2 (&1) n (&0) (&1)) z = Cx(&1)`,
  REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID]);;

let FRACTIONAL_LINEAR_T = prove
 (`!z. fractional_linear sl2_t z = z + Cx(&1)`,
  REWRITE_TAC[sl2_t; FRACTIONAL_LINEAR_TRANSLATION; int_of_num_th]);;

let AUTOMORPHY_FACTOR_T = prove
 (`!z. automorphy_factor sl2_t z = Cx(&1)`,
  REWRITE_TAC[sl2_t; AUTOMORPHY_FACTOR_TRANSLATION]);;

let FRACTIONAL_LINEAR_S = prove
 (`!z. fractional_linear sl2_s z = --inv z`,
  REWRITE_TAC[sl2_s; FRACTIONAL_LINEAR_MAT2; int_of_num_th; int_neg_th;
              CX_NEG] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_LID; COMPLEX_ADD_LID;
              COMPLEX_ADD_RID; complex_div; COMPLEX_MUL_LNEG]);;

let AUTOMORPHY_FACTOR_S = prove
 (`!z. automorphy_factor sl2_s z = z`,
  REWRITE_TAC[sl2_s; AUTOMORPHY_FACTOR_MAT2; int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_ADD_RID]);;

let GROUP_ACTION_FRACTIONAL_LINEAR = prove
 (`group_action modular_group upper_halfplane fractional_linear`,
  REWRITE_TAC[group_action; MODULAR_GROUP_MUL; MODULAR_GROUP_ID] THEN
  SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE;
           FRACTIONAL_LINEAR_ID] THEN
  REWRITE_TAC[IN_MODULAR_GROUP] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let NORM_AUTOMORPHY_FACTOR_POW_2 = prove
 (`!a b c d z.
        norm(automorphy_factor (ring_mat2 a b c d) z) pow 2 =
        (real_of_int c * Re z + real_of_int d) pow 2 +
        (real_of_int c * Im z) pow 2`,
  REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; COMPLEX_SQNORM; RE_ADD; IM_ADD;
              RE_MUL_CX; IM_MUL_CX; RE_CX; IM_CX; REAL_ADD_RID]);;

let HOLOMORPHIC_ON_AUTOMORPHY_FACTOR = prove
 (`!g s. (automorphy_factor g) holomorphic_on s`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[automorphy_factor] THEN
  SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
           HOLOMORPHIC_ON_ID]);;

let HOLOMORPHIC_ON_FRACTIONAL_LINEAR = prove
 (`!g. ~(ring_matrix_det integer_ring g = &0)
       ==> (fractional_linear g) holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[fractional_linear] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
  SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
           HOLOMORPHIC_ON_ID] THEN
  REWRITE_TAC[GSYM automorphy_factor; IN_UPPER_HALFPLANE] THEN
  ASM_MESON_TAC[AUTOMORPHY_FACTOR_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* Fixed points of elements of the modular group; stabilizers are finite.    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FIXED_POINT_EQUATIONS = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane /\
         fractional_linear g z = z
         ==> Cx(real_of_int(g$2$1)) * (z + cnj z) =
             Cx(real_of_int(g$1$1)) - Cx(real_of_int(g$2$2)) /\
             Cx(real_of_int(g$2$1)) * z * cnj z =
             --Cx(real_of_int(g$1$2))`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT;
              IN_UPPER_HALFPLANE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(automorphy_factor (ring_mat2 a b c d) z = Cx(&0))`
  MP_TAC THENL
   [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((z:complex) = cnj z)` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN REWRITE_TAC[IM_CNJ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `fractional_linear (ring_mat2 a b c d) z = z` THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_MAT2; COMPLEX_FIELD
   `~(y = Cx(&0)) ==> (x / y = z <=> x = z * y)`] THEN
  DISCH_TAC THEN FIRST_ASSUM(MP_TAC o AP_TERM `cnj`) THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX] THEN
  POP_ASSUM MP_TAC THEN UNDISCH_TAC `~((z:complex) = cnj z)` THEN
  CONV_TAC COMPLEX_FIELD);;

let MODULAR_FIXED_POINT_AUTOMORPHY_FACTOR = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane /\
         fractional_linear g z = z
         ==> (Cx(real_of_int(g$1$1)) - Cx(real_of_int(g$2$1)) * z) *
             automorphy_factor g z = Cx(&1)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT;
              IN_UPPER_HALFPLANE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(automorphy_factor (ring_mat2 a b c d) z = Cx(&0))`
  MP_TAC THENL
   [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2] THEN DISCH_TAC THEN
  UNDISCH_TAC `fractional_linear (ring_mat2 a b c d) z = z` THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_MAT2; COMPLEX_FIELD
   `~(y = Cx(&0)) ==> (x / y = z <=> x = z * y)`] THEN
  UNDISCH_TAC `(a:int) * d - b * c = &1` THEN
  DISCH_THEN(MP_TAC o AP_TERM `Cx o real_of_int`) THEN
  REWRITE_TAC[o_THM; int_sub_th; int_mul_th; int_of_num_th; CX_SUB;
              CX_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let MODULAR_FIXED_POINT = prove
 (`!g z0.
        g IN group_carrier modular_group /\ z0 IN upper_halfplane /\
        fractional_linear g z0 = z0
        ==> norm(automorphy_factor g z0) = &1 /\
            (!z. z IN upper_halfplane
                 ==> (fractional_linear g z - cnj z0) * automorphy_factor g z =
                     (z - cnj z0) * automorphy_factor g z0) /\
            (!z. z IN upper_halfplane
                 ==> (fractional_linear g z - z0) *
                     automorphy_factor g z * automorphy_factor g z0 =
                     z - z0) /\
            (automorphy_factor g z0 = Cx(&1)
             ==> g = ring_matrix_1 integer_ring)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `g:int^2^2` RING_MAT2_EXPAND) THEN
  MAP_EVERY ABBREV_TAC
   [`a:int = (g:int^2^2)$1$1`; `b:int = (g:int^2^2)$1$2`;
    `c:int = (g:int^2^2)$2$1`; `d:int = (g:int^2^2)$2$2`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:int) * d - b * c = &1` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_MODULAR_GROUP_MAT2]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Im z0` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`ring_mat2 a b c d:int^2^2`; `z0:complex`]
      IM_FRACTIONAL_LINEAR_MODULAR) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `automorphy_factor (ring_mat2 a b c d) z0` NORM_POS_LE) THEN
    UNDISCH_TAC `&0 < Im z0` THEN
    SPEC_TAC(`norm(automorphy_factor (ring_mat2 a b c d) z0)`,`n:real`) THEN
    SPEC_TAC(`Im z0`,`y:real`) THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    ASM_CASES_TAC `(n:real) = &0` THENL
     [UNDISCH_TAC `(y:real) = y / n pow 2` THEN
      ASM_REWRITE_TAC[real_div; REAL_POW_ZERO; ARITH_EQ; REAL_INV_0;
                      REAL_MUL_RZERO] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(n:real) pow 2 = &1` MP_TAC THENL
     [UNDISCH_TAC `(y:real) = y / n pow 2` THEN
      UNDISCH_TAC `~((n:real) = &0)` THEN UNDISCH_TAC `&0 < y` THEN
      SIMP_TAC[REAL_LT_IMP_NZ; REAL_FIELD
       `~((y:real) = &0) ==> ~((n:real) = &0)
        ==> (y = y / n pow 2 <=> n pow 2 = &1)`];
      REWRITE_TAC[REAL_RING
       `(n:real) pow 2 = &1 <=> n = &1 \/ n = -- &1`] THEN
      ASM_REAL_ARITH_TAC];
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `~(automorphy_factor (ring_mat2 a b c d) z = Cx(&0))`
    MP_TAC THENL
     [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
      ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MP_TAC(SPECL [`ring_mat2 a b c d:int^2^2`; `z0:complex`]
      MODULAR_FIXED_POINT_EQUATIONS) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; AUTOMORPHY_FACTOR_MAT2;
                    FRACTIONAL_LINEAR_MAT2] THEN
    CONV_TAC COMPLEX_FIELD;
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `~(automorphy_factor (ring_mat2 a b c d) z = Cx(&0))`
    MP_TAC THENL
     [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
      ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MP_TAC(SPECL [`ring_mat2 a b c d:int^2^2`; `z0:complex`]
      MODULAR_FIXED_POINT_EQUATIONS) THEN
    MP_TAC(SPECL [`ring_mat2 a b c d:int^2^2`; `z0:complex`]
      MODULAR_FIXED_POINT_AUTOMORPHY_FACTOR) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; AUTOMORPHY_FACTOR_MAT2;
                    FRACTIONAL_LINEAR_MAT2] THEN
    CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; INTEGER_MATRIX_1_MAT2; RING_MAT2_EQ;
                int_eq; int_of_num_th] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `real_of_int c = &0` ASSUME_TAC THENL
     [UNDISCH_TAC `Cx(real_of_int c) * z0 + Cx(real_of_int d) = Cx(&1)` THEN
      DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN
      REWRITE_TAC[IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID; REAL_ENTIRE] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `Cx(real_of_int c) * z0 + Cx(real_of_int d) = Cx(&1)` THEN
    DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    MP_TAC(SPECL [`ring_mat2 a b c d:int^2^2`; `z0:complex`]
      MODULAR_FIXED_POINT_EQUATIONS) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; COMPLEX_MUL_LZERO; GSYM CX_SUB;
                    GSYM CX_NEG; CX_INJ; RE_ADD; RE_MUL_CX; RE_CX] THEN
    REAL_ARITH_TAC]);;

let FINITE_INT_BOX = prove
 (`!n. FINITE {(c:int,d:int) | abs c <= &n /\ abs d <= &n}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{c:int | --(&n) <= c /\ c <= &n} CROSS
              {d:int | --(&n) <= d /\ d <= &n}` THEN
  SIMP_TAC[FINITE_CROSS; FINITE_INT_SEG] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_CROSS;
              IN_ELIM_THM] THEN
  INT_ARITH_TAC);;

let FINITE_MODULAR_STABILIZER = prove
 (`!z. z IN upper_halfplane
       ==> FINITE {g | g IN group_carrier modular_group /\
                       fractional_linear g z = z}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b c d x y r n:real.
          &0 < y /\ abs(a - c * x) <= &1 /\ abs(c * y) <= &1 /\
          abs(c * x + d) <= &1 /\ c * r = --b /\ &0 <= r /\
          &1 + inv y * (&1 + abs x + r) <= n
          ==> (abs a <= n /\ abs b <= n) /\ (abs c <= n /\ abs d <= n)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `abs(c:real) <= inv y` ASSUME_TAC THENL
     [SUBGOAL_THEN `inv y = &1 / y` SUBST1_TAC THENL
       [REWRITE_TAC[real_div; REAL_MUL_LID]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      UNDISCH_TAC `abs(c * y:real) <= &1` THEN
      ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < y ==> abs y = y`];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= inv(y:real)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_INV; REAL_LT_IMP_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `abs(c:real) * abs x <= inv y * abs x` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs(c:real) * r <= inv y * r` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `inv y * &1 <= inv y * (&1 + abs x + r:real)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `x:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`c:real`; `x:real`] REAL_ABS_MUL) THEN
    MP_TAC(SPECL [`c:real`; `r:real`] REAL_ABS_MUL) THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= r ==> abs r = r`] THEN
    MP_TAC(SPEC `x:real` REAL_ABS_POS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_CHOOSE_TAC `n:num`
   (SPEC `&1 + inv(Im z) * (&1 + abs(Re z) + norm(z:complex) pow 2)`
         REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\x:(int#int)#(int#int).
             ring_mat2 (FST(FST x)) (SND(FST x)) (FST(SND x)) (SND(SND x)))
          ({(a:int,b:int) | abs a <= &n /\ abs b <= &n} CROSS
           {(c:int,d:int) | abs c <= &n /\ abs d <= &n})` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_INT_BOX] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_RING_MAT2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `((a:int,b:int),(c:int,d:int))` THEN
  REWRITE_TAC[FST; SND; IN_CROSS; IN_ELIM_PAIR_THM] THEN
  MP_TAC(SPECL [`ring_mat2 a b c d:int^2^2`; `z:complex`]
    MODULAR_FIXED_POINT) THEN
  MP_TAC(SPECL [`ring_mat2 a b c d:int^2^2`; `z:complex`]
    MODULAR_FIXED_POINT_AUTOMORPHY_FACTOR) THEN
  MP_TAC(SPECL [`ring_mat2 a b c d:int^2^2`; `z:complex`]
    MODULAR_FIXED_POINT_EQUATIONS) THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ; GSYM CX_POW;
              GSYM CX_MUL; GSYM CX_NEG; CX_INJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `(Cx(real_of_int a) - Cx(real_of_int c) * z) *
               automorphy_factor (ring_mat2 a b c d) z = Cx(&1)` THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM;
                  REAL_MUL_RID] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `norm(automorphy_factor (ring_mat2 a b c d) z) = &1` THEN
  REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2] THEN DISCH_TAC THEN
  MP_TAC(SPEC `Cx(real_of_int c) * z + Cx(real_of_int d)`
         COMPLEX_NORM_GE_RE_IM) THEN
  MP_TAC(SPEC `Cx(real_of_int a) - Cx(real_of_int c) * z`
         COMPLEX_NORM_GE_RE_IM) THEN
  ASM_REWRITE_TAC[RE_ADD; IM_ADD; RE_SUB; IM_SUB; RE_MUL_CX; IM_MUL_CX;
                  RE_CX; IM_CX; REAL_ADD_RID] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[int_le; int_abs_th; int_of_num_th] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`Re z`; `Im z`; `norm(z:complex) pow 2`] THEN
  ASM_SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The standard fundamental domain: every orbit meets it.                    *)
(* ------------------------------------------------------------------------- *)

let modular_fundamental_domain = new_definition
 `modular_fundamental_domain =
        {z | &0 < Im z /\ abs(Re z) <= &1 / &2 /\ &1 <= norm z}`;;

let IN_MODULAR_FUNDAMENTAL_DOMAIN = prove
 (`!z. z IN modular_fundamental_domain <=>
       &0 < Im z /\ abs(Re z) <= &1 / &2 /\ &1 <= norm z`,
  REWRITE_TAC[modular_fundamental_domain; IN_ELIM_THM]);;

let MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE = prove
 (`modular_fundamental_domain SUBSET upper_halfplane`,
  SIMP_TAC[SUBSET; IN_MODULAR_FUNDAMENTAL_DOMAIN; IN_UPPER_HALFPLANE]);;

let MODULAR_FUNDAMENTAL_DOMAIN_IM_POW2 = prove
 (`!z. z IN modular_fundamental_domain ==> &3 / &4 <= Im z pow 2`,
  GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= norm(z:complex) pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_SQNORM] THEN
  SUBGOAL_THEN `Re z pow 2 <= (&1 / &2) pow 2` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC]);;

let MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF = prove
 (`!z. z IN modular_fundamental_domain ==> &1 / &2 <= Im z`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IM_POW2) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o
    REWRITE_RULE[IN_MODULAR_FUNDAMENTAL_DOMAIN]) THEN
  REWRITE_TAC[REAL_POW_2] THEN
  ASM_CASES_TAC `&1 / &2 <= Im z` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Im z`; `&1 / &2`; `Im z`; `&1 / &2`] REAL_LT_MUL2) THEN
  ASM_REAL_ARITH_TAC);;

let FINITE_AUTOMORPHY_FACTOR_NORMS = prove
 (`!z. &0 < Im z
       ==> FINITE {norm(automorphy_factor g z) | g |
                   g IN group_carrier modular_group /\
                   norm(automorphy_factor g z) <= &1}`,
  GEN_TAC THEN DISCH_TAC THEN
  X_CHOOSE_TAC `N:num`
   (SPEC `max (&1 / Im z) (&1 + abs(Re z) / Im z)` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\(c,d). norm(Cx(real_of_int c) * z + Cx(real_of_int d)))
          {(c:int,d:int) | abs c <= &N /\ abs d <= &N}` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_INT_BOX] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM;
              IN_ELIM_PAIR_THM] THEN
  X_GEN_TAC `r:real` THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
              AUTOMORPHY_FACTOR_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`c:int`; `d:int`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `Cx(real_of_int c) * z + Cx(real_of_int d)`
    COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX; IM_CX;
              REAL_ADD_RID] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `abs(real_of_int c) <= &1 / Im z` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    MP_TAC(SPECL [`real_of_int c`; `Im z`] REAL_ABS_MUL) THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(real_of_int d) <= &1 + abs(Re z) / Im z` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(real_of_int c) * abs(Re z) <= abs(Re z) / Im z`
    MP_TAC THENL
     [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[real_div] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      RULE_ASSUM_TAC(REWRITE_RULE[real_div; REAL_MUL_LID]) THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      MP_TAC(SPECL [`real_of_int c`; `Re z`] REAL_ABS_MUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[int_le; int_abs_th; int_of_num_th] THEN ASM_REAL_ARITH_TAC);;

let MODULAR_FUNDAMENTAL_DOMAIN_EXISTS = prove
 (`!z. z IN upper_halfplane
       ==> ?g. g IN group_carrier modular_group /\
               fractional_linear g z IN modular_fundamental_domain`,
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC
   `{norm(automorphy_factor g z) | g |
     g IN group_carrier modular_group /\
     norm(automorphy_factor g z) <= &1}`
   INF_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_AUTOMORPHY_FACTOR_NORMS] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`norm(automorphy_factor (ring_matrix_1 integer_ring) z)`;
      `ring_matrix_1 integer_ring:int^2^2`] THEN
    REWRITE_TAC[AUTOMORPHY_FACTOR_ID; COMPLEX_NORM_CX; REAL_ABS_NUM;
                REAL_LE_REFL; GSYM MODULAR_GROUP_ID; GROUP_ID];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `g0:int^2^2` STRIP_ASSUME_TAC)
    MP_TAC) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier modular_group
        ==> norm(automorphy_factor g0 z) <= norm(automorphy_factor g z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    ASM_CASES_TAC `norm(automorphy_factor g z) <= &1` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier modular_group
        ==> &0 < norm(automorphy_factor g z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN REWRITE_TAC[COMPLEX_NORM_NZ] THEN
    DISCH_TAC THEN MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO_MODULAR THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier modular_group
        ==> Im(fractional_linear g z) <= Im(fractional_linear g0 z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[IM_FRACTIONAL_LINEAR_MODULAR] THEN REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE]];
    ALL_TAC] THEN
  ABBREV_TAC `w = fractional_linear g0 z` THEN
  ABBREV_TAC `n = floor(Re w + &1 / &2)` THEN
  SUBGOAL_THEN `integer n /\ n <= Re w + &1 / &2 /\ Re w + &1 / &2 < n + &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[FLOOR]; ALL_TAC] THEN
  ABBREV_TAC
   `h:int^2^2 =
    ring_matrix_mul integer_ring
     (ring_mat2 (&1) (--(int_of_real n)) (&0) (&1)) g0` THEN
  SUBGOAL_THEN `h IN group_carrier modular_group` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN
    MATCH_MP_TAC GROUP_MUL THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Im(fractional_linear h z) = Im w /\
    abs(Re(fractional_linear h z)) <= &1 / &2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `fractional_linear h z = w - Cx n` SUBST1_TAC THENL
     [EXPAND_TAC "h" THEN EXPAND_TAC "w" THEN
      W(MP_TAC o PART_MATCH (lhand o rand) FRACTIONAL_LINEAR_MUL_POS o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; INTEGER_MATRIX_DET_MAT2] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP]) THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[FRACTIONAL_LINEAR_TRANSLATION; int_neg_th] THEN
      ASM_SIMP_TAC[REAL_OF_INT_OF_REAL; CX_NEG] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[RE_SUB; IM_SUB; RE_CX; IM_CX; REAL_SUB_RZERO] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Im w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  ASM_CASES_TAC `&1 <= norm(fractional_linear h z)` THENL
   [EXISTS_TAC `h:int^2^2` THEN
    ASM_REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(fractional_linear h z)` ASSUME_TAC THENL
   [MP_TAC(SPEC `fractional_linear h z` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(fractional_linear h z) pow 2 < &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_1_LT THEN REWRITE_TAC[ARITH; NORM_POS_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_matrix_mul integer_ring sl2_s (h:int^2^2)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN MATCH_MP_TAC GROUP_MUL THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fractional_linear (ring_matrix_mul integer_ring sl2_s h) z =
    fractional_linear sl2_s (fractional_linear h z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    MP_TAC(CONJUNCT1 MODULAR_GROUP_GENERATORS) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP]) THEN
    ASM_REWRITE_TAC[IN_MODULAR_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SIMP_TAC[IM_FRACTIONAL_LINEAR_MODULAR; MODULAR_GROUP_GENERATORS;
           AUTOMORPHY_FACTOR_S] THEN
  MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN REWRITE_TAC[REAL_NOT_LE] THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_POW_LT] THEN
  SUBGOAL_THEN `Im w * norm(fractional_linear h z) pow 2 < Im w * &1`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The identity matrix and cancellation for the multiplication of integer    *)
(* matrices.                                                                 *)
(* ------------------------------------------------------------------------- *)

let INTEGER_MATRIX_MUL_LID = prove
 (`!g:int^2^2.
        ring_matrix_mul integer_ring (ring_matrix_1 integer_ring) g = g`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_1_MAT2;
              INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  INT_ARITH_TAC);;

let INTEGER_MATRIX_MUL_RID = prove
 (`!g:int^2^2.
        ring_matrix_mul integer_ring g (ring_matrix_1 integer_ring) = g`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_1_MAT2;
              INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  INT_ARITH_TAC);;

let INTEGER_MATRIX_MUL_LCANCEL = prove
 (`!(g:int^2^2) (g':int^2^2) (h:int^2^2).
        ~(ring_matrix_det integer_ring h = &0)
        ==> (ring_matrix_mul integer_ring h g =
             ring_matrix_mul integer_ring h g' <=> g = g')`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2;
              INTEGER_MATRIX_DET_MAT2; RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let INTEGER_MATRIX_MUL_RCANCEL = prove
 (`!(g:int^2^2) (g':int^2^2) (h:int^2^2).
        ~(ring_matrix_det integer_ring h = &0)
        ==> (ring_matrix_mul integer_ring g h =
             ring_matrix_mul integer_ring g' h <=> g = g')`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2;
              INTEGER_MATRIX_DET_MAT2; RING_MAT2_EQ] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The automorphy factor of a matrix of the modular group has norm at least  *)
(* min(1, Im z).                                                             *)
(* ------------------------------------------------------------------------- *)

let NORM_AUTOMORPHY_FACTOR_LOWER_BOUND = prove
 (`!g z. g IN group_carrier modular_group /\ &0 < Im z
         ==> min (&1) (Im z) <= norm(automorphy_factor g z)`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
              AUTOMORPHY_FACTOR_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `Cx(real_of_int c) * z + Cx(real_of_int d)`
    COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX; IM_CX;
              REAL_ADD_RID] THEN
  ASM_CASES_TAC `c:int = &0` THENL
   [UNDISCH_TAC `a * d - b * c:int = &1` THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; INT_SUB_RZERO; INT_MUL_EQ_1] THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[int_of_num_th; int_neg_th; REAL_MUL_LZERO] THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN `&1 <= abs(real_of_int c)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_ABS_INTEGER_LEMMA THEN
      ASM_REWRITE_TAC[INTEGER_REAL_OF_INT; GSYM int_of_num_th; GSYM int_eq];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < y ==> abs y = y`] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&1 * y <= c * y ==> r <= n /\ c * y <= n ==> min (&1) y <= n`) THEN
    ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LT_IMP_LE]]);;

(* ------------------------------------------------------------------------- *)
(* The fundamental domain is closed, and its part Im z <= t is compact.      *)
(* ------------------------------------------------------------------------- *)

let CLOSED_MODULAR_FUNDAMENTAL_DOMAIN = prove
 (`closed modular_fundamental_domain`,
  SUBGOAL_THEN
   `modular_fundamental_domain =
    {z | Re z <= &1 / &2} INTER {z | Re z >= --(&1 / &2)} INTER
    {z | Im z >= &1 / &2} INTER ((:complex) DIFF ball(Cx(&0),&1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_BALL;
                dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
    X_GEN_TAC `z:complex` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF) THEN
      POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN REAL_ARITH_TAC];
    REPEAT(MATCH_MP_TAC CLOSED_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[CLOSED_HALFSPACE_RE_LE; CLOSED_HALFSPACE_RE_GE;
                CLOSED_HALFSPACE_IM_GE; GSYM OPEN_CLOSED; OPEN_BALL]]);;

let COMPACT_MODULAR_FUNDAMENTAL_DOMAIN_IM_LE = prove
 (`!t. compact {z | z IN modular_fundamental_domain /\ Im z <= t}`,
  GEN_TAC THEN REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED] THEN CONJ_TAC THENL
   [REWRITE_TAC[bounded; IN_ELIM_THM; IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN
    EXISTS_TAC `&1 / &2 + abs t` THEN X_GEN_TAC `z:complex` THEN
    STRIP_TAC THEN MP_TAC(SPEC `z:complex` COMPLEX_NORM_LE_RE_IM) THEN
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN
     `{z | z IN modular_fundamental_domain /\ Im z <= t} =
      modular_fundamental_domain INTER {z | Im z <= t}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_INTER THEN
    REWRITE_TAC[CLOSED_MODULAR_FUNDAMENTAL_DOMAIN; CLOSED_HALFSPACE_IM_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Images of subsets of the upper half-plane under integer matrices of       *)
(* positive determinant: they lie in the upper half-plane, the image under   *)
(* a product is the image of the image, and the upper half-plane is mapped   *)
(* onto itself (the inverse map is given by the adjugate matrix).            *)
(* ------------------------------------------------------------------------- *)

let IMAGE_FRACTIONAL_LINEAR_SUBSET_UPPER_HALFPLANE = prove
 (`!g s. &0 < ring_matrix_det integer_ring g /\ s SUBSET upper_halfplane
         ==> IMAGE (fractional_linear g) s SUBSET upper_halfplane`,
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  MESON_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]);;

let IMAGE_FRACTIONAL_LINEAR_MUL = prove
 (`!g h s. ~(ring_matrix_det integer_ring g = &0) /\
           &0 < ring_matrix_det integer_ring h /\ s SUBSET upper_halfplane
           ==> IMAGE (fractional_linear (ring_matrix_mul integer_ring g h)) s =
               IMAGE (fractional_linear g) (IMAGE (fractional_linear h) s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN ASM SET_TAC[]);;

let IMAGE_FRACTIONAL_LINEAR_UPPER_HALFPLANE_POS = prove
 (`!g. &0 < ring_matrix_det integer_ring g
       ==> IMAGE (fractional_linear g) upper_halfplane = upper_halfplane`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_DET_MAT2] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_FRACTIONAL_LINEAR_SUBSET_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; SUBSET_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  EXISTS_TAC `fractional_linear (ring_mat2 d (--b) (--c) a) z` THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN ASM_INT_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(SPECL
   [`ring_mat2 a b c d:int^2^2`; `ring_mat2 d (--b) (--c) a:int^2^2`;
    `z:complex`] FRACTIONAL_LINEAR_MUL_POS) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; FRACTIONAL_LINEAR_MAT2] THEN
  SUBGOAL_THEN `~(Cx(real_of_int(a * d - b * c)) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_INT_CLAUSES] THEN ASM_INT_ARITH_TAC;
    REWRITE_TAC[int_sub_th; int_mul_th; int_add_th; int_neg_th; CX_SUB;
                CX_MUL; CX_ADD; CX_NEG] THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Entries of products and inverses in the modular group; the matrix -I,     *)
(* which is ring_mat2 (-- &1) (&0) (&0) (-- &1), and the product with it.    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_GROUP_MUL_COMPONENT = prove
 (`!g h:int^2^2.
        (group_mul modular_group g h)$1$1 = g$1$1 * h$1$1 + g$1$2 * h$2$1 /\
        (group_mul modular_group g h)$1$2 = g$1$1 * h$1$2 + g$1$2 * h$2$2 /\
        (group_mul modular_group g h)$2$1 = g$2$1 * h$1$1 + g$2$2 * h$2$1 /\
        (group_mul modular_group g h)$2$2 = g$2$1 * h$1$2 + g$2$2 * h$2$2`,
  REWRITE_TAC[FORALL_RING_MAT2; MODULAR_GROUP; RING_MAT2_COMPONENT]);;

let MODULAR_GROUP_INV_COMPONENT = prove
 (`!g:int^2^2.
        g IN group_carrier modular_group
        ==> (group_inv modular_group g)$1$1 = g$2$2 /\
            (group_inv modular_group g)$1$2 = --(g$1$2) /\
            (group_inv modular_group g)$2$1 = --(g$2$1) /\
            (group_inv modular_group g)$2$2 = g$1$1`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2] THEN
  SIMP_TAC[MODULAR_GROUP; RING_MAT2_COMPONENT]);;

let MODULAR_GROUP_NEG_1 = prove
 (`ring_mat2 (-- &1) (&0) (&0) (-- &1) IN group_carrier modular_group`,
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN INT_ARITH_TAC);;

let MODULAR_GROUP_NEG_1_MUL = prove
 (`!a b c d:int.
        group_mul modular_group (ring_mat2 (-- &1) (&0) (&0) (-- &1))
                                (ring_mat2 a b c d) =
        ring_mat2 (--a) (--b) (--c) (--d)`,
  REWRITE_TAC[MODULAR_GROUP; RING_MAT2_EQ] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Matrices of the modular group with prescribed entries modulo n. The lower *)
(* rows mod n are the pairs (c,d) with gcd(c,d) coprime to n, and for c      *)
(* other than 0 every residue coprime to a modulus m is the residue of the   *)
(* upper left entry of a matrix with the entry c at (2,1).                   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_GROUP_LOWER_ROW_MOD = prove
 (`!n c d:int.
        (?g. g IN group_carrier modular_group /\
             (g$2$1 == c) (mod &n) /\ (g$2$2 == d) (mod &n)) <=>
        coprime(gcd(c,d),&n)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_RING_MAT2;
                IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
    CONV_TAC INTEGER_RULE;
    DISCH_TAC THEN
    SUBGOAL_THEN `?a b:int. (a * d - b * c == &1) (mod &n)`
    STRIP_ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_DET2_LIFT) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
    STRIP_TAC THEN EXISTS_TAC `ring_mat2 a' b' c' d':int^2^2` THEN
    ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT]]);;

let MODULAR_GROUP_FIRST_COLUMN_MOD = prove
 (`!c m a:int.
        ~(c = &0) /\ coprime(a,m)
        ==> ?g. g IN group_carrier modular_group /\
                g$2$1 = c /\ (g$1$1 == a) (mod m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:int`; `a:int`; `m:int`] INT_COPRIME_ADD_MUL_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `coprime(a:int,m)` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(X_CHOOSE_TAC `t:int`)] THEN
  SUBGOAL_THEN `?b d:int. (a + t * m) * d - b * c = &1` STRIP_ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 (a + t * m) b c d:int^2^2` THEN
  ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The translations T^n = ring_mat2 (&1) n (&0) (&1): they are a             *)
(* homomorphism of the integers into the modular group, hence the powers of  *)
(* sl2_t.                                                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_MODULAR_TRANSLATION = prove
 (`group_homomorphism (integer_group,modular_group)
                      (\n. ring_mat2 (&1) n (&0) (&1))`,
  REWRITE_TAC[GROUP_HOMOMORPHISM; INTEGER_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_UNIV; MODULAR_GROUP_TRANSLATION] THEN
  REWRITE_TAC[MODULAR_GROUP; RING_MAT2_EQ] THEN INT_ARITH_TAC);;

let MODULAR_GROUP_ZPOW_T = prove
 (`!n. group_zpow modular_group sl2_t n = ring_mat2 (&1) n (&0) (&1)`,
  GEN_TAC THEN
  MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_ZPOW
    GROUP_HOMOMORPHISM_MODULAR_TRANSLATION) THEN
  DISCH_THEN(MP_TAC o SPECL [`&1:int`; `n:int`]) THEN
  REWRITE_TAC[INTEGER_GROUP; IN_UNIV; GROUP_ZPOW_INTEGER_GROUP;
              INT_MUL_RID; GSYM sl2_t] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let MODULAR_GROUP_POW_T = prove
 (`!n. group_pow modular_group sl2_t n = ring_mat2 (&1) (&n) (&0) (&1)`,
  REWRITE_TAC[GSYM MODULAR_GROUP_ZPOW_T; GROUP_ZPOW_POW]);;

(* ------------------------------------------------------------------------- *)
(* For g and x in the modular group, g (g^-1 x g) = x g as a product of      *)
(* integer matrices.                                                         *)
(* ------------------------------------------------------------------------- *)

let MODULAR_GROUP_MUL_CONJUGATION_INV = prove
 (`!g x. g IN group_carrier modular_group /\
         x IN group_carrier modular_group
         ==> ring_matrix_mul integer_ring g
              (group_conjugation modular_group
                (group_inv modular_group g) x) =
             ring_matrix_mul integer_ring x g`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM MODULAR_GROUP_MUL; group_conjugation] THEN
  MATCH_MP_TAC(GROUP_RULE
   `!M g x:A.
        g IN group_carrier M /\ x IN group_carrier M
        ==> group_mul M g
             (group_mul M (group_inv M g)
               (group_mul M x (group_inv M (group_inv M g)))) =
            group_mul M x g`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of the automorphy factor c z + d is c.                     *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_AUTOMORPHY_FACTOR = prove
 (`!g z. (automorphy_factor g has_complex_derivative
          Cx(real_of_int(g$2$1))) (at z)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[automorphy_factor] THEN COMPLEX_DIFF_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* For g and x in the modular group, the conjugate g x g^-1 satisfies        *)
(* (g x g^-1) g = g x as matrices; g and its inverse cancel in products with *)
(* arbitrary integer matrices, and in the action on the upper half-plane;    *)
(* and the powers of the matrix with the rows (1,0), (c,1).                  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_GROUP_CONJUGATION_MUL = prove
 (`!g x. g IN group_carrier modular_group /\
         x IN group_carrier modular_group
         ==> ring_matrix_mul integer_ring
               (group_conjugation modular_group g x) g =
             ring_matrix_mul integer_ring g x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM MODULAR_GROUP_MUL; group_conjugation] THEN
  MATCH_MP_TAC(GROUP_RULE
   `!M g x:A.
        g IN group_carrier M /\ x IN group_carrier M
        ==> group_mul M (group_mul M g (group_mul M x (group_inv M g))) g =
            group_mul M g x`) THEN
  ASM_REWRITE_TAC[]);;

let MODULAR_GROUP_MATRIX_MUL_CANCEL = prove
 (`!g u:int^2^2.
        g IN group_carrier modular_group
        ==> ring_matrix_mul integer_ring g
              (ring_matrix_mul integer_ring (group_inv modular_group g) u) =
            u /\
            ring_matrix_mul integer_ring (group_inv modular_group g)
              (ring_matrix_mul integer_ring g u) = u /\
            ring_matrix_mul integer_ring
              (ring_matrix_mul integer_ring u g)
              (group_inv modular_group g) = u /\
            ring_matrix_mul integer_ring
              (ring_matrix_mul integer_ring u (group_inv modular_group g))
              g = u`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`modular_group`; `g:int^2^2`] GROUP_MUL_LINV) THEN
  MP_TAC(ISPECL [`modular_group`; `g:int^2^2`] GROUP_MUL_RINV) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_MUL; MODULAR_GROUP_ID] THEN
  REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC; INTEGER_MATRIX_MUL_LID] THEN
  ASM_REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC; INTEGER_MATRIX_MUL_RID]);;

let FRACTIONAL_LINEAR_MODULAR_INV = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> fractional_linear (group_inv modular_group g)
                               (fractional_linear g z) = z /\
             fractional_linear g
                (fractional_linear (group_inv modular_group g) z) = z`,
  SMT_TAC[GROUP_ACTION_FRACTIONAL_LINEAR; GROUP_ACTION_LINV;
            GROUP_ACTION_RINV]);;

let MODULAR_GROUP_ZPOW_LOWER_TRIANGULAR = prove
 (`!c n. group_zpow modular_group (ring_mat2 (&1) (&0) c (&1)) n =
         ring_mat2 (&1) (&0) (c * n) (&1)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism (integer_group,modular_group)
                       (\n. ring_mat2 (&1) (&0) (c * n) (&1))`
  MP_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; INTEGER_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_UNIV; IN_MODULAR_GROUP_MAT2] THEN
    REWRITE_TAC[MODULAR_GROUP; RING_MAT2_EQ] THEN INT_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPECL [`&1:int`; `n:int`] o
      MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
    REWRITE_TAC[INTEGER_GROUP; IN_UNIV; GROUP_ZPOW_INTEGER_GROUP;
                INT_MUL_RID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* More on the upper half-plane: real translations map it to itself; two     *)
(* holomorphic functions on it that agree on the imaginary axis agree        *)
(* everywhere; and an integer matrix x with (trace x)^2 < 4 det x fixes a    *)
(* point z0 of it, where the automorphy factor J of x satisfies              *)
(* J + cnj J = trace x and J cnj J = det x, so that J is an eigenvalue of x. *)
(* ------------------------------------------------------------------------- *)

let ANALYTIC_CONTINUATION_UPPER_HALFPLANE_II_CX = prove
 (`!f g. f holomorphic_on upper_halfplane /\
         g holomorphic_on upper_halfplane /\
         (!t. &0 < t ==> f(ii * Cx t) = g(ii * Cx t))
         ==> !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  MP_TAC(ISPECL
   [`\z. (f:complex->complex) z - g z`;
    `upper_halfplane`; `{ii * Cx t | &0 < t}`; `ii`]
   ANALYTIC_CONTINUATION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE;
              II_IN_UPPER_HALFPLANE; FORALL_IN_GSPEC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_REWRITE_TAC[ETA_AX];
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_UPPER_HALFPLANE; IM_MUL_II;
                RE_CX];
    REWRITE_TAC[LIMPT_APPROACHABLE; EXISTS_IN_GSPEC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `&1 + e / &2` THEN
    ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN REWRITE_TAC[dist] THEN
    REWRITE_TAC[COMPLEX_RING `ii * x - ii = ii * (x - Cx(&1))`;
                GSYM CX_SUB] THEN
    REWRITE_TAC[COMPLEX_ENTIRE; II_NZ; CX_INJ; COMPLEX_NORM_MUL;
                COMPLEX_NORM_II; COMPLEX_NORM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[COMPLEX_SUB_REFL]]);;

let TRANSLATION_IN_UPPER_HALFPLANE = prove
 (`(!z x. z + Cx x IN upper_halfplane <=> z IN upper_halfplane) /\
   (!z x. z - Cx x IN upper_halfplane <=> z IN upper_halfplane)`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_SUB; IM_CX; REAL_ADD_RID;
              REAL_SUB_RZERO]);;

let INTEGER_MATRIX_ELLIPTIC_FIXED_POINT = prove
 (`!x:int^2^2.
        (x$1$1 + x$2$2) pow 2 < &4 * ring_matrix_det integer_ring x
        ==> ?z. z IN upper_halfplane /\ fractional_linear x z = z /\
                automorphy_factor x z + cnj(automorphy_factor x z) =
                Cx(real_of_int(x$1$1 + x$2$2)) /\
                automorphy_factor x z * cnj(automorphy_factor x z) =
                Cx(real_of_int(ring_matrix_det integer_ring x))`,
  let lemma = prove
   (`!a b c d:real.
          (a + d) pow 2 < &4 * (a * d - b * c)
          ==> ~(c = &0) /\
              ?z. &0 < Im z /\
                  Cx c * (z + cnj z) = Cx a - Cx d /\
                  Cx c * (z * cnj z) = --Cx b`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(c = &0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
      REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_NOT_LT] THEN
      REWRITE_TAC[REAL_ARITH
       `&4 * a * d <= (a + d) pow 2 <=> &0 <= (a - d) pow 2`] THEN
      REWRITE_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `D = &4 * (a * d - b * c) - (a + d) pow 2` THEN
    SUBGOAL_THEN `&0 < D` ASSUME_TAC THENL
     [EXPAND_TAC "D" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `y = sqrt D / (&2 * abs c)` THEN
    SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_SIMP_TAC[SQRT_POS_LT] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `y pow 2 * (&4 * c pow 2) = D` ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN REWRITE_TAC[REAL_POW_DIV; REAL_POW_MUL] THEN
      ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE; REAL_POW2_ABS] THEN
      UNDISCH_TAC `~(c = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    EXISTS_TAC `Cx((a - d) / (&2 * c)) + ii * Cx y` THEN
    ASM_REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID] THEN
    REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX; CNJ_II; GSYM CX_SUB] THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `Cx(c * &2 * (a - d) / (&2 * c))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING;
        REWRITE_TAC[CX_INJ] THEN UNDISCH_TAC `~(c = &0)` THEN
        CONV_TAC REAL_FIELD];
      TRANS_TAC EQ_TRANS
       `Cx(c * (((a - d) / (&2 * c)) pow 2 + y pow 2))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[CX_MUL; CX_ADD; CX_POW] THEN MP_TAC COMPLEX_POW_II_2 THEN
        CONV_TAC COMPLEX_RING;
        REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN
        UNDISCH_TAC `y pow 2 * (&4 * c pow 2) = D` THEN EXPAND_TAC "D" THEN
        UNDISCH_TAC `~(c = &0)` THEN CONV_TAC REAL_FIELD]]) in
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT; INTEGER_MATRIX_DET_MAT2;
              FRACTIONAL_LINEAR_MAT2; AUTOMORPHY_FACTOR_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[int_lt; int_pow_th; int_add_th; int_mul_th; int_sub_th;
              int_of_num_th] THEN
  DISCH_THEN(MP_TAC o MATCH_MP lemma) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `z:complex` THEN ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX; CX_ADD; CX_SUB; CX_MUL] THEN
  SUBGOAL_THEN `~(Cx(real_of_int c) * z + Cx(real_of_int d) = Cx(&0))`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN
    REWRITE_TAC[IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID; REAL_ENTIRE] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`Cx(real_of_int c) * (z + cnj z) =
     Cx(real_of_int a) - Cx(real_of_int d)`;
    `Cx(real_of_int c) * z * cnj z = --Cx(real_of_int b)`;
    `~(Cx(real_of_int c) * z + Cx(real_of_int d) = Cx(&0))`] THEN
  CONV_TAC COMPLEX_FIELD);;
