(* ========================================================================= *)
(* The vocabulary of the newform theory of FLT: its definitions and its      *)
(* elementary lemmas.                                                        *)
(*                                                                           *)
(* Integrals over finite families of fundamental sets and the Petersson      *)
(* product of level one and of level N (pet, the library's                   *)
(* petersson_product, fundfam, petersson0); finite-dimensional spaces of     *)
(* functions with an inner product and families of operators on them         *)
(* (fspace, iprod, fdimle, iorth, opfam, findep, fbasis, fdim); forms that   *)
(* are the sum of their q-expansion on the upper half-plane (qexp1); the old *)
(* space and the new space, newforms and normalized newforms, on Gamma0(N)   *)
(* and with a character (oldspace, newspace, newform, normnew,               *)
(* oldspace_char, newspace_char, newform_char, normnew_char; charlev,        *)
(* cusp_form_lchar and liftchar for the characters of lower level); the      *)
(* Atkin-Lehner matrices and characters (almat, charpart, alchar); the form  *)
(* with the conjugate coefficients (conjform); Gauss sums and the twist of a *)
(* form by a character (gsum, primchar, twistop, twist).                     *)
(*                                                                           *)
(* The deep theorems about these notions (multiplicity one, the bases of     *)
(* dilated newforms, the coefficients at the primes dividing the level) are  *)
(* derived from the library Modular/ in FLT/mf_newform_transport.ml.         *)
(*                                                                           *)
(* The numeral priorities num, real, complex are pinned after the needs      *)
(* lines and the interface is restored at the end of the file.               *)
(* ========================================================================= *)
(* Pruned for this repository: 341 of 366 theorems of this file are kept.    *)

needs "FLT/mf_lseries.ml";;
needs "FLT/mf_heckealg.ml";;
needs "FLT/mf_heckechar.ml";;
needs "Library/integer.ml";;

let mf_newform_tools_saved_interface = !the_interface;;
(* The library's Petersson product.                                         *)
needs "Modular/petersson.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The hyperbolic measure dx dy / y^2 is invariant under Moebius maps.       *)
(* ------------------------------------------------------------------------- *)

let MOEBIUS_INJECTIVE = prove
 (`!M z w. ~(ring_matrix_det integer_ring M = &0) /\
  ~(automorphy_factor M z = Cx(&0)) /\
           ~(automorphy_factor M w = Cx(&0)) /\
               fractional_linear M z = fractional_linear M w
           ==> z = w`,
  REWRITE_TAC[FORALL_MAT2; FRACTIONAL_LINEAR_MAT2; AUTOMORPHY_FACTOR_MAT2;
              INTEGER_MATRIX_DET_MAT2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(real_of_int(a * d - b * c)) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[int_sub_th; int_mul_th; CX_SUB; CX_MUL] THEN
  UNDISCH_TAC `(Cx(real_of_int a) * z + Cx(real_of_int b)) /
               (Cx(real_of_int c) * z + Cx(real_of_int d)) =
               (Cx(real_of_int a) * w + Cx(real_of_int b)) /
               (Cx(real_of_int c) * w + Cx(real_of_int d))` THEN
  UNDISCH_TAC `~(Cx(real_of_int c) * z + Cx(real_of_int d) = Cx(&0))` THEN
  UNDISCH_TAC `~(Cx(real_of_int c) * w + Cx(real_of_int d) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let MOEBIUS_HYPERBOLIC_INTEGRAL = prove
 (`!M h S b.
        &0 < ring_matrix_det integer_ring M /\ lebesgue_measurable S /\
            S SUBSET upper_halfplane
        ==> ((\z. h(fractional_linear M z) / Cx(Im z pow 2))
             absolutely_integrable_on S /\
             integral S (\z. h(fractional_linear M z) / Cx(Im z pow 2)) = b <=>
             (\z. h z / Cx(Im z pow 2))
             absolutely_integrable_on (IMAGE (fractional_linear M) S) /\
             integral (IMAGE (fractional_linear M) S)
                 (\z. h z / Cx(Im z pow 2)) = b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\w. (h:complex->complex) w / Cx(Im w pow 2)`; `fractional_linear M`;
    `\z h. Cx(real_of_int(ring_matrix_det integer_ring M)) /
        automorphy_factor M z pow 2 * h`;
    `S:complex->bool`; `b:complex`]
    HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
      REWRITE_TAC[GSYM has_complex_derivative] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR THEN
      MATCH_MP_TAC JFAC_NONZERO_UHP THEN ASM SET_TAC[];
      MAP_EVERY X_GEN_TAC [`z:complex`; `w:complex`] THEN STRIP_TAC THEN
      MATCH_MP_TAC MOEBIUS_INJECTIVE THEN EXISTS_TAC `M:mat2` THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `&0 < ring_matrix_det integer_ring (M:mat2)` THEN
        INT_ARITH_TAC;
        MATCH_MP_TAC JFAC_NONZERO_UHP THEN ASM SET_TAC[];
        MATCH_MP_TAC JFAC_NONZERO_UHP THEN ASM SET_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[DET_MATRIX_COMPLEX_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!z. z IN S
        ==>
        abs(norm(Cx(real_of_int(ring_matrix_det integer_ring M)) /
                 automorphy_factor M z pow 2) pow 2) %
            h(fractional_linear M z) / Cx(Im(fractional_linear M z) pow 2) =
            h(fractional_linear M z) / Cx(Im z pow 2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
    [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(automorphy_factor M z = Cx(&0))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[JFAC_NONZERO_UHP]; ALL_TAC] THEN
    REWRITE_TAC[IM_FRACTIONAL_LINEAR; REAL_ABS_POW; REAL_ABS_NORM;
                COMPLEX_CMUL] THEN
    REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW; COMPLEX_NORM_CX] THEN
    REWRITE_TAC[REAL_POW_DIV; REAL_POW2_ABS; REAL_POW_MUL] THEN
    REWRITE_TAC[CX_DIV; CX_MUL; CX_POW] THEN
    SUBGOAL_THEN
     `~(Cx(real_of_int(ring_matrix_det integer_ring M)) = Cx(&0)) /\
      ~(Cx(norm(automorphy_factor M z)) = Cx(&0)) /\ ~(Cx(Im z) = Cx(&0))`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[CX_INJ] THEN
         REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN
        UNDISCH_TAC `&0 < ring_matrix_det integer_ring (M:mat2)` THEN
        INT_ARITH_TAC;
        ASM_REWRITE_TAC[CX_INJ; COMPLEX_NORM_ZERO];
        REWRITE_TAC[CX_INJ] THEN
        UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
        REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REAL_ARITH_TAC];
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  EQ_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
    EXISTS_TAC `\z. h(fractional_linear M z) / Cx(Im z pow 2)` THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC INTEGRAL_EQ THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
    EXISTS_TAC `\z.
        abs(norm(Cx(real_of_int(ring_matrix_det integer_ring M)) /
                 automorphy_factor M z pow 2)
                        pow 2) %
                    h(fractional_linear M z) /
                        Cx(Im(fractional_linear M z) pow 2)` THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC INTEGRAL_EQ THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Counting lemmas for integrals over sets covered m times.                  *)
(* ------------------------------------------------------------------------- *)

let COUNTABLE_INT_UNIV = prove
 (`COUNTABLE (:int)`,
  (* Library/card.ml *)
  ACCEPT_TAC INT_COUNTABLE);;

let COUNTABLE_MAT2_UNIV = prove
 (`COUNTABLE (:mat2)`,
  SUBGOAL_THEN
   `(:mat2) = IMAGE (\x. ring_mat2 (FST x) (FST(SND x)) (FST(SND(SND x)))
                         (SND(SND(SND x))))
                    ((:int) CROSS (:int) CROSS (:int) CROSS (:int))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_IMAGE; IN_CROSS; EXISTS_PAIR_THM] THEN
    REWRITE_TAC[FORALL_MAT2] THEN MESON_TAC[];
    MATCH_MP_TAC COUNTABLE_IMAGE THEN
    REPEAT(MATCH_MP_TAC COUNTABLE_CROSS THEN CONJ_TAC) THEN
    REWRITE_TAC[COUNTABLE_INT_UNIV]]);;

let VSUM_INDICATOR = prove
 (`!(s:A->bool) P (c:real^N). FINITE s
         ==> vsum s (\i. if P i then c else vec 0) =
             &(CARD {i | i IN s /\ P i}) % c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VSUM_RESTRICT_SET] THEN
  MATCH_MP_TAC VSUM_CONST THEN ASM_SIMP_TAC[FINITE_RESTRICT]);;

let COUNT_EVENTUALLY = prove
 (`!P m. FINITE {i | P i} /\ CARD {i | P i} = m
         ==> eventually (\n. CARD {i | i IN 0..n /\ P i} = m) sequentially`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ISPEC `\x:num. x`
    UPPER_BOUND_FINITE_SET)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `K:num` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
  X_GEN_TAC `i:num` THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Moebius images, and m-fold fundamental sets.                              *)
(* ------------------------------------------------------------------------- *)

let MOEBIUS_DIFFERENTIABLE_ON = prove
 (`!M s. &0 < ring_matrix_det integer_ring M /\ s SUBSET upper_halfplane
  ==> fractional_linear M differentiable_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[differentiable_on] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC DIFFERENTIABLE_AT_WITHIN THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE THEN
  REWRITE_TAC[complex_differentiable] THEN
  EXISTS_TAC `Cx(real_of_int(ring_matrix_det integer_ring M)) /
      automorphy_factor M z pow 2` THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR THEN
  MATCH_MP_TAC JFAC_NONZERO_UHP THEN ASM SET_TAC[]);;

let LEBESGUE_MEASURABLE_MOEBIUS_IMAGE = prove
 (`!M s. &0 < ring_matrix_det integer_ring M /\ s SUBSET upper_halfplane /\
  lebesgue_measurable s
         ==> lebesgue_measurable(IMAGE (fractional_linear M) s)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LEBESGUE_MEASURABLE_DIFFERENTIABLE_IMAGE THEN
  ASM_SIMP_TAC[MOEBIUS_DIFFERENTIABLE_ON; LE_REFL]);;

let MOEBIUS_ADJ_INVERSE = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> fractional_linear (mat2_adj g) (fractional_linear g z) = z /\
             fractional_linear g (fractional_linear (mat2_adj g) z) = z`,
  REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`mat2_adj g`; `g:mat2`; `z:complex`]
           FRACTIONAL_LINEAR_MUL_POS);
    MP_TAC(SPECL [`g:mat2`; `mat2_adj g`; `z:complex`]
           FRACTIONAL_LINEAR_MUL_POS)] THEN
  ASM_SIMP_TAC[MAT2_DET_ADJ; MAT2_MUL_ADJ_LEFT; MAT2_MUL_ADJ_RIGHT;
               FRACTIONAL_LINEAR_ID; INT_LT_01; INT_OF_NUM_EQ; ARITH_EQ] THEN
  MESON_TAC[]);;

let MOEBIUS_SL2Z_IMAGE_UHP = prove
 (`!g s. g IN group_carrier modular_group /\ s SUBSET upper_halfplane
  ==> IMAGE (fractional_linear g) s SUBSET upper_halfplane`,
  REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
  ASM_SIMP_TAC[INT_LT_01]);;

let MOEBIUS_IMAGE_INTER_ADJ = prove
 (`!g s t. g IN group_carrier modular_group /\ s SUBSET upper_halfplane /\
  t SUBSET upper_halfplane
           ==> IMAGE (fractional_linear (mat2_adj g))
               (s INTER IMAGE (fractional_linear g) t) =
               IMAGE (fractional_linear (mat2_adj g)) s INTER t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE] THEN
  X_GEN_TAC `w:complex` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:complex` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `y:complex` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN `(y:complex) IN upper_halfplane` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `w:complex = y` SUBST1_TAC THENL
     [ASM_SIMP_TAC[MOEBIUS_ADJ_INVERSE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:complex` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MOEBIUS_ADJ_INVERSE];
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    EXISTS_TAC `z:complex` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `w:complex` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`g:mat2`; `z:complex`] MOEBIUS_ADJ_INVERSE) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The standard fundamental domain is a 2-fold fundamental set for SL2(Z).   *)
(* ------------------------------------------------------------------------- *)

let INT_QUAD_FORM_POS = prove
 (`!c d:int. ~(c = &0 /\ d = &0) ==> &1 <= c pow 2 + c * d + d pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `d:int = &0` THENL
   [SUBGOAL_THEN `~(c:int = &0)` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_LT_SQUARE] THEN ASM_REWRITE_TAC[INT_POW_2] THEN
    INT_ARITH_TAC;
    MP_TAC(SPEC `&2 * c + d:int` INT_LE_SQUARE) THEN
    MP_TAC(SPEC `d:int` INT_LT_SQUARE) THEN
    ASM_REWRITE_TAC[INT_POW_2] THEN INT_ARITH_TAC]);;

let JFAC_FDOM_GE = prove
 (`!a b c d z. z IN modular_fundamental_domain /\ ~(c = &0 /\ d = &0)
               ==> &1 <= norm(automorphy_factor (ring_mat2 a b c d) z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`&1:real`; `norm(automorphy_factor (ring_mat2 a b c d) z)`]
    REAL_LE_SQUARE_ABS) THEN
  REWRITE_TAC[REAL_ABS_NUM; REAL_ABS_NORM; REAL_POW_ONE] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_AUTOMORPHY_FACTOR_POW_2] THEN
  MP_TAC(ISPECL [`&1:real`; `norm(z:complex)`] REAL_LE_SQUARE_ABS) THEN
  REWRITE_TAC[REAL_ABS_NUM; REAL_ABS_NORM; REAL_POW_ONE; COMPLEX_SQNORM] THEN
  MP_TAC(SPECL [`c:int`; `d:int`] INT_QUAD_FORM_POS) THEN
  MP_TAC(SPECL [`c:int`; `--d:int`] INT_QUAD_FORM_POS) THEN
  ASM_REWRITE_TAC[INT_NEG_EQ_0] THEN
  REWRITE_TAC[int_le; int_add_th; int_mul_th; int_pow_th; int_neg_th;
              int_of_num_th] THEN
  ABBREV_TAC `C = real_of_int c` THEN ABBREV_TAC `D = real_of_int d` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(C:real) pow 2`; `Re z pow 2 + Im z pow 2 - &1`]
    REAL_LE_MUL) THEN
  MP_TAC(ISPECL [`&1 + &2 * Re z`; `(C:real) pow 2 + C * D + D pow 2 - &1`]
    REAL_LE_MUL) THEN
  MP_TAC(ISPECL [`&1 - &2 * Re z`;
                 `(C:real) pow 2 + C * --D + (--D) pow 2 - &1`]
    REAL_LE_MUL) THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC);;

let JFAC_FDOM_GT = prove
 (`!a b c d z. &0 < Im z /\ abs(Re z) <= &1 / &2 /\ &1 < norm z /\ ~(c = &0)
               ==> &1 < norm(automorphy_factor (ring_mat2 a b c d) z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`&1:real`; `norm(automorphy_factor (ring_mat2 a b c d) z)`]
    REAL_LT_SQUARE_ABS) THEN
  REWRITE_TAC[REAL_ABS_NUM; REAL_ABS_NORM; REAL_POW_ONE] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_AUTOMORPHY_FACTOR_POW_2] THEN
  MP_TAC(ISPECL [`&1:real`; `norm(z:complex)`] REAL_LT_SQUARE_ABS) THEN
  REWRITE_TAC[REAL_ABS_NUM; REAL_ABS_NORM; REAL_POW_ONE; COMPLEX_SQNORM] THEN
  MP_TAC(SPEC `c:int` INT_LT_SQUARE) THEN
  MP_TAC(SPECL [`c:int`; `d:int`] INT_QUAD_FORM_POS) THEN
  MP_TAC(SPECL [`c:int`; `--d:int`] INT_QUAD_FORM_POS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[int_le; int_lt; int_add_th; int_mul_th; int_pow_th; int_neg_th;
              int_of_num_th] THEN
  ABBREV_TAC `C = real_of_int c` THEN ABBREV_TAC `D = real_of_int d` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(C:real) pow 2`; `Re z pow 2 + Im z pow 2 - &1`]
    REAL_LT_MUL) THEN
  MP_TAC(ISPECL [`&1 + &2 * Re z`; `(C:real) pow 2 + C * D + D pow 2 - &1`]
    REAL_LE_MUL) THEN
  MP_TAC(ISPECL [`&1 - &2 * Re z`;
                 `(C:real) pow 2 + C * --D + (--D) pow 2 - &1`]
    REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

let JFAC_ADJ_MOEBIUS = prove
 (`!M z. ~(automorphy_factor M z = Cx(&0))
         ==> automorphy_factor (mat2_adj M) (fractional_linear M z) *
             automorphy_factor M z =
             Cx(real_of_int(ring_matrix_det integer_ring M))`,
  REWRITE_TAC[FORALL_MAT2; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
              mat2_adj; INTEGER_MATRIX_DET_MAT2] THEN
  REWRITE_TAC[int_sub_th; int_mul_th; int_neg_th; CX_SUB; CX_MUL; CX_NEG] THEN
  CONV_TAC COMPLEX_FIELD);;

let JFAC_ADJ_NORM = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> norm(automorphy_factor (mat2_adj g) (fractional_linear g z)) *
             norm(automorphy_factor g z) = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM;
                              IN_UPPER_HALFPLANE]) THEN
  MP_TAC(SPECL [`g:mat2`; `z:complex`] JFAC_ADJ_MOEBIUS) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[int_of_num_th; COMPLEX_NORM_CX; REAL_ABS_NUM]);;

let REAL_PROD_EQ_1_LEMMA = prove
 (`!x y. &1 <= x /\ &1 < y ==> ~(x * y = &1)`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPECL [`x - &1`; `y:real`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

let FDOM_INTERIOR_UNIQUE = prove
 (`!g w. g IN group_carrier modular_group /\ &0 < Im w /\
  abs(Re w) < &1 / &2 /\ &1 < norm w /\
         fractional_linear g w IN modular_fundamental_domain
         ==> g = ring_matrix_1 integer_ring \/
             g = mat2_neg (ring_matrix_1 integer_ring)`,
  REWRITE_TAC[FORALL_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`; `w:complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `c:int = &0` SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`(ring_mat2 a b c d:mat2)`; `w:complex`] JFAC_ADJ_NORM) THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; mat2_adj] THEN
    MP_TAC(ISPECL [`d:int`; `--b:int`; `--c:int`; `a:int`;
                   `fractional_linear (ring_mat2 a b c d) w`] JFAC_FDOM_GE)
                   THEN
    MP_TAC(ISPECL [`a:int`; `b:int`; `c:int`; `d:int`; `w:complex`]
      JFAC_FDOM_GT) THEN
    ASM_REWRITE_TAC[INT_NEG_EQ_0] THEN
    ASM_CASES_TAC `c:int = &0` THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MESON_TAC[REAL_PROD_EQ_1_LEMMA];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check
                (fun th -> can (find_term ((=) `group_carrier modular_group`))
                                              (concl th))) THEN
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2; INT_MUL_RZERO; INT_SUB_RZERO;
              INT_MUL_EQ_1] THEN
  DISCH_THEN(DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)) THENL
   [MATCH_MP_TAC(TAUT `p ==> p \/ q`) THEN
    REWRITE_TAC[INTEGER_MATRIX_1_MAT2; MAT2_EQ] THEN
    UNDISCH_TAC `fractional_linear (ring_mat2 (&1) b (&0) (&1):mat2) w IN
        modular_fundamental_domain` THEN
    REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN; FRACTIONAL_LINEAR_MAT2;
                int_of_num_th; COMPLEX_MUL_LID;
                COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_DIV_1;
                RE_ADD; RE_CX] THEN
    STRIP_TAC;
    MATCH_MP_TAC(TAUT `q ==> p \/ q`) THEN
    REWRITE_TAC[mat2_neg; INTEGER_MATRIX_1_MAT2; MAT2_EQ; INT_NEG_0] THEN
    SUBGOAL_THEN
     `fractional_linear (ring_mat2 (-- &1) b (&0) (-- &1):mat2) w =
         w - Cx(real_of_int b)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_neg_th; int_of_num_th; CX_NEG]
      THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    UNDISCH_TAC `w - Cx(real_of_int b) IN modular_fundamental_domain` THEN
    REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN; RE_SUB; RE_CX] THEN STRIP_TAC]
    THEN
  MATCH_MP_TAC(INT_ARITH `abs(b:int) < &1 ==> b = &0`) THEN
  REWRITE_TAC[int_lt; int_abs_th; int_of_num_th] THEN ASM_REAL_ARITH_TAC);;

let SL2Z_ADJ_MUL_ID = prove
 (`!A g. A IN group_carrier modular_group /\
  mat2_adj(ring_matrix_mul integer_ring A g) = ring_matrix_1 integer_ring
      ==> g = mat2_adj A`,
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_MUL_MAT2;
              mat2_adj; INTEGER_MATRIX_1_MAT2; MAT2_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING);;

let SL2Z_ADJ_MUL_NEG_ID = prove
 (`!A g. A IN group_carrier modular_group /\
  mat2_adj(ring_matrix_mul integer_ring A g) =
      mat2_neg (ring_matrix_1 integer_ring)
         ==> g = mat2_neg(mat2_adj A)`,
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_MUL_MAT2;
              mat2_adj; mat2_neg; INTEGER_MATRIX_1_MAT2;
              MAT2_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING);;

let SL2Z_NEG_DISTINCT = prove
 (`!A. A IN group_carrier modular_group ==> ~(A = mat2_neg A)`,
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; mat2_neg; MAT2_EQ] THEN
  REWRITE_TAC[INT_ARITH `x:int = --x <=> x = &0`] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `a * d - b * c:int = &1` THEN
  ASM_REWRITE_TAC[INT_MUL_LZERO; INT_SUB_REFL] THEN INT_ARITH_TAC);;

let fdom_edge = new_definition
 `fdom_edge =
     {z | z IN modular_fundamental_domain /\
      (abs(Re z) = &1 / &2 \/ norm z = &1)}`;;

let FDOM_EDGE_SUBSET_UHP = prove
 (`fdom_edge SUBSET upper_halfplane`,
  REWRITE_TAC[fdom_edge; SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE; SUBSET]);;

let NEGLIGIBLE_FDOM_EDGE = prove
 (`negligible fdom_edge`,
  MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC `{z:complex | z$1 = &1 / &2} UNION
              {z:complex | z$1 = --(&1 / &2)} UNION sphere(vec 0,&1)` THEN
  REWRITE_TAC[NEGLIGIBLE_UNION_EQ; NEGLIGIBLE_SPHERE;
              NEGLIGIBLE_STANDARD_HYPERPLANE] THEN
  REWRITE_TAC[fdom_edge; SUBSET; IN_ELIM_THM; IN_UNION; IN_SPHERE_0;
              IN_MODULAR_FUNDAMENTAL_DOMAIN; GSYM RE_DEF] THEN
  GEN_TAC THEN REAL_ARITH_TAC);;

let NEGLIGIBLE_FDOM_EDGE_ORBIT = prove
 (`negligible
  (UNIONS
   (IMAGE (\g. IMAGE (fractional_linear g) fdom_edge)
    (group_carrier modular_group)))`,
  MATCH_MP_TAC NEGLIGIBLE_COUNTABLE_UNIONS_GEN THEN CONJ_TAC THENL
   [MATCH_MP_TAC COUNTABLE_IMAGE THEN MATCH_MP_TAC COUNTABLE_SUBSET THEN
    EXISTS_TAC `(:mat2)` THEN REWRITE_TAC[COUNTABLE_MAT2_UNIV; SUBSET_UNIV];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
    MATCH_MP_TAC NEGLIGIBLE_DIFFERENTIABLE_IMAGE_NEGLIGIBLE THEN
    REWRITE_TAC[LE_REFL; NEGLIGIBLE_FDOM_EDGE] THEN
    MATCH_MP_TAC MOEBIUS_DIFFERENTIABLE_ON THEN
    REWRITE_TAC[FDOM_EDGE_SUBSET_UHP] THEN
    UNDISCH_TAC `g IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01]]);;

let FDOM_INTERIOR_ORBIT = prove
 (`!A g z. A IN group_carrier modular_group /\
  g IN group_carrier modular_group /\ z IN upper_halfplane /\
           abs(Re(fractional_linear A z)) < &1 / &2 /\
               &1 < norm(fractional_linear A z) /\
           z IN IMAGE (fractional_linear g) modular_fundamental_domain
           ==> g = mat2_adj A \/ g = mat2_neg(mat2_adj A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `(x:complex) IN upper_halfplane` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul integer_ring (A:mat2) g IN
      group_carrier modular_group` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z]; ALL_TAC] THEN
  SUBGOAL_THEN `fractional_linear A (fractional_linear g x) =
      fractional_linear (ring_matrix_mul integer_ring A g) x`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `A IN group_carrier modular_group` THEN
    UNDISCH_TAC `g IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
         [`mat2_adj(ring_matrix_mul integer_ring (A:mat2) g)`;
          `fractional_linear (ring_matrix_mul integer_ring (A:mat2) g) x`]
    FDOM_INTERIOR_UNIQUE) THEN
  ASM_SIMP_TAC[MAT2_ADJ_IN_SL2Z; MOEBIUS_ADJ_INVERSE] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_matrix_mul integer_ring (A:mat2) g IN
        group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
    STRIP_TAC THENL
     [DISJ1_TAC THEN MATCH_MP_TAC SL2Z_ADJ_MUL_ID;
      DISJ2_TAC THEN MATCH_MP_TAC SL2Z_ADJ_MUL_NEG_ID] THEN
    ASM_REWRITE_TAC[]]);;

let FDOM_ORBIT_SET = prove
 (`!z. z IN upper_halfplane /\
       ~(z IN
         UNIONS
             (IMAGE (\g. IMAGE (fractional_linear g) fdom_edge)
              (group_carrier modular_group)))
       ==> ?h. h IN group_carrier modular_group /\
               {g | g IN group_carrier modular_group /\
                z IN IMAGE (fractional_linear g) modular_fundamental_domain} =
               {h, mat2_neg h}`,
  X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `z:complex` MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:mat2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `abs(Re(fractional_linear A z)) < &1 / &2 /\
      &1 < norm(fractional_linear A z)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `mat2_adj A`) THEN
    ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z; IN_IMAGE; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `fractional_linear A z`) THEN
    ASM_SIMP_TAC[MOEBIUS_ADJ_INVERSE] THEN
    REWRITE_TAC[fdom_edge; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `fractional_linear A z IN modular_fundamental_domain` THEN
    REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `mat2_adj A` THEN ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `g:mat2` THEN EQ_TAC THENL
   [STRIP_TAC THEN MATCH_MP_TAC FDOM_INTERIOR_ORBIT THEN
    EXISTS_TAC `z:complex` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[MAT2_NEG_IN_SL2Z; MAT2_ADJ_IN_SL2Z; IN_IMAGE;
                    MOEBIUS_NEG] THEN
    EXISTS_TAC `fractional_linear A z` THEN
    ASM_SIMP_TAC[MOEBIUS_ADJ_INVERSE]]);;

(* ------------------------------------------------------------------------- *)
(* The Petersson integrand and its behaviour under slashing.                 *)
(* ------------------------------------------------------------------------- *)

let MOEBIUS_ADJ_INVERSE_POS = prove
 (`!M z. &0 < ring_matrix_det integer_ring M /\ z IN upper_halfplane
         ==> fractional_linear (mat2_adj M) (fractional_linear M z) = z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(automorphy_factor M z = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[JFAC_NONZERO_UHP]; ALL_TAC] THEN
  SUBGOAL_THEN
  `~(Cx(real_of_int(ring_matrix_det integer_ring (M:mat2))) = Cx(&0))` MP_TAC
  THENL
   [REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq] THEN
    UNDISCH_TAC `&0 < ring_matrix_det integer_ring (M:mat2)` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`M:mat2`,`M:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; FRACTIONAL_LINEAR_MAT2; AUTOMORPHY_FACTOR_MAT2;
              mat2_adj; INTEGER_MATRIX_DET_MAT2] THEN
  REWRITE_TAC[int_sub_th; int_mul_th; int_neg_th; CX_SUB; CX_MUL; CX_NEG] THEN
  CONV_TAC COMPLEX_FIELD);;

let pet = new_definition
 `pet k (u:complex->complex) (v:complex->complex) z =
        u z * cnj(v z) * Cx(Im z pow k)`;;

let PET_CNJ = prove
 (`!k u v z. pet k u v z = cnj(pet k v u z)`,
  REWRITE_TAC[pet; CNJ_MUL; CNJ_CNJ; CNJ_CX] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let PET_SLASH_LEMMA = prove
 (`!M z. &0 < ring_matrix_det integer_ring M /\ z IN upper_halfplane
         ==> Cx(Im(fractional_linear M z)) *
             cnj(inv(automorphy_factor (mat2_adj M) (fractional_linear M z))) =
             Cx(Im z) / automorphy_factor M z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(automorphy_factor M z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[JFAC_NONZERO_UHP]; ALL_TAC] THEN
  SUBGOAL_THEN
  `~(Cx(real_of_int(ring_matrix_det integer_ring (M:mat2))) = Cx(&0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq] THEN
    UNDISCH_TAC `&0 < ring_matrix_det integer_ring (M:mat2)` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:mat2`; `z:complex`] JFAC_ADJ_MOEBIUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `automorphy_factor (mat2_adj M) (fractional_linear M z) =
    Cx(real_of_int(ring_matrix_det integer_ring M)) / automorphy_factor M z`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `automorphy_factor (mat2_adj M) (fractional_linear M z) *
         automorphy_factor M z =
      Cx(real_of_int(ring_matrix_det integer_ring M))` THEN
    UNDISCH_TAC `~(automorphy_factor M z = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[IM_FRACTIONAL_LINEAR; CX_DIV; CX_MUL; CX_POW; CNJ_INV; CNJ_DIV;
    CNJ_CX] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_CNJ] THEN
  SUBGOAL_THEN `~(cnj(automorphy_factor M z) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CNJ_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC `~(automorphy_factor M z = Cx(&0))` THEN
  UNDISCH_TAC
  `~(Cx(real_of_int(ring_matrix_det integer_ring (M:mat2))) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let PET_SLASH = prove
 (`!k M u v z.
        &0 < ring_matrix_det integer_ring M /\ z IN upper_halfplane
        ==> pet k (modular_slash (&k) M u) v z =
            pet k u (modular_slash (&k) (mat2_adj M) v)
                (fractional_linear M z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[pet; SLASH_APPLY] THEN
  ASM_SIMP_TAC[MOEBIUS_ADJ_INVERSE_POS] THEN
  MP_TAC(SPECL [`M:mat2`; `z:complex`] PET_SLASH_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\w:complex. w pow k`) THEN
  REWRITE_TAC[COMPLEX_POW_MUL; complex_div; CNJ_MUL; CNJ_POW; CX_POW;
              GSYM COMPLEX_POW_INV] THEN
  CONV_TAC COMPLEX_RING);;

let PET_SLASH_SL2Z = prove
 (`!k g u v z.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> pet k (modular_slash (&k) g u) (modular_slash (&k) g v) z =
            pet k u v (fractional_linear g z)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PET_SLASH; SL2Z_DET_POS] THEN
  REWRITE_TAC[pet] THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SLASH_SLASH_ADJ THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS]);;

(* ------------------------------------------------------------------------- *)
(* 1 / Im(z)^2 is integrable on the fundamental domain: substitute x + i/t   *)
(* on a bounded box.                                                         *)
(* ------------------------------------------------------------------------- *)

let PETBOUND_SLASH = prove
 (`!k u M beta.
        &0 < ring_matrix_det integer_ring beta /\
        (!z. z IN upper_halfplane ==> norm(u z) pow 2 * Im z pow k <= M)
        ==> !z. z IN upper_halfplane
            ==> norm(modular_slash (&k) beta u z) pow 2 * Im z pow k <= M`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `fractional_linear beta z`) THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SLASH_APPLY;
               IM_FRACTIONAL_LINEAR] THEN
  SUBGOAL_THEN `&0 < norm(automorphy_factor beta z)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_NORM_NZ; JFAC_NONZERO_UHP]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <=
      real_of_int(ring_matrix_det integer_ring (beta:mat2))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_le] THEN
    UNDISCH_TAC `&0 < ring_matrix_det integer_ring (beta:mat2)` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_POW] THEN
  REWRITE_TAC[REAL_POW_DIV; REAL_POW_MUL; REAL_POW_INV; REAL_POW_POW] THEN
  REWRITE_TAC[ARITH_RULE `k * 2 = 2 * k`] THEN
  SUBGOAL_THEN `&1 <=
      real_of_int(ring_matrix_det integer_ring (beta:mat2)) pow k` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(automorphy_factor beta z) pow (2 * k)` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Im z pow k` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN
    UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `norm(u(fractional_linear beta z):complex)` REAL_LE_POW_2) THEN
  SPEC_TAC(`norm(u(fractional_linear beta z):complex) pow 2`,`U:real`) THEN
  SPEC_TAC(`real_of_int(ring_matrix_det integer_ring (beta:mat2)) pow
           k`,`D:real`) THEN
  SPEC_TAC(`Im z pow k`,`Y:real`) THEN
  SPEC_TAC(`norm(automorphy_factor beta z) pow (2 * k)`,`Q:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN REWRITE_TAC[real_div] THEN
  MP_TAC(ISPECL [`(D:real) - &1`; `inv(Q:real) * U * Y`] REAL_LE_MUL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]];
    ASM_REAL_ARITH_TAC]);;

let PET_NORM_BOUND = prove
 (`!k u v Mu Mv z.
        z IN upper_halfplane /\ norm(u z) pow 2 * Im z pow k <= Mu /\
        norm(v z) pow 2 * Im z pow k <= Mv
        ==> norm(pet k u v z) <= (Mu + Mv) / &2`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[pet; COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN `&0 <= Im z pow k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN
    UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  MP_TAC(ISPECL [`(norm((u:complex->complex) (z:complex)) -
                   norm((v:complex->complex) z)) pow 2`;
                 `Im z pow k`] REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC);;

let PET_CONTINUOUS_ON = prove
 (`!k u v. u continuous_on upper_halfplane /\ v continuous_on upper_halfplane
           ==> (\z. pet k u v z / Cx(Im z pow 2)) continuous_on
               upper_halfplane`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[pet; CX_POW] THEN
  SUBGOAL_THEN `(\z. Cx(Im z)) continuous_on upper_halfplane` ASSUME_TAC THENL
   [SUBGOAL_THEN `(\z. Cx(Im z)) = Cx o Im` SUBST1_TAC THENL
     [REWRITE_TAC[o_DEF]; REWRITE_TAC[CONTINUOUS_ON_CX_IM]];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\z. cnj((v:complex->complex) z)) = cnj o v`
      SUBST1_TAC THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      ASM_REWRITE_TAC[CONTINUOUS_ON_CNJ];
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_UPPER_HALFPLANE; COMPLEX_POW_EQ_0; CX_INJ] THEN
    REAL_ARITH_TAC]);;

let PET_INTEGRABLE_FDOM = prove
 (`!k u v Mu Mv.
        u continuous_on upper_halfplane /\ v continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> norm(u z) pow 2 * Im z pow k <= Mu) /\
        (!z. z IN upper_halfplane ==> norm(v z) pow 2 * Im z pow k <= Mv)
        ==> (\z. pet k u v z / Cx(Im z pow 2)) absolutely_integrable_on
            modular_fundamental_domain`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `\z. ((Mu + Mv) / &2) % lift(inv(Im z pow 2))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    REWRITE_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[PET_CONTINUOUS_ON;
                 MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
    MATCH_MP_TAC INTEGRABLE_CMUL THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:complex) IN upper_halfplane` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE; SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[DROP_CMUL; LIFT_DROP; COMPLEX_NORM_DIV; COMPLEX_NORM_CX] THEN
    REWRITE_TAC[REAL_ABS_POW; REAL_POW2_ABS; real_div] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM real_div] THEN MATCH_MP_TAC PET_NORM_BOUND THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2]]]);;

(* ------------------------------------------------------------------------- *)
(* The Petersson inner product on S_k(SL2(Z)).                               *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_PET = prove
 (`!k f g. petersson_product (&k) f g =
     integral modular_fundamental_domain (\z. pet k f g z / Cx(Im z pow 2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[petersson_product; pet] THEN
  MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[modular_fundamental_domain; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ZPOW_SUB; REAL_LT_IMP_NZ; REAL_ZPOW_NUM; CX_DIV] THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC]);;

let PETERSSON_EQ = prove
 (`!k f f' g g'.
        (!z. z IN upper_halfplane ==> f' z = f z) /\
            (!z. z IN upper_halfplane ==> g' z = g z)
        ==> petersson_product (&k) f' g' = petersson_product (&k) f g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PETERSSON_PRODUCT_PET] THEN
  MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:complex) IN upper_halfplane` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE; SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[pet]);;

let PET_SELF = prove
 (`!k f z. pet k f f z / Cx(Im z pow 2) =
           Cx((norm(f z) pow 2 * Im z pow k) / Im z pow 2)`,
  REWRITE_TAC[pet; COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ; CX_DIV; CX_MUL;
              CX_POW]);;

let PET_SELF_POS = prove
 (`!k (f:complex->real^N) z.
        z IN upper_halfplane
            ==> &0 <= (norm(f z) pow 2 * Im z pow k) / Im z pow 2`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Finite families of fundamental sets.                                      *)
(* ------------------------------------------------------------------------- *)

let INT_ENTIRE_CANCEL = prove
 (`!x y:int. ~(x = &0) ==> x * y = &0 ==> y = &0`,
  MESON_TAC[INT_ENTIRE]);;

let MAT2_MUL_LCANCEL = prove
 (`!A (B:mat2) C. ~(ring_matrix_det integer_ring A = &0) /\
  ring_matrix_mul integer_ring A B = ring_matrix_mul integer_ring A C
      ==> B = C`,
  REWRITE_TAC[FORALL_MAT2; INTEGER_MATRIX_MUL_MAT2; INTEGER_MATRIX_DET_MAT2;
              MAT2_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  ONCE_REWRITE_TAC[GSYM INT_SUB_0] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP INT_ENTIRE_CANCEL) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING);;

let MAT2_MUL_RCANCEL = prove
 (`!A (B:mat2) C. ~(ring_matrix_det integer_ring A = &0) /\
  ring_matrix_mul integer_ring B A = ring_matrix_mul integer_ring C A
      ==> B = C`,
  REWRITE_TAC[FORALL_MAT2; INTEGER_MATRIX_MUL_MAT2; INTEGER_MATRIX_DET_MAT2;
              MAT2_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  ONCE_REWRITE_TAC[GSYM INT_SUB_0] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP INT_ENTIRE_CANCEL) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING);;

let IMAGE_MOEBIUS_MUL = prove
 (`!A B s. &0 < ring_matrix_det integer_ring A /\
  &0 < ring_matrix_det integer_ring B /\ s SUBSET upper_halfplane
           ==> IMAGE (fractional_linear A) (IMAGE (fractional_linear B) s) =
               IMAGE (fractional_linear (ring_matrix_mul integer_ring A B)) s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:A. x IN s ==> (f:B->C)((g:A->B) x) = h x)
     ==> IMAGE f (IMAGE g s) = IMAGE h s`) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
  ASM_SIMP_TAC[INT_ARITH `&0 < x:int ==> ~(x = &0)`] THEN ASM SET_TAC[]);;

let IN_IMAGE_MOEBIUS_POS = prove
 (`!M s z. &0 < ring_matrix_det integer_ring M /\ s SUBSET upper_halfplane /\
  z IN upper_halfplane
           ==>
           (z IN IMAGE (fractional_linear M) s
            <=> fractional_linear (mat2_adj M) z IN s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(w:complex) IN upper_halfplane` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[MOEBIUS_ADJ_INVERSE_POS]];
    DISCH_TAC THEN EXISTS_TAC `fractional_linear (mat2_adj M) z` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`mat2_adj M`; `z:complex`] MOEBIUS_ADJ_INVERSE_POS) THEN
    ASM_REWRITE_TAC[MAT2_DET_ADJ; MAT2_ADJ_ADJ] THEN MESON_TAC[]]);;

let COUNT_LE_GEN = prove
 (`!P m n. FINITE {i | P i} /\ CARD {i | P i} <= m
           ==> CARD {i | i IN 0..n /\ P i} <= m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `CARD {i | (P:num->bool) i}` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN SET_TAC[]);;

let COUNT_INTEGRAL_LIMIT_GEN = prove
 (`!f:complex->complex D (A:num->complex->bool) m.
        f absolutely_integrable_on D /\ lebesgue_measurable D /\
        (!i. lebesgue_measurable(A i)) /\
        (?N. negligible N /\
             !z. z IN D DIFF N
                 ==> FINITE {i | z IN A i} /\ CARD {i | z IN A i} <= m)
        ==> (!i. f absolutely_integrable_on (D INTER A i)) /\
            (\z. Cx(&(CARD {i | z IN A i})) * f z) integrable_on D /\
            ((\n. vsum(0..n) (\i. integral (D INTER A i) f)) -->
             integral D (\z. Cx(&(CARD {i | z IN A i})) * f z)) sequentially`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `N:complex->bool`
      STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!i. (f:complex->complex) absolutely_integrable_on
        (D INTER (A:num->complex->bool) i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    EXISTS_TAC `D:complex->bool` THEN
    ASM_SIMP_TAC[LEBESGUE_MEASURABLE_INTER; INTER_SUBSET];
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `E = D DIFF N:complex->bool` THEN
  SUBGOAL_THEN `negligible(D DIFF E UNION E DIFF D:complex->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `N:complex->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "E" THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. integral (D INTER (A:num->complex->bool) i) (f:complex->complex) =
        integral E (\z. if z IN A i then f z else vec 0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[INTEGRAL_RESTRICT_INTER] THEN
    MATCH_MP_TAC INTEGRAL_SPIKE_SET THEN
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `D DIFF E UNION E DIFF D:complex->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral D (\z. Cx(&(CARD {i | z IN (A:num->complex->bool) i})) *
                    (f:complex->complex) z) =
    integral E (\z. Cx(&(CARD {i | z IN A i})) * f z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_SPIKE_SET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:complex->complex) absolutely_integrable_on E`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] ABSOLUTELY_INTEGRABLE_SPIKE_SET) THEN
    EXISTS_TAC `D:complex->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (\z. if z IN (A:num->complex->bool) i then (f:complex->complex) z
             else vec 0) integrable_on E`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[INTEGRABLE_RESTRICT_INTER] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    EXISTS_TAC `E:complex->bool` THEN ASM_REWRITE_TAC[INTER_SUBSET] THEN
    MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "E" THEN MATCH_MP_TAC LEBESGUE_MEASURABLE_DIFF THEN
    ASM_SIMP_TAC[NEGLIGIBLE_IMP_LEBESGUE_MEASURABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. vsum(0..n)
          (\i. integral E (\z. if z IN (A:num->complex->bool) i
                               then (f:complex->complex) z else vec 0)) =
        integral E (\z. Cx(&(CARD {i | i IN 0..n /\ z IN A i})) * f z)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) INTEGRAL_VSUM o lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
    SIMP_TAC[VSUM_INDICATOR; FINITE_NUMSEG; COMPLEX_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (\z. Cx(&(CARD {i | i IN 0..n /\ z IN (A:num->complex->bool) i})) *
             (f:complex->complex) z) =
        (\z. vsum(0..n) (\i. if z IN A i then f z else vec 0))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
    SIMP_TAC[VSUM_INDICATOR; FINITE_NUMSEG; COMPLEX_CMUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n z. Cx(&(CARD {i | i IN 0..n /\ z IN (A:num->complex->bool) i})) *
           (f:complex->complex) z`;
    `\z. Cx(&(CARD {i | z IN (A:num->complex->bool) i})) *
         (f:complex->complex) z`;
    `\z. lift(&m * norm((f:complex->complex) z))`;
    `E:complex->bool`] DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INTEGRABLE_VSUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG];
      REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`n:num`; `z:complex`] THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; LIFT_DROP;
                  REAL_ABS_NUM] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[NORM_POS_LE; REAL_OF_NUM_LE] THEN
      MATCH_MP_TAC COUNT_LE_GEN THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(z:complex) IN E` THEN EXPAND_TAC "E" THEN SET_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN MATCH_MP_TAC
        LIM_EVENTUALLY THEN
      SUBGOAL_THEN `FINITE {i | (z:complex) IN (A:num->complex->bool) i}`
      MP_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ANTS_TAC THENL
         [UNDISCH_TAC `(z:complex) IN E` THEN EXPAND_TAC "E" THEN SET_TAC[];
          SIMP_TAC[]];
        DISCH_THEN(MP_TAC o MATCH_MP COUNT_EVENTUALLY o
          C CONJ (REFL `CARD {i | (z:complex) IN (A:num->complex->bool) i}`))
        THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
        SIMP_TAC[]]];
    MATCH_MP_TAC(TAUT `(a ==> c) ==> a /\ b ==> c /\ b`) THEN
    MATCH_MP_TAC INTEGRABLE_SPIKE_SET THEN
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `D DIFF E UNION E DIFF D:complex->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

let fundfam = new_definition
 `fundfam m (G:mat2->bool) (J:A->bool) (D:A->complex->bool) <=>
        FINITE J /\
        (!j. j IN J ==> D j SUBSET upper_halfplane /\ lebesgue_measurable(D j))
            /\
        ?N. negligible N /\
            !z. z IN upper_halfplane DIFF N
                ==> (!j. j IN J
                         ==> FINITE {g | g IN G /\
                                         z IN
                                             IMAGE (fractional_linear g)
                                                 (D j)}) /\
                    nsum J (\j. CARD {g | g IN G /\
                                          z IN
                                              IMAGE (fractional_linear g)
                                                  (D j)}) = m`;;

let TILE_SWAP = prove
 (`!g h D E.
        g IN group_carrier modular_group /\ D SUBSET upper_halfplane /\
            lebesgue_measurable D /\
        E SUBSET upper_halfplane /\ lebesgue_measurable E /\
        (!z. z IN upper_halfplane
         ==> h(fractional_linear (mat2_adj g) z) = h z) /\
        (\z. h z / Cx(Im z pow 2)) absolutely_integrable_on D
        ==> integral (E INTER IMAGE (fractional_linear (mat2_adj g)) D)
                     (\z. h z / Cx(Im z pow 2)) =
            integral (D INTER IMAGE (fractional_linear g) E)
                     (\z. h z / Cx(Im z pow 2))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `R = D INTER IMAGE (fractional_linear g) E` THEN
  SUBGOAL_THEN `R SUBSET upper_halfplane /\
      lebesgue_measurable R` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN CONJ_TAC THENL
     [UNDISCH_TAC `(D:complex->bool) SUBSET upper_halfplane` THEN SET_TAC[];
      MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_MOEBIUS_IMAGE THEN
      ASM_SIMP_TAC[SL2Z_DET_POS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mat2_adj g`; `h:complex->complex`; `R:complex->bool`;
                 `integral R (\z. h z / Cx(Im z pow 2))`]
    MOEBIUS_HYPERBOLIC_INTEGRAL) THEN
  SUBGOAL_THEN
   `IMAGE (fractional_linear (mat2_adj g)) R =
       E INTER IMAGE (fractional_linear (mat2_adj g)) D`
  SUBST1_TAC THENL
   [EXPAND_TAC "R" THEN GEN_REWRITE_TAC RAND_CONV [INTER_COMM] THEN
    MATCH_MP_TAC MOEBIUS_IMAGE_INTER_ADJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MAT2_DET_ADJ; SL2Z_DET_POS]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> r`) THEN
  SUBGOAL_THEN
   `!z. z IN R ==> h(fractional_linear (mat2_adj g) z) / Cx(Im z pow 2) =
                   h z / Cx(Im z pow 2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(z:complex) IN R` THEN
    UNDISCH_TAC `(R:complex->bool) SUBSET upper_halfplane` THEN SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
    EXISTS_TAC `\z. h z / Cx(Im z pow 2)` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    EXISTS_TAC `D:complex->bool` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "R" THEN SET_TAC[];
    MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[]]);;

let FAMILY_LIMIT = prove
 (`!e m (L:B->bool) E D h.
     (!l. e l IN group_carrier modular_group) /\
         (!l l'. e l = e l' ==> l = l') /\
     fundfam m (IMAGE e (:num)) L E /\
     D SUBSET upper_halfplane /\ lebesgue_measurable D /\
     (\z. h z / Cx(Im z pow 2)) absolutely_integrable_on D
     ==> ((\n. vsum L (\i. vsum(0..n)
                 (\l. integral (D INTER IMAGE (fractional_linear (e l)) (E i))
                               (\z. h z / Cx(Im z pow 2)))))
          --> Cx(&m) * integral D (\z. h z / Cx(Im z pow 2))) sequentially`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fundfam] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z i. z IN upper_halfplane DIFF N /\ (i:B) IN L
          ==> FINITE {g | g IN IMAGE (e:num->mat2) (:num) /\
                          z IN
                              IMAGE (fractional_linear g)
                                  ((E:B->complex->bool) i)} /\
              CARD {g | g IN IMAGE e (:num) /\
                        z IN IMAGE (fractional_linear g) (E i)} <= m`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `i:B`) (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\j. CARD {g | g IN IMAGE (e:num->mat2) (:num) /\
                     z IN
                         IMAGE (fractional_linear g)
                             ((E:B->complex->bool) j)}`;
      `L:B->bool`; `i:B`] NSUM_DELETE) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z i. z IN upper_halfplane DIFF N /\ (i:B) IN L
          ==> FINITE {l | z IN IMAGE (fractional_linear ((e:num->mat2) l))
                                     ((E:B->complex->bool) i)} /\
              CARD {l | z IN IMAGE (fractional_linear (e l)) (E i)} =
              CARD
                  {g | g IN IMAGE e (:num) /\
                   z IN IMAGE (fractional_linear g) (E i)}`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`z:complex`; `i:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `{g | g IN IMAGE e (:num) /\
           z IN IMAGE (fractional_linear g) ((E:B->complex->bool) i)} =
      IMAGE (e:num->mat2) {l | z IN IMAGE (fractional_linear (e l)) (E i)}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`e:num->mat2`;
                   `{l | z IN IMAGE (fractional_linear ((e:num->mat2) l))
                                    ((E:B->complex->bool) i)}`]
      FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (i:B) IN L
        ==> ((\n. vsum(0..n)
               (\l. integral
                (D INTER IMAGE (fractional_linear ((e:num->mat2) l))
                                              ((E:B->complex->bool) i))
                             (\z. h z / Cx(Im z pow 2)))) -->
             integral D
              (\z. Cx(&(CARD {l | z IN IMAGE (fractional_linear (e l)) (E i)}))
               *
                             h z / Cx(Im z pow 2))) sequentially /\
            (\z. Cx(&(CARD {l | z IN IMAGE (fractional_linear (e l)) (E i)})) *
                 h z / Cx(Im z pow 2)) integrable_on D`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\z. h z / Cx(Im z pow 2)`; `D:complex->bool`;
                   `\l. IMAGE (fractional_linear ((e:num->mat2) l))
                              ((E:B->complex->bool) i)`; `m:num`]
      COUNT_INTEGRAL_LIMIT_GEN) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `l:num` THEN
         MATCH_MP_TAC LEBESGUE_MEASURABLE_MOEBIUS_IMAGE THEN
        ASM_SIMP_TAC[SL2Z_DET_POS];
        EXISTS_TAC `N:complex->bool` THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(z:complex) IN upper_halfplane DIFF N` ASSUME_TAC THENL
         [UNDISCH_TAC `(z:complex) IN D DIFF N` THEN
          UNDISCH_TAC `(D:complex->bool) SUBSET upper_halfplane` THEN
          SET_TAC[];
          ASM_SIMP_TAC[]]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`sequentially`;
    `\i n. vsum(0..n)
             (\l. integral (D INTER IMAGE (fractional_linear ((e:num->mat2) l))
                                            ((E:B->complex->bool) i))
                           (\z. h z / Cx(Im z pow 2)))`;
    `\i. integral D
        (\z. Cx(&(CARD {l | z IN IMAGE (fractional_linear ((e:num->mat2) l))
                                                  ((E:B->complex->bool) i)})) *
                         h z / Cx(Im z pow 2))`;
    `L:B->bool`] LIM_VSUM) THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) INTEGRAL_VSUM o lhand o snd) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM INTEGRAL_COMPLEX_LMUL;
               ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  MATCH_MP_TAC INTEGRAL_SPIKE THEN EXISTS_TAC `N:complex->bool` THEN
  ASM_REWRITE_TAC[IN_DIFF] THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:complex) IN upper_halfplane DIFF N` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; VSUM_CX; GSYM REAL_OF_NUM_SUM]);;

let FAMILY_TILING = prove
 (`!G m (J:A->bool) D (L:B->bool) E h.
        G SUBSET group_carrier modular_group /\ INFINITE G /\
            (!g. g IN G ==> mat2_adj g IN G) /\
        ~(m = 0) /\ fundfam m G J D /\ fundfam m G L E /\
        (!g z. g IN G /\ z IN upper_halfplane
         ==> h(fractional_linear g z) = h z) /\
        (!j. j IN J
             ==> (\z. h z / Cx(Im z pow 2)) absolutely_integrable_on D j) /\
        (!i. i IN L
             ==> (\z. h z / Cx(Im z pow 2)) absolutely_integrable_on E i)
        ==> vsum J (\j. integral (D j) (\z. h z / Cx(Im z pow 2))) =
            vsum L (\i. integral (E i) (\z. h z / Cx(Im z pow 2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `G:mat2->bool` COUNTABLE_AS_INJECTIVE_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COUNTABLE_SUBSET THEN
    EXISTS_TAC `(:mat2)` THEN REWRITE_TAC[COUNTABLE_MAT2_UNIV; SUBSET_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->mat2`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `!l. (e:num->mat2) l IN
      group_carrier modular_group` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (e:num->mat2) (:num) SUBSET
    group_carrier modular_group` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!l. mat2_adj((e:num->mat2) l) IN IMAGE e (:num)`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\l. mat2_adj((e:num->mat2) l)) (:num) = IMAGE e (:num)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `g:mat2` THEN
    EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `x:num` SUBST1_TAC) THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:num` o
        check (fun th -> is_forall(concl th) &&
                         can (find_term ((=) `mat2_adj`)) (concl th) &&
                         not(can (find_term ((=) `upper_halfplane`))
                             (concl th)) &&
                         not(is_imp(snd(strip_forall(concl th)))))) THEN
      REWRITE_TAC[IN_IMAGE; IN_UNIV];
      FIRST_X_ASSUM(MP_TAC o SPEC `x:num` o
        check (fun th -> is_forall(concl th) &&
                         can (find_term ((=) `mat2_adj`)) (concl th) &&
                         not(can (find_term ((=) `upper_halfplane`))
                             (concl th)) &&
                         not(is_imp(snd(strip_forall(concl th)))))) THEN
      REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
      DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN EXISTS_TAC `j:num` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[MAT2_ADJ_ADJ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!l l'. mat2_adj((e:num->mat2) l) = mat2_adj(e l') ==> l = l')`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `mat2_adj`) THEN
    REWRITE_TAC[MAT2_ADJ_ADJ] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!l. mat2_adj((e:num->mat2) l) IN
      group_carrier modular_group` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(J:A->bool) /\ FINITE(L:B->bool) /\
    (!j. j IN J ==> (D:A->complex->bool) j SUBSET upper_halfplane /\
                    lebesgue_measurable(D j)) /\
    (!i. i IN L ==> (E:B->complex->bool) i SUBSET upper_halfplane /\
                    lebesgue_measurable(E i))`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fundfam] o
      check (fun th -> can (find_term (fun t -> is_const t &&
                                       fst(dest_const t) = "fundfam"))
                           (concl th)))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. vsum J (\j. vsum L (\i. vsum(0..n)
          (\l. integral ((D:A->complex->bool) j INTER
                         IMAGE (fractional_linear ((e:num->mat2) l))
                               ((E:B->complex->bool) i))
                        (\z. h z / Cx(Im z pow 2)))))) -->
     vsum J (\j. Cx(&m) * integral (D j) (\z. h z / Cx(Im z pow 2))))
    sequentially`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LIM_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC FAMILY_LIMIT THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. vsum L (\i. vsum J (\j. vsum(0..n)
          (\l. integral ((E:B->complex->bool) i INTER
                         IMAGE (fractional_linear (mat2_adj((e:num->mat2) l)))
                               ((D:A->complex->bool) j))
                        (\z. h z / Cx(Im z pow 2)))))) -->
     vsum L (\i. Cx(&m) * integral (E i) (\z. h z / Cx(Im z pow 2))))
    sequentially`
  MP_TAC THENL
   [MATCH_MP_TAC LIM_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\l. mat2_adj((e:num->mat2) l)`; `m:num`;
                   `J:A->bool`; `D:A->complex->bool`;
                   `(E:B->complex->bool) i`; `h:complex->complex`]
      FAMILY_LIMIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. vsum L (\i. vsum J (\j. vsum(0..n)
          (\l. integral ((E:B->complex->bool) i INTER
                         IMAGE (fractional_linear (mat2_adj((e:num->mat2) l)))
                               ((D:A->complex->bool) j))
                        (\z. h z / Cx(Im z pow 2))))) =
        vsum J (\j. vsum L (\i. vsum(0..n)
          (\l. integral (D j INTER IMAGE (fractional_linear (e l)) (E i))
                        (\z. h z / Cx(Im z pow 2)))))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC TILE_SWAP THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`sequentially`;
    `\n. vsum J (\j. vsum L (\i. vsum(0..n)
          (\l. integral ((D:A->complex->bool) j INTER
                         IMAGE (fractional_linear ((e:num->mat2) l))
                               ((E:B->complex->bool) i))
                        (\z. h z / Cx(Im z pow 2)))))`;
    `vsum J (\j. Cx(&m) *
                 integral ((D:A->complex->bool) j)
                   (\z. h z / Cx(Im z pow 2)))`;
    `vsum L (\i. Cx(&m) *
                 integral ((E:B->complex->bool) i)
                   (\z. h z / Cx(Im z pow 2)))`]
   LIM_UNIQUE) THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; COMPLEX_EQ_MUL_LCANCEL; CX_INJ;
               REAL_OF_NUM_EQ]);;

let MAT2_MUL_RCANCEL_EQ = prove
 (`!A (B:mat2) C. ~(ring_matrix_det integer_ring A = &0)
  ==>
  (ring_matrix_mul integer_ring B A = ring_matrix_mul integer_ring C A
   <=> B = C)`,
  MESON_TAC[MAT2_MUL_RCANCEL]);;

let FUNDFAM_CONJ = prove
 (`!m G H (J:A->bool) D beta.
        fundfam m G J D /\ &0 < ring_matrix_det integer_ring beta /\
        G SUBSET group_carrier modular_group /\
            H SUBSET group_carrier modular_group /\
        (!h. h IN H
         ==> ?g. g IN G /\
             ring_matrix_mul integer_ring h beta =
                 ring_matrix_mul integer_ring beta g) /\
        (!g. g IN G
         ==> ?h. h IN H /\
             ring_matrix_mul integer_ring h beta =
                 ring_matrix_mul integer_ring beta g)
        ==> fundfam m H J (\j. IMAGE (fractional_linear beta) (D j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fundfam] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:A` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SUBSET];
      MATCH_MP_TAC LEBESGUE_MEASURABLE_MOEBIUS_IMAGE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (fractional_linear beta) (N INTER upper_halfplane)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NEGLIGIBLE_DIFFERENTIABLE_IMAGE_NEGLIGIBLE THEN
    REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `N:complex->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET];
      MATCH_MP_TAC MOEBIUS_DIFFERENTIABLE_ON THEN
      ASM_REWRITE_TAC[INTER_SUBSET]];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
  ABBREV_TAC `w = fractional_linear (mat2_adj beta) z` THEN
  SUBGOAL_THEN `(w:complex) IN upper_halfplane /\
      fractional_linear beta w = z` STRIP_ASSUME_TAC
  THENL
   [EXPAND_TAC "w" THEN CONJ_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[MAT2_DET_ADJ];
      MP_TAC(SPECL [`mat2_adj beta`; `z:complex`] MOEBIUS_ADJ_INVERSE_POS) THEN
      ASM_REWRITE_TAC[MAT2_DET_ADJ; MAT2_ADJ_ADJ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((w:complex) IN N)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~((z:complex) IN
        IMAGE (fractional_linear beta) (N INTER upper_halfplane))` THEN
    REWRITE_TAC[IN_IMAGE; IN_INTER] THEN EXISTS_TAC `w:complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:complex` o check
   (fun th -> is_forall(concl th) &&
              can (find_term ((=) `upper_halfplane`)) (concl th) &&
              can (find_term (fun t -> is_const t &&
                                       fst(dest_const t) = "nsum"))
                  (concl th))) THEN
  ASM_REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
  ABBREV_TAC
   `(bconj:mat2->mat2) = \g. @h. h IN H /\
       ring_matrix_mul integer_ring h beta =
           ring_matrix_mul integer_ring beta g` THEN
  SUBGOAL_THEN
   `!g. g IN G ==> (bconj:mat2->mat2) g IN H /\
                   ring_matrix_mul integer_ring (bconj g) beta =
                       ring_matrix_mul integer_ring beta g`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN EXPAND_TAC "bconj" THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_matrix_det integer_ring (beta:mat2) = &0)` ASSUME_TAC
  THENL
   [UNDISCH_TAC `&0 < ring_matrix_det integer_ring (beta:mat2)` THEN
    INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> {h | h IN H /\
                 z IN
                     IMAGE (fractional_linear h)
                         (IMAGE (fractional_linear beta) (D j))} =
            IMAGE (bconj:mat2->mat2)
                  {g | g IN G /\
                       w IN
                           IMAGE (fractional_linear g)
                               ((D:A->complex->bool) j)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `j:A` o check
     (fun th -> is_forall(concl th) &&
                can (find_term ((=) `upper_halfplane`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `!h g. h IN H /\ g IN G /\
         ring_matrix_mul integer_ring h beta =
             ring_matrix_mul integer_ring beta g
            ==>
            (z IN IMAGE (fractional_linear h) (IMAGE (fractional_linear beta)
                   ((D:A->complex->bool) j)) <=>
                 w IN IMAGE (fractional_linear g) (D j))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `h IN group_carrier modular_group /\
          g IN group_carrier modular_group` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `(h:mat2) IN H` THEN
          UNDISCH_TAC `(H:mat2->bool) SUBSET group_carrier modular_group` THEN
          SET_TAC[];
          UNDISCH_TAC `(g:mat2) IN G` THEN
          UNDISCH_TAC `(G:mat2->bool) SUBSET group_carrier modular_group` THEN
          SET_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[IMAGE_MOEBIUS_MUL; SL2Z_DET_POS] THEN
      ASM_SIMP_TAC[GSYM IMAGE_MOEBIUS_MUL; SL2Z_DET_POS] THEN
      SUBGOAL_THEN `IMAGE (fractional_linear g) ((D:A->complex->bool) j) SUBSET
          upper_halfplane`
      ASSUME_TAC THENL
       [MATCH_MP_TAC MOEBIUS_SL2Z_IMAGE_UHP THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(SPECL
             [`beta:mat2`; `IMAGE (fractional_linear g)
              ((D:A->complex->bool) j)`;
                    `z:complex`] IN_IMAGE_MOEBIUS_POS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `h:mat2` THEN
    GEN_REWRITE_TAC RAND_CONV [IN_IMAGE] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `h:mat2` o check
       (fun th -> is_forall(concl th) &&
                  rand(lhand(snd(dest_forall(concl th)))) = `H:mat2->bool` &&
                  is_exists(rand(snd(dest_forall(concl th)))))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:mat2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `g:mat2` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MAT2_MUL_RCANCEL THEN
        EXISTS_TAC `beta:mat2` THEN ASM_SIMP_TAC[];
        FIRST_ASSUM(MP_TAC o SPECL [`h:mat2`; `g:mat2`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> ASM_REWRITE_TAC[GSYM th])]];
      DISCH_THEN(X_CHOOSE_THEN `g:mat2` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `g:mat2` o check
       (fun th -> is_forall(concl th) &&
                  can (find_term ((=) `bconj:mat2->mat2`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`(bconj:mat2->mat2) g`; `g:mat2`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> FINITE {h | h IN H /\
                        z IN
                            IMAGE (fractional_linear h)
                                (IMAGE (fractional_linear beta) (D j))} /\
            CARD {h | h IN H /\
                      z IN
                          IMAGE (fractional_linear h)
                              (IMAGE (fractional_linear beta) (D j))} =
            CARD {g | g IN G /\
                      w IN
                          IMAGE (fractional_linear g)
                              ((D:A->complex->bool) j)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MAT2_MUL_LCANCEL THEN EXISTS_TAC `beta:mat2` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring beta x =
         ring_matrix_mul integer_ring ((bconj:mat2->mat2) x) beta /\
      ring_matrix_mul integer_ring beta y =
          ring_matrix_mul integer_ring (bconj y) beta`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Gamma^0(N), coset representatives for Gamma0(p), and hecke_matrices p.    *)
(* ------------------------------------------------------------------------- *)

let MAT2_MUL_ADJ_GAMMA0 = prove
 (`!N g h. g IN congruence_subgroup_0 N /\ h IN congruence_subgroup_0 N
           ==> ring_matrix_mul integer_ring (mat2_adj g) h IN
               congruence_subgroup_0 N`,
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; mat2_adj;
              INTEGER_MATRIX_MUL_MAT2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING;
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE]);;

let GAMMA0_NEG = prove
 (`!N g. g IN congruence_subgroup_0 N
  ==> mat2_neg g IN congruence_subgroup_0 N`,
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; mat2_neg] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INTEGER_RULE `(a:int) divides --x <=> a divides x`] THEN
  REWRITE_TAC[INT_ARITH `--a * --d - --b * --c:int = a * d - b * c`]);;

let HNF_PRIME = prove
 (`!p. prime p
  ==> hecke_matrices p = ring_mat2 (&p) (&0) (&0) (&1) INSERT upmats p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_HECKE_MATRICES; IN_INSERT; IN_UPMATS] THEN
  X_GEN_TAC `M:mat2` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
      (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `a = 1 \/ a = p` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `prime p` THEN REWRITE_TAC[prime] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      UNDISCH_TAC `a * d = p:num` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC NUMBER_RULE;
      DISJ2_TAC THEN EXISTS_TAC `b:num` THEN
      UNDISCH_TAC `a * d = p:num` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
      DISJ1_TAC THEN
      SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
       [UNDISCH_TAC `a * d = p:num` THEN ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `p = p * 1`] THEN
        ASM_REWRITE_TAC[EQ_MULT_LCANCEL];
        ALL_TAC] THEN
      SUBGOAL_THEN `b = 0` SUBST_ALL_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]];
    STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`p:num`; `0`; `1`] THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; ARITH];
      MAP_EVERY EXISTS_TAC [`1`; `b:num`; `p:num`] THEN
      ASM_REWRITE_TAC[MULT_CLAUSES]]]);;

let PET_TRANSFER = prove
 (`!M (u0:complex->complex) (v0:complex->complex) D.
        &0 < ring_matrix_det integer_ring M /\ D SUBSET upper_halfplane /\
            lebesgue_measurable D /\
        (!z. z IN upper_halfplane ==> u0 z = v0(fractional_linear M z)) /\
        (\z. u0 z / Cx(Im z pow 2)) absolutely_integrable_on D
        ==> (\z. v0 z / Cx(Im z pow 2))
            absolutely_integrable_on IMAGE (fractional_linear M) D /\
            integral (IMAGE (fractional_linear M) D)
                (\z. v0 z / Cx(Im z pow 2)) =
            integral D (\z. u0 z / Cx(Im z pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`M:mat2`; `v0:complex->complex`; `D:complex->bool`;
                 `integral D (\z. (u0:complex->complex) z / Cx(Im z pow 2))`]
    MOEBIUS_HYPERBOLIC_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!z. z IN D
       ==> (v0:complex->complex)(fractional_linear M z) / Cx(Im z pow 2) =
                   (u0:complex->complex) z / Cx(Im z pow 2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(z:complex) IN D` THEN
    UNDISCH_TAC `(D:complex->bool) SUBSET upper_halfplane` THEN SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
    EXISTS_TAC `\z. (u0:complex->complex) z / Cx(Im z pow 2)` THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Every T_n is self-adjoint on S_k(SL2(Z)).                                 *)
(* ------------------------------------------------------------------------- *)

let HECKE_1 = prove
 (`!k f z. hecke 1 k f z = f z`,
  REWRITE_TAC[hecke; HECKE_MATRICES_1; VSUM_SING; SLASH_ID; COMPLEX_POW_ONE;
              COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Linear dependence of more than d vectors in C^d, and of cusp forms.       *)
(* ------------------------------------------------------------------------- *)

let LIN_DEP = prove
 (`!d (J:A->bool) (v:A->num->complex).
        FINITE J /\ d < CARD J
        ==> ?c. (?j. j IN J /\ ~(c j = Cx(&0))) /\
                !n. n < d ==> vsum J (\j. c j * v j n) = Cx(&0)`,
  INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `?j:A. j IN J` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MEMBER_NOT_EMPTY] THEN DISCH_TAC THEN
      UNDISCH_TAC `0 < CARD(J:A->bool)` THEN
      ASM_REWRITE_TAC[CARD_CLAUSES; LT_REFL];
      ALL_TAC] THEN
    EXISTS_TAC `\j:A. Cx(&1)` THEN REWRITE_TAC[LT] THEN
    EXISTS_TAC `j:A` THEN ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH];
    ALL_TAC] THEN
  ASM_CASES_TAC `!j:A. j IN J ==> (v:A->num->complex) j d = Cx(&0)` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`J:A->bool`; `v:A->num->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A->complex` THEN
    STRIP_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[LT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `j0:A` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(J:A->bool) DELETE j0`;
    `\j n. (v:A->num->complex) j n - v j d / v j0 d * v j0 n`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->complex` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `j1:A` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  ABBREV_TAC `S = vsum ((J:A->bool) DELETE j0)
                       (\j. (c:A->complex) j * (v:A->num->complex) j d)` THEN
  EXISTS_TAC `\j. if j = j0 then --S / (v:A->num->complex) j0 d
                  else (c:A->complex) j` THEN
  CONJ_TAC THENL
   [EXISTS_TAC `j1:A` THEN
    UNDISCH_TAC `(j1:A) IN J DELETE j0` THEN SIMP_TAC[IN_DELETE] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. vsum J (\j. (if j = j0 then --S / (v:A->num->complex) j0 d
                     else (c:A->complex) j) * v j n) =
        vsum (J DELETE j0) (\j. c j * (v j n - v j d / v j0 d * v j0 n))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `J = (j0:A) INSERT (J DELETE j0)`
    (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th])
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_CLAUSES; FINITE_DELETE; IN_DELETE] THEN
    SUBGOAL_THEN
     `vsum (J DELETE j0) (\j. (if j = j0 then --S / (v:A->num->complex) j0 d
                               else (c:A->complex) j) * v j n) =
      vsum (J DELETE j0) (\j. c j * v j n)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_DELETE]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
    ASM_SIMP_TAC[VSUM_SUB; FINITE_DELETE] THEN
    REWRITE_TAC[COMPLEX_FIELD
     `c * x / y * z:complex = (c * x) * (z / y)`] THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_DELETE] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((v:A->num->complex) j0 d = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[LT] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `~((v:A->num->complex) j0 d = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o
      check (is_imp o snd o dest_forall o concl)) THEN
    ASM_REWRITE_TAC[]]);;

let CUSP_FORM_ZERO = prove
 (`!k G. cusp_form k G (\z. Cx(&0))`,
  REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; SLASH_0; HOLOMORPHIC_ON_CONST;
              COMPLEX_MUL_RZERO; LIM_NULL_AT_IM_POSINFINITY; COMPLEX_NORM_0]
              THEN
  MESON_TAC[REAL_LT_IMP_LE]);;

let CUSP_FORM_VSUM = prove
 (`!k G (f:A->complex->complex) c J.
        FINITE J /\ (!j. j IN J ==> cusp_form k G (f j))
        ==> cusp_form k G (\z. vsum J (\j. c j * f j z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`J:A->bool`,`J:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; IN_INSERT; COMPLEX_VEC_0; CUSP_FORM_ZERO] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORM_ADD THEN
  ASM_SIMP_TAC[CUSP_FORM_CMUL; ETA_AX]);;

let MODULAR_FORM_VSUM = prove
 (`!k G (f:A->complex->complex) c J.
        FINITE J /\ (!j. j IN J ==> modular_form k G (f j))
        ==> modular_form k G (\z. vsum J (\j. c j * f j z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`J:A->bool`,`J:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; IN_INSERT; COMPLEX_VEC_0; CUSP_FORM_ZERO;
           CUSP_FORM_IMP_MODULAR_FORM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_ADD THEN
  ASM_SIMP_TAC[MODULAR_FORM_CMUL; ETA_AX]);;

let SUMS_VSUM_FAMILY_COMPLEX = prove
 (`!(f:A->num->complex) l J s.
        FINITE J /\ (!j. j IN J ==> (f j sums l j) s)
        ==> ((\n. vsum J (\j. f j n)) sums vsum J l) s`,
  (* FLT/mf_hecke.ml *)
  MATCH_ACCEPT_TAC SUMS_VSUM_FAMILY);;

(* ------------------------------------------------------------------------- *)
(* Linearity of T_n, and an eigenvector of one Hecke operator.               *)
(* ------------------------------------------------------------------------- *)

let HECKE_LINEAR = prove
 (`!n k a b f g.
        ~(n = 0)
        ==> hecke n k (\z. a * f z + b * g z) =
            \z. a * hecke n k f z + b * hecke n k g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; hecke; SLASH_APPLY] THEN
  X_GEN_TAC `z:complex` THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD; FINITE_HECKE_MATRICES]
  THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let HECKE_ZERO = prove
 (`!n k. hecke n k (\z. Cx(&0)) = \z. Cx(&0)`,
  REWRITE_TAC[FUN_EQ_THM; hecke; SLASH_APPLY; COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]);;

let HECKE_VSUM = prove
 (`!n k (u:A->complex->complex) c J.
        ~(n = 0) /\ FINITE J
        ==> hecke n k (\z. vsum J (\j. c j * u j z)) =
            \z. vsum J (\j. c j * hecke n k (u j) z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`J:A->bool`,`J:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; HECKE_ZERO] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. (c:A->complex) x * (u:A->complex->complex) x z +
         vsum s (\j. c j * u j z)) =
    (\z. c x * u x z + Cx(&1) * (\z. vsum s (\j. c j * u j z)) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_LID]; ALL_TAC] THEN
  ASM_SIMP_TAC[HECKE_LINEAR; ETA_AX] THEN
  REWRITE_TAC[COMPLEX_MUL_LID]);;

let HECKE_UHP_EQ = prove
 (`!n k f g z.
        ~(n = 0) /\ (!w. w IN upper_halfplane ==> f w = g w) /\
            z IN upper_halfplane
        ==> hecke n k f z = hecke n k g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hecke] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC SLASH_UHP_EQ THEN
  ASM_MESON_TAC[HNF_DET_POS]);;

let VSUM_SHIFT_DOWN = prove
 (`!(b:num->complex) u M.
        vsum(0..SUC M) (\i. (if i = 0 then Cx(&0) else b(i - 1)) * u i) =
        vsum(0..M) (\i. b i * u(i + 1))`,
  REPEAT GEN_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_CLAUSES_LEFT o lhand o snd) THEN
  REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
  REWRITE_TAC[ARITH_RULE `SUC M = M + 1`; VSUM_OFFSET] THEN
  REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB]);;

let POLY_FACTOR_COEFFS = prove
 (`!c a M.
        vsum(0..SUC M) (\i. c i * a pow i) = Cx(&0)
        ==> ?b. !i. i <= SUC M
                    ==> c i = (if i = 0 then Cx(&0) else b(i - 1)) -
                              a * (if i <= M then b i else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP COMPLEX_POLYFUN_LINEAR_FACTOR_ROOT) THEN
  REWRITE_TAC[SUC_SUB1] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num->complex`) THEN
  EXISTS_TAC `b:num->complex` THEN
  MP_TAC(ISPECL
   [`SUC M`;
    `\i. (c:num->complex) i -
         ((if i = 0 then Cx(&0) else b(i - 1)) -
          a * (if i <= M then b i else Cx(&0)))`] COMPLEX_POLYFUN_EQ_0) THEN
  REWRITE_TAC[IN_NUMSEG; LE_0; COMPLEX_SUB_0] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  X_GEN_TAC `z:complex` THEN
  SUBGOAL_THEN
   `vsum(0..SUC M) (\i. (if i = 0 then Cx(&0) else b(i - 1)) * z pow i) =
    z * vsum(0..M) (\i. b i * z pow i)`
  ASSUME_TAC THENL
   [SIMP_TAC[VSUM_SHIFT_DOWN; GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum(0..SUC M) (\i. (if i <= M then b i else Cx(&0)) * z pow i) =
    vsum(0..M) (\i. b i * z pow i)`
  ASSUME_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0; ARITH_RULE `~(SUC M <= M)`;
                COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_NUMSEG];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_SUB_RDISTRIB; GSYM COMPLEX_MUL_ASSOC] THEN
  ASM_SIMP_TAC[VSUM_SUB; FINITE_NUMSEG; VSUM_COMPLEX_LMUL] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* A simultaneous eigenvector of all T_n in an invariant subspace.           *)
(* ------------------------------------------------------------------------- *)

let HECKE_CMUL = prove
 (`!n k c f. ~(n = 0) ==> hecke n k (\z. c * f z) = \z. c * hecke n k f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; hecke; SLASH_APPLY] THEN
  X_GEN_TAC `z:complex` THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_HECKE_MATRICES] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Abstract spaces of functions on the upper half-plane with an inner        *)
(* product.                                                                  *)
(* ------------------------------------------------------------------------- *)

let fspace = new_definition
 `fspace (S:(complex->complex)->bool) <=>
        (\z. Cx(&0)) IN S /\
        (!f g a b. f IN S /\ g IN S ==> (\z. a * f z + b * g z) IN S) /\
        (!f g. f IN S /\ (!z. z IN upper_halfplane ==> g z = f z)
         ==> g IN S)`;;

let iprod = new_definition
 `iprod (S:(complex->complex)->bool)
        (P:(complex->complex)->(complex->complex)->complex) <=>
        (!f g h a b.
           f IN S /\ g IN S /\ h IN S
           ==> P (\z. a * f z + b * g z) h = a * P f h + b * P g h) /\
        (!f g. f IN S /\ g IN S ==> P g f = cnj(P f g)) /\
        (!f g h. f IN S /\ g IN S /\ (!z. z IN upper_halfplane ==> h z = f z)
                 ==> P h g = P f g) /\
        (!f. f IN S /\ P f f = Cx(&0) ==> !z. z IN upper_halfplane
         ==> f z = Cx(&0))`;;

let fdimle = new_definition
 `fdimle d (S:(complex->complex)->bool) <=>
        ?crd:(complex->complex)->num->complex.
          (!f g a b. f IN S /\ g IN S
                     ==> crd (\z. a * f z + b * g z) =
                         (\n. a * crd f n + b * crd g n)) /\
          (!f. f IN S /\ (!n. n < d ==> crd f n = Cx(&0))
               ==> !z. z IN upper_halfplane ==> f z = Cx(&0))`;;

let FSPACE_0 = prove
 (`!S. fspace S ==> (\z. Cx(&0)) IN S`,
  SIMP_TAC[fspace]);;

let FSPACE_LINEAR = prove
 (`!S f g a b. fspace S /\ f IN S /\ g IN S ==> (\z. a * f z + b * g z) IN S`,
  SIMP_TAC[fspace]);;

let FSPACE_UHP = prove
 (`!S f g. fspace S /\ f IN S /\ (!z. z IN upper_halfplane ==> g z = f z)
  ==> g IN S`,
  REWRITE_TAC[fspace] THEN MESON_TAC[]);;

let FSPACE_CMUL = prove
 (`!S c f. fspace S /\ f IN S ==> (\z. c * f z) IN S`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. c * (f:complex->complex) z) =
    (\z. c * f z + Cx(&0) * f z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC FSPACE_LINEAR THEN ASM_REWRITE_TAC[]]);;

let FSPACE_VSUM = prove
 (`!S (u:A->complex->complex) c J.
        fspace S /\ FINITE J /\ (!j. j IN J ==> u j IN S)
        ==> (\z. vsum J (\j. c j * u j z)) IN S`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[fspace])
    MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`J:A->bool`,`J:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; IN_INSERT; COMPLEX_VEC_0] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. (c:A->complex) x * (u:A->complex->complex) x z +
         vsum s (\j. c j * u j z)) =
    (\z. c x * u x z + Cx(&1) * (\z. vsum s (\j. c j * u j z)) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_LID]; ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
    length(fst(strip_forall(concl th))) = 4)) THEN
  ASM_SIMP_TAC[ETA_AX]);;

let IPROD_LINEAR = prove
 (`!S P f g h a b.
        iprod S P /\ f IN S /\ g IN S /\ h IN S
        ==> P (\z. a * f z + b * g z) h = a * P f h + b * P g h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[iprod] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MATCH_MP_TAC o CONJUNCT1) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;

let IPROD_CNJ = prove
 (`!S P f g. iprod S P /\ f IN S /\ g IN S ==> P g f = cnj(P f g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[iprod] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2)
    STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;

let IPROD_UHP_LEFT = prove
 (`!S P f g h. iprod S P /\ f IN S /\ g IN S /\
               (!z. z IN upper_halfplane ==> h z = f z)
               ==> P h g = P f g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[iprod] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;

let IPROD_DEFINITE = prove
 (`!S P f. iprod S P /\ f IN S /\ P f f = Cx(&0)
           ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[iprod] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;

let IPROD_SELF_NONZERO = prove
 (`!S P f. iprod S P /\ f IN S /\ ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
           ==> ~(P f f = Cx(&0))`,
  MESON_TAC[IPROD_DEFINITE]);;

let IPROD_CMUL_LEFT = prove
 (`!S P c f g. fspace S /\ iprod S P /\ f IN S /\ g IN S
               ==> P (\z. c * f z) g = c * P f g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. c * (f:complex->complex) z) =
    (\z. c * f z + Cx(&0) * f z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                 `P:(complex->complex)->(complex->complex)->complex`;
                 `f:complex->complex`; `f:complex->complex`;
                 `g:complex->complex`; `c:complex`; `Cx(&0)`]
    IPROD_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING);;

let IPROD_ZERO_LEFT = prove
 (`!S P f g. fspace S /\ iprod S P /\ f IN S /\ g IN S /\
             (!z. z IN upper_halfplane ==> f z = Cx(&0))
             ==> P f g = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `(P:(complex->complex)->(complex->complex)->complex)
      (\z. Cx(&0) * f z) g` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC IPROD_UHP_LEFT THEN
    EXISTS_TAC `S:(complex->complex)->bool` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
    MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                   `P:(complex->complex)->(complex->complex)->complex`;
                   `Cx(&0)`; `f:complex->complex`; `g:complex->complex`]
      IPROD_CMUL_LEFT) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO]]);;

let FDIMLE_CRD_VSUM = prove
 (`!S (crd:(complex->complex)->num->complex) (u:A->complex->complex) c J.
        fspace S /\
        (!f g a b. f IN S /\ g IN S
                   ==> crd (\z. a * f z + b * g z) =
                       (\n. a * crd f n + b * crd g n)) /\
        FINITE J /\ (!j. j IN J ==> u j IN S)
        ==> crd (\z. vsum J (\j. c j * u j z)) =
            (\n. vsum J (\j. c j * crd (u j) n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`J:A->bool`,`J:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`\z:complex. Cx(&0)`; `\z:complex. Cx(&0)`;
                                `Cx(&0)`; `Cx(&0)`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FSPACE_0];
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; IN_INSERT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\z. (c:A->complex) x * (u:A->complex->complex) x z +
         vsum s (\j. c j * u j z)) =
    (\z. c x * u x z + Cx(&1) * (\z. vsum s (\j. c j * u j z)) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_LID]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`(u:A->complex->complex) x`;
    `\z. vsum s (\j. (c:A->complex) j * (u:A->complex->complex) j z)`;
    `(c:A->complex) x`; `Cx(&1)`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC FSPACE_VSUM THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(crd:(complex->complex)->num->complex)
      (\z. vsum s (\j. (c:A->complex) j * (u:A->complex->complex) j z)) =
    (\n. vsum s (\j. c j * crd (u j) n))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID]);;

let FDIMLE_LIN_DEP = prove
 (`!d S (u:A->complex->complex) J.
        fspace S /\ fdimle d S /\ FINITE J /\ d < CARD J /\
        (!j. j IN J ==> u j IN S)
        ==> ?c. (?j. j IN J /\ ~(c j = Cx(&0))) /\
                !z. z IN upper_halfplane
                    ==> vsum J (\j. c j * u j z) = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fdimle] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `crd:(complex->complex)->num->complex` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`d:num`; `J:A->bool`;
                 `\j n. (crd:(complex->complex)->num->complex)
                          ((u:A->complex->complex) j) n`] LIN_DEP) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:A->complex` THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    can (find_term ((=) `upper_halfplane`)) (concl th))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FSPACE_VSUM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                 `crd:(complex->complex)->num->complex`;
                 `u:A->complex->complex`; `c:A->complex`; `J:A->bool`]
    FDIMLE_CRD_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

let IPROD_VSUM_LEFT = prove
 (`!S P (u:A->complex->complex) c J g.
        fspace S /\ iprod S P /\ FINITE J /\ (!j. j IN J ==> u j IN S) /\
        g IN S
        ==> P (\z. vsum J (\j. c j * u j z)) g = vsum J (\j. c j * P (u j) g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e ==> f <=>
                    a /\ b /\ e ==> c ==> d ==> f`] THEN
  STRIP_TAC THEN SPEC_TAC(`J:A->bool`,`J:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IPROD_ZERO_LEFT THEN
    EXISTS_TAC `S:(complex->complex)->bool` THEN
    ASM_SIMP_TAC[FSPACE_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; IN_INSERT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\z. (c:A->complex) x * (u:A->complex->complex) x z +
         vsum s (\j. c j * u j z)) =
    (\z. c x * u x z + Cx(&1) * (\z. vsum s (\j. c j * u j z)) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_LID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                 `P:(complex->complex)->(complex->complex)->complex`;
                 `(u:A->complex->complex) x`;
                 `\z. vsum s (\j. (c:A->complex) j *
                                  (u:A->complex->complex) j z)`;
                 `g:complex->complex`; `(c:A->complex) x`; `Cx(&1)`]
    IPROD_LINEAR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC FSPACE_VSUM THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `P (\z. vsum s (\j. (c:A->complex) j * (u:A->complex->complex) j z))
      (g:complex->complex) =
    vsum s (\j. c j * P (u j) g)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID]);;

let FSPACE_VSUM_SET = prove
 (`!V G c. fspace V /\ FINITE G /\ G SUBSET V
           ==> (\z. vsum G (\f. c f * f z)) IN V`,
  REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:(complex->complex)->bool`; `\f:complex->complex. f`;
                 `c:(complex->complex)->complex`;
                 `G:(complex->complex)->bool`] FSPACE_VSUM) THEN
  ASM_SIMP_TAC[]);;

let IPROD_VSUM_SET_LEFT = prove
 (`!S P G c g.
        fspace S /\ iprod S P /\ FINITE G /\ G SUBSET S /\ g IN S
        ==> P (\z. vsum G (\f. c f * f z)) g = vsum G (\f. c f * P f g)`,
  REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                 `P:(complex->complex)->(complex->complex)->complex`;
                 `\f:complex->complex. f`; `c:(complex->complex)->complex`;
                 `G:(complex->complex)->bool`; `g:complex->complex`]
    IPROD_VSUM_LEFT) THEN
  ASM_SIMP_TAC[]);;

let iorth = new_definition
 `iorth (P:(complex->complex)->(complex->complex)->complex) V G <=>
        FINITE G /\ G SUBSET V /\
        (!f. f IN G ==> ~(!z. z IN upper_halfplane ==> f z = Cx(&0))) /\
        (!f g. f IN G /\ g IN G /\ ~(f = g) ==> P f g = Cx(&0))`;;

let IORTH_SING = prove
 (`!P V f. f IN V /\ ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
  ==> iorth P V {f}`,
  REWRITE_TAC[iorth; FINITE_SING; SING_SUBSET; IN_SING] THEN MESON_TAC[]);;

let IORTH_MONO = prove
 (`!P V W G. iorth P V G /\ V SUBSET W ==> iorth P W G`,
  REWRITE_TAC[iorth] THEN SMT_TAC[SUBSET_TRANS]);;

let IORTH_INDEPENDENT = prove
 (`!S P V G c.
        fspace S /\ iprod S P /\ V SUBSET S /\ iorth P V G /\
        (!z. z IN upper_halfplane ==> vsum G (\g. c g * g z) = Cx(&0))
        ==> !g. g IN G ==> c g = Cx(&0)`,
  REWRITE_TAC[iorth] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `g0:complex->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(G:(complex->complex)->bool) SUBSET S` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `(g0:complex->complex) IN S` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                 `P:(complex->complex)->(complex->complex)->complex`;
                 `G:(complex->complex)->bool`;
                 `c:(complex->complex)->complex`; `g0:complex->complex`]
    IPROD_VSUM_SET_LEFT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(P:(complex->complex)->(complex->complex)->complex)
      (\z. vsum G (\f. (c:(complex->complex)->complex) f * f z)) g0 =
    Cx(&0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IPROD_ZERO_LEFT THEN
    EXISTS_TAC `S:(complex->complex)->bool` THEN
    ASM_SIMP_TAC[FSPACE_VSUM_SET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum G (\f. (c:(complex->complex)->complex) f *
                (P:(complex->complex)->(complex->complex)->complex) f g0) =
    vsum G (\f. if f = g0 then c g0 * P g0 g0 else vec 0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `f:complex->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VSUM_DELTA; COMPLEX_VEC_0] THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                 `P:(complex->complex)->(complex->complex)->complex`;
                 `g0:complex->complex`] IPROD_SELF_NONZERO) THEN
  ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

let IORTH_CARD_LE = prove
 (`!d S P V G.
        fspace S /\ iprod S P /\ fdimle d S /\ V SUBSET S /\ iorth P V G
        ==> CARD G <= d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(G:(complex->complex)->bool) /\ G SUBSET S`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[iorth; SUBSET_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`d:num`; `S:(complex->complex)->bool`;
                 `\f:complex->complex. f`; `G:(complex->complex)->bool`]
    FDIMLE_LIN_DEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(complex->complex)->complex` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `g0:complex->complex` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                 `P:(complex->complex)->(complex->complex)->complex`;
                 `V:(complex->complex)->bool`; `G:(complex->complex)->bool`;
                 `c:(complex->complex)->complex`] IORTH_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let IORTH_PROJECTION = prove
 (`!S P V G g.
        fspace S /\ iprod S P /\ fspace V /\ V SUBSET S /\ iorth P V G /\
        g IN V
        ==> (\z. g z - vsum G (\f. P g f / P f f * f z)) IN V /\
            !f0. f0 IN G
                 ==> P (\z. g z - vsum G (\f. P g f / P f f * f z)) f0 =
                     Cx(&0)`,
  REWRITE_TAC[iorth] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(G:(complex->complex)->bool) SUBSET S` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `!f:complex->complex. f IN G ==> f IN S` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:complex->complex) IN S` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `Q = \z. vsum G (\f. (P:(complex->complex)->(complex->complex)->complex)
                          g f / P f f * f z)` THEN
  SUBGOAL_THEN `(Q:complex->complex) IN V /\ Q IN S` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN CONJ_TAC THEN MATCH_MP_TAC FSPACE_VSUM_SET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. (g:complex->complex) z -
         vsum G (\f. (P:(complex->complex)->(complex->complex)->complex)
                       g f / P f f * f z)) =
    (\z. Cx(&1) * g z + --Cx(&1) * Q z)`
  SUBST1_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FSPACE_LINEAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `f0:complex->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f0:complex->complex) IN S` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                 `P:(complex->complex)->(complex->complex)->complex`;
                 `g:complex->complex`; `Q:complex->complex`;
                 `f0:complex->complex`; `Cx(&1)`; `--Cx(&1)`]
    IPROD_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(P:(complex->complex)->(complex->complex)->complex) Q f0 = P g f0`
  SUBST1_TAC THENL
   [EXPAND_TAC "Q" THEN
    MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                   `P:(complex->complex)->(complex->complex)->complex`;
                   `G:(complex->complex)->bool`;
                   `\f. (P:(complex->complex)->(complex->complex)->complex)
                          g f / P f f`;
                   `f0:complex->complex`] IPROD_VSUM_SET_LEFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `vsum G (\f. (P:(complex->complex)->(complex->complex)->complex)
                    g f / P f f * P f f0) =
      vsum G (\f. if f = f0 then P g f0 / P f0 f0 * P f0 f0 else vec 0)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `f:complex->complex` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[VSUM_DELTA] THEN
    MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                   `P:(complex->complex)->(complex->complex)->complex`;
                   `f0:complex->complex`] IPROD_SELF_NONZERO) THEN
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_FIELD;
    CONV_TAC COMPLEX_RING]);;

let IORTH_INSERT = prove
 (`!S P V G g.
        fspace S /\ iprod S P /\ V SUBSET S /\ iorth P V G /\ g IN V /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
        (!f. f IN G ==> P g f = Cx(&0))
        ==> ~(g IN G) /\ iorth P V (g INSERT G)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[iorth] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!f:complex->complex. f IN G ==> f IN S` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:complex->complex) IN S` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~((g:complex->complex) IN G)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                   `P:(complex->complex)->(complex->complex)->complex`;
                   `g:complex->complex`] IPROD_SELF_NONZERO) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET; FORALL_IN_INSERT] THEN
  REWRITE_TAC[IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`f1:complex->complex`; `f2:complex->complex`] THEN
  ASM_CASES_TAC `f1:complex->complex = g` THEN
  ASM_CASES_TAC `f2:complex->complex = g` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                 `P:(complex->complex)->(complex->complex)->complex`;
                 `g:complex->complex`; `f1:complex->complex`] IPROD_CNJ) THEN
  ASM_SIMP_TAC[CNJ_CX]);;

(* ------------------------------------------------------------------------- *)
(* Commuting families of operators on a space of functions.                  *)
(* ------------------------------------------------------------------------- *)

let opfam = new_definition
 `opfam (S:(complex->complex)->bool) (Q:A->bool)
        (Tn:A->(complex->complex)->complex->complex) <=>
        (!i f. i IN Q /\ f IN S ==> Tn i f IN S) /\
        (!i f g a b z.
           i IN Q /\ f IN S /\ g IN S /\ z IN upper_halfplane
           ==> Tn i (\w. a * f w + b * g w) z = a * Tn i f z + b * Tn i g z) /\
        (!i f g z.
           i IN Q /\ f IN S /\ (!w. w IN upper_halfplane ==> g w = f w) /\
               z IN upper_halfplane
           ==> Tn i g z = Tn i f z) /\
        (!i j f z.
           i IN Q /\ j IN Q /\ f IN S /\ z IN upper_halfplane
           ==> Tn i (Tn j f) z = Tn j (Tn i f) z)`;;

let OPFAM_IN = prove
 (`!S Q (Tn:A->(complex->complex)->complex->complex) i f.
        opfam S Q Tn /\ i IN Q /\ f IN S ==> Tn i f IN S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[opfam] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MATCH_MP_TAC o CONJUNCT1) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;

let OPFAM_LINEAR = prove
 (`!S Q (Tn:A->(complex->complex)->complex->complex) i f g a b z.
        opfam S Q Tn /\ i IN Q /\ f IN S /\ g IN S /\ z IN upper_halfplane
        ==> Tn i (\w. a * f w + b * g w) z = a * Tn i f z + b * Tn i g z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[opfam] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2)
    STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;

let OPFAM_UHP = prove
 (`!S Q (Tn:A->(complex->complex)->complex->complex) i f g z.
        opfam S Q Tn /\ i IN Q /\ f IN S /\
            (!w. w IN upper_halfplane ==> g w = f w) /\
        z IN upper_halfplane
        ==> Tn i g z = Tn i f z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[opfam] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;

let OPFAM_COMMUTE = prove
 (`!S Q (Tn:A->(complex->complex)->complex->complex) i j f z.
        opfam S Q Tn /\ i IN Q /\ j IN Q /\ f IN S /\ z IN upper_halfplane
        ==> Tn i (Tn j f) z = Tn j (Tn i f) z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[opfam] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;

let OPFAM_ZERO = prove
 (`!S Q (Tn:A->(complex->complex)->complex->complex) i z.
        fspace S /\ opfam S Q Tn /\ i IN Q /\ z IN upper_halfplane
        ==> Tn i (\w. Cx(&0)) z = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\w:complex. Cx(&0)) =
    (\w. Cx(&0) * (\w. Cx(&0)) w + Cx(&0) * (\w. Cx(&0)) w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`; `Q:A->bool`;
                 `Tn:A->(complex->complex)->complex->complex`; `i:A`;
                 `\w:complex. Cx(&0)`; `\w:complex. Cx(&0)`;
                 `Cx(&0)`; `Cx(&0)`; `z:complex`] OPFAM_LINEAR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FSPACE_0]; DISCH_THEN SUBST1_TAC THEN CONV_TAC
     COMPLEX_RING]);;

let OPFAM_CMUL = prove
 (`!S Q (Tn:A->(complex->complex)->complex->complex) i c f z.
        fspace S /\ opfam S Q Tn /\ i IN Q /\ f IN S /\ z IN upper_halfplane
        ==> Tn i (\w. c * f w) z = c * Tn i f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. c * (f:complex->complex) w) =
    (\w. c * f w + Cx(&0) * f w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`; `Q:A->bool`;
                 `Tn:A->(complex->complex)->complex->complex`; `i:A`;
                 `f:complex->complex`; `f:complex->complex`;
                 `c:complex`; `Cx(&0)`; `z:complex`] OPFAM_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING);;

let OPFAM_VSUM = prove
 (`!S Q (Tn:A->(complex->complex)->complex->complex) i
    (u:B->complex->complex) c J z.
        fspace S /\ opfam S Q Tn /\ i IN Q /\ z IN upper_halfplane /\
        FINITE J /\ (!j. j IN J ==> u j IN S)
        ==> Tn i (\w. vsum J (\j. c j * u j w)) z =
            vsum J (\j. c j * Tn i (u j) z)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f ==> g <=>
                    a /\ b /\ c /\ d ==> e ==> f ==> g`] THEN
  STRIP_TAC THEN SPEC_TAC(`J:B->bool`,`J:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC OPFAM_ZERO THEN
    MAP_EVERY EXISTS_TAC [`S:(complex->complex)->bool`; `Q:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `s:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; IN_INSERT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\w. (c:B->complex) x * (u:B->complex->complex) x w +
         vsum s (\j. c j * u j w)) =
    (\w. c x * u x w + Cx(&1) * (\w. vsum s (\j. c j * u j w)) w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_LID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`; `Q:A->bool`;
                 `Tn:A->(complex->complex)->complex->complex`; `i:A`;
                 `(u:B->complex->complex) x`;
                 `\w. vsum s (\j. (c:B->complex) j *
                                  (u:B->complex->complex) j w)`;
                 `(c:B->complex) x`; `Cx(&1)`; `z:complex`] OPFAM_LINEAR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC FSPACE_VSUM THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(Tn:A->(complex->complex)->complex->complex) i
      (\w. vsum s (\j. (c:B->complex) j * (u:B->complex->complex) j w)) z =
    vsum s (\j. c j * Tn i (u j) z)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID]);;

let ITER_IN = prove
 (`!V (h:A->A) f n. (!g. g IN V ==> h g IN V) /\ f IN V ==> ITER n h f IN V`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ITER]);;

let OP_POLY_FACTOR = prove
 (`!S Q (Tn:A->(complex->complex)->complex->complex) i f c b a M z.
        fspace S /\ opfam S Q Tn /\ i IN Q /\ f IN S /\ z IN upper_halfplane /\
        (!j. j <= SUC M
             ==> c j = (if j = 0 then Cx(&0) else b(j - 1)) -
                       a * (if j <= M then b j else Cx(&0)))
        ==> vsum(0..SUC M) (\j. c j * ITER j (Tn i) f z) =
            Tn i (\w. vsum(0..M) (\j. b j * ITER j (Tn i) f w)) z -
            a * vsum(0..M) (\j. b j * ITER j (Tn i) f z)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum(0..SUC M)
     (\j. ((if j = 0 then Cx(&0) else b(j - 1)) -
           a * (if j <= M then b j else Cx(&0))) *
          ITER j ((Tn:A->(complex->complex)->complex->complex) i) f z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[IN_NUMSEG]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_SUB_RDISTRIB; GSYM COMPLEX_MUL_ASSOC] THEN
  ASM_SIMP_TAC[VSUM_SUB; FINITE_NUMSEG; VSUM_COMPLEX_LMUL] THEN
  REWRITE_TAC[VSUM_SHIFT_DOWN] THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`; `Q:A->bool`;
                 `Tn:A->(complex->complex)->complex->complex`; `i:A`;
                 `\j. ITER j ((Tn:A->(complex->complex)->complex->complex) i)
                           f`;
                 `b:num->complex`; `0..M`; `z:complex`] OPFAM_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ITER_IN THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC OPFAM_IN THEN
    EXISTS_TAC `Q:A->bool` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM ADD1; ITER] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0; ARITH_RULE `~(SUC M <= M)`;
              COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
  MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_NUMSEG]);;

let OP_POLY_EIGEN = prove
 (`!S Q (Tn:A->(complex->complex)->complex->complex) i V f.
        fspace S /\ opfam S Q Tn /\ i IN Q /\ fspace V /\ V SUBSET S /\
        (!g. g IN V ==> Tn i g IN V) /\
        f IN V /\ ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
        ==> !N c. (?j. j <= N /\ ~(c j = Cx(&0))) /\
                  (!z. z IN upper_halfplane
                       ==> vsum(0..N) (\j. c j * ITER j (Tn i) f z) = Cx(&0))
                  ==> ?g lam. g IN V /\
                      ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
                              !z. z IN upper_halfplane
                                  ==> Tn i g z = lam * g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) IN S` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `c:num->complex` THEN
    REWRITE_TAC[LE; VSUM_SING_NUMSEG; ITER] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!z. z IN upper_halfplane ==> (f:complex->complex) z = Cx(&0)`
     (fun th -> ASM_MESON_TAC[th]) THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o check
      (fun th -> is_forall(concl th) &&
                 type_of(fst(dest_forall(concl th))) = `:complex`)) THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `c:num->complex` THEN
  ASM_CASES_TAC `(c:num->complex)(SUC N) = Cx(&0)` THENL
   [STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `c:num->complex`) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `j <= SUC N` THEN REWRITE_TAC[LE] THEN STRIP_TAC THEN
      ASM_MESON_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
      ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0; COMPLEX_MUL_LZERO;
                      COMPLEX_ADD_RID]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`c:num->complex`; `SUC N`] FTA) THEN ANTS_TAC THENL
   [DISJ2_TAC THEN DISCH_THEN(MP_TAC o SPEC `SUC N`) THEN
    ASM_REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
    DISCH_THEN(X_CHOOSE_TAC `a:complex`)] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP POLY_FACTOR_COEFFS) THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num->complex`) THEN
  ABBREV_TAC
   `g = \w. vsum(0..N)
              (\j. b j * ITER j ((Tn:A->(complex->complex)->complex->complex)
                                   i) f w)` THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> (Tn:A->(complex->complex)->complex->complex) i g z =
            a * (g:complex->complex) z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`S:(complex->complex)->bool`; `Q:A->bool`;
                   `Tn:A->(complex->complex)->complex->complex`; `i:A`;
                   `f:complex->complex`; `c:num->complex`;
                   `b:num->complex`; `a:complex`; `N:num`; `z:complex`]
      OP_POLY_FACTOR) THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `!z. z IN upper_halfplane
      ==> (g:complex->complex) z = Cx(&0)` THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`g:complex->complex`; `a:complex`] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "g" THEN
    MATCH_MP_TAC FSPACE_VSUM THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; ETA_AX] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ITER_IN THEN ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:num->complex` o
    check (is_forall o concl)) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [EXISTS_TAC `N:num` THEN REWRITE_TAC[LE_REFL] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC N` o check
      (fun th -> is_forall(concl th) &&
                 can (find_term ((=) `b:num->complex`)) (concl th))) THEN
    REWRITE_TAC[LE_REFL; NOT_SUC; SUC_SUB1; ARITH_RULE `~(SUC N <= N)`;
                COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO] THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o check
      (fun th -> can (find_term ((=) `g:complex->complex`)) (concl th) &&
                 not(can (find_term
                   ((=) `Tn:A->(complex->complex)->complex->complex`))
                   (concl th)))) THEN
    EXPAND_TAC "g" THEN ASM_REWRITE_TAC[]]);;

let OP_EIGENVECTOR_EXISTS = prove
 (`!d S Q (Tn:A->(complex->complex)->complex->complex) i V.
        fspace S /\ fdimle d S /\ opfam S Q Tn /\ i IN Q /\
        fspace V /\ V SUBSET S /\ (!g. g IN V ==> Tn i g IN V) /\
        (?f. f IN V /\ ~(!z. z IN upper_halfplane ==> f z = Cx(&0)))
        ==> ?g lam. g IN V /\ ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
                    !z. z IN upper_halfplane ==> Tn i g z = lam * g z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f /\ g /\ h ==> k <=>
                    h ==> a /\ b /\ c /\ d /\ e /\ f /\ g ==> k`] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. ITER j ((Tn:A->(complex->complex)->complex->complex) i) f IN V`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC ITER_IN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`d:num`; `S:(complex->complex)->bool`;
                 `\j. ITER j ((Tn:A->(complex->complex)->complex->complex) i)
                           f`;
                 `0..d`] FDIMLE_LIN_DEP) THEN
  REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; SUB_0;
              ARITH_RULE `m < m + 1`] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`; `Q:A->bool`;
                 `Tn:A->(complex->complex)->complex->complex`; `i:A`;
                 `V:(complex->complex)->bool`; `f:complex->complex`]
    OP_POLY_EIGEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`d:num`; `c:num->complex`] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `j:num` THEN
  UNDISCH_TAC `j IN 0..d` THEN SIMP_TAC[IN_NUMSEG] THEN
  ASM_REWRITE_TAC[]);;

let EIGENSPACE_FSPACE = prove
 (`!S Q (Tn:A->(complex->complex)->complex->complex) i V lam.
        fspace S /\ opfam S Q Tn /\ i IN Q /\ fspace V /\ V SUBSET S
        ==> fspace
            {g | g IN V /\ !z. z IN upper_halfplane ==> Tn i g z = lam * g z}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!g:complex->complex. g IN V ==> g IN S` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[fspace; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FSPACE_0 THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    MATCH_MP_TAC OPFAM_ZERO THEN
    MAP_EVERY EXISTS_TAC [`S:(complex->complex)->bool`; `Q:A->bool`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`f1:complex->complex`; `f2:complex->complex`;
                         `a:complex`; `b:complex`] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FSPACE_LINEAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`S:(complex->complex)->bool`; `Q:A->bool`;
                   `Tn:A->(complex->complex)->complex->complex`; `i:A`;
                   `f1:complex->complex`; `f2:complex->complex`;
                   `a:complex`; `b:complex`; `z:complex`] OPFAM_LINEAR) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    MAP_EVERY X_GEN_TAC [`f1:complex->complex`; `f2:complex->complex`] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FSPACE_UHP THEN EXISTS_TAC `f1:complex->complex` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `(Tn:A->(complex->complex)->complex->complex) i f1 z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC OPFAM_UHP THEN
      MAP_EVERY EXISTS_TAC [`S:(complex->complex)->bool`; `Q:A->bool`] THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]]]);;

let EIGENSPACE_INVARIANT = prove
 (`!S Q (Tn:A->(complex->complex)->complex->complex) i j g lam z.
        fspace S /\ opfam S Q Tn /\ i IN Q /\ j IN Q /\ g IN S /\
        (!w. w IN upper_halfplane ==> Tn i g w = lam * g w) /\
            z IN upper_halfplane
        ==> Tn i (Tn j g) z = lam * Tn j g z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`; `Q:A->bool`;
                 `Tn:A->(complex->complex)->complex->complex`; `i:A`; `j:A`;
                 `g:complex->complex`; `z:complex`] OPFAM_COMMUTE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `(Tn:A->(complex->complex)->complex->complex) j (\w. lam * g w) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC OPFAM_UHP THEN
    MAP_EVERY EXISTS_TAC [`S:(complex->complex)->bool`; `Q:A->bool`] THEN
    ASM_SIMP_TAC[FSPACE_CMUL];
    MATCH_MP_TAC OPFAM_CMUL THEN
    MAP_EVERY EXISTS_TAC [`S:(complex->complex)->bool`; `Q:A->bool`] THEN
    ASM_REWRITE_TAC[]]);;

let OP_COMMON_EIGENVECTOR_BOUND = prove
 (`!d S P Q (Tn:A->(complex->complex)->complex->complex) m V.
        fspace S /\ iprod S P /\ fdimle d S /\ opfam S Q Tn /\
        fspace V /\ V SUBSET S /\ (!i g. i IN Q /\ g IN V ==> Tn i g IN V) /\
        (?f. f IN V /\ ~(!z. z IN upper_halfplane ==> f z = Cx(&0))) /\
        (!G. iorth P V G ==> CARD G <= m)
        ==> ?g. g IN V /\ ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
                !i. i IN Q ==> ?c. !z. z IN upper_halfplane
                    ==> Tn i g z = c * g z`,
  MAP_EVERY X_GEN_TAC
   [`d:num`; `S:(complex->complex)->bool`;
    `P:(complex->complex)->(complex->complex)->complex`; `Q:A->bool`;
    `Tn:A->(complex->complex)->complex->complex`] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `V:(complex->complex)->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `{f:complex->complex}`) THEN
    ASM_SIMP_TAC[IORTH_SING; CARD_SING; ARITH];
    ALL_TAC] THEN
  X_GEN_TAC `V:(complex->complex)->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `!i f. i IN Q /\ f IN V
          ==> ?c. !z. z IN upper_halfplane
                      ==> (Tn:A->(complex->complex)->complex->complex) i f z =
                          c * f z` THENL
   [EXISTS_TAC `f:complex->complex` THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  POP_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP;
    NOT_EXISTS_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:A` (X_CHOOSE_THEN `f0:complex->complex`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!g:complex->complex. g IN V ==> g IN S` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`d:num`; `S:(complex->complex)->bool`; `Q:A->bool`;
                 `Tn:A->(complex->complex)->complex->complex`; `i:A`;
                 `V:(complex->complex)->bool`] OP_EIGENVECTOR_EXISTS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` (X_CHOOSE_THEN `lam:complex`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `E = {g:complex->complex |
         g IN V /\
         !z. z IN upper_halfplane
             ==> (Tn:A->(complex->complex)->complex->complex) i g z =
                 lam * g z}` THEN
  SUBGOAL_THEN `fspace(E:(complex->complex)->bool) /\ E SUBSET V /\ E SUBSET S`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC EIGENSPACE_FSPACE THEN
      MAP_EVERY EXISTS_TAC [`S:(complex->complex)->bool`; `Q:A->bool`] THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[SUBSET; IN_ELIM_THM];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?g. g IN E /\ ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
        !i. i IN Q
            ==> ?c. !z. z IN upper_halfplane
                        ==> (Tn:A->(complex->complex)->complex->complex)
                              i g z =
                            c * g z`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `u:complex->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:complex->complex` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(E:(complex->complex)->bool) SUBSET V` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:A`; `g:complex->complex`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC EIGENSPACE_INVARIANT THEN
    MAP_EVERY EXISTS_TAC [`S:(complex->complex)->bool`; `Q:A->bool`] THEN
    ASM_SIMP_TAC[];
    EXISTS_TAC `h:complex->complex` THEN EXPAND_TAC "E" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `G:(complex->complex)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(G:(complex->complex)->bool) /\ G SUBSET E`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[iorth]; ALL_TAC] THEN
  SUBGOAL_THEN `iorth P V (G:(complex->complex)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC IORTH_MONO THEN EXISTS_TAC `E:(complex->complex)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                 `P:(complex->complex)->(complex->complex)->complex`;
                 `V:(complex->complex)->bool`; `G:(complex->complex)->bool`;
                 `f0:complex->complex`] IORTH_PROJECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `g = \z:complex. (f0:complex->complex) z -
        vsum G (\f:complex->complex.
                  (P:(complex->complex)->(complex->complex)->complex)
                    f0 f / P f f * f z)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
  `~(!z. z IN upper_halfplane ==> (g:complex->complex) z = Cx(&0))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `!c. ?z. z IN upper_halfplane /\
              ~((Tn:A->(complex->complex)->complex->complex) i f0 z =
                c * f0 z)` THEN
    DISCH_THEN(X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC o
      SPEC `lam:complex`) THEN
    UNDISCH_TAC
     `~((Tn:A->(complex->complex)->complex->complex) i f0 w =
        lam * f0 w)` THEN
    REWRITE_TAC[] THEN
    ABBREV_TAC
     `pr = \z:complex.
             vsum G (\f:complex->complex.
                       (P:(complex->complex)->(complex->complex)->complex)
                         f0 f / P f f * f z)` THEN
    SUBGOAL_THEN `!z. z IN upper_halfplane ==> (f0:complex->complex) z = pr z`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `g:complex->complex`)) (concl th))) THEN
      EXPAND_TAC "g" THEN EXPAND_TAC "pr" THEN
      ASM_REWRITE_TAC[COMPLEX_SUB_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(pr:complex->complex) IN E` ASSUME_TAC THENL
     [EXPAND_TAC "pr" THEN MATCH_MP_TAC FSPACE_VSUM_SET THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(Tn:A->(complex->complex)->complex->complex) i pr w` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC OPFAM_UHP THEN
      MAP_EVERY EXISTS_TAC [`S:(complex->complex)->bool`; `Q:A->bool`] THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    UNDISCH_TAC `(pr:complex->complex) IN E` THEN EXPAND_TAC "E" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `w:complex` o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                 `P:(complex->complex)->(complex->complex)->complex`;
                 `V:(complex->complex)->bool`; `G:(complex->complex)->bool`;
                 `g:complex->complex`] IORTH_INSERT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(g:complex->complex) INSERT G`) THEN
  ASM_SIMP_TAC[CARD_CLAUSES; LE_SUC]);;

let OP_COMMON_EIGENVECTOR = prove
 (`!d S P Q (Tn:A->(complex->complex)->complex->complex) V.
        fspace S /\ iprod S P /\ fdimle d S /\ opfam S Q Tn /\
        fspace V /\ V SUBSET S /\ (!i g. i IN Q /\ g IN V ==> Tn i g IN V) /\
        (?f. f IN V /\ ~(!z. z IN upper_halfplane ==> f z = Cx(&0)))
        ==> ?g lam. g IN V /\ ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
                    !i z. i IN Q /\ z IN upper_halfplane
                        ==> Tn i g z = lam i * g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`d:num`; `S:(complex->complex)->bool`;
                 `P:(complex->complex)->(complex->complex)->complex`;
                 `Q:A->bool`; `Tn:A->(complex->complex)->complex->complex`;
                 `d:num`; `V:(complex->complex)->bool`]
    OP_COMMON_EIGENVECTOR_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IORTH_CARD_LE THEN
    MAP_EVERY EXISTS_TAC [`S:(complex->complex)->bool`;
                          `P:(complex->complex)->(complex->complex)->complex`;
                          `V:(complex->complex)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `lam:A->complex`) THEN
  MAP_EVERY EXISTS_TAC [`g:complex->complex`; `lam:A->complex`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Petersson bound and integrability at level N.                         *)
(* ------------------------------------------------------------------------- *)

let PETBOUND_QEXP_FDOM = prove
 (`!k h u a.
        &0 < h /\ u holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums u z) (from 0)) /\
        a 0 = Cx(&0)
        ==> ?M. !w. w IN modular_fundamental_domain
            ==> norm(u w) pow 2 * Im w pow k <= M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `u:complex->complex`; `a:num->complex`; `1`]
    QEXPANSION_ORDER_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `n < 1 <=> n = 0`] THEN
    GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `B:real`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `?D. !w. abs(Re w) <= &1 / &2 /\ &1 / &2 <= Im w /\ Im w <= c
            ==> norm(u w:complex) <= D`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`u:complex->complex`;
                   `{z | abs(Re z) <= &1 / &2 /\ &1 / &2 <= Im z /\
                         Im z <= c}`] COMPACT_CONTINUOUS_IMAGE) THEN
    REWRITE_TAC[COMPACT_FDOM_BOX] THEN ANTS_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UPPER_HALFPLANE] THEN
        REAL_ARITH_TAC];
      DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
      REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `max (B pow 2 * (&k / ((&4 * pi) / h)) pow k) (D pow 2 * abs c pow k)` THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 / &2 <= Im w /\ abs(Re w) <= &1 / &2` STRIP_ASSUME_TAC
  THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(w:complex) IN modular_fundamental_domain` THEN
      SIMP_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN]];
    ALL_TAC] THEN
  ASM_CASES_TAC `c <= Im w` THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= a ==> x <= max a b`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(B pow 2 * exp(--(((&4 * pi) / h) * Im w))) * Im w pow k` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(B * norm(nome h w)) pow 2` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE];
          REWRITE_TAC[REAL_POW_MUL; NORM_NOME] THEN
          REWRITE_TAC[GSYM REAL_EXP_N] THEN
          MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
          REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN
      MP_TAC(SPECL [`(&4 * pi) / h`; `Im w`; `k:num`]
        REAL_EXP_NEG_MUL_POW_LE) THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
        MP_TAC PI_POS THEN REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= max a b`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]]);;

let NORM_SLASH_SL2Z_PET = prove
 (`!k A f w.
        A IN group_carrier modular_group /\ w IN upper_halfplane
        ==> norm(modular_slash (&k) A f w) pow 2 * Im w pow k =
            norm(f(fractional_linear A w)) pow 2 *
                Im(fractional_linear A w) pow k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `A:mat2`; `f:complex->complex`;
                `f:complex->complex`; `w:complex`] PET_SLASH_SL2Z) THEN
  ASM_REWRITE_TAC[pet; COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ; GSYM CX_POW;
                  GSYM CX_MUL; CX_INJ]);;

(* ------------------------------------------------------------------------- *)
(* The Petersson product at level N.                                         *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_CNJ_GEN = prove
 (`!k u v. (\z. pet k u v z / Cx(Im z pow 2)) absolutely_integrable_on
  modular_fundamental_domain
           ==> petersson_product (&k) v u = cnj(petersson_product (&k) u v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PETERSSON_PRODUCT_PET] THEN
  MP_TAC(ISPECL
         [`\z. pet k u v z /
          Cx(Im z pow 2)`; `modular_fundamental_domain`; `cnj`]
    INTEGRAL_LINEAR) THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; LINEAR_CNJ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; CNJ_DIV; CNJ_CX] THEN
  REWRITE_TAC[GSYM PET_CNJ]);;

let PETERSSON_LINEAR_GEN = prove
 (`!k a b u1 u2 v.
        (\z. pet k u1 v z / Cx(Im z pow 2)) absolutely_integrable_on
            modular_fundamental_domain /\
        (\z. pet k u2 v z / Cx(Im z pow 2)) absolutely_integrable_on
            modular_fundamental_domain
        ==> petersson_product (&k) (\z. a * u1 z + b * u2 z) v =
            a * petersson_product (&k) u1 v + b * petersson_product (&k) u2 v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PETERSSON_PRODUCT_PET] THEN
  ASM_SIMP_TAC[GSYM INTEGRAL_COMPLEX_LMUL;
               ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  W(MP_TAC o PART_MATCH (rand o rand) INTEGRAL_ADD o rand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_COMPLEX_LMUL THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; pet] THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let PETERSSON_SELF_GEN = prove
 (`!k u. (\z. pet k u u z / Cx(Im z pow 2)) absolutely_integrable_on
  modular_fundamental_domain
         ==> petersson_product (&k) u u = Cx(Re(petersson_product (&k) u u)) /\
             &0 <= Re(petersson_product (&k) u u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\z. pet k u u z / Cx(Im z pow 2)) integrable_on
      modular_fundamental_domain`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]; ALL_TAC] THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM REAL; real] THEN
    MP_TAC(ISPECL
           [`\z. pet k u u z /
            Cx(Im z pow 2)`; `modular_fundamental_domain`; `Cx o Im`]
      INTEGRAL_LINEAR) THEN
    ASM_REWRITE_TAC[LINEAR_CX_IM] THEN
    SUBGOAL_THEN
     `(Cx o Im) o (\z. pet k u u z / Cx(Im z pow 2)) = (\z. vec 0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; PET_SELF; IM_CX; COMPLEX_VEC_0];
      ALL_TAC] THEN
    REWRITE_TAC[INTEGRAL_0; o_THM; PETERSSON_PRODUCT_PET; COMPLEX_VEC_0;
                CX_INJ] THEN
    MESON_TAC[];
    REWRITE_TAC[PETERSSON_PRODUCT_PET; RE_DEF] THEN
    MATCH_MP_TAC INTEGRAL_COMPONENT_POS THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH; PET_SELF; GSYM RE_DEF; RE_CX] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN MATCH_MP_TAC PET_SELF_POS THEN
    ASM_MESON_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                  SUBSET]]);;

let PETERSSON_SELF_EQ_0_GEN = prove
 (`!k f. f holomorphic_on upper_halfplane /\
         (\z. pet k f f z / Cx(Im z pow 2)) absolutely_integrable_on
             modular_fundamental_domain /\
         petersson_product (&k) f f = Cx(&0)
         ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\z. pet k f f z / Cx(Im z pow 2)) integrable_on
      modular_fundamental_domain`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `negligible
       {z | z IN modular_fundamental_domain /\
        ~(pet k f f z / Cx(Im z pow 2) = vec 0)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
           [`\z. pet k f f z / Cx(Im z pow 2)`; `modular_fundamental_domain`]
      HAS_INTEGRAL_NEGLIGIBLE_EQ) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[DIMINDEX_2; PET_SELF] THEN
      MAP_EVERY X_GEN_TAC [`z:complex`; `i:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `i = 1 \/ i = 2` MP_TAC THENL
       [ASM_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX;
        REAL_LE_REFL] THEN
      MATCH_MP_TAC PET_SELF_POS THEN
      ASM_MESON_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE; SUBSET];
      DISCH_THEN(SUBST1_TAC o SYM o REWRITE_RULE[]) THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP INTEGRABLE_INTEGRAL) THEN
      UNDISCH_TAC `petersson_product (&k) f f = Cx(&0)` THEN
      REWRITE_TAC[PETERSSON_PRODUCT_PET; COMPLEX_VEC_0] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `U = {z | &0 < Im z /\ abs(Re z) < &1 / &2 /\ &1 < norm z}` THEN
  SUBGOAL_THEN `open(U:complex->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `U = {z | Im z > &0} INTER {z | Re z < &1 / &2} INTER
          {z | Re z > --(&1 / &2)} INTER ((:complex) DIFF cball(vec 0,&1))`
    SUBST1_TAC THENL
     [EXPAND_TAC "U" THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_DIFF; IN_UNIV;
                  IN_CBALL_0] THEN
      GEN_TAC THEN REAL_ARITH_TAC;
      REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
      REWRITE_TAC[OPEN_HALFSPACE_IM_GT; OPEN_HALFSPACE_RE_LT;
                  OPEN_HALFSPACE_RE_GT] THEN
      MATCH_MP_TAC OPEN_DIFF THEN REWRITE_TAC[OPEN_UNIV; CLOSED_CBALL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:complex->bool) SUBSET modular_fundamental_domain /\
      U SUBSET upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_MODULAR_FUNDAMENTAL_DOMAIN;
                IN_UPPER_HALFPLANE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN U ==> (f:complex->complex) z = Cx(&0)`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:complex->complex`; `U:complex->bool`;
                   `(:complex) DIFF {Cx(&0)}`] CONTINUOUS_OPEN_PREIMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `upper_halfplane` THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON];
        MATCH_MP_TAC OPEN_DIFF THEN REWRITE_TAC[OPEN_UNIV; CLOSED_SING]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] OPEN_NOT_NEGLIGIBLE)) THEN
    MATCH_MP_TAC(TAUT `(q ==> r) /\ p ==> (~q ==> ~p) ==> r`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; IN_DIFF; IN_UNIV;
                  IN_SING] THEN
      MESON_TAC[];
      MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC
       `{z | z IN modular_fundamental_domain /\
         ~(pet k f f z / Cx(Im z pow 2) = vec 0)}` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING] THEN
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
       [UNDISCH_TAC `(U:complex->bool) SUBSET upper_halfplane` THEN
        REWRITE_TAC[SUBSET; IN_UPPER_HALFPLANE] THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[PET_SELF; COMPLEX_VEC_0; CX_INJ] THEN
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_SIMP_TAC[REAL_POW_LT] THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_SIMP_TAC[REAL_POW_LT; COMPLEX_NORM_NZ]];
    ALL_TAC] THEN
  MATCH_MP_TAC ANALYTIC_CONTINUATION THEN
  MAP_EVERY EXISTS_TAC [`U:complex->bool`; `Cx(&2) * ii`] THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
  SUBGOAL_THEN `Cx(&2) * ii IN U` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN
    REWRITE_TAC[IN_ELIM_THM; RE_MUL_CX; IM_MUL_CX; RE_II; IM_II;
                COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[LIMPT_OF_OPEN]]);;

let petersson0 = new_definition
 `petersson0 N k f g =
        vsum (group_cosets modular_group (congruence_subgroup_0 N))
             (\C. petersson_product (&k) (modular_slash (&k) (g0rep N C) f)
              (modular_slash (&k) (g0rep N C) g))`;;

let SLASH_LINEAR_FUN = prove
 (`!k A a b f g.
        modular_slash (&k) A (\z. a * f z + b * g z) =
        (\z. a * modular_slash (&k) A f z + b * modular_slash (&k) A g z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; SLASH_APPLY] THEN
  X_GEN_TAC `z:complex` THEN CONV_TAC COMPLEX_RING);;

let PETERSSON0_EQ = prove
 (`!N k f f' g g'.
        (!z. z IN upper_halfplane ==> f' z = f z) /\
            (!z. z IN upper_halfplane ==> g' z = g z)
        ==> petersson0 N k f' g' = petersson0 N k f g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[petersson0] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `C:mat2->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC PETERSSON_EQ THEN
  SUBGOAL_THEN `&0 < ring_matrix_det integer_ring(g0rep N C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[G0REP; SL2Z_DET_POS]; ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Coset representatives of Gamma0(Np) in Gamma0(N), for p prime to N.       *)
(* ------------------------------------------------------------------------- *)

let INT_PRIME_COPRIME_NDIV = prove
 (`!p c. prime p /\ ~((&p:int) divides c) ==> coprime(&p,c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&p:int = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:int`; `&p:int`] INT_DIVISION) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `r = c rem &p` THEN ABBREV_TAC `q = c div &p` THEN
  REWRITE_TAC[INT_ABS_NUM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?n. (r:int) = &n` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `num_of_int r` THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(n,p)` MP_TAC THENL
   [MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[LT_NZ] THEN
    CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((&p:int) divides c)` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `(c:int) = q * &p + &0` THEN CONV_TAC INTEGER_RULE;
      ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT]];
    ALL_TAC] THEN
  REWRITE_TAC[num_coprime] THEN
  UNDISCH_TAC `(c:int) = q * &p + &n` THEN CONV_TAC INTEGER_RULE);;

let cosrepN = new_definition
 `cosrepN N p (x:int) (y:int) j =
        if j <
            p then ring_matrix_mul integer_ring
                (ring_mat2 (&p) y (&N) (&p * x))
                    (ring_mat2 (&1) (&j) (&0) (&1))
        else ring_matrix_1 integer_ring`;;

let COSREPN_LT = prove
 (`!N p x y j.
        j < p
        ==> cosrepN N p x y j =
            ring_mat2 (&p) (&p * &j + y) (&N) (&N * &j + &p * x)`,
  SIMP_TAC[cosrepN; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN INT_ARITH_TAC);;

let COSREPN_P = prove
 (`!N p x y. cosrepN N p x y p = ring_matrix_1 integer_ring`,
  REWRITE_TAC[cosrepN; LT_REFL]);;

let COSREPN_IN_GAMMA0 = prove
 (`!N p x y j.
        &p pow 2 * x - &N * y = &1
            ==> cosrepN N p x y j IN congruence_subgroup_0 N`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `j < p:num` THENL
   [ASM_SIMP_TAC[COSREPN_LT; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN CONJ_TAC THENL
     [UNDISCH_TAC `&p pow 2 * (x:int) - &N * y = &1` THEN CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE];
    ASM_REWRITE_TAC[cosrepN; INTEGER_MATRIX_1_MAT2;
                    IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    CONV_TAC INTEGER_RULE]);;

let COSREPN_IN_SL2Z = prove
 (`!N p x y j.
        &p pow 2 * x - &N * y = &1
            ==> cosrepN N p x y j IN group_carrier modular_group`,
  MESON_TAC[COSREPN_IN_GAMMA0; GAMMA0_SUBSET_SL2Z; SUBSET]);;

let COSREPN_EXISTS = prove
 (`!N p x y h.
        prime p /\ coprime(p,N) /\ &p pow 2 * x - &N * y = &1 /\
        h IN congruence_subgroup_0 N
        ==> ?g j. g IN congruence_subgroup_0 (N * p) /\ j <= p /\
                  h = ring_matrix_mul integer_ring g (cosrepN N p x y j)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ b /\ c ==> d ==> e`] THEN
  STRIP_TAC THEN SPEC_TAC(`h:mat2`,`h:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(&p:int) divides c` THENL
   [MAP_EVERY EXISTS_TAC [`(ring_mat2 a b c d:mat2)`; `p:num`] THEN
    REWRITE_TAC[COSREPN_P; INTEGER_MATRIX_MUL_RID; LE_REFL;
                IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!a b c:int. coprime(a,b) /\ a divides c /\ b divides c
                  ==> (a * b) divides c`) THEN
    ASM_REWRITE_TAC[GSYM num_coprime] THEN
    ONCE_REWRITE_TAC[NUMBER_RULE `coprime(a,b) <=> coprime(b,a)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(&p:int,c)` MP_TAC THENL
   [MATCH_MP_TAC INT_PRIME_COPRIME_NDIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `d:int` o MATCH_MP (INTEGER_RULE
   `!a n:int. coprime(n,a) ==> !b. ?x. (a * x == b) (mod n)`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `t:int`) THEN
  SUBGOAL_THEN `~(&p:int = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`t:int`; `&p:int`] INT_DIVISION) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_ABS_NUM] THEN
  ABBREV_TAC `r = t rem &p` THEN ABBREV_TAC `q = t div &p` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?n. (r:int) = &n` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `num_of_int r` THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THEN
  SUBGOAL_THEN `(&p:int) divides (d - &n * c)` MP_TAC THENL
   [UNDISCH_TAC `((c:int) * t == d) (mod &p)` THEN
    UNDISCH_TAC `(t:int) = q * &p + &n` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `s:int`) THEN
  UNDISCH_TAC `(&N:int) divides c` THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `c':int`) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_matrix_mul integer_ring (ring_mat2 a b c d)
    (mat2_adj(cosrepN N p x y n))`; `n:num`] THEN
  REWRITE_TAC[MATCH_MP COSREPN_LT (ASSUME `n < p:num`)] THEN
  REWRITE_TAC[mat2_adj; INTEGER_MATRIX_MUL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              MAT2_EQ] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `a * d - b * c:int = &1` THEN
    UNDISCH_TAC `&p pow 2 * (x:int) - &N * y = &1` THEN CONV_TAC INT_RING;
    REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
    EXISTS_TAC `x * c' - s:int` THEN
    UNDISCH_TAC `(d:int) - &n * c = &p * s` THEN
    UNDISCH_TAC `(c:int) = &N * c'` THEN
    CONV_TAC INT_RING;
    ASM_SIMP_TAC[LT_IMP_LE];
    UNDISCH_TAC `&p pow 2 * (x:int) - &N * y = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `&p pow 2 * (x:int) - &N * y = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `&p pow 2 * (x:int) - &N * y = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `&p pow 2 * (x:int) - &N * y = &1` THEN CONV_TAC INT_RING]);;

let COSREPN_DISTINCT = prove
 (`!N p x y i j.
        prime p /\ coprime(p,N) /\ &p pow 2 * x - &N * y = &1 /\
        i <= p /\ j <= p /\
        ring_matrix_mul integer_ring (cosrepN N p x y i)
            (mat2_adj(cosrepN N p x y j))
        IN congruence_subgroup_0 (N * p)
        ==> i = j`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e /\ f ==> g <=>
                    a /\ b /\ c /\ d /\ e ==> f ==> g`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `coprime(&p:int,&N)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM num_coprime]; ALL_TAC] THEN
  SUBGOAL_THEN `~((&p:int) divides &N)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_divides] THEN ASM_MESON_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  ASM_CASES_TAC `i < p:num` THEN ASM_CASES_TAC `j < p:num` THEN
  REWRITE_TAC[cosrepN] THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; mat2_adj; INTEGER_MATRIX_1_MAT2;
                  IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p:int` THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_LT]) THEN
      MP_TAC(SPEC `i:num` INT_POS) THEN MP_TAC(SPEC `j:num` INT_POS) THEN
      ASM_INT_ARITH_TAC;
      MATCH_MP_TAC(INTEGER_RULE
       `!p N i j:int. coprime(p,N) /\ (N * p) divides (N * N * (j - i))
                      ==> (i == j) (mod p)`) THEN
      EXISTS_TAC `&N:int` THEN ASM_REWRITE_TAC[] THEN
      POP_ASSUM MP_TAC THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
      AP_TERM_TAC THEN CONV_TAC INT_RING];
    SUBGOAL_THEN `(&p:int) divides &N` (fun th -> ASM_MESON_TAC[th]) THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p N:int. (N * p) divides N ==> p divides N`) THEN
    POP_ASSUM MP_TAC THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
    AP_TERM_TAC THEN CONV_TAC INT_RING;
    SUBGOAL_THEN `(&p:int) divides &N` (fun th -> ASM_MESON_TAC[th]) THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!p N:int. (N * p) divides --N ==> p divides N`) THEN
    POP_ASSUM MP_TAC THEN MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
    AP_TERM_TAC THEN CONV_TAC INT_RING;
    ASM_ARITH_TAC]);;

let COSREPN_UNIQUE = prove
 (`!N p x y g1 g2 i j.
        prime p /\ coprime(p,N) /\ &p pow 2 * x - &N * y = &1 /\
        g1 IN congruence_subgroup_0 (N * p) /\
            g2 IN congruence_subgroup_0 (N * p) /\ i <= p /\ j <= p /\
        ring_matrix_mul integer_ring g1 (cosrepN N p x y i) =
            ring_matrix_mul integer_ring g2 (cosrepN N p x y j)
        ==> i = j`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COSREPN_DISTINCT THEN
  MAP_EVERY EXISTS_TAC [`N:num`; `p:num`; `x:int`; `y:int`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring (cosrepN N p x y i)
       (mat2_adj (cosrepN N p x y j)) =
    ring_matrix_mul integer_ring (mat2_adj g1) g2`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_matrix_det integer_ring (g1:mat2) = &1 /\
    ring_matrix_det integer_ring (cosrepN N p x y j) = &1`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`N:num`; `p:num`; `x:int`; `y:int`; `j:num`]
        COSREPN_IN_SL2Z) THEN
      UNDISCH_TAC `g1 IN congruence_subgroup_0 (N * p)` THEN
      ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0_ALT; MODULAR_GROUP_CARRIER;
                   IN_ELIM_THM];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_matrix_mul integer_ring
         (ring_matrix_mul integer_ring (mat2_adj g1)
          (ring_matrix_mul integer_ring g1 (cosrepN N p x y i)))
               (mat2_adj (cosrepN N p x y j))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_LEFT;
                   INTEGER_MATRIX_MUL_LID];
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
      ASM_SIMP_TAC[MAT2_MUL_ADJ_RIGHT; INTEGER_MATRIX_MUL_RID]];
    MATCH_MP_TAC MAT2_MUL_ADJ_GAMMA0 THEN ASM_REWRITE_TAC[]]);;

let GAMMA0_MUL = prove
 (`!N g h. g IN congruence_subgroup_0 N /\ h IN congruence_subgroup_0 N
  ==> ring_matrix_mul integer_ring g h IN congruence_subgroup_0 N`,
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              INTEGER_MATRIX_MUL_MAT2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING;
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE]);;

let MAT2_COSET_SHIFT = prove
 (`!a b r s. ring_matrix_det integer_ring a = &1 /\
  ring_matrix_det integer_ring s = &1 /\
             ring_matrix_mul integer_ring a r =
                 ring_matrix_mul integer_ring b s
             ==> ring_matrix_mul integer_ring r (mat2_adj s) =
                 ring_matrix_mul integer_ring (mat2_adj a) b`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_mul integer_ring
       (ring_matrix_mul integer_ring (mat2_adj a)
        (ring_matrix_mul integer_ring a r)) (mat2_adj s)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[INTEGER_MATRIX_MUL_ASSOC; MAT2_MUL_ADJ_LEFT;
                 INTEGER_MATRIX_MUL_LID];
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    ASM_SIMP_TAC[MAT2_MUL_ADJ_RIGHT; INTEGER_MATRIX_MUL_RID]]);;

let IN_SL2Z_DET = prove
 (`!A. A IN group_carrier modular_group
  ==> ring_matrix_det integer_ring A = &1`,
  SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM]);;

let GAMMA0_ADJ = prove
 (`!N g. g IN congruence_subgroup_0 N
  ==> mat2_adj g IN congruence_subgroup_0 N`,
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; mat2_adj] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `a * d - b * c:int = &1` THEN INT_ARITH_TAC;
    UNDISCH_TAC `(&N:int) divides c` THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* T_p at level N: the decomposition and the transfer to Psi.                *)
(* ------------------------------------------------------------------------- *)

let VSUM_CROSS_FST_SND = prove
 (`!s t (f:A->B->real^N).
        FINITE s /\ FINITE t
        ==> vsum (s CROSS t) (\q. f (FST q) (SND q)) =
            vsum s (\i. vsum t (\j. f i j))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VSUM_VSUM_PRODUCT] THEN
  REWRITE_TAC[CROSS] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND]);;

(* ------------------------------------------------------------------------- *)
(* Every T_n with (n,N) = 1 is self-adjoint on S_k(Gamma0(N)).               *)
(* ------------------------------------------------------------------------- *)

let HECKE_CUSP_FORM_GAMMA0 = prove
 (`!N n k f. ~(n = 0) /\ coprime(n,N) /\
  cusp_form k (congruence_subgroup_0 N) f
             ==> cusp_form k (congruence_subgroup_0 N) (hecke n k f)`,
  MESON_TAC[HECKE_MODULAR_FORM_GAMMA0]);;

let CUSP_FORM_GAMMA0_LINEAR = prove
 (`!N k a b f g. cusp_form k (congruence_subgroup_0 N) f /\
  cusp_form k (congruence_subgroup_0 N) g
                 ==> cusp_form k (congruence_subgroup_0 N)
                     (\z. a * f z + b * g z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORM_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC CUSP_FORM_CMUL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The spectral theorem for the T_n with (n,N) = 1 on S_k(Gamma0(N)).        *)
(* ------------------------------------------------------------------------- *)

let FSPACE_CUSP_GAMMA0 = prove
 (`!N k. fspace {f | cusp_form k (congruence_subgroup_0 N) f}`,
  REWRITE_TAC[fspace; IN_ELIM_THM; CUSP_FORM_ZERO;
    CUSP_FORM_GAMMA0_LINEAR] THEN
  MESON_TAC[CUSP_FORM_EQ; GAMMA0_SUBSET_SL2Z]);;

let QCOEFF_GAMMA0_LINEAR = prove
 (`!N k f g a b.
        modular_form k (congruence_subgroup_0 N) f /\
            modular_form k (congruence_subgroup_0 N) g
        ==> qcoefficient (&1) (\z. a * f z + b * g z) =
            (\n. a * qcoefficient (&1) f n + b * qcoefficient (&1) g n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_ADD_RDISTRIB; GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
    MODULAR_FORM_GAMMA0_QEXPANSION) THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN ASM_REWRITE_TAC[]);;

let FDIMLE_CUSP_GAMMA0 = prove
 (`!N k. ~(N = 0)
         ==> fdimle
             ((CARD (group_cosets modular_group (congruence_subgroup_0 N)) * k)
              DIV 12 + 1)
                    {f | cusp_form k (congruence_subgroup_0 N) f}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fdimle; IN_ELIM_THM] THEN
  EXISTS_TAC `qcoefficient (&1)` THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_GAMMA0_LINEAR THEN
    MAP_EVERY EXISTS_TAC [`N:num`; `k:num`] THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM];
    GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC STURM_GAMMA0 THEN
    MAP_EVERY EXISTS_TAC [`N:num`; `k:num`] THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `n <= m ==> n < m + 1`) THEN
    ASM_SIMP_TAC[LE_RDIV_EQ; ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Coefficient tools at level N.                                             *)
(* ------------------------------------------------------------------------- *)

let pdivs = new_definition
 `pdivs N = {p | prime p /\ p divides N}`;;

let IN_PDIVS = prove
 (`!N p. p IN pdivs N <=> prime p /\ p divides N`,
  REWRITE_TAC[pdivs; IN_ELIM_THM]);;

let FINITE_PDIVS = prove
 (`!N. ~(N = 0) ==> FINITE(pdivs N)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{p | p divides N}` THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
  REWRITE_TAC[pdivs; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let QCOEFF_DILATE = prove
 (`!k N d g.
        ~(d = 0) /\ modular_form k (congruence_subgroup_0 N) g
        ==> qcoefficient (&1) (\z. g(Cx(&d) * z)) =
            \n. if d divides n then qcoefficient (&1) g (n DIV d) else Cx(&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num`; `N:num`; `g:complex->complex`]
    MODULAR_FORM_GAMMA0_QEXPANSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Cx(&d) * z`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC UHP_CMUL_NUM THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[QNOME_1_CMUL_NUM] THEN
  MP_TAC(ISPECL [`\n. qcoefficient (&1) g n * (nome (&1) z pow d) pow n`;
                 `(g:complex->complex)(Cx(&d) * z)`; `d:num`] SUMS_DILATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[COMPLEX_POW_POW] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]);;

let QCOEFF_VSUM_GAMMA0 = prove
 (`!k N (f:A->complex->complex) c J.
        FINITE J /\
            (!j. j IN J ==> modular_form k (congruence_subgroup_0 N) (f j))
        ==> qcoefficient (&1) (\z. vsum J (\j. c j * f j z)) =
            \n. vsum J (\j. c j * qcoefficient (&1) (f j) n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
  MP_TAC(ISPECL
   [`\j n. ((c:A->complex) j * qcoefficient (&1) ((f:A->complex->complex) j) n)
    *
           nome (&1) z pow n`;
    `\j. (c:A->complex) j * (f:A->complex->complex) j z`;
    `J:A->bool`; `from 0`] SUMS_VSUM_FAMILY_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `j:A` THEN DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex` o
    MATCH_MP MODULAR_FORM_GAMMA0_QEXPANSION) THEN
  ASM_REWRITE_TAC[]);;

let QCOEFF_GAMMA0_ADD = prove
 (`!k N f g.
        modular_form k (congruence_subgroup_0 N) f /\
            modular_form k (congruence_subgroup_0 N) g
        ==> qcoefficient (&1) (\z. f z + g z) =
            \n. qcoefficient (&1) f n + qcoefficient (&1) g n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_ADD THEN
  REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THEN
  MATCH_MP_TAC MODULAR_FORM_GAMMA0_QEXPANSION THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN ASM_REWRITE_TAC[]);;

let QCOEFF_GAMMA0_SUB = prove
 (`!k N f g.
        modular_form k (congruence_subgroup_0 N) f /\
            modular_form k (congruence_subgroup_0 N) g
        ==> qcoefficient (&1) (\z. f z - g z) =
            \n. qcoefficient (&1) f n - qcoefficient (&1) g n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_SUB THEN
  REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THEN
  MATCH_MP_TAC MODULAR_FORM_GAMMA0_QEXPANSION THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN ASM_REWRITE_TAC[]);;

let QCOEFF_GAMMA0_CMUL = prove
 (`!k N c f.
        modular_form k (congruence_subgroup_0 N) f
        ==> qcoefficient (&1) (\z. c * f z) = \n. c * qcoefficient (&1) f n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_CMUL THEN
  REWRITE_TAC[REAL_LT_01] THEN
  MATCH_MP_TAC MODULAR_FORM_GAMMA0_QEXPANSION THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN ASM_REWRITE_TAC[]);;

let QCOEFF_ZERO_GAMMA0 = prove
 (`!k N f.
        modular_form k (congruence_subgroup_0 N) f /\
            (!n. qcoefficient (&1) f n = Cx(&0))
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `N:num`; `f:complex->complex`]
    MODULAR_FORM_GAMMA0_QEXPANSION) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`(\n. Cx(&0)):num->complex`; `from 0`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0]);;

let QCOEFF_EQ_GAMMA0 = prove
 (`!k N f g.
        modular_form k (congruence_subgroup_0 N) f /\
            modular_form k (congruence_subgroup_0 N) g /\
        (!n. qcoefficient (&1) f n = qcoefficient (&1) g n)
        ==> !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`\n. qcoefficient (&1) g n * nome (&1) z pow n`; `from 0`] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:num`; `N:num`; `f:complex->complex`]
      MODULAR_FORM_GAMMA0_QEXPANSION);
    MP_TAC(ISPECL [`k:num`; `N:num`; `g:complex->complex`]
      MODULAR_FORM_GAMMA0_QEXPANSION)] THEN
  ASM_SIMP_TAC[]);;

let MODULAR_FORM_GAMMA0_MONO = prove
 (`!k M N f. M divides N /\ modular_form k (congruence_subgroup_0 M) f
             ==> modular_form k (congruence_subgroup_0 N) f`,
  REWRITE_TAC[MODULAR_FORM_ALT] THEN
  MESON_TAC[MODULAR_FORM_MULT_SUBSET; GAMMA0_MONO]);;

let CUSP_FORM_GAMMA0_MONO = prove
 (`!k M N f. M divides N /\ cusp_form k (congruence_subgroup_0 M) f
             ==> cusp_form k (congruence_subgroup_0 N) f`,
  REWRITE_TAC[CUSP_FORM_ALT] THEN
  MESON_TAC[CUSP_FORM_MULT_SUBSET; GAMMA0_MONO]);;

let CUSP_FORM_DILATE_DIVIDES = prove
 (`!k M N d f.
        ~(N = 0) /\ (d * M) divides N /\
            cusp_form k (congruence_subgroup_0 M) f
        ==> cusp_form k (congruence_subgroup_0 N) (\z. f(Cx(&d) * z))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `d = 0` THENL
   [UNDISCH_TAC `(d * M) divides N` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_ZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC CUSP_FORM_GAMMA0_MONO THEN EXISTS_TAC `(M:num) * (d:num)` THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[MULT_SYM];
    MP_TAC(SPECL [`k:num`; `M:num`; `d:num`; `f:complex->complex`]
      MODULAR_FORM_LEVEL_RAISE) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Atkin-Lehner matrices W = (qa, b; Nc, qd) of determinant q.               *)
(* ------------------------------------------------------------------------- *)

let almat = new_definition
 `almat N q (W:mat2) <=>
        ring_matrix_det integer_ring W = &q /\ (&q:int) divides W$1$1 /\
        (&N:int) divides W$2$1 /\ (&q:int) divides W$2$2`;;

let ALMAT_MAT2 = prove
 (`!N q a b c d.
        almat N q (ring_mat2 a b c d) <=>
        a * d - b * c = &q /\ &q divides a /\ &N divides c /\ &q divides d`,
  REWRITE_TAC[almat; INTEGER_MATRIX_DET_MAT2; RING_MAT2_COMPONENT]);;

let ALMAT_DET_POS = prove
 (`!N q W. ~(q = 0) /\ almat N q W ==> &0 < ring_matrix_det integer_ring W`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[almat]) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC);;

let ALMAT_PARAM = prove
 (`!L q W. ~(q = 0) /\ almat (L * q) q W
           ==> ?a b c d. W = ring_mat2 (&q * a) b ((&L * &q) * c) (&q * d) /\
                         &q * a * d - &L * b * c = &1`,
  REPEAT GEN_TAC THEN SPEC_TAC(`W:mat2`,`W:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; ALMAT_MAT2; GSYM INT_OF_NUM_MUL] THEN
  MAP_EVERY X_GEN_TAC [`a':int`; `b:int`; `c':int`; `d':int`] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:int` SUBST_ALL_TAC)
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:int` SUBST_ALL_TAC)
                     (X_CHOOSE_THEN `d:int` SUBST_ALL_TAC))))) THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `&q * (&q * a * d - &L * b * c) = &q * &1:int` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN CONV_TAC INT_RING;
    ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ]]);;

let SLASH_SCALAR = prove
 (`!k q f z. ~(q = 0)
             ==> modular_slash (&k) (ring_mat2 (&q) (&0) (&0) (&q)) f z =
                 inv(Cx(&q) pow k) * f z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2; FRACTIONAL_LINEAR_MAT2;
              int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID] THEN
  SUBGOAL_THEN `(Cx(&q) * z) / Cx(&q) = z` (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `~(Cx(&q) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The trace from Gamma0(Lq) to Gamma0(L), and U_q f + q^(k-1) f|W.          *)
(* ------------------------------------------------------------------------- *)

let SLASH_VSUM_FUN = prove
 (`!k A (g:B->complex->complex) J.
        FINITE J
        ==> modular_slash (&k) A (\z. vsum J (\j. g j z)) =
            \z. vsum J (\j. modular_slash (&k) A (g j) z)`,
  SIMP_TAC[FUN_EQ_THM; SLASH_APPLY; VSUM_COMPLEX_LMUL]);;

let UOP_UPMATS_SUM = prove
 (`!q k f z.
        ~(q = 0)
        ==> uop q k f z =
            Cx(&q) pow (k - 1) *
            vsum {b | b < q}
                (\b. modular_slash (&k) (ring_mat2 (&1) (&b) (&0) (&q)) f z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[uop; upmats] THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; MAT2_EQ; INT_OF_NUM_EQ] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

(* ------------------------------------------------------------------------- *)
(* The same statements with the level written as N and N DIV q.              *)
(* ------------------------------------------------------------------------- *)

let DIV_MUL_EQ = prove
 (`!N q. q divides N ==> N = (N DIV q) * q`,
  MESON_TAC[DIVIDES_DIV_MULT]);;

(* ------------------------------------------------------------------------- *)
(* The part of f supported on n prime to a finite set S of primes.           *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_VSUM1 = prove
 (`!k G (f:A->complex->complex) J.
        FINITE J /\ (!j. j IN J ==> cusp_form k G (f j))
        ==> cusp_form k G (\z. vsum J (\j. f j z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `G:mat2->bool`; `f:A->complex->complex`;
                 `\j:A. Cx(&1)`; `J:A->bool`] CUSP_FORM_VSUM) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The old space and its orthogonal complement, the new space.               *)
(* ------------------------------------------------------------------------- *)

let oldspace = new_definition
 `oldspace N k =
        {f | cusp_form k (congruence_subgroup_0 N) f /\
             ?u v. (!q. q IN pdivs N
                        ==> cusp_form k (congruence_subgroup_0 (N DIV q)) (u q)
                            /\
                            cusp_form k (congruence_subgroup_0 (N DIV q))
                                (v q)) /\
                   !z. z IN upper_halfplane
                       ==> f z = vsum (pdivs N)
                                      (\q. u q z + v q (Cx(&q) * z))}`;;

let newspace = new_definition
 `newspace N k =
        {f | cusp_form k (congruence_subgroup_0 N) f /\
             !g. g IN oldspace N k ==> petersson0 N k f g = Cx(&0)}`;;

let IN_OLDSPACE = prove
 (`!N k f.
        f IN oldspace N k <=>
        cusp_form k (congruence_subgroup_0 N) f /\
        ?u v. (!q. q IN pdivs N
                   ==> cusp_form k (congruence_subgroup_0 (N DIV q)) (u q) /\
                       cusp_form k (congruence_subgroup_0 (N DIV q)) (v q)) /\
              !z. z IN upper_halfplane
                  ==> f z = vsum (pdivs N) (\q. u q z + v q (Cx(&q) * z))`,
  REWRITE_TAC[oldspace; IN_ELIM_THM]);;

let IN_NEWSPACE = prove
 (`!N k f.
        f IN newspace N k <=>
        cusp_form k (congruence_subgroup_0 N) f /\
        !g. g IN oldspace N k ==> petersson0 N k f g = Cx(&0)`,
  REWRITE_TAC[newspace; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* T_n for (n,N) = 1 preserves the old and the new space.                    *)
(* ------------------------------------------------------------------------- *)

let HECKECOEFF_DILATE = prove
 (`!n k d c m.
        ~(n = 0) /\ ~(d = 0) /\ coprime(n,d)
        ==> heckecoeff n k (\j. if d divides j then c(j DIV d) else Cx(&0)) m =
            if d divides m then heckecoeff n k c (m DIV d) else Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckecoeff] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `m':num` SUBST_ALL_TAC o
      REWRITE_RULE[divides]) THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    SUBGOAL_THEN
     `{a | a divides n /\ a divides d * m'} =
      {a | a divides n /\ a divides m'}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `a:num` THEN
      ASM_CASES_TAC `a divides n` THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`a divides n`; `coprime(n,d)`] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(a = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
    UNDISCH_TAC `a divides m'` THEN GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:num` SUBST_ALL_TAC) THEN
    UNDISCH_TAC `a divides n` THEN GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `n1:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `d * a * m1 = a * d * m1:num` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    SUBGOAL_THEN `n1 * d * m1 = d * n1 * m1:num` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT; DIVIDES_RMUL; DIVIDES_REFL];
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(a = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO] THEN
    UNDISCH_TAC `~(d divides m)` THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    UNDISCH_TAC `d divides n DIV a * m DIV a` THEN
    UNDISCH_TAC `a divides m` THEN GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `m2:num` SUBST_ALL_TAC) THEN
    UNDISCH_TAC `a divides n` THEN GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `n1:num` SUBST_ALL_TAC) THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    UNDISCH_TAC `coprime(a * n1,d)` THEN CONV_TAC NUMBER_RULE]);;

let HECKE_DILATE = prove
 (`!k L d n g z.
        1 <= k /\ ~(d = 0) /\ ~(n = 0) /\ coprime(n,d) /\ coprime(n,L) /\
        modular_form k (congruence_subgroup_0 L) g /\ z IN upper_halfplane
        ==> hecke n k (\w. g(Cx(&d) * w)) z = hecke n k g (Cx(&d) * z)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
  SPEC_TAC(`z:complex`,`z:complex`) THEN
  SUBGOAL_THEN `coprime(n,L * d)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COPRIME_RMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `modular_form k (congruence_subgroup_0 (L * d))
      (\w. g(Cx(&d) * w))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:num`; `L:num`; `d:num`; `g:complex->complex`]
      MODULAR_FORM_LEVEL_RAISE) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_form k (congruence_subgroup_0 L) (hecke n k g)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[HECKE_MODULAR_FORM_GAMMA0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num`; `L * d:num`;
                 `hecke n k (\w. (g:complex->complex)(Cx(&d) * w))`;
                 `\z. hecke n k g (Cx(&d) * z)`] QCOEFF_EQ_GAMMA0) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[HECKE_MODULAR_FORM_GAMMA0];
    MP_TAC(SPECL [`k:num`; `L:num`; `d:num`; `hecke n k g`]
      MODULAR_FORM_LEVEL_RAISE) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `m:num`] THEN
  MP_TAC(ISPECL [`L * d:num`; `n:num`; `k:num`;
                 `\w. (g:complex->complex)(Cx(&d) * w)`]
    HECKE_QCOEFF_GAMMA0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:num`; `L:num`; `d:num`; `g:complex->complex`]
    QCOEFF_DILATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:num`; `L:num`; `d:num`; `hecke n k g`]
    QCOEFF_DILATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`L:num`; `n:num`; `k:num`; `g:complex->complex`]
    HECKE_QCOEFF_GAMMA0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[HECKECOEFF_DILATE; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* S_k(Gamma0(N)) is the orthogonal sum of the old and the new space.        *)
(* ------------------------------------------------------------------------- *)

let FDIMLE_SUBSET = prove
 (`!d S V. fdimle d S /\ V SUBSET S ==> fdimle d V`,
  REWRITE_TAC[fdimle; SUBSET] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `crd:(complex->complex)->num->complex` THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Newforms: eigenforms of the T_n, (n,N) = 1, in the new space.             *)
(* ------------------------------------------------------------------------- *)

let newform = new_definition
 `newform N k f <=>
        f IN newspace N k /\ ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        !n. ~(n = 0) /\ coprime(n,N)
            ==> ?c. !z. z IN upper_halfplane ==> hecke n k f z = c * f z`;;

let normnew = new_definition
 `normnew N k f <=> newform N k f /\ qcoefficient (&1) f 1 = Cx(&1)`;;

let HECKE_EIGEN_QCOEFF_GAMMA0 = prove
 (`!N k f n c.
        1 <= k /\ ~(n = 0) /\ cusp_form k (congruence_subgroup_0 N) f /\
        (!z. z IN upper_halfplane ==> hecke n k f z = c * f z)
        ==> qcoefficient (&1) f n = c * qcoefficient (&1) f 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `n:num`; `k:num`; `f:complex->complex`]
    HECKE_QCOEFF_GAMMA0) THEN
  ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN
  SUBGOAL_THEN `qcoefficient (&1) (hecke n k f) =
      qcoefficient (&1) (\z. c * f z)`
  SUBST1_TAC THENL
  [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
   ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num`; `N:num`; `c:complex`; `f:complex->complex`]
    QCOEFF_GAMMA0_CMUL) THEN
  ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN DISCH_THEN(K ALL_TAC) THEN
  DISCH_THEN(MP_TAC o C AP_THM `1`) THEN REWRITE_TAC[HECKECOEFF_1] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* Newforms are eigenforms of U_q for q | N; a(q) = 0 if q^2 | N.            *)
(* ------------------------------------------------------------------------- *)

let UOP_CMUL = prove
 (`!q k c f z. ~(q = 0) ==> uop q k (\w. c * f w) z = c * uop q k f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[uop; SLASH_CMUL] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_UPMATS] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let UOP_UHP_EQ = prove
 (`!q k f g z. ~(q = 0) /\ (!w. w IN upper_halfplane ==> f w = g w) /\
  z IN upper_halfplane
               ==> uop q k f z = uop q k g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[uop] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[HNF_DET_POS; UPMATS_SUBSET_HNF; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Multiplicative relations for the coefficients of a normalized newform.    *)
(* ------------------------------------------------------------------------- *)

let HECKECOEFF_COPRIME = prove
 (`!n k c m. ~(n = 0) /\ coprime(n,m) ==> heckecoeff n k c m = c(n * m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckecoeff] THEN
  SUBGOAL_THEN `{a | a divides n /\ a divides m} = {1}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `a:num` THEN
    EQ_TAC THENL
     [REWRITE_TAC[GSYM DIVIDES_ONE] THEN UNDISCH_TAC `coprime(n,m)` THEN
      CONV_TAC NUMBER_RULE;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DIVIDES_1]];
    REWRITE_TAC[VSUM_SING; DIV_1; COMPLEX_POW_ONE; COMPLEX_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* W_q commutes with T_n for (n,N) = 1, and W_q^2 = q I modulo Gamma0(N).    *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_IN_SL2Z = prove
 (`!N A. A IN congruence_subgroup_0 N ==> A IN group_carrier modular_group`,
  MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]);;

let GAMMA0_DET_POS = prove
 (`!N A. A IN congruence_subgroup_0 N ==> &0 < ring_matrix_det integer_ring A`,
  MESON_TAC[GAMMA0_IN_SL2Z; SL2Z_DET_POS]);;

let ALMAT_NORMALIZES_INV = prove
 (`!L q W A. ~(q = 0) /\ almat (L * q) q W /\
  A IN congruence_subgroup_0 (L * q)
             ==> ?B. B IN congruence_subgroup_0 (L * q) /\
                 ring_matrix_mul integer_ring A W =
                     ring_matrix_mul integer_ring W B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `q:num`; `W:mat2`] ALMAT_PARAM) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  UNDISCH_TAC `A IN congruence_subgroup_0 (L * q)` THEN
  SPEC_TAC(`A:mat2`,`A:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; GSYM INT_OF_NUM_MUL;
              int_divides] THEN
  MAP_EVERY X_GEN_TAC [`al:int`; `be:int`; `ga':int`; `de:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `ga:int` SUBST_ALL_TAC)) THEN
  EXISTS_TAC
   `(ring_mat2 (&q * a * d * al - &L * &q * a * b * ga + &L * &q * c * d * be -
                &L * b * c * de)
                    (b * d * al - &L * b * b * ga +
                     &q * d * d * be - b * d * de)
                         ((&L * &q) *
                          (--(a * c * al) + &q * a * a * ga - &L * c * c * be +
                                                                   a * c * de))
                                                                       (--(&L *
                                                                           b *
                                                                           c *
                                                                           al)
                                                                           +
                                                                           &L *
                                    &q * a * b * ga - &L * &q * c * d * be +
                                                               &q * a * d *
                                                                   de):mat2)`
                                                                   THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ;
              GSYM INT_OF_NUM_MUL] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    CONV_TAC INTEGER_RULE;
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING]);;

let ALMAT_HNF_CONJ = prove
 (`!L q W n R.
        ~(q = 0) /\ ~(n = 0) /\ coprime(n,L * q) /\ almat (L * q) q W /\
        R IN hecke_matrices n
        ==> ?h R'. h IN congruence_subgroup_0 (L * q) /\
            R' IN hecke_matrices n /\
                   ring_matrix_mul integer_ring W R =
                       ring_matrix_mul integer_ring h
                           (ring_matrix_mul integer_ring R' W)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `q:num`; `W:mat2`] ALMAT_PARAM) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  UNDISCH_TAC `R IN hecke_matrices n` THEN
  GEN_REWRITE_TAC LAND_CONV [IN_HECKE_MATRICES] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:num` (X_CHOOSE_THEN `be:num`
    (X_CHOOSE_THEN `de:num` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `(S:mat2) =
       (ring_mat2 (&q * a * d * &al - &L * &q * a * c * &be - &L * b * c * &de)
             (--(a * b * &al) + &q * a * a * &be + a * b * &de)
             ((&L * &q) * (c * d * &al - &L * c * c * &be - c * d * &de))
             (--(&L * b * c * &al) + &L * &q * a * c * &be +
              &q * a * d * &de):mat2)` THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (S:mat2) = &n` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (term_match [] `a * d = n:num`) (concl th))) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    UNDISCH_TAC `&q * a * d - &L * b * c:int = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`S:mat2`; `n:num`] HNF_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:mat2` (X_CHOOSE_THEN `R':mat2`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`h:mat2`; `R':mat2`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(R':mat2) IN hecke_matrices n` THEN
    GEN_REWRITE_TAC LAND_CONV [IN_HECKE_MATRICES] THEN
    DISCH_THEN(X_CHOOSE_THEN `a':num` (X_CHOOSE_THEN `b':num`
      (X_CHOOSE_THEN `d':num` STRIP_ASSUME_TAC))) THEN
    UNDISCH_TAC `(h:mat2) IN group_carrier modular_group` THEN
    UNDISCH_TAC `(S:mat2) = ring_matrix_mul integer_ring h (R':mat2)` THEN
    EXPAND_TAC "S" THEN
    UNDISCH_TAC `(R':mat2) = (ring_mat2 (&a') (&b') (&0) (&d'):mat2)` THEN
    DISCH_THEN SUBST1_TAC THEN SPEC_TAC(`h:mat2`,`h:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
    MAP_EVERY X_GEN_TAC [`h1:int`; `h2:int`; `h3:int`; `h4:int`] THEN
    STRIP_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `coprime(&a':int,&(L * q))` MP_TAC THENL
     [REWRITE_TAC[GSYM num_coprime] THEN
      UNDISCH_TAC `coprime(n,L * q)` THEN
      UNDISCH_TAC `a' * d' = (n:num)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!x c c' m:int. m divides c /\ c = c' * x
                     ==> coprime(x,m) ==> m divides c'`) THEN
    EXISTS_TAC
     `(&L * &q) * (c * d * &al - &L * c * c * &be - c * d * &de):int` THEN
    CONJ_TAC THENL [CONV_TAC INTEGER_RULE; ASM_INT_ARITH_TAC];
    REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (term_match [] `(S:mat2) = ring_matrix_mul integer_ring h (R':mat2)`)
      (concl th))) THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
    UNDISCH_TAC `&q * a * d - &L * b * c:int = &1` THEN CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* Cross-level strong multiplicity one at level N, and the nested case.      *)
(* ------------------------------------------------------------------------- *)

let almo = new_definition
 `almo N k <=>
        !M M' f g.
          M divides N /\ M' divides N /\ normnew M k f /\ normnew M' k g /\
          (!n. ~(n = 0) /\ coprime(n,N)
           ==> qcoefficient (&1) f n = qcoefficient (&1) g n)
          ==> M = M' /\ !z. z IN upper_halfplane ==> f z = g z`;;

(* ------------------------------------------------------------------------- *)
(* Independence, bases and dimension for spaces of functions on the upper   *)
(* half-plane.                                                              *)
(* ------------------------------------------------------------------------- *)

let findep = new_definition
 `findep (B:(complex->complex)->bool) <=>
        FINITE B /\
        !c. (!z. z IN upper_halfplane ==> vsum B (\b. c b * b z) = Cx(&0))
            ==> !b. b IN B ==> c b = Cx(&0)`;;

let fbasis = new_definition
 `fbasis S (B:(complex->complex)->bool) <=>
        B SUBSET S /\ findep B /\
        !f. f IN S ==> ?c. !z. z IN upper_halfplane
            ==> f z = vsum B (\b. c b * b z)`;;

let fdim = new_definition
 `fdim (S:(complex->complex)->bool) =
        @d. ?B. fbasis S B /\ CARD B = d`;;

let FINDEP_CARD_LE = prove
 (`!d S B. fspace S /\ fdimle d S /\ B SUBSET S /\ findep B
           ==> CARD B <= d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[findep] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`d:num`; `S:(complex->complex)->bool`;
                 `\f:complex->complex. f`; `B:(complex->complex)->bool`]
    FDIMLE_LIN_DEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET]; REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(complex->complex)->complex`
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b0:complex->complex` STRIP_ASSUME_TAC)
       ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:(complex->complex)->complex` o
    check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `b0:complex->complex`) THEN
  ASM_REWRITE_TAC[]);;

let FBASIS_FDIMLE = prove
 (`!S B. fspace S /\ fbasis S B ==> fdimle (CARD B) S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fbasis; findep] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`B:(complex->complex)->bool`;
                 `CARD(B:(complex->complex)->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->complex->complex` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
    check (fun th -> is_forall(concl th) &&
             can (find_term ((=) `S:(complex->complex)->bool`)) (concl th) &&
             can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "vsum"))
                 (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `cf:(complex->complex)->(complex->complex)->complex`
    (ASSUME_TAC o REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP])) THEN
  SUBGOAL_THEN
   `!f g a b. (f:complex->complex) IN S /\ (g:complex->complex) IN S
              ==> !x. x IN B
                      ==> (cf:(complex->complex)->(complex->complex)->complex)
                            (\z. a * f z + b * g z) x =
                          a * cf f x + b * cf g x`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:complex->complex`; `g:complex->complex`;
                         `a:complex`; `b:complex`] THEN
    STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
    SUBGOAL_THEN `(\z. a * f z + b * (g:complex->complex) z) IN S`
    ASSUME_TAC THENL [ASM_MESON_TAC[FSPACE_LINEAR]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "vsum"))
          (concl th) &&
      not(can (find_term ((=) `cf:(complex->complex)->
        (complex->complex)->complex`)) (concl th)))) THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_SUB_RDISTRIB; COMPLEX_ADD_RDISTRIB] THEN
    ASM_SIMP_TAC[VSUM_SUB; VSUM_ADD; GSYM COMPLEX_MUL_ASSOC;
                 VSUM_COMPLEX_LMUL] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`\z. a * f z + b * (g:complex->complex) z`; `z:complex`]
        th) THEN
      MP_TAC(SPECL [`f:complex->complex`; `z:complex`] th) THEN
      MP_TAC(SPECL [`g:complex->complex`; `z:complex`] th)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[fdimle] THEN
  EXISTS_TAC `\f n. if n < CARD(B:(complex->complex)->bool)
                    then (cf:(complex->complex)->(complex->complex)->complex)
                         f (e n)
                    else Cx(&0)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:complex->complex`; `g:complex->complex`;
                         `a:complex`; `b:complex`] THEN
    STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `f:complex->complex` THEN STRIP_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:complex->complex`; `z:complex`] o
    check (fun th -> can (find_term ((=) `cf:(complex->complex)->
      (complex->complex)->complex`)) (concl th) && is_forall(concl th) &&
      not(can (find_term ((=) `a:complex`)) (concl th)) &&
      not(can (find_term ((=) `CARD(B:(complex->complex)->bool)`))
              (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `x:complex->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN
  SUBGOAL_THEN
   `?m. m < CARD(B:(complex->complex)->bool) /\
        (e:num->complex->complex) m = x`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `CARD(B:(complex->complex)->bool)`)) (concl th) &&
    can (find_term ((=) `cf:(complex->complex)->
      (complex->complex)->complex`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO]);;

let FBASIS_CARD_UNIQUE = prove
 (`!S B1 B2. fspace S /\ fbasis S B1 /\ fbasis S B2 ==> CARD B1 = CARD B2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THEN
  MATCH_MP_TAC FINDEP_CARD_LE THEN EXISTS_TAC `S:(complex->complex)->bool` THEN
  ASM_SIMP_TAC[FBASIS_FDIMLE] THEN ASM_SMT_TAC[fbasis]);;

let FDIM_BASIS = prove
 (`!S B. fspace S /\ fbasis S B ==> fdim S = CARD B`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fdim] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `d:num` THEN REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `B':(complex->complex)->bool`
      STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FBASIS_CARD_UNIQUE THEN
    EXISTS_TAC `S:(complex->complex)->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `B:(complex->complex)->bool` THEN
    ASM_REWRITE_TAC[]]);;

let FSPACE_FSPAN = prove
 (`!B:(complex->complex)->bool.
        FINITE B
        ==> fspace
            {f | ?c. !z. z IN upper_halfplane
             ==> f z = vsum B (\b. c b * b z)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fspace; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `\b:complex->complex. Cx(&0)` THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `g:complex->complex`;
                         `a:complex`; `b:complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_TAC `c1:(complex->complex)->complex`)
      (X_CHOOSE_TAC `c2:(complex->complex)->complex`)) THEN
    EXISTS_TAC `\x:complex->complex. a * c1 x + b * c2 x` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[COMPLEX_ADD_RDISTRIB; VSUM_ADD; GSYM COMPLEX_MUL_ASSOC;
                 VSUM_COMPLEX_LMUL];
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `g:complex->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_TAC `c:(complex->complex)->complex`) ASSUME_TAC) THEN
    EXISTS_TAC `c:(complex->complex)->complex` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Eigenforms with different eigenvalues are independent, and so are the     *)
(* dilates h(dz) of a single form with a(1) <> 0.                            *)
(* ------------------------------------------------------------------------- *)

let EIGEN_SEPARATE = prove
 (`!N k. 1 <= k
         ==> !J:A->bool.
               FINITE J
               ==> !G lam.
                     (!i. i IN J
                      ==> cusp_form k (congruence_subgroup_0 N) (G i)) /\
                     (!i n z. i IN J /\ ~(n = 0) /\ coprime(n,N) /\
                      z IN upper_halfplane
                              ==> hecke n k (G i) z = lam i n * G i z) /\
                     (!i j. i IN J /\ j IN J /\ ~(i = j)
                            ==> ?n. ~(n = 0) /\ coprime(n,N) /\
                                    ~(lam i n = lam j n)) /\
                     (!z. z IN upper_halfplane ==> vsum J (\i. G i z) = Cx(&0))
                     ==> !i z. i IN J /\ z IN upper_halfplane
                         ==> G i z = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`i0:A`; `J:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`G:A->complex->complex`; `lam:A->num->complex`] THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i z. i IN J /\ z IN upper_halfplane
       ==> (G:A->complex->complex) i z = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i1:A` THEN X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(i1:A = i0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `(i1:A) IN J` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`i1:A`; `i0:A`] o check (fun th ->
      can (find_term ((=) `lam:A->num->complex`)) (concl th) &&
      can (find_term is_exists) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> vsum J (\i. ((lam:A->num->complex) i n - lam i0 n) *
                          (G:A->complex->complex) i z) = Cx(&0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `hecke n k (\z. vsum ((i0:A) INSERT J)
                           (\i. Cx(&1) * (G:A->complex->complex) i z)) z =
        Cx(&0)`
      MP_TAC THENL
       [MATCH_MP_TAC EQ_TRANS THEN
        EXISTS_TAC `hecke n k (\z. Cx(&0)) z` THEN CONJ_TAC THENL
         [MATCH_MP_TAC HECKE_UHP_EQ THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
          REWRITE_TAC[COMPLEX_MUL_LID] THEN
          FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
            is_forall(concl th) &&
            can (find_term ((=) `(i0:A) INSERT J`)) (concl th) &&
            not(can (find_term ((=) `lam:A->num->complex`)) (concl th)))) THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[HECKE_ZERO]];
        ALL_TAC] THEN
      SIMP_TAC[HECKE_VSUM; FINITE_INSERT; VSUM_CLAUSES;
               ASSUME `FINITE (J:A->bool)`; ASSUME `~(n = 0)`;
               ASSUME `~((i0:A) IN J)`] THEN
      REWRITE_TAC[COMPLEX_MUL_LID] THEN
      SUBGOAL_THEN
       `vsum J (\i. hecke n k ((G:A->complex->complex) i) z) =
        vsum J (\i. (lam:A->num->complex) i n * G i z)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:A` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `hecke n k ((G:A->complex->complex) i0) z =
        (lam:A->num->complex) i0 n * G i0 z`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "vsum"))
            (concl th) &&
        not(can (find_term ((=) `lam:A->num->complex`)) (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[VSUM_CLAUSES; ASSUME `FINITE (J:A->bool)`;
               ASSUME `~((i0:A) IN J)`] THEN
      SIMP_TAC[COMPLEX_SUB_RDISTRIB; VSUM_SUB; VSUM_COMPLEX_LMUL;
               ASSUME `FINITE (J:A->bool)`] THEN
      REWRITE_TAC[COMPLEX_VEC_0] THEN
      SPEC_TAC(`vsum J (\i. (lam:A->num->complex) i n *
                            (G:A->complex->complex) i z)`,`A:complex`) THEN
      SPEC_TAC(`vsum J (\i. (G:A->complex->complex) i z)`,`B:complex`) THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REMOVE_THEN "IH" (MP_TAC o SPECL
     [`\i z. ((lam:A->num->complex) i n - lam i0 n) *
             (G:A->complex->complex) i z`;
      `lam:A->num->complex`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORM_CMUL THEN
        REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HECKE_CMUL] THEN
        REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`i1:A`; `w:complex`]) THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0];
    ALL_TAC] THEN
  REMOVE_THEN "IH" (K ALL_TAC) THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "vsum"))
        (concl th) &&
    not(can (find_term ((=) `lam:A->num->complex`)) (concl th)))) THEN
  ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  SUBGOAL_THEN `vsum J (\i. (G:A->complex->complex) i z) = Cx(&0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[COMPLEX_ADD_RID]]);;

let DILATE_INDEP = prove
 (`!k L N h D c.
        modular_form k (congruence_subgroup_0 L) h /\
            ~(qcoefficient (&1) h 1 = Cx(&0)) /\
        FINITE D /\ (!d. d IN D ==> ~(d = 0)) /\
        (!d. d IN D
         ==> modular_form k (congruence_subgroup_0 N) (\z. h(Cx(&d) * z))) /\
        (!z. z IN upper_halfplane
         ==> vsum D (\d. c d * h(Cx(&d) * z)) = Cx(&0))
        ==> !d. d IN D ==> c d = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC `d0:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. vsum D (\d. c d * h(Cx(&d) * z))) d0 = Cx(&0)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `qcoefficient (&1) (\z. vsum D (\d. c d * h(Cx(&d) * z))) =
      qcoefficient (&1) (\z. Cx(&0))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_SIMP_TAC[];
      SIMP_TAC[QCOEFF_CONST; REAL_LT_01; COND_ID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num`; `N:num`; `\d z. (h:complex->complex)(Cx(&d) * z)`;
                 `c:num->complex`; `D:num->bool`] QCOEFF_VSUM_GAMMA0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vsum D (\d. c d * qcoefficient (&1) (\z. h(Cx(&d) * z)) d0) =
    vsum D (\d. if d = d0 then c d0 * qcoefficient (&1) h 1 else vec 0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:num`; `L:num`; `d:num`; `h:complex->complex`]
      QCOEFF_DILATE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    ASM_CASES_TAC `d:num = d0` THENL
     [ASM_SIMP_TAC[DIVIDES_REFL; DIV_REFL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    SUBGOAL_THEN `(c:num->complex) d = Cx(&0)`
      (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO]) THEN
    SUBGOAL_THEN `d < d0:num` MP_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `d <= d0 /\ ~(d = d0) ==> d < d0:num`) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`d:num`; `d0:num`] DIVIDES_LE) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `d0:num`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_DELTA] THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE]);;

let DIVISOR_NZ = prove
 (`!N M. ~(N = 0) /\ M divides N ==> ~(M = 0) /\ ~(N DIV M = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `M divides N` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ASM_SIMP_TAC[DIV_EQ_0; NOT_LT] THEN
    MP_TAC(SPECL [`M:num`; `N:num`] DIVIDES_LE) THEN ASM_REWRITE_TAC[]]);;

let DIVISOR_DILATE_FACTS = prove
 (`!N M d. ~(N = 0) /\ M divides N /\ d divides (N DIV M)
           ==> ~(M = 0) /\ ~(d = 0) /\ d divides N /\ (M * d) divides N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `M divides N` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `M:num`] DIV_MUL_EQ) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `d divides (N DIV M)` THEN UNDISCH_TAC `~(N = 0)` THEN
  SPEC_TAC(`N DIV M`,`L:num`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `N:num`)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `d divides L` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(L * M = 0)` THEN ASM_REWRITE_TAC[MULT_CLAUSES];
    UNDISCH_TAC `d divides L` THEN CONV_TAC NUMBER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Indexed families: independence gives injectivity and independent images.  *)
(* ------------------------------------------------------------------------- *)

let IINDEP_INJ = prove
 (`!J (u:A->complex->complex) i j.
        FINITE J /\
        (!c. (!z. z IN upper_halfplane ==> vsum J (\x. c x * u x z) = Cx(&0))
             ==> !x. x IN J ==> c x = Cx(&0)) /\
        i IN J /\ j IN J /\ (!z. z IN upper_halfplane ==> u i z = u j z)
        ==> i = j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `i:A = j` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `\x:A. if x = i then Cx(&1) else if x = j then --Cx(&1) else Cx(&0)`) THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x:A. (if x = i then Cx(&1) else if x = j then --Cx(&1) else Cx(&0)) *
            (u:A->complex->complex) x z =
            (if x = i then u i z else vec 0) +
            (if x = j then --(u j z) else vec 0)`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `x:A` THEN ASM_CASES_TAC `x:A = i` THEN
      ASM_REWRITE_TAC[COMPLEX_VEC_0] THENL
       [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      ASM_CASES_TAC `x:A = j` THEN ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
      CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[VSUM_ADD; VSUM_DELTA] THEN
      ASM_SIMP_TAC[COMPLEX_VEC_0] THEN CONV_TAC COMPLEX_RING];
    DISCH_THEN(MP_TAC o SPEC `i:A`) THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]]);;

let FINDEP_DISTINCT = prove
 (`!B f g. findep B /\ f IN B /\ g IN B /\
  (!z. z IN upper_halfplane ==> f z = g z)
           ==> f = g`,
  REWRITE_TAC[findep] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC IINDEP_INJ THEN
  MAP_EVERY EXISTS_TAC
   [`B:(complex->complex)->bool`; `\b:complex->complex. b`] THEN
  ASM_REWRITE_TAC[]);;

let IINDEP_IMAGE = prove
 (`!J (u:A->complex->complex).
        FINITE J /\
        (!c. (!z. z IN upper_halfplane ==> vsum J (\x. c x * u x z) = Cx(&0))
             ==> !x. x IN J ==> c x = Cx(&0))
        ==> findep (IMAGE u J) /\ CARD(IMAGE u J) = CARD J`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN J /\ y IN J /\ (u:A->complex->complex) x = u y ==> x = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IINDEP_INJ THEN
    MAP_EVERY EXISTS_TAC [`J:A->bool`; `u:A->complex->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[findep; FINITE_IMAGE] THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `c:(complex->complex)->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `\x:A. (c:(complex->complex)->complex) (u x)` o check (fun th ->
     is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`u:A->complex->complex`;
                 `\b:complex->complex.
                    (c:(complex->complex)->complex) b * b z`;
                 `J:A->bool`] VSUM_IMAGE) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let FSPAN_ELEMENT = prove
 (`!A g:complex->complex.
        FINITE A /\ g IN A
        ==> g IN
            {f | ?c. !z. z IN upper_halfplane
             ==> f z = vsum A (\b. c b * b z)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `\b:complex->complex. if b = g then Cx(&1) else Cx(&0)` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\b:complex->complex. (if b = g then Cx(&1) else Cx(&0)) * b z) =
    (\b. if b = g then g z else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `b:complex->complex` THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ASM_REWRITE_TAC[VSUM_DELTA]]);;

let CARD_DEPENDENT_PRODUCT = prove
 (`!s:A->bool t:A->B->bool.
        FINITE s /\ (!i. i IN s ==> FINITE(t i))
        ==> CARD {i,j | i IN s /\ j IN t i} = nsum s (\i. CARD(t i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `{i,j | i IN s /\ j IN (t:A->B->bool) i}` CARD_EQ_NSUM) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`s:A->bool`; `t:A->B->bool`; `\i:A j:B. 1`]
    NSUM_NSUM_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\(i,j). 1):A#B->num = (\x. 1)`
    (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC NSUM_EQ THEN
  ASM_SIMP_TAC[CARD_EQ_NSUM]);;

let NSUM_DEPENDENT_FST = prove
 (`!s:A->bool t:A->B->bool g.
        FINITE s /\ (!i. i IN s ==> FINITE(t i))
        ==> nsum {i,j | i IN s /\ j IN t i} (\p. g(FST p)) =
            nsum s (\i. g i * CARD(t i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `t:A->B->bool`; `\i:A j:B. (g:A->num) i`]
    NSUM_NSUM_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\(i,j). (g:A->num) i):A#B->num = (\p. g(FST p))`
    (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC NSUM_EQ THEN
  ASM_SIMP_TAC[NSUM_CONST] THEN REWRITE_TAC[MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Bases of the new subspaces, and the family of the h(dz).                  *)
(* ------------------------------------------------------------------------- *)

let newbasis = new_definition
 `newbasis M k (B:(complex->complex)->bool) <=>
        fbasis (newspace M k) B /\ !h. h IN B ==> normnew M k h`;;

let alfam = new_definition
 `alfam N (B:num->(complex->complex)->bool) =
        {(\z. h(Cx(&d) * z)) | M,h,d |
         M divides N /\ h IN B M /\ d divides (N DIV M)}`;;

let ALFAM_IMAGE = prove
 (`!N B. alfam N B =
         IMAGE (\p z. SND(FST p) (Cx(&(SND p)) * z))
               {i,d | i IN {M,h | M IN {M | M divides N} /\ h IN B M} /\
                      d IN {d | d divides (N DIV FST i)}}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[alfam; EXTENSION; IN_IMAGE] THEN
  X_GEN_TAC `x:complex->complex` THEN
  REWRITE_TAC[EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `M:num` (X_CHOOSE_THEN `h:complex->complex`
    (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`M:num`; `h:complex->complex`; `d:num`] THEN
  ASM_REWRITE_TAC[]);;

let FINITE_ALFAM = prove
 (`!N B. ~(N = 0) /\ (!M. M divides N ==> FINITE(B M))
         ==> FINITE(alfam N B)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ALFAM_IMAGE] THEN
  MATCH_MP_TAC FINITE_IMAGE THEN
  MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; IN_ELIM_THM];
    REWRITE_TAC[FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`M:num`; `h:complex->complex`] THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_DIVISORS THEN
    MP_TAC(SPECL [`N:num`; `M:num`] DIVISOR_NZ) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Characters on Gamma0(N): norm 1, trivial on Gamma(N).                     *)
(* ------------------------------------------------------------------------- *)

let ZCHAR_GAMMA0_NORM = prove
 (`!N chi A. ~(N = 0) /\ dirichlet_character N chi /\
  A IN congruence_subgroup_0 N
             ==> norm(chi (num_of_int ((A$2$2) rem &N))) = &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= phi N` ASSUME_TAC THENL
   [ASM_CASES_TAC `N = 1` THEN ASM_REWRITE_TAC[PHI_1; LE_REFL] THEN
    MATCH_MP_TAC PHI_LOWERBOUND_1 THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `chi:num->complex`; `A:mat2`] ZCHAR_GAMMA0_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL
         [`norm((chi:num->complex) (num_of_int (((A:mat2)$2$2) rem &N)))`; `phi
          N`]
    REAL_POW_EQ_1_IMP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; REWRITE_TAC[REAL_ABS_NORM]]);;

let ZCHAR_GAMMA0_CNJ = prove
 (`!N chi A. ~(N = 0) /\ dirichlet_character N chi /\
  A IN congruence_subgroup_0 N
             ==> cnj(chi (num_of_int ((A$2$2) rem &N))) *
                 chi (num_of_int ((A$2$2) rem &N)) =
                 Cx(&1) /\
                 chi (num_of_int ((A$2$2) rem &N)) *
                     cnj(chi (num_of_int ((A$2$2) rem &N))) =
                 Cx(&1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ZCHAR_GAMMA0_NORM) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_CNJ] THEN REWRITE_TAC[COMPLEX_POW_ONE]);;

let ZCHAR_GAMMA0_NZ = prove
 (`!N chi A. ~(N = 0) /\ dirichlet_character N chi /\
  A IN congruence_subgroup_0 N
             ==> ~(chi (num_of_int ((A$2$2) rem &N)) = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ZCHAR_GAMMA0_NORM) THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Basic facts about S_k(N,chi).                                             *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_CHAR_INVARIANT = prove
 (`!k N chi f.
        cusp_form_char k N chi f
        ==> !A w. A IN congruence_subgroup_0 N /\ w IN upper_halfplane
                  ==> modular_slash (&k) A f w =
                      chi (num_of_int ((A$2$2) rem &N)) * f w`,
  SIMP_TAC[CUSP_FORM_CHAR_MULT; cusp_form_mult]);;

let CUSP_FORM_CHAR_HOLOMORPHIC = prove
 (`!k N chi f. cusp_form_char k N chi f ==> f holomorphic_on upper_halfplane`,
  SIMP_TAC[CUSP_FORM_CHAR_MULT; cusp_form_mult]);;

let CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR = prove
 (`!k N chi f. cusp_form_char k N chi f ==> modular_form_char k N chi f`,
  REWRITE_TAC[CUSP_FORM_CHAR_MULT; MODULAR_FORM_CHAR_MULT;
              CUSP_FORM_MULT_IMP_MODULAR_FORM_MULT]);;

let CUSP_FORM_CHAR_ZERO = prove
 (`!k N chi. cusp_form_char k N chi (\z. Cx(&0))`,
  REWRITE_TAC[CUSP_FORM_CHAR_MULT; cusp_form_mult; SLASH_0;
              HOLOMORPHIC_ON_CONST;
              COMPLEX_MUL_RZERO; LIM_NULL_AT_IM_POSINFINITY; COMPLEX_NORM_0]
              THEN
  MESON_TAC[REAL_LT_IMP_LE]);;

let CUSP_FORM_CHAR_LINEAR = prove
 (`!k N chi a b f g.
        cusp_form_char k N chi f /\ cusp_form_char k N chi g
        ==> cusp_form_char k N chi (\z. a * f z + b * g z)`,
  REWRITE_TAC[CUSP_FORM_CHAR_MULT] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CUSP_FORM_MULT_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC CUSP_FORM_MULT_CMUL THEN ASM_REWRITE_TAC[]);;

let CUSP_FORM_CHAR_EQ = prove
 (`!k N chi f g.
        (!z. z IN upper_halfplane ==> f z = g z)
        ==> (cusp_form_char k N chi f <=> cusp_form_char k N chi g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CUSP_FORM_CHAR_MULT] THEN
  MATCH_MP_TAC CUSP_FORM_MULT_EQ THEN ASM_REWRITE_TAC[GAMMA0_SUBSET_SL2Z]);;

(* ------------------------------------------------------------------------- *)
(* petersson0 is an inner product on S_k(N,chi).                             *)
(* ------------------------------------------------------------------------- *)

let FSPACE_CUSP_CHAR = prove
 (`!N k chi. fspace {f | cusp_form_char k N chi f}`,
  REWRITE_TAC[fspace; IN_ELIM_THM; CUSP_FORM_CHAR_ZERO;
              CUSP_FORM_CHAR_LINEAR] THEN
  MESON_TAC[CUSP_FORM_CHAR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Pointwise and integral identities for the adjoint of T_p with character.  *)
(* ------------------------------------------------------------------------- *)

let ZCHAR_GAMMA0_MUL = prove
 (`!N chi A (B:mat2). ~(N = 0) /\ dirichlet_character N chi /\
  A IN congruence_subgroup_0 N
               ==> chi
                   (num_of_int
                    (((ring_matrix_mul integer_ring A B)$2$2) rem &N)) =
                   chi (num_of_int ((A$2$2) rem &N)) *
                       chi (num_of_int ((B$2$2) rem &N))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL] THEN
  MATCH_MP_TAC ZCHAR_CONG_INT THEN
  UNDISCH_TAC `(A:mat2) IN congruence_subgroup_0 N` THEN
  SPEC_TAC(`A:mat2`,`A:mat2`) THEN SPEC_TAC(`B:mat2`,`B:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Basic operator facts for the T_n with character.                          *)
(* ------------------------------------------------------------------------- *)

let HECKEW_LINEAR = prove
 (`!wt n k a b f g z.
        ~(n = 0)
        ==> heckew wt n k (\w. a * f w + b * g w) z =
            a * heckew wt n k f z + b * heckew wt n k g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckew; SLASH_LINEAR_FUN] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD; FINITE_HECKE_MATRICES]
  THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let CUSP_FORM_CHAR_CMUL = prove
 (`!k N chi c f.
        cusp_form_char k N chi f ==> cusp_form_char k N chi (\z. c * f z)`,
  REWRITE_TAC[CUSP_FORM_CHAR_MULT; CUSP_FORM_MULT_CMUL]);;

let HECKEW_CUSP_FORM_CHAR = prove
 (`!N chi n k f.
        ~(N = 0) /\ dirichlet_character N chi /\ ~(n = 0) /\ coprime(n,N) /\
        cusp_form_char k N chi f
        ==> cusp_form_char k N chi (heckew chi n k f)`,
  MESON_TAC[HECKEW_MODULAR_FORM_CHAR]);;

(* ------------------------------------------------------------------------- *)
(* Functions equal to their width-1 q-expansion: coefficient tools.          *)
(* ------------------------------------------------------------------------- *)

let qexp1 = new_definition
 `qexp1 (f:complex->complex) <=>
        !z. z IN upper_halfplane
            ==> ((\n. qcoefficient (&1) f n * nome (&1) z pow n) sums f z)
                (from 0)`;;

let QEXP1_CHAR = prove
 (`!k N chi f.
        ~(N = 0) /\ dirichlet_character N chi /\ modular_form_char k N chi f
        ==> qexp1 f`,
  REWRITE_TAC[qexp1] THEN MESON_TAC[MODULAR_FORM_CHAR_QEXPANSION]);;

let QEXP1_CUSP_CHAR = prove
 (`!k N chi f.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char k N chi f
        ==> qexp1 f`,
  MESON_TAC[QEXP1_CHAR; CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR]);;

let QCOEFF_DILATE_QEXP1 = prove
 (`!d g. ~(d = 0) /\ qexp1 g
         ==> qcoefficient (&1) (\z. g(Cx(&d) * z)) =
             \n. if d divides
                 n then qcoefficient (&1) g (n DIV d) else Cx(&0)`,
  REWRITE_TAC[qexp1] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&d) * z`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC UHP_CMUL_NUM THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[QNOME_1_CMUL_NUM] THEN
  MP_TAC(ISPECL [`\n. qcoefficient (&1) g n * (nome (&1) z pow d) pow n`;
                 `(g:complex->complex)(Cx(&d) * z)`; `d:num`] SUMS_DILATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[COMPLEX_POW_POW] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]);;

let QEXP1_DILATE = prove
 (`!d g. ~(d = 0) /\ qexp1 g ==> qexp1 (\z. g(Cx(&d) * z))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP QCOEFF_DILATE_QEXP1 o
    CONJ (ASSUME `~(d = 0)`)) THEN
  UNDISCH_TAC `qexp1 g` THEN REWRITE_TAC[qexp1] THEN DISCH_TAC THEN
  DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&d) * z`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC UHP_CMUL_NUM THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[QNOME_1_CMUL_NUM] THEN
  MP_TAC(ISPECL [`\n. qcoefficient (&1) g n * (nome (&1) z pow d) pow n`;
                 `(g:complex->complex)(Cx(&d) * z)`; `d:num`] SUMS_DILATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[COMPLEX_POW_POW] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]);;

let QCOEFF_VSUM_QEXP1 = prove
 (`!(f:A->complex->complex) c J.
        FINITE J /\ (!j. j IN J ==> qexp1 (f j))
        ==> qcoefficient (&1) (\z. vsum J (\j. c j * f j z)) =
            \n. vsum J (\j. c j * qcoefficient (&1) (f j) n)`,
  REWRITE_TAC[qexp1] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
  MP_TAC(ISPECL
   [`\j n. ((c:A->complex) j * qcoefficient (&1) ((f:A->complex->complex) j) n)
    *
           nome (&1) z pow n`;
    `\j. (c:A->complex) j * (f:A->complex->complex) j z`;
    `J:A->bool`; `from 0`] SUMS_VSUM_FAMILY_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `j:A` THEN DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[]);;

let QCOEFF_QEXP1_LINEAR = prove
 (`!f g a b.
        qexp1 f /\ qexp1 g
        ==> qcoefficient (&1) (\z. a * f z + b * g z) =
            \n. a * qcoefficient (&1) f n + b * qcoefficient (&1) g n`,
  REWRITE_TAC[qexp1] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_ADD_RDISTRIB; GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[]);;

let QCOEFF_ZERO_QEXP1 = prove
 (`!f. qexp1 f /\ (!n. qcoefficient (&1) f n = Cx(&0))
       ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REWRITE_TAC[qexp1] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`(\n. Cx(&0)):num->complex`; `from 0`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0]);;

let QCOEFF_EQ_QEXP1 = prove
 (`!f g. qexp1 f /\ qexp1 g /\
  (!n. qcoefficient (&1) f n = qcoefficient (&1) g n)
         ==> !z. z IN upper_halfplane ==> f z = g z`,
  REWRITE_TAC[qexp1] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`\n. qcoefficient (&1) g n * nome (&1) z pow n`; `from 0`] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `f:complex->complex`)) (concl th))) THEN
  ASM_REWRITE_TAC[]);;

let QEXP1_LINEAR = prove
 (`!f g a b. qexp1 f /\ qexp1 g ==> qexp1 (\z. a * f z + b * g z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:complex->complex`; `g:complex->complex`; `a:complex`;
                `b:complex`] QCOEFF_QEXP1_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[qexp1; th]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[qexp1]) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_ADD_RDISTRIB; GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lower levels with character chi, using chi only on numbers prime to N.    *)
(* ------------------------------------------------------------------------- *)

let charlev = new_definition
 `charlev M N (chi:num->complex) <=>
        !a b. coprime(a,N) /\ coprime(b,N) /\ (a == b) (mod M)
              ==> chi a = chi b`;;

let cusp_form_lchar = new_definition
 `cusp_form_lchar k M N (chi:num->complex) g <=>
        g holomorphic_on upper_halfplane /\
        (!A z d. A IN congruence_subgroup_0 M /\ z IN upper_halfplane /\
         coprime(d,N) /\
                 (&d == A$2$2) (mod &M)
                 ==> modular_slash (&k) A g z = chi d * g z) /\
        (!A. A IN group_carrier modular_group
         ==> ((modular_slash (&k) A g) --> Cx(&0)) at_im_posinfinity)`;;

let CUSP_FORM_LCHAR_SELF = prove
 (`!k N chi g.
        ~(N = 0) /\ dirichlet_character N chi
        ==> (cusp_form_lchar k N N chi g <=> cusp_form_char k N chi g)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cusp_form_lchar; CUSP_FORM_CHAR_MULT; cusp_form_mult] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `A:mat2`] GAMMA0_D_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`A:mat2`; `z:complex`; `num_of_int((A:mat2)$2$2 rem &N)`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`; `d:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(&d == (A:mat2)$2$2) (mod &N)` THEN CONV_TAC INTEGER_RULE]);;

let LCHAR_MONO = prove
 (`!k M M' N chi g.
        M divides M' /\ cusp_form_lchar k M N chi g
        ==> cusp_form_lchar k M' N chi g`,
  REWRITE_TAC[cusp_form_lchar] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[GAMMA0_MONO; SUBSET];
    UNDISCH_TAC `M divides M'` THEN
    UNDISCH_TAC `(&d == (A:mat2)$2$2) (mod &M')` THEN
    REWRITE_TAC[num_divides] THEN CONV_TAC INTEGER_RULE]);;

let LCHAR_ZERO = prove
 (`!k M N chi g.
        M divides N /\ ~(charlev M N chi) /\ cusp_form_lchar k M N chi g
        ==> !z. z IN upper_halfplane ==> g z = Cx(&0)`,
  REWRITE_TAC[charlev; cusp_form_lchar; NOT_FORALL_THM; NOT_IMP] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC))
    STRIP_ASSUME_TAC)) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?x y:int. x * &a - y * &M = &1` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!a m:int. coprime(a,m) ==> ?x y. x * a - y * m = &1`) THEN
    REWRITE_TAC[GSYM num_coprime] THEN
    UNDISCH_TAC `coprime(a,N)` THEN UNDISCH_TAC `M divides N` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 x y (&M) (&a):mat2) IN
      congruence_subgroup_0 M` ASSUME_TAC THENL
   [REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN CONJ_TAC THENL
     [UNDISCH_TAC `x * &a - y * &M:int = &1` THEN INT_ARITH_TAC;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&b:int == &a) (mod &M)` ASSUME_TAC THENL
   [UNDISCH_TAC `(a:num == b) (mod M)` THEN REWRITE_TAC[num_congruent] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th ->
    MP_TAC(SPECL [`(ring_mat2 x y (&M) (&a):mat2)`; `z:complex`; `a:num`] th)
    THEN
    MP_TAC(SPECL [`(ring_mat2 x y (&M) (&a):mat2)`; `z:complex`; `b:num`] th))
    o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "modular_slash"))
          (concl th) &&
      not(can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "at_im_posinfinity"))
                 (concl th)))) THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT; INTEGER_RULE `!x n:int. (x == x)
                  (mod n)`] THEN
  DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `~((chi:num->complex) a = chi b)` THEN
  CONV_TAC COMPLEX_FIELD);;

let LCHAR_ZERO_FORM = prove
 (`!k M N chi. cusp_form_lchar k M N chi (\z. Cx(&0))`,
  REWRITE_TAC[cusp_form_lchar; SLASH_0; HOLOMORPHIC_ON_CONST;
              COMPLEX_MUL_RZERO; LIM_NULL_AT_IM_POSINFINITY; COMPLEX_NORM_0]
              THEN
  MESON_TAC[REAL_LT_IMP_LE]);;

let GAMMA0_DILATE_CONJ_D = prove
 (`!M d A. A IN congruence_subgroup_0 (M * d)
           ==> ?B. B IN congruence_subgroup_0 M /\ B$2$2 = A$2$2 /\
                   ring_matrix_mul integer_ring (ring_mat2 (&d) (&0) (&0) (&1))
                       A =
                   ring_matrix_mul integer_ring B
                       (ring_mat2 (&d) (&0) (&0) (&1))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT]
  THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `dd:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` SUBST_ALL_TAC) THEN
  EXISTS_TAC `(ring_mat2 a (&d * b) (&M * e) dd:mat2)` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ;
              RING_MAT2_COMPONENT] THEN REPEAT CONJ_TAC THENL
   [ASM_INT_ARITH_TAC;
    REWRITE_TAC[int_divides] THEN MESON_TAC[];
    INT_ARITH_TAC; INT_ARITH_TAC; INT_ARITH_TAC; INT_ARITH_TAC]);;

let LCHAR_DILATE = prove
 (`!k M N chi g d.
        ~(d = 0) /\ cusp_form_lchar k M N chi g
        ==> cusp_form_lchar k (M * d) N chi (\z. g(Cx(&d) * z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM(SPEC `k:num` SLASH_DILATE)] THEN
  UNDISCH_TAC `cusp_form_lchar k M N chi g` THEN
  REWRITE_TAC[cusp_form_lchar] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <
      ring_matrix_det integer_ring (ring_mat2 (&d) (&0) (&0) (&1):mat2)`
      ASSUME_TAC
      THENL
   [REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_RZERO;
                INT_SUB_RZERO;
                INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_SLASH];
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`; `e:num`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `d:num`; `A:mat2`] GAMMA0_DILATE_CONJ_D) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:mat2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (A:mat2) /\
        &0 < ring_matrix_det integer_ring (B:mat2)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SL2Z_DET_POS; GAMMA0_IN_SL2Z]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM SLASH_MUL] THEN ASM_SIMP_TAC[SLASH_MUL] THEN
    TRANS_TAC EQ_TRANS
     `modular_slash (&k) (ring_mat2 (&d) (&0) (&0) (&1):mat2)
         (\w. (chi:num->complex) e * (g:complex->complex) w) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(&e == (A:mat2)$2$2) (mod &(M * d))` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE;
      REWRITE_TAC[SLASH_CMUL]];
    MP_TAC(SPECL
           [`k:num`; `(ring_mat2 (&d) (&0) (&0) (&1):mat2)`;
            `g:complex->complex`]
      SLASH_AT_INFINITY_ALL) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* U_q with character: the cofactors of the coset action, and U_q itself.    *)
(* ------------------------------------------------------------------------- *)

let UACT_D = prove
 (`!N p A b1 b2 h.
        ~(p = 0) /\ A IN congruence_subgroup_0 N /\
        ring_matrix_mul integer_ring (ring_mat2 (&1) (&b1) (&0) (&p)) A =
        ring_matrix_mul integer_ring h (ring_mat2 (&1) (&b2) (&0) (&p))
        ==> (h$2$2 == A$2$2) (mod &N)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`h:mat2`; `A:mat2`] THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              INTEGER_MATRIX_MUL_MAT2; MAT2_EQ; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a1:int`; `a2:int`; `a3:int`; `a4:int`;
                       `h1:int`; `h2:int`; `h3:int`; `h4:int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&p * h4 = &p * (a4 - a3 * &b2):int` MP_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ] THEN
    DISCH_THEN SUBST1_TAC THEN UNDISCH_TAC `(&N:int) divides a3` THEN
    CONV_TAC INTEGER_RULE]);;

let UACT_SLASH_CHAR = prove
 (`!N chi p k f A M z.
        ~(N = 0) /\ dirichlet_character N chi /\ ~(p = 0) /\ p divides N /\
        (!B w. B IN congruence_subgroup_0 N /\ w IN upper_halfplane
               ==> modular_slash (&k) B f w =
                   chi (num_of_int ((B$2$2) rem &N)) * f w) /\
        A IN congruence_subgroup_0 N /\ M IN upmats p /\ z IN upper_halfplane
        ==> modular_slash (&k) A (modular_slash (&k) M f) z =
            chi (num_of_int ((A$2$2) rem &N)) *
                modular_slash (&k) (hact p A M) f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group /\
      M IN hecke_matrices p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_IN_SL2Z; UPMATS_SUBSET_HNF; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `p:num`; `A:mat2`; `M:mat2`] UACT) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`hact p A M`,`R:mat2`) THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring (A:mat2) /\
       &0 < ring_matrix_det integer_ring (M:mat2) /\
           &0 < ring_matrix_det integer_ring (h:mat2) /\
        &0 < ring_matrix_det integer_ring (R:mat2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SL2Z_DET_POS; HNF_DET_POS; GAMMA0_IN_SL2Z;
                  UPMATS_SUBSET_HNF; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(chi:num->complex) (num_of_int (((h:mat2)$2$2) rem &N)) =
      chi (num_of_int (((A:mat2)$2$2) rem &N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ZCHAR_CONG_INT THEN
    UNDISCH_TAC `ring_matrix_mul integer_ring (M:mat2) A =
        ring_matrix_mul integer_ring h (R:mat2)` THEN
    UNDISCH_TAC `(R:mat2) IN upmats p` THEN
    UNDISCH_TAC `(M:mat2) IN upmats p` THEN REWRITE_TAC[IN_UPMATS] THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:num` (SUBST1_TAC o CONJUNCT2)) THEN
    DISCH_THEN(X_CHOOSE_THEN `b2:num` (SUBST1_TAC o CONJUNCT2)) THEN
    DISCH_TAC THEN MATCH_MP_TAC UACT_D THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `b1:num`; `b2:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SLASH_MUL] THEN ASM_SIMP_TAC[SLASH_MUL] THEN
  TRANS_TAC EQ_TRANS
   `modular_slash (&k) R
       (\w. chi (num_of_int (((h:mat2)$2$2) rem &N)) * (f:complex->complex) w)
           z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[SLASH_CMUL]]);;

let UOP_INVARIANT_CHAR = prove
 (`!N chi p k f A z.
        ~(N = 0) /\ dirichlet_character N chi /\ ~(p = 0) /\ p divides N /\
        (!B w. B IN congruence_subgroup_0 N /\ w IN upper_halfplane
               ==> modular_slash (&k) B f w =
                   chi (num_of_int ((B$2$2) rem &N)) * f w) /\
        A IN congruence_subgroup_0 N /\ z IN upper_halfplane
        ==> modular_slash (&k) A (uop p k f) z =
            chi (num_of_int ((A$2$2) rem &N)) * uop p k f z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SLASH_UOP] THEN REWRITE_TAC[uop] THEN
  SUBGOAL_THEN
   `vsum (upmats p) (\M. modular_slash (&k) A (modular_slash (&k) M f) z) =
    chi (num_of_int ((A$2$2) rem &N)) *
        vsum (upmats p) (\M. modular_slash (&k) M f z)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_UPMATS] THEN
    TRANS_TAC EQ_TRANS
     `vsum (upmats p)
        ((\M. chi (num_of_int ((A$2$2) rem &N)) * modular_slash (&k) M f z) o
         hact p A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN MATCH_MP_TAC UACT_SLASH_CHAR THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`hact p A`;
                     `\M. chi (num_of_int (((A:mat2)$2$2) rem &N)) *
                         modular_slash (&k) M f z`;
                     `upmats p`] VSUM_IMAGE) THEN
      SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
       [ASM_MESON_TAC[GAMMA0_IN_SL2Z]; ALL_TAC] THEN
      ASM_SIMP_TAC[FINITE_UPMATS] THEN ANTS_TAC THENL
       [MESON_TAC[HACT_INJ; UPMATS_SUBSET_HNF; SUBSET; ASSUME `~(p = 0)`;
                  ASSUME `(A:mat2) IN group_carrier modular_group`];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(SPECL [`N:num`; `p:num`; `A:mat2`] UACT_PERMUTES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    CONV_TAC COMPLEX_RING]);;

let UOP_CUSP_FORM_CHAR = prove
 (`!N chi p k f.
        ~(N = 0) /\ dirichlet_character N chi /\ ~(p = 0) /\ p divides N /\
        cusp_form_char k N chi f
        ==> cusp_form_char k N chi (uop p k f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORM_CHAR_INVARIANT) THEN
  UNDISCH_TAC `cusp_form_char k N chi f` THEN
  REWRITE_TAC[CUSP_FORM_CHAR_MULT; cusp_form_mult] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!M. M IN upmats p
      ==> &0 < ring_matrix_det integer_ring M` ASSUME_TAC THENL
   [ASM_MESON_TAC[HNF_DET_POS; UPMATS_SUBSET_HNF; SUBSET]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `uop p k f =
         \z. Cx(&p) pow (k - 1) *
             vsum (upmats p) (\M. modular_slash (&k) M f z)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; uop]; ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN ASM_SIMP_TAC[FINITE_UPMATS] THEN
    X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC UOP_INVARIANT_CHAR THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN ASM_SIMP_TAC[SLASH_UOP] THEN
    MATCH_MP_TAC VANISHING_AT_INFINITY_CMUL THEN
    MATCH_MP_TAC VANISHING_AT_INFINITY_VSUM THEN
    ASM_SIMP_TAC[FINITE_UPMATS] THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    REWRITE_TAC[ETA_AX] THEN
    MP_TAC(SPECL [`k:num`; `M:mat2`; `f:complex->complex`]
      SLASH_AT_INFINITY_ALL) THEN
    ASM_SIMP_TAC[]]);;

let UOP_QCOEFF_QEXP1 = prove
 (`!p k f. ~(p = 0) /\ 1 <= k /\ qexp1 f
           ==> qcoefficient (&1) (uop p k f) =
               \j. qcoefficient (&1) f (p * j)`,
  REWRITE_TAC[qexp1] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  REWRITE_TAC[REAL_LT_01] THEN MATCH_MP_TAC UOP_QEXPANSION_SERIES THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Raising the modulus of a character without new prime factors.             *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_RAISE = prove
 (`!N M chi. dirichlet_character N chi /\ N divides M /\
             (!r. prime r /\ r divides M ==> r divides N)
             ==> dirichlet_character M chi`,
  (* 100/dirichlet.ml *)
  ACCEPT_TAC DIRICHLET_CHARACTER_SAME_PRIMES);;

let DIRICHLET_CHARACTER_COPRIME_EQ = prove
 (`!N M chi x. dirichlet_character N chi /\ dirichlet_character M chi
               ==> (coprime(x,N) <=> coprime(x,M))`,
  MESON_TAC[DIRICHLET_CHARACTER_EQ_0]);;

let LCHAR_MODULUS = prove
 (`!k L N N' chi g.
        (!d. coprime(d,N) <=> coprime(d,N'))
        ==> (cusp_form_lchar k L N chi g <=> cusp_form_lchar k L N' chi g)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[cusp_form_lchar]);;

let CUSP_FORM_CHAR_MONO = prove
 (`!k N M chi f.
        ~(M = 0) /\ N divides M /\ dirichlet_character N chi /\
        dirichlet_character M chi /\ cusp_form_char k N chi f
        ==> cusp_form_char k M chi f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `M:num`; `chi:num->complex`; `f:complex->complex`]
    CUSP_FORM_LCHAR_SELF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`k:num`; `M:num`; `M:num`; `N:num`; `chi:num->complex`;
                `f:complex->complex`] LCHAR_MODULUS) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_COPRIME_EQ]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC LCHAR_MONO THEN EXISTS_TAC `N:num` THEN
  ASM_SIMP_TAC[CUSP_FORM_LCHAR_SELF]);;

let CUSP_FORM_CHAR_DILATE = prove
 (`!k N d chi g.
        ~(N = 0) /\ ~(d = 0) /\ dirichlet_character N chi /\
        dirichlet_character (N * d) chi /\ cusp_form_char k N chi g
        ==> cusp_form_char k (N * d) chi (\z. g(Cx(&d) * z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `N * d:num`; `chi:num->complex`;
                `\z. (g:complex->complex)(Cx(&d) * z)`]
    CUSP_FORM_LCHAR_SELF) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`k:num`; `N * d:num`; `N * d:num`; `N:num`;
                `chi:num->complex`; `\z. (g:complex->complex)(Cx(&d) * z)`]
    LCHAR_MODULUS) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_COPRIME_EQ]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC LCHAR_DILATE THEN ASM_SIMP_TAC[CUSP_FORM_LCHAR_SELF]);;

(* ------------------------------------------------------------------------- *)
(* The part of a chi-form prime to a finite set of primes.                   *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_CHAR_SUB = prove
 (`!k N chi f g.
        cusp_form_char k N chi f /\ cusp_form_char k N chi g
        ==> cusp_form_char k N chi (\z. f z - g z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `N:num`; `chi:num->complex`; `Cx(&1)`; `--Cx(&1)`;
                 `f:complex->complex`; `g:complex->complex`]
    CUSP_FORM_CHAR_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN BETA_TAC THEN
  CONV_TAC COMPLEX_RING);;

let QCOEFF_QEXP1_SUB = prove
 (`!f g. qexp1 f /\ qexp1 g
         ==> qcoefficient (&1) (\z. f z - g z) =
             \n. qcoefficient (&1) f n - qcoefficient (&1) g n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:complex->complex`; `g:complex->complex`; `Cx(&1)`;
                `--Cx(&1)`] QCOEFF_QEXP1_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LNEG; GSYM complex_sub]);;

(* ------------------------------------------------------------------------- *)
(* More on the lower-level spaces: equality on the upper half-plane,         *)
(* scaling, q-expansions.                                                    *)
(* ------------------------------------------------------------------------- *)

let QEXP1_VSUM = prove
 (`!(f:A->complex->complex) c J.
        FINITE J /\ (!j. j IN J ==> qexp1 (f j))
        ==> qexp1 (\z. vsum J (\j. c j * f j z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->complex->complex`; `c:A->complex`; `J:A->bool`]
    QCOEFF_VSUM_QEXP1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[qexp1; th]) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
  MP_TAC(ISPECL
   [`\j n. ((c:A->complex) j * qcoefficient (&1) ((f:A->complex->complex) j) n)
    *
           nome (&1) z pow n`;
    `\j. (c:A->complex) j * (f:A->complex->complex) j z`;
    `J:A->bool`; `from 0`] SUMS_VSUM_FAMILY_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `j:A` THEN DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  UNDISCH_TAC `!j:A. j IN J ==> qexp1 (f j)` THEN REWRITE_TAC[qexp1] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Atkin-Lehner matrices and characters.                                     *)
(* ------------------------------------------------------------------------- *)

let EXISTS_COPRIME_CONG = prove
 (`!L q a. ~(L = 0) /\ prime q /\ coprime(a,&L)
           ==> ?e. coprime(e,L * q) /\ (&e == a) (mod &L)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?x:int. (x == a) (mod &L) /\ coprime(x,&q)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `q divides L` THENL
     [EXISTS_TAC `a:int` THEN
      REWRITE_TAC[INTEGER_RULE `!x n:int. (x == x) (mod n)`] THEN
      UNDISCH_TAC `coprime(a,&L:int)` THEN UNDISCH_TAC `q divides L` THEN
      REWRITE_TAC[num_divides] THEN CONV_TAC INTEGER_RULE;
      SUBGOAL_THEN `coprime(&q:int,&L)` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM num_coprime] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
        ALL_TAC] THEN
      MP_TAC(INTEGER_RULE
       `!a L q:int. coprime(q,L)
                    ==> ?x. (x == a) (mod L) /\ (x == &1) (mod q)`) THEN
      DISCH_THEN(MP_TAC o SPECL [`a:int`; `&L:int`; `&q:int`]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(x:int == &1) (mod &q)` THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  EXISTS_TAC `num_of_int(x rem &(L * q))` THEN
  SUBGOAL_THEN `&(num_of_int(x rem &(L * q))) = x rem &(L * q)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[num_coprime] THEN
  MP_TAC(SPECL [`x:int`; `&(L * q):int`] INT_REM_MOD_SELF) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  SPEC_TAC(`x rem (&L * &q)`,`r:int`) THEN
  UNDISCH_TAC `(x:int == a) (mod &L)` THEN
  UNDISCH_TAC `coprime(x:int,&q)` THEN UNDISCH_TAC `coprime(a:int,&L)` THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The Main Lemma with character.                                            *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_VSUM1_QEXP1 = prove
 (`!(f:A->complex->complex) J.
        FINITE J /\ (!j. j IN J ==> qexp1 (f j))
        ==> qexp1 (\z. vsum J (\j. f j z)) /\
            qcoefficient (&1) (\z. vsum J (\j. f j z)) =
            \n. vsum J (\j. qcoefficient (&1) (f j) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A->complex->complex`; `\j:A. Cx(&1)`; `J:A->bool`]
      QEXP1_VSUM);
    MP_TAC(ISPECL [`f:A->complex->complex`; `\j:A. Cx(&1)`; `J:A->bool`]
      QCOEFF_VSUM_QEXP1)] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Lifting residues mod M to numbers prime to N.                             *)
(* ------------------------------------------------------------------------- *)

let EXISTS_COPRIME_LIFT_GEN = prove
 (`!P. FINITE P
       ==> !M a. (!p. p IN P ==> prime p) /\ coprime(a,M)
                 ==> ?b. (b == a) (mod M) /\ !p. p IN P ==> ~(p divides b)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `a:num` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `P:num->bool`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`M:num`; `a:num`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  ASM_CASES_TAC `p divides M` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`M:num`; `a:num`]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `b:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `p divides 1` MP_TAC THENL
     [UNDISCH_TAC `(b:num == a) (mod M)` THEN UNDISCH_TAC `p divides M` THEN
      UNDISCH_TAC `p divides b` THEN UNDISCH_TAC `coprime(a:num,M)` THEN
      CONV_TAC NUMBER_RULE;
      ASM_MESON_TAC[DIVIDES_ONE; PRIME_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(M = 0) /\ ~(p = 0) /\ coprime(M,p)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(p divides M)` THEN
      ASM_REWRITE_TAC[DIVIDES_0];
      ASM_MESON_TAC[PRIME_0];
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `p:num`; `a:num`; `1`] CHINESE_REMAINDER) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `q1:num`; `q2:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`M * p:num`; `x:num`]) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `x:num = a + q1 * M` THEN UNDISCH_TAC `x:num = 1 + q2 * p` THEN
    UNDISCH_TAC `coprime(a:num,M)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(b:num == x) (mod (M * p))` THEN
    UNDISCH_TAC `x:num = a + q1 * M` THEN CONV_TAC NUMBER_RULE;
    DISCH_TAC THEN SUBGOAL_THEN `p divides 1` MP_TAC THENL
     [UNDISCH_TAC `(b:num == x) (mod (M * p))` THEN
      UNDISCH_TAC `x:num = 1 + q2 * p` THEN UNDISCH_TAC `p divides b` THEN
      CONV_TAC NUMBER_RULE;
      ASM_MESON_TAC[DIVIDES_ONE; PRIME_1]]]);;

let EXISTS_COPRIME_LIFT = prove
 (`!M N a. ~(N = 0) /\ coprime(a,M)
           ==> ?b. (b == a) (mod M) /\ coprime(b,N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `pdivs N` EXISTS_COPRIME_LIFT_GEN) THEN
  ASM_SIMP_TAC[FINITE_PDIVS] THEN
  DISCH_THEN(MP_TAC o SPECL [`M:num`; `a:num`]) THEN
  ASM_SIMP_TAC[IN_PDIVS] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `b:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COPRIME_PRIME_EQ] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The character mod M induced by chi when chi factors through M.            *)
(* ------------------------------------------------------------------------- *)

let liftchar = new_definition
 `liftchar M N (chi:num->complex) a =
        if coprime(a,M) then chi(@b. (b == a) (mod M) /\ coprime(b,N))
        else Cx(&0)`;;

let LIFTCHAR_LIFT = prove
 (`!M N a. ~(N = 0) /\ coprime(a,M)
           ==> ((@b. (b == a) (mod M) /\ coprime(b,N)) == a) (mod M) /\
               coprime((@b. (b == a) (mod M) /\ coprime(b,N)),N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC EXISTS_COPRIME_LIFT THEN ASM_REWRITE_TAC[]);;

let LIFTCHAR_EQ = prove
 (`!M N chi a.
        ~(N = 0) /\ M divides N /\ charlev M N chi /\ coprime(a,N)
        ==> liftchar M N chi a = chi a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(a:num,M)` ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(a:num,N)` THEN UNDISCH_TAC `M divides N` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[liftchar] THEN
  MP_TAC(SPECL [`M:num`; `N:num`; `a:num`] LIFTCHAR_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `charlev M N chi` THEN REWRITE_TAC[charlev] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let LIFTCHAR = prove
 (`!M N chi.
        ~(N = 0) /\ M divides N /\ dirichlet_character N chi /\
        charlev M N chi
        ==> dirichlet_character M (liftchar M N chi) /\
            !a. coprime(a,N) ==> liftchar M N chi a = chi a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[LIFTCHAR_EQ] THEN
  ABBREV_TAC `lf = \a:num. @b:num. (b == a) (mod M) /\ coprime(b,N)` THEN
  SUBGOAL_THEN
   `!a:num. coprime(a,M) ==> (lf a == a) (mod M) /\ coprime(lf a,N)`
  ASSUME_TAC THENL
   [EXPAND_TAC "lf" THEN ASM_SIMP_TAC[LIFTCHAR_LIFT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. liftchar M N chi a =
        if coprime(a,M) then (chi:num->complex)(lf a) else Cx(&0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[liftchar] THEN EXPAND_TAC "lf" THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[dirichlet_character] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `coprime(n + M:num,M) <=> coprime(n,M)` SUBST1_TAC THENL
     [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `coprime(n + M:num,M)` ASSUME_TAC THENL
     [UNDISCH_TAC `coprime(n:num,M)` THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    UNDISCH_TAC `charlev M N chi` THEN REWRITE_TAC[charlev] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(MP (SPEC `n + M:num` (ASSUME
     `!a:num. coprime(a,M) ==> (lf a == a) (mod M) /\ coprime(lf a,N)`))
     (ASSUME `coprime(n + M:num,M)`)) THEN
    MP_TAC(MP (SPEC `n:num` (ASSUME
     `!a:num. coprime(a,M) ==> (lf a == a) (mod M) /\ coprime(lf a,N)`))
     (ASSUME `coprime(n:num,M)`)) THEN
    CONV_TAC NUMBER_RULE;
    X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`N:num`; `chi:num->complex`; `(lf:num->num) n`]
      DIRICHLET_CHARACTER_EQ_0) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN
    REWRITE_TAC[COPRIME_LMUL] THEN
    ASM_CASES_TAC `coprime(m:num,M)` THEN
    ASM_CASES_TAC `coprime(n:num,M)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL th)]) THEN
    SUBGOAL_THEN `coprime(m * n:num,M)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COPRIME_LMUL]; ALL_TAC] THEN
    UNDISCH_TAC `charlev M N chi` THEN REWRITE_TAC[charlev] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[COPRIME_LMUL] THEN
    MP_TAC(MP (SPEC `m * n:num` (ASSUME
     `!a:num. coprime(a,M) ==> (lf a == a) (mod M) /\ coprime(lf a,N)`))
     (ASSUME `coprime(m * n:num,M)`)) THEN
    MP_TAC(MP (SPEC `m:num` (ASSUME
     `!a:num. coprime(a,M) ==> (lf a == a) (mod M) /\ coprime(lf a,N)`))
     (ASSUME `coprime(m:num,M)`)) THEN
    MP_TAC(MP (SPEC `n:num` (ASSUME
     `!a:num. coprime(a,M) ==> (lf a == a) (mod M) /\ coprime(lf a,N)`))
     (ASSUME `coprime(n:num,M)`)) THEN
    CONV_TAC NUMBER_RULE]);;

let ZCHAR_LIFTCHAR = prove
 (`!M N chi A d.
        ~(N = 0) /\ M divides N /\ charlev M N chi /\
            A IN congruence_subgroup_0 M /\
        coprime(d,N) /\ (&d == A$2$2) (mod &M)
        ==> (liftchar M N chi) (num_of_int ((A$2$2) rem &M)) = chi d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `A:mat2`] GAMMA0_D_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[] THEN
  SPEC_TAC(`num_of_int ((A:mat2)$2$2 rem &M)`,`r:num`) THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[liftchar] THEN
  MP_TAC(SPECL [`M:num`; `N:num`; `r:num`] LIFTCHAR_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `b0 = @b:num. (b == r) (mod M) /\ coprime(b,N)` THEN
  STRIP_TAC THEN
  UNDISCH_TAC `charlev M N chi` THEN REWRITE_TAC[charlev] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(b0:num == r) (mod M)` THEN
  UNDISCH_TAC `(&r == (A:mat2)$2$2) (mod &M)` THEN
  UNDISCH_TAC `(&d == (A:mat2)$2$2) (mod &M)` THEN
  REWRITE_TAC[num_congruent] THEN CONV_TAC INTEGER_RULE);;

let LCHAR_LIFTCHAR = prove
 (`!k M N chi g.
        ~(N = 0) /\ M divides N /\ charlev M N chi
        ==> (cusp_form_lchar k M N chi g <=>
             cusp_form_char k M (liftchar M N chi) g)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cusp_form_lchar; CUSP_FORM_CHAR_MULT; cusp_form_mult] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THEN
  DISCH_TAC THENL
   [MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `A:mat2`] GAMMA0_D_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `N:num`; `num_of_int((A:mat2)$2$2 rem &M)`]
      EXISTS_COPRIME_LIFT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(&d == (A:mat2)$2$2) (mod &M)` ASSUME_TAC THENL
     [UNDISCH_TAC `(d:num == num_of_int ((A:mat2)$2$2 rem &M)) (mod M)` THEN
      UNDISCH_TAC
       `(&(num_of_int ((A:mat2)$2$2 rem &M)) == A$2$2) (mod &M)` THEN
      REWRITE_TAC[num_congruent] THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `N:num`; `chi:num->complex`; `A:mat2`; `d:num`]
      ZCHAR_LIFTCHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`; `d:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC ZCHAR_LIFTCHAR THEN ASM_REWRITE_TAC[]]);;

let HECKEW_LIFTCHAR = prove
 (`!M N chi n k f.
        ~(N = 0) /\ M divides N /\ charlev M N chi /\ coprime(n,N)
        ==> heckew (liftchar M N chi) n k f = heckew chi n k f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; heckew] THEN
  X_GEN_TAC `z:complex` THEN AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `B:mat2` THEN REWRITE_TAC[IN_HECKE_MATRICES] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC LIFTCHAR_EQ THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `coprime(n:num,N)` THEN UNDISCH_TAC `a * d:num = n` THEN
  CONV_TAC NUMBER_RULE);;

let LIFTCHAR_UNIQUE = prove
 (`!M N chi chr.
        ~(N = 0) /\ dirichlet_character M chr /\
        (!a. coprime(a,N) ==> chr a = chi a)
        ==> chr = liftchar M N chi`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; liftchar] THEN
  X_GEN_TAC `a:num` THEN COND_CASES_TAC THENL
   [MP_TAC(SPECL [`M:num`; `N:num`; `a:num`] LIFTCHAR_LIFT) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `b0 = @b:num. (b == a) (mod M) /\ coprime(b,N)` THEN
    STRIP_TAC THEN TRANS_TAC EQ_TRANS `(chr:num->complex) b0` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `M:num` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(b0:num == a) (mod M)` THEN
      CONV_TAC NUMBER_RULE;
      ASM_SIMP_TAC[]];
    ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* T_n with character on functions with a width-1 q-expansion.               *)
(* ------------------------------------------------------------------------- *)

let QEXP1_HECKEW = prove
 (`!wt n k f.
        ~(n = 0) /\ 1 <= k /\ qexp1 f
        ==> qexp1 (heckew wt n k f) /\
            qcoefficient (&1) (heckew wt n k f) =
            heckewcoeff wt n k (qcoefficient (&1) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==>
        ((\m. heckewcoeff wt n k (qcoefficient (&1) f) m * nome (&1) z pow m)
             sums heckew wt n k f z) (from 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKEW_QEXPANSION_SERIES THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `qexp1 f` THEN REWRITE_TAC[qexp1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (heckew wt n k f) =
       heckewcoeff wt n k (qcoefficient (&1) f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN ASM_REWRITE_TAC[REAL_LT_01];
    ASM_REWRITE_TAC[qexp1]]);;

(* ------------------------------------------------------------------------- *)
(* The old space with character and its orthogonal complement.               *)
(* ------------------------------------------------------------------------- *)

let oldspace_char = new_definition
 `oldspace_char N k (chi:num->complex) =
        {f | cusp_form_char k N chi f /\
             ?u v. (!q. q IN pdivs N
                        ==> cusp_form_lchar k (N DIV q) N chi (u q) /\
                            cusp_form_lchar k (N DIV q) N chi (v q)) /\
                   !z. z IN upper_halfplane
                       ==> f z = vsum (pdivs N)
                                      (\q. u q z + v q (Cx(&q) * z))}`;;

let newspace_char = new_definition
 `newspace_char N k (chi:num->complex) =
        {f | cusp_form_char k N chi f /\
             !g. g IN oldspace_char N k chi ==> petersson0 N k f g = Cx(&0)}`;;

let IN_NEWSPACE_CHAR = prove
 (`!N k chi f.
        f IN newspace_char N k chi <=>
        cusp_form_char k N chi f /\
        !g. g IN oldspace_char N k chi ==> petersson0 N k f g = Cx(&0)`,
  REWRITE_TAC[newspace_char; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Newforms with character.                                                  *)
(* ------------------------------------------------------------------------- *)

let newform_char = new_definition
 `newform_char N k (chi:num->complex) f <=>
        f IN newspace_char N k chi /\
            ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        !n. ~(n = 0) /\ coprime(n,N)
            ==> ?c. !z. z IN upper_halfplane
                ==> heckew chi n k f z = c * f z`;;

let normnew_char = new_definition
 `normnew_char N k (chi:num->complex) f <=>
        newform_char N k chi f /\ qcoefficient (&1) f 1 = Cx(&1)`;;

let HECKEWCOEFF_AT_1 = prove
 (`!wt n k c. heckewcoeff wt n k c 1 = wt 1 * c n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[heckewcoeff] THEN
  SUBGOAL_THEN `{a | a divides n /\ a divides 1} = {1}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; DIVIDES_ONE] THEN
    MESON_TAC[DIVIDES_1];
    REWRITE_TAC[VSUM_SING; DIV_1; MULT_CLAUSES; COMPLEX_POW_ONE;
                COMPLEX_MUL_LID]]);;

let CUSP_FORM_CHAR_QCOEFF_0 = prove
 (`!k N chi f.
        ~(N = 0) /\ dirichlet_character N chi /\ cusp_form_char k N chi f
        ==> qcoefficient (&1) f 0 = Cx(&0)`,
  REWRITE_TAC[CUSP_FORM_CHAR_MULT] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CUSP_FORM_MULT_QCOEFF_0 THEN
  MAP_EVERY EXISTS_TAC
   [`k:num`; `N:num`; `\(A:mat2). (chi:num->complex)
    (num_of_int ((A$2$2) rem &N))`] THEN
  ASM_SIMP_TAC[ZCHAR_MAT2_T]);;

let HECKEW_EIGEN_QCOEFF_CHAR = prove
 (`!N k chi f n c.
        1 <= k /\ ~(N = 0) /\ dirichlet_character N chi /\ ~(n = 0) /\
        cusp_form_char k N chi f /\
        (!z. z IN upper_halfplane ==> heckew chi n k f z = c * f z)
        ==> qcoefficient (&1) f n = c * qcoefficient (&1) f 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `qexp1 f` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_CUSP_CHAR THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `chi:num->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`chi:num->complex`; `n:num`; `k:num`; `f:complex->complex`]
    QEXP1_HECKEW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `qcoefficient (&1) (heckew chi n k f) =
      qcoefficient (&1) (\z. c * f z)`
  SUBST1_TAC THENL
  [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
   ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `f:complex->complex`; `c:complex`;
                 `Cx(&0)`] QCOEFF_QEXP1_LINEAR) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; ETA_AX] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o C AP_THM `1`) THEN REWRITE_TAC[HECKEWCOEFF_AT_1] THEN
  SUBGOAL_THEN `(chi:num->complex) 1 = Cx(&1)` SUBST1_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* Lifted characters at the top level and along a chain of levels.           *)
(* ------------------------------------------------------------------------- *)

let CHARLEV_OF_CHAR = prove
 (`!M N chi chr.
        dirichlet_character M chr /\ (!a. coprime(a,N) ==> chr a = chi a)
        ==> charlev M N chi`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[charlev] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `(chr:num->complex) a` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(chr:num->complex) b` THEN CONJ_TAC THENL
   [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The reflection A |-> J A J with J = diag(1,-1).                           *)
(* ------------------------------------------------------------------------- *)

let mat2_refl = define
 `(mat2_refl:mat2->mat2) (ring_mat2 a b c d) = ring_mat2 a (--b) (--c) d`;;

let MAT2_REFL_ENTRIES = prove
 (`!A. (mat2_refl A)$1$1 = A$1$1 /\ (mat2_refl A)$2$2 = A$2$2 /\
       ring_matrix_det integer_ring(mat2_refl A) =
           ring_matrix_det integer_ring A`,
  REWRITE_TAC[FORALL_MAT2; mat2_refl; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_DET_MAT2]
  THEN
  INT_ARITH_TAC);;

let MAT2_REFL_IN_SL2Z = prove
 (`!A. mat2_refl A IN group_carrier modular_group
  <=> A IN group_carrier modular_group`,
  REWRITE_TAC[FORALL_MAT2; mat2_refl; IN_MODULAR_GROUP_MAT2] THEN
  INT_ARITH_TAC);;

let MAT2_REFL_IN_GAMMA0 = prove
 (`!N A. mat2_refl A IN congruence_subgroup_0 N
  <=> A IN congruence_subgroup_0 N`,
  REWRITE_TAC[FORALL_MAT2; mat2_refl; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  REWRITE_TAC[INT_MUL_LNEG; INT_MUL_RNEG; INT_NEG_NEG;
              INTEGER_RULE `!x c:int. x divides --c <=> x divides c`]);;

let JFAC_REFL = prove
 (`!A z. automorphy_factor (mat2_refl A) (--cnj z) =
  cnj(automorphy_factor A z)`,
  REWRITE_TAC[FORALL_MAT2; mat2_refl; AUTOMORPHY_FACTOR_MAT2; CNJ_ADD; CNJ_MUL;
              CNJ_CX;
              int_neg_th; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

let MOEBIUS_REFL = prove
 (`!A z. fractional_linear (mat2_refl A) (--cnj z) =
  --cnj(fractional_linear A z)`,
  REWRITE_TAC[FORALL_MAT2; mat2_refl; FRACTIONAL_LINEAR_MAT2; CNJ_DIV; CNJ_ADD;
              CNJ_MUL;
              CNJ_CX; int_neg_th; CX_NEG] THEN
  REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG; COMPLEX_NEG_NEG] THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The reflected conjugate f^rho(z) = cnj(f(-cnj z)).                        *)
(* ------------------------------------------------------------------------- *)

let conjform = new_definition
 `conjform (f:complex->complex) = \z. cnj(f(--cnj z))`;;

let UHP_NEG_CNJ = prove
 (`!z. --cnj z IN upper_halfplane <=> z IN upper_halfplane`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_NEG; IM_CNJ; REAL_NEG_NEG]);;

let CONJFORM_CONJFORM = prove
 (`!f. conjform(conjform f) = f`,
  REWRITE_TAC[conjform; FUN_EQ_THM; CNJ_CNJ; CNJ_NEG; COMPLEX_NEG_NEG]);;

let CONJFORM_UHP_EQ = prove
 (`!f g. (!z. z IN upper_halfplane ==> f z = g z)
         ==> !z. z IN upper_halfplane ==> conjform f z = conjform g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[conjform] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[UHP_NEG_CNJ]);;

let SLASH_CONJFORM = prove
 (`!k A f. modular_slash (&k) A (conjform f) =
  conjform (modular_slash (&k) (mat2_refl A) f)`,
  REWRITE_TAC[FUN_EQ_THM; SLASH_APPLY; conjform] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[JFAC_REFL; MOEBIUS_REFL; CNJ_MUL; CNJ_INV; CNJ_POW; CNJ_CNJ]);;

let VANISHING_CONJFORM = prove
 (`!f. (f --> Cx(&0)) at_im_posinfinity
  ==> ((conjform f) --> Cx(&0)) at_im_posinfinity`,
  REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY; conjform; COMPLEX_NORM_CNJ] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:real` THEN DISCH_TAC THEN X_GEN_TAC `z:complex` THEN
  DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IM_NEG; IM_CNJ; REAL_NEG_NEG]);;

let QNOME_1_REFL = prove
 (`!z. cnj(nome (&1) (--cnj z)) = nome (&1) z`,
  REWRITE_TAC[nome; CNJ_CEXP] THEN GEN_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CNJ_DIV; CNJ_MUL; CNJ_CX; CNJ_NEG; CNJ_CNJ; CNJ_II] THEN
  CONV_TAC COMPLEX_RING);;

let CONJFORM_QEXPANSION = prove
 (`!f a. (!z. z IN upper_halfplane
              ==> ((\n. a n * nome (&1) z pow n) sums f z) (from 0))
         ==> !z. z IN upper_halfplane
                 ==> ((\n. cnj(a n) * nome (&1) z pow n) sums conjform f z)
                     (from 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[conjform] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `--cnj z`) THEN ASM_REWRITE_TAC[UHP_NEG_CNJ] THEN
  DISCH_THEN(MP_TAC o ONCE_REWRITE_RULE[GSYM SUMS_CNJ]) THEN
  REWRITE_TAC[CNJ_MUL; CNJ_POW; QNOME_1_REFL]);;

let QEXP1_CONJFORM = prove
 (`!f. qexp1 f
       ==> qexp1 (conjform f) /\
           qcoefficient (&1) (conjform f) = \n. cnj(qcoefficient (&1) f n)`,
  GEN_TAC THEN REWRITE_TAC[qexp1] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CONJFORM_QEXPANSION) THEN
  SUBGOAL_THEN `qcoefficient (&1) (conjform f) =
      \n. cnj(qcoefficient (&1) f n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN ASM_REWRITE_TAC[REAL_LT_01];
    ASM_REWRITE_TAC[]]);;

let CONJFORM_HOLOMORPHIC = prove
 (`!f. qexp1 f ==> conjform f holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXPANSION_HOLOMORPHIC THEN
  MAP_EVERY EXISTS_TAC [`&1`; `\n. cnj(qcoefficient (&1) f n)`] THEN
  REWRITE_TAC[REAL_LT_01] THEN MATCH_MP_TAC CONJFORM_QEXPANSION THEN
  ASM_REWRITE_TAC[GSYM qexp1]);;

(* ------------------------------------------------------------------------- *)
(* f^rho of a form with character chi has character cnj chi.                 *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_GAMMA1_CONJ_EXISTS =
  let qexp1_gamma1 = prove
 (`!k M f. cusp_form k (congruence_subgroup_1 M) f ==> qexp1 f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[qexp1] THEN MATCH_MP_TAC QCOEFF THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[MODULAR_FORM] o
    MATCH_MP CUSP_FORM_IMP_MODULAR_FORM) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
                  [`(ring_mat2 (&1) (&1) (&0) (&1):mat2)`; `z:complex`]) THEN
    ASM_REWRITE_TAC[SLASH_TPOW; CONGRUENCE_SUBGROUP_1_TRANSLATION;
                    int_of_num_th];
    FIRST_X_ASSUM(MP_TAC o SPEC `(ring_matrix_1 integer_ring:mat2)`) THEN
    REWRITE_TAC[SLASH_ID; MAT2_ID_IN_SL2Z]]) in
  prove
 (`!k M f. cusp_form k (congruence_subgroup_1 M) f
          ==> ?g. cusp_form k (congruence_subgroup_1 M) g /\
                  (!z. z IN upper_halfplane ==> g z = cnj(f(--cnj z))) /\
                  (!n. qcoefficient (&1) g n = cnj(qcoefficient (&1) f n))`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `conjform f` THEN
  SUBGOAL_THEN `qexp1 f` ASSUME_TAC THENL
   [ASM_MESON_TAC[qexp1_gamma1]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QEXP1_CONJFORM) THEN
  SUBGOAL_THEN `!A. A IN congruence_subgroup_1 M
      ==> mat2_refl A IN congruence_subgroup_1 M`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_MAT2; mat2_refl; IN_GAMMA1; INT_MUL_LNEG;
                INT_MUL_RNEG; INT_NEG_NEG;
                INTEGER_RULE `!d n:int. d divides --n <=> d divides n`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[conjform] THEN
  UNDISCH_TAC `cusp_form k (congruence_subgroup_1 M) f` THEN
  REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; COMPLEX_MUL_LID] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC `f:complex->complex` CONJFORM_HOLOMORPHIC) THEN
    ASM_REWRITE_TAC[conjform];
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM conjform; SLASH_CONJFORM] THEN
    REWRITE_TAC[conjform] THEN
    SUBGOAL_THEN `mat2_refl A IN congruence_subgroup_1 M /\
        --cnj z IN upper_halfplane`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[UHP_NEG_CNJ]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM conjform; SLASH_CONJFORM] THEN
    MATCH_MP_TAC VANISHING_CONJFORM THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[MAT2_REFL_IN_SL2Z]]);;

(* ------------------------------------------------------------------------- *)
(* T_n and f^rho; f^rho of a normalized newform is a normalized newform.     *)
(* ------------------------------------------------------------------------- *)

let HECKEWCOEFF_CNJ = prove
 (`!wt n k c m.
        ~(n = 0)
        ==> heckewcoeff (\j. cnj(wt j)) n k (\j. cnj(c j)) m =
            cnj(heckewcoeff wt n k c m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckewcoeff] THEN
  SUBGOAL_THEN `FINITE {a | a divides n /\ a divides m}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{a | a divides n}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CNJ_VSUM] THEN MATCH_MP_TAC VSUM_EQ THEN
  REWRITE_TAC[CNJ_MUL; CNJ_POW; CNJ_CX]);;

let HECKEW_CONJFORM = prove
 (`!wt n k f.
        ~(n = 0) /\ 1 <= k /\ qexp1 f
        ==> !z. z IN upper_halfplane
                ==> heckew (\j. cnj(wt j)) n k (conjform f) z =
                    conjform (heckew wt n k f) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:complex->complex` QEXP1_CONJFORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`wt:num->complex`; `n:num`; `k:num`; `f:complex->complex`]
    QEXP1_HECKEW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\j. cnj((wt:num->complex) j)`; `n:num`; `k:num`;
                 `conjform f`] QEXP1_HECKEW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `heckew wt n k f` QEXP1_CONJFORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC QCOEFF_EQ_QEXP1 THEN REWRITE_TAC[ETA_AX] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN
  MATCH_MP_TAC HECKEWCOEFF_CNJ THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* W_N and the T_n with character.                                           *)
(* ------------------------------------------------------------------------- *)

let WEIGHT_FRICKE = prove
 (`!N chi n R h R'.
        ~(N = 0) /\ dirichlet_character N chi /\ coprime(n,N) /\
        R IN hecke_matrices n /\ h IN congruence_subgroup_0 N /\
            R' IN hecke_matrices n /\
        (R$1$1 == h$2$2 * R'$2$2) (mod &N)
        ==> cnj(chi(num_of_int(R$1$1))) * chi (num_of_int ((h$2$2) rem &N)) =
            cnj(chi n) * chi(num_of_int(R'$1$1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))))) THEN
  REWRITE_TAC[IN_HECKE_MATRICES; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a':num`; `b':num`; `d':num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST_ALL_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `d:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_MAT2_COMPONENT]) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM] THEN
  SUBGOAL_THEN `coprime(N,a')` ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(n:num,N)` THEN UNDISCH_TAC `a' * d' = (n:num)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(chi:num->complex) a =
      chi (num_of_int (((h:mat2)$2$2) rem &N)) * chi d'`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`N:num`; `chi:num->complex`; `a:num`] ZCHAR_NUM) THEN
    MP_TAC(SPECL [`N:num`; `chi:num->complex`; `d':num`] ZCHAR_NUM) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[GSYM DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL] THEN
    MATCH_MP_TAC ZCHAR_CONG_INT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `a' * d' = (n:num)` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL th]) THEN
  MP_TAC(SPECL [`N:num`; `chi:num->complex`; `h:mat2`] ZCHAR_GAMMA0_CNJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `cnj((chi:num->complex) a') * chi a' = Cx(&1)` MP_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `chi:num->complex`; `a':num`]
      DIRICHLET_CHARACTER_NORM) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_CNJ] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_POW_ONE];
    ALL_TAC] THEN
  REWRITE_TAC[CNJ_MUL] THEN
  SPEC_TAC(`(chi:num->complex)
           (num_of_int (((h:mat2)$2$2) rem &N))`,`x:complex`) THEN
  SPEC_TAC(`(chi:num->complex) a'`,`y:complex`) THEN
  SPEC_TAC(`(chi:num->complex) d'`,`w:complex`) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Roots of unity and Gauss sums.                                            *)
(* ------------------------------------------------------------------------- *)

let rootu = new_definition
 `rootu r = cexp(Cx(&2) * Cx pi * ii / Cx(&r))`;;

let ROOTU_POW = prove
 (`!r m. rootu r pow m = cexp(Cx(&2) * Cx pi * ii * Cx(&m) / Cx(&r))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rootu; GSYM CEXP_N] THEN AP_TERM_TAC THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let ROOTU_POW_R = prove
 (`!r. ~(r = 0) ==> rootu r pow r = Cx(&1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ROOTU_POW] THEN
  SUBGOAL_THEN `Cx(&2) * Cx pi * ii * Cx(&r) / Cx(&r) = Cx(&2 * &1 * pi) * ii`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL] THEN UNDISCH_TAC `~(r = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
    CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC CEXP_INTEGER_2PI THEN REWRITE_TAC[INTEGER_CLOSED]]);;

let ROOTU_POW_MOD = prove
 (`!r m. ~(r = 0) ==> rootu r pow m = rootu r pow (m MOD r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `r:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [CONJUNCT1 th]) THEN
  REWRITE_TAC[COMPLEX_POW_ADD] THEN
  SUBGOAL_THEN `rootu r pow (m DIV r * r) = Cx(&1)` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM COMPLEX_POW_POW; ROOTU_POW_R; COMPLEX_POW_ONE];
    REWRITE_TAC[COMPLEX_MUL_LID]]);;

let ROOTU_POW_CONG = prove
 (`!r m n. ~(r = 0) /\ (m == n) (mod r) ==> rootu r pow m = rootu r pow n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:num`; `m:num`] ROOTU_POW_MOD) THEN
  MP_TAC(SPECL [`r:num`; `n:num`] ROOTU_POW_MOD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  AP_TERM_TAC THEN UNDISCH_TAC `(m:num == n) (mod r)` THEN REWRITE_TAC[CONG]);;

let ROOTU_NORM = prove
 (`!r. norm(rootu r) = &1`,
  GEN_TAC THEN REWRITE_TAC[rootu] THEN
  SUBGOAL_THEN `Cx(&2) * Cx pi * ii / Cx(&r) = ii * Cx(&2 * pi / &r)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL; CX_DIV; complex_div] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[NORM_CEXP_II]]);;

let CNJ_ROOTU = prove
 (`!r. ~(r = 0) ==> cnj(rootu r) = rootu r pow (r - 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rootu r * rootu r pow (r - 1) = Cx(&1)` MP_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 complex_pow)] THEN
    ASM_SIMP_TAC[ARITH_RULE `~(r = 0) ==> SUC(r - 1) = r`; ROOTU_POW_R];
    ALL_TAC] THEN
  MP_TAC(SPEC `rootu r` COMPLEX_MUL_CNJ) THEN REWRITE_TAC[ROOTU_NORM] THEN
  SPEC_TAC(`rootu r pow (r - 1)`,`x:complex`) THEN
  SPEC_TAC(`rootu r`,`y:complex`) THEN CONV_TAC COMPLEX_RING);;

let CNJ_ROOTU_POW = prove
 (`!r m. ~(r = 0) ==> cnj(rootu r pow m) = rootu r pow ((r - 1) * m)`,
  SIMP_TAC[CNJ_POW; CNJ_ROOTU; COMPLEX_POW_POW]);;

let ROOTU_SUM = prove
 (`!r m. ~(r = 0)
         ==> vsum {b | b < r} (\b. rootu r pow (b * m)) =
             if r divides m then Cx(&r) else Cx(&0)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN REWRITE_TAC[ROOTU_POW] THEN
  ASM_SIMP_TAC[ROOT_UNITY_SUM]);;

let gsum = new_definition
 `gsum r (chr:num->complex) n =
    vsum {u | u < r} (\u. chr u * rootu r pow (u * n))`;;

let VSUM_MOD_REINDEX = prove
 (`!r a a' (g:num->complex).
        ~(r = 0) /\ (a * a' == 1) (mod r)
        ==> vsum {u | u < r} (\u. g((u * a) MOD r)) = vsum {u | u < r} g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\u. (u * a) MOD r` THEN EXISTS_TAC `\u. (u * a') MOD r` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; MOD_MULT_LMOD] THEN
  CONJ_TAC THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `u MOD r` THEN
  (CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[MOD_LT]]) THEN
  REWRITE_TAC[GSYM CONG] THEN
  UNDISCH_TAC `(a * a':num == 1) (mod r)` THEN CONV_TAC NUMBER_RULE);;

let GSUM_COPRIME = prove
 (`!r chr n. ~(r = 0) /\ dirichlet_character r chr /\ coprime(n,r)
             ==> gsum r chr n = cnj(chr n) * gsum r chr 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `1`; `r:num`] CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n':num`) THEN
  SUBGOAL_THEN `gsum r chr 1 = chr n * gsum r chr n` SUBST1_TAC THENL
   [REWRITE_TAC[gsum; MULT_CLAUSES] THEN
    MP_TAC(ISPECL [`r:num`; `n:num`; `n':num`;
                   `\u. (chr:num->complex) u * rootu r pow u`]
      VSUM_MOD_REINDEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(chr:num->complex)((u * n) MOD r) = chr u * chr n`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(chr:num->complex)(u * n)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `r:num` THEN
        ASM_REWRITE_TAC[CONG_MOD];
        ASM_MESON_TAC[DIRICHLET_CHARACTER_MUL]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM ROOTU_POW_MOD] THEN REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`; `chr:num->complex`; `n:num`]
    DIRICHLET_CHARACTER_MUL_CNJ) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_0 th]) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`gsum r chr n`,`g:complex`) THEN
  SPEC_TAC(`cnj((chr:num->complex) n)`,`c:complex`) THEN
  SPEC_TAC(`(chr:num->complex) n`,`p:complex`) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Primitive characters.                                                     *)
(* ------------------------------------------------------------------------- *)

let primchar = new_definition
 `primchar r (chr:num->complex) <=>
        dirichlet_character r chr /\
        !d. d divides r /\ d < r
            ==> ?a. (a == 1) (mod d) /\ coprime(a,r) /\ ~(chr a = Cx(&1))`;;

let PRIMCHAR_CNJ = prove
 (`!r chr. primchar r chr ==> primchar r (\n. cnj(chr n))`,
  SIMP_TAC[primchar; CNJ_EQ_CX; DIRICHLET_CHARACTER_CNJ]);;

let GSUM_PRIMITIVE = prove
 (`!r chr n. ~(r = 0) /\ primchar r chr
             ==> gsum r chr n = cnj(chr n) * gsum r chr 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[primchar] THEN STRIP_TAC THEN
  ASM_CASES_TAC `coprime(n,r)` THENL
   [ASM_MESON_TAC[GSUM_COPRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `(chr:num->complex) n = Cx(&0)` SUBST1_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0]; ALL_TAC] THEN
  REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO] THEN
  SUBGOAL_THEN `?g. g divides n /\ g divides r /\ ~(g = 1)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[coprime]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:num` (ASSUME_TAC o SYM) o
    REWRITE_RULE[divides] o check (fun th -> concl th = `g divides r`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:num`) THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `g * d = r:num` THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    SUBGOAL_THEN `~(g = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 * d` THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `g * d = r:num` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`a:num`; `1`; `r:num`] CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `a':num`) THEN
  SUBGOAL_THEN `gsum r chr n = chr a * gsum r chr n` MP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [gsum] THEN
    MP_TAC(ISPECL [`r:num`; `a:num`; `a':num`;
                   `\u. (chr:num->complex) u * rootu r pow (u * n)`]
      VSUM_MOD_REINDEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[gsum] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(chr:num->complex)((u * a) MOD r) = chr u * chr a`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(chr:num->complex)(u * a)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `r:num` THEN
        ASM_REWRITE_TAC[CONG_MOD];
        ASM_MESON_TAC[DIRICHLET_CHARACTER_MUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `rootu r pow ((u * a) MOD r * n) = rootu r pow (u * n)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ROOTU_POW_CONG THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`u * a:num`; `r:num`] CONG_MOD) THEN
      UNDISCH_TAC `(a:num == 1) (mod d)` THEN
      UNDISCH_TAC `(g:num) divides n` THEN UNDISCH_TAC `g * d = r:num` THEN
      CONV_TAC NUMBER_RULE;
      REWRITE_TAC[COMPLEX_MUL_AC]];
    ALL_TAC] THEN
  UNDISCH_TAC `~((chr:num->complex) a = Cx(&1))` THEN
  SPEC_TAC(`gsum r chr n`,`x:complex`) THEN
  SPEC_TAC(`(chr:num->complex) a`,`p:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* |g(psi)|^2 = r for primitive psi, and g(cnj psi).                         *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_SUM_NORM2 = prove
 (`!r chr. ~(r = 0) /\ dirichlet_character r chr
           ==> vsum {n | n < r} (\n. chr n * cnj(chr n)) = Cx(&(phi r))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. (chr:num->complex) n * cnj(chr n) =
        if coprime(n,r) then Cx(&1) else vec 0`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN COND_CASES_TAC THENL
     [MP_TAC(SPECL [`r:num`; `chr:num->complex`; `n:num`]
        DIRICHLET_CHARACTER_MUL_CNJ) THEN
      ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0];
      SUBGOAL_THEN `(chr:num->complex) n = Cx(&0)` SUBST1_TAC THENL
       [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0]; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM VSUM_RESTRICT_SET] THEN
  SIMP_TAC[VSUM_CONST; FINITE_RESTRICT; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_RID] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM CARD_UNITS_MOD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM]);;

let GSUM_MUL_CNJ = prove
 (`!r chr n.
        ~(r = 0)
        ==> gsum r chr n * cnj(gsum r chr n) =
            vsum {u | u < r}
             (\u. vsum {v | v < r}
                   (\v. chr u * cnj(chr v) *
                        rootu r pow (n * (u + (r - 1) * v))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gsum] THEN
  SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG_LT] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CNJ_MUL; CNJ_ROOTU_POW] THEN
  ABBREV_TAC `s = r - 1` THEN
  SUBGOAL_THEN `n * (u + s * v) = u * n + s * v * (n:num)` SUBST1_TAC THENL
   [CONV_TAC NUM_RING; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_ADD; MULT_ASSOC] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let GSUM_PARSEVAL = prove
 (`!r chr. ~(r = 0) /\ dirichlet_character r chr
           ==> vsum {n | n < r} (\n. gsum r chr n * cnj(gsum r chr n)) =
               Cx(&r) * Cx(&(phi r))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSUM_MUL_CNJ] THEN
  SUBGOAL_THEN
   `!u v. u < r /\ v < r
          ==> vsum {n | n < r}
                (\n. chr u * cnj(chr v) *
                     rootu r pow (n * (u + (r - 1) * v))) =
              if v = u then Cx(&r) * (chr u * cnj(chr u)) else Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    ASM_SIMP_TAC[ROOTU_SUM] THEN
    SUBGOAL_THEN `r divides u + (r - 1) * v <=> v = u` SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(u:num == v) (mod r)` THEN
      CONJ_TAC THENL
       [MP_TAC(ARITH_RULE `~(r = 0) ==> r = (r - 1) + 1`) THEN
        ASM_REWRITE_TAC[] THEN ABBREV_TAC `s = r - 1` THEN
        DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE;
        EQ_TAC THENL
         [ASM_MESON_TAC[CONG_IMP_EQ];
          DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CONG_REFL]]];
      ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhand o snd) THEN
  SIMP_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum {u | u < r}
      (\u. Cx(&r) * ((chr:num->complex) u * cnj(chr u)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `u:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhand o snd) THEN
    SIMP_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum {v | v < r}
        (\v. if v = u then Cx(&r) * ((chr:num->complex) u * cnj(chr u))
             else Cx(&0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `v:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_DELTA; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[]];
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    ASM_SIMP_TAC[DIRICHLET_CHARACTER_SUM_NORM2]]);;

let GSUM_NORM = prove
 (`!r chr. ~(r = 0) /\ primchar r chr
           ==> gsum r chr 1 * cnj(gsum r chr 1) = Cx(&r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[primchar]) THEN
  MP_TAC(SPECL [`r:num`; `chr:num->complex`] GSUM_PARSEVAL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vsum {n | n < r} (\n. gsum r chr n * cnj(gsum r chr n)) =
    vsum {n | n < r} (\n. (chr n * cnj(chr n)) *
                          (gsum r chr 1 * cnj(gsum r chr 1)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`r:num`; `chr:num->complex`; `n:num`] GSUM_PRIMITIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CNJ_MUL; CNJ_CNJ] THEN REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_SUM_NORM2] THEN
  SUBGOAL_THEN `~(Cx(&(phi r)) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN
    MP_TAC(SPEC `r:num` PHI_LOWERBOUND_1_STRONG) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`gsum r chr 1 * cnj(gsum r chr 1)`,`x:complex`) THEN
  SPEC_TAC(`Cx(&(phi r))`,`p:complex`) THEN CONV_TAC COMPLEX_FIELD);;

let CHARACTER_NEG1_SQUARE = prove
 (`!r chr. ~(r = 0) /\ dirichlet_character r chr
           ==> chr(r - 1) * chr(r - 1) = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL th)]) THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(chr:num->complex) 1` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]] THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `r:num` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ARITH_RULE `~(r = 0) ==> r = (r - 1) + 1`) THEN
  ASM_REWRITE_TAC[] THEN ABBREV_TAC `s = r - 1` THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE);;

let GSUM_CNJ = prove
 (`!r chr. ~(r = 0) /\ dirichlet_character r chr
           ==> gsum r (\n. cnj(chr n)) 1 =
               cnj(chr(r - 1)) * cnj(gsum r chr 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(r - 1,r)` ASSUME_TAC THENL
   [MP_TAC(ARITH_RULE `~(r = 0) ==> r = (r - 1) + 1`) THEN
    ASM_REWRITE_TAC[] THEN ABBREV_TAC `s = r - 1` THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cnj(gsum r chr 1) = gsum r (\n. cnj(chr n)) (r - 1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[gsum] THEN SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CNJ_MUL; CNJ_ROOTU_POW; MULT_CLAUSES] THEN
    REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`; `\n. cnj((chr:num->complex) n)`; `r - 1`]
    GSUM_COPRIME) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CNJ; CNJ_CNJ] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`r:num`; `chr:num->complex`; `r - 1`]
    DIRICHLET_CHARACTER_MUL_CNJ) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_0 th]) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`gsum r (\n. cnj((chr:num->complex) n)) 1`,`g:complex`) THEN
  SPEC_TAC(`cnj((chr:num->complex)(r - 1))`,`c:complex`) THEN
  SPEC_TAC(`(chr:num->complex)(r - 1)`,`p:complex`) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The twist operator and its q-expansion.                                   *)
(* ------------------------------------------------------------------------- *)

let twistop = new_definition
 `twistop r (chr:num->complex) (f:complex->complex) =
    \z. vsum {u | u < r} (\u. cnj(chr u) * f(z + Cx(&u / &r)))`;;

let UHP_TRANSLATE = prove
 (`!z x. z + Cx x IN upper_halfplane <=> z IN upper_halfplane`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID]);;

let QNOME_1_TRANSLATE = prove
 (`!z u r. nome (&1) (z + Cx(&u / &r)) = nome (&1) z * rootu r pow u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nome; ROOTU_POW; GSYM CEXP_ADD; CX_DIV] THEN
  AP_TERM_TAC THEN REWRITE_TAC[complex_div; COMPLEX_INV_1] THEN
  CONV_TAC COMPLEX_RING);;

let QEXP1_TRANSLATE_SUMS = prove
 (`!f r u z.
        qexp1 f /\ z IN upper_halfplane
        ==>
        ((\n. (rootu r pow (u * n) * qcoefficient (&1) f n) *
          nome (&1) z pow n)
             sums f(z + Cx(&u / &r))) (from 0)`,
  REWRITE_TAC[qexp1] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z + Cx(&u / &r)`) THEN
  ASM_REWRITE_TAC[UHP_TRANSLATE; QNOME_1_TRANSLATE] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_POW_MUL; GSYM COMPLEX_POW_POW] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let QCOEFF_TRANSLATE = prove
 (`!f r u. qexp1 f
           ==> qcoefficient (&1) (\z. f(z + Cx(&u / &r))) =
               \n. rootu r pow (u * n) * qcoefficient (&1) f n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  ASM_SIMP_TAC[REAL_LT_01; QEXP1_TRANSLATE_SUMS]);;

let QEXP1_TRANSLATE = prove
 (`!f r u. qexp1 f ==> qexp1 (\z. f(z + Cx(&u / &r)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[qexp1] THEN
  ASM_SIMP_TAC[QCOEFF_TRANSLATE; QEXP1_TRANSLATE_SUMS]);;

let QEXP1_TWISTOP = prove
 (`!r chr f.
        qexp1 f
        ==> qexp1 (twistop r chr f) /\
            qcoefficient (&1) (twistop r chr f) =
            \n. gsum r (\u. cnj(chr u)) n * qcoefficient (&1) f n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[twistop] THEN
  MP_TAC(ISPECL [`\u z. (f:complex->complex)(z + Cx(&u / &r))`;
                 `\u. cnj((chr:num->complex) u)`; `{u:num | u < r}`]
    QCOEFF_VSUM_QEXP1) THEN
  MP_TAC(ISPECL [`\u z. (f:complex->complex)(z + Cx(&u / &r))`;
                 `\u. cnj((chr:num->complex) u)`; `{u:num | u < r}`]
    QEXP1_VSUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; QEXP1_TRANSLATE] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[QCOEFF_TRANSLATE; FUN_EQ_THM; gsum] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* Translates as slashes, and the conjugation identity for Gamma0(N r^2).    *)
(* ------------------------------------------------------------------------- *)

let TRANSLATE_DET_POS = prove
 (`!r u. ~(r = 0)
  ==> &0 < ring_matrix_det integer_ring (ring_mat2 (&r) (&u) (&0) (&r))`,
  REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RZERO; INT_SUB_RZERO] THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_LT] THEN
  SIMP_TAC[LT_NZ; MULT_EQ_0]);;

let JFAC_TRANSLATE = prove
 (`!r u w. automorphy_factor (ring_mat2 (&r) (&u) (&0) (&r)) w = Cx(&r)`,
  REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; int_of_num_th; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_LID]);;

let MOEBIUS_TRANSLATE = prove
 (`!r u w. ~(r = 0)
           ==> fractional_linear (ring_mat2 (&r) (&u) (&0) (&r)) w =
               w + Cx(&u / &r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_of_num_th; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_LID] THEN
  REWRITE_TAC[CX_DIV] THEN UNDISCH_TAC `~(r = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

let TRANSLATE_SLASH = prove
 (`!k r u f z.
        ~(r = 0)
        ==> f(z + Cx(&u / &r)) =
            Cx(&r) pow k *
                modular_slash (&k) (ring_mat2 (&r) (&u) (&0) (&r)) f z`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SLASH_APPLY; JFAC_TRANSLATE; MOEBIUS_TRANSLATE] THEN
  SUBGOAL_THEN `~(Cx(&r) pow k = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SPEC_TAC(`Cx(&r) pow k`,`p:complex`) THEN CONV_TAC COMPLEX_FIELD);;

let TWISTOP_SLASH = prove
 (`!k r chr f.
        ~(r = 0)
        ==> twistop r chr f =
            \z. vsum {u | u < r}
                  (\u. (cnj(chr u) * Cx(&r) pow k) *
                       modular_slash (&k) (ring_mat2 (&r) (&u) (&0) (&r)) f
                           z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[twistop; FUN_EQ_THM] THEN
  X_GEN_TAC `z:complex` THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `u:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:num`; `r:num`; `u:num`; `f:complex->complex`;
                `z:complex`] TRANSLATE_SLASH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let TWIST_MATRIX = prove
 (`!N r u e A.
        ~(r = 0) /\ A IN congruence_subgroup_0 (N * r EXP 2) /\
        (&e == A$2$2 * A$2$2) (mod &r)
        ==> ?A'. A' IN congruence_subgroup_0 N /\ (A'$2$2 == A$2$2) (mod &N) /\
                 ring_matrix_mul integer_ring (ring_mat2 (&r) (&u) (&0) (&r)) A
                     =
                 ring_matrix_mul integer_ring A'
                     (ring_mat2 (&r) (&((u * e) MOD r)) (&0) (&r))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`A:mat2`,`A:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT]
  THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c1:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides]) THEN
  SUBGOAL_THEN `&(N * r EXP 2):int = &N * &r * &r` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_MUL; EXP_2]; ALL_TAC] THEN
  SUBGOAL_THEN `(&((u * e) MOD r):int == &u * &e) (mod &r)` MP_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_MUL; GSYM num_congruent; CONG_MOD]; ALL_TAC] THEN
  ABBREV_TAC `v = (u * e) MOD r` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?t. &u * d - a * &v = &r * (t:int)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_divides] THEN
    UNDISCH_TAC `(&v:int == &u * &e) (mod &r)` THEN
    UNDISCH_TAC `(&e:int == d * d) (mod &r)` THEN
    UNDISCH_TAC `&(N * r EXP 2):int = &N * &r * &r` THEN
    UNDISCH_TAC `a * d - b * &(N * r EXP 2) * c1 = &1:int` THEN
    SPEC_TAC(`&(N * r EXP 2):int`,`M:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  EXISTS_TAC
   `(ring_mat2 (a + &u * &r * (&N * c1)) (b + t - &u * (&N * c1) * &v)
     (&(N * r EXP 2) * c1) (d - &r * (&N * c1) * &v):mat2)` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_MUL_MAT2;
              MAT2_EQ] THEN
  MP_TAC(ASSUME `a * d - b * &(N * r EXP 2) * c1 = &1:int`) THEN
  MP_TAC(ASSUME `&(N * r EXP 2):int = &N * &r * &r`) THEN
  SPEC_TAC(`&(N * r EXP 2):int`,`M:int`) THEN GEN_TAC THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `&u * d - a * &v = &r * (t:int)` THEN
    UNDISCH_TAC `a * d - b * (&N * &r * &r) * c1 = &1:int` THEN
    CONV_TAC INT_RING;
    CONV_TAC INTEGER_RULE;
    CONV_TAC INTEGER_RULE;
    CONV_TAC INT_RING;
    UNDISCH_TAC `&u * d - a * &v = &r * (t:int)` THEN CONV_TAC INT_RING;
    CONV_TAC INT_RING;
    CONV_TAC INT_RING]);;

let TWIST_TERM = prove
 (`!N r chi k f A z u e.
        ~(N = 0) /\ ~(r = 0) /\
        (!B w. B IN congruence_subgroup_0 N /\ w IN upper_halfplane
               ==> modular_slash (&k) B f w =
                   chi (num_of_int ((B$2$2) rem &N)) * f w) /\
        A IN congruence_subgroup_0 (N * r EXP 2) /\
            (&e == A$2$2 * A$2$2) (mod &r) /\
        z IN upper_halfplane
        ==> f(fractional_linear A z + Cx(&u / &r)) =
            automorphy_factor A z pow k * chi (num_of_int ((A$2$2) rem &N)) *
            f(z + Cx(&((u * e) MOD r) / &r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `r:num`; `u:num`; `e:num`; `A:mat2`]
    TWIST_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A':mat2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `v = (u * e) MOD r` THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (A:mat2) = &1 /\
      ring_matrix_det integer_ring (A':mat2) = &1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_IN_SL2Z; IN_SL2Z_DET]; ALL_TAC] THEN
  SUBGOAL_THEN `z + Cx(&v / &r) IN upper_halfplane` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[UHP_TRANSLATE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(automorphy_factor A z = Cx(&0)) /\
       ~(automorphy_factor A' (z + Cx(&v / &r)) = Cx(&0)) /\
    ~(Cx(&r) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
      ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
      INT_ARITH_TAC;
      MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
      ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
      INT_ARITH_TAC;
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fractional_linear A z + Cx(&u / &r) =
       fractional_linear A' (z + Cx(&v / &r)) /\
    automorphy_factor A' (z + Cx(&v / &r)) = automorphy_factor A z`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      MP_TAC(AP_THM (AP_TERM `fractional_linear` th) `z:complex`) THEN
      MP_TAC(AP_THM (AP_TERM `automorphy_factor` th) `z:complex`)) THEN
    ASM_SIMP_TAC[AUTOMORPHY_FACTOR_MUL; FRACTIONAL_LINEAR_MUL; JFAC_TRANSLATE;
                 MOEBIUS_TRANSLATE] THEN
    UNDISCH_TAC `~(Cx(&r) = Cx(&0))` THEN
    SPEC_TAC(`automorphy_factor A' (z + Cx(&v / &r))`,`x:complex`) THEN
    SPEC_TAC(`automorphy_factor A z`,`y:complex`) THEN
    SPEC_TAC(`Cx(&r)`,`s:complex`) THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `modular_slash (&k) A' f (z + Cx(&v / &r)) =
       chi (num_of_int (((A:mat2)$2$2) rem &N)) *
                                     f(z + Cx(&v / &r))`
  MP_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `chi (num_of_int (((A':mat2)$2$2) rem &N)) *
        f(z + Cx(&v / &r))` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC ZCHAR_CONG_INT THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SLASH_APPLY] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(automorphy_factor A z pow k = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
  SPEC_TAC(`(f:complex->complex)(fractional_linear A' (z + Cx(&v / &r)))`,
           `p:complex`) THEN
  SPEC_TAC(`(f:complex->complex)(z + Cx(&v / &r))`,`q:complex`) THEN
  SPEC_TAC(`(chi:num->complex)
           (num_of_int (((A:mat2)$2$2) rem &N))`,`c:complex`) THEN
  SPEC_TAC(`automorphy_factor A z pow k`,`j:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

let TWIST_REINDEX = prove
 (`!r chr e e' (h:num->complex).
        ~(r = 0) /\ dirichlet_character r chr /\ (e * e' == 1) (mod r)
        ==> vsum {u | u < r} (\u. cnj(chr u) * h((u * e) MOD r)) =
            chr e * vsum {u | u < r} (\u. cnj(chr u) * h u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:num`; `e':num`; `e:num`;
                 `\u. cnj((chr:num->complex) u) * h((u * e) MOD r)`]
    VSUM_MOD_REINDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(e * e':num == 1) (mod r)` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `w:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `((w * e') MOD r * e) MOD r = w` SUBST1_TAC THENL
   [REWRITE_TAC[MOD_MULT_LMOD] THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `w MOD r` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[MOD_LT]] THEN
    REWRITE_TAC[GSYM CONG] THEN UNDISCH_TAC `(e * e':num == 1) (mod r)` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(chr:num->complex)((w * e') MOD r) = chr w * chr e'`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(chr:num->complex)(w * e')` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `r:num` THEN
      ASM_REWRITE_TAC[CONG_MOD];
      ASM_MESON_TAC[DIRICHLET_CHARACTER_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(chr:num->complex) e * chr e' = Cx(&1)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL th)]) THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(chr:num->complex) 1` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]] THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `r:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`; `chr:num->complex`; `e':num`]
    DIRICHLET_CHARACTER_MUL_CNJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `(chr:num->complex) e * chr e' = Cx(&1)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  UNDISCH_TAC `(chr:num->complex) e * chr e' = Cx(&1)` THEN
  REWRITE_TAC[CNJ_MUL] THEN
  SPEC_TAC(`(h:num->complex) w`,`x:complex`) THEN
  SPEC_TAC(`cnj((chr:num->complex) w)`,`a:complex`) THEN
  SPEC_TAC(`cnj((chr:num->complex) e')`,`b:complex`) THEN
  SPEC_TAC(`(chr:num->complex) e'`,`p:complex`) THEN
  SPEC_TAC(`(chr:num->complex) e`,`q:complex`) THEN
  CONV_TAC COMPLEX_RING);;

let TWISTOP_INVARIANT = prove
 (`!N r chi chr k f A z.
        ~(N = 0) /\ ~(r = 0) /\ dirichlet_character r chr /\
        (!B w. B IN congruence_subgroup_0 N /\ w IN upper_halfplane
               ==> modular_slash (&k) B f w =
                   chi (num_of_int ((B$2$2) rem &N)) * f w) /\
        A IN congruence_subgroup_0 (N * r EXP 2) /\ z IN upper_halfplane
        ==> modular_slash (&k) A (twistop r chr f) z =
            (chi (num_of_int ((A$2$2) rem &N)) *
             chr (num_of_int ((A$2$2) rem &r)) pow 2) *
            twistop r chr f z`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `e = num_of_int(((A:mat2)$2$2 * A$2$2) rem &r)` THEN
  ABBREV_TAC `e' = num_of_int(((A:mat2)$1$1 * A$1$1) rem &r)` THEN
  SUBGOAL_THEN `!x. &(num_of_int(x rem &r)) = x rem &r` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    MATCH_MP_TAC INT_REM_POS THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&e == (A:mat2)$2$2 * A$2$2) (mod &r) /\ (e * e' == 1) (mod r)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e"; "e'"] THEN
    ASM_REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL; INT_REM_MOD_SELF] THEN
    MP_TAC(SPECL [`(A:mat2)$2$2 * A$2$2`; `&r:int`] INT_REM_MOD_SELF) THEN
    MP_TAC(SPECL [`(A:mat2)$1$1 * A$1$1`; `&r:int`] INT_REM_MOD_SELF) THEN
    UNDISCH_TAC `A IN congruence_subgroup_0 (N * r EXP 2)` THEN
    SPEC_TAC(`A:mat2`,`A:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                RING_MAT2_COMPONENT]
    THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(automorphy_factor A z pow k = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0; DE_MORGAN_THM] THEN DISJ1_TAC THEN
    MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
    ASM_MESON_TAC[GAMMA0_IN_SL2Z; IN_SL2Z_DET; INT_ARITH `~(&1:int = &0)`];
    ALL_TAC] THEN
  REWRITE_TAC[SLASH_APPLY; twistop] THEN
  SUBGOAL_THEN
   `vsum {u | u < r} (\u. cnj(chr u) * f(fractional_linear A z + Cx(&u / &r)))
       =
    automorphy_factor A z pow k * chi (num_of_int ((A$2$2) rem &N)) *
    vsum {u | u < r} (\u. cnj(chr u) * f(z + Cx(&((u * e) MOD r) / &r)))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `r:num`; `chi:num->complex`; `k:num`;
                  `f:complex->complex`; `A:mat2`; `z:complex`; `u:num`;
                  `e:num`] TWIST_TERM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:num`; `chr:num->complex`; `e:num`; `e':num`;
                 `\w. (f:complex->complex)(z + Cx(&w / &r))`]
    TWIST_REINDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(chr:num->complex) e =
      chr (num_of_int (((A:mat2)$2$2) rem &r)) pow 2`
  SUBST1_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL; COMPLEX_POW_2];
    ALL_TAC] THEN
  UNDISCH_TAC `~(automorphy_factor A z pow k = Cx(&0))` THEN
  SPEC_TAC(`vsum {u | u < r}
              (\u. cnj((chr:num->complex) u) * f(z + Cx(&u / &r)))`,
           `t:complex`) THEN
  SPEC_TAC(`chr (num_of_int (((A:mat2)$2$2) rem &r)) pow 2`,`p:complex`) THEN
  SPEC_TAC(`(chi:num->complex)
           (num_of_int (((A:mat2)$2$2) rem &N))`,`c:complex`) THEN
  SPEC_TAC(`automorphy_factor A z pow k`,`j:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The twisted form is in S_k(N r^2, chi psi^2).                             *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_TWIST = prove
 (`!N r chi chr.
        dirichlet_character N chi /\ dirichlet_character r chr
        ==> dirichlet_character (N * r EXP 2) (\n. chi n * chr n pow 2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dirichlet_character] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [SUBGOAL_THEN
     `(chi:num->complex)(n + N * r EXP 2) = chi n /\
      (chr:num->complex)(n + N * r EXP 2) = chr n`
    (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [SUBST1_TAC(ARITH_RULE `n + N * r EXP 2 = r EXP 2 * N + n`);
      SUBST1_TAC(ARITH_RULE `n + N * r EXP 2 = (N * r) * r + n`)] THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_PERIODIC_GEN];
    REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; ARITH_EQ] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_0 th]) THEN
    UNDISCH_TAC `dirichlet_character N chi` THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_0 th]) THEN
    REWRITE_TAC[COPRIME_RMUL; COPRIME_REXP; ARITH_EQ] THEN
    CONV_TAC TAUT;
    MP_TAC(SPECL [`N:num`; `chi:num->complex`; `m:num`; `n:num`]
      DIRICHLET_CHARACTER_MUL) THEN
    MP_TAC(SPECL [`r:num`; `chr:num->complex`; `m:num`; `n:num`]
      DIRICHLET_CHARACTER_MUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    CONV_TAC COMPLEX_RING]);;

let ZCHAR_TWIST = prove
 (`!N r chi chr x.
        ~(N = 0) /\ ~(r = 0) /\ dirichlet_character N chi /\
        dirichlet_character r chr
        ==> chi (num_of_int (x rem &(N * r EXP 2))) *
            chr (num_of_int (x rem &(N * r EXP 2))) pow 2 =
            chi (num_of_int (x rem &N)) * chr (num_of_int (x rem &r)) pow 2`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[] THEN
  ABBREV_TAC `y = num_of_int(x rem &(N * r EXP 2))` THEN
  SUBGOAL_THEN `(&y == x:int) (mod &(N * r EXP 2))` MP_TAC THENL
   [EXPAND_TAC "y" THEN
    SUBGOAL_THEN
     `&(num_of_int(x rem &(N * r EXP 2))) = x rem &(N * r EXP 2)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; MULT_EQ_0; EXP_EQ_0];
      REWRITE_TAC[INT_REM_MOD_SELF]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(chi:num->complex) y = chi (num_of_int (x rem &N)) /\
    (chr:num->complex) y = chr (num_of_int (x rem &r))`
  (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`N:num`; `chi:num->complex`; `y:num`] ZCHAR_NUM);
    MP_TAC(SPECL [`r:num`; `chr:num->complex`; `y:num`] ZCHAR_NUM)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ZCHAR_CONG_INT THEN
  UNDISCH_TAC `(&y == x:int) (mod (&N * &r pow 2))` THEN
  CONV_TAC INTEGER_RULE);;

let CUSP_FORM_CHAR_TWISTOP = prove
 (`!N r chi chr k f.
        ~(N = 0) /\ ~(r = 0) /\ dirichlet_character N chi /\
        dirichlet_character r chr /\ cusp_form_char k N chi f
        ==> cusp_form_char k (N * r EXP 2) (\n. chi n * chr n pow 2)
                           (twistop r chr f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[CUSP_FORM_CHAR_MULT; cusp_form_mult]) THEN
  REWRITE_TAC[CUSP_FORM_CHAR_MULT; cusp_form_mult] THEN
  MP_TAC(SPECL [`k:num`; `r:num`; `chr:num->complex`; `f:complex->complex`]
    TWISTOP_SLASH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `u:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN
    ASM_SIMP_TAC[TRANSLATE_DET_POS];
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(K ALL_TAC o
      check (fun th -> can (find_term ((=) `twistop`)) (concl th))) THEN
    ASM_SIMP_TAC[ZCHAR_TWIST] THEN
    MATCH_MP_TAC TWISTOP_INVARIANT THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `modular_slash (&k) A (\z. vsum {u | u < r}
                                 (\u. (cnj(chr u) * Cx(&r) pow k) *
                                      modular_slash (&k)
                                          (ring_mat2 (&r) (&u) (&0) (&r):mat2)
                                              f z))
                                              =
      \z. vsum {u | u < r}
            (\u. (cnj(chr u) * Cx(&r) pow k) *
                 modular_slash (&k) A
                     (modular_slash (&k) (ring_mat2 (&r) (&u) (&0) (&r):mat2)
                      f) z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
      SIMP_TAC[SLASH_VSUM; FINITE_NUMSEG_LT] THEN
      REWRITE_TAC[SLASH_CMUL; ETA_AX];
      ALL_TAC] THEN
    MATCH_MP_TAC VANISHING_AT_INFINITY_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `u:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC VANISHING_AT_INFINITY_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MP_TAC(SPECL
           [`k:num`; `(ring_mat2 (&r) (&u) (&0) (&r):mat2)`;
            `f:complex->complex`]
      SLASH_AT_INFINITY_ALL) THEN
    ASM_SIMP_TAC[TRANSLATE_DET_POS]]);;

(* ------------------------------------------------------------------------- *)
(* The normalized twist for a primitive character: coefficients psi(n) a(n). *)
(* ------------------------------------------------------------------------- *)

let twist = new_definition
 `twist r (chr:num->complex) f =
    \z. inv(gsum r (\n. cnj(chr n)) 1) * twistop r chr f z`;;

let QEXP1_CMUL = prove
 (`!c f. qexp1 f
         ==> qexp1 (\z. c * f z) /\
             qcoefficient (&1) (\z. c * f z) = \n. c * qcoefficient (&1) f n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qexp1] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==>
        ((\n. (c * qcoefficient (&1) f n) * nome (&1) z pow n) sums (c * f z))
            (from 0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `qcoefficient (&1) (\z. c * f z) =
      \n. c * qcoefficient (&1) f n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN ASM_REWRITE_TAC[REAL_LT_01]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let GSUM_CNJ_NONZERO = prove
 (`!r chr. ~(r = 0) /\ primchar r chr
           ==> ~(gsum r (\n. cnj(chr n)) 1 = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:num`; `\n. cnj((chr:num->complex) n)`] GSUM_NORM) THEN
  ASM_SIMP_TAC[PRIMCHAR_CNJ; COMPLEX_MUL_LZERO; CX_INJ; REAL_OF_NUM_EQ]);;

let QEXP1_TWIST = prove
 (`!r chr f.
        ~(r = 0) /\ primchar r chr /\ qexp1 f
        ==> qexp1 (twist r chr f) /\
            qcoefficient (&1) (twist r chr f) =
                \n. chr n * qcoefficient (&1) f n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:num`; `chr:num->complex`; `f:complex->complex`]
    QEXP1_TWISTOP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`inv(gsum r (\n. cnj((chr:num->complex) n)) 1)`;
                `twistop r chr f`] QEXP1_CMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[twist; FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(SPECL [`r:num`; `\n. cnj((chr:num->complex) n)`; `n:num`]
    GSUM_PRIMITIVE) THEN
  ASM_SIMP_TAC[PRIMCHAR_CNJ; CNJ_CNJ] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(SPECL [`r:num`; `chr:num->complex`] GSUM_CNJ_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`gsum r (\n. cnj((chr:num->complex) n)) 1`,`g:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

let CUSP_FORM_CHAR_TWIST = prove
 (`!N r chi chr k f.
        ~(N = 0) /\ ~(r = 0) /\ dirichlet_character N chi /\
        dirichlet_character r chr /\ cusp_form_char k N chi f
        ==> cusp_form_char k (N * r EXP 2) (\n. chi n * chr n pow 2)
                           (twist r chr f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[twist; CUSP_FORM_CHAR_MULT] THEN
  MATCH_MP_TAC CUSP_FORM_MULT_CMUL THEN
  REWRITE_TAC[GSYM CUSP_FORM_CHAR_MULT; ETA_AX] THEN
  MATCH_MP_TAC CUSP_FORM_CHAR_TWISTOP THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hecke operators and twists.                                               *)
(* ------------------------------------------------------------------------- *)

let TWISTOP_UHP_EQ = prove
 (`!r chr f g z.
        (!w. w IN upper_halfplane ==> f w = g w) /\ z IN upper_halfplane
        ==> twistop r chr f z = twistop r chr g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[twistop] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `u:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[UHP_TRANSLATE]);;

let TWISTOP_CMUL = prove
 (`!r chr c f z. twistop r chr (\w. c * f w) z = c * twistop r chr f z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[twistop] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let TWIST_UHP_EQ = prove
 (`!r chr f g z.
        (!w. w IN upper_halfplane ==> f w = g w) /\ z IN upper_halfplane
        ==> twist r chr f z = twist r chr g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[twist] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC TWISTOP_UHP_EQ THEN ASM_REWRITE_TAC[]);;

let TWIST_CMUL = prove
 (`!r chr c f z. twist r chr (\w. c * f w) z = c * twist r chr f z`,
  REWRITE_TAC[twist; TWISTOP_CMUL] THEN REWRITE_TAC[COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* The twisted Fricke relation and the functional equation of L(f,psi,s).    *)
(* ------------------------------------------------------------------------- *)

let mf_finv = new_definition
 `mf_finv N r u = @v. v < r /\ (N * u * v + 1 == 0) (mod r)`;;

let FINV = prove
 (`!N r u. ~(r = 0) /\ coprime(N,r) /\ coprime(u,r)
           ==> mf_finv N r u < r /\ (N * u * mf_finv N r u + 1 == 0) (mod r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[mf_finv] THEN
  CONV_TAC SELECT_CONV THEN
  MP_TAC(SPECL [`N * u:num`; `r - 1`; `r:num`] CONG_SOLVE) THEN
  ASM_REWRITE_TAC[COPRIME_LMUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num` MP_TAC) THEN DISCH_TAC THEN
  EXISTS_TAC `x MOD r` THEN ASM_REWRITE_TAC[MOD_LT_EQ] THEN
  MP_TAC(SPECL [`x:num`; `r:num`] CONG_MOD) THEN
  UNDISCH_TAC `((N * u) * x == r - 1) (mod r)` THEN
  MP_TAC(ARITH_RULE `~(r = 0) ==> r = (r - 1) + 1`) THEN
  ASM_REWRITE_TAC[] THEN ABBREV_TAC `s = r - 1` THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE);;

let FINV_UNIQUE = prove
 (`!N r u v. ~(r = 0) /\ coprime(N,r) /\ coprime(u,r) /\ v < r /\
             (N * u * v + 1 == 0) (mod r)
             ==> mf_finv N r u = v`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`N:num`; `r:num`; `u:num`] FINV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN
  EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`N * u:num`; `1`; `r:num`] CONG_SOLVE) THEN
  ASM_REWRITE_TAC[COPRIME_LMUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num` MP_TAC) THEN
  UNDISCH_TAC `(N * u * mf_finv N r u + 1 == 0) (mod r)` THEN
  UNDISCH_TAC `(N * u * v + 1 == 0) (mod r)` THEN
  CONV_TAC NUMBER_RULE);;

let FINV_COPRIME = prove
 (`!N r u. ~(r = 0) /\ coprime(N,r) /\ coprime(u,r)
           ==> coprime(mf_finv N r u,r)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`N:num`; `r:num`; `u:num`] FINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  CONV_TAC NUMBER_RULE);;

let FINV_INVOLUTION = prove
 (`!N r u. ~(r = 0) /\ coprime(N,r) /\ coprime(u,r) /\ u < r
           ==> mf_finv N r (mf_finv N r u) = u`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINV_UNIQUE THEN
  ASM_SIMP_TAC[FINV_COPRIME] THEN
  MP_TAC(SPECL [`N:num`; `r:num`; `u:num`] FINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  CONV_TAC NUMBER_RULE);;

let FINV_REINDEX = prove
 (`!N r chr (h:num->complex).
        ~(r = 0) /\ coprime(N,r) /\ dirichlet_character r chr
        ==> vsum {u | u < r} (\u. cnj(chr u) * h(mf_finv N r u)) =
            chr(r - 1) * chr N * vsum {v | v < r} (\v. chr v * h v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!u. ~coprime(u,r) ==> (chr:num->complex) u = Cx(&0)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:num->complex.
        (!u. u < r /\ ~coprime(u,r) ==> g u = Cx(&0))
        ==> vsum {u | u < r} g = vsum {u | u < r /\ coprime(u,r)} g`
  (fun th ->
     MP_TAC(ISPEC `\u. cnj((chr:num->complex) u) * h(mf_finv N r u)` th) THEN
     MP_TAC(ISPEC `\v. (chr:num->complex) v * h v` th)) THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; COMPLEX_VEC_0] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CNJ_CX; COMPLEX_MUL_LZERO] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_UNITS_MOD] THEN
  MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `mf_finv N r` THEN EXISTS_TAC `mf_finv N r` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!u. u < r /\ coprime(u,r)
        ==> (mf_finv N r u < r /\ coprime(mf_finv N r u,r)) /\
            mf_finv N r (mf_finv N r u) = u`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FINV; FINV_COPRIME; FINV_INVOLUTION];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `r:num`; `u:num`] FINV) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `v = mf_finv N r u` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(chr:num->complex) N * chr u * chr v = chr(r - 1)`
  MP_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL th)]) THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `r:num` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(N * u * v + 1 == 0) (mod r)` THEN
    MP_TAC(ARITH_RULE `~(r = 0) ==> r = (r - 1) + 1`) THEN
    ASM_REWRITE_TAC[] THEN ABBREV_TAC `s = r - 1` THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`; `chr:num->complex`] CHARACTER_NEG1_SQUARE) THEN
  MP_TAC(SPECL [`r:num`; `chr:num->complex`; `u:num`]
    DIRICHLET_CHARACTER_MUL_CNJ) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_0 th]) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`(h:num->complex) v`,`x:complex`) THEN
  SPEC_TAC(`cnj((chr:num->complex) u)`,`c:complex`) THEN
  SPEC_TAC(`(chr:num->complex) u`,`a:complex`) THEN
  SPEC_TAC(`(chr:num->complex) v`,`b:complex`) THEN
  SPEC_TAC(`(chr:num->complex) N`,`n:complex`) THEN
  SPEC_TAC(`(chr:num->complex)(r - 1)`,`p:complex`) THEN
  CONV_TAC COMPLEX_RING);;

let SQRT_NUM_TWIST = prove
 (`!N r. sqrt(&(N * r EXP 2)) = &r * sqrt(&N)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; SQRT_MUL] THEN
  SIMP_TAC[POW_2_SQRT; REAL_POS; REAL_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Invariance under Gamma0(N): reindexing by rows (c,d) -> (c,d) g.          *)
(* ------------------------------------------------------------------------- *)

let USUM_EQ = prove
 (`!s f g:A->real^N. (!x. x IN s ==> f x = g x) ==> family_sum s f =
  family_sum s g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_sum] THEN AP_TERM_TAC THEN
  ABS_TAC THEN
  EQ_TAC THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Fubini and Tonelli on the plane, transferred from real^(1,1)finite_sum.   *)
(* ------------------------------------------------------------------------- *)

let CAST_PASTECART = prove
 (`!x y:real^1.
        (lambda i. (pastecart x y)$i):complex = complex(drop x,drop y)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; complex; VECTOR_2] THEN
  SIMP_TAC[pastecart; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_1; ARITH;
           drop]);;

let CAST_SURJ = prove
 (`IMAGE (\w:real^(1,1)finite_sum. (lambda i. w$i):complex)
         (:real^(1,1)finite_sum) = (:complex)`,
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `z:complex` THEN
  EXISTS_TAC `pastecart (lift(Re z)) (lift(Im z))` THEN
  REWRITE_TAC[CAST_PASTECART; LIFT_DROP; COMPLEX_EQ; RE; IM]);;

let CAST_DIMINDEX = prove
 (`dimindex(:(1,1)finite_sum) = dimindex(:2)`,
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2] THEN ARITH_TAC);;

let COMPLEX_FUBINI = prove
 (`!h:complex->real^N.
        h absolutely_integrable_on (:complex)
        ==> negligible {y | ~((\x. h(complex(drop x,drop y)))
                              absolutely_integrable_on (:real^1))} /\
            (\y. integral (:real^1) (\x. h(complex(drop x,drop y))))
            absolutely_integrable_on (:real^1) /\
            integral (:real^1)
              (\y. integral (:real^1) (\x. h(complex(drop x,drop y)))) =
            integral (:complex) h`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `\w:real^(1,1)finite_sum. (h:complex->real^N)(lambda i. w$i)`
    FUBINI_HAS_ABSOLUTE_INTEGRAL_ALT) THEN
  REWRITE_TAC[CAST_PASTECART] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`h:complex->real^N`; `(:real^(1,1)finite_sum)`;
                   `I:num->num`] ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
    REWRITE_TAC[CAST_DIMINDEX; PERMUTES_I; I_THM; CAST_SURJ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:complex->real^N`; `(:real^(1,1)finite_sum)`;
                 `I:num->num`] INTEGRAL_TWIZZLE_EQ) THEN
  REWRITE_TAC[CAST_DIMINDEX; PERMUTES_I; I_THM; CAST_SURJ] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The strip 0 <= Re z < 1 and the integral of y^k f cnj(g) y^s over it.     *)
(* ------------------------------------------------------------------------- *)

let SUMS_FROM_0_1 = prove
 (`!f:num->real^N l.
        f 0 = vec 0 ==> ((f sums l) (from 1) <=> (f sums l) (from 0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sums; FROM_INTER_NUMSEG] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `n:num` THEN SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[VECTOR_ADD_LID]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding: the integral of pet k f g against eisnh over Gamma0(N)\H is    *)
(* twice the integral of pet k f g y^s over the strip.                       *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_INFINITE = prove
 (`!N. INFINITE(congruence_subgroup_0 N)`,
  GEN_TAC THEN MATCH_MP_TAC INFINITE_SUPERSET THEN
  EXISTS_TAC `IMAGE (\n. (ring_mat2 (&1) (&n) (&0) (&1):mat2)) (:num)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      INFINITE_IMAGE_INJ) THEN
    REWRITE_TAC[num_INFINITE; MAT2_EQ; INT_OF_NUM_EQ];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV;
                IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    GEN_TAC THEN REWRITE_TAC[INTEGER_RULE `!a:int. a divides &0`] THEN
    INT_ARITH_TAC]);;

let CUSP_FORM_GAMMA0_SLASH_FDOM_POW = prove
 (`!N k f A j.
        ~(N = 0) /\ cusp_form k (congruence_subgroup_0 N) f /\
            A IN group_carrier modular_group
        ==> ?M. !w. w IN modular_fundamental_domain
            ==> norm(modular_slash (&k) A f w) pow 2 * Im w pow j <= M`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `modular_form_mult k (congruence_subgroup_0 N) (\A. Cx(&1)) f`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_MULT_IMP_MODULAR_FORM_MULT THEN
    ASM_REWRITE_TAC[GSYM CUSP_FORM_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f holomorphic_on upper_halfplane /\
       ((modular_slash (&k) A f) --> Cx(&0)) at_im_posinfinity`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cusp_form k (congruence_subgroup_0 N) f` THEN
    REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num`; `N:num`; `\A:mat2. Cx(&1)`; `f:complex->complex`;
                 `A:mat2`] MODULAR_FORM_MULT_SLASH_QEXPANSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC PETBOUND_QEXP_FDOM THEN
  MAP_EVERY EXISTS_TAC
  [`&N:real`; `qcoefficient (&N) (modular_slash (&k) A f)`] THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ; ETA_AX] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_SIMP_TAC[SL2Z_DET_POS];
    MP_TAC(ISPECL
           [`&N:real`; `modular_slash (&k) A f`; `qcoefficient (&N)
            (modular_slash (&k) A f)`]
      QEXPANSION_VANISHING) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* Absolute convergence of rsdir and the local factors of pairs of newforms. *)
(* ------------------------------------------------------------------------- *)

let NORMNEW_CUSP_FORM = prove
 (`!N k f. normnew N k f ==> cusp_form k (congruence_subgroup_0 N) f`,
  SIMP_TAC[normnew; newform; newspace; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Traces from Gamma0(N) to Gamma0(M) for M | N.                             *)
(* ------------------------------------------------------------------------- *)

let g0cos = new_definition
 `g0cos N M =
     {right_coset modular_group (congruence_subgroup_0 N) m | m IN
      congruence_subgroup_0 M}`;;

let G0COS_SUBSET = prove
 (`!N M. g0cos N M SUBSET
  group_cosets modular_group (congruence_subgroup_0 N)`,
  REWRITE_TAC[g0cos; group_cosets; SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]);;

let FINITE_G0COS = prove
 (`!N M. ~(N = 0) ==> FINITE(g0cos N M)`,
  MESON_TAC[FINITE_SUBSET; FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0;
            G0COS_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* A form in S_k(N,chi) of period 1/p, p prime not dividing N, is zero.      *)
(* ------------------------------------------------------------------------- *)

let QCOEFF_CMUL_QEXP1 = prove
 (`!c f. qexp1 f
  ==> qcoefficient (&1) (\z. c * f z) = \n. c * qcoefficient (&1) f n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `f:complex->complex`; `c:complex`;
                 `Cx(&0)`] QCOEFF_QEXP1_LINEAR) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* Depletion with character and the nonvanishing of petersson0.              *)
(* ------------------------------------------------------------------------- *)

let DEPLETE_PRIME_CHAR = prove
 (`!k L chi p f.
        1 <= k /\ ~(L = 0) /\ dirichlet_character L chi /\ prime p /\
        p divides L /\ cusp_form_char k L chi f
        ==> dirichlet_character (L * p) chi /\
            ?h. cusp_form_char k (L * p) chi h /\
                !n. qcoefficient (&1) h n =
                    if p divides n then Cx(&0) else qcoefficient (&1) f n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `dirichlet_character (L * p) chi` ASSUME_TAC THENL
   [MATCH_MP_TAC DIRICHLET_CHARACTER_RAISE THEN EXISTS_TAC `L:num` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [CONV_TAC NUMBER_RULE;
      ASM_MESON_TAC[PRIME_DIVPROD; DIVIDES_PRIME_PRIME]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `cusp_form_char k L chi (uop p k f)` ASSUME_TAC THENL
   [MATCH_MP_TAC UOP_CUSP_FORM_CHAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cusp_form_char k (L * p) chi (\z. uop p k f (Cx(&p) * z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_CHAR_DILATE THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  EXISTS_TAC `\z. (f:complex->complex) z - uop p k f (Cx(&p) * z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_CHAR_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CUSP_FORM_CHAR_MONO THEN EXISTS_TAC `L:num` THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 (f:complex->complex) /\ qexp1 (uop p k f)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC QEXP1_CUSP_CHAR THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `L:num`; `chi:num->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 (\z. uop p k f (Cx(&p) * z))` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_DILATE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`f:complex->complex`; `\z. uop p k f (Cx(&p) * z)`]
    QCOEFF_QEXP1_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`p:num`; `uop p k f`] QCOEFF_DILATE_QEXP1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`p:num`; `k:num`; `f:complex->complex`] UOP_QCOEFF_QEXP1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
  FIRST_X_ASSUM(MP_TAC o ONCE_REWRITE_RULE[MULT_SYM] o
    GEN_REWRITE_RULE I [DIVIDES_DIV_MULT]) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Traces from Gamma0(N) to Gamma0(M) weighted by a character mod M.         *)
(* ------------------------------------------------------------------------- *)

let ZCHAR_GAMMA0_LIFT = prove
 (`!N M chi chr A.
        ~(N = 0) /\ M divides N /\ dirichlet_character N chi /\
        dirichlet_character M chr /\ (!a. coprime(a,N) ==> chr a = chi a) /\
        A IN congruence_subgroup_0 N
        ==> chr (num_of_int ((A$2$2) rem &M)) =
            chi (num_of_int ((A$2$2) rem &N))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `A:mat2`] GAMMA0_D_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `r = num_of_int((A:mat2)$2$2 rem &N)` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `chr:num->complex`; `(A:mat2)$2$2`; `r:num`]
    DIRICHLET_CHARACTER_NUM_OF_INT_REM) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(&r == (A:mat2)$2$2) (mod &N)` THEN
    UNDISCH_TAC `M divides N` THEN REWRITE_TAC[num_divides] THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Double cosets for weighted traces, and characters through gcd(M,M').      *)
(* ------------------------------------------------------------------------- *)

let CONG_CRT_NUM = prove
 (`!a b m n.
        ~(m = 0) /\ ~(n = 0) /\ (a == b) (mod gcd(m,n))
        ==> ?x. (x == a) (mod m) /\ (x == b) (mod n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`&a:int`; `&b:int`; `&m:int`; `&n:int`] (INTEGER_RULE
   `!a1 a2 n1 n2:int.
        (a1 == a2) (mod (gcd(n1,n2)))
        ==> ?x. (x == a1) (mod n1) /\ (x == a2) (mod n2)`)) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(a == b) (mod gcd(m,n))` THEN
    REWRITE_TAC[num_congruent; NUM_GCD];
    DISCH_THEN(X_CHOOSE_TAC `x:int`)] THEN
  EXISTS_TAC `num_of_int(x rem &(m * n))` THEN
  SUBGOAL_THEN `&(num_of_int(x rem &(m * n))) = x rem &(m * n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; MULT_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[num_congruent] THEN
  MP_TAC(SPECL [`x:int`; `&(m * n):int`] INT_REM_MOD_SELF) THEN
  UNDISCH_TAC `(x:int == &a) (mod &m) /\ (x == &b) (mod &n)` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  SPEC_TAC(`x rem (&m * &n)`,`y:int`) THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Splitting a character mod q L (coprime) into characters mod q and mod L.  *)
(* ------------------------------------------------------------------------- *)

let charpart = new_definition
 `charpart q L (chi:num->complex) n =
    if coprime(n,q) then chi(@m. (m == n) (mod q) /\ (m == 1) (mod L))
    else Cx(&0)`;;

let CHARPART_LIFT = prove
 (`!q L n. ~(q = 0) /\ ~(L = 0) /\ coprime(q,L)
           ==> ((@m. (m == n) (mod q) /\ (m == 1) (mod L)) == n) (mod q) /\
               ((@m. (m == n) (mod q) /\ (m == 1) (mod L)) == 1) (mod L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC CONG_CRT_NUM THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `coprime(q:num,L)` THEN CONV_TAC NUMBER_RULE);;

let CHARPART_CONG = prove
 (`!q L chi n m.
        ~(q = 0) /\ ~(L = 0) /\ coprime(q,L) /\
        dirichlet_character (q * L) chi /\ coprime(n,q) /\
        (m == n) (mod q) /\ (m == 1) (mod L)
        ==> charpart q L chi n = chi m`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[charpart] THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `q * L:num` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`q:num`; `L:num`; `n:num`] CHARPART_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`@m. (m == n) (mod q) /\ (m == 1) (mod L)`,`m0:num`) THEN
  MAP_EVERY UNDISCH_TAC
   [`coprime(q:num,L)`; `(m:num == n) (mod q)`; `(m:num == 1) (mod L)`] THEN
  CONV_TAC NUMBER_RULE);;

let CHARPART = prove
 (`!q L chi.
        ~(q = 0) /\ ~(L = 0) /\ coprime(q,L) /\
        dirichlet_character (q * L) chi
        ==> dirichlet_character q (charpart q L chi)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dirichlet_character] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `coprime(n + q,q) <=> coprime(n,q)` ASSUME_TAC THENL
     [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    ASM_CASES_TAC `coprime(n,q)` THENL
     [ALL_TAC; ASM_REWRITE_TAC[charpart]] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `chi(@m. (m == n) (mod q) /\ (m == 1) (mod L)):complex` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CHARPART_CONG THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`q:num`; `L:num`; `n:num`] CHARPART_LIFT) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`@m. (m == n) (mod q) /\ (m == 1) (mod L)`,`m0:num`) THEN
      CONV_TAC NUMBER_RULE;
      ASM_REWRITE_TAC[charpart]];
    X_GEN_TAC `n:num` THEN REWRITE_TAC[charpart] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(REWRITE_RULE
      [dirichlet_character] th))]) THEN
    MP_TAC(SPECL [`q:num`; `L:num`; `n:num`] CHARPART_LIFT) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`@m. (m == n) (mod q) /\ (m == 1) (mod L)`,`m0:num`) THEN
    UNDISCH_TAC `coprime(n:num,q)` THEN CONV_TAC NUMBER_RULE;
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
    ASM_CASES_TAC `coprime(a,q) /\ coprime(b,q)` THENL
     [ALL_TAC;
      SUBGOAL_THEN `~coprime(a * b:num,q)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[COPRIME_LMUL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[charpart] THEN
      ASM_CASES_TAC `coprime(a:num,q)` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
      SUBGOAL_THEN `~coprime(b:num,q)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
      ASM_MESON_TAC[]] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(SPECL [`q:num`; `L:num`; `a:num`] CHARPART_LIFT) THEN
    MP_TAC(SPECL [`q:num`; `L:num`; `b:num`] CHARPART_LIFT) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`@m. (m == b) (mod q) /\ (m == 1) (mod L)`,`mb:num`) THEN
    SPEC_TAC(`@m. (m == a) (mod q) /\ (m == 1) (mod L)`,`ma:num`) THEN
    REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `charpart q L chi a = chi ma /\ charpart q L chi b = chi mb /\
      charpart q L chi (a * b) = chi(ma * mb)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC CHARPART_CONG THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`(ma:num == a) (mod q)`; `(mb:num == b) (mod q)`;
        `(ma:num == 1) (mod L)`; `(mb:num == 1) (mod L)`;
        `coprime(a:num,q)`; `coprime(b:num,q)`] THEN
      CONV_TAC NUMBER_RULE;
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(REWRITE_RULE
        [dirichlet_character] th))])]]);;

let CHARPART_MUL = prove
 (`!q L chi n.
        ~(q = 0) /\ ~(L = 0) /\ coprime(q,L) /\
        dirichlet_character (q * L) chi
        ==> chi n = charpart q L chi n * charpart L q chi n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dirichlet_character (L * q) chi /\ coprime(L,q)`
  STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `coprime(q:num,L)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `coprime(n,q) /\ coprime(n,L)` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC);
    SUBGOAL_THEN `~coprime(n:num,q * L)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COPRIME_RMUL]; ALL_TAC] THEN
    SUBGOAL_THEN `(chi:num->complex) n = Cx(&0)` SUBST1_TAC THENL
     [UNDISCH_TAC `dirichlet_character (q * L) (chi:num->complex)` THEN
      REWRITE_TAC[dirichlet_character] THEN
      DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[charpart] THEN
    ASM_CASES_TAC `coprime(n:num,q)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    SUBGOAL_THEN `~coprime(n:num,L)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
    UNDISCH_TAC `~(coprime(n:num,q) /\ coprime(n,L))` THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`q:num`; `L:num`; `n:num`] CHARPART_LIFT) THEN
  MP_TAC(SPECL [`L:num`; `q:num`; `n:num`] CHARPART_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`@m. (m == n) (mod L) /\ (m == 1) (mod q)`,`m2:num`) THEN
  SPEC_TAC(`@m. (m == n) (mod q) /\ (m == 1) (mod L)`,`m1:num`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `charpart q L chi n = chi m1 /\ charpart L q chi n = chi m2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CHARPART_CONG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(REWRITE_RULE
    [dirichlet_character] th)))]) THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `q * L:num` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`coprime(q:num,L)`; `(m1:num == n) (mod q)`; `(m1:num == 1) (mod L)`;
    `(m2:num == n) (mod L)`; `(m2:num == 1) (mod q)`] THEN
  CONV_TAC NUMBER_RULE);;

let alchar = new_definition
 `alchar q L (chi:num->complex) n =
    cnj(charpart q L chi n) * charpart L q chi n`;;

let DIRICHLET_CHARACTER_ALCHAR = prove
 (`!q L chi.
        ~(q = 0) /\ ~(L = 0) /\ coprime(q,L) /\
        dirichlet_character (q * L) chi
        ==> dirichlet_character (q * L) (alchar q L chi)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dirichlet_character (L * q) chi /\ coprime(L,q)`
  STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `coprime(q:num,L)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dirichlet_character q (charpart q L chi) /\
    dirichlet_character L (charpart L q chi)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CHARPART THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[dirichlet_character; alchar] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN BINOP_TAC THENL [AP_TERM_TAC; ALL_TAC] THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THENL
     [EXISTS_TAC `q:num`; EXISTS_TAC `L:num`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
    X_GEN_TAC `n:num` THEN
    REWRITE_TAC[COMPLEX_ENTIRE; CNJ_EQ_0; COPRIME_RMUL; DE_MORGAN_THM] THEN
    MP_TAC(SPEC `n:num` (CONJUNCT1(CONJUNCT2(REWRITE_RULE[dirichlet_character]
      (ASSUME `dirichlet_character q (charpart q L chi)`))))) THEN
    MP_TAC(SPEC `n:num` (CONJUNCT1(CONJUNCT2(REWRITE_RULE[dirichlet_character]
      (ASSUME `dirichlet_character L (charpart L q chi)`))))) THEN
    SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
    MP_TAC(SPECL [`a:num`; `b:num`]
      (CONJUNCT2(CONJUNCT2(REWRITE_RULE[dirichlet_character]
      (ASSUME `dirichlet_character q (charpart q L chi)`))))) THEN
    MP_TAC(SPECL [`a:num`; `b:num`]
      (CONJUNCT2(CONJUNCT2(REWRITE_RULE[dirichlet_character]
      (ASSUME `dirichlet_character L (charpart L q chi)`))))) THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CNJ_MUL] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* W_q maps S_k(q L, chi) to S_k(q L, alchar q L chi).                       *)
(* ------------------------------------------------------------------------- *)

let ALMAT_CONJ_CHAR = prove
 (`!q L W B.
        ~(q = 0) /\ almat (q * L) q W /\ B IN congruence_subgroup_0 (q * L)
        ==> ?A. A IN congruence_subgroup_0 (q * L) /\
            ring_matrix_mul integer_ring W B =
                ring_matrix_mul integer_ring A W /\
                (A$2$2 == B$1$1) (mod &q) /\
                (A$2$2 == B$2$2) (mod &L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `q:num`; `W:mat2`] ALMAT_PARAM) THEN
  ANTS_TAC THENL
   [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  UNDISCH_TAC `(B:mat2) IN congruence_subgroup_0 (q * L)` THEN
  SPEC_TAC(`B:mat2`,`B:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
              GSYM
              INT_OF_NUM_MUL;
              int_divides] THEN
  MAP_EVERY X_GEN_TAC [`al:int`; `be:int`; `cg:int`; `de:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `ga:int`
    SUBST_ALL_TAC)) THEN
  EXISTS_TAC
   `(ring_mat2 ((&q * a * al + b * (&q * &L) * ga) * d -
                (&q * a * be + b * de) * &L * c)
                    (--(a * al + b * &L * ga) * b + (&q * a * be + b * de) * a)
                        ((&q * &L) *
                     ((c * al + &q * d * ga) * d - (&L * c * be + d * de) * c))
                         (--(&L * c * al + d * (&q * &L) * ga) * b +
                                        ((&q * &L) * c * be + &q * d * de) *
                                            a):mat2)` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ;
              RING_MAT2_COMPONENT; GSYM INT_OF_NUM_MUL] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`&q * a * d - &L * b * c:int = &1`;
      `al * de - be * (&q * &L) * ga:int = &1`] THEN
    CONV_TAC INT_RING;
    CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `&q * a * d - &L * b * c:int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `&q * a * d - &L * b * c:int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `&q * a * d - &L * b * c:int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `&q * a * d - &L * b * c:int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `&q * a * d - &L * b * c:int = &1` THEN CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `&q * a * d - &L * b * c:int = &1` THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operators and W_q with character: a twisted commutation.        *)
(* ------------------------------------------------------------------------- *)

let ALMAT_HNF_CONJ_CHAR = prove
 (`!q L W n R.
        ~(q = 0) /\ ~(L = 0) /\ ~(n = 0) /\ coprime(n,q * L) /\
        almat (q * L) q W /\ R IN hecke_matrices n
        ==> ?h R'. h IN congruence_subgroup_0 (q * L) /\
            R' IN hecke_matrices n /\
                   ring_matrix_mul integer_ring W R =
                       ring_matrix_mul integer_ring h
                           (ring_matrix_mul integer_ring R' W) /\
                   (R$1$1 == h$2$2 * R'$2$2) (mod &q) /\
                   (R$1$1 * h$2$2 == R'$1$1) (mod &L)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `q:num`; `W:mat2`; `n:num`; `R:mat2`]
    ALMAT_HNF_CONJ) THEN
  SUBST1_TAC(ISPECL [`L:num`; `q:num`] MULT_SYM) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:mat2` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `R':mat2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_matrix_mul integer_ring W (R:mat2) =
      ring_matrix_mul integer_ring h
          (ring_matrix_mul integer_ring (R':mat2) W)` THEN
  UNDISCH_TAC `(h:mat2) IN congruence_subgroup_0 (q * L)` THEN
  UNDISCH_TAC `(R:mat2) IN hecke_matrices n` THEN
  UNDISCH_TAC `(R':mat2) IN hecke_matrices n` THEN
  MP_TAC(SPECL [`L:num`; `q:num`; `W:mat2`] ALMAT_PARAM) THEN
  ANTS_TAC THENL
   [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  REWRITE_TAC[IN_HECKE_MATRICES; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a':num`; `b':num`; `d':num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    SUBST1_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`al:num`; `be:num`; `de:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    SUBST1_TAC)) THEN
  SPEC_TAC(`h:mat2`,`h:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              INTEGER_MATRIX_MUL_MAT2; MAT2_EQ; RING_MAT2_COMPONENT;
              GSYM INT_OF_NUM_MUL; int_divides] THEN
  MAP_EVERY X_GEN_TAC [`h1:int`; `h2:int`; `h3:int`; `h4:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `t:int`
    SUBST_ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(&L * &q) * c * &al =
      (&L * &q) * (t * &q * (&a' * a + &b' * &L * c) + h4 * &d' * c):int`
    MP_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
      CONV_TAC INT_RING;
      ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_ENTIRE; INT_OF_NUM_EQ] THEN
      UNDISCH_TAC `&q * a * d - &L * b * c:int = &1` THEN
      CONV_TAC INTEGER_RULE];
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Extending characters by zero, products of primes, and depletion at a      *)
(* finite set of primes.                                                     *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_EXTEND_ZERO = prove
 (`!N M chi.
        dirichlet_character N chi /\ N divides M
        ==> dirichlet_character M
              (\a. if coprime(a,M) then chi a else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dirichlet_character] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `coprime(n + M,M) <=> coprime(n,M)` SUBST1_TAC THENL
     [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `N divides M` THEN
    CONV_TAC NUMBER_RULE;
    X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ASSUME `dirichlet_character N (chi:num->complex)`) THEN
    REWRITE_TAC[dirichlet_character] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
    MAP_EVERY UNDISCH_TAC [`N divides M`; `coprime(n:num,M)`] THEN
    CONV_TAC NUMBER_RULE;
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN REWRITE_TAC[COPRIME_LMUL] THEN
    ASM_CASES_TAC `coprime(m:num,M)` THEN ASM_CASES_TAC `coprime(n:num,M)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_MUL THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[]]);;

let PRIME_DIVIDES_NPRODUCT_PRIMES = prove
 (`!s. FINITE s
       ==> !x. prime x /\ (!p. p IN s ==> prime p) /\
               x divides nproduct s (\p. p)
               ==> x IN s`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NPRODUCT_CLAUSES; DIVIDES_ONE; NOT_IN_EMPTY] THEN
    MESON_TAC[PRIME_1];
    MAP_EVERY X_GEN_TAC [`y:num`; `s:num->bool`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NPRODUCT_CLAUSES; IN_INSERT] THEN
    X_GEN_TAC `x:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `x divides y \/ x divides nproduct s (\p:num. p)` MP_TAC THENL
     [MATCH_MP_TAC PRIME_DIVPROD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THENL
     [DISJ1_TAC THEN ASM_MESON_TAC[DIVIDES_PRIME_PRIME];
      DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]]);;

let NPRODUCT_PRIMES_DIVIDES_COFACTOR = prove
 (`!s. FINITE s
       ==> !u r. (!p. p IN s ==> prime p /\ p divides r /\ ~(p divides u)) /\
                 u divides r
                 ==> u * nproduct s (\p. p) divides r`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NPRODUCT_CLAUSES; MULT_CLAUSES] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`y:num`; `s:num->bool`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NPRODUCT_CLAUSES; IN_INSERT] THEN
    MAP_EVERY X_GEN_TAC [`u:num`; `r:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `u * nproduct s (\p:num. p) divides r` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `prime y /\ y divides r /\ ~(y divides u)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(y divides nproduct s (\p:num. p))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPEC `s:num->bool` PRIME_DIVIDES_NPRODUCT_PRIMES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:num`) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `coprime(y,u * nproduct s (\p:num. p))` MP_TAC THENL
     [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_MESON_TAC[PRIME_DIVPROD];
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`y divides r`; `u * nproduct s (\p:num. p) divides r`] THEN
    SPEC_TAC(`nproduct s (\p:num. p)`,`P:num`) THEN CONV_TAC NUMBER_RULE]);;

let DEPLETE_SET_CHAR = prove
 (`!s. FINITE s
       ==> !k L chi f.
             1 <= k /\ ~(L = 0) /\ dirichlet_character L chi /\
             (!p. p IN s ==> prime p /\ p divides L) /\
             cusp_form_char k L chi f
             ==> dirichlet_character (L * nproduct s (\p. p)) chi /\
                 ?h. cusp_form_char k (L * nproduct s (\p. p)) chi h /\
                     !n. qcoefficient (&1) h n =
                         if ?p. p IN s /\ p divides n then Cx(&0)
                         else qcoefficient (&1) f n`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NPRODUCT_CLAUSES; MULT_CLAUSES; NOT_IN_EMPTY] THEN
    MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`y:num`; `s:num->bool`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NPRODUCT_CLAUSES] THEN
    MAP_EVERY X_GEN_TAC
     [`k:num`; `L:num`; `chi:num->complex`; `f:complex->complex`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`k:num`; `L:num`; `chi:num->complex`; `f:complex->complex`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `h1:complex->complex` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`k:num`; `L * nproduct s (\p:num. p)`; `chi:num->complex`;
                  `y:num`; `h1:complex->complex`] DEPLETE_PRIME_CHAR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_SIMP_TAC[NPRODUCT_EQ_0] THEN
      ASM_SMT_TAC[IN_INSERT; PRIME_IMP_NZ; DIVIDES_RMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `L * y * nproduct s (\p:num. p) = (L * nproduct s (\p. p)) * y`
    SUBST1_TAC THENL [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `h:complex->complex` THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `n:num` THEN
    REPEAT COND_CASES_TAC THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* W_q^2 on S_k(q L, chi).                                                   *)
(* ------------------------------------------------------------------------- *)

let ALMAT_SQUARE_EXPLICIT = prove
 (`!q L a b c d.
        &q * a * d - &L * b * c = &1
        ==> ring_mat2 (&q * a * a + &L * b * c) (b * (a + d))
                 ((&L * &q) * c * (a + d)) (&L * b * c + &q * d * d)
            IN congruence_subgroup_0 (q * L) /\
            ring_matrix_mul integer_ring
                (ring_mat2 (&q * a) b ((&L * &q) * c) (&q * d))
                     (ring_mat2 (&q * a) b ((&L * &q) * c) (&q * d)) =
            ring_matrix_mul integer_ring (ring_mat2 (&q) (&0) (&0) (&q))
                     (ring_mat2 (&q * a * a + &L * b * c) (b * (a + d))
                           ((&L * &q) * c * (a + d))
                           (&L * b * c + &q * d * d))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ;
              GSYM INT_OF_NUM_MUL] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `&q * a * d - &L * b * c:int = &1` THEN CONV_TAC INT_RING;
    CONV_TAC INTEGER_RULE;
    CONV_TAC INT_RING; CONV_TAC INT_RING; CONV_TAC INT_RING;
    CONV_TAC INT_RING]);;

let SLASH_ALMAT_SQUARE_CHAR = prove
 (`!q L k chi f a b c d z.
        ~(q = 0) /\ ~(L = 0) /\ &q * a * d - &L * b * c = &1 /\
        cusp_form_char k (q * L) chi f /\ z IN upper_halfplane
        ==> modular_slash (&k) (ring_mat2 (&q * a) b ((&L * &q) * c) (&q * d))
            (modular_slash (&k) (ring_mat2 (&q * a) b ((&L * &q) * c) (&q * d))
             f) z =
            inv(Cx(&q) pow k) *
            chi (num_of_int ((&L * b * c + &q * d * d) rem &(q * L))) * f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `L:num`; `a:int`; `b:int`; `c:int`; `d:int`]
    ALMAT_SQUARE_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <
       ring_matrix_det integer_ring
           (ring_mat2 (&q * a) b ((&L * &q) * c) (&q * d):mat2) /\
    &0 < ring_matrix_det integer_ring (ring_mat2 (&q) (&0) (&0) (&q):mat2) /\
    &0 <
        ring_matrix_det integer_ring
            (ring_mat2 (&q * a * a + &L * b * c) (b * (a + d))
                        ((&L * &q) * c * (a + d))
                        (&L * b * c + &q * d * d):mat2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN
      SUBGOAL_THEN
       `(&q * a) * &q * d - b * (&L * &q) * c:int =
        &q * (&q * a * d - &L * b * c)`
      SUBST1_TAC THENL [CONV_TAC INT_RING; ASM_REWRITE_TAC[INT_MUL_RID]] THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
      REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_LZERO; INT_SUB_RZERO;
                  INT_OF_NUM_MUL;
                  INT_OF_NUM_LT; LT_MULT] THEN
      ASM_REWRITE_TAC[LT_NZ];
      MATCH_MP_TAC GAMMA0_DET_POS THEN EXISTS_TAC `q * L:num` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SLASH_MUL] THEN ASM_SIMP_TAC[SLASH_MUL] THEN
  TRANS_TAC EQ_TRANS
   `modular_slash (&k) (ring_mat2 (&q * a * a + &L * b * c) (b * (a + d))
                           ((&L * &q) * c * (a + d))
                               (&L * b * c + &q * d * d):mat2)
                               (\w. inv(Cx(&q) pow k) * (f:complex->complex) w)
                                   z` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    ASM_SIMP_TAC[SLASH_SCALAR];
    ALL_TAC] THEN
  REWRITE_TAC[SLASH_CMUL] THEN AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CUSP_FORM_CHAR_INVARIANT) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(ring_mat2 (&q * a * a + &L * b * c) (b * (a + d))
      ((&L * &q) * c * (a + d)) (&L * b * c + &q * d * d):mat2)`;
    `z:complex`]) THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* pet under a slash of positive determinant; petersson0 as a sum of         *)
(* integrals over the images of the fundamental domain, with character.      *)
(* ------------------------------------------------------------------------- *)

let PET_SLASH_DET = prove
 (`!k M u v z.
        &0 < ring_matrix_det integer_ring M /\ z IN upper_halfplane
        ==> pet k (modular_slash (&k) M u) (modular_slash (&k) M v) z =
            inv(Cx(real_of_int(ring_matrix_det integer_ring M)) pow k) *
                pet k u v (fractional_linear M z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(automorphy_factor M z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[JFAC_NONZERO_UHP]; ALL_TAC] THEN
  SUBGOAL_THEN
  `~(Cx(real_of_int(ring_matrix_det integer_ring (M:mat2))) = Cx(&0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN
    UNDISCH_TAC `&0 < ring_matrix_det integer_ring (M:mat2)` THEN
    REWRITE_TAC[int_lt; int_of_num_th] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[pet; SLASH_APPLY; IM_FRACTIONAL_LINEAR; CNJ_MUL; CNJ_INV;
              CNJ_POW] THEN
  REWRITE_TAC[CX_POW; CX_MUL; CX_DIV; COMPLEX_POW_MUL; COMPLEX_POW_DIV] THEN
  REWRITE_TAC[GSYM CX_POW; COMPLEX_MUL_CNJ] THEN
  REWRITE_TAC[CX_POW; GSYM COMPLEX_POW_POW] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(SPEC_ALL COMPLEX_MUL_CNJ))] THEN
  REWRITE_TAC[COMPLEX_POW_MUL] THEN
  SUBGOAL_THEN `~(cnj(automorphy_factor M z) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CNJ_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`automorphy_factor M z`; `k:num`] COMPLEX_POW_EQ_0) THEN
  MP_TAC(SPECL [`cnj(automorphy_factor M z)`; `k:num`] COMPLEX_POW_EQ_0) THEN
  MP_TAC(SPECL
         [`Cx(real_of_int(ring_matrix_det integer_ring (M:mat2)))`; `k:num`]
         COMPLEX_POW_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* q-expansions seen on the upper half-plane; a period 1/r kills the         *)
(* coefficients off r Z.                                                     *)
(* ------------------------------------------------------------------------- *)

let QEXP1_UHP_TRANSFER = prove
 (`!f g. qexp1 f /\ (!z. z IN upper_halfplane ==> f z = g z) ==> qexp1 g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `qcoefficient (&1) g = qcoefficient (&1) f` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `qexp1 f` THEN REWRITE_TAC[qexp1] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Both cases together (Li, Theorem 3, for q || N).                          *)
(* ------------------------------------------------------------------------- *)

let CHARPART_PRINCIPAL_CHARLEV = prove
 (`!q L chi.
        ~(q = 0) /\ ~(L = 0) /\ coprime(q,L) /\
        dirichlet_character (q * L) chi /\
        (!n. coprime(n,q) ==> charpart q L chi n = Cx(&1))
        ==> charlev L (q * L) chi`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CHARLEV_OF_CHAR THEN
  EXISTS_TAC `charpart L q chi` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`L:num`; `q:num`; `chi:num->complex`] CHARPART) THEN
    SUBST1_TAC(SPECL [`L:num`; `q:num`] MULT_SYM) THEN
    ASM_MESON_TAC[COPRIME_SYM];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`q:num`; `L:num`; `chi:num->complex`; `n:num`]
      CHARPART_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `charpart q L chi n = Cx(&1)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `coprime(n:num,q * L)` THEN CONV_TAC NUMBER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke pseudo-eigenvalue of a twisted newform.                        *)
(* ------------------------------------------------------------------------- *)

let TWIST_CONJFORM = prove
 (`!r chr f.
        ~(r = 0) /\ primchar r chr /\ qexp1 f
        ==> !z. z IN upper_halfplane
                ==> twist r (\n. cnj(chr n)) (conjform f) z =
                    conjform (twist r chr f) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:complex->complex` QEXP1_CONJFORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:num`; `chr:num->complex`; `f:complex->complex`]
         QEXP1_TWIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:num`; `\n. cnj((chr:num->complex) n)`;
                 `conjform (f:complex->complex)`] QEXP1_TWIST) THEN
  ASM_SIMP_TAC[PRIMCHAR_CNJ] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `twist r chr (f:complex->complex)` QEXP1_CONJFORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC QCOEFF_EQ_QEXP1 THEN REWRITE_TAC[ETA_AX] THEN
  ASM_REWRITE_TAC[CNJ_MUL]);;

the_interface := mf_newform_tools_saved_interface;;
