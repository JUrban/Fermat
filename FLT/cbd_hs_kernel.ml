(* ========================================================================= *)
(* L2 of a measure space as an inner product space of functions, and         *)
(* integral operators whose kernels are in L2 of a product measure           *)
(* (Hilbert-Schmidt kernels), for two measure spaces.                        *)
(*                                                                           *)
(* The measure spaces are those of FLT/measurespace.ml (complete, real       *)
(* values, an integral that does not exist is 0). L2 of m is the set         *)
(* measure_lp m (&2) of complex functions. A kernel is a function of the     *)
(* pair, k:A#B->complex, in L2 of prod_measure m1 m2, and                    *)
(*                                                                           *)
(*   integral_operator m2 k u = \x. measure_integral m2 (\y. k(x,y) * u y)   *)
(*                                                                           *)
(* (FLT/cbd_hs_defs.ml) maps functions on the second factor to               *)
(* functions on the first. The main theorems:                                *)
(*                                                                           *)
(*   MEASURE_LP_2_IPS_SEMI_SPACE, MEASURE_LP_2_IPS_NORM,                     *)
(*   MEASURE_LP_2_IPS_COMPLETE, MEASURE_LP_2_IPS_NORM_EQ_0                   *)
(*       L2 with the pairing \u v. measure_integral m (\x. cnj(u x) * v x)   *)
(*       is a complete semi-definite inner product space of functions        *)
(*       (ips_semi_space, ips_complete) with the norm measure_lnorm m (&2);  *)
(*       its vectors of norm 0 are the functions that vanish almost          *)
(*       everywhere. This holds for every measure space.                     *)
(*   MEASURE_LP_2_IPS_SPACE_SUBSPACE                                         *)
(*       a subspace of L2 on which "0 almost everywhere" means 0 is an       *)
(*       ips_space (definite), so that the theorems of                       *)
(*       FLT/cfunspectral.ml and its successors apply to it.                 *)
(*   MEASURE_LP_2_PROD_TENSOR, MEASURE_LP_2_PROD_SWAP                        *)
(*       the functions u(x) * v(y) and k(y,x) in L2 of a product measure,    *)
(*       with their norms.                                                   *)
(*   MEASURE_LP_2_PROD_ROWS, MEASURE_LP_2_PROD_COLUMNS                       *)
(*       almost every row \y. k(x,y) of a kernel is in L2, and the squares   *)
(*       of the norms of the rows integrate to the square of the norm of     *)
(*       the kernel.                                                         *)
(*   INTEGRAL_OPERATOR_LP_2                                                  *)
(*       the integral operator maps L2 of the second factor into L2 of the   *)
(*       first, with norm at most the norm of the kernel.                    *)
(*   INTEGRAL_OPERATOR_LINEAR, INTEGRAL_OPERATOR_IPS_LINEAR                  *)
(*       it is linear as a map of functions when every row is in L2.         *)
(*   INTEGRAL_OPERATOR_ADJOINT, INTEGRAL_KERNEL_ADJOINT_LP_2                 *)
(*       its adjoint is the integral operator of the kernel cnj(k(y,x)).     *)
(*   INTEGRAL_OPERATOR_BESSEL, INTEGRAL_OPERATOR_BESSEL_FINITE               *)
(*       for an orthonormal family b in L2 of the second factor the squares  *)
(*       of the norms of the images of the members of b are summable, with   *)
(*       sum at most the square of the norm of the kernel.                   *)
(*   INTEGRAL_KERNEL_COMPOSE_LP_2, INTEGRAL_OPERATOR_COMPOSE                 *)
(*       the composed kernel, the integral of k1(x,y) * k2(y,z) over y, is   *)
(*       in L2 of the product of the outer factors with norm at most the     *)
(*       product of the norms, and its operator is almost everywhere the     *)
(*       composite of the two operators.                                     *)
(*                                                                           *)
(* Since an integral that does not exist is 0, a statement about the values  *)
(* of an integral operator holds for almost every x, or under the hypothesis *)
(* that every row of the kernel is in L2 (as in INTEGRAL_OPERATOR_LINEAR),   *)
(* and integrals are exchanged only for functions whose integrability on the *)
(* product is proved first. The factors are assumed sigma-finite where       *)
(* Tonelli's theorem, the measurability of rectangles or the theorems on     *)
(* triple products are used (PROD_TONELLI, PROD_RECTANGLE_SETS_SIGMA,        *)
(* PROD_MEASURE_ASSOC of FLT/measureproduct.ml): not for L2 as a             *)
(* space, the swap, or the rows.                                             *)
(*                                                                           *)
(* Method. Rows: Fubini's theorem for norm(k p) pow 2 and, for the           *)
(* measurability of almost every row, for the squares of the positive and    *)
(* negative parts of the real and imaginary part of k. The operator: the     *)
(* Cauchy-Schwarz inequality in every row that is in L2; its measurability   *)
(* by Fubini's theorem for k(x,y) * u y cut off to sets of finite measure    *)
(* in x. Adjoint and composite: Fubini's theorem for a product of two        *)
(* members of L2 of a product measure. Bessel: Bessel's inequality for a     *)
(* finite orthonormal family in L2 (MEASURE_LP_2_BESSEL_INEQUALITY, from     *)
(* MEASURE_BESSEL_INEQUALITY of FLT/measurelp2.ml) in almost every           *)
(* row, integrated over the rows. The composed kernel: Fubini's theorem on   *)
(* the triple product m2 x (m1 x m3) for its measurability, then the bound   *)
(* of the operator of the transposed second kernel on the rows of the first  *)
(* kernel, and Tonelli's theorem.                                            *)
(*                                                                           *)
(* No definitions, overloads or infix. The file pins the numeral priorities  *)
(* after its needs lines and restores the interface at its end.              *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 38 theorems of this file are kept.  *)

let cbd_hs_kernel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_hs_defs.ml";;
type_invention_error := false;;
needs "FLT/cfunhaarint.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := false;;
needs "FLT/measurelp2.ml";;
type_invention_error := false;;
needs "FLT/measurel2operator.ml";;
type_invention_error := false;;
needs "FLT/haarquotient.ml";;
type_invention_error := true;;

let cbd_hs_kernel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Conjugation and complex scalar multiples under the integral. By the       *)
(* convention that a function which is not integrable has integral 0, both   *)
(* rules hold for every function.                                            *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRABLE_NEG_EQ = prove
 (`!(m:A measure_space) (f:A->real).
     measure_real_integrable m (\x. --(f x)) <=> measure_real_integrable m f`,
  REPEAT GEN_TAC THEN EQ_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRAL_NEG) THEN
  SIMP_TAC[REAL_NEG_NEG; ETA_AX]);;

let MEASURE_INTEGRABLE_CNJ = prove
 (`!(m:A measure_space) (f:A->complex).
     measure_integrable m (\x. cnj(f x)) <=> measure_integrable m f`,
  REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
              GSYM IM_DEF; RE_CNJ; IM_CNJ; MEASURE_REAL_INTEGRABLE_NEG_EQ]);;

let MEASURE_INTEGRAL_CNJ = prove
 (`!(m:A measure_space) (f:A->complex).
     measure_integral m (\x. cnj(f x)) = cnj(measure_integral m f)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `measure_integrable m (f:A->complex)` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[measure_integral; MEASURE_INTEGRABLE_CNJ; COMPLEX_VEC_0;
                    CNJ_CX]] THEN
  SUBGOAL_THEN `measure_integrable m (\x:A. cnj((f:A->complex) x))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[MEASURE_INTEGRABLE_CNJ]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; GSYM RE_DEF; GSYM IM_DEF;
              RE_CNJ; IM_CNJ] THEN
  REWRITE_TAC[RE_DEF; IM_DEF] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT; DIMINDEX_2; ARITH;
               MEASURE_REAL_INTEGRAL_NEG]);;

(* The rule for scalar multiples is MEASURE_INTEGRAL_COMPLEX_LMUL_GEN of     *)
(* FLT/automorphic.ml. That file and the files of the three lemmas of        *)
(* the next section have an adelic closure and are not loaded here, so the   *)
(* four lemmas are proved again, with the proofs of the tree, under local    *)
(* names (the prefix CBDHSK_ before the name in the tree).                   *)

let CBDHSK_MEASURE_INTEGRAL_COMPLEX_LMUL_GEN = prove
 (`!(m:A measure_space) (f:A->complex) a.
     measure_integral m (\x. a * f x) = a * measure_integral m f`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `measure_integrable m (f:A->complex)` THENL
   [ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]; ALL_TAC] THEN
  ASM_CASES_TAC `a = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~measure_integrable m (\x:A. (a:complex) * (f:A->complex) x)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\x:A. (a:complex) * (f:A->complex) x`; `inv a:complex`]
      MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
                 ETA_AX];
    ASM_REWRITE_TAC[measure_integral] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Measurable and integrable functions: an integrable function is            *)
(* measurable (MEASURE_INTEGRABLE_IMP_MEASURABLE of FLT/cuspunfold.ml);      *)
(* products of complex measurable functions, and the functions f(FST p) and  *)
(* h(SND p) on a product of sigma-finite measure spaces (the first half of   *)
(* MEASURE_MEASURABLE_COMPLEX_MUL_CNJ, and MEASURE_MEASURABLE_PROD_FST_SND,  *)
(* of FLT/spectralcuspintegral.ml); a complex function is measurable         *)
(* iff its real and imaginary part are; domination almost everywhere.        *)
(* ------------------------------------------------------------------------- *)

let CBDHSK_MEASURE_INTEGRABLE_IMP_MEASURABLE = prove
 (`!(m:A measure_space) (f:A->real^N).
     measure_integrable m f ==> measure_measurable m f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[measure_integrable; MEASURE_MEASURABLE_COMPONENTWISE] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN
  REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1] THEN
  DISCH_THEN(MP_TAC o SPECL [`1`; `t:real`]) THEN
  REWRITE_TAC[LE_REFL; LIFT_COMPONENT; o_THM]);;

let CBDHSK_MEASURE_MEASURABLE_COMPLEX_MUL = prove
 (`!(m:A measure_space) (f:A->complex) (h:A->complex).
     measure_measurable m f /\ measure_measurable m h
     ==> measure_measurable m (\x. f x * h x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. pastecart ((f:A->complex) x) ((h:A->complex) x)`;
    `\v:real^(2,2)finite_sum. (fstcart v:complex) * sndcart v`]
    MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_PASTECART THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN
      SIMP_TAC[ETA_AX; LINEAR_CONTINUOUS_AT; LINEAR_FSTCART;
               LINEAR_SNDCART]];
    REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART]]);;

let CBDHSK_MEASURE_MEASURABLE_PROD_FST_SND = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A->real^N) (h:B->real^N).
     sigma_finite_measure m1 /\ sigma_finite_measure m2
     ==> (measure_measurable m1 f
          ==> measure_measurable (prod_measure m1 m2) (\p. f(FST p))) /\
         (measure_measurable m2 h
          ==> measure_measurable (prod_measure m1 m2) (\p. h(SND p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[measure_measurable] THEN
  CONJ_TAC THEN DISCH_TAC THEN X_GEN_TAC `u:real^N->bool` THEN
  DISCH_TAC THENL
   [SUBGOAL_THEN
     `{p | p IN measure_carrier (prod_measure (m1:A measure_space)
                                                (m2:B measure_space)) /\
           (f:A->real^N)(FST p) IN u} =
      {x | x IN measure_carrier m1 /\ f x IN u} CROSS measure_carrier m2`
    SUBST1_TAC THENL
     [REWRITE_TAC[PROD_MEASURE_CARRIER; EXTENSION; IN_ELIM_THM; IN_CROSS;
                  FORALL_PAIR_THM] THEN MESON_TAC[];
      MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
      ASM_SIMP_TAC[MEASURE_SETS_CARRIER]];
    SUBGOAL_THEN
     `{p | p IN measure_carrier (prod_measure (m1:A measure_space)
                                                (m2:B measure_space)) /\
           (h:B->real^N)(SND p) IN u} =
      measure_carrier m1 CROSS {x | x IN measure_carrier m2 /\ h x IN u}`
    SUBST1_TAC THENL
     [REWRITE_TAC[PROD_MEASURE_CARRIER; EXTENSION; IN_ELIM_THM; IN_CROSS;
                  FORALL_PAIR_THM] THEN MESON_TAC[];
      MATCH_MP_TAC PROD_RECTANGLE_SETS_SIGMA THEN
      ASM_SIMP_TAC[MEASURE_SETS_CARRIER]]]);;

let MEASURE_MEASURABLE_COMPLEX_COMPONENTS = prove
 (`!(m:A measure_space) (f:A->complex).
     measure_measurable m f <=>
     measure_measurable m (lift o (\x. Re(f x))) /\
     measure_measurable m (lift o (\x. Im(f x)))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [MEASURE_MEASURABLE_COMPONENTWISE] THEN
  REWRITE_TAC[MEASURE_MEASURABLE_REAL; DIMINDEX_2; RIGHT_FORALL_IMP_THM;
              FORALL_2; RE_DEF; IM_DEF]);;

let MEASURE_REAL_INTEGRABLE_POS_MONO_AE = prove
 (`!(m:A measure_space) (f:A->real) (h:A->real).
     measure_measurable m (lift o f) /\ measure_real_integrable m h /\
     measure_ae m (\x. &0 <= f x /\ f x <= h x)
     ==> measure_real_integrable m f /\
         measure_real_integral m f <= measure_real_integral m h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC))) THEN
  (* Both functions are changed to 0 on the null set n *)
  ABBREV_TAC `f1 = \x:A. if x IN n then &0 else (f:A->real) x` THEN
  ABBREV_TAC `h1 = \x:A. if x IN n then &0 else (h:A->real) x` THEN
  MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`; `h1:A->real`; `n:A->bool`]
    MEASURE_REAL_INTEGRAL_EQ_OFF_NULL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "h1" THEN SIMP_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `measure_measurable m (lift o (f1:A->real))` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
    EXISTS_TAC
     `lift o (\x:A. if x IN measure_carrier m DIFF n
                    then (f:A->real) x else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_CASES_ZERO THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_SETS_COMPL THEN
      MATCH_MP_TAC MEASURE_NULL_IMP_SETS THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "f1" THEN REWRITE_TAC[o_THM; IN_DIFF] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(x:A) IN n` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f1:A->real`; `h1:A->real`]
    MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["f1"; "h1"] THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f1:A->real`; `f:A->real`; `n:A->bool`]
    MEASURE_REAL_INTEGRAL_EQ_OFF_NULL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "f1" THEN SIMP_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `measure_real_integral m (f1:A->real) <=
    measure_real_integral m (h1:A->real)` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* L2 of a measure space as a semi-definite inner product space of           *)
(* functions: the set measure_lp m (&2) of complex functions with the        *)
(* pairing \u v. measure_integral m (\x. cnj(u x) * v x), which is linear in *)
(* the second argument. Its norm is measure_lnorm m (&2), it is complete,    *)
(* its vectors of norm 0 are the functions that vanish almost everywhere,    *)
(* and a subspace without such vectors other than 0 is an ips_space.         *)
(* ------------------------------------------------------------------------- *)

let MEASURE_LP_2_IPS_SEMI_SPACE = prove
 (`!(m:A measure_space).
     ips_semi_space (measure_lp m (&2))
       (\u v. measure_integral m (\x. cnj(u x) * v x))`,
  GEN_TAC THEN REWRITE_TAC[ips_semi_space] THEN BETA_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_LP_2_ZERO];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_LP_2_ADD THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MEASURE_LP_2_COMPLEX_LMUL];
    MAP_EVERY X_GEN_TAC [`u:A->complex`; `v:A->complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\x:A. cnj((v:A->complex) x) * (u:A->complex) x) =
                  (\x. cnj(cnj(u x) * v x))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; CNJ_MUL; CNJ_CNJ; COMPLEX_MUL_SYM];
      REWRITE_TAC[MEASURE_INTEGRAL_CNJ]];
    MAP_EVERY X_GEN_TAC [`u:A->complex`; `v:A->complex`; `w:A->complex`] THEN
    STRIP_TAC THEN REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\x:A. cnj((u:A->complex) x) * (v:A->complex) x`;
                   `\x:A. cnj((u:A->complex) x) * (w:A->complex) x`]
      MEASURE_INTEGRAL_ADD) THEN
    ASM_SIMP_TAC[MEASURE_LP_2_CNJ_MUL_INTEGRAL];
    MAP_EVERY X_GEN_TAC [`c:complex`; `u:A->complex`; `v:A->complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(\x:A. cnj((u:A->complex) x) * c * (v:A->complex) x) =
                  (\x. c * (cnj(u x) * v x))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[CBDHSK_MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]];
    X_GEN_TAC `u:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `u:A->complex`; `u:A->complex`]
      MEASURE_LP_2_CNJ_MUL_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[real] THEN
    SUBGOAL_THEN `!z:complex. z dot (--ii * z) = &0`
     (fun th -> REWRITE_TAC[th; MEASURE_REAL_INTEGRAL_ZERO]) THENL
     [GEN_TAC THEN
      MP_TAC(SPECL [`z:complex`; `z:complex`] COMPLEX_CNJ_MUL_DOT) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(el 1 (CONJUNCTS th))]) THEN
      REWRITE_TAC[complex_mul; IM; RE_CNJ; IM_CNJ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM NORM_POW_2] THEN
    ASM_SIMP_TAC[MEASURE_LNORM_2_SQRT]]);;

let MEASURE_LP_2_IPS_NORM = prove
 (`!(m:A measure_space) (u:A->complex).
     u IN measure_lp m (&2)
     ==> ips_norm (\u v. measure_integral m (\x. cnj(u x) * v x)) u =
         measure_lnorm m (&2) u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ips_norm] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `u:A->complex`; `u:A->complex`]
    MEASURE_LP_2_CNJ_MUL_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[GSYM NORM_POW_2] THEN
  ASM_SIMP_TAC[MEASURE_LNORM_2_SQRT]);;

let MEASURE_LP_2_IPS_COMPLETE = prove
 (`!(m:A measure_space).
     ips_complete (measure_lp m (&2))
       (\u v. measure_integral m (\x. cnj(u x) * v x))`,
  GEN_TAC THEN REWRITE_TAC[ips_complete] THEN
  X_GEN_TAC `f:num->A->complex` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:num->A->complex`]
    MEASURE_LP_2_COMPLETE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `p:num` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `q:num` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC MEASURE_LP_2_IPS_NORM THEN MATCH_MP_TAC MEASURE_LP_2_SUB THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A->complex`
   (X_CHOOSE_THEN `r:num->num` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `l:A->complex` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REALLIM_SEQUENTIALLY]) THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
  ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ips_norm (\(u:A->complex) (v:A->complex).
                 measure_integral (m:A measure_space) (\x. cnj(u x) * v x))
             (\a. (f:num->A->complex) n a - l a) =
    measure_lnorm m (&2) (\x. f n x - l x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MEASURE_LP_2_IPS_NORM THEN MATCH_MP_TAC MEASURE_LP_2_SUB THEN
    ASM_REWRITE_TAC[ETA_AX];
    REAL_ARITH_TAC]);;

let MEASURE_LP_2_CNJ = prove
 (`!(m:A measure_space) (u:A->complex).
     u IN measure_lp m (&2)
     ==> (\x. cnj(u x)) IN measure_lp m (&2) /\
         measure_lnorm m (&2) (\x. cnj(u x)) = measure_lnorm m (&2) u`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[measure_lp; measure_lnorm; IN_ELIM_THM; COMPLEX_NORM_CNJ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `u:A->complex`; `cnj`]
    MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[CONTINUOUS_AT_CNJ; o_DEF]);;

let MEASURE_LP_2_IPS_SPACE_SUBSPACE = prove
 (`!(m:A measure_space) (v:(A->complex)->bool).
     v SUBSET measure_lp m (&2) /\
     (\a. Cx(&0)) IN v /\
     (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
     (!c x. x IN v ==> (\a. c * x a) IN v) /\
     (!u. u IN v /\ measure_ae m (\x. u x = Cx(&0)) ==> u = (\x. Cx(&0)))
     ==> ips_space v (\u v. measure_integral m (\x. cnj(u x) * v x))`,
  let lemma = prove
   (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
      (v:(A->complex)->bool).
       ips_semi_space s ip /\ v SUBSET s /\
       (\a. Cx(&0)) IN v /\
       (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
       (!c x. x IN v ==> (\a. c * x a) IN v) /\
       (!x. x IN v /\ ip x x = Cx(&0) ==> x = (\a. Cx(&0)))
       ==> ips_space v ip`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ips_semi_space; ips_space; SUBSET] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]) in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma THEN
  EXISTS_TAC `measure_lp (m:A measure_space) (&2):(A->complex)->bool` THEN
  ASM_REWRITE_TAC[MEASURE_LP_2_IPS_SEMI_SPACE] THEN
  X_GEN_TAC `u:A->complex` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(u:A->complex) IN measure_lp (m:A measure_space) (&2)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC MEASURE_LNORM_2_EQ_0_AE THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `u:A->complex`]
    MEASURE_LP_2_IPS_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ips_norm] THEN ASM_REWRITE_TAC[RE_CX; SQRT_0]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas on L2 of a measure space: the square of the norm, the      *)
(* product of two members is integrable, the Cauchy-Schwarz inequality for   *)
(* the complex bilinear pairing (from the real one of                        *)
(* FLT/measurel2operator.ml, after a rotation that makes the integral        *)
(* real), and the constant multiples of the indicator functions of the sets  *)
(* of finite measure, with their norms.                                      *)
(* ------------------------------------------------------------------------- *)

let MEASURE_LNORM_2_POW_2 = prove
 (`!(m:A measure_space) (f:A->real^N).
     f IN measure_lp m (&2)
     ==> measure_lnorm m (&2) f pow 2 =
         measure_real_integral m (\x. norm(f x) pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real^N`] MEASURE_LNORM_2_SQRT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SQRT_POW_2]);;

let MEASURE_LP_2_MUL_INTEGRABLE = prove
 (`!(m:A measure_space) (f:A->complex) (h:A->complex).
     f IN measure_lp m (&2) /\ h IN measure_lp m (&2)
     ==> measure_integrable m (\x. f x * h x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. cnj((f:A->complex) x)`;
                 `h:A->complex`] MEASURE_LP_2_CNJ_MUL_INTEGRAL) THEN
  ASM_SIMP_TAC[MEASURE_LP_2_CNJ; CNJ_CNJ]);;

let MEASURE_LP_2_CAUCHY_SCHWARZ = prove
 (`!(m:A measure_space) (f:A->complex) (h:A->complex).
     f IN measure_lp m (&2) /\ h IN measure_lp m (&2)
     ==> norm(measure_integral m (\x. f x * h x)) <=
         measure_lnorm m (&2) f * measure_lnorm m (&2) h`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `z = measure_integral m (\x:A. (f:A->complex) x * (h:A->complex) x)` THEN
  (* A rotation c that makes the integral real and positive *)
  SUBGOAL_THEN `?c:complex. norm c = &1 /\ c * z = Cx(norm z)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `z = Cx(&0)` THENL
     [EXISTS_TAC `Cx(&1)` THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_CX; COMPLEX_MUL_RZERO; REAL_ABS_NUM];
      EXISTS_TAC `cnj z / Cx(norm(z:complex))` THEN CONJ_TAC THENL
       [REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_CNJ; COMPLEX_NORM_CX;
                    REAL_ABS_NORM] THEN
        ASM_SIMP_TAC[REAL_DIV_REFL; COMPLEX_NORM_ZERO];
        REWRITE_TAC[complex_div;
          COMPLEX_RING `(a * b) * c:complex = (a * c) * b`] THEN
        REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_INV; GSYM CX_MUL;
                    CX_INJ] THEN
        ASM_SIMP_TAC[COMPLEX_NORM_ZERO; REAL_POW_2;
          REAL_FIELD `!x:real. ~(x = &0) ==> (x * x) * inv x = x`]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:A. (c:complex) * (h:A->complex) x) IN measure_lp m (&2) /\
    measure_lnorm m (&2) (\x:A. (c:complex) * (h:A->complex) x) =
    measure_lnorm m (&2) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_LP_2_COMPLEX_LMUL; REAL_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:A. cnj((f:A->complex) x)) IN measure_lp m (&2) /\
    measure_lnorm m (&2) (\x:A. cnj((f:A->complex) x)) =
    measure_lnorm m (&2) f`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MEASURE_LP_2_CNJ]; ALL_TAC] THEN
  (* The real Cauchy-Schwarz inequality for cnj o f and c * h *)
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. cnj((f:A->complex) x)`;
                 `\x:A. (c:complex) * (h:A->complex) x`]
    MEASURE_LP_2_CNJ_MUL_INTEGRAL) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. cnj((f:A->complex) x)`;
                 `\x:A. (c:complex) * (h:A->complex) x`]
    MEASURE_LP_2_DOT_INTEGRAL_ABS_LE) THEN
  ASM_REWRITE_TAC[CNJ_CNJ] THEN
  SUBGOAL_THEN
   `measure_integral m
      (\x:A. (f:A->complex) x * (c:complex) * (h:A->complex) x) =
    Cx(norm(z:complex))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(\x:A. (f:A->complex) x * (c:complex) * (h:A->complex) x) =
      (\x. c * (f x * h x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
      ASM_REWRITE_TAC[CBDHSK_MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]];
    ALL_TAC] THEN
  REWRITE_TAC[RE_CX] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC);;

let MEASURE_LP_2_INDICATOR = prove
 (`!(m:A measure_space) (s:A->bool) (c:complex).
        s IN measure_finite m
        ==> (\x. if x IN s then c else Cx(&0)) IN measure_lp m (&2) /\
            measure_lnorm m (&2) (\x. if x IN s then c else Cx(&0)) pow 2 =
            norm c pow 2 * measure_value m s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  (* the square of the norm is norm c pow 2 times the indicator of s *)
  SUBGOAL_THEN
   `(\x:A. norm(if x IN s then c else Cx(&0)) pow 2) =
    (\x. if x IN s then norm(c:complex) pow 2 else &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_0] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[MEASURE_LP_2_POW] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`; `(\x:A. c:complex)`]
        MEASURE_MEASURABLE_CASES_ZERO) THEN
      ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS; MEASURE_MEASURABLE_CONST;
                   COMPLEX_VEC_0];
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST]];
    DISCH_THEN(MP_TAC o MATCH_MP MEASURE_LNORM_2_SQRT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SQRT_POW_2] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* L2 of a product measure: the tensor product of two L2 functions (by       *)
(* Tonelli's theorem; this is where both factors have to be sigma-finite)    *)
(* and the swap of the two variables (no hypothesis on the measures).        *)
(* ------------------------------------------------------------------------- *)

let MEASURE_LP_2_PROD_TENSOR = prove
 (`!(m1:A measure_space) (m2:B measure_space) (u:A->complex) (v:B->complex).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     u IN measure_lp m1 (&2) /\ v IN measure_lp m2 (&2)
     ==> (\p. u(FST p) * v(SND p)) IN measure_lp (prod_measure m1 m2) (&2) /\
         measure_lnorm (prod_measure m1 m2) (&2) (\p. u(FST p) * v(SND p)) =
         measure_lnorm m1 (&2) u * measure_lnorm m2 (&2) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `u:A->complex`] MEASURE_LP_2_POW) THEN
  MP_TAC(ISPECL [`m2:B measure_space`; `v:B->complex`] MEASURE_LP_2_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `b = measure_real_integral m2 (\y:B. norm((v:B->complex) y) pow 2)` THEN
  ABBREV_TAC
   `a = measure_real_integral m1 (\x:A. norm((u:A->complex) x) pow 2)` THEN
  (* The rows of the square of the tensor product and their integrals *)
  SUBGOAL_THEN
   `!x:A. measure_real_integrable m2
            (\y:B. norm((u:A->complex) x * (v:B->complex) y) pow 2) /\
          measure_real_integral m2 (\y:B. norm(u x * v y) pow 2) =
          norm(u x) pow 2 * b`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN REWRITE_TAC[COMPLEX_NORM_MUL; REAL_POW_MUL] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integral m1 (\x:A. norm((u:A->complex) x) pow 2 * b) = a * b`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL];
    ALL_TAC] THEN
  (* Measurability on the product *)
  SUBGOAL_THEN
   `measure_measurable
      (prod_measure (m1:A measure_space) (m2:B measure_space))
      (\p. (u:A->complex)(FST p) * (v:B->complex)(SND p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDHSK_MEASURE_MEASURABLE_COMPLEX_MUL THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `u:A->complex`; `v:B->complex`]
      CBDHSK_MEASURE_MEASURABLE_PROD_FST_SND) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* Tonelli for the square of the norm *)
  SUBGOAL_THEN
   `measure_real_integrable
      (prod_measure (m1:A measure_space) (m2:B measure_space))
      (\p. norm((u:A->complex)(FST p) * (v:B->complex)(SND p)) pow 2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
       `\p:A#B. norm((u:A->complex)(FST p) * (v:B->complex)(SND p)) pow 2`]
      PROD_TONELLI) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
        `\p:A#B. (u:A->complex)(FST p) * (v:B->complex)(SND p)`]
        MEASURE_MEASURABLE_NORM_POW_2) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[FST; SND];
      ASM_REWRITE_TAC[FST; SND] THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL]];
    ALL_TAC] THEN
  (* The value of the integral, by Fubini *)
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
     `\p:A#B. norm((u:A->complex)(FST p) * (v:B->complex)(SND p)) pow 2`]
    PROD_FUBINI_POS) THEN
  ASM_REWRITE_TAC[FST; SND; REAL_LE_POW_2] THEN
  DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(\p. (u:A->complex)(FST p) * (v:B->complex)(SND p)) IN
    measure_lp (prod_measure (m1:A measure_space) (m2:B measure_space)) (&2)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[MEASURE_LP_2_POW]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MEASURE_LNORM_2_SQRT] THEN
  ASM_REWRITE_TAC[SQRT_MUL]);;

let MEASURE_LP_2_PROD_SWAP = prove
 (`!(m1:A measure_space) (m2:B measure_space) (k:A#B->complex).
     k IN measure_lp (prod_measure m1 m2) (&2)
     ==> (\p. k(SND p,FST p)) IN measure_lp (prod_measure m2 m1) (&2) /\
         measure_lnorm (prod_measure m2 m1) (&2) (\p. k(SND p,FST p)) =
         measure_lnorm (prod_measure m1 m2) (&2) k`,
  REPEAT GEN_TAC THEN
  (* The swapped product is the image of the product under the swap *)
  SUBGOAL_THEN
   `(measure_measurable (prod_measure (m2:B measure_space)
                                      (m1:A measure_space))
        (\x. (k:A#B->complex)(SND x,FST x)) <=>
     measure_measurable (prod_measure m1 m2) k) /\
    (measure_real_integrable (prod_measure m2 m1)
        (\x. norm(k(SND x,FST x)) rpow &2) <=>
     measure_real_integrable (prod_measure m1 m2)
        (\x. norm(k x) rpow &2)) /\
    measure_real_integral (prod_measure m2 m1)
        (\x. norm(k(SND x,FST x)) rpow &2) =
    measure_real_integral (prod_measure m1 m2) (\x. norm(k x) rpow &2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\z:A#B. SND z,FST z`;
        `measure_carrier (m2:B measure_space) CROSS
         measure_carrier (m1:A measure_space)`;
        `prod_measure (m1:A measure_space) (m2:B measure_space)`;
        `\x:B#A. (k:A#B->complex)(SND x,FST x)`]
       MEASURE_MEASURABLE_PUSHFORWARD) THEN
      REWRITE_TAC[PROD_MEASURE_SWAP; PROD_MEASURE_CARRIER] THEN
      ANTS_TAC THENL [SIMP_TAC[FORALL_PAIR_THM; IN_CROSS]; ALL_TAC] THEN
      SIMP_TAC[o_DEF; FST; SND; PAIR; ETA_AX];
      MP_TAC(ISPECL
       [`\z:A#B. SND z,FST z`;
        `measure_carrier (m2:B measure_space) CROSS
         measure_carrier (m1:A measure_space)`;
        `prod_measure (m1:A measure_space) (m2:B measure_space)`;
        `\x:B#A. norm((k:A#B->complex)(SND x,FST x)) rpow &2`]
       MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
      REWRITE_TAC[PROD_MEASURE_SWAP; PROD_MEASURE_CARRIER] THEN
      ANTS_TAC THENL [SIMP_TAC[FORALL_PAIR_THM; IN_CROSS]; ALL_TAC] THEN
      SIMP_TAC[o_DEF; FST; SND; PAIR; ETA_AX]];
    REWRITE_TAC[measure_lp; measure_lnorm; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The rows of a kernel in L2 of a product measure. Almost every row is in   *)
(* L2 of the second factor, and the squares of the norms of the rows         *)
(* integrate to the square of the norm of the kernel. No sigma-finiteness    *)
(* is needed. Fubini's theorem gives the integrability; the measurability    *)
(* of almost every row is obtained from Fubini's theorem for the squares of  *)
(* the positive and negative parts of the real and imaginary part. The same  *)
(* for the columns, by the swap.                                             *)
(* ------------------------------------------------------------------------- *)

let MEASURE_LP_2_PROD_ROWS = prove
 (`!(m1:A measure_space) (m2:B measure_space) (k:A#B->complex).
     k IN measure_lp (prod_measure m1 m2) (&2)
     ==> measure_ae m1 (\x. (\y. k(x,y)) IN measure_lp m2 (&2)) /\
         measure_real_integrable m1
           (\x. measure_lnorm m2 (&2) (\y. k(x,y)) pow 2) /\
         measure_real_integral m1
           (\x. measure_lnorm m2 (&2) (\y. k(x,y)) pow 2) =
         measure_lnorm (prod_measure m1 m2) (&2) k pow 2`,
  (* A positive function whose square is integrable on the product *)
  let lemma1 = prove
   (`!(m1:A measure_space) (m2:B measure_space) (r:A#B->real).
       (!z. &0 <= r z) /\
       measure_real_integrable (prod_measure m1 m2) (\z. r z pow 2)
       ==> measure_ae m1 (\x. measure_measurable m2 (lift o (\y. r(x,y))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `\z:A#B. (r:A#B->real) z pow 2`] PROD_FUBINI_POS) THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] MEASURE_AE_MONO) THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(ASSUME_TAC o
      MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN
    MP_TAC(ISPECL [`m2:B measure_space`;
                   `lift o (\y:B. (r:A#B->real)(x,y) pow 2)`;
                   `lift o sqrt o drop`]
      MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `t:real^1` THEN
      MP_TAC(SPEC `drop(t:real^1)` REAL_CONTINUOUS_AT_SQRT) THEN
      REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS_ATREAL; LIFT_DROP];
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP] THEN
      ASM_SIMP_TAC[POW_2_SQRT]]) in
  (* A real function whose square is dominated by an integrable function *)
  let lemma2 = prove
   (`!(m1:A measure_space) (m2:B measure_space) (r:A#B->real) (h:A#B->real).
       measure_measurable (prod_measure m1 m2) (lift o r) /\
       measure_real_integrable (prod_measure m1 m2) h /\
       (!z. r z pow 2 <= h z)
       ==> measure_ae m1 (\x. measure_measurable m2 (lift o (\y. r(x,y))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!q:A#B->real.
          (!z. &0 <= q z) /\ (!z. abs(q z) <= abs((r:A#B->real) z)) /\
          measure_measurable
            (prod_measure (m1:A measure_space) (m2:B measure_space))
            (lift o q)
          ==> measure_ae m1
                (\x. measure_measurable m2 (lift o (\y. q(x,y))))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
        `\z:A#B. (q:A#B->real) z pow 2`; `h:A#B->real`]
        MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_REWRITE_TAC[REAL_LE_POW_2] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
          `lift o (q:A#B->real)`] MEASURE_MEASURABLE_NORM_POW_2) THEN
        ASM_REWRITE_TAC[o_THM; NORM_LIFT; REAL_POW2_ABS];
        X_GEN_TAC `z:A#B` THEN DISCH_TAC THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(r:A#B->real) z pow 2` THEN
        ASM_REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_ae m1
        (\x:A. measure_measurable m2
                 (lift o (\y:B. max ((r:A#B->real)(x,y)) (&0)))) /\
      measure_ae m1
        (\x:A. measure_measurable m2
                 (lift o (\y:B. max (--((r:A#B->real)(x,y))) (&0))))`
    MP_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `\z:A#B. max ((r:A#B->real) z) (&0)`) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THENL
         [GEN_TAC THEN REAL_ARITH_TAC;
          GEN_TAC THEN REAL_ARITH_TAC;
          MP_TAC(ISPECL
           [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
            `r:A#B->real`; `\z:A#B. (&0:real)`]
            MEASURE_MEASURABLE_REAL_MAX) THEN
          ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL_CONST]];
        FIRST_X_ASSUM(MP_TAC o SPEC
         `\z:A#B. max (--((r:A#B->real) z)) (&0)`) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THENL
         [GEN_TAC THEN REAL_ARITH_TAC;
          GEN_TAC THEN REAL_ARITH_TAC;
          MP_TAC(ISPECL
           [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
            `\z:A#B. --((r:A#B->real) z)`; `\z:A#B. (&0:real)`]
            MEASURE_MEASURABLE_REAL_MAX) THEN
          ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CONST;
                       MEASURE_MEASURABLE_REAL_NEG]]];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM MEASURE_AE_AND] THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] MEASURE_AE_MONO) THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m2:B measure_space`;
                   `\y:B. max ((r:A#B->real)(x,y)) (&0)`;
                   `\y:B. max (--((r:A#B->real)(x,y))) (&0)`]
      MEASURE_MEASURABLE_REAL_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC) in
  (* Almost every row of an L2 kernel is measurable *)
  let lemma3 = prove
   (`!(m1:A measure_space) (m2:B measure_space) (k:A#B->complex).
       k IN measure_lp (prod_measure m1 m2) (&2)
       ==> measure_ae m1 (\x. measure_measurable m2 (\y. k(x,y)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[MEASURE_LP_2_POW] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [MEASURE_MEASURABLE_COMPLEX_COMPONENTS]) THEN
    SUBGOAL_THEN
     `measure_ae m1
        (\x:A. measure_measurable m2
                 (lift o (\y:B. Re((k:A#B->complex)(x,y))))) /\
      measure_ae m1
        (\x:A. measure_measurable m2
                 (lift o (\y:B. Im((k:A#B->complex)(x,y)))))`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                       `\z:A#B. Re((k:A#B->complex) z)`;
                       `\z:A#B. norm((k:A#B->complex) z) pow 2`] lemma2);
        MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                       `\z:A#B. Im((k:A#B->complex) z)`;
                       `\z:A#B. norm((k:A#B->complex) z) pow 2`] lemma2)] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS; REAL_ABS_NORM;
                  COMPLEX_NORM_GE_RE_IM];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM MEASURE_AE_AND] THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] MEASURE_AE_MONO) THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[MEASURE_MEASURABLE_COMPLEX_COMPONENTS] THEN
    ASM_REWRITE_TAC[]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP lemma3) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MEASURE_LP_2_POW]) THEN
  (* Fubini for the square of the norm *)
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `\z:A#B. norm((k:A#B->complex) z) pow 2`]
    PROD_FUBINI_POS) THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_ae m1 (\x:A. (\y:B. (k:A#B->complex)(x,y)) IN measure_lp m2 (&2))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MEASURE_LP_2_POW] THEN ASM_REWRITE_TAC[MEASURE_AE_AND];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* In a row that is in L2 the inner integral is the square of the norm *)
  MP_TAC(ISPECL
   [`m1:A measure_space`;
    `\x:A. measure_real_integral m2 (\y:B. norm((k:A#B->complex)(x,y)) pow 2)`;
    `\x:A. measure_lnorm m2 (&2) (\y:B. (k:A#B->complex)(x,y)) pow 2`]
    MEASURE_REAL_INTEGRAL_AE_EQ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC
     `measure_ae m1
        (\x:A. (\y:B. (k:A#B->complex)(x,y)) IN measure_lp m2 (&2))` THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] MEASURE_AE_MONO) THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `\y:B. (k:A#B->complex)(x,y)`]
      MEASURE_LNORM_2_POW_2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MEASURE_LNORM_2_POW_2 THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integral operator with a kernel in L2 of the product maps L2 of the   *)
(* second factor into L2 of the first and is bounded by the norm of the      *)
(* kernel. Measurability: for a set e of finite measure the function         *)
(* k(x,y) * u y, cut off to x in e, is integrable on the product, so by      *)
(* Fubini's theorem the operator cut off outside e is integrable, hence      *)
(* measurable; the sets of finite measure exhaust the carrier. The bound:    *)
(* the Cauchy-Schwarz inequality in every row that is in L2, and the         *)
(* theorem on the rows.                                                      *)
(* ------------------------------------------------------------------------- *)

(* A point of the union of an increasing sequence of sets lies in all its    *)
(* members from some index on.                                               *)

let CBDHSK_INCREASING_UNIONS_EVENTUALLY = prove
 (`!(e:num->A->bool) x.
     (!n. e n SUBSET e(SUC n)) /\ x IN UNIONS {e n | n IN (:num)}
     ==> ?N. !n. N <= n ==> x IN e n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC; IN_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `N:num`)) THEN
  EXISTS_TAC `N:num` THEN
  SUBGOAL_THEN `!i j. i <= j ==> (e:num->A->bool) i SUBSET e j`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    SET_TAC[];
    ASM SET_TAC[]]);;

let INTEGRAL_OPERATOR_MEASURABLE = prove
 (`!(m1:A measure_space) (m2:B measure_space) (k:A#B->complex) (u:B->complex).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     k IN measure_lp (prod_measure m1 m2) (&2) /\ u IN measure_lp m2 (&2)
     ==> measure_measurable m1 (integral_operator m2 k u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `m1:A measure_space` SIGMA_FINITE_MEASURE_INCREASING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_POINTWISE_LIMIT THEN
  EXISTS_TAC
   `\(n:num) (x:A).
       if x IN (e:num->A->bool) n
       then integral_operator m2 (k:A#B->complex) (u:B->complex) x
       else Cx(&0)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* The operator cut off outside e n is measurable, by Fubini *)
    X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `(\p:A#B. (if FST p IN (e:num->A->bool) n then Cx(&1) else Cx(&0)) *
               (u:B->complex)(SND p)) IN
      measure_lp (prod_measure (m1:A measure_space) (m2:B measure_space)) (&2)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`m1:A measure_space`; `m2:B measure_space`;
        `\x:A. if x IN (e:num->A->bool) n then Cx(&1) else Cx(&0)`;
        `u:B->complex`] MEASURE_LP_2_PROD_TENSOR) THEN
      ASM_SIMP_TAC[MEASURE_LP_2_INDICATOR];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
      `k:A#B->complex`;
      `\p:A#B. (if FST p IN (e:num->A->bool) n then Cx(&1) else Cx(&0)) *
               (u:B->complex)(SND p)`]
      MEASURE_LP_2_MUL_INTEGRABLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP PROD_FUBINI_VECTOR) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o MATCH_MP CBDHSK_MEASURE_INTEGRABLE_IMP_MEASURABLE) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; integral_operator; FST; SND] THEN
    X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    (* At every point the cut-off operators are eventually the operator *)
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC LIM_EVENTUALLY THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    MP_TAC(ISPECL [`e:num->A->bool`; `x:A`]
      CBDHSK_INCREASING_UNIONS_EVENTUALLY) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC MONO_IMP THEN SIMP_TAC[]]);;

let INTEGRAL_OPERATOR_LP_2 = prove
 (`!(m1:A measure_space) (m2:B measure_space) (k:A#B->complex) (u:B->complex).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     k IN measure_lp (prod_measure m1 m2) (&2) /\ u IN measure_lp m2 (&2)
     ==> integral_operator m2 k u IN measure_lp m1 (&2) /\
         measure_lnorm m1 (&2) (integral_operator m2 k u) <=
         measure_lnorm (prod_measure m1 m2) (&2) k * measure_lnorm m2 (&2) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `k:A#B->complex`; `u:B->complex`]
    INTEGRAL_OPERATOR_MEASURABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `k:A#B->complex`] MEASURE_LP_2_PROD_ROWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The square of the operator is dominated almost everywhere *)
  MP_TAC(ISPECL
   [`m1:A measure_space`;
    `\x:A. norm(integral_operator m2 (k:A#B->complex) (u:B->complex) x)
           pow 2`;
    `\x:A. measure_lnorm m2 (&2) (u:B->complex) pow 2 *
           measure_lnorm m2 (&2) (\y:B. (k:A#B->complex)(x,y)) pow 2`]
    MEASURE_REAL_INTEGRABLE_POS_MONO_AE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`m1:A measure_space`;
        `integral_operator m2 (k:A#B->complex) (u:B->complex)`]
        MEASURE_MEASURABLE_NORM_POW_2) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL];
      UNDISCH_TAC
       `measure_ae m1
          (\x:A. (\y:B. (k:A#B->complex)(x,y)) IN measure_lp m2 (&2))` THEN
      MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] MEASURE_AE_MONO) THEN
      X_GEN_TAC `x:A` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[REAL_LE_POW_2; GSYM REAL_POW_MUL] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN
      REWRITE_TAC[NORM_POS_LE; integral_operator] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MP_TAC(ISPECL [`m2:B measure_space`; `\y:B. (k:A#B->complex)(x,y)`;
                     `u:B->complex`] MEASURE_LP_2_CAUCHY_SCHWARZ) THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `integral_operator m2 (k:A#B->complex) (u:B->complex) IN
    measure_lp (m1:A measure_space) (&2)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[MEASURE_LP_2_POW]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* The bound for the norm, from the bound for its square *)
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[MEASURE_LNORM_2_POS_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `measure_real_integral m1
     (\x:A. measure_lnorm m2 (&2) (u:B->complex) pow 2 *
            measure_lnorm m2 (&2) (\y:B. (k:A#B->complex)(x,y)) pow 2)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`m1:A measure_space`;
      `integral_operator m2 (k:A#B->complex) (u:B->complex)`]
      MEASURE_LNORM_2_POW_2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN
    REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Linearity. An integral operator all of whose rows are in L2 is linear on  *)
(* L2 as a map of functions. (Without the hypothesis on the rows additivity  *)
(* can fail at a point whose row is not in L2, where an integral that does   *)
(* not exist is 0 by convention.)                                            *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_OPERATOR_LINEAR = prove
 (`!(m:B measure_space) (k:A#B->complex).
     (!x. (\y. k(x,y)) IN measure_lp m (&2))
     ==> (!u v. u IN measure_lp m (&2) /\ v IN measure_lp m (&2)
                ==> integral_operator m k (\y. u y + v y) =
                    (\x. integral_operator m k u x +
                         integral_operator m k v x)) /\
         (!c u. u IN measure_lp m (&2)
                ==> integral_operator m k (\y. c * u y) =
                    (\x. c * integral_operator m k u x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[integral_operator; FUN_EQ_THM] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:B->complex`; `v:B->complex`] THEN STRIP_TAC THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN
    MP_TAC(ISPECL [`m:B measure_space`;
                   `\y:B. (k:A#B->complex)(x,y) * (u:B->complex) y`;
                   `\y:B. (k:A#B->complex)(x,y) * (v:B->complex) y`]
      MEASURE_INTEGRAL_ADD) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`m:B measure_space`; `\y:B. (k:A#B->complex)(x,y)`;
                       `u:B->complex`] MEASURE_LP_2_MUL_INTEGRABLE);
        MP_TAC(ISPECL [`m:B measure_space`; `\y:B. (k:A#B->complex)(x,y)`;
                       `v:B->complex`] MEASURE_LP_2_MUL_INTEGRABLE)] THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`c:complex`; `u:B->complex`] THEN DISCH_TAC THEN
    X_GEN_TAC `x:A` THEN
    SUBGOAL_THEN
     `(\y:B. (k:A#B->complex)(x,y) * (c:complex) * (u:B->complex) y) =
      (\y. c * (k(x,y) * u y))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[CBDHSK_MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]]]);;

let INTEGRAL_OPERATOR_IPS_LINEAR = prove
 (`!(m:A measure_space) (k:A#A->complex).
     sigma_finite_measure m /\ k IN measure_lp (prod_measure m m) (&2) /\
     (!x. (\y. k(x,y)) IN measure_lp m (&2))
     ==> ips_linear (measure_lp m (&2)) (integral_operator m k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ips_linear] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `k:A#A->complex`]
    INTEGRAL_OPERATOR_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `u:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`;
                 `k:A#A->complex`; `u:A->complex`]
    INTEGRAL_OPERATOR_LP_2) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The adjoint of an integral operator is the integral operator of the       *)
(* conjugate transposed kernel, which is in L2 of the swapped product with   *)
(* the same norm (Fubini's theorem for cnj(v x) * k(x,y) * u y, a product    *)
(* of two members of L2 of the product measure).                             *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_OPERATOR_ADJOINT = prove
 (`!(m1:A measure_space) (m2:B measure_space) (k:A#B->complex)
    (u:B->complex) (v:A->complex).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     k IN measure_lp (prod_measure m1 m2) (&2) /\
     u IN measure_lp m2 (&2) /\ v IN measure_lp m1 (&2)
     ==> measure_integral m1 (\x. cnj(v x) * integral_operator m2 k u x) =
         measure_integral m2
           (\y. cnj(integral_operator m1 (\p. cnj(k(SND p,FST p))) v y) *
                u y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[integral_operator; FST; SND] THEN
  (* cnj(v x) * k(x,y) * u y is integrable on the product *)
  SUBGOAL_THEN
   `measure_integrable
      (prod_measure (m1:A measure_space) (m2:B measure_space))
      (\p. cnj((v:A->complex)(FST p)) *
           ((k:A#B->complex) p * (u:B->complex)(SND p)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `v:A->complex`; `\y:B. cnj((u:B->complex) y)`]
      MEASURE_LP_2_PROD_TENSOR) THEN
    ASM_SIMP_TAC[MEASURE_LP_2_CNJ] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
      `\p:A#B. (v:A->complex)(FST p) * cnj((u:B->complex)(SND p))`;
      `k:A#B->complex`] MEASURE_LP_2_CNJ_MUL_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; CNJ_MUL; CNJ_CNJ] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  (* Its two iterated integrals agree; they are the two sides *)
  FIRST_ASSUM(MP_TAC o MATCH_MP PROD_FUBINI_VECTOR) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PROD_FUBINI_VECTOR_SWAP) THEN
  REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THENL
   [REWRITE_TAC[CBDHSK_MEASURE_INTEGRAL_COMPLEX_LMUL_GEN];
    X_GEN_TAC `y:B` THEN
    REWRITE_TAC[GSYM MEASURE_INTEGRAL_CNJ; CNJ_MUL; CNJ_CNJ] THEN
    GEN_REWRITE_TAC RAND_CONV [COMPLEX_MUL_SYM] THEN
    REWRITE_TAC[GSYM CBDHSK_MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Bessel's inequality in L2 for a finite orthonormal family b, in the       *)
(* bilinear form w x * e x in which the rows of a kernel meet the members    *)
(* of the family. It is MEASURE_BESSEL_INEQUALITY of FLT/measurelp2.ml       *)
(* (for families indexed by 1..n and the pairing w x * cnj(e x)) applied to  *)
(* an enumeration of the conjugates of the members of b.                     *)
(* ------------------------------------------------------------------------- *)

let MEASURE_LP_2_BESSEL_INEQUALITY = prove
 (`!(m:A measure_space) (b:(A->complex)->bool) (w:A->complex).
     b SUBSET measure_lp m (&2) /\ FINITE b /\
     ips_orthonormal (\u v. measure_integral m (\x. cnj(u x) * v x)) b /\
     w IN measure_lp m (&2)
     ==> sum b (\e. norm(measure_integral m (\x. w x * e x)) pow 2) <=
         measure_lnorm m (&2) w pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* An enumeration f 1, ..., f n of b without repetitions *)
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FINITE_INDEX_NUMSEG]) THEN
  ABBREV_TAC `n = CARD(b:(A->complex)->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->A->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= n ==> (f:num->A->complex) i IN measure_lp m (&2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE (f:num->A->complex) (1..n) SUBSET measure_lp m (&2)` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_LNORM_2_POW_2] THEN
  MP_TAC(ISPECL
   [`f:num->A->complex`;
    `\e:A->complex.
        norm(measure_integral m (\x:A. (w:A->complex) x * e x)) pow 2`;
    `1..n`] SUM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
  (* Bessel's inequality for the conjugates of the f i *)
  MP_TAC(ISPECL [`m:A measure_space`; `n:num`;
                 `\(i:num) (x:A). cnj((f:num->A->complex) i x)`;
                 `w:A->complex`] MEASURE_BESSEL_INEQUALITY) THEN
  REWRITE_TAC[CNJ_CNJ] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(f:num->A->complex) i`;
                   `(f:num->A->complex) j`] MEASURE_LP_2_CNJ_MUL_INTEGRAL) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      SPECL [`(f:num->A->complex) i`; `(f:num->A->complex) j`] o
      GEN_REWRITE_RULE I [ips_orthonormal]) THEN
    REWRITE_TAC[IN_IMAGE; IN_NUMSEG] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [EXISTS_TAC `i:num`; EXISTS_TAC `j:num`] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_NUMSEG];
      SIMP_TAC[]];
    UNDISCH_TAC `(w:A->complex) IN measure_lp m (&2)` THEN
    REWRITE_TAC[MEASURE_LP_2_POW] THEN SIMP_TAC[];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `w:A->complex`;
                   `(f:num->A->complex) j`] MEASURE_LP_2_MUL_INTEGRABLE) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Bessel bound. For an orthonormal family b in L2 of the second factor  *)
(* the squares of the norms of the images of its members under the integral  *)
(* operator are summable, with sum at most the square of the norm of the     *)
(* kernel: in almost every row this is Bessel's inequality for the row and   *)
(* a finite subfamily; integrate over the rows.                              *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_OPERATOR_BESSEL_FINITE = prove
 (`!(m1:A measure_space) (m2:B measure_space) (k:A#B->complex)
    (b:(B->complex)->bool).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     k IN measure_lp (prod_measure m1 m2) (&2) /\
     b SUBSET measure_lp m2 (&2) /\ FINITE b /\
     ips_orthonormal (\u v. measure_integral m2 (\x. cnj(u x) * v x)) b
     ==> sum b (\e. measure_lnorm m1 (&2) (integral_operator m2 k e) pow 2)
         <= measure_lnorm (prod_measure m1 m2) (&2) k pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e:B->complex.
        e IN b
        ==> integral_operator m2 (k:A#B->complex) e IN
            measure_lp (m1:A measure_space) (&2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `k:A#B->complex`; `e:B->complex`]
      INTEGRAL_OPERATOR_LP_2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET]; SIMP_TAC[]];
    ALL_TAC] THEN
  (* The sum of the squares of the norms as one integral *)
  SUBGOAL_THEN
   `sum b (\e:B->complex.
             measure_lnorm m1 (&2)
               (integral_operator m2 (k:A#B->complex) e) pow 2) =
    measure_real_integral m1
     (\x:A. sum b (\e:B->complex. norm(integral_operator m2 k e x) pow 2)) /\
    measure_real_integrable m1
     (\x:A. sum b (\e:B->complex. norm(integral_operator m2 k e x) pow 2))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`m1:A measure_space`;
      `\(e:B->complex) (x:A).
          norm(integral_operator m2 (k:A#B->complex) e x) pow 2`;
      `b:(B->complex)->bool`] MEASURE_REAL_INTEGRAL_SUM) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:B->complex`) THEN
      ASM_REWRITE_TAC[MEASURE_LP_2_POW] THEN SIMP_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_LNORM_2_POW_2 THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `k:A#B->complex`] MEASURE_LP_2_PROD_ROWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
  (* Bessel's inequality in a row that is in L2 *)
  UNDISCH_TAC
   `measure_ae m1
      (\x:A. (\y:B. (k:A#B->complex)(x,y)) IN measure_lp m2 (&2))` THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] MEASURE_AE_MONO) THEN
  X_GEN_TAC `x:A` THEN REWRITE_TAC[integral_operator] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m2:B measure_space`; `b:(B->complex)->bool`;
                 `\y:B. (k:A#B->complex)(x,y)`]
    MEASURE_LP_2_BESSEL_INEQUALITY) THEN
  ASM_REWRITE_TAC[]);;

let INTEGRAL_OPERATOR_BESSEL = prove
 (`!(m1:A measure_space) (m2:B measure_space) (k:A#B->complex)
    (b:(B->complex)->bool).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     k IN measure_lp (prod_measure m1 m2) (&2) /\
     b SUBSET measure_lp m2 (&2) /\
     ips_orthonormal (\u v. measure_integral m2 (\x. cnj(u x) * v x)) b
     ==> family_summable b
           (\e. lift(measure_lnorm m1 (&2) (integral_operator m2 k e)
                     pow 2)) /\
         drop(family_sum b
           (\e. lift(measure_lnorm m1 (&2) (integral_operator m2 k e)
                     pow 2)))
         <= measure_lnorm (prod_measure m1 m2) (&2) k pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* The bound for the finite subfamilies *)
  SUBGOAL_THEN
   `!t:(B->complex)->bool.
        FINITE t /\ t SUBSET b
        ==> drop(vsum t
              (\e. lift(measure_lnorm m1 (&2)
                         (integral_operator m2 (k:A#B->complex) e) pow 2)))
            <= measure_lnorm
                 (prod_measure (m1:A measure_space) (m2:B measure_space))
                 (&2) k pow 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:(B->complex)->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[DROP_VSUM; o_DEF; LIFT_DROP] THEN
    MATCH_MP_TAC INTEGRAL_OPERATOR_BESSEL_FINITE THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SUBSET_TRANS]; ALL_TAC] THEN
    UNDISCH_TAC
     `ips_orthonormal
        (\(u:B->complex) (v:B->complex).
            measure_integral (m2:B measure_space) (\x. cnj(u x) * v x))
        b` THEN
    REWRITE_TAC[ips_orthonormal] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:B->complex` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e':B->complex` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `family_summable b
     (\e:B->complex.
        lift(measure_lnorm (m1:A measure_space) (&2)
              (integral_operator (m2:B measure_space) (k:A#B->complex) e)
             pow 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`b:(B->complex)->bool`;
      `\e:B->complex.
        lift(measure_lnorm (m1:A measure_space) (&2)
              (integral_operator (m2:B measure_space) (k:A#B->complex) e)
             pow 2)`] FAMILY_SUMMABLE_POS) THEN
    REWRITE_TAC[LIFT_DROP; REAL_LE_POW_2] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC
     `measure_lnorm
        (prod_measure (m1:A measure_space) (m2:B measure_space))
        (&2) (k:A#B->complex) pow 2` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* The sum is the supremum of the sums over the finite subfamilies *)
  MP_TAC(ISPECL
   [`b:(B->complex)->bool`;
    `\e:B->complex.
      lift(measure_lnorm (m1:A measure_space) (&2)
            (integral_operator (m2:B measure_space) (k:A#B->complex) e)
           pow 2)`] FAMILY_SUM_POS_SUP) THEN
  ASM_REWRITE_TAC[LIFT_DROP; REAL_LE_POW_2] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC REAL_SUP_LE THEN CONJ_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(?t:A. P t) ==> ~({(f:A->B) t | P t} = {})`) THEN
    EXISTS_TAC `{}:(B->complex)->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET];
    REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The composite of two integral operators is, almost everywhere, the        *)
(* integral operator of the composed kernel (Fubini's theorem on the second  *)
(* and third factor, in every row of the first kernel that is in L2).        *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_hs_kernel_saved_interface;;
type_invention_error := cbd_hs_kernel_saved_tie;;
