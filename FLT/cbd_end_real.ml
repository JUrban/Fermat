(* ========================================================================= *)
(* Langlands-Tunnell at 3: the members of a class space at a real place, and *)
(* the twist by the character of conductor 3.                                *)
(*                                                                           *)
(*   END_REAL      the members of the class space of a                       *)
(*                 table of weight wt in the family cbd_ktypes and with      *)
(*                 Casimir eigenvalue lam (cbd_table_casimir) have the       *)
(*                 weight wt at every real place w, are smooth there, and    *)
(*                 are eigenfunctions of the Casimir operator at w with      *)
(*                 eigenvalue lam.                                           *)
(*   END_TWIST3    a cuspidal table over the rationals                       *)
(*                 has a twist by the character of conductor 3: a cuspidal   *)
(*                 table of the same K-type and Casimir eigenvalue whose     *)
(*                 eigenvalues at the primes p other than 3 are              *)
(*                 chi_neg_three p * a(p) and b(p).                          *)
(*   CBD_CLASS_SPACE_ARCH_CONV_CASIMIR   for a member f of a class space and *)
(*                 an element fa of the archimedean algebra the function     *)
(*                 cbd_arch_conv k fa f is smooth at a real place w, and its *)
(*                 Casimir operator is the convolution with the left Casimir *)
(*                 of fa, cut off outside GL2 of the infinite adeles.        *)
(*   CBD_ARCH_CONV_VSUM   the convolution with a finite sum of archimedean   *)
(*                 test factors is the sum of the convolutions.              *)
(*                                                                           *)
(* and, in the vocabulary of the tree alone:                                 *)
(*                                                                           *)
(*   ARCH_SMOOTH_AT_CMUL, ARCH_SMOOTH_AT_VSUM   scalar multiples and finite  *)
(*                 combinations of functions on GL2 of the adeles that are   *)
(*                 smooth at an infinite place are smooth there.             *)
(*   ARCH_CASIMIR_REAL_CMUL   the Casimir operator of a scalar multiple (no  *)
(*                 smoothness is needed: the derivatives along curves are    *)
(*                 "the derivative if it exists, else 0").                   *)
(*   ARCH_CASIMIR_REAL_VSUM   the Casimir operator of a finite combination   *)
(*                 of smooth functions, at the points of GL2 of the adeles.  *)
(*   ARCH_DERIV_AT_UNFOLD, ARCH_DERIV_AT_VSUM,                               *)
(*   ARCH_SMOOTH_AT_DIFFERENTIABLE_CURVE   the derivative along a curve at   *)
(*                 the place: unfolded, of a finite combination, and the     *)
(*                 differentiability of a smooth function along a curve.     *)
(*   SMOOTH_ON_COMPLEX_LMUL, SMOOTH_ON_VSUM_NUMSEG_LT,                       *)
(*   VECTOR_DERIVATIVE_OR_ZERO_COMPLEX_LMUL, VECTOR_DERIVATIVE_OR_ZERO_VSUM, *)
(*   VECTOR_DERIVATIVE_OR_ZERO_CONST_OFF_POINT, RING_SUM_1_2_GEN   analysis  *)
(*                 and algebra.                                              *)
(*                                                                           *)
(* Method. END_REAL: the weight is the second clause of the class space. A   *)
(* nonzero member f has an element fa0 of the algebra with ch fa0 not 0      *)
(* (GPS_UNIT), so f is inv(ch fa0) times cbd_arch_conv k fa0 f; that         *)
(* function is smooth and its Casimir operator is the convolution with the   *)
(* cut-off left Casimir of fa0 (CBD_CLASS_SPACE_ARCH_CONV_CASIMIR), which is *)
(* in the algebra (ANN_ARCH_CASIMIR_CUTOFF) and acts by lam * ch fa0         *)
(* (cbd_table_casimir). CBD_CLASS_SPACE_ARCH_CONV_CASIMIR: an element of the *)
(* algebra is a test factor (STF_ARCH_ALGEBRA_TEST_FACTOR), so               *)
(* L3_CASIMIR_LEFT applies to it; its hypotheses on f are clauses of         *)
(* isotypic_cusp_form_at; the Haar measure of GL2 of the infinite adeles     *)
(* does not see the factor outside that group (CRK_ARCH_CONV_EQ_ON).         *)
(* END_TWIST3: D12_TWIST at n = 1 and the character of FLT/cbd_chi3.ml.      *)
(* ARCH_CASIMIR_REAL_VSUM: in the coordinates of a real matrix the Casimir   *)
(* operator of a smooth function is a second order differential operator,    *)
(* which is linear; this uses that the inclusion at the place is             *)
(* multiplicative on real matrices. The statement has no hypothesis on the   *)
(* place, and for a w that is no infinite place the inclusion can fail to be *)
(* multiplicative: then the Casimir operator of every function is 0 (the     *)
(* comment before CBD_END_PROD_RING_OPS).                                    *)
(*                                                                           *)
(* Loading. Needs FLT/cbd_defs.ml (the definitions),                         *)
(* FLT/cbd_real_casimir.ml (general lemmas on the convolution and on         *)
(* derivatives along curves), FLT/cbd_stf_testfn.ml and                      *)
(* FLT/cbd_chi3.ml. The file uses GPS_UNIT (FLT/cbd_gps_unit.ml);            *)
(* L3_CASIMIR_LEFT (FLT/cbd_real_casimir.ml); ANN_ARCH_CASIMIR_CUTOFF        *)
(* (FLT/cbd_ann_cutoff.ml); D12_TWIST (FLT/cbd_twist.ml).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 43 theorems of this file are kept.  *)

let cbd_end_real_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_casimir.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/cbd_chi3.ml";;
(* GPS_UNIT.                                                                 *)
type_invention_error := false;;
needs "FLT/cbd_gps_unit.ml";;
(* ANN_ARCH_CASIMIR_CUTOFF.                                                  *)
type_invention_error := false;;
needs "FLT/cbd_ann_cutoff.ml";;
(* D12_TWIST.                                                                *)
type_invention_error := false;;
needs "FLT/cbd_twist.ml";;
type_invention_error := true;;

let cbd_end_real_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;


(* ========================================================================= *)
(* Smooth functions on open sets.                                            *)
(* A complex multiple and a finite sum over {j | j < m} of functions that    *)
(* are smooth on an open set are smooth there. (FLT/archcasimir.ml has       *)
(* the first on the whole space, SMOOTH_ON_COMPLEX_LMUL_UNIV;                *)
(* FLT/archdatumcderiv.ml has real multiples and sums over 1..n,             *)
(* SMOOTH_ON_CMUL and SMOOTH_ON_VSUM_NUMSEG.)                                *)
(* ========================================================================= *)

let SMOOTH_ON_COMPLEX_LMUL = prove
 (`!(s:real^M->bool) (f:real^M->complex) (c:complex).
     open s /\ smooth_on s f ==> smooth_on s (\x. c * f x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!(h:real^M->complex) (x:real^M).
      h differentiable (at x)
      ==> ((\y. c * h y) has_derivative
           (\v. c * frechet_derivative h (at x) v)) (at x)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[FRECHET_DERIVATIVE_WORKS] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real^M->complex`; `\z:complex. c * z`;
                   `frechet_derivative (h:real^M->complex) (at x)`;
                   `\z:complex. c * z`; `x:real^M`] DIFF_CHAIN_AT) THEN
    ASM_REWRITE_TAC[HAS_DERIVATIVE_COMPLEX_CMUL; o_DEF];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY_OPEN THEN
  EXISTS_TAC `\gf:real^M->complex. ?h. smooth_on (s:real^M->bool) h /\
                                      gf = (\x. (c:complex) * h x)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `f:real^M->complex` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `h:real^M->complex` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT] THEN
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN REWRITE_TAC[differentiable] THEN
    EXISTS_TAC
     `\v:real^M. (c:complex) *
                 frechet_derivative (h:real^M->complex) (at x) v` THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `h:real^M->complex`
      STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `\x:real^M. (c:complex) * higher_partial [i] (h:real^M->complex) x`
    THEN CONJ_TAC THENL
     [EXISTS_TAC `higher_partial [i] (h:real^M->complex)` THEN
      ASM_SIMP_TAC[SMOOTH_ON_HIGHER_PARTIAL; ALL];
      ALL_TAC] THEN
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[higher_partial] THEN
    SUBGOAL_THEN
     `frechet_derivative (\x. (c:complex) * (h:real^M->complex) x) (at x) =
      (\v. c * frechet_derivative h (at x) v)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* The guarded derivative "the vector derivative at a point if it exists,    *)
(* else 0" of a complex multiple, of a finite combination of differentiable  *)
(* functions, and of a function that is constant off the point. The first    *)
(* holds without any differentiability.                                      *)
(* ========================================================================= *)

let VECTOR_DERIVATIVE_OR_ZERO_COMPLEX_LMUL = prove
 (`!(p:real^1->complex) c a.
     (if (\t. c * p t) differentiable (at a)
      then vector_derivative (\t. c * p t) (at a) else Cx(&0)) =
     c * (if p differentiable (at a)
          then vector_derivative p (at a) else Cx(&0))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `c = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; DIFFERENTIABLE_CONST] THEN
    MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST];
    ALL_TAC] THEN
  ASM_CASES_TAC `(p:real^1->complex) differentiable (at a)` THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [VECTOR_DERIVATIVE_WORKS]) THEN
    DISCH_THEN(MP_TAC o SPEC `c:complex` o
      MATCH_MP HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL) THEN
    DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((\t. c * (p:real^1->complex) t) differentiable (at a))`
   (fun th -> ASM_REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~((p:real^1->complex) differentiable (at a))` THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [VECTOR_DERIVATIVE_WORKS]) THEN
  DISCH_THEN(MP_TAC o SPEC `inv(c:complex)` o
    MATCH_MP HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL) THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  UNDISCH_TAC `~(c = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;


(* ========================================================================= *)
(* Functions on GL2 of the adeles that are smooth at an infinite place, and  *)
(* the derivatives along curves at the place (the statements use             *)
(* arch_smooth_at, arch_deriv_at and arch_casimir_real of                    *)
(* FLT/archadelic.ml). No hypothesis on the field or on the place is         *)
(* needed for scalar multiples and finite sums of smooth functions.          *)
(* ========================================================================= *)

let ARCH_SMOOTH_AT_CMUL = prove
 (`!(k:A ring) w f c.
   arch_smooth_at k w f ==> arch_smooth_at k w (\gx. c * f gx)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_smooth_at] THEN DISCH_TAC THEN
  X_GEN_TAC
   `ga:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  DISCH_TAC THEN MATCH_MP_TAC SMOOTH_ON_COMPLEX_LMUL THEN
  REWRITE_TAC[ARCH_SMOOTH_SET_OPEN] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The derivative along a curve, unfolded, and of a scalar multiple (the     *)
(* second is ARCH_DERIV_AT_CMUL of FLT/cbd_ann_selberg.ml, which this        *)
(* file does not load).                                                      *)

let ARCH_DERIV_AT_UNFOLD = prove
 (`!(k:A ring) w (d:real->complex^2^2) f ga.
     arch_deriv_at k w d f ga =
     if (\t:real^1. f(ring_matrix_mul (adele_ring k) ga
                        (arch_gl_incl_at k w (d(drop t)))))
        differentiable (at (lift(&0)))
     then vector_derivative
            (\t:real^1. f(ring_matrix_mul (adele_ring k) ga
                            (arch_gl_incl_at k w (d(drop t)))))
            (at (lift(&0)))
     else Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_deriv_at] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]);;

let CBD_END_ARCH_DERIV_AT_CMUL = prove
 (`!(k:A ring) w (d:real->complex^2^2) f c.
     arch_deriv_at k w d (\gx. c * f gx) =
     (\gx. c * arch_deriv_at k w d f gx)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ARCH_DERIV_AT_UNFOLD] THEN
  REWRITE_TAC[VECTOR_DERIVATIVE_OR_ZERO_COMPLEX_LMUL]);;

let ARCH_CASIMIR_REAL_CMUL = prove
 (`!(k:A ring) w f c.
   arch_casimir_real k w (\gx. c * f gx) =
   (\gx. c * arch_casimir_real k w f gx)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_casimir_real] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[CBD_END_ARCH_DERIV_AT_CMUL] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC[ETA_AX] THEN
  CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* Class spaces at a real place (statement                                   *)
(* CBD_CLASS_SPACE_ARCH_CONV_CASIMIR). A member f of a class space is        *)
(* continuous and is a function with central character on all ideles (two    *)
(* clauses of isotypic_cusp_form_at at the production pins); an element fa   *)
(* of the archimedean algebra is a test factor (STF_ARCH_ALGEBRA_TEST_FACTOR *)
(* of FLT/cbd_stf_testfn.ml). So L3_CASIMIR_LEFT applies to fa itself,       *)
(* and the convolution does not see the left Casimir of fa outside GL2 of    *)
(* the infinite adeles (CRK_ARCH_CONV_EQ_ON of                               *)
(* FLT/cbd_real_casimir.ml): that is the cut-off.                            *)
(* ========================================================================= *)

let CBD_END_CLASS_SPACE_LS_XI = prove
 (`!(k:A ring) d xc U s chis tb f.
     f IN cbd_class_space k d xc U s chis tb
     ==> is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc f /\
         continuous_map
           (general_linear_topology (adele_ring k) (adele_topology k),
            euclidean) f`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`tb:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
               ((A->real)->complex^2^2->complex)#
               ((((A->complex)->complex)^2^2->complex)->complex)`,
           `tb:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
               ((A->real)->complex^2^2->complex)#
               ((((A->complex)->complex)^2^2->complex)->complex)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_class_space; production_pins_of; isotypic_cusp_form_at;
              adelic_cusp_form; automorphic_function; is_ls_xi_function;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CBD_CLASS_SPACE_ARCH_CONV_CASIMIR = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb w fa f.
   number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
   hecke_character k xc /\ cbd_level k s U /\
   f IN cbd_class_space k s0 xc U s chis tb /\
   fa IN cbd_arch_algebra k chis /\ w IN real_infinite_places k
   ==> arch_smooth_at k w (cbd_arch_conv k fa f) /\
       !ga. ga IN group_carrier(general_linear_group(adele_ring k))
            ==> arch_casimir_real k w (cbd_arch_conv k fa f) ga =
                cbd_arch_conv k
                  (\x. if x IN group_carrier
                               (general_linear_group(infinite_adele_ring k))
                       then arch_left_casimir k w fa x else Cx(&0)) f ga`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBD_END_CLASS_SPACE_LS_XI) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `xc:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `w:A->real`] L3_CASIMIR_LEFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STF_ARCH_ALGEBRA_TEST_FACTOR THEN
    EXISTS_TAC `chis:((A->real)->complex^2^2->complex)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cas")) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC
   `ga:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  DISCH_TAC THEN
  REMOVE_THEN "cas" (MP_TAC o SPEC
   `ga:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC CRK_ARCH_CONV_EQ_ON THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* END_REAL: the members of a class space of a table of weight wt in the     *)
(* family and with Casimir eigenvalue lam have the weight wt at a real place *)
(* w, are smooth there and are eigenfunctions of the Casimir operator with   *)
(* eigenvalue lam. (The zero function is treated directly.)                  *)
(* ========================================================================= *)

let CBD_END_REAL_PLACE_INFINITE = prove
 (`!(k:A ring) w. w IN real_infinite_places k ==> w IN infinite_places k`,
  MESON_TAC[REAL_COMPLEX_INFINITE_PLACES_SUBSET; SUBSET]);;

let CBD_END_WEIGHT_TYPE_REAL = prove
 (`!(k:A ring) wt w.
     w IN real_infinite_places k
     ==> cbd_weight_type k wt w = arch_weight_char_real wt`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[cbd_weight_type; ETA_AX]);;

(* The zero function is smooth and is killed by the Casimir operator.        *)

let CBD_END_ZERO_FUNCTION = prove
 (`!(k:A ring) w.
     arch_smooth_at k w (\gx. Cx(&0)) /\
     arch_casimir_real k w (\gx. Cx(&0)) = (\gx. Cx(&0))`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[arch_smooth_at] THEN
    SIMP_TAC[SMOOTH_ON_CONST; ARCH_SMOOTH_SET_OPEN];
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`;
      `\gx:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx(&0)`;
      `Cx(&0)`] ARCH_CASIMIR_REAL_CMUL) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO]]);;

(* First part of the proof of END_REAL: the weight, the zero function, and   *)
(* a factor fa0 of the algebra with nonzero character value (GPS_UNIT) with  *)
(* its cut-off left Casimir (ANN_ARCH_CASIMIR_CUTOFF).                       *)

let CBD_END_REAL_TAC_1 =
  let is_mem th =
    try fst(dest_const(fst(strip_comb(rand(concl th))))) = "cbd_class_space"
    with Failure _ -> false in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[cbd_class_space; IN_ELIM_THM] o check is_mem) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `w:A->real`) THEN
    ASM_SIMP_TAC[CBD_END_REAL_PLACE_INFINITE; CBD_END_WEIGHT_TYPE_REAL];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex =
    (\gx. Cx(&0))`
  THENL
   [ASM_REWRITE_TAC[CBD_END_ZERO_FUNCTION; COMPLEX_MUL_RZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
    `s0:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `xc:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `&1`;
    `U:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `s:(A->bool)->bool`;
    `(N:A->bool,a:(A->bool)->complex,b:(A->bool)->complex)`;
    `cbd_weight_type (k:A ring) wt`;
    `chv:(((A->complex)->complex)^2^2->complex)->complex`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`]
   GPS_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fa0:((A->complex)->complex)^2^2->complex`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `fa0:((A->complex)->complex)^2^2->complex`]
   ANN_ARCH_CASIMIR_CUTOFF) THEN
  ASM_SIMP_TAC[CBD_END_REAL_PLACE_INFINITE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1);;

(* Second part: the class space clause at fa0 and at its cut-off Casimir,    *)
(* the Casimir clause of the table, CBD_CLASS_SPACE_ARCH_CONV_CASIMIR at     *)
(* fa0, and division by the character value.                                 *)

let CBD_END_REAL_TAC_2 =
  SUBGOAL_THEN
   `cbd_arch_conv (k:A ring) fa0 f =
    (\gx. (chv:(((A->complex)->complex)^2^2->complex)->complex) fa0 *
          f gx) /\
    cbd_arch_conv k
      (\x. if x IN group_carrier
                    (general_linear_group(infinite_adele_ring k))
           then arch_left_casimir k w fa0 x else Cx(&0)) f =
    (\gx. chv (\x. if x IN group_carrier
                          (general_linear_group(infinite_adele_ring k))
                   then arch_left_casimir k w fa0 x else Cx(&0)) *
          f gx)`
  (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")) THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `cbd_table_casimir (k:A ring) (cbd_ktypes k)
      ((N,a,b),cbd_weight_type k wt,chv) lam` THEN
  REWRITE_TAC[cbd_table_casimir] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`w:A->real`; `fa0:((A->complex)->complex)^2^2->complex`]) THEN
  ASM_SIMP_TAC[CBD_END_REAL_PLACE_INFINITE] THEN
  DISCH_THEN(LABEL_TAC "e3") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
    `s0:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `xc:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `U:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `s:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
    `((N:A->bool,a:(A->bool)->complex,b:(A->bool)->complex),
      cbd_weight_type (k:A ring) wt,
      chv:(((A->complex)->complex)^2^2->complex)->complex)`;
    `w:A->real`; `fa0:((A->complex)->complex)^2^2->complex`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`]
   CBD_CLASS_SPACE_ARCH_CONV_CASIMIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sm") (LABEL_TAC "cas")) THEN
  CONJ_TAC THENL
   [REMOVE_THEN "sm" (MP_TAC o SPEC
      `inv((chv:(((A->complex)->complex)^2^2->complex)->complex) fa0)` o
      MATCH_MP ARCH_SMOOTH_AT_CMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    UNDISCH_TAC
     `~((chv:(((A->complex)->complex)^2^2->complex)->complex) fa0 =
        Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    X_GEN_TAC
     `ga:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    DISCH_TAC THEN
    REMOVE_THEN "cas" (MP_TAC o SPEC
     `ga:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ARCH_CASIMIR_REAL_CMUL] THEN
    UNDISCH_TAC
     `~((chv:(((A->complex)->complex)^2^2->complex)->complex) fa0 =
        Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD];;

let END_REAL = prove
 (`!(k:A ring) alpha beta s0 xc U s N a b wt chv lam w f.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc (&1) /\ cbd_level k s U /\
     cbd_weight_type k wt IN cbd_ktypes k /\
     cbd_table_casimir k (cbd_ktypes k)
       ((N,a,b),cbd_weight_type k wt,chv) lam /\
     f IN cbd_class_space k s0 xc U s (cbd_ktypes k)
            ((N,a,b),cbd_weight_type k wt,chv) /\
     w IN real_infinite_places k
     ==> has_arch_character_at0 k w (arch_weight_char_real wt) f /\
         arch_smooth_at k w f /\
         !ga. ga IN group_carrier(general_linear_group(adele_ring k))
              ==> arch_casimir_real k w f ga = lam * f ga`,
  CBD_END_REAL_TAC_1 THEN CBD_END_REAL_TAC_2);;

(* ========================================================================= *)
(* END_TWIST3: the twist of a cuspidal table over the rationals by the       *)
(* character of conductor 3. It is D12_TWIST at n = 1 for the Hecke          *)
(* character om of LT_CHI_NEG_THREE_HECKE_CHARACTER                          *)
(* (FLT/cbd_chi3.ml): om^2 is 1 at the uniformizer ideles of the             *)
(* primes other than 3, so b is unchanged there and a is multiplied by       *)
(* chi_neg_three p.                                                          *)
(* ========================================================================= *)

let CBD_END_CHI3_CASES = prove
 (`!p. prime p /\ ~(p = 3) ==> p MOD 3 = 1 \/ p MOD 3 = 2`,
  GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `m < 3 /\ ~(m = 0) ==> m = 1 \/ m = 2`) THEN
  CONJ_TAC THENL [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `3 divides p` ASSUME_TAC THENL
   [REWRITE_TAC[divides] THEN EXISTS_TAC `p DIV 3` THEN
    MP_TAC(SPECL [`p:num`; `3`] DIVISION) THEN
    ASM_REWRITE_TAC[ARITH_EQ; ADD_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `3` o CONJUNCT2 o
    GEN_REWRITE_RULE I [prime]) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(p = 3)` THEN ARITH_TAC);;

let CBD_END_CHI3_SQ = prove
 (`!p. prime p /\ ~(p = 3)
       ==> Cx(real_of_int(chi_neg_three p)) pow 2 = Cx(&1)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP CBD_END_CHI3_CASES) THEN
  REWRITE_TAC[chi_neg_three] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ARITH_EQ; int_of_num_th; int_neg_th; COMPLEX_POW_ONE] THEN
  REWRITE_TAC[GSYM CX_POW] THEN AP_TERM_TAC THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let CBD_END_TWIST3_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_THEN
   `om:((real->complex)->complex)#
       ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex`
   STRIP_ASSUME_TAC LT_CHI_NEG_THREE_HECKE_CHARACTER THEN
  MP_TAC(ISPECL
   [`subfield_generated real_ring {}`;
    `xc:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex`;
    `N:real->bool`; `a:(real->bool)->complex`; `b:(real->bool)->complex`;
    `cbd_weight_type (subfield_generated real_ring {}) wt`;
    `chv:(((real->complex)->complex)^2^2->complex)->complex`;
    `om:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex`;
    `1`] D12_TWIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN
     `ch1:(((real->complex)->complex)^2^2->complex)->complex`
     STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`\z. (xc:((real->complex)->complex)#
             ((real->bool)->(num->real->bool)#(num->real->bool)->bool)
             ->complex) z *
         (om:((real->complex)->complex)#
             ((real->bool)->(num->real->bool)#(num->real->bool)->bool)
             ->complex) z pow (2 * 1)`;
    `N:real->bool`;
    `\P. (om:((real->complex)->complex)#
             ((real->bool)->(num->real->bool)#(num->real->bool)->bool)
             ->complex)
         (uniformizer_idele (subfield_generated real_ring {}) P) pow 1 *
         (a:(real->bool)->complex) P`;
    `\P. (om:((real->complex)->complex)#
             ((real->bool)->(num->real->bool)#(num->real->bool)->bool)
             ->complex)
         (uniformizer_idele (subfield_generated real_ring {}) P)
         pow (2 * 1) *
         (b:(real->bool)->complex) P`;
    `ch1:(((real->complex)->complex)^2^2->complex)->complex`;
    `{3}:num->bool`] THEN
  ASM_SIMP_TAC[FINITE_SING; IN_SING] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[COMPLEX_POW_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[CBD_END_CHI3_SQ; COMPLEX_MUL_LID];;

let END_TWIST3 = prove
 (`!xc N a b wt chv lam.
     hecke_character (subfield_generated real_ring {}) xc /\
     has_modulus (subfield_generated real_ring {}) xc (&1) /\
     cbd_cuspidal (subfield_generated real_ring {}) xc
       (cbd_ktypes (subfield_generated real_ring {}))
       ((N,a,b),cbd_weight_type (subfield_generated real_ring {}) wt,chv) /\
     cbd_table_casimir (subfield_generated real_ring {})
       (cbd_ktypes (subfield_generated real_ring {}))
       ((N,a,b),cbd_weight_type (subfield_generated real_ring {}) wt,chv)
       lam
     ==> ?xc' N' a' b' chv' s0.
           hecke_character (subfield_generated real_ring {}) xc' /\
           has_modulus (subfield_generated real_ring {}) xc' (&1) /\
           cbd_cuspidal (subfield_generated real_ring {}) xc'
             (cbd_ktypes (subfield_generated real_ring {}))
             ((N',a',b'),
              cbd_weight_type (subfield_generated real_ring {}) wt,chv') /\
           cbd_table_casimir (subfield_generated real_ring {})
             (cbd_ktypes (subfield_generated real_ring {}))
             ((N',a',b'),
              cbd_weight_type (subfield_generated real_ring {}) wt,chv')
             lam /\
           FINITE s0 /\
           !p. prime p /\ ~(p IN s0)
               ==> a'(lt_rat_prime real_ring p) =
                   Cx(real_of_int(chi_neg_three p)) *
                   a(lt_rat_prime real_ring p) /\
                   b'(lt_rat_prime real_ring p) =
                   b(lt_rat_prime real_ring p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(CONJ NUMBER_FIELD_RATIONAL_FIELD th)) THEN
  CBD_END_TWIST3_TAC);;


the_interface := cbd_end_real_saved_interface;;
type_invention_error := cbd_end_real_saved_tie;;

