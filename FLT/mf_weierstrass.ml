(* ========================================================================= *)
(* The Weierstrass function of the lattice Z t + Z (t in the upper           *)
(* half-plane), its differential equation, and the parametrization of        *)
(* complex elliptic curves.                                                  *)
(*                                                                           *)
(* The lattice points are lat t (m,n) = m t + n, and                         *)
(*   wp t z = sum_{(m,n)} (1/(z - lat t (m,n))^2 - 1/lat t (m,n)^2),         *)
(*   wpd t z = sum_{(m,n)} -2/(z - lat t (m,n))^3,                           *)
(* as unordered sums over Z^2. Since inv(0) = 0, the term at (0,0) is 1/z^2. *)
(* Both sums converge absolutely (WPTERM_USUMMABLE, WPDTERM_USUMMABLE), by   *)
(* the bound |1/(z-w)^2 - 1/w^2| <= 10 |z| / |w|^3 for |w| >= 2|z|           *)
(* (WP_TERM_BOUND) and USUMMABLE_SHELL_BOUND. The lattice is closed and      *)
(* countable, so its complement is open and connected                        *)
(* (OPEN_LATTICE_COMPLEMENT, CONNECTED_LATTICE_COMPLEMENT).                  *)
(*                                                                           *)
(* Grouping the terms into the finite square shells max(|m|,|n|) = K turns   *)
(* both sums into series (USUMS_SHELL_SERIES), which converge uniformly on   *)
(* bounded sets. SERIES_AND_DERIVATIVE_COMPARISON then shows that wp t is    *)
(* holomorphic off the lattice with derivative wpd t                         *)
(* (HAS_COMPLEX_DERIVATIVE_WP).                                              *)
(*                                                                           *)
(* wp t is even (WP_EVEN), and wpd t is periodic under the lattice by        *)
(* reindexing (WPD_PERIODIC). Hence wp t (z + w) - wp t z is constant off    *)
(* the lattice for w = 1 and w = t. Evaluating at z = -w/2 gives 0, so wp t  *)
(* is doubly periodic (WP_PERIODIC).                                         *)
(*                                                                           *)
(* Expanding each term with an explicit remainder gives, for 0 < |z| <=      *)
(* 1/(2 eisK t) (WP_LAURENT, WPD_LAURENT),                                   *)
(*   wp t z = 1/z^2 + 3 G_4 z^2 + 5 G_6 z^4 + O(z^5),                        *)
(*   wpd t z = -2/z^3 + 6 G_4 z + 20 G_6 z^3 + O(z^4),                       *)
(* where G_k = eisenstein_g k t and the odd G_k vanish                       *)
(* (EISENSTEIN_ODD). With                                                    *)
(* g_2 = 60 G_4 and g_3 = 140 G_6 (wg2, wg3), the function wpd^2 - 4 wp^3 +  *)
(* g_2 wp + g_3 therefore tends to 0 at 0 (WPODE_LIM_0).                     *)
(*                                                                           *)
(* A doubly periodic function that is holomorphic off the lattice and        *)
(* continuous at 0 is constant (ELLIPTIC_CONSTANT): it is continuous at      *)
(* every lattice point by periodicity, holomorphic there by                  *)
(* NO_ISOLATED_SINGULARITY, and bounded since it is continuous on the        *)
(* compact fundamental parallelogram, so Liouville's theorem applies.        *)
(* Extending the function above by 0 on the lattice gives (WEIERSTRASS_ODE)  *)
(*   wp'(z)^2 = 4 wp(z)^3 - g_2 wp(z) - g_3.                                 *)
(* In terms of the normalized Eisenstein series, g_2 = (4/3) pi^4 E_4 and    *)
(* g_3 = (8/27) pi^6 E_6 (WG2_EISNORM, WG3_EISNORM). So g_2^3 - 27 g_3^2 =   *)
(* (2 pi)^12 Delta(t) (WEIERSTRASS_DISCRIMINANT), and                        *)
(* j(t) = 1728 g_2^3/(g_2^3 - 27 g_3^2) (JINV_WEIERSTRASS).                  *)
(*                                                                           *)
(* Applying ELLIPTIC_CONSTANT to 1/(wp - c) shows that wp takes every value  *)
(* (WP_SURJECTIVE). Since wp' is odd, every point of                         *)
(* y^2 = 4 x^3 - g_2 x - g_3 is (wp z, wp' z) for some z off the lattice     *)
(* (WEIERSTRASS_CURVE_POINT). By the surjectivity of j, every pair (a, b)    *)
(* with a^3 - 27 b^2 <> 0 is (mu^4 g_2(t), mu^6 g_3(t)) for some t and       *)
(* mu <> 0 (ELLIPTIC_CURVE_UNIFORMIZATION). Hence                            *)
(* z |-> (mu^2 wp z, mu^3 wp' z) maps the complement of the lattice onto the *)
(* affine curve y^2 = 4 x^3 - a x - b (ELLIPTIC_CURVE_PARAMETRIZATION).      *)
(* ========================================================================= *)
(* Pruned for this repository: 95 of the 100 theorems of this file are kept. *)

needs "FLT/mf_structure.ml";;
let mf_weierstrass_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The lattice Z t + Z and the Weierstrass terms.                            *)
(* ------------------------------------------------------------------------- *)

let mf_lat = new_definition
 `mf_lat t (x:int#int) = Cx(real_of_int(FST x)) * t + Cx(real_of_int(SND x))`;;

let lattice = new_definition
 `lattice t = IMAGE (mf_lat t) (:int#int)`;;

let wpterm = new_definition
 `wpterm t z (x:int#int) =
   inv((z - mf_lat t x) pow 2) - inv(mf_lat t x pow 2)`;;

let wpdterm = new_definition
 `wpdterm t z (x:int#int) = --Cx(&2) * inv((z - mf_lat t x) pow 3)`;;

let wp = new_definition
 `wp t z = family_sum (:int#int) (wpterm t z)`;;

let wpd = new_definition
 `wpd t z = family_sum (:int#int) (wpdterm t z)`;;

let IN_LATTICE = prove
 (`!t z. z IN lattice t <=> ?x. z = mf_lat t x`,
  REWRITE_TAC[lattice; IN_IMAGE; IN_UNIV]);;

let LAT_IN_LATTICE = prove
 (`!t x. mf_lat t x IN lattice t`,
  REWRITE_TAC[IN_LATTICE] THEN MESON_TAC[]);;

let LAT_ZERO = prove
 (`!t. mf_lat t (&0,&0) = Cx(&0)`,
  REWRITE_TAC[mf_lat; int_of_num_th] THEN CONV_TAC COMPLEX_RING);;

let LAT_ADD = prove
 (`!t a b c d. mf_lat t (a + c,b + d) = mf_lat t (a,b) + mf_lat t (c,d)`,
  REWRITE_TAC[mf_lat; int_add_th; CX_ADD] THEN CONV_TAC COMPLEX_RING);;

let LAT_SUB = prove
 (`!t a b c d. mf_lat t (a - c,b - d) = mf_lat t (a,b) - mf_lat t (c,d)`,
  REWRITE_TAC[mf_lat; int_sub_th; CX_SUB] THEN CONV_TAC COMPLEX_RING);;

let LAT_NEG = prove
 (`!t a b. mf_lat t (--a,--b) = --mf_lat t (a,b)`,
  REWRITE_TAC[mf_lat; int_neg_th; CX_NEG] THEN CONV_TAC COMPLEX_RING);;

let EISK_POS = prove
 (`!t. t IN upper_halfplane ==> &0 < eisK t`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `t:complex` EISK_GE_2) THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

let LAT_LOWER = prove
 (`!t x. t IN upper_halfplane
         ==> max (abs(real_of_int(FST x))) (abs(real_of_int(SND x))) <=
             eisK t * norm(mf_lat t x)`,
  SIMP_TAC[IN_UPPER_HALFPLANE; mf_lat; NORM_EIS_LOWER]);;

let LAT_EQ_0 = prove
 (`!t x. t IN upper_halfplane ==> (mf_lat t x = Cx(&0) <=> x = (&0,&0))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MP_TAC(SPECL [`t:complex`; `(m:int,n:int)`] LAT_LOWER) THEN
    ASM_REWRITE_TAC[FST; SND; COMPLEX_NORM_0; REAL_MUL_RZERO] THEN
    REWRITE_TAC[GSYM int_abs_th; GSYM int_max_th; GSYM int_of_num_th;
                GSYM int_le] THEN
    INT_ARITH_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[LAT_ZERO]]);;

let LAT_SEPARATED = prove
 (`!t x y. t IN upper_halfplane /\ norm(mf_lat t x - mf_lat t y) < inv(eisK t)
  ==> x = y`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  MP_TAC(SPECL [`t:complex`; `(a - c:int,b - d:int)`] LAT_LOWER) THEN
  ASM_REWRITE_TAC[FST; SND; LAT_SUB] THEN DISCH_TAC THEN
  SUBGOAL_THEN `eisK t * norm(mf_lat t (a,b) - mf_lat t (c,d)) < &1`
    ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `eisK t * inv(eisK t)` THEN
    ASM_SIMP_TAC[REAL_LT_LMUL_EQ; REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `max (abs(real_of_int(a - c))) (abs(real_of_int(b - d))) < &1`
  MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM int_abs_th; GSYM int_max_th; GSYM int_of_num_th;
              GSYM int_lt] THEN
  INT_ARITH_TAC);;

let LATTICE_CLOSED = prove
 (`!t. t IN upper_halfplane ==> closed(lattice t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DISCRETE_IMP_CLOSED THEN
  EXISTS_TAC `inv(eisK t)` THEN ASM_SIMP_TAC[REAL_LT_INV; EISK_POS] THEN
  REWRITE_TAC[lattice; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
              IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`x:int#int`; `y:int#int`] THEN DISCH_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC LAT_SEPARATED THEN
  EXISTS_TAC `t:complex` THEN ASM_REWRITE_TAC[]);;

let LATTICE_COUNTABLE = prove
 (`!t. COUNTABLE(lattice t)`,
  GEN_TAC THEN REWRITE_TAC[lattice] THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN
  REWRITE_TAC[GSYM CROSS_UNIV] THEN MATCH_MP_TAC COUNTABLE_CROSS THEN
  REWRITE_TAC[INT_COUNTABLE]);;

let OPEN_LATTICE_COMPLEMENT = prove
 (`!t. t IN upper_halfplane ==> open((:complex) DIFF lattice t)`,
  SIMP_TAC[GSYM closed; LATTICE_CLOSED]);;

let CONNECTED_LATTICE_COMPLEMENT = prove
 (`!t. t IN upper_halfplane ==> connected((:complex) DIFF lattice t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONNECTED_OPEN_DIFF_COUNTABLE THEN
  REWRITE_TAC[OPEN_UNIV; CONNECTED_UNIV; LATTICE_COUNTABLE] THEN
  REWRITE_TAC[DIMINDEX_2; LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Bounds for the terms away from z.                                         *)
(* ------------------------------------------------------------------------- *)

let WP_TERM_BOUND = prove
 (`!z w. &2 * norm z <= norm w
         ==> norm(inv((z - w) pow 2) - inv(w pow 2)) <=
             &10 * norm z * norm(inv(w pow 3))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `w = Cx(&0)` THENL
   [SUBGOAL_THEN `z = Cx(&0)` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
      UNDISCH_TAC `&2 * norm(z:complex) <= norm(w:complex)` THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
      MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN REAL_ARITH_TAC;
      ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0; REAL_MUL_LZERO;
                      REAL_MUL_RZERO; REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(w:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0]; ALL_TAC] THEN
  SUBGOAL_THEN `norm(w:complex) / &2 <= norm(z - w)` ASSUME_TAC THENL
   [UNDISCH_TAC `&2 * norm(z:complex) <= norm(w:complex)` THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm((w - z) + w:complex) <= &5 / &2 * norm w` ASSUME_TAC THENL
   [UNDISCH_TAC `&2 * norm(z:complex) <= norm(w:complex)` THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z - w = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `inv((z - w) pow 2) - inv(w pow 2) =
    z * ((w - z) + w) * inv((z - w) pow 2) * inv(w pow 2)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(w = Cx(&0))`; `~(z - w = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_POW] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(z:complex) * (&5 / &2 * norm(w:complex)) *
              inv((norm w / &2) pow 2) * inv(norm w pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
    SIMP_TAC[REAL_LE_MUL; REAL_LE_INV_EQ; REAL_POW_LE; NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < norm(w:complex)` THEN CONV_TAC REAL_FIELD]);;

let WPD_TERM_BOUND = prove
 (`!z w. &2 * norm z <= norm w
         ==> norm(inv((z - w) pow 3)) <= &8 * norm(inv(w pow 3))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `w = Cx(&0)` THENL
   [SUBGOAL_THEN `z = Cx(&0)` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
      UNDISCH_TAC `&2 * norm(z:complex) <= norm(w:complex)` THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
      MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN REAL_ARITH_TAC;
      ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_POW_ZERO; ARITH_EQ;
                      COMPLEX_INV_0; COMPLEX_NORM_0; REAL_MUL_RZERO;
                      REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(w:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0]; ALL_TAC] THEN
  SUBGOAL_THEN `norm(w:complex) / &2 <= norm(z - w)` ASSUME_TAC THENL
   [UNDISCH_TAC `&2 * norm(z:complex) <= norm(w:complex)` THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_INV; COMPLEX_NORM_POW] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `inv((norm(w:complex) / &2) pow 3)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < norm(w:complex)` THEN CONV_TAC REAL_FIELD]);;

let LAT_FAR = prove
 (`!t z x R.
        t IN upper_halfplane /\ norm(z:complex) <= R /\
        &2 * R * eisK t <=
        max (abs(real_of_int(FST x))) (abs(real_of_int(SND x)))
        ==> &2 * norm z <= norm(mf_lat t x)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  MP_TAC(SPECL [`t:complex`; `x:int#int`] LAT_LOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 * norm(z:complex) * eisK t <= &2 * R * eisK t`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `eisK t * (&2 * norm(z:complex)) <= eisK t * norm(mf_lat t x)`
  MP_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_LMUL_EQ]]);;

let WPTERM_UNIFORM_BOUND = prove
 (`!t z x R.
        t IN upper_halfplane /\ norm z <= R /\
        &2 * R * eisK t <=
        max (abs(real_of_int(FST x))) (abs(real_of_int(SND x)))
        ==> norm(wpterm t z x) <=
            (&10 * R * eisK t pow 3) *
            inv(max (abs(real_of_int(FST x)))
              (abs(real_of_int(SND x))) pow 3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`; `x:int#int`; `R:real`] LAT_FAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[wpterm] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&10 * norm(z:complex) * norm(inv(mf_lat t x pow 3))` THEN
  ASM_SIMP_TAC[WP_TERM_BOUND] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN
  REWRITE_TAC[mf_lat] THEN MATCH_MP_TAC EIS_TERM_BOUND THEN
  ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE]);;

let WPDTERM_UNIFORM_BOUND = prove
 (`!t z x R.
        t IN upper_halfplane /\ norm z <= R /\
        &2 * R * eisK t <=
        max (abs(real_of_int(FST x))) (abs(real_of_int(SND x)))
        ==> norm(wpdterm t z x) <=
            (&16 * eisK t pow 3) *
            inv(max (abs(real_of_int(FST x)))
              (abs(real_of_int(SND x))) pow 3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`; `x:int#int`; `R:real`] LAT_FAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[wpdterm; COMPLEX_NORM_MUL; NORM_NEG; COMPLEX_NORM_CX;
              REAL_ABS_NUM] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 * &8 * norm(inv(mf_lat t x pow 3))` THEN
  ASM_SIMP_TAC[WPD_TERM_BOUND; REAL_LE_LMUL; REAL_POS] THEN
  REWRITE_TAC[REAL_MUL_ASSOC; REAL_ARITH `&2 * &8 = &16`] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_POS] THEN
  REWRITE_TAC[mf_lat] THEN MATCH_MP_TAC EIS_TERM_BOUND THEN
  ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* Absolute summability.                                                     *)
(* ------------------------------------------------------------------------- *)

let USUMMABLE_MODIFY_FINITE = prove
 (`!s f:A->real^N k.
        FINITE k /\ family_summable s (\x. if x IN k then vec 0 else f x)
        ==> family_summable s f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `B:real`)) THEN
  EXISTS_TAC `B + sum k (\x. norm((f:A->real^N) x))` THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y + c ==> y <= B ==> x <= B + c`) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum u (\x. norm(if x IN k then vec 0 else (f:A->real^N) x) +
               (if x IN k then norm(f x) else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[NORM_0; REAL_ADD_LID; REAL_ADD_RID; REAL_LE_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; REAL_LE_LADD] THEN
  REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
  MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN SET_TAC[]);;

let FINITE_INT_BOX_MAX = prove
 (`!N. FINITE {x:int#int | max (abs(FST x)) (abs(SND x)) <= &N}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{i:int | abs i <= &N} CROSS {i:int | abs i <= &N}` THEN
  SIMP_TAC[FINITE_CROSS; FINITE_INT_ABS_LE] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  INT_ARITH_TAC);;

let NOT_IN_INT_BOX = prove
 (`!N x. ~(x IN {x:int#int | max (abs(FST x)) (abs(SND x)) <= &N})
         ==> &N < max (abs(real_of_int(FST x))) (abs(real_of_int(SND x)))`,
  REWRITE_TAC[IN_ELIM_THM; INT_NOT_LE; int_lt; int_max_th; int_abs_th;
              int_of_num_th]);;

let WPTERM_USUMMABLE = prove
 (`!t z. t IN upper_halfplane ==> family_summable (:int#int) (wpterm t z)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  MP_TAC(SPEC `&2 * norm(z:complex) * eisK t` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC USUMMABLE_MODIFY_FINITE THEN
  EXISTS_TAC `{x:int#int | max (abs(FST x)) (abs(SND x)) <= &N}` THEN
  REWRITE_TAC[FINITE_INT_BOX_MAX] THEN
  MATCH_MP_TAC USUMMABLE_SHELL_BOUND THEN
  MAP_EVERY EXISTS_TAC [`&10 * norm(z:complex) * eisK t pow 3`; `3`] THEN
  REWRITE_TAC[LE_REFL] THEN X_GEN_TAC `x:int#int` THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[NORM_0] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP REAL_LT_IMP_LE o MATCH_MP EISK_POS) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; NORM_POS_LE; REAL_POW_LE] THEN
    SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LE_MAX; REAL_ABS_POS];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP NOT_IN_INT_BOX) THEN DISCH_TAC THEN
    MATCH_MP_TAC WPTERM_UNIFORM_BOUND THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    ASM_REAL_ARITH_TAC]);;

let WPDTERM_USUMMABLE = prove
 (`!t z. t IN upper_halfplane ==> family_summable (:int#int) (wpdterm t z)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  MP_TAC(SPEC `&2 * norm(z:complex) * eisK t` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC USUMMABLE_MODIFY_FINITE THEN
  EXISTS_TAC `{x:int#int | max (abs(FST x)) (abs(SND x)) <= &N}` THEN
  REWRITE_TAC[FINITE_INT_BOX_MAX] THEN
  MATCH_MP_TAC USUMMABLE_SHELL_BOUND THEN
  MAP_EVERY EXISTS_TAC [`&16 * eisK t pow 3`; `3`] THEN
  REWRITE_TAC[LE_REFL] THEN X_GEN_TAC `x:int#int` THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[NORM_0] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP REAL_LT_IMP_LE o MATCH_MP EISK_POS) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; NORM_POS_LE; REAL_POW_LE] THEN
    SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LE_MAX; REAL_ABS_POS];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP NOT_IN_INT_BOX) THEN DISCH_TAC THEN
    MATCH_MP_TAC WPDTERM_UNIFORM_BOUND THEN
    EXISTS_TAC `norm(z:complex)` THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    ASM_REAL_ARITH_TAC]);;

let EISENSTEIN_LAT = prove
 (`!k t. eisenstein_g k t = family_sum (:int#int) (\x. inv(mf_lat t x pow k))`,
  REWRITE_TAC[EISENSTEIN_G_ALT; mf_lat]);;

(* ------------------------------------------------------------------------- *)
(* Holomorphy off the lattice, by grouping the terms into square shells.     *)
(* ------------------------------------------------------------------------- *)

let USUMS_SHELL_SERIES = prove
 (`!f:int#int->real^N.
        family_summable (:int#int) f
        ==> ((\n. vsum {x | max (abs(FST x)) (abs(SND x)) = &n} f) sums
             family_sum (:int#int) f) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:int#int. num_of_int(max (abs(FST x)) (abs(SND x)))`;
                 `(:int#int)`; `(:num)`; `f:int#int->real^N`]
    FAMILY_SUMS_PARTITION) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
  REWRITE_TAC[FROM_0] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN
   `{x:int#int | num_of_int(max (abs(FST x)) (abs(SND x))) = n} =
    {x | max (abs(FST x)) (abs(SND x)) = &n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:int#int` THEN
    EQ_TAC THENL
     [DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NUM_OF_INT_OF_NUM]];
    MATCH_MP_TAC FAMILY_SUM_FINITE THEN REWRITE_TAC[FINITE_INT_SHELL]]);;

let SHELL_MAX = prove
 (`!x:int#int n.
        x IN {x | max (abs(FST x)) (abs(SND x)) = &n}
        ==> max (abs(real_of_int(FST x))) (abs(real_of_int(SND x))) = &n`,
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM int_abs_th; GSYM int_max_th; int_of_num_th]);;

let HAS_COMPLEX_DERIVATIVE_WPTERM = prove
 (`!t z x. ~(z = mf_lat t x)
           ==> ((\z. wpterm t z x) has_complex_derivative wpdterm t z x)
               (at z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[wpterm; wpdterm] THEN
  COMPLEX_DIFF_TAC THEN
  UNDISCH_TAC `~(z = mf_lat t x)` THEN CONV_TAC COMPLEX_FIELD);;

let HAS_COMPLEX_DERIVATIVE_WP = prove
 (`!t z. t IN upper_halfplane /\ ~(z IN lattice t)
         ==> (wp t has_complex_derivative wpd t z) (at z)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  ABBREV_TAC `R = norm(z:complex) + &1` THEN
  ABBREV_TAC `s = ball(Cx(&0),R) DIFF lattice t` THEN
  SUBGOAL_THEN `open(s:complex->bool) /\ (z:complex) IN s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    ASM_SIMP_TAC[OPEN_DIFF; OPEN_BALL; LATTICE_CLOSED; IN_DIFF] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; IN_BALL_0] THEN
    EXPAND_TAC "R" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN s ==> norm(w:complex) <= R /\ ~(w IN lattice t)`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    SIMP_TAC[IN_DIFF; IN_BALL_0; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC `&2 * R * eisK t` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(ISPECL
   [`\n w. vsum {x:int#int | max (abs(FST x)) (abs(SND x)) = &n}
                (\x. wpterm t w x)`;
    `\n w. vsum {x:int#int | max (abs(FST x)) (abs(SND x)) = &n}
                (\x. wpdterm t w x)`;
    `s:complex->bool`; `from 0`;
    `\n. (&80 * R * eisK t pow 3) * inv(&n pow 2)`]
   SERIES_AND_DERIVATIVE_COMPARISON) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`n:num`; `w:complex`] THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN
      REWRITE_TAC[FINITE_INT_SHELL] THEN X_GEN_TAC `x:int#int` THEN
      DISCH_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_WPTERM THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN
      ASM_REWRITE_TAC[LAT_IN_LATTICE];
      REWRITE_TAC[GSYM summable; GSYM REAL_SUMMABLE] THEN
      MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
      MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN ARITH_TAC;
      EXISTS_TAC `N + 1` THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `w:complex`] THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `sum {x:int#int | max (abs(FST x)) (abs(SND x)) = &n}
                      (\x. (&10 * R * eisK t pow 3) * inv(&n pow 3))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_INT_SHELL] THEN
        X_GEN_TAC `x:int#int` THEN DISCH_TAC THEN
        FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP SHELL_MAX) THEN
        MATCH_MP_TAC WPTERM_UNIFORM_BOUND THEN ASM_SIMP_TAC[] THEN
        FIRST_ASSUM(SUBST1_TAC o MATCH_MP SHELL_MAX) THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N` THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
        SIMP_TAC[SUM_CONST; FINITE_INT_SHELL] THEN
        MP_TAC(SPEC `n - 1` CARD_INT_SHELL) THEN
        SUBGOAL_THEN `SUC(n - 1) = n` SUBST1_TAC THENL
         [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
        SUBGOAL_THEN `~(&n = &0)` MP_TAC THENL
         [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
          CONV_TAC REAL_FIELD]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `g':complex->complex` ASSUME_TAC)) THEN
  SUBGOAL_THEN `!w. w IN s ==> g w = wp t w /\ g' w = wpd t w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THENL
     [EXISTS_TAC `\n. vsum {x:int#int | max (abs(FST x)) (abs(SND x)) = &n}
                         (\x. wpterm t w x)` THEN
      EXISTS_TAC `from 0` THEN ASM_REWRITE_TAC[wp; ETA_AX] THEN
      MATCH_MP_TAC USUMS_SHELL_SERIES THEN ASM_SIMP_TAC[WPTERM_USUMMABLE];
      EXISTS_TAC `\n. vsum {x:int#int | max (abs(FST x)) (abs(SND x)) = &n}
                         (\x. wpdterm t w x)` THEN
      EXISTS_TAC `from 0` THEN ASM_REWRITE_TAC[wpd; ETA_AX] THEN
      MATCH_MP_TAC USUMS_SHELL_SERIES THEN ASM_SIMP_TAC[WPDTERM_USUMMABLE]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC [`g:complex->complex`; `s:complex->bool`] THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]);;

let WP_HOLOMORPHIC = prove
 (`!t. t IN upper_halfplane
  ==> (wp t) holomorphic_on ((:complex) DIFF lattice t)`,
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_LATTICE_COMPLEMENT; IN_DIFF; IN_UNIV] THEN
  MESON_TAC[HAS_COMPLEX_DERIVATIVE_WP]);;

let COMPLEX_DERIVATIVE_WP = prove
 (`!t z. t IN upper_halfplane /\ ~(z IN lattice t)
         ==> complex_derivative (wp t) z = wpd t z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
  ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_WP]);;

let WPD_HOLOMORPHIC = prove
 (`!t. t IN upper_halfplane
  ==> (wpd t) holomorphic_on ((:complex) DIFF lattice t)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
  EXISTS_TAC `complex_derivative(wp t)` THEN
  ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; WP_HOLOMORPHIC;
               OPEN_LATTICE_COMPLEMENT] THEN
  ASM_SIMP_TAC[IN_DIFF; IN_UNIV; COMPLEX_DERIVATIVE_WP]);;

(* ------------------------------------------------------------------------- *)
(* The lattice as a group, evenness, and double periodicity.                 *)
(* ------------------------------------------------------------------------- *)

let LATTICE_ADD = prove
 (`!t x y. x IN lattice t /\ y IN lattice t ==> x + y IN lattice t`,
  REWRITE_TAC[IN_LATTICE; EXISTS_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM LAT_ADD] THEN MESON_TAC[]);;

let LATTICE_NEG = prove
 (`!t x. x IN lattice t ==> --x IN lattice t`,
  REWRITE_TAC[IN_LATTICE; EXISTS_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM LAT_NEG] THEN MESON_TAC[]);;

let LATTICE_TRANSLATE = prove
 (`!t z w. w IN lattice t ==> (z + w IN lattice t <=> z IN lattice t)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `z = (z + w) + --w` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ASM_SIMP_TAC[LATTICE_ADD; LATTICE_NEG]];
    ASM_SIMP_TAC[LATTICE_ADD]]);;

let LATTICE_SUB_TRANSLATE = prove
 (`!t z w. w IN lattice t ==> (z - w IN lattice t <=> z IN lattice t)`,
  REWRITE_TAC[complex_sub] THEN SIMP_TAC[LATTICE_TRANSLATE; LATTICE_NEG]);;

let ONE_IN_LATTICE = prove
 (`!t. Cx(&1) IN lattice t`,
  GEN_TAC THEN REWRITE_TAC[IN_LATTICE] THEN EXISTS_TAC `(&0:int,&1:int)` THEN
  REWRITE_TAC[mf_lat; int_of_num_th] THEN CONV_TAC COMPLEX_RING);;

let T_IN_LATTICE = prove
 (`!t. t IN lattice t`,
  GEN_TAC THEN REWRITE_TAC[IN_LATTICE] THEN EXISTS_TAC `(&1:int,&0:int)` THEN
  REWRITE_TAC[mf_lat; int_of_num_th] THEN CONV_TAC COMPLEX_RING);;

let INT_IN_LATTICE = prove
 (`!t n. Cx(real_of_int n) IN lattice t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_LATTICE] THEN
  EXISTS_TAC `(&0:int,n:int)` THEN
  REWRITE_TAC[mf_lat; int_of_num_th] THEN CONV_TAC COMPLEX_RING);;

let LAT_RE_IM = prove
 (`!t m n. Re(mf_lat t (m,n)) = real_of_int m * Re t + real_of_int n /\
           Im(mf_lat t (m,n)) = real_of_int m * Im t`,
  REWRITE_TAC[mf_lat; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX; IM_CX;
              REAL_ADD_RID]);;

let INT_ODD_NZ = prove
 (`!n:int. ~(&2 * n + &1 = &0)`,
  GEN_TAC THEN MP_TAC(INT_ARITH `n <= --(&1) \/ n = &0 \/ &1 <= n:int`) THEN
  INT_ARITH_TAC);;

let HALF_NOT_IN_LATTICE = prove
 (`!t. t IN upper_halfplane ==> ~(--(Cx(&1) / Cx(&2)) IN lattice t)`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IN_LATTICE; EXISTS_PAIR_THM; NOT_EXISTS_THM]
  THEN
  X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(AP_TERM `Im` th) THEN MP_TAC(AP_TERM `Re` th)) THEN
  REWRITE_TAC[GSYM CX_DIV; GSYM CX_NEG; LAT_RE_IM; RE_CX; IM_CX] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `real_of_int m = real_of_int(&0)` MP_TAC THENL
   [REWRITE_TAC[int_of_num_th] THEN
    UNDISCH_TAC `&0 = real_of_int m * Im t` THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN REWRITE_TAC[REAL_ENTIRE] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM int_eq] THEN DISCH_THEN SUBST_ALL_TAC] THEN
  SUBGOAL_THEN `real_of_int(&2 * n + &1) = real_of_int(&0)` MP_TAC THENL
   [REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th] THEN
    UNDISCH_TAC `--(&1 / &2) = real_of_int(&0) * Re t + real_of_int n` THEN
    REWRITE_TAC[int_of_num_th] THEN REAL_ARITH_TAC;
    REWRITE_TAC[GSYM int_eq; INT_ODD_NZ]]);;

let HALF_T_NOT_IN_LATTICE = prove
 (`!t. t IN upper_halfplane ==> ~(--(t / Cx(&2)) IN lattice t)`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IN_LATTICE; EXISTS_PAIR_THM; NOT_EXISTS_THM]
  THEN
  X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `Im`) THEN
  REWRITE_TAC[IM_NEG; IM_DIV_CX; LAT_RE_IM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `real_of_int(&2 * m + &1) * Im t = &0` MP_TAC THENL
   [REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ] THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq; INT_ODD_NZ]);;

let WP_EVEN = prove
 (`!t z. wp t (--z) = wp t z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[wp] THEN
  MP_TAC(ISPECL [`\x:int#int. (--FST x,--SND x)`; `wpterm t z`]
    USUM_UNIV_BIJECTION) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; PAIR_EQ; INT_EQ_NEG2] THEN
    MESON_TAC[INT_NEG_NEG];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM; FST; SND; wpterm;
              LAT_NEG] THEN
  REPEAT GEN_TAC THEN BINOP_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let WPD_PERIODIC = prove
 (`!t z w. w IN lattice t ==> wpd t (z + w) = wpd t z`,
  REWRITE_TAC[IN_LATTICE; EXISTS_PAIR_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`t:complex`; `z:complex`; `w:complex`; `c:int`; `d:int`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[wpd] THEN
  MP_TAC(ISPECL [`\x:int#int. (FST x - c,SND x - d)`; `wpdterm t z`]
    USUM_UNIV_BIJECTION) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; PAIR_EQ] THEN
    MESON_TAC[INT_ARITH `a - c:int = b - c <=> a = b`;
              INT_ARITH `(a + c) - c:int = a`];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM; FST; SND; wpdterm;
              LAT_SUB] THEN
  REWRITE_TAC[COMPLEX_RING `(z + w) - u:complex = z - (u - w)`]);;

let HAS_COMPLEX_DERIVATIVE_WP_SHIFT = prove
 (`!t w z. t IN upper_halfplane /\ w IN lattice t /\ ~(z IN lattice t)
           ==> ((\z. wp t (z + w)) has_complex_derivative wpd t (z + w))
               (at z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. wp t (z + w)) = wp t o (\z. z + w)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_MUL_RID] THEN
  MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN CONJ_TAC THENL
   [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[] THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_WP THEN
    ASM_SIMP_TAC[LATTICE_TRANSLATE]]);;

let WP_PERIODIC_GEN = prove
 (`!t w z. t IN upper_halfplane /\ w IN lattice t /\
  ~(--(w / Cx(&2)) IN lattice t) /\
           ~(z IN lattice t)
           ==> wp t (z + w) = wp t z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. wp t (z + w) - wp t z`; `(:complex) DIFF lattice t`]
    HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_CONSTANT) THEN
  ASM_SIMP_TAC[OPEN_LATTICE_COMPLEMENT; CONNECTED_LATTICE_COMPLEMENT;
               IN_DIFF; IN_UNIV] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `Cx(&0) = wpd t (u + w) - wpd t u` SUBST1_TAC THENL
     [ASM_SIMP_TAC[WPD_PERIODIC; COMPLEX_SUB_REFL];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
      ASM_SIMP_TAC[ETA_AX; HAS_COMPLEX_DERIVATIVE_WP_SHIFT;
                   HAS_COMPLEX_DERIVATIVE_WP]];
    DISCH_THEN(X_CHOOSE_TAC `c:complex`)] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `--(w / Cx(&2))` th) THEN MP_TAC(SPEC `z:complex` th)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `--(w / Cx(&2)) + w = --(--(w / Cx(&2)))` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[WP_EVEN] THEN CONV_TAC COMPLEX_RING);;

let WP_PERIODIC_1 = prove
 (`!t z. t IN upper_halfplane /\ ~(z IN lattice t)
  ==> wp t (z + Cx(&1)) = wp t z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC WP_PERIODIC_GEN THEN
  ASM_SIMP_TAC[ONE_IN_LATTICE; HALF_NOT_IN_LATTICE]);;

let WP_PERIODIC_T = prove
 (`!t z. t IN upper_halfplane /\ ~(z IN lattice t) ==> wp t (z + t) = wp t z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC WP_PERIODIC_GEN THEN
  ASM_SIMP_TAC[T_IN_LATTICE; HALF_T_NOT_IN_LATTICE]);;

let PERIODIC_INT_MULTIPLES = prove
 (`!f:complex->complex s w.
        (!z. z IN s ==> z + w IN s /\ z - w IN s /\ f(z + w) = f z)
        ==> !n z. z IN s ==> f(z + Cx(real_of_int n) * w) = f z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!z. z IN s ==> f(z - w) = (f:complex->complex) z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `z - w:complex`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_SIMP_TAC[COMPLEX_RING `(z - w) + w:complex = z`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k z. z IN s
          ==> z + Cx(&k) * w IN s /\ f(z + Cx(&k) * w) = f z /\
              z - Cx(&k) * w IN s /\
              (f:complex->complex)(z - Cx(&k) * w) = f z`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; COMPLEX_SUB_RZERO];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD; COMPLEX_ADD_RDISTRIB;
                COMPLEX_MUL_LID] THEN
    REWRITE_TAC[COMPLEX_RING `z + (a + w):complex = (z + a) + w`;
                COMPLEX_RING `z - (a + w):complex = (z - a) - w`] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `n:int` THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC)
   (SPEC `n:int` INT_IMAGE) THEN
  ASM_SIMP_TAC[int_of_num_th; int_neg_th; CX_NEG; COMPLEX_MUL_LNEG;
               GSYM complex_sub]);;

let WP_PERIODIC = prove
 (`!t z w. t IN upper_halfplane /\ w IN lattice t /\ ~(z IN lattice t)
           ==> wp t (z + w) = wp t z`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `w IN lattice t` THEN
  REWRITE_TAC[IN_LATTICE; EXISTS_PAIR_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[mf_lat] THEN
  MP_TAC(ISPECL [`wp t`; `(:complex) DIFF lattice t`; `Cx(&1)`]
    PERIODIC_INT_MULTIPLES) THEN
  MP_TAC(ISPECL [`wp t`; `(:complex) DIFF lattice t`; `t:complex`]
    PERIODIC_INT_MULTIPLES) THEN
  ASM_SIMP_TAC[ONE_IN_LATTICE; T_IN_LATTICE; WP_PERIODIC_1; WP_PERIODIC_T;
               IN_DIFF; IN_UNIV; LATTICE_TRANSLATE; LATTICE_SUB_TRANSLATE] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `z + Cx(real_of_int m) * t + Cx(real_of_int n) =
    (z + Cx(real_of_int n) * Cx(&1)) + Cx(real_of_int m) * t`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  SUBGOAL_THEN `~(z + Cx(real_of_int n) * Cx(&1) IN lattice t)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LATTICE_TRANSLATE; INT_IN_LATTICE; COMPLEX_MUL_RID];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Laurent expansions at 0 with explicit remainders.                         *)
(* ------------------------------------------------------------------------- *)

let USUMS_DELTA = prove
 (`!a:A c:real^N. ((\x. if x = a then c else vec 0) family_sums c) (:A)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`(:A)`; `{a:A}`; `\x:A. if x = a then c else vec 0:real^N`;
                 `c:real^N`] FAMILY_SUMS_SUPERSET) THEN
  REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_SING] THEN
  ANTS_TAC THENL [SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`{a:A}`; `\x:A. if x = a then c else vec 0:real^N`]
    FAMILY_SUMS_FINITE) THEN
  REWRITE_TAC[FINITE_SING; VSUM_SING]);;

let USUMMABLE_COMPARISON = prove
 (`!s f:A->real^N g:A->real^M c.
        family_summable s g /\ (!x. x IN s ==> norm(f x) <= c * norm(g x))
        ==> family_summable s f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `B:real`) ASSUME_TAC) THEN
  EXISTS_TAC `abs c * B` THEN X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum u (\x. c * norm((g:A->real^M) x))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs c * sum u (\x. norm((g:A->real^M) x))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[SUM_POS_LE; NORM_POS_LE] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

let REAL_DIV_LE_DIV = prove
 (`!a b c d. &0 <= a /\ a <= c /\ &0 < d /\ d <= b ==> a / b <= c / d`,
  REWRITE_TAC[real_div] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LE_INV2] THEN
  REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC);;

let EISENSTEIN_LAT_USUMMABLE = prove
 (`!k t. 3 <= k /\ t IN upper_halfplane
         ==> family_summable (:int#int) (\x. inv(mf_lat t x pow k))`,
  REWRITE_TAC[mf_lat; EISENSTEIN_USUMMABLE]);;

let EISENSTEIN_LAT_USUMS = prove
 (`!k t. 3 <= k /\ t IN upper_halfplane
         ==> ((\x. inv(mf_lat t x pow k)) family_sums (eisenstein_g k t))
              (:int#int)`,
  REWRITE_TAC[mf_lat; EISENSTEIN_USUMS]);;

let EISENSTEIN_ODD = prove
 (`!k t. 3 <= k /\ ODD k /\ t IN upper_halfplane
  ==> eisenstein_g k t = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `eisenstein_g k t = --eisenstein_g k t` MP_TAC THENL
   [ALL_TAC; CONV_TAC COMPLEX_RING] THEN
  REWRITE_TAC[EISENSTEIN_LAT] THEN
  ASM_SIMP_TAC[GSYM USUM_NEG; EISENSTEIN_LAT_USUMMABLE] THEN
  MP_TAC(ISPECL [`\x:int#int. (--FST x,--SND x)`;
                 `\x. inv(mf_lat t x pow k)`] USUM_UNIV_BIJECTION) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; PAIR_EQ; INT_EQ_NEG2] THEN
    MESON_TAC[INT_NEG_NEG];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM; FST; SND; LAT_NEG] THEN
  ASM_REWRITE_TAC[COMPLEX_POW_NEG; GSYM NOT_ODD; COMPLEX_INV_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The termwise expansions.                                                  *)
(* ------------------------------------------------------------------------- *)

let wprem = new_definition
 `wprem t z x =
    (Cx(&6) * mf_lat t x - Cx(&5) * z) /
      ((mf_lat t x - z) pow 2 * mf_lat t x pow 6)`;;

let wpdrem = new_definition
 `wpdrem t z x =
    Cx(&2) * (Cx(&15) * mf_lat t x pow 2 - Cx(&24) * z * mf_lat t x +
              Cx(&10) * z pow 2) /
                ((mf_lat t x - z) pow 3 * mf_lat t x pow 6)`;;

let WP_LAURENT_TERM = prove
 (`!z w. ~(w = Cx(&0)) /\ ~(w = z)
         ==> inv((z - w) pow 2) - inv(w pow 2) =
             (Cx(&2) * z) * inv(w pow 3) +
             (Cx(&3) * z pow 2) * inv(w pow 4) +
             (Cx(&4) * z pow 3) * inv(w pow 5) +
             (Cx(&5) * z pow 4) * inv(w pow 6) +
             z pow 5 * (Cx(&6) * w - Cx(&5) * z) / ((w - z) pow 2 * w pow 6)`,
  CONV_TAC COMPLEX_FIELD);;

let WPD_LAURENT_TERM = prove
 (`!z w. ~(w = Cx(&0)) /\ ~(w = z)
         ==> --Cx(&2) * inv((z - w) pow 3) =
             Cx(&2) * inv(w pow 3) +
             (Cx(&6) * z) * inv(w pow 4) +
             (Cx(&12) * z pow 2) * inv(w pow 5) +
             (Cx(&20) * z pow 3) * inv(w pow 6) +
             z pow 4 * Cx(&2) * (Cx(&15) * w pow 2 - Cx(&24) * z * w +
                                 Cx(&10) * z pow 2) /
                       ((w - z) pow 3 * w pow 6)`,
  CONV_TAC COMPLEX_FIELD);;

let WPREM_BOUND = prove
 (`!z w. &2 * norm z <= norm w
         ==> norm((Cx(&6) * w - Cx(&5) * z) / ((w - z) pow 2 * w pow 6)) <=
             &34 * norm(inv(w pow 7))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `w = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_ZERO; ARITH_EQ; COMPLEX_MUL_RZERO;
                    complex_div; COMPLEX_INV_0; COMPLEX_NORM_0;
                    REAL_MUL_RZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(w:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0]; ALL_TAC] THEN
  SUBGOAL_THEN `norm(w:complex) / &2 <= norm(w - z)` ASSUME_TAC THENL
   [UNDISCH_TAC `&2 * norm(z:complex) <= norm(w:complex)` THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(Cx(&6) * w - Cx(&5) * z) <= &17 / &2 * norm(w:complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(Cx(&6) * w) + norm(Cx(&5) * z)` THEN
    REWRITE_TAC[NORM_ARITH `norm(a - b:real^N) <= norm a + norm b`] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; COMPLEX_NORM_POW;
              COMPLEX_NORM_INV] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&17 / &2 * norm(w:complex)) /
              ((norm w / &2) pow 2 * norm w pow 6)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_DIV_LE_DIV THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < norm(w:complex)` THEN CONV_TAC REAL_FIELD]);;

let WPDREM_BOUND = prove
 (`!z w. &2 * norm z <= norm w
         ==> norm(Cx(&2) * (Cx(&15) * w pow 2 - Cx(&24) * z * w +
                            Cx(&10) * z pow 2) /
                  ((w - z) pow 3 * w pow 6)) <=
             &472 * norm(inv(w pow 7))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `w = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_ZERO; ARITH_EQ; COMPLEX_MUL_RZERO;
                    complex_div; COMPLEX_INV_0; COMPLEX_NORM_0;
                    REAL_MUL_RZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(w:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0]; ALL_TAC] THEN
  SUBGOAL_THEN `norm(w:complex) / &2 <= norm(w - z)` ASSUME_TAC THENL
   [UNDISCH_TAC `&2 * norm(z:complex) <= norm(w:complex)` THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(Cx(&2) * (Cx(&15) * w pow 2 - Cx(&24) * z * w +
                   Cx(&10) * z pow 2)) <= &59 * norm(w:complex) pow 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&2 * (norm(Cx(&15) * w pow 2) + norm(Cx(&24) * z * w) +
                      norm(Cx(&10) * z pow 2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      CONV_TAC NORM_ARITH;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
                REAL_ABS_NUM] THEN
    SUBGOAL_THEN `(&2 * norm(z:complex)) * norm(w:complex) <= norm w * norm w`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&2 * norm(z:complex)) pow 2 <= norm(w:complex) pow 2`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&2) * (Cx(&15) * w pow 2 - Cx(&24) * z * w + Cx(&10) * z pow 2) /
             ((w - z) pow 3 * w pow 6) =
    (Cx(&2) * (Cx(&15) * w pow 2 - Cx(&24) * z * w + Cx(&10) * z pow 2)) /
    ((w - z) pow 3 * w pow 6)`
  SUBST1_TAC THENL [REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; COMPLEX_NORM_POW;
              COMPLEX_NORM_INV] THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&59 * norm(w:complex) pow 2) /
              ((norm w / &2) pow 3 * norm w pow 6)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_DIV_LE_DIV THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < norm(w:complex)` THEN CONV_TAC REAL_FIELD]);;

let INT_PAIR_NZ_MAX = prove
 (`!x:int#int.
        ~(x = (&0,&0))
        ==> &1 <= max (abs(real_of_int(FST x))) (abs(real_of_int(SND x)))`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND] THEN
  REWRITE_TAC[GSYM int_abs_th; GSYM int_max_th; GSYM int_of_num_th;
              GSYM int_le] THEN
  INT_ARITH_TAC);;

let LAT_NEAR_ZERO = prove
 (`!t z x. t IN upper_halfplane /\ ~(x = (&0,&0)) /\
  &2 * norm(z:complex) * eisK t <= &1
           ==> &2 * norm z <= norm(mf_lat t x)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INT_PAIR_NZ_MAX) THEN
  MP_TAC(SPECL [`t:complex`; `x:int#int`] LAT_LOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `eisK t * (&2 * norm(z:complex)) <= eisK t * norm(mf_lat t x)`
  MP_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_LMUL_EQ]]);;

let WPREM_LAT_BOUND = prove
 (`!t z x. t IN upper_halfplane /\ &2 * norm(z:complex) * eisK t <= &1
           ==> norm(wprem t z x) <= &34 * norm(inv(mf_lat t x pow 7))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[wprem] THEN
  ASM_CASES_TAC `x = (&0:int,&0:int)` THENL
   [ASM_REWRITE_TAC[LAT_ZERO; COMPLEX_POW_ZERO; ARITH_EQ; COMPLEX_MUL_RZERO;
                    complex_div; COMPLEX_INV_0; COMPLEX_NORM_0;
                    REAL_MUL_RZERO; REAL_LE_REFL];
    MATCH_MP_TAC WPREM_BOUND THEN MATCH_MP_TAC LAT_NEAR_ZERO THEN
    ASM_REWRITE_TAC[]]);;

let WPDREM_LAT_BOUND = prove
 (`!t z x. t IN upper_halfplane /\ &2 * norm(z:complex) * eisK t <= &1
           ==> norm(wpdrem t z x) <= &472 * norm(inv(mf_lat t x pow 7))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[wpdrem] THEN
  ASM_CASES_TAC `x = (&0:int,&0:int)` THENL
   [ASM_REWRITE_TAC[LAT_ZERO; COMPLEX_POW_ZERO; ARITH_EQ; COMPLEX_MUL_RZERO;
                    complex_div; COMPLEX_INV_0; COMPLEX_NORM_0;
                    REAL_MUL_RZERO; REAL_LE_REFL];
    MATCH_MP_TAC WPDREM_BOUND THEN MATCH_MP_TAC LAT_NEAR_ZERO THEN
    ASM_REWRITE_TAC[]]);;

let WPREM_USUMMABLE = prove
 (`!t z. t IN upper_halfplane /\ &2 * norm(z:complex) * eisK t <= &1
         ==> family_summable (:int#int) (wprem t z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:int#int)`; `wprem t z`; `\x. inv(mf_lat t x pow 7)`; `&34`]
    USUMMABLE_COMPARISON) THEN
  ASM_SIMP_TAC[EISENSTEIN_LAT_USUMMABLE; ARITH; WPREM_LAT_BOUND]);;

let WPDREM_USUMMABLE = prove
 (`!t z. t IN upper_halfplane /\ &2 * norm(z:complex) * eisK t <= &1
         ==> family_summable (:int#int) (wpdrem t z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:int#int)`; `wpdrem t z`; `\x. inv(mf_lat t x pow 7)`;
    `&472`]
    USUMMABLE_COMPARISON) THEN
  ASM_SIMP_TAC[EISENSTEIN_LAT_USUMMABLE; ARITH; WPDREM_LAT_BOUND]);;

let WPTERM_LAURENT = prove
 (`!t z x. t IN upper_halfplane /\ ~(z = Cx(&0)) /\ &2 * norm z * eisK t <= &1
           ==> wpterm t z x =
               (if x = (&0,&0) then inv(z pow 2) else Cx(&0)) +
               (Cx(&2) * z) * inv(mf_lat t x pow 3) +
               (Cx(&3) * z pow 2) * inv(mf_lat t x pow 4) +
               (Cx(&4) * z pow 3) * inv(mf_lat t x pow 5) +
               (Cx(&5) * z pow 4) * inv(mf_lat t x pow 6) +
               z pow 5 * wprem t z x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[wpterm; wprem] THEN
  ASM_CASES_TAC `x = (&0:int,&0:int)` THENL
   [ASM_REWRITE_TAC[LAT_ZERO; COMPLEX_POW_ZERO; ARITH_EQ; COMPLEX_MUL_RZERO;
                    complex_div; COMPLEX_INV_0; COMPLEX_SUB_RZERO] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_ADD_LID] THEN
  MATCH_MP_TAC WP_LAURENT_TERM THEN ASM_SIMP_TAC[LAT_EQ_0] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`; `x:int#int`] LAT_NEAR_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(z = Cx(&0))` THEN REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
  MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN REAL_ARITH_TAC);;

let WPDTERM_LAURENT = prove
 (`!t z x. t IN upper_halfplane /\ ~(z = Cx(&0)) /\ &2 * norm z * eisK t <= &1
           ==> wpdterm t z x =
               (if x = (&0,&0) then --Cx(&2) * inv(z pow 3) else Cx(&0)) +
               Cx(&2) * inv(mf_lat t x pow 3) +
               (Cx(&6) * z) * inv(mf_lat t x pow 4) +
               (Cx(&12) * z pow 2) * inv(mf_lat t x pow 5) +
               (Cx(&20) * z pow 3) * inv(mf_lat t x pow 6) +
               z pow 4 * wpdrem t z x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[wpdterm; wpdrem] THEN
  ASM_CASES_TAC `x = (&0:int,&0:int)` THENL
   [ASM_REWRITE_TAC[LAT_ZERO; COMPLEX_POW_ZERO; ARITH_EQ; COMPLEX_MUL_RZERO;
                    complex_div; COMPLEX_INV_0; COMPLEX_SUB_RZERO] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_ADD_LID] THEN
  MATCH_MP_TAC WPD_LAURENT_TERM THEN ASM_SIMP_TAC[LAT_EQ_0] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`; `x:int#int`] LAT_NEAR_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(z = Cx(&0))` THEN REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
  MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Summing the expansions.                                                   *)
(* ------------------------------------------------------------------------- *)

let WP_LAURENT_EQ = prove
 (`!t z. t IN upper_halfplane /\ ~(z = Cx(&0)) /\ &2 * norm z * eisK t <= &1
         ==> wp t z = inv(z pow 2) + (Cx(&2) * z) * eisenstein_g 3 t +
                      (Cx(&3) * z pow 2) * eisenstein_g 4 t +
                      (Cx(&4) * z pow 3) * eisenstein_g 5 t +
                      (Cx(&5) * z pow 4) * eisenstein_g 6 t +
                      z pow 5 * family_sum (:int#int) (wprem t z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[wp] THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC
   `\x. (if x = (&0,&0) then inv(z pow 2) else Cx(&0)) +
        (Cx(&2) * z) * inv(mf_lat t x pow 3) +
        (Cx(&3) * z pow 2) * inv(mf_lat t x pow 4) +
        (Cx(&4) * z pow 3) * inv(mf_lat t x pow 5) +
        (Cx(&5) * z pow 4) * inv(mf_lat t x pow 6) +
        z pow 5 * wprem t z x` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_UNIV] THEN GEN_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC WPTERM_LAURENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC FAMILY_SUMS_ADD THEN CONJ_TAC) THEN
  TRY(MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL) THEN
  ASM_SIMP_TAC[EISENSTEIN_LAT_USUMS; ARITH; USUMS_USUM; ETA_AX;
               WPREM_USUMMABLE] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; USUMS_DELTA]);;

let WPD_LAURENT_EQ = prove
 (`!t z. t IN upper_halfplane /\ ~(z = Cx(&0)) /\ &2 * norm z * eisK t <= &1
         ==> wpd t z = --Cx(&2) * inv(z pow 3) + Cx(&2) * eisenstein_g 3 t +
                       (Cx(&6) * z) * eisenstein_g 4 t +
                       (Cx(&12) * z pow 2) * eisenstein_g 5 t +
                       (Cx(&20) * z pow 3) * eisenstein_g 6 t +
                       z pow 4 * family_sum (:int#int) (wpdrem t z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[wpd] THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC
   `\x. (if x = (&0,&0) then --Cx(&2) * inv(z pow 3) else Cx(&0)) +
        Cx(&2) * inv(mf_lat t x pow 3) +
        (Cx(&6) * z) * inv(mf_lat t x pow 4) +
        (Cx(&12) * z pow 2) * inv(mf_lat t x pow 5) +
        (Cx(&20) * z pow 3) * inv(mf_lat t x pow 6) +
        z pow 4 * wpdrem t z x` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_UNIV] THEN GEN_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC WPDTERM_LAURENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC FAMILY_SUMS_ADD THEN CONJ_TAC) THEN
  TRY(MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL) THEN
  ASM_SIMP_TAC[EISENSTEIN_LAT_USUMS; ARITH; USUMS_USUM; ETA_AX;
               WPDREM_USUMMABLE] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; USUMS_DELTA]);;

let WP_LAURENT = prove
 (`!t. t IN upper_halfplane
       ==> ?C. !z. ~(z = Cx(&0)) /\ &2 * norm z * eisK t <= &1
                   ==> norm(wp t z - inv(z pow 2) -
                            Cx(&3) * eisenstein_g 4 t * z pow 2 -
                            Cx(&5) * eisenstein_g 6 t * z pow 4) <=
                       C * norm z pow 5`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`7`; `t:complex`] EISENSTEIN_LAT_USUMMABLE) THEN
  ASM_REWRITE_TAC[ARITH; FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  EXISTS_TAC `&34 * B` THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[WP_LAURENT_EQ; EISENSTEIN_ODD; ARITH] THEN
  MATCH_MP_TAC(MESON[]
   `!a b c. a:complex = b /\ norm b <= c ==> norm a <= c`) THEN
  EXISTS_TAC `z pow 5 * family_sum (:int#int) (wprem t z)` THEN
  CONJ_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
  MATCH_MP_TAC USUM_NORM_LE THEN ASM_SIMP_TAC[WPREM_USUMMABLE] THEN
  X_GEN_TAC `u:int#int->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum u (\x. &34 * norm(inv(mf_lat t x pow 7)))` THEN
  ASM_SIMP_TAC[SUM_LE; WPREM_LAT_BOUND; SUM_LMUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POS; SUBSET_UNIV]);;

let WPD_LAURENT = prove
 (`!t. t IN upper_halfplane
       ==> ?C. !z. ~(z = Cx(&0)) /\ &2 * norm z * eisK t <= &1
                   ==> norm(wpd t z + Cx(&2) * inv(z pow 3) -
                            Cx(&6) * eisenstein_g 4 t * z -
                            Cx(&20) * eisenstein_g 6 t * z pow 3) <=
                       C * norm z pow 4`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`7`; `t:complex`] EISENSTEIN_LAT_USUMMABLE) THEN
  ASM_REWRITE_TAC[ARITH; FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  EXISTS_TAC `&472 * B` THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[WPD_LAURENT_EQ; EISENSTEIN_ODD; ARITH] THEN
  MATCH_MP_TAC(MESON[]
   `!a b c. a:complex = b /\ norm b <= c ==> norm a <= c`) THEN
  EXISTS_TAC `z pow 4 * family_sum (:int#int) (wpdrem t z)` THEN
  CONJ_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
  MATCH_MP_TAC USUM_NORM_LE THEN ASM_SIMP_TAC[WPDREM_USUMMABLE] THEN
  X_GEN_TAC `u:int#int->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum u (\x. &472 * norm(inv(mf_lat t x pow 7)))` THEN
  ASM_SIMP_TAC[SUM_LE; WPDREM_LAT_BOUND; SUM_LMUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POS; SUBSET_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* The differential equation wp'^2 = 4 wp^3 - g2 wp - g3.                    *)
(* ------------------------------------------------------------------------- *)

let wg2 = new_definition
 `wg2 t = Cx(&60) * eisenstein_g 4 t`;;

let wg3 = new_definition
 `wg3 t = Cx(&140) * eisenstein_g 6 t`;;

let wpode = new_definition
 `wpode t z = wpd t z pow 2 - Cx(&4) * wp t z pow 3 + wg2 t * wp t z + wg3 t`;;

let wpext = new_definition
 `wpext t z = if z IN lattice t then Cx(&0) else wpode t z`;;

let ZERO_IN_LATTICE = prove
 (`!t. Cx(&0) IN lattice t`,
  GEN_TAC THEN REWRITE_TAC[IN_LATTICE] THEN EXISTS_TAC `(&0:int,&0:int)` THEN
  REWRITE_TAC[LAT_ZERO]);;

let LATTICE_NEAR = prove
 (`!t z w. t IN upper_halfplane /\ z IN lattice t /\ w IN lattice t /\
           norm(z - w) < inv(eisK t)
           ==> z = w`,
  REWRITE_TAC[IN_LATTICE] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC LAT_SEPARATED THEN EXISTS_TAC `t:complex` THEN
  ASM_REWRITE_TAC[]);;

let NEAR_ZERO_NOT_IN_LATTICE = prove
 (`!t z. t IN upper_halfplane /\ ~(z = Cx(&0)) /\ norm z < inv(eisK t)
         ==> ~(z IN lattice t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`; `Cx(&0)`] LATTICE_NEAR) THEN
  ASM_REWRITE_TAC[ZERO_IN_LATTICE; COMPLEX_SUB_RZERO]);;

let REAL_LT_INV_2K = prove
 (`!x k. &0 < k ==> (x < inv(&2 * k) <=> &2 * x * k < &1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 * x * k = x * (&2 * k)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * k` ASSUME_TAC THENL
    [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ] THEN
    REWRITE_TAC[real_div; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The combination wpode tends to 0 at 0.                                    *)
(* ------------------------------------------------------------------------- *)

let WPODE_LIM_0 = prove
 (`!t. t IN upper_halfplane ==> (wpode t --> Cx(&0)) (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C1:real` o MATCH_MP WP_LAURENT) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C2:real` o MATCH_MP WPD_LAURENT) THEN
  ABBREV_TAC
   `u = \z. (wp t z - inv(z pow 2) - Cx(&3) * eisenstein_g 4 t * z pow 2 -
             Cx(&5) * eisenstein_g 6 t * z pow 4) / z pow 5` THEN
  ABBREV_TAC
   `v = \z. (wpd t z + Cx(&2) * inv(z pow 3) -
             Cx(&6) * eisenstein_g 4 t * z -
             Cx(&20) * eisenstein_g 6 t * z pow 3) / z pow 4` THEN
  SUBGOAL_THEN
   `!z. ~(z = Cx(&0)) /\ norm z < inv(&2 * eisK t)
        ==> norm((u:complex->complex) z) <= C1 /\
            norm((v:complex->complex) z) <= C2`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN ASM_SIMP_TAC[REAL_LT_INV_2K] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&2 * norm(z:complex) * eisK t <= &1` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < norm(z:complex) pow 5 /\ &0 < norm(z:complex) pow 4`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN
      ASM_REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0];
      ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["u"; "v"] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\z. z * (u:complex->complex) z) --> Cx(&0)) (at (Cx(&0))) /\
    ((\z. z * (v:complex->complex) z) --> Cx(&0)) (at (Cx(&0)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LIM_NULL_COMPLEX_RMUL_BOUNDED THENL
     [EXISTS_TAC `C1:real`; EXISTS_TAC `C2:real`] THEN
    REWRITE_TAC[LIM_AT_ID; EVENTUALLY_AT; dist; COMPLEX_SUB_RZERO] THEN
    EXISTS_TAC `inv(&2 * eisK t)` THEN
    ASM_SIMP_TAC[REAL_LT_INV; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH] THEN
    REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_AT THEN
  EXISTS_TAC
   `\z. --(Cx(&4) * (z * v z)) - Cx(&12) * (z * u z) +
        (Cx(&6) * eisenstein_g 4 t * z + Cx(&20) * eisenstein_g 6 t * z pow 3 +
         z pow 3 * (z * v z)) pow 2 -
        Cx(&12) * (Cx(&3) * eisenstein_g 4 t * z +
                   Cx(&5) * eisenstein_g 6 t * z pow 3 +
                   z pow 3 * (z * u z)) pow 2 +
        (Cx(&60) * eisenstein_g 4 t) *
        (z * (Cx(&3) * eisenstein_g 4 t * z +
              Cx(&5) * eisenstein_g 6 t * z pow 3 +
              z pow 3 * (z * u z))) -
        Cx(&4) * (z pow 3 * (Cx(&3) * eisenstein_g 4 t * z +
                             Cx(&5) * eisenstein_g 6 t * z pow 3 +
                             z pow 3 * (z * u z)) pow 3)` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[dist; COMPLEX_SUB_RZERO; NORM_POS_LT; COMPLEX_VEC_0] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `wp t z = inv(z pow 2) + Cx(&3) * eisenstein_g 4 t * z pow 2 +
               Cx(&5) * eisenstein_g 6 t * z pow 4 + z pow 5 * u z /\
      wpd t z = --Cx(&2) * inv(z pow 3) + Cx(&6) * eisenstein_g 4 t * z +
                Cx(&20) * eisenstein_g 6 t * z pow 3 + z pow 4 * v z`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["u"; "v"] THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ASM_REWRITE_TAC[wpode; wg2; wg3] THEN
      UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  REPEAT(FIRST
   [FIRST_ASSUM MATCH_ACCEPT_TAC;
    MATCH_ACCEPT_TAC LIM_AT_ID;
    MATCH_MP_TAC LIM_NULL_COMPLEX_ADD THEN CONJ_TAC;
    MATCH_MP_TAC LIM_NULL_COMPLEX_SUB THEN CONJ_TAC;
    MATCH_MP_TAC LIM_NULL_COMPLEX_NEG;
    MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL;
    MATCH_MP_TAC LIM_NULL_COMPLEX_POW THEN REWRITE_TAC[ARITH_EQ];
    MATCH_MP_TAC LIM_NULL_COMPLEX_MUL THEN CONJ_TAC]));;

(* ------------------------------------------------------------------------- *)
(* A doubly periodic function, holomorphic off the lattice and continuous at *)
(* 0, is constant.                                                           *)
(* ------------------------------------------------------------------------- *)

let LATTICE_FUNDAMENTAL = prove
 (`!t z. t IN upper_halfplane
         ==> ?p w. p IN {a + b | a IN segment[Cx(&0),Cx(&1)] /\
                                 b IN segment[Cx(&0),t]} /\
                   w IN lattice t /\ z = p + w`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `y = Im z / Im t` THEN
  ABBREV_TAC `x = Re z - y * Re t` THEN
  MAP_EVERY EXISTS_TAC
   [`Cx(x - floor x) + Cx(y - floor y) * t`;
    `mf_lat t (int_of_real(floor y),int_of_real(floor x))`] THEN
  REWRITE_TAC[LAT_IN_LATTICE] THEN
  SIMP_TAC[mf_lat; REAL_OF_INT_OF_REAL; FLOOR] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`Cx(x - floor x)`; `Cx(y - floor y) * t`] THEN
    REWRITE_TAC[IN_SEGMENT; COMPLEX_CMUL] THEN CONJ_TAC THENL
     [EXISTS_TAC `x - floor x`; EXISTS_TAC `y - floor y`] THEN
    MP_TAC(SPEC `x:real` FLOOR) THEN MP_TAC(SPEC `y:real` FLOOR) THEN
    REPEAT STRIP_TAC THEN TRY ASM_REAL_ARITH_TAC THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX;
                IM_CX] THEN
    MAP_EVERY EXPAND_TAC ["x"; "y"] THEN
    SUBGOAL_THEN `~(Im t = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]]);;

let ELLIPTIC_CONSTANT = prove
 (`!f t. t IN upper_halfplane /\
         (!z w. w IN lattice t ==> f(z + w) = f z) /\
         f holomorphic_on ((:complex) DIFF lattice t) /\
         f continuous (at (Cx(&0)))
         ==> !z. f z = f(Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  SUBGOAL_THEN
   `!z. ~(z IN lattice t) ==> ?f'. (f has_complex_derivative f') (at z)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `f holomorphic_on ((:complex) DIFF lattice t)` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_LATTICE_COMPLEMENT; IN_DIFF;
                 IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:complex. (f:complex->complex) continuous (at z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN ASM_CASES_TAC `z IN lattice t` THENL
     [ALL_TAC; ASM_MESON_TAC[HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT]] THEN
    SUBGOAL_THEN `f = (f:complex->complex) o (\w. w - z)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `w:complex` THEN
      FIRST_ASSUM(MP_TAC o SPECL [`w - z:complex`; `z:complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_RING `(w - z) + z:complex = w`] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN
    SIMP_TAC[CONTINUOUS_SUB; CONTINUOUS_AT_ID; CONTINUOUS_CONST] THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:complex->complex) holomorphic_on (:complex)`
    ASSUME_TAC THENL
   [SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UNIV; IN_UNIV] THEN
    X_GEN_TAC `z:complex` THEN ASM_CASES_TAC `z IN lattice t` THENL
     [ALL_TAC; ASM_MESON_TAC[]] THEN
    MP_TAC(ISPECL [`f:complex->complex`; `ball(z:complex,inv(eisK t))`;
                   `{z:complex}`] NO_ISOLATED_SINGULARITY) THEN
    REWRITE_TAC[OPEN_BALL; FINITE_SING] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `open(ball(z:complex,inv(eisK t)) DIFF {z})`
      ASSUME_TAC THENL
       [SIMP_TAC[OPEN_DIFF; OPEN_BALL; CLOSED_SING]; ALL_TAC] THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN; IN_DIFF; IN_BALL; IN_SING] THEN
      X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(w IN lattice t)` (fun th -> ASM_MESON_TAC[th]) THEN
      DISCH_TAC THEN UNDISCH_TAC `~(w:complex = z)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC LATTICE_NEAR THEN EXISTS_TAC `t:complex` THEN
      ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
      ASM_REWRITE_TAC[GSYM dist];
      SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_BALL] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[CENTRE_IN_BALL; REAL_LT_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `bounded(IMAGE (f:complex->complex) (:complex))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BOUNDED_SUBSET THEN
    EXISTS_TAC `IMAGE (f:complex->complex)
                  {a + b | a IN segment[Cx(&0),Cx(&1)] /\
                           b IN segment[Cx(&0),t]}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN
      MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
      SIMP_TAC[COMPACT_SUMS; COMPACT_SEGMENT] THEN
      MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
      X_GEN_TAC `z:complex` THEN
      FIRST_ASSUM(MP_TAC o SPEC `z:complex` o MATCH_MP
        LATTICE_FUNDAMENTAL) THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:complex->complex` LIOUVILLE_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The differential equation.                                                *)
(* ------------------------------------------------------------------------- *)

let WPODE_PERIODIC = prove
 (`!t z w. t IN upper_halfplane /\ w IN lattice t /\ ~(z IN lattice t)
           ==> wpode t (z + w) = wpode t z`,
  SIMP_TAC[wpode; WP_PERIODIC; WPD_PERIODIC]);;

let WPEXT_PERIODIC = prove
 (`!t z w. t IN upper_halfplane /\ w IN lattice t
  ==> wpext t (z + w) = wpext t z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[wpext] THEN
  ASM_SIMP_TAC[LATTICE_TRANSLATE] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[WPODE_PERIODIC]);;

let WPODE_HOLOMORPHIC = prove
 (`!t. t IN upper_halfplane
  ==> (wpode t) holomorphic_on ((:complex) DIFF lattice t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `wpode t = \z. wpd t z pow 2 - Cx(&4) * wp t z pow 3 + wg2 t * wp t z +
                  wg3 t`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; wpode]; ALL_TAC] THEN
  REPEAT(FIRST
   [MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC;
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC;
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC;
    MATCH_MP_TAC HOLOMORPHIC_ON_POW]) THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; ETA_AX; WP_HOLOMORPHIC;
               WPD_HOLOMORPHIC]);;

let WPEXT_CONTINUOUS_AT_0 = prove
 (`!t. t IN upper_halfplane ==> (wpext t) continuous (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  REWRITE_TAC[CONTINUOUS_AT] THEN
  SUBGOAL_THEN `wpext t (Cx(&0)) = Cx(&0)` SUBST1_TAC THENL
   [REWRITE_TAC[wpext; ZERO_IN_LATTICE]; ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_AT THEN
  MAP_EVERY EXISTS_TAC [`wpode t`; `inv(eisK t)`] THEN
  ASM_SIMP_TAC[WPODE_LIM_0; REAL_LT_INV] THEN
  X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[dist; COMPLEX_SUB_RZERO; NORM_POS_LT; COMPLEX_VEC_0] THEN
  STRIP_TAC THEN REWRITE_TAC[wpext] THEN
  SUBGOAL_THEN `~(z IN lattice t)` (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC NEAR_ZERO_NOT_IN_LATTICE THEN ASM_REWRITE_TAC[]);;

let WPEXT_ZERO = prove
 (`!t z. t IN upper_halfplane ==> wpext t z = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`wpext t`; `t:complex`] ELLIPTIC_CONSTANT) THEN
  ASM_SIMP_TAC[WPEXT_PERIODIC; WPEXT_CONTINUOUS_AT_0] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN EXISTS_TAC `wpode t` THEN
    ASM_SIMP_TAC[WPODE_HOLOMORPHIC; IN_DIFF; IN_UNIV; wpext];
    DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN
    REWRITE_TAC[wpext; ZERO_IN_LATTICE]]);;

let WEIERSTRASS_ODE = prove
 (`!t z. t IN upper_halfplane /\ ~(z IN lattice t)
         ==> wpd t z pow 2 = Cx(&4) * wp t z pow 3 - wg2 t * wp t z - wg3 t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`] WPEXT_ZERO) THEN
  ASM_REWRITE_TAC[wpext; wpode] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The invariants in terms of E_4, E_6, and the discriminant.                *)
(* ------------------------------------------------------------------------- *)

let WG2_EISNORM = prove
 (`!t. t IN upper_halfplane
       ==> wg2 t = Cx(&4 / &3 * pi pow 4) * eisenstein_e 4 t`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[wg2; EISENSTEIN_E_EISENSTEIN_G; ARITH; ZETA_4] THEN
  REWRITE_TAC[CX_MUL; CX_DIV; CX_POW] THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

let WG3_EISNORM = prove
 (`!t. t IN upper_halfplane
       ==> wg3 t = Cx(&8 / &27 * pi pow 6) * eisenstein_e 6 t`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[wg3; EISENSTEIN_E_EISENSTEIN_G; ARITH; ZETA_6] THEN
  REWRITE_TAC[CX_MUL; CX_DIV; CX_POW] THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

let WEIERSTRASS_DISCRIMINANT = prove
 (`!t. t IN upper_halfplane
       ==> wg2 t pow 3 - Cx(&27) * wg3 t pow 2 =
           Cx((&2 * pi) pow 12) * modular_discriminant t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
  ASM_SIMP_TAC[WG2_EISNORM; WG3_EISNORM; CX_MUL; CX_DIV; CX_POW] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* wp takes every value, so every point of y^2 = 4 x^3 - g2 x - g3 is        *)
(* (wp z, wp' z).                                                            *)
(* ------------------------------------------------------------------------- *)

let WPD_ODD = prove
 (`!t z. t IN upper_halfplane ==> wpd t (--z) = --wpd t z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[wpd] THEN
  ASM_SIMP_TAC[GSYM USUM_NEG; WPDTERM_USUMMABLE] THEN
  MP_TAC(ISPECL [`\x:int#int. (--FST x,--SND x)`; `\x. --wpdterm t z x`]
    USUM_UNIV_BIJECTION) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; PAIR_EQ; INT_EQ_NEG2] THEN
    MESON_TAC[INT_NEG_NEG];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM; FST; SND; wpdterm;
              LAT_NEG] THEN
  REWRITE_TAC[COMPLEX_RING `--z - w:complex = --(z - --w)`; COMPLEX_POW_NEG;
              ARITH; COMPLEX_INV_NEG] THEN
  CONV_TAC COMPLEX_RING);;

let WP_SUB_INV_LIM_0 = prove
 (`!t. t IN upper_halfplane
  ==> ((\z. wp t z - inv(z pow 2)) --> Cx(&0)) (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C1:real` o MATCH_MP WP_LAURENT) THEN
  ABBREV_TAC
   `u = \z. (wp t z - inv(z pow 2) - Cx(&3) * eisenstein_g 4 t * z pow 2 -
             Cx(&5) * eisenstein_g 6 t * z pow 4) / z pow 5` THEN
  SUBGOAL_THEN `((\z. z * (u:complex->complex) z) --> Cx(&0)) (at (Cx(&0)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LIM_NULL_COMPLEX_RMUL_BOUNDED THEN EXISTS_TAC `C1:real` THEN
    REWRITE_TAC[LIM_AT_ID; EVENTUALLY_AT; dist; COMPLEX_SUB_RZERO] THEN
    EXISTS_TAC `inv(&2 * eisK t)` THEN
    ASM_SIMP_TAC[REAL_LT_INV; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH] THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0] THEN
    ASM_SIMP_TAC[REAL_LT_INV_2K] THEN STRIP_TAC THEN TRY DISJ2_TAC THEN
    SUBGOAL_THEN `&2 * norm(z:complex) * eisK t <= &1` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < norm(z:complex) pow 5` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[NORM_POS_LT;
       COMPLEX_VEC_0];
      ALL_TAC] THEN
    EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_AT THEN
  EXISTS_TAC
   `\z. Cx(&3) * eisenstein_g 4 t * z pow 2 +
        Cx(&5) * eisenstein_g 6 t * z pow 4 + z pow 4 * (z * u z)` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[dist; COMPLEX_SUB_RZERO; NORM_POS_LT; COMPLEX_VEC_0] THEN
    STRIP_TAC THEN EXPAND_TAC "u" THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REPEAT(FIRST
   [FIRST_ASSUM MATCH_ACCEPT_TAC;
    MATCH_ACCEPT_TAC LIM_AT_ID;
    MATCH_MP_TAC LIM_NULL_COMPLEX_ADD THEN CONJ_TAC;
    MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL;
    MATCH_MP_TAC LIM_NULL_COMPLEX_POW THEN REWRITE_TAC[ARITH_EQ];
    MATCH_MP_TAC LIM_NULL_COMPLEX_MUL THEN CONJ_TAC]));;

let WP_INV_LIM_0 = prove
 (`!t c. t IN upper_halfplane
  ==> ((\z. inv(wp t z - c)) --> Cx(&0)) (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WP_SUB_INV_LIM_0) THEN
  SUBGOAL_THEN `((\z. z pow 2) --> Cx(&0)) (at (Cx(&0)))` ASSUME_TAC THENL
   [MATCH_MP_TAC LIM_NULL_COMPLEX_POW THEN REWRITE_TAC[LIM_AT_ID; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\z. Cx(&1) + z pow 2 * ((wp t z - inv(z pow 2)) - c)) --> Cx(&1))
    (at (Cx(&0)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `Cx(&1) = Cx(&1) + Cx(&0) * (Cx(&0) - c)`
     (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC[LIM_CONST] THEN
    MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LIM_SUB THEN ASM_REWRITE_TAC[LIM_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_AT THEN
  EXISTS_TAC
   `\z. z pow 2 / (Cx(&1) + z pow 2 * ((wp t z - inv(z pow 2)) - c))` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[dist; COMPLEX_SUB_RZERO; NORM_POS_LT; COMPLEX_VEC_0] THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `Cx(&1) + z pow 2 * ((wp t z - inv(z pow 2)) - c) =
      z pow 2 * (wp t z - c)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
    REWRITE_TAC[complex_div; COMPLEX_INV_MUL; COMPLEX_MUL_ASSOC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RINV; COMPLEX_POW_EQ_0; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&0) = Cx(&0) / Cx(&1)`
   (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL
   [REWRITE_TAC[COMPLEX_DIV_1]; ALL_TAC] THEN
  MATCH_MP_TAC LIM_COMPLEX_DIV THEN
  ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]);;

let WP_SURJECTIVE = prove
 (`!t c. t IN upper_halfplane ==> ?z. ~(z IN lattice t) /\ wp t z = c`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  REFUTE_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(~p /\ q) <=> ~p ==> ~q`]) THEN
  MP_TAC(ISPECL [`\z. if z IN lattice t then Cx(&0) else inv(wp t z - c)`;
                 `t:complex`] ELLIPTIC_CONSTANT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LATTICE_TRANSLATE] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[WP_PERIODIC];
      MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
      EXISTS_TAC `\z. inv(wp t z - c)` THEN SIMP_TAC[IN_DIFF; IN_UNIV] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
      ASM_SIMP_TAC[IN_DIFF; IN_UNIV; COMPLEX_SUB_0] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
      ASM_SIMP_TAC[ETA_AX; WP_HOLOMORPHIC; HOLOMORPHIC_ON_CONST];
      REWRITE_TAC[CONTINUOUS_AT; ZERO_IN_LATTICE] THEN
      MATCH_MP_TAC LIM_TRANSFORM_AT THEN
      MAP_EVERY EXISTS_TAC [`\z. inv(wp t z - c)`; `inv(eisK t)`] THEN
      ASM_SIMP_TAC[WP_INV_LIM_0; REAL_LT_INV] THEN
      X_GEN_TAC `z:complex` THEN
      REWRITE_TAC[dist; COMPLEX_SUB_RZERO; NORM_POS_LT; COMPLEX_VEC_0] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `~(z IN lattice t)` (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC NEAR_ZERO_NOT_IN_LATTICE THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `--(Cx(&1) / Cx(&2))`) THEN
    ASM_SIMP_TAC[HALF_NOT_IN_LATTICE; ZERO_IN_LATTICE; COMPLEX_INV_EQ_0;
                 COMPLEX_SUB_0]]);;

(* ------------------------------------------------------------------------- *)
(* The j-invariant, and every complex elliptic curve is parametrized by wp.  *)
(* ------------------------------------------------------------------------- *)

let WEIERSTRASS_DISCRIMINANT_NZ = prove
 (`!t. t IN upper_halfplane
  ==> ~(wg2 t pow 3 - Cx(&27) * wg3 t pow 2 = Cx(&0))`,
  SIMP_TAC[WEIERSTRASS_DISCRIMINANT; COMPLEX_ENTIRE;
           MODULAR_DISCRIMINANT_NONZERO; CX_INJ;
           REAL_POW_EQ_0; REAL_ENTIRE; PI_NZ; REAL_OF_NUM_EQ; ARITH_EQ]);;

let JINV_WEIERSTRASS = prove
 (`!t. t IN upper_halfplane
       ==> klein_j t = Cx(&1728) * wg2 t pow 3 /
                    (wg2 t pow 3 - Cx(&27) * wg3 t pow 2)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[WEIERSTRASS_DISCRIMINANT] THEN
  ASM_SIMP_TAC[klein_j; WG2_EISNORM; CX_MUL; CX_DIV; CX_POW] THEN
  MP_TAC(SPEC `t:complex` MODULAR_DISCRIMINANT_NONZERO) THEN MP_TAC PI_NZ THEN
  REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;
the_interface := mf_weierstrass_saved_interface;;
