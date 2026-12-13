(* ========================================================================= *)
(* The Weierstrass zeta function: the weight-one Eisenstein series           *)
(* with a character is to be built through the Weierstrass zeta function and *)
(* E_2, as weight 2 was built through wp and E_2 (mf_eis2.ml). For t in the  *)
(* upper half-plane,                                                         *)
(*                                                                           *)
(*   wzeta t z = sum_x (1/(z - x) + 1/x + z/x^2)                             *)
(*                                                                           *)
(* over the points x of the lattice Z t + Z, an absolutely convergent        *)
(* unordered sum over Z^2 (WZETA_USUMS). It is holomorphic off the lattice   *)
(* with derivative -wp t (HAS_COMPLEX_DERIVATIVE_WZETA), odd (WZETA_ODD),    *)
(* and for A in SL2(Z) (WZETA_MOEBIUS)                                       *)
(*                                                                           *)
(*   wzeta (A t) (z / j(A,t)) = j(A,t) wzeta t z.                            *)
(*                                                                           *)
(* For w in the lattice, wzeta t (z + w) - wzeta t z does not depend on z    *)
(* off the lattice (WZETA_QUASI), so the quasi-periods of 1 and t are        *)
(* 2 wzeta t (1/2) and 2 wzeta t (t/2) (WZETA_PERIODIC_1, WZETA_PERIODIC_T). *)
(*                                                                           *)
(*   wzterm, wzeta, WZ_TERM_BOUND, WZTERM_UNIFORM_BOUND,                     *)
(*   WZTERM_USUMMABLE, WZETA_USUMS.                                          *)
(*                                                                           *)
(*   HAS_COMPLEX_DERIVATIVE_WZTERM, HAS_COMPLEX_DERIVATIVE_WZETA,            *)
(*   WZETA_HOLOMORPHIC, WZETA_ODD, WZETA_MOEBIUS.                            *)
(*                                                                           *)
(*   HAS_COMPLEX_DERIVATIVE_WZETA_SHIFT, WZETA_QUASI, WZETA_PERIODIC_GEN,    *)
(*   WZETA_PERIODIC_1, WZETA_PERIODIC_T.                                     *)
(*                                                                           *)
(* Proofs. As for wp in mf_weierstrass.ml: each term is z^2/(x^2 (z - x)),   *)
(* bounded by 2 |z|^2/|x|^3 for |x| >= 2 |z|, so USUMMABLE_SHELL_BOUND gives *)
(* the absolute convergence, and the shell series with                       *)
(* SERIES_AND_DERIVATIVE_COMPARISON the derivative. Reindexing by x -> -x    *)
(* and by x -> x A (LAT_MOEBIUS, ROWMUL_BIJECTION) gives the symmetries; a   *)
(* function with derivative 0 on the connected complement of the lattice is  *)
(* constant.                                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 14 theorems of this file are kept.  *)

needs "FLT/mf_eis2.ml";;
let mf_wzeta_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Weierstrass zeta function of the lattice Z t + Z: wzeta t z = sum_x   *)
(* (1/(z - x) + 1/x + z/x^2) over the lattice points x = lat t (m,n), an     *)
(* unordered sum over Z^2 (the term at (0,0) is 1/z, since inv(0) = 0). Each *)
(* term is z^2/(x^2 (z - x)), at most 2 |z|^2/|x|^3 for |x| >= 2 |z|         *)
(* (WZ_TERM_BOUND), so the sum converges absolutely and uniformly on bounded *)
(* sets.                                                                     *)
(* ------------------------------------------------------------------------- *)

let wzterm = new_definition
 `wzterm t z (x:int#int) =
    inv(z - mf_lat t x) + inv(mf_lat t x) + z * inv(mf_lat t x pow 2)`;;

let wzeta = new_definition
 `wzeta t z = family_sum (:int#int) (wzterm t z)`;;

let WZ_TERM_BOUND = prove
 (`!z w:complex.
        &2 * norm z <= norm w
        ==> norm(inv(z - w) + inv w + z * inv(w pow 2)) <=
            &2 * norm z pow 2 * norm(inv(w pow 3))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `w = Cx(&0)` THENL
   [SUBGOAL_THEN `z = Cx(&0)` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
      UNDISCH_TAC `&2 * norm(z:complex) <= norm(w:complex)` THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
      MP_TAC(ISPEC `z:complex` NORM_POS_LE) THEN REAL_ARITH_TAC;
      ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_INV_0; COMPLEX_MUL_LZERO;
                      COMPLEX_ADD_LID; COMPLEX_NORM_0] THEN
      SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_POW_LE; NORM_POS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(w:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0]; ALL_TAC] THEN
  SUBGOAL_THEN `norm(w:complex) / &2 <= norm(z - w)` ASSUME_TAC THENL
   [UNDISCH_TAC `&2 * norm(z:complex) <= norm(w:complex)` THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z - w = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(z - w) + inv w + z * inv(w pow 2) =
    (z:complex) pow 2 * inv(z - w) * inv(w pow 2)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(w = Cx(&0))`; `~(z - w = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_POW] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(z:complex) pow 2 * inv(norm(w:complex) / &2) *
              inv(norm w pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < norm(w:complex)` THEN CONV_TAC REAL_FIELD]);;

let WZTERM_UNIFORM_BOUND = prove
 (`!t z x R.
        t IN upper_halfplane /\ norm z <= R /\
        &2 * R * eisK t <=
        max (abs(real_of_int(FST x))) (abs(real_of_int(SND x)))
        ==> norm(wzterm t z x) <=
            (&2 * R pow 2 * eisK t pow 3) *
            inv(max (abs(real_of_int(FST x)))
              (abs(real_of_int(SND x))) pow 3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`; `x:int#int`; `R:real`] LAT_FAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[wzterm] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 * norm(z:complex) pow 2 * norm(inv(mf_lat t x pow 3))` THEN
  ASM_SIMP_TAC[WZ_TERM_BOUND] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    REWRITE_TAC[mf_lat] THEN MATCH_MP_TAC EIS_TERM_BOUND THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE]]);;

let WZTERM_USUMMABLE = prove
 (`!t z. t IN upper_halfplane ==> family_summable (:int#int) (wzterm t z)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  MP_TAC(SPEC `&2 * norm(z:complex) * eisK t` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC USUMMABLE_MODIFY_FINITE THEN
  EXISTS_TAC `{x:int#int | max (abs(FST x)) (abs(SND x)) <= &N}` THEN
  REWRITE_TAC[FINITE_INT_BOX_MAX] THEN
  MATCH_MP_TAC USUMMABLE_SHELL_BOUND THEN
  MAP_EVERY EXISTS_TAC [`&2 * norm(z:complex) pow 2 * eisK t pow 3`; `3`] THEN
  REWRITE_TAC[LE_REFL] THEN X_GEN_TAC `x:int#int` THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[NORM_0] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP REAL_LT_IMP_LE o MATCH_MP EISK_POS) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; NORM_POS_LE; REAL_POW_LE] THEN
    SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LE_MAX; REAL_ABS_POS];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP NOT_IN_INT_BOX) THEN DISCH_TAC THEN
    MATCH_MP_TAC WZTERM_UNIFORM_BOUND THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Holomorphy: off the lattice wzeta t has the derivative -wp t, by the      *)
(* shell series and SERIES_AND_DERIVATIVE_COMPARISON as for wp in            *)
(* mf_weierstrass.ml.                                                        *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_WZTERM = prove
 (`!t z x. ~(z = mf_lat t x)
           ==> ((\z. wzterm t z x) has_complex_derivative --(wpterm t z x))
               (at z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[wzterm; wpterm] THEN
  COMPLEX_DIFF_TAC THEN
  UNDISCH_TAC `~(z = mf_lat t x)` THEN CONV_TAC COMPLEX_FIELD);;

let HAS_COMPLEX_DERIVATIVE_WZETA = prove
 (`!t z. t IN upper_halfplane /\ ~(z IN lattice t)
         ==> (wzeta t has_complex_derivative --(wp t z)) (at z)`,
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
                (\x. wzterm t w x)`;
    `\n w. vsum {x:int#int | max (abs(FST x)) (abs(SND x)) = &n}
                (\x. --(wpterm t w x))`;
    `s:complex->bool`; `from 0`;
    `\n. (&16 * R pow 2 * eisK t pow 3) * inv(&n pow 2)`]
   SERIES_AND_DERIVATIVE_COMPARISON) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`n:num`; `w:complex`] THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN
      REWRITE_TAC[FINITE_INT_SHELL] THEN X_GEN_TAC `x:int#int` THEN
      DISCH_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_WZTERM THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN
      ASM_REWRITE_TAC[LAT_IN_LATTICE];
      REWRITE_TAC[GSYM summable; GSYM REAL_SUMMABLE] THEN
      MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
      MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN ARITH_TAC;
      EXISTS_TAC `N + 1` THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `w:complex`] THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `sum {x:int#int | max (abs(FST x)) (abs(SND x)) = &n}
                      (\x. (&2 * R pow 2 * eisK t pow 3) * inv(&n pow 3))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_INT_SHELL] THEN
        X_GEN_TAC `x:int#int` THEN DISCH_TAC THEN
        FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP SHELL_MAX) THEN
        MATCH_MP_TAC WZTERM_UNIFORM_BOUND THEN ASM_SIMP_TAC[] THEN
        FIRST_ASSUM(SUBST1_TAC o MATCH_MP SHELL_MAX) THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N:real` THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
        SIMP_TAC[SUM_CONST; FINITE_INT_SHELL] THEN
        MP_TAC(SPEC `n - 1` CARD_INT_SHELL) THEN
        SUBGOAL_THEN `SUC(n - 1) = n` SUBST1_TAC THENL
         [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
        SUBGOAL_THEN `~(&n = &0:real)` MP_TAC THENL
         [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
          CONV_TAC REAL_FIELD]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `g':complex->complex` ASSUME_TAC)) THEN
  SUBGOAL_THEN `!w. w IN s ==> g w = wzeta t w /\ g' w = --(wp t w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THENL
     [EXISTS_TAC `\n. vsum {x:int#int | max (abs(FST x)) (abs(SND x)) = &n}
                         (\x. wzterm t w x)` THEN
      EXISTS_TAC `from 0` THEN ASM_REWRITE_TAC[wzeta; ETA_AX] THEN
      MATCH_MP_TAC USUMS_SHELL_SERIES THEN ASM_SIMP_TAC[WZTERM_USUMMABLE];
      EXISTS_TAC `\n. vsum {x:int#int | max (abs(FST x)) (abs(SND x)) = &n}
                         (\x. --(wpterm t w x))` THEN
      EXISTS_TAC `from 0` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[VSUM_NEG] THEN MATCH_MP_TAC SERIES_NEG THEN
      REWRITE_TAC[wp; ETA_AX] THEN
      MATCH_MP_TAC USUMS_SHELL_SERIES THEN ASM_SIMP_TAC[WPTERM_USUMMABLE]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC [`g:complex->complex`; `s:complex->bool`] THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Symmetries: wzeta t is odd (reindexing by x -> -x), and wzeta (A t) (z /  *)
(* j(A,t)) = j(A,t) wzeta t z for A in SL2(Z) (reindexing by x -> x A,       *)
(* LAT_MOEBIUS).                                                             *)
(* ------------------------------------------------------------------------- *)

let WZETA_ODD = prove
 (`!t z. t IN upper_halfplane ==> wzeta t (--z) = --(wzeta t z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[wzeta] THEN
  MP_TAC(ISPECL [`\x:int#int. (--FST x,--SND x)`; `wzterm t (--z)`]
    USUM_UNIV_BIJECTION) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; PAIR_EQ; INT_EQ_NEG2] THEN
    MESON_TAC[INT_NEG_NEG];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `wzterm t (--z) o (\x:int#int. (--FST x,--SND x)) =
    (\x. --(wzterm t z x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM; FST; SND; wzterm;
                LAT_NEG] THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[COMPLEX_RING `--z - --w:complex = --(z - w)`;
                COMPLEX_INV_NEG; COMPLEX_POW_NEG; ARITH] THEN
    CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC USUM_NEG THEN ASM_SIMP_TAC[WZTERM_USUMMABLE]]);;

let WZETA_MOEBIUS = prove
 (`!A t w. A IN group_carrier modular_group /\ t IN upper_halfplane
           ==> wzeta (fractional_linear A t) (w / automorphy_factor A t) =
               automorphy_factor A t * wzeta t w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`A:mat2`; `t:complex`] AUTOMORPHY_FACTOR_NONZERO_MODULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[wzeta] THEN
  SUBGOAL_THEN
   `wzterm (fractional_linear A t) (w / automorphy_factor A t) =
    (\x. automorphy_factor A t * wzterm t w x) o (\x. rowmul x A)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_DEF; wzterm] THEN X_GEN_TAC `x:int#int` THEN
    ASM_SIMP_TAC[LAT_MOEBIUS] THEN
    REWRITE_TAC[complex_div; GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_POW_MUL;
                COMPLEX_INV_MUL; COMPLEX_POW_INV; COMPLEX_INV_INV] THEN
    UNDISCH_TAC `~(automorphy_factor A t = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:int#int. rowmul x A`;
                 `\x. automorphy_factor A t * wzterm t w x`]
                 USUM_UNIV_BIJECTION) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN ASM_MESON_TAC[ROWMUL_BIJECTION];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC USUMS_USUM THEN
  ASM_SIMP_TAC[WZTERM_USUMMABLE]);;

(* ------------------------------------------------------------------------- *)
(* Quasi-periodicity: for w in the lattice, wzeta t (z + w) - wzeta t z has  *)
(* derivative -wp(z + w) + wp(z) = 0, so it is constant on the connected     *)
(* complement of the lattice (WZETA_QUASI); at z = -w/2 it is 2              *)
(* wzeta t (w/2) by oddness. So the quasi-periods of 1 and t are 2           *)
(* wzeta t (1/2) and 2 wzeta t (t/2).                                        *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_WZETA_SHIFT = prove
 (`!t w z. t IN upper_halfplane /\ w IN lattice t /\ ~(z IN lattice t)
           ==> ((\z. wzeta t (z + w)) has_complex_derivative
                --(wp t (z + w))) (at z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. wzeta t (z + w)) = wzeta t o (\z. z + w)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_MUL_RID] THEN
  MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN CONJ_TAC THENL
   [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[] THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_WZETA THEN
    ASM_SIMP_TAC[LATTICE_TRANSLATE]]);;

let WZETA_QUASI = prove
 (`!t w z1 z2.
        t IN upper_halfplane /\ w IN lattice t /\ ~(z1 IN lattice t) /\
        ~(z2 IN lattice t)
        ==> wzeta t (z1 + w) - wzeta t z1 = wzeta t (z2 + w) - wzeta t z2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. wzeta t (z + w) - wzeta t z`;
                 `(:complex) DIFF lattice t`]
    HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_CONSTANT) THEN
  ASM_SIMP_TAC[OPEN_LATTICE_COMPLEMENT; CONNECTED_LATTICE_COMPLEMENT;
               IN_DIFF; IN_UNIV] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `Cx(&0) = --(wp t (u + w)) - --(wp t u)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[WP_PERIODIC] THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
      ASM_SIMP_TAC[ETA_AX; HAS_COMPLEX_DERIVATIVE_WZETA_SHIFT;
                   HAS_COMPLEX_DERIVATIVE_WZETA]];
    DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN ASM_SIMP_TAC[]]);;

let WZETA_PERIODIC_GEN = prove
 (`!t w z. t IN upper_halfplane /\ w IN lattice t /\
  ~(--(w / Cx(&2)) IN lattice t) /\
           ~(z IN lattice t)
           ==> wzeta t (z + w) = wzeta t z + Cx(&2) * wzeta t (w / Cx(&2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `w:complex`; `z:complex`; `--(w / Cx(&2))`]
    WZETA_QUASI) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `--(w / Cx(&2)) + w = --(--(w / Cx(&2)))` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SIMP_TAC[WZETA_ODD] THEN CONV_TAC COMPLEX_RING);;

let WZETA_PERIODIC_1 = prove
 (`!t z. t IN upper_halfplane /\ ~(z IN lattice t)
         ==> wzeta t (z + Cx(&1)) =
             wzeta t z + Cx(&2) * wzeta t (Cx(&1) / Cx(&2))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC WZETA_PERIODIC_GEN THEN
  ASM_SIMP_TAC[ONE_IN_LATTICE; HALF_NOT_IN_LATTICE]);;

let WZETA_PERIODIC_T = prove
 (`!t z. t IN upper_halfplane /\ ~(z IN lattice t)
         ==> wzeta t (z + t) = wzeta t z + Cx(&2) * wzeta t (t / Cx(&2))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC WZETA_PERIODIC_GEN THEN
  ASM_SIMP_TAC[T_IN_LATTICE; HALF_T_NOT_IN_LATTICE]);;
the_interface := mf_wzeta_saved_interface;;
