(* ========================================================================= *)
(* The addition theorem for wp and the group law. The map z |-> (wp z, wpd   *)
(* z) is a group isomorphism from C/L onto the points of y^2 = 4 x^3 - g_2 x *)
(* - g_3, where L = lattice t, NONE is the point at infinity, and the points *)
(* carry the chord-tangent law. As a corollary, the chord-tangent law is a   *)
(* commutative group on every complex curve y^2 = 4 x^3 - a x - b with a^3 - *)
(* 27 b^2 <> 0.                                                              *)
(*                                                                           *)
(* The second derivative. Differentiating the ODE gives wpd (2 wpd' - 12     *)
(* wp^2 + g_2) = 0. Off the half-periods wpd is nonzero                      *)
(* (WPD_ZERO_HALF_PERIOD), so ANALYTIC_CONTINUATION gives wpd' = 6 wp^2 -    *)
(* g_2/2 on all of C - L (WPD_HAS_DERIVATIVE).                               *)
(*                                                                           *)
(* The addition theorem. Fix s not in L and put                              *)
(*   phi(w) = ((wpd(s-w) - wpd w)/(wp(s-w) - wp w))^2/4 - wp(s-w) - wp w.    *)
(* On W(s) = {w | w, s - w, s - 2w not in L} the denominator is nonzero      *)
(* (WP_TWO_TO_ONE). The derivative of phi vanishes there by a field identity *)
(* that uses the ODE at s - w and at w (ADDITION_PHI_DERIVATIVE,             *)
(* WP_ANTIDIAGONAL_DERIVATIVE). W(s) is open, and it is connected because    *)
(* its complement is countable, so phi is constant                           *)
(* (WP_ANTIDIAGONAL_CONSTANT). As w -> 0, phi(w) -> wp(s): using the ODE at  *)
(* w, phi(w) equals a rational function of w^2 wp(w) -> 1, w^3 wpd(w) -> -2  *)
(* (WPD_POLE_LIM), w, wp(s - w) and wpd(s - w), and that function is         *)
(* continuous at 0 (WP_ADDITION_LIMIT). Taking s = z + w gives WP_ADDITION:  *)
(*   wp(z+w) = ((wpd z - wpd w)/(wp z - wp w))^2/4 - wp z - wp w             *)
(* for z, w, z + w, z - w not in L. Differentiating it in z gives            *)
(* WPD_ADDITION:                                                             *)
(*   wpd(z+w) = m (wp z - wp(z+w)) - wpd z, with m the chord slope.          *)
(* As w -> z the slope tends to wp''/wp' (WP_CHORD_SLOPE_LIM). This gives    *)
(* the doubling formulas WP_DOUBLING and WPD_DOUBLING.                       *)
(*                                                                           *)
(* The group law. wpcurve_add (a,b) is the chord-tangent sum on              *)
(* (complex#complex)option. The slope is (12 x^2 - a)/(2 y) for the tangent, *)
(* and NONE is returned when x1 = x2 and y1 = -y2. Put wpmap t z = NONE on L *)
(* and SOME(wp z, wpd z) otherwise. Then WPMAP_ADD says wpmap(z + w) =       *)
(* wpcurve_add (g_2,g_3) (wpmap z) (wpmap w). wpmap maps onto the curve      *)
(* points wpcurve_point (WPMAP_ONTO), and wpmap z = wpmap w iff z - w is in  *)
(* L (WPMAP_EQ). Together these give TORUS_ELLIPTIC_CURVE_ISO, and the group *)
(* axioms are inherited from (C,+) (WEIERSTRASS_GROUP_LAW). The scaling      *)
(* (x,y) |-> (mu^2 x, mu^3 y) commutes with wpcurve_add (WPCURVE_ADD_SCALE). *)
(* Since every nonsingular (a,b) is (mu^4 g_2, mu^6 g_3)                     *)
(* (ELLIPTIC_CURVE_UNIFORMIZATION), this gives ELLIPTIC_CURVE_GROUP_LAW.     *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 35 theorems of this file are kept.  *)

needs "FLT/mf_ellcurve.ml";;
let mf_ecgroup_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The second derivative: wp'' = 6 wp^2 - g2/2.                              *)
(* ------------------------------------------------------------------------- *)

let WPD_DIFFERENTIABLE = prove
 (`!t z. t IN upper_halfplane /\ ~(z IN lattice t)
         ==> (wpd t has_complex_derivative complex_derivative (wpd t) z)
             (at z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
  EXISTS_TAC `(:complex) DIFF lattice t` THEN
  ASM_SIMP_TAC[WPD_HOLOMORPHIC; OPEN_LATTICE_COMPLEMENT; IN_DIFF; IN_UNIV]);;

let WPD_DERIVATIVE_ODE = prove
 (`!t z. t IN upper_halfplane /\ ~(z IN lattice t)
         ==> wpd t z * (Cx(&2) * complex_derivative (wpd t) z -
                        (Cx(&12) * wp t z pow 2 - wg2 t)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`] WPD_DIFFERENTIABLE) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`complex_derivative (wpd t) z`,`e:complex`) THEN
  X_GEN_TAC `e:complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`] HAS_COMPLEX_DERIVATIVE_WP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?d. &0 < d /\ !x. dist(x,z) < d ==> ~(x IN lattice t)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `t:complex` OPEN_LATTICE_COMPLEMENT) THEN
    ASM_REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[IN_DIFF; IN_UNIV] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN
    REWRITE_TAC[SUBSET; IN_BALL; IN_DIFF; IN_UNIV] THEN
    MESON_TAC[DIST_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. wpd t x pow 2) has_complex_derivative
     Cx(&2) * wpd t z pow (2 - 1) * e) (at z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_POW_AT THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. Cx(&4) * wp t x pow 3 - wg2 t * wp t x - wg3 t)
     has_complex_derivative
     (Cx(&4) * Cx(&3) * wp t z pow (3 - 1) * wpd t z - wg2 t * wpd t z) -
     Cx(&0)) (at z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
    TRY(MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_POW_AT) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. Cx(&4) * wp t x pow 3 - wg2 t * wp t x - wg3 t)
     has_complex_derivative Cx(&2) * wpd t z pow (2 - 1) * e) (at z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT THEN
    EXISTS_TAC `\x. wpd t x pow 2` THEN EXISTS_TAC `d:real` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC WEIERSTRASS_ODE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x. Cx(&4) * wp t x pow 3 - wg2 t * wp t x - wg3 t`; `z:complex`;
    `Cx(&2) * wpd t z pow (2 - 1) * e`;
    `(Cx(&4) * Cx(&3) * wp t z pow (3 - 1) * wpd t z - wg2 t * wpd t z) -
     Cx(&0)`] COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC COMPLEX_RING);;

let QUARTER_NOT_IN_LATTICE = prove
 (`!t. t IN upper_halfplane
       ==> ~(--(Cx(&1) / Cx(&4)) IN lattice t) /\
           ~(Cx(&2) * --(Cx(&1) / Cx(&4)) IN lattice t)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `Cx(&2) * --(Cx(&1) / Cx(&4)) = --(Cx(&1) / Cx(&2))`
  SUBST1_TAC THENL
   [CONV_TAC COMPLEX_FIELD; ASM_SIMP_TAC[HALF_NOT_IN_LATTICE]] THEN
  DISCH_TAC THEN MP_TAC(SPEC `t:complex` HALF_NOT_IN_LATTICE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `--(Cx(&1) / Cx(&2)) = --(Cx(&1) / Cx(&4)) + --(Cx(&1) / Cx(&4))`
  SUBST1_TAC THENL
   [CONV_TAC COMPLEX_FIELD; ASM_SIMP_TAC[LATTICE_ADD]]);;

let WPD_HAS_DERIVATIVE = prove
 (`!t z. t IN upper_halfplane /\ ~(z IN lattice t)
         ==> (wpd t has_complex_derivative
              (Cx(&6) * wp t z pow 2 - wg2 t / Cx(&2))) (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. complex_derivative (wpd t) z -
         (Cx(&6) * wp t z pow 2 - wg2 t / Cx(&2))`;
    `(:complex) DIFF lattice t`;
    `{z | ~(z IN lattice t) /\ ~(Cx(&2) * z IN lattice t)}`;
    `--(Cx(&1) / Cx(&4))`] ANALYTIC_CONTINUATION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[OPEN_LATTICE_COMPLEMENT];
      ASM_SIMP_TAC[CONNECTED_LATTICE_COMPLEMENT];
      MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC HOLOMORPHIC_COMPLEX_DERIVATIVE THEN
        ASM_SIMP_TAC[OPEN_LATTICE_COMPLEMENT; WPD_HOLOMORPHIC];
        MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
        REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
        ASM_SIMP_TAC[WP_HOLOMORPHIC; ETA_AX]];
      SET_TAC[];
      ASM_SIMP_TAC[IN_DIFF; IN_UNIV; QUARTER_NOT_IN_LATTICE];
      MATCH_MP_TAC LIMPT_OF_OPEN THEN
      ASM_SIMP_TAC[IN_ELIM_THM; QUARTER_NOT_IN_LATTICE] THEN
      SUBGOAL_THEN
       `{z | ~(z IN lattice t) /\ ~(Cx(&2) * z IN lattice t)} =
        ((:complex) DIFF lattice t) INTER
        {z | Cx(&2) * z IN (:complex) DIFF lattice t}`
      SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC OPEN_INTER THEN ASM_SIMP_TAC[OPEN_LATTICE_COMPLEMENT] THEN
      MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
      ASM_SIMP_TAC[OPEN_LATTICE_COMPLEMENT; CONTINUOUS_COMPLEX_MUL;
                   CONTINUOUS_CONST; CONTINUOUS_AT_ID];
      X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`t:complex`; `w:complex`] WPD_DERIVATIVE_ODE) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(wpd t w = Cx(&0))` MP_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~(Cx(&2) * w IN lattice t)` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC WPD_ZERO_HALF_PERIOD THEN
        ASM_REWRITE_TAC[];
        CONV_TAC COMPLEX_FIELD]];
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; COMPLEX_SUB_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC WPD_DIFFERENTIABLE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The derivative of ((f2 - f4)/(f1 - f3))^2/4 - f1 - f3.                    *)
(* ------------------------------------------------------------------------- *)

let ADDITION_PHI_DERIVATIVE = prove
 (`!f1 f2 f3 f4 a1 a2 a3 a4 w.
        (f1 has_complex_derivative a1) (at w) /\
        (f2 has_complex_derivative a2) (at w) /\
        (f3 has_complex_derivative a3) (at w) /\
        (f4 has_complex_derivative a4) (at w) /\
        ~(f1 w = f3 w)
        ==> ((\x. ((f2 x - f4 x) / (f1 x - f3 x)) pow 2 / Cx(&4) -
                  f1 x - f3 x)
             has_complex_derivative
             (Cx(&2) * ((f2 w - f4 w) / (f1 w - f3 w)) pow (2 - 1) *
              ((a2 - a4) * (f1 w - f3 w) - (f2 w - f4 w) * (a1 - a3)) /
              (f1 w - f3 w) pow 2) / Cx(&4) - a1 - a3) (at w)`,
  REPEAT STRIP_TAC THEN
  REPEAT(MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN CONJ_TAC) THEN
  TRY(REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CDIV_AT THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_POW_AT THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DIV_AT THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_0] THEN CONJ_TAC THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN ASM_REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Along the anti-diagonal x |-> (s - x, x) the addition formula is constant *)
(* ------------------------------------------------------------------------- *)

let WP_ANTIDIAGONAL_NE = prove
 (`!t s w. t IN upper_halfplane /\ ~(s IN lattice t) /\ ~(w IN lattice t) /\
           ~(s - w IN lattice t) /\ ~(s - Cx(&2) * w IN lattice t)
           ==> ~(wp t (s - w) = wp t w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `s - w:complex`; `w:complex`] WP_TWO_TO_ONE) THEN
  ASM_REWRITE_TAC[COMPLEX_RING `(s - w) + w:complex = s`;
                  COMPLEX_RING `(s - w) - w = s - Cx(&2) * w`]);;

let WP_ANTIDIAGONAL_DERIVATIVE = prove
 (`!t s w. t IN upper_halfplane /\ ~(s IN lattice t) /\ ~(w IN lattice t) /\
           ~(s - w IN lattice t) /\ ~(s - Cx(&2) * w IN lattice t)
           ==> ((\x. ((wpd t (s - x) - wpd t x) / (wp t (s - x) - wp t x))
                     pow 2 / Cx(&4) - wp t (s - x) - wp t x)
                has_complex_derivative Cx(&0)) (at w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `s:complex`; `w:complex`] WP_ANTIDIAGONAL_NE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\x. wp t (s - x)`; `\x. wpd t (s - x)`; `wp t`; `wpd t`;
    `--(wpd t (s - w))`;
    `--(Cx(&6) * wp t (s - w) pow 2 - wg2 t / Cx(&2))`;
    `wpd t w`; `Cx(&6) * wp t w pow 2 - wg2 t / Cx(&2)`; `w:complex`]
   ADDITION_PHI_DERIVATIVE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_WP; WPD_HAS_DERIVATIVE] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`\x:complex. s - x`; `wp t`; `--Cx(&1)`;
                     `wpd t (s - w)`; `w:complex`] COMPLEX_DIFF_CHAIN_AT);
      MP_TAC(ISPECL [`\x:complex. s - x`; `wpd t`; `--Cx(&1)`;
                     `Cx(&6) * wp t (s - w) pow 2 - wg2 t / Cx(&2)`;
                     `w:complex`] COMPLEX_DIFF_CHAIN_AT)] THEN
    REWRITE_TAC[o_DEF] THEN
    ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_WP; WPD_HAS_DERIVATIVE] THEN
    (ANTS_TAC THENL [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC]) THEN
    MATCH_MP_TAC(MESON[]
     `a = b ==> (f has_complex_derivative a) net
                ==> (f has_complex_derivative b) net`) THEN
    CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC(MESON[]
     `a = b ==> (f has_complex_derivative a) net
                ==> (f has_complex_derivative b) net`) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(SPECL [`t:complex`; `s - w:complex`] WEIERSTRASS_ODE) THEN
    MP_TAC(SPECL [`t:complex`; `w:complex`] WEIERSTRASS_ODE) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(wp t (s - w) = wp t w)` THEN
    CONV_TAC COMPLEX_FIELD]);;

let ANTIDIAGONAL_DOMAIN = prove
 (`!t s. t IN upper_halfplane
         ==> open {w | ~(w IN lattice t) /\ ~(s - w IN lattice t) /\
                       ~(s - Cx(&2) * w IN lattice t)} /\
             connected {w | ~(w IN lattice t) /\ ~(s - w IN lattice t) /\
                            ~(s - Cx(&2) * w IN lattice t)}`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN
     `{w | ~(w IN lattice t) /\ ~(s - w IN lattice t) /\
           ~(s - Cx(&2) * w IN lattice t)} =
      ((:complex) DIFF lattice t) INTER
      {w | s - w IN (:complex) DIFF lattice t} INTER
      {w | s - Cx(&2) * w IN (:complex) DIFF lattice t}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[OPEN_LATTICE_COMPLEMENT] THEN
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
    ASM_SIMP_TAC[OPEN_LATTICE_COMPLEMENT; CONTINUOUS_SUB;
                 CONTINUOUS_COMPLEX_MUL; CONTINUOUS_CONST; CONTINUOUS_AT_ID];
    SUBGOAL_THEN
     `{w | ~(w IN lattice t) /\ ~(s - w IN lattice t) /\
           ~(s - Cx(&2) * w IN lattice t)} =
      (:complex) DIFF
      {w | w IN lattice t \/ s - w IN lattice t \/
           s - Cx(&2) * w IN lattice t}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CONNECTED_OPEN_DIFF_COUNTABLE THEN
    REWRITE_TAC[OPEN_UNIV; CONNECTED_UNIV; DIMINDEX_2; LE_REFL] THEN
    MATCH_MP_TAC COUNTABLE_SUBSET THEN
    EXISTS_TAC `lattice t UNION IMAGE (\x. s - x) (lattice t) UNION
                IMAGE (\x. (s - x) / Cx(&2)) (lattice t)` THEN
    SIMP_TAC[COUNTABLE_UNION; COUNTABLE_IMAGE; LATTICE_COUNTABLE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; IN_IMAGE] THEN
    X_GEN_TAC `w:complex` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [DISJ2_TAC THEN DISJ1_TAC THEN EXISTS_TAC `s - w:complex` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `s - Cx(&2) * w` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD]]);;

let WP_ANTIDIAGONAL_CONSTANT = prove
 (`!t s. t IN upper_halfplane /\ ~(s IN lattice t)
         ==> ?c. !w. ~(w IN lattice t) /\ ~(s - w IN lattice t) /\
                     ~(s - Cx(&2) * w IN lattice t)
                     ==> ((wpd t (s - w) - wpd t w) / (wp t (s - w) - wp t w))
                         pow 2 / Cx(&4) - wp t (s - w) - wp t w = c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x. ((wpd t (s - x) - wpd t x) / (wp t (s - x) - wp t x)) pow 2 /
         Cx(&4) - wp t (s - x) - wp t x`;
    `{w | ~(w IN lattice t) /\ ~(s - w IN lattice t) /\
          ~(s - Cx(&2) * w IN lattice t)}`]
   HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_CONSTANT) THEN
  ASM_SIMP_TAC[ANTIDIAGONAL_DOMAIN; IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC WP_ANTIDIAGONAL_DERIVATIVE THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pole of wp' at 0: z^3 wp'(z) -> -2.                                   *)
(* ------------------------------------------------------------------------- *)

let WPD_ADD_INV_LIM_0 = prove
 (`!t. t IN upper_halfplane
       ==> ((\z. wpd t z + Cx(&2) * inv(z pow 3)) --> Cx(&0)) (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C1:real` o MATCH_MP WPD_LAURENT) THEN
  ABBREV_TAC
   `u = \z. (wpd t z + Cx(&2) * inv(z pow 3) - Cx(&6) * eisenstein_g 4 t * z -
             Cx(&20) * eisenstein_g 6 t * z pow 3) / z pow 4` THEN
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
    SUBGOAL_THEN `&0 < norm(z:complex) pow 4` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[NORM_POS_LT;
       COMPLEX_VEC_0];
      ALL_TAC] THEN
    EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_AT THEN
  EXISTS_TAC
   `\z. Cx(&6) * eisenstein_g 4 t * z + Cx(&20) * eisenstein_g 6 t * z pow 3 +
        z pow 3 * (z * u z)` THEN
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

let WPD_POLE_LIM = prove
 (`!t. t IN upper_halfplane
  ==> ((\z. z pow 3 * wpd t z) --> --Cx(&2)) (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WPD_ADD_INV_LIM_0) THEN
  MATCH_MP_TAC LIM_TRANSFORM_AT THEN
  EXISTS_TAC `\z. z pow 3 * (wpd t z + Cx(&2) * inv(z pow 3)) - Cx(&2)` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[dist; COMPLEX_SUB_RZERO; NORM_POS_LT; COMPLEX_VEC_0] THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `--Cx(&2) = Cx(&0) pow 3 * Cx(&0) - Cx(&2)`
   (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST] THEN
  MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LIM_COMPLEX_POW THEN REWRITE_TAC[LIM_AT_ID]);;

(* ------------------------------------------------------------------------- *)
(* The value of the constant: the limit as w -> 0 along the anti-diagonal.  *)
(* ------------------------------------------------------------------------- *)

let ANTIDIAGONAL_NEAR_0 = prove
 (`!t s. t IN upper_halfplane /\ ~(s IN lattice t)
         ==> ?d. &0 < d /\
                 !w. &0 < norm w /\ norm w < d
                     ==> ~(w IN lattice t) /\ ~(s - w IN lattice t) /\
                         ~(s - Cx(&2) * w IN lattice t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `t:complex` OPEN_LATTICE_COMPLEMENT) THEN
  ASM_REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `s:complex`) THEN
  ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; SUBSET; IN_BALL] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP EISK_POS) THEN
  EXISTS_TAC `min (inv(eisK t)) (e / &2)` THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_INV_EQ; REAL_HALF] THEN
  X_GEN_TAC `w:complex` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NEAR_ZERO_NOT_IN_LATTICE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < norm(w:complex)` THEN
    REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[dist; COMPLEX_RING `s - (s - w) = w:complex`] THEN
    ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[dist; COMPLEX_RING `s - (s - Cx(&2) * w) = Cx(&2) * w`] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC]);;

let WP_ADDITION_LIMIT = prove
 (`!t s. t IN upper_halfplane /\ ~(s IN lattice t)
         ==> ((\w. ((wpd t (s - w) - wpd t w) /
           (wp t (s - w) - wp t w)) pow 2 /
                   Cx(&4) - wp t (s - w) - wp t w) --> wp t s) (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `s:complex`] ANTIDIAGONAL_NEAR_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "near"))) THEN
  ABBREV_TAC `A = \w. if w = Cx(&0) then Cx(&1) else w pow 2 * wp t w` THEN
  ABBREV_TAC `B = \w. if w = Cx(&0) then --Cx(&2) else w pow 3 * wpd t w` THEN
  SUBGOAL_THEN `(A:complex->complex) continuous at (Cx(&0)) /\
                A(Cx(&0)) = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[CONTINUOUS_AT] THEN
    MATCH_MP_TAC LIM_TRANSFORM_AT THEN
    EXISTS_TAC `\z. z pow 2 * (wp t z - Cx(&0))` THEN EXISTS_TAC `&1` THEN
    ASM_SIMP_TAC[WP_POLE_LIM; REAL_LT_01] THEN
    X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[dist; COMPLEX_SUB_RZERO; NORM_POS_LT; COMPLEX_VEC_0] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(B:complex->complex) continuous at (Cx(&0)) /\
                B(Cx(&0)) = --Cx(&2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[CONTINUOUS_AT] THEN
    MATCH_MP_TAC LIM_TRANSFORM_AT THEN
    EXISTS_TAC `\z. z pow 3 * wpd t z` THEN EXISTS_TAC `&1` THEN
    ASM_SIMP_TAC[WPD_POLE_LIM; REAL_LT_01] THEN
    X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[dist; COMPLEX_SUB_RZERO; NORM_POS_LT; COMPLEX_VEC_0] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w. wp t (s - w)) continuous at (Cx(&0)) /\
                (\w. wpd t (s - w)) continuous at (Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_AT_COMPOSE) THEN
    SIMP_TAC[CONTINUOUS_SUB; CONTINUOUS_CONST; CONTINUOUS_AT_ID] THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT THEN
    MESON_TAC[HAS_COMPLEX_DERIVATIVE_WP; WPD_HAS_DERIVATIVE;
              ASSUME `t IN upper_halfplane`; ASSUME `~(s IN lattice t)`];
    ALL_TAC] THEN
  ABBREV_TAC
   `R = \w. (w pow 4 * wpd t (s - w) pow 2 - Cx(&2) * w * wpd t (s - w) * B w -
             wg2 t * w pow 2 * A w - wg3 t * w pow 4 -
             Cx(&4) * A w * w pow 2 * wp t (s - w) pow 2 +
             Cx(&8) * wp t (s - w) * A w pow 2) /
            (Cx(&4) * (w pow 2 * wp t (s - w) - A w) pow 2) - wp t
              (s - w)` THEN
  SUBGOAL_THEN `(R:complex->complex) continuous at (Cx(&0))` MP_TAC THENL
   [EXPAND_TAC "R" THEN MATCH_MP_TAC CONTINUOUS_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_COMPLEX_DIV THEN
    ASM_REWRITE_TAC[NETLIMIT_AT; COMPLEX_SUB_RZERO] THEN
    REPEAT CONJ_TAC THENL
     [ALL_TAC;
      ALL_TAC;
      REWRITE_TAC[COMPLEX_RING
       `Cx(&4) * (Cx(&0) pow 2 * x - Cx(&1)) pow 2 = Cx(&4)`] THEN
      REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC] THEN
    REPEAT(FIRST
     [FIRST_ASSUM MATCH_ACCEPT_TAC;
      MATCH_ACCEPT_TAC CONTINUOUS_CONST;
      MATCH_ACCEPT_TAC CONTINUOUS_AT_ID;
      MATCH_MP_TAC CONTINUOUS_ADD THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_SUB THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_COMPLEX_POW]);
    ALL_TAC] THEN
  REWRITE_TAC[CONTINUOUS_AT] THEN
  SUBGOAL_THEN `(R:complex->complex)(Cx(&0)) = wp t s` SUBST1_TAC THENL
   [EXPAND_TAC "R" THEN ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC LIM_TRANSFORM_AT THEN
  MAP_EVERY EXISTS_TAC [`R:complex->complex`; `d:real`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:complex` THEN REWRITE_TAC[dist; COMPLEX_SUB_RZERO] THEN
  STRIP_TAC THEN
  USE_THEN "near" (MP_TAC o SPEC `w:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`t:complex`; `s:complex`; `w:complex`] WP_ANTIDIAGONAL_NE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`t:complex`; `w:complex`] WEIERSTRASS_ODE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(w = Cx(&0))` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < norm(w:complex)` THEN
    REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0];
    ALL_TAC] THEN
  MAP_EVERY EXPAND_TAC ["R"; "A"; "B"] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`wpd t w pow 2 = Cx(&4) * wp t w pow 3 - wg2 t * wp t w - wg3 t`;
    `~(wp t (s - w) = wp t w)`; `~(w = Cx(&0))`] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The addition theorem.                                                     *)
(* ------------------------------------------------------------------------- *)

let WP_ADDITION_ANTIDIAGONAL = prove
 (`!t s w. t IN upper_halfplane /\ ~(s IN lattice t) /\ ~(w IN lattice t) /\
           ~(s - w IN lattice t) /\ ~(s - Cx(&2) * w IN lattice t)
           ==> ((wpd t (s - w) - wpd t w) / (wp t (s - w) - wp t w)) pow 2 /
               Cx(&4) - wp t (s - w) - wp t w = wp t s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `s:complex`] WP_ANTIDIAGONAL_CONSTANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:complex` (LABEL_TAC "c")) THEN
  SUBGOAL_THEN `c = wp t s` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(ISPEC `at (Cx(&0))` LIM_UNIQUE) THEN
    EXISTS_TAC
     `\w. ((wpd t (s - w) - wpd t w) / (wp t (s - w) - wp t w)) pow 2 /
          Cx(&4) - wp t (s - w) - wp t w` THEN
    ASM_SIMP_TAC[TRIVIAL_LIMIT_AT; WP_ADDITION_LIMIT] THEN
    MP_TAC(SPECL [`t:complex`; `s:complex`] ANTIDIAGONAL_NEAR_0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC LIM_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC [`\w:complex. c:complex`; `d:real`] THEN
    ASM_REWRITE_TAC[LIM_CONST; dist; COMPLEX_SUB_RZERO] THEN
    X_GEN_TAC `x:complex` THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN USE_THEN "c" MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let WP_ADDITION = prove
 (`!t z w. t IN upper_halfplane /\ ~(z IN lattice t) /\ ~(w IN lattice t) /\
           ~(z + w IN lattice t) /\ ~(z - w IN lattice t)
           ==> wp t (z + w) =
               ((wpd t z - wpd t w) / (wp t z - wp t w)) pow 2 / Cx(&4) -
               wp t z - wp t w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z + w:complex`; `w:complex`]
    WP_ADDITION_ANTIDIAGONAL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING `(z + w) - w:complex = z`;
                  COMPLEX_RING `(z + w) - Cx(&2) * w = z - w`] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* The y-coordinate, by differentiating the addition theorem in z.           *)
(* ------------------------------------------------------------------------- *)

let WPD_ADDITION = prove
 (`!t z w. t IN upper_halfplane /\ ~(z IN lattice t) /\ ~(w IN lattice t) /\
           ~(z + w IN lattice t) /\ ~(z - w IN lattice t)
           ==> wpd t (z + w) =
               (wpd t z - wpd t w) / (wp t z - wp t w) *
               (wp t z - wp t (z + w)) - wpd t z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(wp t z = wp t w)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`t:complex`; `z:complex`; `w:complex`] WP_TWO_TO_ONE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. ((wpd t x - wpd t w) / (wp t x - wp t w)) pow 2 / Cx(&4) -
          wp t x - wp t w) has_complex_derivative
     (Cx(&2) * ((wpd t z - wpd t w) / (wp t z - wp t w)) pow (2 - 1) *
      (((Cx(&6) * wp t z pow 2 - wg2 t / Cx(&2)) - Cx(&0)) *
       (wp t z - wp t w) -
       (wpd t z - wpd t w) * (wpd t z - Cx(&0))) /
      (wp t z - wp t w) pow 2) / Cx(&4) - wpd t z - Cx(&0)) (at z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`wp t`; `wpd t`; `\x:complex. wp t w`; `\x:complex. wpd t w`;
      `wpd t z`; `Cx(&6) * wp t z pow 2 - wg2 t / Cx(&2)`;
      `Cx(&0)`; `Cx(&0)`; `z:complex`] ADDITION_PHI_DERIVATIVE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_WP; WPD_HAS_DERIVATIVE;
                 HAS_COMPLEX_DERIVATIVE_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. wp t (x + w)) has_complex_derivative wpd t (z + w)) (at z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\x:complex. x + w`; `wp t`; `Cx(&1)`; `wpd t (z + w)`;
                   `z:complex`] COMPLEX_DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF; COMPLEX_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_WP] THEN
    COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x. ((wpd t x - wpd t w) / (wp t x - wp t w)) pow 2 / Cx(&4) -
         wp t x - wp t w`;
    `\x. wp t (x + w)`;
    `(Cx(&2) * ((wpd t z - wpd t w) / (wp t z - wp t w)) pow (2 - 1) *
      (((Cx(&6) * wp t z pow 2 - wg2 t / Cx(&2)) - Cx(&0)) *
       (wp t z - wp t w) -
       (wpd t z - wpd t w) * (wpd t z - Cx(&0))) /
      (wp t z - wp t w) pow 2) / Cx(&4) - wpd t z - Cx(&0)`;
    `{x | ~(x IN lattice t) /\ ~(x + w IN lattice t) /\
          ~(x - w IN lattice t)}`; `z:complex`]
   HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `{x | ~(x IN lattice t) /\ ~(x + w IN lattice t) /\
             ~(x - w IN lattice t)} =
        ((:complex) DIFF lattice t) INTER
        {x | x + w IN (:complex) DIFF lattice t} INTER
        {x | x - w IN (:complex) DIFF lattice t}`
      SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[OPEN_LATTICE_COMPLEMENT] THEN
      MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
      ASM_SIMP_TAC[OPEN_LATTICE_COMPLEMENT; CONTINUOUS_ADD; CONTINUOUS_SUB;
                   CONTINUOUS_CONST; CONTINUOUS_AT_ID];
      X_GEN_TAC `x:complex` THEN STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC WP_ADDITION THEN ASM_REWRITE_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`\x. wp t (x + w)`; `z:complex`; `wpd t (z + w)`;
    `(Cx(&2) * ((wpd t z - wpd t w) / (wp t z - wp t w)) pow (2 - 1) *
      (((Cx(&6) * wp t z pow 2 - wg2 t / Cx(&2)) - Cx(&0)) *
       (wp t z - wp t w) -
       (wpd t z - wpd t w) * (wpd t z - Cx(&0))) /
      (wp t z - wp t w) pow 2) / Cx(&4) - wpd t z - Cx(&0)`]
   COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`; `w:complex`] WP_ADDITION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`] WEIERSTRASS_ODE) THEN
  MP_TAC(SPECL [`t:complex`; `w:complex`] WEIERSTRASS_ODE) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(wp t z = wp t w)` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Summary: wpmap induces an isomorphism of groups C/L --> E(C).             *)
(* ------------------------------------------------------------------------- *)
the_interface := mf_ecgroup_saved_interface;;
