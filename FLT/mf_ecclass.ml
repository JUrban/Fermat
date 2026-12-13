(* ========================================================================= *)
(* Classification of complex elliptic curves. For t, t' in the upper         *)
(* half-plane, the lattices Z t + Z and Z t' + Z are homothetic, the         *)
(* Weierstrass curves are isomorphic, and t' is in the SL2(Z)-orbit of t,    *)
(* each exactly when klein_j t = klein_j t' (JINV_EQ,                        *)
(* ELLIPTIC_CURVE_CLASSIFICATION). The n-torsion of every nonsingular        *)
(* complex curve has n^2 points (WPCURVE_TORSION_CARD_GENERAL). The valence  *)
(* formula is not used.                                                      *)
(*                                                                           *)
(* The algebra of j. If 1728 a^3/(a^3 - 27 b^2) equals the same expression   *)
(* for (g,h), both discriminants being nonzero, then a = mu^4 g and b = mu^6 *)
(* h for some mu <> 0 (JINV_EQ_SCALE, by cases a = 0, b = 0 and the general  *)
(* case). Hence curves are isomorphic by (x,y) |-> (mu^2 x, mu^3 y) iff they *)
(* have the same j (WPCURVE_ISOMORPHIC_JINV). With KLEIN_J_SURJECTIVE this   *)
(* makes j a bijection from isomorphism classes onto C                       *)
(* (WPCURVE_J_CLASSIFICATION).                                               *)
(*                                                                           *)
(* Uniqueness at the pole. Let P1, P2 solve y'^2 = 4 y^3 - a y - b near 0    *)
(* with z^2 P -> 1, z^3 P' -> -2 and P1 - P2 -> 0. Then P1 = P2              *)
(* (POLE_ODE_UNIQUE). The difference u extends holomorphically with u(0) = 0 *)
(* (POLE_DIFF_HOLOMORPHIC). If u is not identically 0, write u = z^m g with  *)
(* g(0) <> 0. The difference of the two ODEs gives                           *)
(*   (m g + z g') z^3 (P1' + P2') = g z^4 (4 (P1^2 + P1 P2 + P2^2) - a),     *)
(* whose limit at 0 is -4 m g(0) = 12 g(0), and m = -3 is impossible.        *)
(*                                                                           *)
(* From j to lattices. Suppose klein_j t = klein_j t'. Then g_2(t') = nu^4   *)
(* g_2(t) and g_3(t') = nu^6 g_3(t). The function nu^2 wp t (nu z) satisfies *)
(* the ODE of wp t' and has the same pole at 0 (WP_SCALED_ODE,               *)
(* WP_SCALED_LIMITS), so the two agree near 0 (WP_SCALED_EQ_NEAR_0). By the  *)
(* identity theorem on the complement of both lattices, they agree           *)
(* everywhere off the lattices. A point of one lattice that is not in the    *)
(* other would be a pole of one function where the other is continuous       *)
(* (POLE_NOT_CONTINUOUS). Hence lattice t' = nu^-1 lattice t                 *)
(* (WP_SCALED_LATTICE_EQ). Comparing bases gives integer matrices M, N with  *)
(* N M = I, so det M = +-1, and Im t' > 0 forces det M = 1                   *)
(* (LATTICE_HOMOTHETY_SL2Z). The converse is SL2Z_LATTICE_HOMOTHETY and      *)
(* KLEIN_J_FRACTIONAL_LINEAR.                                                *)
(*                                                                           *)
(* Torsion. wpcurve_mul is n-fold wpcurve_add, and wpmap (n z) = wpcurve_mul *)
(* n (wpmap z) (WPMAP_MUL). The n-torsion points are the images of (i t +    *)
(* j)/n for 0 <= i, j < n (WPCURVE_TORSION_POINTS), and these are distinct   *)
(* mod L (INT_SMALL_MULTIPLE). Hence the count is n^2                        *)
(* (WPCURVE_TORSION_CARD). Scaling commutes with wpcurve_mul                 *)
(* (WPCURVE_MUL_SCALE), and this gives the count for every nonsingular       *)
(* curve.                                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 32 theorems of this file are kept.  *)

needs "FLT/mf_ecgroup.ml";;
let mf_ecclass_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* j determines the curve up to the scaling (a,b) |-> (mu^4 a, mu^6 b).      *)
(* ------------------------------------------------------------------------- *)

let JINV_EQ_SCALE = prove
 (`!a b g h. ~(a pow 3 - Cx(&27) * b pow 2 = Cx(&0)) /\
             ~(g pow 3 - Cx(&27) * h pow 2 = Cx(&0)) /\
             Cx(&1728) * a pow 3 / (a pow 3 - Cx(&27) * b pow 2) =
             Cx(&1728) * g pow 3 / (g pow 3 - Cx(&27) * h pow 2)
             ==> ?mu. ~(mu = Cx(&0)) /\ a = mu pow 4 * g /\ b = mu pow 6 * h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `g pow 3 * b pow 2 = a pow 3 * h pow 2` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`Cx(&1728) * a pow 3 / (a pow 3 - Cx(&27) * b pow 2) =
       Cx(&1728) * g pow 3 / (g pow 3 - Cx(&27) * h pow 2)`;
      `~(g pow 3 - Cx(&27) * h pow 2 = Cx(&0))`;
      `~(a pow 3 - Cx(&27) * b pow 2 = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_CASES_TAC `a = Cx(&0)` THENL
   [SUBGOAL_THEN `g = Cx(&0) /\ ~(b = Cx(&0)) /\ ~(h = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`g pow 3 * b pow 2 = a pow 3 * h pow 2`;
        `~(g pow 3 - Cx(&27) * h pow 2 = Cx(&0))`;
        `~(a pow 3 - Cx(&27) * b pow 2 = Cx(&0))`] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(SPECL [`b / h`; `6`] EXISTS_COMPLEX_ROOT) THEN
    REWRITE_TAC[ARITH_EQ] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `mu:complex` THEN DISCH_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`mu pow 6 = b / h`; `~(b = Cx(&0))`; `~(h = Cx(&0))`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_CASES_TAC `b = Cx(&0)` THENL
   [SUBGOAL_THEN `h = Cx(&0) /\ ~(g = Cx(&0))` STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`g pow 3 * b pow 2 = a pow 3 * h pow 2`;
        `~(g pow 3 - Cx(&27) * h pow 2 = Cx(&0))`;
        `~(a = Cx(&0))`] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(SPECL [`a / g`; `4`] EXISTS_COMPLEX_ROOT) THEN
    REWRITE_TAC[ARITH_EQ] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `mu:complex` THEN DISCH_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`mu pow 4 = a / g`; `~(a = Cx(&0))`; `~(g = Cx(&0))`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(g = Cx(&0)) /\ ~(h = Cx(&0))` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`g pow 3 * b pow 2 = a pow 3 * h pow 2`;
      `~(g pow 3 - Cx(&27) * h pow 2 = Cx(&0))`;
      `~(a = Cx(&0))`; `~(b = Cx(&0))`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`b * g / (a * h)`; `2`] EXISTS_COMPLEX_ROOT) THEN
  REWRITE_TAC[ARITH_EQ] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `mu:complex` THEN DISCH_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`mu pow 2 = b * g / (a * h)`;
    `g pow 3 * b pow 2 = a pow 3 * h pow 2`;
    `~(a = Cx(&0))`; `~(b = Cx(&0))`; `~(g = Cx(&0))`; `~(h = Cx(&0))`] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The scaled function nu^2 wp t (nu z).                                     *)
(* ------------------------------------------------------------------------- *)

let LIM_AT_0_SCALE = prove
 (`!f:complex->complex l nu.
        ~(nu = Cx(&0)) /\ (f --> l) (at (Cx(&0)))
        ==> ((\z. f(nu * z)) --> l) (at (Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`at (Cx(&0))`; `\z:complex. nu * z`; `f:complex->complex`;
                 `Cx(&0)`; `l:complex`] LIM_COMPOSE_AT) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `Cx(&0) = nu * Cx(&0)` (fun th ->
      GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th])
    THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC LIM_COMPLEX_MUL THEN REWRITE_TAC[LIM_CONST; LIM_AT_ID];
    REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `&1` THEN
    REWRITE_TAC[REAL_LT_01; dist; COMPLEX_SUB_RZERO; NORM_POS_LT;
                COMPLEX_VEC_0] THEN
    ASM_SIMP_TAC[COMPLEX_ENTIRE]]);;

let WP_SCALED_DERIVATIVE = prove
 (`!t nu z. t IN upper_halfplane /\ ~(nu * z IN lattice t)
            ==> ((\z. nu pow 2 * wp t (nu * z)) has_complex_derivative
                 nu pow 3 * wpd t (nu * z)) (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:complex. nu * z`; `wp t`; `nu:complex`;
                 `wpd t (nu * z)`; `z:complex`] COMPLEX_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_WP]];
    DISCH_THEN(MP_TAC o SPEC `nu pow 2` o
      MATCH_MP HAS_COMPLEX_DERIVATIVE_LMUL_AT) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[]
     `a = b ==> (f has_complex_derivative a) net
                ==> (f has_complex_derivative b) net`) THEN
    CONV_TAC COMPLEX_RING]);;

let WP_SCALED_ODE = prove
 (`!t nu z. t IN upper_halfplane /\ ~(nu * z IN lattice t)
            ==> (nu pow 3 * wpd t (nu * z)) pow 2 =
                Cx(&4) * (nu pow 2 * wp t (nu * z)) pow 3 -
                (nu pow 4 * wg2 t) * (nu pow 2 * wp t (nu * z)) -
                nu pow 6 * wg3 t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `nu * z:complex`] WEIERSTRASS_ODE) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let WP_SCALED_LIMITS = prove
 (`!t nu. t IN upper_halfplane /\ ~(nu = Cx(&0))
          ==> ((\z. z pow 2 * (nu pow 2 * wp t (nu * z))) --> Cx(&1))
              (at (Cx(&0))) /\
              ((\z. z pow 3 * (nu pow 3 * wpd t (nu * z))) --> --Cx(&2))
              (at (Cx(&0))) /\
              ((\z. nu pow 2 * wp t (nu * z) - inv(z pow 2)) --> Cx(&0))
              (at (Cx(&0)))`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`\w. w pow 2 * (wp t w - Cx(&0))`; `Cx(&1)`;
                   `nu:complex`] LIM_AT_0_SCALE) THEN
    ASM_SIMP_TAC[WP_POLE_LIM] THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING;
    MP_TAC(ISPECL [`\w. w pow 3 * wpd t w`; `--Cx(&2)`;
                   `nu:complex`] LIM_AT_0_SCALE) THEN
    ASM_SIMP_TAC[WPD_POLE_LIM] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING;
    MP_TAC(ISPECL [`\w. wp t w - inv(w pow 2)`; `Cx(&0)`;
                   `nu:complex`] LIM_AT_0_SCALE) THEN
    ASM_SIMP_TAC[WP_SUB_INV_LIM_0] THEN
    DISCH_THEN(MP_TAC o SPEC `nu pow 2` o MATCH_MP LIM_COMPLEX_LMUL) THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `z = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_POW_ZERO; ARITH_EQ;
                    COMPLEX_INV_0; COMPLEX_SUB_RZERO] THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN UNDISCH_TAC `~(nu = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of a solution of y'^2 = 4y^3 - ay - b with pole 1/z^2 at 0.    *)
(* ------------------------------------------------------------------------- *)

let POLE_DIFF_HOLOMORPHIC = prove
 (`!P1 P2 D1 D2 r.
        &0 < r /\
        (!z. z IN ball(Cx(&0),r) /\ ~(z = Cx(&0))
             ==> (P1 has_complex_derivative D1 z) (at z) /\
                 (P2 has_complex_derivative D2 z) (at z)) /\
        ((\z. P1 z - P2 z) --> Cx(&0)) (at (Cx(&0)))
        ==> (\z. if z = Cx(&0) then Cx(&0) else P1 z - P2 z)
            holomorphic_on ball(Cx(&0),r)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NO_ISOLATED_SINGULARITY THEN
  EXISTS_TAC `{Cx(&0)}` THEN REWRITE_TAC[OPEN_BALL; FINITE_SING] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `x = Cx(&0)` THENL
     [ASM_REWRITE_TAC[CONTINUOUS_AT] THEN
      MATCH_MP_TAC LIM_TRANSFORM_AT THEN
      MAP_EVERY EXISTS_TAC [`\z. (P1:complex->complex) z - P2 z`; `&1`] THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN
      X_GEN_TAC `z:complex` THEN
      REWRITE_TAC[dist; COMPLEX_SUB_RZERO; NORM_POS_LT; COMPLEX_VEC_0] THEN
      SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_TRANSFORM_AT THEN
      MAP_EVERY EXISTS_TAC
       [`\z. (P1:complex->complex) z - P2 z`; `norm(x:complex)`] THEN
      ASM_REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0] THEN CONJ_TAC THENL
       [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        UNDISCH_TAC `dist(w:complex,x) < norm x` THEN
        ASM_REWRITE_TAC[dist; COMPLEX_SUB_LZERO; NORM_NEG; REAL_LT_REFL];
        MATCH_MP_TAC CONTINUOUS_SUB THEN CONJ_TAC THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT THEN
        ASM_MESON_TAC[]]];
    ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_DIFF; OPEN_BALL; FINITE_IMP_CLOSED;
                 FINITE_SING] THEN
    X_GEN_TAC `x:complex` THEN REWRITE_TAC[IN_DIFF; IN_SING] THEN
      STRIP_TAC THEN
    EXISTS_TAC `(D1:complex->complex) x - D2 x` THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\z. (P1:complex->complex) z - P2 z`; `norm(x:complex)`] THEN
    ASM_REWRITE_TAC[NORM_POS_LT; COMPLEX_VEC_0] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `dist(w:complex,x) < norm x` THEN
      ASM_REWRITE_TAC[dist; COMPLEX_SUB_LZERO; NORM_NEG; REAL_LT_REFL];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN ASM_MESON_TAC[]]]);;

let POLE_ODE_UNIQUE = prove
 (`!P1 P2 D1 D2 a b r.
        &0 < r /\
        (!z. z IN ball(Cx(&0),r) /\ ~(z = Cx(&0))
             ==> (P1 has_complex_derivative D1 z) (at z) /\
                 (P2 has_complex_derivative D2 z) (at z) /\
                 D1 z pow 2 = Cx(&4) * P1 z pow 3 - a * P1 z - b /\
                 D2 z pow 2 = Cx(&4) * P2 z pow 3 - a * P2 z - b) /\
        ((\z. z pow 2 * P1 z) --> Cx(&1)) (at (Cx(&0))) /\
        ((\z. z pow 2 * P2 z) --> Cx(&1)) (at (Cx(&0))) /\
        ((\z. z pow 3 * D1 z) --> --Cx(&2)) (at (Cx(&0))) /\
        ((\z. z pow 3 * D2 z) --> --Cx(&2)) (at (Cx(&0))) /\
        ((\z. P1 z - P2 z) --> Cx(&0)) (at (Cx(&0)))
        ==> !z. z IN ball(Cx(&0),r) /\ ~(z = Cx(&0)) ==> P1 z = P2 z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "D")
   (CONJUNCTS_THEN2 (LABEL_TAC "L1") (CONJUNCTS_THEN2 (LABEL_TAC "L2")
   (CONJUNCTS_THEN2 (LABEL_TAC "M1") (CONJUNCTS_THEN2 (LABEL_TAC "M2")
    (LABEL_TAC "U"))))))) THEN
  MP_TAC(SPECL [`P1:complex->complex`; `P2:complex->complex`;
                `D1:complex->complex`; `D2:complex->complex`; `r:real`]
    POLE_DIFF_HOLOMORPHIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "D" (MP_TAC o SPEC `z:complex`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `u = \z. if z = Cx(&0) then Cx(&0) else P1 z - P2 z` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!z. ~(z = Cx(&0)) ==> (u:complex->complex) z = P1 z - P2 z`
  (LABEL_TAC "uval") THENL
   [EXPAND_TAC "u" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:complex->complex)(Cx(&0)) = Cx(&0)` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `?c. !w. w IN ball(Cx(&0),r) ==> (u:complex->complex) w = c`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `c:complex` (LABEL_TAC "const")) THEN
    SUBGOAL_THEN `c = Cx(&0)` SUBST_ALL_TAC THENL
     [USE_THEN "const" (MP_TAC o SPEC `Cx(&0)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[CENTRE_IN_BALL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    USE_THEN "const"
     (MP_TAC o C MATCH_MP (ASSUME `(z:complex) IN ball(Cx(&0),r)`)) THEN
    USE_THEN "uval" (MP_TAC o C MATCH_MP (ASSUME `~(z = Cx(&0))`)) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_SUB_0];
    ALL_TAC] THEN
  REFUTE_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`u:complex->complex`; `ball(Cx(&0),r)`; `Cx(&0)`]
    HOLOMORPHIC_FACTOR_ZERO_NONCONSTANT) THEN
  ASM_REWRITE_TAC[OPEN_BALL; CONNECTED_BALL; CENTRE_IN_BALL] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN `rho:real`
   (X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fac") (LABEL_TAC "gnz"))))))))) THEN
  SUBGOAL_THEN `(g:complex->complex) continuous at (Cx(&0)) /\
                complex_derivative g continuous at (Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `complex_derivative g holomorphic_on ball(Cx(&0),rho)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_COMPLEX_DERIVATIVE THEN
      ASM_REWRITE_TAC[OPEN_BALL];
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC(MESON[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_BALL;
      CENTRE_IN_BALL; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON]
     `&0 < rho /\ (f:complex->complex) holomorphic_on ball(Cx(&0),rho)
      ==> f continuous at (Cx(&0))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ball(Cx(&0),rho) /\ ~(z = Cx(&0))
        ==> (Cx(&m) * g z + z * complex_derivative g z) *
            (z pow 3 * D1 z + z pow 3 * D2 z) =
            g z * (Cx(&4) * ((z pow 2 * P1 z) pow 2 +
                             (z pow 2 * P1 z) * (z pow 2 * P2 z) +
                             (z pow 2 * P2 z) pow 2) - a * z pow 4)`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:complex) IN ball(Cx(&0),r)` ASSUME_TAC THENL
     [UNDISCH_TAC `ball(Cx(&0),rho) SUBSET ball(Cx(&0),r)` THEN
      UNDISCH_TAC `(z:complex) IN ball(Cx(&0),rho)` THEN SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "D" (MP_TAC o SPEC `z:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `(g has_complex_derivative complex_derivative g z) (at z)`
    ASSUME_TAC THENL
     [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `ball(Cx(&0),rho)` THEN ASM_REWRITE_TAC[OPEN_BALL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(u has_complex_derivative
       (Cx(&m) * (z - Cx(&0)) pow (m - 1) * g z +
        (z - Cx(&0)) pow m * complex_derivative g z)) (at z)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      MAP_EVERY EXISTS_TAC
       [`\w. (w - Cx(&0)) pow m * (g:complex->complex) w`;
        `ball(Cx(&0),rho)`] THEN
      ASM_SIMP_TAC[OPEN_BALL; FACTOR_DERIVATIVE] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      CONV_TAC SYM_CONV THEN USE_THEN "fac" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(D1:complex->complex) z - D2 z =
      Cx(&m) * (z - Cx(&0)) pow (m - 1) * g z +
      (z - Cx(&0)) pow m * complex_derivative g z`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
      MAP_EVERY EXISTS_TAC [`u:complex->complex`; `z:complex`] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT THEN
      MAP_EVERY EXISTS_TAC
       [`\w. (P1:complex->complex) w - P2 w`; `norm(z:complex)`] THEN
      ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_SUB; NORM_POS_LT; COMPLEX_VEC_0] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      CONV_TAC SYM_CONV THEN USE_THEN "uval" MATCH_MP_TAC THEN
      DISCH_TAC THEN UNDISCH_TAC `dist(w:complex,z) < norm z` THEN
      ASM_REWRITE_TAC[dist; COMPLEX_SUB_LZERO; NORM_NEG; REAL_LT_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:complex) pow m = z * z pow (m - 1)` ASSUME_TAC THENL
     [SUBGOAL_THEN `m = SUC(m - 1)`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [UNDISCH_TAC `0 < m` THEN ARITH_TAC; REWRITE_TAC[complex_pow]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((z:complex) pow (m - 1) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
    USE_THEN "uval" (MP_TAC o C MATCH_MP (ASSUME `~(z = Cx(&0))`)) THEN
    USE_THEN "fac"
     (MP_TAC o C MATCH_MP (ASSUME `(z:complex) IN ball(Cx(&0),rho)`)) THEN
    UNDISCH_TAC
     `(D1:complex->complex) z - D2 z =
      Cx(&m) * (z - Cx(&0)) pow (m - 1) * g z +
      (z - Cx(&0)) pow m * complex_derivative g z` THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
    MAP_EVERY UNDISCH_TAC
     [`(D1:complex->complex) z pow 2 =
       Cx(&4) * (P1:complex->complex) z pow 3 - a * P1 z - b`;
      `(D2:complex->complex) z pow 2 =
       Cx(&4) * (P2:complex->complex) z pow 3 - a * P2 z - b`;
      `(z:complex) pow m = z * z pow (m - 1)`;
      `~((z:complex) pow (m - 1) = Cx(&0))`; `~(z = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\z. (Cx(&m) * g z + z * complex_derivative g z) *
          (z pow 3 * D1 z + z pow 3 * D2 z)) -->
     (Cx(&m) * g(Cx(&0)) + Cx(&0) * complex_derivative g (Cx(&0))) *
     (--Cx(&2) + --Cx(&2))) (at (Cx(&0))) /\
    ((\z. g z * (Cx(&4) * ((z pow 2 * P1 z) pow 2 +
                           (z pow 2 * P1 z) * (z pow 2 * P2 z) +
                           (z pow 2 * P2 z) pow 2) - a * z pow 4)) -->
     g(Cx(&0)) * (Cx(&4) * (Cx(&1) pow 2 + Cx(&1) * Cx(&1) + Cx(&1) pow 2) -
                  a * Cx(&0) pow 4)) (at (Cx(&0)))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[CONTINUOUS_AT]) THEN
    REPEAT CONJ_TAC THEN
    REPEAT(FIRST
     [FIRST_ASSUM MATCH_ACCEPT_TAC;
      REWRITE_TAC[ETA_AX] THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
      MATCH_ACCEPT_TAC LIM_CONST;
      MATCH_ACCEPT_TAC LIM_AT_ID;
      MATCH_MP_TAC LIM_ADD THEN CONJ_TAC;
      MATCH_MP_TAC LIM_SUB THEN CONJ_TAC;
      MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC;
      MATCH_MP_TAC LIM_COMPLEX_POW]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx(&m) * g(Cx(&0)) + Cx(&0) * complex_derivative g (Cx(&0))) *
    (--Cx(&2) + --Cx(&2)) =
    g(Cx(&0)) * (Cx(&4) * (Cx(&1) pow 2 + Cx(&1) * Cx(&1) + Cx(&1) pow 2) -
                 a * Cx(&0) pow 4)`
  MP_TAC THENL
   [MATCH_MP_TAC(ISPEC `at (Cx(&0))` LIM_UNIQUE) THEN
    EXISTS_TAC
     `\z. (Cx(&m) * g z + z * complex_derivative g z) *
          (z pow 3 * D1 z + z pow 3 * D2 z)` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN
    MATCH_MP_TAC LIM_TRANSFORM_AT THEN
    EXISTS_TAC
     `\z. g z * (Cx(&4) * ((z pow 2 * P1 z) pow 2 +
                           (z pow 2 * P1 z) * (z pow 2 * P2 z) +
                           (z pow 2 * P2 z) pow 2) - a * z pow 4)` THEN
    EXISTS_TAC `rho:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[dist; COMPLEX_SUB_RZERO; NORM_POS_LT; COMPLEX_VEC_0] THEN
    STRIP_TAC THEN CONV_TAC SYM_CONV THEN USE_THEN "key" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_BALL_CX0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((g:complex->complex)(Cx(&0)) = Cx(&0))` ASSUME_TAC THENL
   [USE_THEN "gnz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL];
    DISCH_TAC] THEN
  SUBGOAL_THEN `Cx(&m) = --Cx(&3)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(Cx(&m) * g(Cx(&0)) + Cx(&0) * complex_derivative g (Cx(&0))) *
       (--Cx(&2) + --Cx(&2)) =
       g(Cx(&0)) * (Cx(&4) * (Cx(&1) pow 2 + Cx(&1) * Cx(&1) +
                              Cx(&1) pow 2) - a * Cx(&0) pow 4)`;
      `~((g:complex->complex)(Cx(&0)) = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN
    MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Local facts about the lattice and the poles.                              *)
(* ------------------------------------------------------------------------- *)

let LATTICE_MEMBER = prove
 (`!t x. x IN lattice t <=>
         ?m n. x = Cx(real_of_int m) * t + Cx(real_of_int n)`,
  REWRITE_TAC[lattice; IN_IMAGE; IN_UNIV; EXISTS_PAIR_THM; mf_lat; FST; SND]);;

let INT_LAT_EQ_0 = prove
 (`!t x y. t IN upper_halfplane
           ==> (Cx(real_of_int x) * t + Cx(real_of_int y) = Cx(&0) <=>
                x = &0 /\ y = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `(x:int,y:int)`] LAT_EQ_0) THEN
  ASM_REWRITE_TAC[mf_lat; FST; SND; PAIR_EQ]);;

let LATTICE_ISOLATED = prove
 (`!t w. t IN upper_halfplane
         ==> ?d. &0 < d /\
                 !z. &0 < dist(z,w) /\ dist(z,w) < d ==> ~(z IN lattice t)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(w:complex) IN lattice t` THENL
   [EXISTS_TAC `inv(eisK t)` THEN ASM_SIMP_TAC[REAL_LT_INV_EQ; EISK_POS] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(z - w IN lattice t)` MP_TAC THENL
     [MATCH_MP_TAC NEAR_ZERO_NOT_IN_LATTICE THEN
      ASM_REWRITE_TAC[COMPLEX_SUB_0] THEN
      ASM_REWRITE_TAC[GSYM dist; DIST_NZ];
      ASM_SIMP_TAC[LATTICE_SUB_TRANSLATE]];
    MP_TAC(SPEC `t:complex` OPEN_LATTICE_COMPLEMENT) THEN
    ASM_REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
    DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN
    ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; SUBSET; IN_BALL] THEN
    MATCH_MP_TAC MONO_EXISTS THEN MESON_TAC[DIST_SYM]]);;

let LATTICE_SCALED_ISOLATED = prove
 (`!t nu w. t IN upper_halfplane /\ ~(nu = Cx(&0))
            ==> ?d. &0 < d /\
                    !z. &0 < dist(z,w) /\ dist(z,w) < d
                        ==> ~(nu * z IN lattice t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `nu * w:complex`] LATTICE_ISOLATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < norm(nu:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  EXISTS_TAC `d / norm(nu:complex)` THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[dist] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[dist; GSYM COMPLEX_SUB_LDISTRIB; COMPLEX_NORM_MUL] THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN
  UNDISCH_TAC `norm(z - w:complex) < d / norm(nu:complex)` THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC);;

let LIM_AT_SCALE = prove
 (`!f:complex->complex l nu w.
        ~(nu = Cx(&0)) /\ (f --> l) (at (nu * w))
        ==> ((\z. f(nu * z)) --> l) (at w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`at (w:complex)`; `\z:complex. nu * z`; `f:complex->complex`;
                 `nu * w:complex`; `l:complex`] LIM_COMPOSE_AT) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_COMPLEX_MUL THEN REWRITE_TAC[LIM_CONST; LIM_AT_ID];
    REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `&1` THEN
    REWRITE_TAC[REAL_LT_01; GSYM DIST_NZ] THEN
    ASM_SIMP_TAC[COMPLEX_EQ_MUL_LCANCEL]]);;

let WP_POLE_LIM_AT = prove
 (`!t w. t IN upper_halfplane /\ w IN lattice t
         ==> ((\z. (z - w) pow 2 * wp t z) --> Cx(&1)) (at w)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[LIM_AT_ZERO] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_RING `(w + x) - w:complex = x`] THEN
  MATCH_MP_TAC LIM_TRANSFORM_AT THEN
  EXISTS_TAC `\z. z pow 2 * (wp t z - Cx(&0))` THEN
  EXISTS_TAC `inv(eisK t)` THEN
  ASM_SIMP_TAC[WP_POLE_LIM; REAL_LT_INV_EQ; EISK_POS] THEN
  X_GEN_TAC `x:complex` THEN
  REWRITE_TAC[dist; COMPLEX_SUB_RZERO; NORM_POS_LT; COMPLEX_VEC_0] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(x IN lattice t)` ASSUME_TAC THENL
   [MATCH_MP_TAC NEAR_ZERO_NOT_IN_LATTICE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[COMPLEX_ADD_SYM] THEN ASM_SIMP_TAC[WP_PERIODIC]);;

let WP_SCALED_POLE_LIM_AT = prove
 (`!t nu w. t IN upper_halfplane /\ ~(nu = Cx(&0)) /\ nu * w IN lattice t
            ==> ((\z. (z - w) pow 2 * (nu pow 2 * wp t (nu * z))) --> Cx(&1))
                (at w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. (z - nu * w) pow 2 * wp t z`; `Cx(&1)`;
                 `nu:complex`; `w:complex`] LIM_AT_SCALE) THEN
  ASM_SIMP_TAC[WP_POLE_LIM_AT] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING);;

let POLE_NOT_CONTINUOUS = prove
 (`!f g:complex->complex w d.
        &0 < d /\
        (!z. &0 < dist(z,w) /\ dist(z,w) < d ==> f z = g z) /\
        ((\z. (z - w) pow 2 * f z) --> Cx(&1)) (at w) /\
        g continuous at w
        ==> F`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\z. (z - w) pow 2 * (g:complex->complex) z) --> Cx(&0) pow 2 * g w)
    (at w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LIM_COMPLEX_MUL THEN
    UNDISCH_TAC `(g:complex->complex) continuous at w` THEN
    REWRITE_TAC[CONTINUOUS_AT] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LIM_COMPLEX_POW THEN
    SUBGOAL_THEN `Cx(&0) = w - w`
     (fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL
     [CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_AT_ID; LIM_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&1) = Cx(&0) pow 2 * (g:complex->complex) w` MP_TAC THENL
   [MATCH_MP_TAC(ISPEC `at (w:complex)` LIM_UNIQUE) THEN
    EXISTS_TAC `\z. (z - w) pow 2 * (g:complex->complex) z` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN
    MATCH_MP_TAC LIM_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\z. (z - w) pow 2 * (f:complex->complex) z`; `d:real`] THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[COMPLEX_POW_ZERO; ARITH_EQ; COMPLEX_MUL_LZERO; CX_INJ] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Local equality of nu^2 wp t (nu z) and wp t' z forces equal lattices.     *)
(* ------------------------------------------------------------------------- *)

let WP_SCALED_LATTICE_EQ = prove
 (`!t t' nu r.
        t IN upper_halfplane /\ t' IN upper_halfplane /\ ~(nu = Cx(&0)) /\
            &0 < r /\
        (!z. z IN ball(Cx(&0),r) /\ ~(z = Cx(&0))
             ==> nu pow 2 * wp t (nu * z) = wp t' z)
        ==> !z. z IN lattice t' <=> nu * z IN lattice t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "loc"))))) THEN
  ABBREV_TAC `S = {z | nu * z IN lattice t} UNION lattice t'` THEN
  SUBGOAL_THEN `!z. z IN S <=> nu * z IN lattice t \/ z IN lattice t'`
  (LABEL_TAC "Sdef") THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `open((:complex) DIFF S) /\ connected((:complex) DIFF S)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_DIFF THEN REWRITE_TAC[OPEN_UNIV] THEN
      MATCH_MP_TAC CLOSED_UNION THEN ASM_SIMP_TAC[LATTICE_CLOSED] THEN
      MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_UNIV THEN
      ASM_SIMP_TAC[LATTICE_CLOSED; CONTINUOUS_COMPLEX_MUL; CONTINUOUS_CONST;
                   CONTINUOUS_AT_ID];
      MATCH_MP_TAC CONNECTED_OPEN_DIFF_COUNTABLE THEN
      REWRITE_TAC[OPEN_UNIV; CONNECTED_UNIV; DIMINDEX_2; LE_REFL;
                  COUNTABLE_UNION; LATTICE_COUNTABLE] THEN
      MATCH_MP_TAC COUNTABLE_SUBSET THEN
      EXISTS_TAC `IMAGE (\x. inv nu * x) (lattice t)` THEN
      SIMP_TAC[COUNTABLE_IMAGE; LATTICE_COUNTABLE] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      EXISTS_TAC `nu * z:complex` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(nu = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t':complex`; `Cx(&0)`] LATTICE_ISOLATED) THEN
  MP_TAC(SPECL [`t:complex`; `nu:complex`; `Cx(&0)`]
    LATTICE_SCALED_ISOLATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d2"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1"))) THEN
  ABBREV_TAC `r0 = min r (min d1 d2) / &2` THEN
  SUBGOAL_THEN `&0 < r0 /\ r0 < r /\ r0 < d1 /\ r0 < d2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r0" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx r0 IN S)` ASSUME_TAC THENL
   [USE_THEN "Sdef" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THENL
     [USE_THEN "d2" MATCH_MP_TAC; USE_THEN "d1" MATCH_MP_TAC] THEN
    REWRITE_TAC[dist; COMPLEX_SUB_RZERO; COMPLEX_NORM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. ~(z IN S) ==> nu pow 2 * wp t (nu * z) = wp t' z`
  (LABEL_TAC "eq") THENL
   [MP_TAC(ISPECL
     [`\z. nu pow 2 * wp t (nu * z) - wp t' z`; `(:complex) DIFF S`;
      `((:complex) DIFF S) INTER ball(Cx(&0),r)`; `Cx r0`]
     ANALYTIC_CONTINUATION) THEN
    REWRITE_TAC[IN_DIFF; IN_UNIV; COMPLEX_SUB_0] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[INTER_SUBSET] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN] THEN
          X_GEN_TAC `x:complex` THEN REWRITE_TAC[IN_DIFF; IN_UNIV] THEN
          USE_THEN "Sdef" (fun th -> REWRITE_TAC[th; DE_MORGAN_THM]) THEN
          STRIP_TAC THEN EXISTS_TAC `nu pow 3 * wpd t (nu * x)` THEN
          MATCH_MP_TAC WP_SCALED_DERIVATIVE THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
          EXISTS_TAC `(:complex) DIFF lattice t'` THEN
          ASM_SIMP_TAC[WP_HOLOMORPHIC; ETA_AX] THEN
          REWRITE_TAC[SUBSET; IN_DIFF; IN_UNIV] THEN
          USE_THEN "Sdef" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[]];
        MATCH_MP_TAC LIMPT_OF_OPEN THEN
        ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL; IN_INTER; IN_DIFF; IN_UNIV] THEN
        REWRITE_TAC[IN_BALL_CX0; COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC;
        X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_INTER; IN_DIFF; IN_UNIV] THEN
        STRIP_TAC THEN USE_THEN "loc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN UNDISCH_TAC `~((w:complex) IN S)` THEN
        USE_THEN "Sdef" (fun th -> REWRITE_TAC[th]) THEN
        ASM_REWRITE_TAC[ZERO_IN_LATTICE]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `w:complex` THEN EQ_TAC THEN DISCH_TAC THEN
  REFUTE_THEN ASSUME_TAC THEN
  MP_TAC(SPECL [`t':complex`; `w:complex`] LATTICE_ISOLATED) THEN
  MP_TAC(SPECL [`t:complex`; `nu:complex`; `w:complex`]
    LATTICE_SCALED_ISOLATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q2:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q2"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1"))) THEN
  (SUBGOAL_THEN
    `!z. &0 < dist(z,w) /\ dist(z,w) < min q1 q2
         ==> nu pow 2 * wp t (nu * z) = wp t' z`
   (LABEL_TAC "near") THENL
    [X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
     USE_THEN "eq" MATCH_MP_TAC THEN
     USE_THEN "Sdef" (fun th -> REWRITE_TAC[th; DE_MORGAN_THM]) THEN
     CONJ_TAC THENL
      [USE_THEN "q2" MATCH_MP_TAC; USE_THEN "q1" MATCH_MP_TAC] THEN
     ASM_REWRITE_TAC[];
     ALL_TAC]) THENL
   [MATCH_MP_TAC POLE_NOT_CONTINUOUS THEN
    MAP_EVERY EXISTS_TAC
     [`wp t'`; `\z. nu pow 2 * wp t (nu * z)`; `w:complex`; `min q1 q2`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_MIN];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "near" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC WP_POLE_LIM_AT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT THEN
      EXISTS_TAC `nu pow 3 * wpd t (nu * w)` THEN
      MATCH_MP_TAC WP_SCALED_DERIVATIVE THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC POLE_NOT_CONTINUOUS THEN
    MAP_EVERY EXISTS_TAC
     [`\z. nu pow 2 * wp t (nu * z)`; `wp t'`; `w:complex`; `min q1 q2`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_MIN];
      REPEAT STRIP_TAC THEN
      USE_THEN "near" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC WP_SCALED_POLE_LIM_AT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT THEN
      EXISTS_TAC `wpd t' w` THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_WP THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Homothetic lattices Z t + Z and Z t' + Z: t' is in the SL2(Z)-orbit of t. *)
(* ------------------------------------------------------------------------- *)

let LATTICE_HOMOTHETY_SL2Z = prove
 (`!t t' nu. t IN upper_halfplane /\ t' IN upper_halfplane /\ ~(nu = Cx(&0)) /\
             (!z. z IN lattice t' <=> nu * z IN lattice t)
             ==> ?A. A IN group_carrier modular_group /\
                 t' = fractional_linear A t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hom")))) THEN
  SUBGOAL_THEN
   `nu IN lattice t /\ nu * t' IN lattice t /\
    t / nu IN lattice t' /\ inv nu IN lattice t'`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "hom" (MP_TAC o SPEC `Cx(&1)`) THEN
      REWRITE_TAC[ONE_IN_LATTICE; COMPLEX_MUL_RID];
      USE_THEN "hom" (MP_TAC o SPEC `t':complex`) THEN
      REWRITE_TAC[T_IN_LATTICE];
      USE_THEN "hom" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `nu * t / nu = t` SUBST1_TAC THENL
       [UNDISCH_TAC `~(nu = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
        REWRITE_TAC[T_IN_LATTICE]];
      USE_THEN "hom" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RINV; ONE_IN_LATTICE]];
    ALL_TAC] THEN
  REWRITE_TAC[LATTICE_MEMBER] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c:int` (X_CHOOSE_TAC `d:int`))
   (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `a:int` (X_CHOOSE_TAC `b:int`))
    (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `p:int` (X_CHOOSE_TAC `q:int`))
     (X_CHOOSE_THEN `r:int` (X_CHOOSE_TAC `s:int`))))) THEN
  SUBGOAL_THEN
   `p * a + q * c = &1 /\ p * b + q * d = &0 /\
    r * a + s * c = &0 /\ r * b + s * d = &1:int`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`t:complex`; `p * a + q * c - &1:int`; `p * b + q * d:int`]
      INT_LAT_EQ_0) THEN
    MP_TAC(ISPECL [`t:complex`; `r * a + s * c:int`; `r * b + s * d - &1:int`]
      INT_LAT_EQ_0) THEN
    ASM_REWRITE_TAC[int_add_th; int_mul_th; int_sub_th; int_of_num_th;
                    CX_ADD; CX_MUL; CX_SUB] THEN
    MATCH_MP_TAC(TAUT `p2 /\ p1 /\ (q2 /\ q1 ==> r)
                       ==> (p2 <=> q2) ==> (p1 <=> q1) ==> r`) THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`nu = Cx(real_of_int c) * t + Cx(real_of_int d)`;
        `nu * t' = Cx(real_of_int a) * t + Cx(real_of_int b)`;
        `inv nu = Cx(real_of_int r) * t' + Cx(real_of_int s)`;
        `~(nu = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD;
      MAP_EVERY UNDISCH_TAC
       [`nu = Cx(real_of_int c) * t + Cx(real_of_int d)`;
        `nu * t' = Cx(real_of_int a) * t + Cx(real_of_int b)`;
        `t / nu = Cx(real_of_int p) * t' + Cx(real_of_int q)`;
        `~(nu = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD;
      INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `t' = fractional_linear (ring_mat2 a b c d) t` ASSUME_TAC THENL
   [REWRITE_TAC[FRACTIONAL_LINEAR_MAT2] THEN
    MAP_EVERY UNDISCH_TAC
     [`nu = Cx(real_of_int c) * t + Cx(real_of_int d)`;
      `nu * t' = Cx(real_of_int a) * t + Cx(real_of_int b)`;
      `~(nu = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  EXISTS_TAC `(ring_mat2 a b c d:int^2^2)` THEN
  ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN
  SUBGOAL_THEN `(p * s - q * r) * (a * d - b * c) = &1:int` MP_TAC THENL
   [SUBGOAL_THEN
     `(p * s - q * r) * (a * d - b * c) =
      (p * a + q * c) * (r * b + s * d) - (p * b + q * d) *
        (r * a + s * c):int`
    SUBST1_TAC THENL [CONV_TAC INT_RING; ASM_REWRITE_TAC[]] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_MUL_EQ_1] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `t' IN upper_halfplane` THEN
  UNDISCH_TAC `t IN upper_halfplane` THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_FRACTIONAL_LINEAR;
                  INTEGER_MATRIX_DET_MAT2; int_neg_th; int_of_num_th;
                  INT_ARITH `~(-- &1:int = &1)`] THEN
  MP_TAC(SPECL [`Im t`; `norm(automorphy_factor (ring_mat2 a b c d) t) pow 2`]
         REAL_LE_DIV) THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The classification.                                                       *)
(* ------------------------------------------------------------------------- *)

let WP_SCALED_EQ_NEAR_0 = prove
 (`!t t' nu. t IN upper_halfplane /\ t' IN upper_halfplane /\ ~(nu = Cx(&0)) /\
             wg2 t' = nu pow 4 * wg2 t /\ wg3 t' = nu pow 6 * wg3 t
             ==> ?r. &0 < r /\
                     !z. z IN ball(Cx(&0),r) /\ ~(z = Cx(&0))
                         ==> nu pow 2 * wp t (nu * z) = wp t' z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t':complex`; `Cx(&0)`] LATTICE_ISOLATED) THEN
  MP_TAC(SPECL [`t:complex`; `nu:complex`; `Cx(&0)`]
    LATTICE_SCALED_ISOLATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d2"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1"))) THEN
  EXISTS_TAC `min d1 d2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  MATCH_MP_TAC POLE_ODE_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`\z. nu pow 3 * wpd t (nu * z)`; `wpd t'`; `wg2 t'`; `wg3 t'`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_MIN];
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_BALL_CX0; REAL_LT_MIN] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(nu * z IN lattice t) /\ ~(z IN lattice t')`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "d2" MATCH_MP_TAC; USE_THEN "d1" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[dist; COMPLEX_SUB_RZERO; NORM_POS_LT; COMPLEX_VEC_0];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC WP_SCALED_DERIVATIVE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_WP THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC WP_SCALED_ODE THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC WEIERSTRASS_ODE THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[WP_SCALED_LIMITS];
    MP_TAC(SPECL [`t':complex`; `Cx(&0)`] WP_POLE_LIM) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_RZERO];
    ASM_SIMP_TAC[WP_SCALED_LIMITS];
    ASM_SIMP_TAC[WPD_POLE_LIM];
    MP_TAC(SPECL [`t:complex`; `nu:complex`] WP_SCALED_LIMITS) THEN
    MP_TAC(SPEC `t':complex` WP_SUB_INV_LIM_0) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o C CONJ (ASSUME
     `((\z. wp t' z - inv(z pow 2)) --> Cx(&0)) (at (Cx(&0)))`)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP LIM_SUB) THEN
    REWRITE_TAC[COMPLEX_SUB_REFL] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING]);;

let JINV_EQ = prove
 (`!t t'. t IN upper_halfplane /\ t' IN upper_halfplane
          ==>
          (klein_j t = klein_j t'
           <=> ?A. A IN group_carrier modular_group /\
               t' = fractional_linear A t)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`wg2 t'`; `wg3 t'`; `wg2 t`; `wg3 t`] JINV_EQ_SCALE) THEN
    ASM_SIMP_TAC[WEIERSTRASS_DISCRIMINANT_NZ; GSYM JINV_WEIERSTRASS] THEN
    DISCH_THEN(X_CHOOSE_THEN `nu:complex` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC LATTICE_HOMOTHETY_SL2Z THEN EXISTS_TAC `nu:complex` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`t:complex`; `t':complex`; `nu:complex`]
      WP_SCALED_EQ_NEAR_0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC WP_SCALED_LATTICE_EQ THEN EXISTS_TAC `r:real` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_SIMP_TAC[KLEIN_J_FRACTIONAL_LINEAR]]);;

(* ------------------------------------------------------------------------- *)
(* Every nonsingular curve, by the scaling.                                  *)
(* ------------------------------------------------------------------------- *)
the_interface := mf_ecclass_saved_interface;;
