(* ========================================================================= *)
(* Maass cusp forms at the lowest eigenvalue are holomorphic: a Maass cusp   *)
(* form of weight k with the eigenvalue (k/2) (1 - k/2) is y^(k/2) times a   *)
(* holomorphic cusp form of weight k, and a square integrable harmonic       *)
(* function of weight one is a holomorphic cusp form; by Green's theorem on  *)
(* the fundamental domain of the modular group.                              *)
(*                                                                           *)
(* For a holomorphic cusp form p of weight k for a subgroup G of finite      *)
(* index of the modular group, y^(k/2) p is a Maass cusp form of weight k    *)
(* with the eigenvalue (k/2) (1 - k/2) of hyperbolic_laplacian               *)
(* (real_of_int k) (CUSP_FORMS_MAASS_CUSP_FORMS of Modular/maass_forms.ml).  *)
(* This file proves the converse, for every integer k, and the statement     *)
(* for weight one that Modular/harmonic_weight_one.ml stops short of: the    *)
(* shadow xi_1 f of a square integrable function f of weight one vanishes.   *)
(* Both say that the shadow xi_k f of a function f of weight k vanishes if   *)
(* it is holomorphic and f is small at the cusps; in the literature, that    *)
(* the Petersson norm of xi_k f is the pairing of Bruinier and Funke of f    *)
(* with xi_k f, which vanishes for such f.                                   *)
(*                                                                           *)
(* Notation: G is a subgroup of finite index of the modular group, written   *)
(* G subgroup_of modular_group /\ FINITE(group_cosets modular_group G);      *)
(* H is the upper half-plane and y = Im z; xi_k f is shadow_operator k f =   *)
(* 2 i y^k cnj(dbar f) of Modular/harmonic_weight_one.ml, with dbar f =      *)
(* wirtinger_dbar f of 100/green.ml; f |_k g is modular_slash k g f, and     *)
(* "f has the weight k for G" is                                             *)
(*   !g z. g IN G /\ z IN upper_halfplane ==> modular_slash k g f z = f z;   *)
(* "continuously differentiable" is continuously_differentiable 1            *)
(* upper_halfplane f of Modular/horocycle_coefficients.ml.                   *)
(*                                                                           *)
(* Main results:                                                             *)
(*   MAASS_CUSP_FORMS_LOWEST_EIGENVALUE, _EQ: for every integer k and        *)
(*     f in maass_cusp_forms k G (Cx(k/2 (1 - k/2))), the function           *)
(*     \z. Cx(Im z rpow (--(real_of_int k / &2))) * f z is in                *)
(*     cusp_forms k G. So f is such a Maass cusp form iff f = y^(k/2) p      *)
(*     on H for some p in cusp_forms k G.                                    *)
(*   MAASS_CUSP_FORMS_LOWEST_EIGENVALUE_EQ_0,                                *)
(*     MAASS_CUSP_FORMS_WEIGHT_ZERO_HARMONIC: for k <= 0 such an f vanishes  *)
(*     on H; so a Maass cusp form of weight 0 with the eigenvalue 0          *)
(*     vanishes.                                                             *)
(*   MAASS_CUSP_FORMS_LOWEST_EIGENVALUE_CNJ, _CNJ_EQ: the mirror statement.  *)
(*     The Maass cusp forms of weight k with the eigenvalue                  *)
(*     (-k/2) (1 + k/2), the lowest eigenvalue of the weight -k, are the     *)
(*     functions y^(-k/2) cnj(p) with p in cusp_forms (--k) G.               *)
(*   CUSP_FORMS_SHADOW_OPERATOR_HOLOMORPHIC, SHADOW_OPERATOR_EQ_0_CUSPIDAL:  *)
(*     let f be continuously differentiable on H, of weight k for G, with    *)
(*     xi_k f holomorphic on H, and let f |_k g tend to 0 at +i oo for       *)
(*     every g in the modular group. Then xi_k f = 0 on H, and f is in       *)
(*     cusp_forms k G. Nothing is assumed about xi_k f at the cusps. The     *)
(*     condition on f is needed: E_2(z) - 3 / (pi y) has the weight 2 for    *)
(*     the modular group (MODULAR_SLASH_EISENSTEIN_E_2_NONHOLOMORPHIC of     *)
(*     Modular/derivatives.ml), and its shadow is the constant 3 / pi        *)
(*     (SHADOW_OPERATOR_EISENSTEIN_E_2_NONHOLOMORPHIC).                      *)
(*   SHADOW_OPERATOR_EQ_0_SQUARE_INTEGRABLE, HARMONIC_WEIGHT_ONE_CUSP_FORMS: *)
(*     let f be continuously differentiable on H, of weight one for G,       *)
(*     with xi_1 f holomorphic on H, and let |f |_1 g|^2 / y be integrable   *)
(*     over the strip 0 <= Re z <= 1, 1 <= Im z for every g in the modular   *)
(*     group. Then xi_1 f = 0 on H, and f is in cusp_forms (&1) G.           *)
(*   HARMONIC_WEIGHT_ONE_HOLOMORPHIC: under the hypotheses of                *)
(*     SHADOW_OPERATOR_CUSP_FORMS_CHARACTER of                               *)
(*     Modular/harmonic_weight_one.ml (the law of weight one with a          *)
(*     Dirichlet character c mod n > 0 in place of the invariance under      *)
(*     G), f is in cusp_forms_character (&1) n c. So in                      *)
(*     HARMONIC_WEIGHT_ONE_HECKE_CUSP_FORM of that file the cusp form h      *)
(*     can be taken to be f itself.                                          *)
(*   COMPLEX_GREEN_MODULAR_CUT_DOMAIN, _INVARIANT,                           *)
(*     COMPLEX_GREEN_MODULAR_FUNDAMENTAL_DOMAIN: Green's theorem on          *)
(*     D_Y = {z | z IN modular_fundamental_domain /\ Im z <= Y}, the         *)
(*     fundamental domain cut at the height Y >= 1. For h continuously       *)
(*     differentiable on H, dbar h is integrable over D_Y, and 2 i times     *)
(*     its integral is the integral of h dz over the right side, the top     *)
(*     side and the left side of D_Y minus that over the arc of the unit     *)
(*     circle from exp(pi i / 3) to exp(2 pi i / 3). If h(z + 1) = h(z)      *)
(*     and h(-1/z) = z^2 h(z) on H (h has the weight 2 for the modular       *)
(*     group), this is - horocycle_coefficient h (&0) Y, minus the           *)
(*     constant term of h at the height Y. If moreover h tends to 0 at       *)
(*     +i oo and dbar h is absolutely integrable over the fundamental        *)
(*     domain, the integral of dbar h over the fundamental domain is 0.      *)
(*   SHADOW_OPERATOR_PETERSSON_CUT_DOMAIN: the pairing identity. Let f be    *)
(*     continuously differentiable of weight k for G with xi_k f             *)
(*     holomorphic, r a set of representatives of the cosets G x, and        *)
(*     S_x = xi_k f |_(2-k) x. The integral over D_Y of the sum over x in    *)
(*     r of S_x cnj(S_x) y^((2-k)-2), the integrand of the Petersson         *)
(*     products of weight 2 - k, is the constant term at the height Y of     *)
(*     h = sum over x in r of (f |_k x) S_x. Here h has the weight 2 for     *)
(*     the modular group and dbar h = (i / 2) sum S_x cnj(S_x) y^(-k)        *)
(*     (MODULAR_SLASH_TRACE_MUL_SHADOW_OPERATOR).                            *)
(*     SHADOW_OPERATOR_EQ_0_HOROCYCLE: so xi_k f = 0 on H if the constant    *)
(*     term of h is small at arbitrarily large heights.                      *)
(*   SHADOW_OPERATOR_MODULAR_FORMS, SHADOW_OPERATOR_CUSP_FORMS: let f be     *)
(*     continuously differentiable of weight k for G with xi_k f             *)
(*     holomorphic. If f is bounded at every cusp, xi_k f is in              *)
(*     modular_forms (&2 - k) G; if moreover the constant terms of f at      *)
(*     the cusps vanish, xi_k f is in cusp_forms (&2 - k) G. With            *)
(*     CUSP_FORMS_NONPOSITIVE_WEIGHT_GEN (cusp forms of weight k <= 0 for    *)
(*     G vanish) the second statement gives the first theorem for k >= 2     *)
(*     without Green's theorem. Both come from                               *)
(*     SHADOW_OPERATOR_HOROCYCLE_COEFFICIENTS: for f of period 1 with        *)
(*     f = O(exp(b y)), b < 2 pi, the Fourier coefficients of xi_k f of      *)
(*     negative index vanish, and the constant one if the constant term      *)
(*     of f vanishes (for a period p > 0 and b p < 2 pi:                     *)
(*     SHADOW_OPERATOR_PERIODIC_BOUNDED, _LIM_NULL).                         *)
(*   HOLOMORPHIC_ON_SHADOW_OPERATOR_EIGENFUNCTION: for f twice               *)
(*     continuously differentiable on H, xi_k f is holomorphic on H iff      *)
(*     y^(k/2) f is an eigenfunction of hyperbolic_laplacian                 *)
(*     (real_of_int k) with the eigenvalue (k/2) (1 - k/2); for k = 1        *)
(*     this is HOLOMORPHIC_ON_SHADOW_OPERATOR_HYPERBOLIC_LAPLACIAN of        *)
(*     Modular/harmonic_weight_one.ml.                                       *)
(*                                                                           *)
(* General lemmas, in the first section: REALLIM_RPOW_MUL_EXP_NEG            *)
(* (y^a exp(-c y) tends to 0); HAS_VECTOR_DERIVATIVE_EXP_RPOW_GROWTH (a      *)
(* complex function u of a real variable with u' = c exp(a y) y^r that is    *)
(* O(exp(b y)) with b < a has c = 0); SQRT_3_DIV_2,                          *)
(* COMPLEX_NORM_1_BOUNDS, CEXP_II_PI3, RE_VSUM_MUL_CNJ_CX;                   *)
(* HOROCYCLE_COEFFICIENT_MUL_BOUND (the square of a Fourier coefficient of   *)
(* f g on a horocycle is at most sup |g|^2 times the integral of |f|^2);     *)
(* MODULAR_SLASH_TRACE_INVARIANT (the sum of the f |_k x over                *)
(* representatives x of the cosets of G has the weight k for the modular     *)
(* group if f has the weight k for G, holomorphic or not);                   *)
(* CUSP_FORMS_NONPOSITIVE_WEIGHT_GEN; MODULAR_SLASH_RPOW_NEG_MUL             *)
(* (y^(-k/2) f |_k g = y^(-k/2) maass_slash k g f).                          *)
(*                                                                           *)
(* Method. For twice continuously differentiable f,                          *)
(*   xi_(2-k) (xi_k f) = k y f_y - Delta_k f                                 *)
(* (SHADOW_OPERATOR_SHADOW_OPERATOR of Modular/maass_forms.ml) and           *)
(*   Delta_k (y^(k/2) f) =                                                   *)
(*   y^(k/2) (Delta_k f - k y f_y) + (k/2) (1 - k/2) y^(k/2) f,              *)
(* so the eigen-equation of y^(k/2) f says that xi_(2-k) (xi_k f) = 0,       *)
(* that is, that xi_k f is holomorphic. At a cusp the Fourier coefficients   *)
(* c_m(y) of f on horocycles satisfy                                         *)
(*   (exp(2 pi m y) c_m(y))' = cnj(s_(-m)) exp(4 pi m y) / y^k               *)
(* with the coefficients s_m exp(-2 pi m y) of xi_k f                        *)
(* (HAS_VECTOR_DERIVATIVE_HOROCYCLE_COEFFICIENT_SHADOW of                    *)
(* Modular/harmonic_weight_one.ml), so a nonzero s_(-m), m > 0, makes c_m    *)
(* grow like exp(2 pi m y) / y^k. For the vanishing of xi_k f, the function  *)
(* h = sum over x of (f |_k x) (xi_k f |_(2-k) x) has the weight 2 for the   *)
(* modular group, and dbar h = 2 i y^k sum |dbar (f |_k x)|^2, because       *)
(* xi_k (f |_k x) = xi_k f |_(2-k) x is holomorphic. Green's theorem         *)
(* (COMPLEX_GREEN of 100/green.ml, which has the winding number on the       *)
(* whole plane and needs no simple path) is applied to two closed paths      *)
(* around convex sets: the boundary of the rectangle -1/2 <= Re z <= 1/2,    *)
(* sqrt 3 / 2 <= Im z <= Y and the boundary of the cap |z| <= 1,             *)
(* Im z >= sqrt 3 / 2, a chord and an arc of the unit circle. D_Y is the     *)
(* rectangle without the cap, the winding numbers are 1 inside and 0         *)
(* outside (WINDING_NUMBER_RECTANGLE of Multivariate/cauchy.ml; for the      *)
(* cap WINDING_NUMBER_EQ_1 with WINDING_NUMBER_LT_1 for the arc;             *)
(* WINDING_NUMBER_ZERO_OUTSIDE), and the two integrals over the chord        *)
(* cancel. On the boundary of D_Y the vertical sides cancel since            *)
(* h(z + 1) = h(z), the integral over the arc vanishes since z |-> -1/z      *)
(* reverses the arc and leaves h dz invariant                                *)
(* (PATH_INTEGRAL_UNIT_ARC_INVERSION), and the top side gives minus the      *)
(* constant term of h. So that constant term is the integral over D_Y of a   *)
(* nonnegative function. If it is small at arbitrarily large Y, this         *)
(* function vanishes on an open set, and xi_k f vanishes by the identity     *)
(* theorem. For a cuspidal f the constant term of h tends to 0 because       *)
(* xi_k f is bounded at the cusps (SHADOW_OPERATOR_MODULAR_FORMS). For a     *)
(* square integrable f of weight one, xi_1 f |_1 x tends to 0                *)
(* (SHADOW_OPERATOR_PERIODIC_SQUARE_INTEGRABLE of                            *)
(* Modular/harmonic_weight_one.ml), and the integral of |f |_1 x|^2 over     *)
(* the horocycle of height Y is at most 1 at arbitrarily large Y             *)
(* (FUBINI_HOROCYCLE_STRIP_NORM_POW_2, INTEGRABLE_HALFLINE_LT_INV of that    *)
(* file), which bounds the constant term through Bessel's inequality on      *)
(* the horocycle (HOROCYCLE_COEFFICIENT_MUL_BOUND).                          *)
(*                                                                           *)
(* References: J. H. Bruinier and J. Funke, On two geometric theta lifts,    *)
(* Duke Math. J. 125 (2004), section 3 (the operator xi_k and the            *)
(* pairing); W. Duke, J. Friedlander and H. Iwaniec, The subconvexity        *)
(* problem for Artin L-functions, section 4, and D. Bump, Automorphic        *)
(* Forms and Representations, section 2.1 (the operators of weight k).       *)
(* ========================================================================= *)

needs "Modular/maass_forms.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Real and complex analysis: y^a exp(-c y) tends to 0 as y tends to         *)
(* +oo; and a complex function u of a real variable with the derivative      *)
(* c exp(a y) y^r for y >= y0 > 0 that is O(exp(b y)) with b < a has c = 0   *)
(* (otherwise the real part of u / c grows by at least q exp(a' y) from y    *)
(* to y + 1, for some q > 0 and b < a' < a).                                 *)
(* ------------------------------------------------------------------------- *)

let REALLIM_RPOW_MUL_EXP_NEG = prove
 (`!a c. &0 < c
         ==> ((\y. y rpow a * exp(--(c * y))) ---> &0) at_posinfinity`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&1`; `a:real`; `c / &2`; `&1`; `&1`]
    REAL_RPOW_LE_EXP_SMALL) THEN
  ASM_REWRITE_TAC[REAL_LT_01; REAL_HALF; REAL_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `max (&1) (&2 * (abs C + &1) / (c * e))` THEN
  X_GEN_TAC `y:real` THEN REWRITE_TAC[real_ge; REAL_MAX_LE] THEN
  STRIP_TAC THEN REWRITE_TAC[REAL_SUB_RZERO] THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < y rpow a /\ &0 < exp(--(c * y))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT; REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < y rpow a * exp(--(c * y))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  ABBREV_TAC `v = exp(c / &2 * y)` THEN
  SUBGOAL_THEN `&0 < c * e /\ &0 < c * y` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(abs C + &1) / e < v /\ &1 <= v` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `c / &2 * y` REAL_EXP_LE_X) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `&1 + x <= v ==> z <= x ==> z < v`)) THEN
    SUBGOAL_THEN `(abs C + &1) / e = c / &2 * (&2 * (abs C + &1) / (c * e))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < c` THEN UNDISCH_TAC `&0 < e` THEN
      CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--(c * y)) = inv v * inv v` SUBST_ALL_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[GSYM REAL_EXP_NEG; GSYM REAL_EXP_ADD] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < v` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LET_TRANS `(abs C + &1) * inv v` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `abs C + v <= d ==> x <= C + v ==> x <= d`) THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID; REAL_LE_RADD] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
    UNDISCH_TAC `(abs C + &1) / e < v` THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN REWRITE_TAC[REAL_MUL_SYM]]);;

let HAS_VECTOR_DERIVATIVE_EXP_RPOW_GROWTH = prove
 (`!u:real^1->complex c a r b B y0.
        &0 < y0 /\ b < a /\
        (!y. y0 <= y
             ==> (u has_vector_derivative c * Cx(exp(a * y) * y rpow r))
                 (at (lift y))) /\
        (!y. y0 <= y ==> norm(u(lift y)) <= B * exp(b * y))
        ==> c = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  ABBREV_TAC `a' = (a + b) / &2` THEN
  SUBGOAL_THEN `b < a' /\ a' < a` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a'" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `?q. &0 < q /\
        !y. y0 <= y ==> q * exp(a' * y) <= exp(a * y) * y rpow r`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `--r:real`; `a - a':real`; `&1`; `y0:real`]
      REAL_RPOW_LE_EXP_SMALL) THEN
    ASM_REWRITE_TAC[REAL_LT_01; REAL_SUB_LT; REAL_MUL_LID] THEN
    DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
    EXISTS_TAC `inv(abs C + &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `exp(a * y) = exp(a' * y) * exp((a - a') * y)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    SUBGOAL_THEN `&0 < y rpow r /\ &1 <= exp((a - a') * y)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RPOW_POS_LT] THEN
      MP_TAC(SPEC `(a - a') * y:real` REAL_EXP_LE_X) THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &1 + x <= v ==> &1 <= v`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `v = exp((a - a') * y)` THEN
    ABBREV_TAC `p = y rpow r` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real`) THEN
    ASM_REWRITE_TAC[RPOW_NEG] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < abs C + &1` ASSUME_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `inv x <= y <=> &1 / x <= y`] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS `(C + v) * p:real` THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `inv p * p:real` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
      GEN_REWRITE_TAC RAND_CONV
       [REAL_ARITH `(v * p) * c = (c * v) * p:real`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID; REAL_LE_RADD] THEN
      MATCH_MP_TAC(REAL_ARITH `abs C * &1 <= d ==> C <= d`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y0 <= y
        ==> (q * exp(--abs a')) * exp(a' * y) <=
            Re(inv c * (u:real^1->complex)(lift(y + &1))) -
            Re(inv c * u(lift y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\t. inv c * (u:real^1->complex) t -
           Cx((q * exp(--abs a')) * exp(a' * y)) * Cx(drop t)`;
      `\t:real^1. Cx(exp(a * drop t) * drop t rpow r) -
                  Cx((q * exp(--abs a')) * exp(a' * y))`;
      `lift y`; `lift(y + &1)`] HAS_VECTOR_DERIVATIVE_RE_INCREASING) THEN
    REWRITE_TAC[LIFT_DROP; IN_INTERVAL_1; REAL_ARITH `y <= y + &1`] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `x:real^1` THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THENL
         [SUBGOAL_THEN
           `Cx(exp(a * drop x) * drop x rpow r) =
            inv c * c * Cx(exp(a * drop x) * drop x rpow r)`
          SUBST1_TAC THENL
           [UNDISCH_TAC `~(c = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
            ALL_TAC] THEN
          MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
          UNDISCH_TAC
           `!y. y0 <= y
                ==> ((u:real^1->complex) has_vector_derivative
                     c * Cx(exp(a * y) * y rpow r)) (at (lift y))` THEN
          DISCH_THEN(MP_TAC o SPEC `drop(x:real^1)`) THEN
          REWRITE_TAC[LIFT_DROP; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
          COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING];
        REWRITE_TAC[GSYM CX_SUB; RE_CX; REAL_SUB_LE] THEN
        TRANS_TAC REAL_LE_TRANS `q * exp(a' * drop x)` THEN CONJ_TAC THENL
         [REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN
          ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_MONO_LE] THEN
          MP_TAC(SPECL [`abs a'`; `abs(drop x - y)`; `&1`] REAL_LE_LMUL) THEN
          REWRITE_TAC[GSYM REAL_ABS_MUL; REAL_ABS_POS] THEN
          ASM_REAL_ARITH_TAC;
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]];
      REWRITE_TAC[RE_SUB; GSYM CX_MUL; RE_CX] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `M = (norm(inv c:complex) * abs B * (exp b + &1)) /
        (q * exp(--abs a'))` THEN
  SUBGOAL_THEN `&0 < q * exp(--abs a')` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y0 <= y ==> exp((a' - b) * y) <= M` ASSUME_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN EXPAND_TAC "M" THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `exp(b * y)` THEN
    REWRITE_TAC[REAL_EXP_POS_LT] THEN
    SUBGOAL_THEN
     `(exp((a' - b) * y) * q * exp(--abs a')) * exp(b * y) =
      (q * exp(--abs a')) * exp(a' * y)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ARITH `(d * q * e) * b = (q * e) * d * b:real`] THEN
      REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check
     (fun th -> free_in `q:real` (concl th) && free_in `Re` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `r <= s ==> l <= r ==> l <= s`) THEN
    SUBGOAL_THEN
     `!t. y0 <= t
          ==> abs(Re(inv c * (u:real^1->complex)(lift t))) <=
              norm(inv c:complex) * abs B * exp(b * t)`
    ASSUME_TAC THENL
     [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `norm(inv c * (u:real^1->complex)(lift t))` THEN
      REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[NORM_POS_LE] THEN
      TRANS_TAC REAL_LE_TRANS `B * exp(b * t)` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `y:real` th) THEN MP_TAC(SPEC `y + &1` th)) THEN
    ASM_SIMP_TAC[REAL_ARITH `y0 <= y ==> y0 <= y + &1`] THEN
    REWRITE_TAC[REAL_ARITH `b * (y + &1) = b + b * y`; REAL_EXP_ADD] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y0 + (abs M + &1) / (a' - b)`) THEN
  REWRITE_TAC[NOT_IMP; REAL_NOT_LE] THEN
  SUBGOAL_THEN `&0 < a' - b /\ &0 <= (abs M + &1) / (a' - b)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `(a' - b) * (y0 + (abs M + &1) / (a' - b))` REAL_EXP_LE_X) THEN
  SUBGOAL_THEN
   `(a' - b) * (y0 + (abs M + &1) / (a' - b)) =
    (a' - b) * y0 + abs M + &1`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < a' - b` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (a' - b) * y0` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Elementary facts: sqrt 3 / 2; a complex number compared with the unit     *)
(* circle in terms of its real and imaginary parts; exp(pi i / 3) and        *)
(* exp(2 pi i / 3); and the real part of a sum of terms u cnj(u) t.          *)
(* ------------------------------------------------------------------------- *)

let SQRT_3_DIV_2 = prove
 (`&0 < sqrt(&3) / &2 /\ sqrt(&3) / &2 < &1 /\
   (sqrt(&3) / &2) pow 2 = &3 / &4`,
  SUBGOAL_THEN `&0 < sqrt(&3) /\ sqrt(&3) pow 2 = &3` STRIP_ASSUME_TAC THENL
   [SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_OF_NUM_LT; REAL_POS; ARITH];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_POW_DIV] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `abs x < abs(&2) ==> x / &2 < &1`) THEN
  ASM_REWRITE_TAC[REAL_LT_SQUARE_ABS] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let COMPLEX_NORM_1_BOUNDS = prove
 (`!z. (&1 <= norm z <=> &1 <= Re z pow 2 + Im z pow 2) /\
       (norm z <= &1 <=> Re z pow 2 + Im z pow 2 <= &1) /\
       (&1 < norm z <=> &1 < Re z pow 2 + Im z pow 2) /\
       (norm z < &1 <=> Re z pow 2 + Im z pow 2 < &1) /\
       (norm z = &1 <=> Re z pow 2 + Im z pow 2 = &1)`,
  GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_SQNORM] THEN
  MP_TAC(ISPECL [`&1`; `norm(z:complex)`] REAL_LE_SQUARE_ABS) THEN
  MP_TAC(ISPECL [`norm(z:complex)`; `&1`] REAL_LE_SQUARE_ABS) THEN
  MP_TAC(ISPECL [`&1`; `norm(z:complex)`] REAL_LT_SQUARE_ABS) THEN
  MP_TAC(ISPECL [`norm(z:complex)`; `&1`] REAL_LT_SQUARE_ABS) THEN
  REWRITE_TAC[REAL_ABS_NORM; REAL_ABS_NUM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

let CEXP_II_PI3 = prove
 (`cexp(ii * Cx(pi / &3)) = Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2) /\
   cexp(ii * Cx(&2 * pi / &3)) = Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)`,
  REWRITE_TAC[REAL_ARITH `&2 * pi / &3 = pi - pi / &3`] THEN
  REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; COS_SUB; SIN_SUB;
              COS_PI3; SIN_PI3; COS_PI; SIN_PI] THEN
  REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
              IM_MUL_II] THEN
  REAL_ARITH_TAC);;

let RE_VSUM_MUL_CNJ_CX = prove
 (`!(u:A->complex) r t.
        FINITE r
        ==> Re(vsum r (\x. u x * cnj(u x) * Cx t)) =
            sum r (\x. norm(u x) pow 2 * t)`,
  SIMP_TAC[RE_VSUM] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ; GSYM CX_POW; GSYM CX_MUL;
              RE_CX]);;

(* ------------------------------------------------------------------------- *)
(* Fourier coefficients on horocycles: the square of a coefficient of a      *)
(* product f g is at most the square of a bound for |g| on the horocycle     *)
(* times the integral of |f|^2 over it (Bessel's inequality for one          *)
(* coefficient).                                                             *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_MUL_BOUND = prove
 (`!f g m y d.
        f continuous_on upper_halfplane /\ g continuous_on upper_halfplane /\
        &0 < y /\
        (!x. &0 <= x /\ x <= &1 ==> norm(g(Cx x + ii * Cx y)) <= d)
        ==> norm(horocycle_coefficient (\z. f z * g z) m y) pow 2 <=
            d pow 2 *
            real_integral (real_interval[&0,&1])
                          (\x. norm(f(Cx x + ii * Cx y)) pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. (f:complex->complex) z * g z`; `y:real`; `{m:int}`]
   HOROCYCLE_COEFFICIENT_BESSEL) THEN
  ASM_SIMP_TAC[FINITE_SING; SUM_SING; CONTINUOUS_ON_COMPLEX_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN
   `!h:complex->complex.
        h continuous_on upper_halfplane
        ==> (\x. norm(h(Cx x + ii * Cx y)) pow 2) real_integrable_on
            real_interval[&0,&1]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\x. (h:complex->complex)(Cx(drop x) + ii * Cx y)`; `&0`; `&1`]
     REAL_INTEGRABLE_NORM_POW_2) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_HOROCYCLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. norm((f:complex->complex)(Cx x + ii * Cx y)) pow 2)
    real_integrable_on real_interval[&0,&1] /\
    (\x. norm((f:complex->complex)(Cx x + ii * Cx y) *
              g(Cx x + ii * Cx y)) pow 2)
    real_integrable_on real_interval[&0,&1]`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `\z. (f:complex->complex) z * g z`) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[CONTINUOUS_ON_COMPLEX_MUL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_INTEGRAL_LMUL] THEN
  MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL] THEN
  X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; REAL_POW_MUL] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* Forms on subgroups: the trace over representatives of the cosets G x      *)
(* of a function of weight k for G, holomorphic or not, has the weight k     *)
(* for the modular group; cusp forms of weight k <= 0 vanish; and the        *)
(* slash of weight k of y^(-k/2) f is y^(-k/2) times the translate of f in   *)
(* Maass's normalization.                                                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_TRACE_INVARIANT = prove
 (`!k G r f.
        G subgroup_of modular_group /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z)
        ==> !g z. g IN group_carrier modular_group /\ z IN upper_halfplane
                  ==> modular_slash k g
                        (\z. vsum r (\x. modular_slash k x f z)) z =
                      vsum r (\x. modular_slash k x f z)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODULAR_SLASH_VSUM] THEN
  REWRITE_TAC[ETA_AX] THEN
  MP_TAC(SPECL
   [`k:int`; `group_carrier modular_group`; `G:int^2^2->bool`;
    `r:int^2^2->bool`; `f:complex->complex`; `g:int^2^2`]
   MODULAR_SLASH_COSET_PERMUTES) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_OF_IMP_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->int^2^2` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `vsum r ((\x. modular_slash k x f z) o (p:int^2^2->int^2^2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[o_THM];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_BIJECTION THEN
    RULE_ASSUM_TAC(REWRITE_RULE[PERMUTES_ALT]) THEN ASM_REWRITE_TAC[]]);;

let CUSP_FORMS_NONPOSITIVE_WEIGHT_GEN = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        k <= &0 /\ f IN cusp_forms k G
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `k:int = &0` THENL
   [UNDISCH_TAC `f IN cusp_forms k G` THEN
    ASM_SIMP_TAC[CUSP_FORMS_WEIGHT_ZERO_GEN];
    MATCH_MP_TAC MODULAR_FORMS_NEGATIVE_WEIGHT_GEN THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `G:int^2^2->bool`] THEN
    ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN ASM_INT_ARITH_TAC]);;

let MODULAR_SLASH_RPOW_NEG_MUL = prove
 (`!k g f z.
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> modular_slash k g
              (\w. Cx(Im w rpow (--(real_of_int k / &2))) * f w) z =
            Cx(Im z rpow (--(real_of_int k / &2))) * maass_slash k g f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `g:int^2^2`; `f:complex->complex`; `z:complex`]
    MAASS_SLASH_MODULAR_SLASH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RPOW_NEG; CX_INV] THEN
  SUBGOAL_THEN `~(Cx(Im z rpow (real_of_int k / &2)) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; RPOW_POS_LT];
    CONV_TAC COMPLEX_FIELD]);;

(* ========================================================================= *)
(* The shadow operator of weight k.                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For f twice continuously differentiable on the upper half-plane,          *)
(* xi_k f is holomorphic iff y^(k/2) f is an eigenfunction of the Laplacian  *)
(* of weight k with the eigenvalue (k/2) (1 - k/2). If xi_k f = 0, f is      *)
(* holomorphic, and a cusp form if it has the weight k and tends to 0 at     *)
(* the cusps. The shadow of a translate f |_k g is the translate of weight   *)
(* 2 - k of the shadow, and the shadow of a function of weight k for G has   *)
(* the weight 2 - k for G.                                                   *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_ON_SHADOW_OPERATOR_EIGENFUNCTION = prove
 (`!k f.
        continuously_differentiable 2 upper_halfplane f
        ==> (shadow_operator k f holomorphic_on upper_halfplane <=>
             !z. z IN upper_halfplane
                 ==> hyperbolic_laplacian (real_of_int k)
                       (\w. Cx(Im w rpow (real_of_int k / &2)) * f w) z =
                     Cx(real_of_int k / &2 * (&1 - real_of_int k / &2)) *
                     Cx(Im z rpow (real_of_int k / &2)) * f z)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UPPER_HALFPLANE;
           GSYM complex_differentiable] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `z IN upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`real_of_int k`; `real_of_int k / &2`; `f:complex->complex`;
    `upper_halfplane`; `z:complex`] HYPERBOLIC_LAPLACIAN_RPOW_MUL) THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; SUBSET_REFL] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:int`; `f:complex->complex`; `z:complex`]
    SHADOW_OPERATOR_SHADOW_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`&2 - k:int`; `shadow_operator k f`; `z:complex`]
    SHADOW_OPERATOR_EQ_0) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT THEN
      MAP_EVERY EXISTS_TAC [`1`; `upper_halfplane`] THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN
      MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_SHADOW_OPERATOR THEN
      ASM_REWRITE_TAC[ARITH_RULE `SUC 1 = 2`];
      RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
      ASM_REAL_ARITH_TAC];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(Cx(Im z rpow (real_of_int k / &2)) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; RPOW_POS_LT];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&2 * k / &2 * y = k * y`] THEN
  CONV_TAC COMPLEX_FIELD);;

let SHADOW_OPERATOR_EQ_0_IMP_HOLOMORPHIC = prove
 (`!k f.
        continuously_differentiable 1 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> shadow_operator k f z = Cx(&0))
        ==> f holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UPPER_HALFPLANE;
           GSYM complex_differentiable] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:int`; `f:complex->complex`; `z:complex`]
    SHADOW_OPERATOR_EQ_0) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT THEN
    MAP_EVERY EXISTS_TAC [`1`; `upper_halfplane`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
    ASM_REAL_ARITH_TAC]);;

let SHADOW_OPERATOR_EQ_0_IMP_CUSP_FORMS = prove
 (`!k G f.
        continuously_differentiable 1 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        (!g. g IN group_carrier modular_group
             ==> (modular_slash k g f --> Cx(&0)) at_im_posinfinity) /\
        (!z. z IN upper_halfplane ==> shadow_operator k f z = Cx(&0))
        ==> f IN cusp_forms k G`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_CUSP_FORMS] THEN
  MATCH_MP_TAC SHADOW_OPERATOR_EQ_0_IMP_HOLOMORPHIC THEN
  EXISTS_TAC `k:int` THEN ASM_REWRITE_TAC[]);;

let SHADOW_OPERATOR_MODULAR_SLASH_HOLOMORPHIC = prove
 (`!k g f.
        g IN group_carrier modular_group /\
        continuously_differentiable 1 upper_halfplane f /\
        shadow_operator k f holomorphic_on upper_halfplane
        ==> shadow_operator k (modular_slash k g f) holomorphic_on
            upper_halfplane /\
            (!z. z IN upper_halfplane
                 ==> shadow_operator k (modular_slash k g f) z =
                     modular_slash (&2 - k) g (shadow_operator k f) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> shadow_operator k (modular_slash k g f) z =
            modular_slash (&2 - k) g (shadow_operator k f) z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SHADOW_OPERATOR_MODULAR_SLASH THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT THEN
    MAP_EVERY EXISTS_TAC [`1`; `upper_halfplane`] THEN
    ASM_SIMP_TAC[ARITH_EQ; FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`modular_slash (&2 - k) g (shadow_operator k f)`;
    `shadow_operator k (modular_slash k g f)`; `upper_halfplane`]
   HOLOMORPHIC_EQ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP]) THEN
  ASM_REWRITE_TAC[INT_LT_01]);;

let MODULAR_SLASH_SHADOW_OPERATOR_INVARIANT = prove
 (`!k G f.
        G SUBSET group_carrier modular_group /\
        continuously_differentiable 1 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z)
        ==> !g z. g IN G /\ z IN upper_halfplane
                  ==> modular_slash (&2 - k) g (shadow_operator k f) z =
                      shadow_operator k f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `g IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:int`; `g:int^2^2`; `f:complex->complex`; `z:complex`]
    SHADOW_OPERATOR_MODULAR_SLASH) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT THEN
    MAP_EVERY EXISTS_TAC [`1`; `upper_halfplane`] THEN
    ASM_SIMP_TAC[ARITH_EQ; FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SHADOW_OPERATOR_EQ THEN EXISTS_TAC `upper_halfplane` THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The shadow at a cusp. Let f be continuously differentiable of period      *)
(* 1 with xi_k f holomorphic, and f = O(exp(b y)) with b < 2 pi. The         *)
(* Fourier coefficients of xi_k f on horocycles are s_m exp(-2 pi m y), and  *)
(* s_m = 0 for m < 0: otherwise the coefficient of index -m of f would       *)
(* grow like exp(2 pi |m| y) / y^k. If the constant term of f vanishes,      *)
(* s_0 = 0 as well. So xi_k f is bounded at +i oo, and tends to 0 there in   *)
(* the second case; the same for a period p > 0 and b p < 2 pi, by a         *)
(* dilation.                                                                 *)
(* ------------------------------------------------------------------------- *)

let SHADOW_OPERATOR_HOROCYCLE_COEFFICIENTS = prove
 (`!k f b B y0.
        continuously_differentiable 1 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        shadow_operator k f holomorphic_on upper_halfplane /\
        b < &2 * pi /\ &0 < y0 /\
        (!z. y0 <= Im z ==> norm(f z) <= B * exp(b * Im z))
        ==> ?a. (!m y. &0 < y
                       ==> horocycle_coefficient (shadow_operator k f) m y =
                           a m * Cx(exp(--(&2 * pi * real_of_int m * y)))) /\
                (!m. m < &0 ==> a m = Cx(&0)) /\
                ((!y. y0 <= y ==> horocycle_coefficient f (&0) y = Cx(&0))
                 ==> a(&0) = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:complex->complex) continuous_on upper_halfplane /\
    (!w. w IN upper_halfplane ==> f differentiable (at w))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON THEN
      EXISTS_TAC `1` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
       [CONTINUOUSLY_DIFFERENTIABLE_1]) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> shadow_operator k f (z + Cx(&1)) = shadow_operator k f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SHADOW_OPERATOR_PERIODIC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `shadow_operator k f` HOROCYCLE_COEFFICIENT_HOLOMORPHIC) THEN
  ASM_REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `s:int->complex`) THEN
  EXISTS_TAC `s:int->complex` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!m:int. m <= &0 /\
            (m = &0
             ==> !y. y0 <= y ==> horocycle_coefficient f (&0) y = Cx(&0))
            ==> s m = Cx(&0)`
  ASSUME_TAC THENL
   [ALL_TAC;
    CONJ_TAC THENL
     [X_GEN_TAC `m:int` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
      DISCH_TAC THEN ASM_INT_ARITH_TAC;
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[INT_LE_REFL]]] THEN
  X_GEN_TAC `m:int` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. &0 < y
        ==> ((\t. Cx(exp(&2 * pi * real_of_int(--m) * drop t)) *
                  horocycle_coefficient f (--m) (drop t))
             has_vector_derivative
             cnj(s m) *
             Cx(exp((&4 * pi * real_of_int(--m)) * y) *
                y rpow (--(real_of_int k)))) (at (lift y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:int`; `f:complex->complex`; `--m:int`; `y:real`]
      HAS_VECTOR_DERIVATIVE_HOROCYCLE_COEFFICIENT_SHADOW) THEN
    ASM_SIMP_TAC[INT_NEG_NEG] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `exp((&4 * pi * real_of_int(--m)) * y) =
      exp(&2 * pi * real_of_int(--m) * y) *
      exp(--(&2 * pi * real_of_int m * y))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD; int_neg_th] THEN AP_TERM_TAC THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[RPOW_NEG; RPOW_ZPOW; CNJ_MUL; CNJ_CX; CX_DIV;
                CX_MUL; CX_INV; complex_div] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM CNJ_EQ_0] THEN
  ASM_CASES_TAC `m:int = &0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_EXP_RPOW_GROWTH THEN
    MAP_EVERY EXISTS_TAC
     [`\t. Cx(exp(&2 * pi * real_of_int(-- &0) * drop t)) *
           horocycle_coefficient f (-- &0) (drop t)`;
      `&4 * pi * real_of_int(-- &0)`; `--(real_of_int k)`; `-- &1`; `&0`;
      `y0:real`] THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN CONJ_TAC THENL
     [REWRITE_TAC[INT_NEG_0; int_of_num_th; REAL_MUL_RZERO] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THEN X_GEN_TAC `y:real` THEN DISCH_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[INT_NEG_0; COMPLEX_MUL_RZERO; COMPLEX_NORM_0;
                   REAL_MUL_LZERO; REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `m:int < &0` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= real_of_int(--m)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_le] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_EXP_RPOW_GROWTH THEN
  MAP_EVERY EXISTS_TAC
   [`\t. Cx(exp(&2 * pi * real_of_int(--m) * drop t)) *
         horocycle_coefficient f (--m) (drop t)`;
    `&4 * pi * real_of_int(--m)`; `--(real_of_int k)`;
    `&2 * pi * real_of_int(--m) + b`; `abs B`; `y0:real`] THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN
  SUBGOAL_THEN `&0 < pi * real_of_int(--m) /\ pi <= pi * real_of_int(--m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[PI_POS] THEN
      ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[PI_POS; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP] THEN
    REWRITE_TAC[REAL_ARITH `(a + b) * y:real = a * y + b * y`;
                REAL_EXP_ADD; GSYM REAL_MUL_ASSOC] THEN
    GEN_REWRITE_TAC RAND_CONV
     [REAL_ARITH `B * e * e':real = e * B * e'`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC HOROCYCLE_COEFFICIENT_BOUND THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `B * exp(b * y)` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `Cx x + ii * Cx y` o check
       (fun th -> free_in `B:real` (concl th))) THEN
      REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      REAL_ARITH_TAC]]);;

let SHADOW_OPERATOR_UNIT_PERIOD_BOUNDED = prove
 (`!k f b B y0.
        continuously_differentiable 1 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        shadow_operator k f holomorphic_on upper_halfplane /\
        b < &2 * pi /\ &0 < y0 /\
        (!z. y0 <= Im z ==> norm(f z) <= B * exp(b * Im z))
        ==> ?C. eventually (\z. norm(shadow_operator k f z) <= C)
                           at_im_posinfinity`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `a:int->complex` STRIP_ASSUME_TAC o
    MATCH_MP SHADOW_OPERATOR_HOROCYCLE_COEFFICIENTS) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`shadow_operator k f`; `a:int->complex`]
    HOROCYCLE_COEFFICIENT_QSERIES) THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SHADOW_OPERATOR_PERIODIC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
     [CONTINUOUSLY_DIFFERENTIABLE_1]) THEN
    SIMP_TAC[];
    DISCH_TAC] THEN
  MATCH_MP_TAC QSERIES_IMP_BOUNDED THEN
  MAP_EVERY EXISTS_TAC [`&1`; `\n. (a:int->complex)(&n)`; `&0`] THEN
  ASM_REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE]);;

let SHADOW_OPERATOR_UNIT_PERIOD_LIM_NULL = prove
 (`!k f b B y0.
        continuously_differentiable 1 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        shadow_operator k f holomorphic_on upper_halfplane /\
        b < &2 * pi /\ &0 < y0 /\
        (!z. y0 <= Im z ==> norm(f z) <= B * exp(b * Im z)) /\
        (!y. y0 <= y ==> horocycle_coefficient f (&0) y = Cx(&0))
        ==> (shadow_operator k f --> Cx(&0)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `f:complex->complex`; `b:real`; `B:real`; `y0:real`]
    SHADOW_OPERATOR_HOROCYCLE_COEFFICIENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int->complex` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC HOROCYCLE_COEFFICIENT_QSERIES_LIM_NULL THEN
  EXISTS_TAC `a:int->complex` THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SHADOW_OPERATOR_PERIODIC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
     [CONTINUOUSLY_DIFFERENTIABLE_1]) THEN
    SIMP_TAC[];
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    ASM_CASES_TAC `m:int = &0` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC]);;

let SHADOW_OPERATOR_DILATION_HOLOMORPHIC = prove
 (`!k f p.
        &0 < p /\ continuously_differentiable 1 upper_halfplane f /\
        shadow_operator k f holomorphic_on upper_halfplane
        ==> continuously_differentiable 1 upper_halfplane
              (\z. f(Cx p * z)) /\
            shadow_operator k (\w. f(Cx p * w)) holomorphic_on
            upper_halfplane /\
            (!z. z IN upper_halfplane
                 ==> shadow_operator k (\w. f(Cx p * w)) z =
                     Cx(p zpow (&1 - k)) * shadow_operator k f (Cx p * z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane ==> Cx p * z IN upper_halfplane`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX; REAL_LT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> shadow_operator k (\w. f(Cx p * w)) z =
            Cx(p zpow (&1 - k)) * shadow_operator k f (Cx p * z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SHADOW_OPERATOR_DILATION THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT THEN
    MAP_EVERY EXISTS_TAC [`1`; `upper_halfplane`] THEN
    ASM_SIMP_TAC[ARITH_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPOSE THEN
    EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC THEN
    SIMP_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_MUL;
             HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
    MP_TAC(ISPECL
     [`\z. Cx(p zpow (&1 - k)) * shadow_operator k f (Cx p * z)`;
      `shadow_operator k (\w. f(Cx p * w))`; `upper_halfplane`]
     HOLOMORPHIC_EQ) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MP_TAC(ISPECL
     [`\z:complex. Cx p * z`; `shadow_operator k f`;
      `upper_halfplane`; `upper_halfplane`]
     HOLOMORPHIC_ON_COMPOSE_GEN) THEN
    ASM_SIMP_TAC[o_DEF; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
                 HOLOMORPHIC_ON_ID]]);;

let SHADOW_OPERATOR_PERIODIC_BOUNDED = prove
 (`!k f p b B y0.
        &0 < p /\
        continuously_differentiable 1 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx p) = f z) /\
        shadow_operator k f holomorphic_on upper_halfplane /\
        b * p < &2 * pi /\ &0 < y0 /\
        (!z. y0 <= Im z ==> norm(f z) <= B * exp(b * Im z))
        ==> ?C. eventually (\z. norm(shadow_operator k f z) <= C)
                           at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `f:complex->complex`; `p:real`]
    SHADOW_OPERATOR_DILATION_HOLOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(p zpow (&1 - k)) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_ZPOW_EQ_0] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `\z. (f:complex->complex)(Cx p * z)`; `b * p:real`; `B:real`;
    `y0 / p:real`] SHADOW_OPERATOR_UNIT_PERIOD_BOUNDED) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_ADD_LDISTRIB; COMPLEX_MUL_RID] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
      ASM_SIMP_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX; REAL_LT_MUL];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `Cx p * z` o check
       (fun th -> free_in `B:real` (concl th))) THEN
      REWRITE_TAC[IM_MUL_CX; REAL_MUL_ASSOC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`C:real`; `c:real`] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`norm(inv(Cx(p zpow (&1 - k)))) * C`; `max (c * p) (&1)`] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `z / Cx p IN upper_halfplane /\ c <= Im(z / Cx p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; REAL_LT_DIV;
                 REAL_LE_RDIV_EQ] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z / Cx p`) THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `Cx p * z / Cx p = z` SUBST1_TAC THENL
   [SUBGOAL_THEN `~(Cx p = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `norm(inv(Cx(p zpow (&1 - k))))` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_LMUL)) THEN
  REWRITE_TAC[NORM_POS_LE; GSYM COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `~(Cx(p zpow (&1 - k)) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let SHADOW_OPERATOR_PERIODIC_LIM_NULL = prove
 (`!k f p b B y0.
        &0 < p /\
        continuously_differentiable 1 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx p) = f z) /\
        shadow_operator k f holomorphic_on upper_halfplane /\
        b * p < &2 * pi /\ &0 < y0 /\
        (!z. y0 <= Im z ==> norm(f z) <= B * exp(b * Im z)) /\
        (!y. y0 <= p * y
             ==> horocycle_coefficient (\z. f(Cx p * z)) (&0) y = Cx(&0))
        ==> (shadow_operator k f --> Cx(&0)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:int`; `f:complex->complex`; `p:real`]
    SHADOW_OPERATOR_DILATION_HOLOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(p zpow (&1 - k)) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_ZPOW_EQ_0] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `\z. (f:complex->complex)(Cx p * z)`; `b * p:real`; `B:real`;
    `y0 / p:real`] SHADOW_OPERATOR_UNIT_PERIOD_LIM_NULL) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_ADD_LDISTRIB; COMPLEX_MUL_RID] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
      ASM_SIMP_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX; REAL_LT_MUL];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `Cx p * z` o check
       (fun th -> free_in `B:real` (concl th))) THEN
      REWRITE_TAC[IM_MUL_CX; REAL_MUL_ASSOC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `y:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`shadow_operator k f`; `Cx(&0)`; `p:real`; `Cx(&0)`]
    LIM_AT_IM_POSINFINITY_AFFINE) THEN
  ASM_REWRITE_TAC[COMPLEX_ADD_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `inv(Cx(p zpow (&1 - k)))` o
    MATCH_MP LIM_NULL_COMPLEX_LMUL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] LIM_TRANSFORM_EVENTUALLY) THEN
  MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `~(Cx(p zpow (&1 - k)) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Hence, for f of weight k for a subgroup G of finite index with xi_k f     *)
(* holomorphic: if f is bounded at every cusp, xi_k f is a modular form of   *)
(* weight 2 - k for G, and a cusp form if moreover the constant terms of f   *)
(* at the cusps vanish.                                                      *)
(* ------------------------------------------------------------------------- *)

let SHADOW_OPERATOR_MODULAR_FORMS = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        continuously_differentiable 1 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        shadow_operator k f holomorphic_on upper_halfplane /\
        (!g. g IN group_carrier modular_group
             ==> ?B. eventually (\z. norm(modular_slash k g f z) <= B)
                                at_im_posinfinity)
        ==> shadow_operator k f IN modular_forms (&2 - k) G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[IN_MODULAR_FORMS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_SHADOW_OPERATOR_INVARIANT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:int`; `g:int^2^2`; `f:complex->complex`]
    SHADOW_OPERATOR_MODULAR_SLASH_HOLOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2` o check
   (fun th -> free_in `at_im_posinfinity` (concl th))) THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:real`; `c:real`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`] MODULAR_CUSP_WIDTH_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `modular_slash k g f`; `&(modular_cusp_width G g)`; `&0`;
    `B:real`; `max c (&1)`] SHADOW_OPERATOR_PERIODIC_BOUNDED) THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_EXP_0; REAL_MUL_RID; REAL_MAX_LE] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MODULAR_SLASH THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP]) THEN
      ASM_REWRITE_TAC[INT_LT_01];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:int`; `G:int^2^2->bool`; `f:complex->complex`; `g:int^2^2`;
        `&(modular_cusp_width G g):int`; `z:complex`]
       MODULAR_SLASH_PERIODIC) THEN
      ASM_SIMP_TAC[MODULAR_CUSP_WIDTH; int_of_num_th];
      MP_TAC PI_POS THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`C:real`; `d:real`] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `max d (&1)`] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_SIMP_TAC[]);;

let SHADOW_OPERATOR_CUSP_FORMS = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        continuously_differentiable 1 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        shadow_operator k f holomorphic_on upper_halfplane /\
        (!g. g IN group_carrier modular_group
             ==> ?B. eventually (\z. norm(modular_slash k g f z) <= B)
                                at_im_posinfinity) /\
        (!g y. g IN group_carrier modular_group /\ &0 < y
               ==> horocycle_coefficient
                     (\z. modular_slash k g f
                            (Cx(&(modular_cusp_width G g)) * z)) (&0) y =
                   Cx(&0))
        ==> shadow_operator k f IN cusp_forms (&2 - k) G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[IN_CUSP_FORMS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_SHADOW_OPERATOR_INVARIANT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:int`; `g:int^2^2`; `f:complex->complex`]
    SHADOW_OPERATOR_MODULAR_SLASH_HOLOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2` o check
   (fun th -> free_in `at_im_posinfinity` (concl th))) THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:real`; `c:real`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`] MODULAR_CUSP_WIDTH_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &(modular_cusp_width G g)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `modular_slash k g f`; `&(modular_cusp_width G g)`; `&0`;
    `B:real`; `max c (&1)`] SHADOW_OPERATOR_PERIODIC_LIM_NULL) THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_EXP_0; REAL_MUL_RID; REAL_MAX_LE] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MODULAR_SLASH THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP]) THEN
      ASM_REWRITE_TAC[INT_LT_01];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:int`; `G:int^2^2->bool`; `f:complex->complex`; `g:int^2^2`;
        `&(modular_cusp_width G g):int`; `z:complex`]
       MODULAR_SLASH_PERIODIC) THEN
      ASM_SIMP_TAC[MODULAR_CUSP_WIDTH; int_of_num_th];
      MP_TAC PI_POS THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      ASM_MESON_TAC[];
      X_GEN_TAC `y:real` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `!w. &1 <= w * y /\ (y <= &0 ==> w * y <= &0)
                                   ==> &0 < y`) THEN
      EXISTS_TAC `&(modular_cusp_width G g)` THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= w * --y ==> w * y <= &0`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] LIM_TRANSFORM_EVENTUALLY) THEN
  MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Green's theorem on the cut fundamental domain.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The cap |z| <= 1, Im z >= sqrt 3 / 2 below the fundamental domain: its    *)
(* bounds, the arc of the unit circle from exp(pi i / 3) to                  *)
(* exp(2 pi i / 3), the closed path made of the chord and the arc, and its   *)
(* winding numbers: 1 in the open cap, 0 outside the cap.                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_CAP_BOUNDS = prove
 (`(!z. abs(Re z) <= &1 / &2 /\ &1 <= norm z /\ &0 < Im z
        ==> sqrt(&3) / &2 <= Im z) /\
   (!z. norm z <= &1 /\ sqrt(&3) / &2 <= Im z
        ==> abs(Re z) <= &1 / &2 /\ Im z <= &1)`,
  REWRITE_TAC[COMPLEX_NORM_1_BOUNDS] THEN
  STRIP_ASSUME_TAC SQRT_3_DIV_2 THEN
  CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `&0 < s /\ &0 < y /\ abs s <= abs y ==> s <= y`) THEN
    ASM_REWRITE_TAC[REAL_LE_SQUARE_ABS] THEN
    MP_TAC(ISPECL [`Re z`; `&1 / &2`] REAL_LE_SQUARE_ABS) THEN
    ASM_REWRITE_TAC[REAL_ARITH `abs(&1 / &2) = &1 / &2`] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&3 / &4 <= Im z pow 2` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `abs x <= abs(&1 / &2) ==> abs x <= &1 / &2`);
      MATCH_MP_TAC(REAL_ARITH `abs x <= abs(&1) ==> x <= &1`)] THEN
    REWRITE_TAC[REAL_LE_SQUARE_ABS] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MP_TAC(SPEC `Re z` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC]);;

let PATH_IMAGE_MODULAR_ARC = prove
 (`!z. z IN path_image(partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3))
       ==> norm z = &1 /\ abs(Re z) <= &1 / &2 /\ sqrt(&3) / &2 <= Im z`,
  SIMP_TAC[PATH_IMAGE_PARTCIRCLEPATH; REAL_POS; PI_POS; REAL_ARITH
            `&0 < p ==> p / &3 <= &2 * p / &3`] THEN
  REWRITE_TAC[FORALL_IN_GSPEC; COMPLEX_ADD_LID; COMPLEX_MUL_LID] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT
   `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  REWRITE_TAC[NORM_CEXP_II] THEN CONJ_TAC THENL
   [REWRITE_TAC[RE_CEXP; RE_MUL_II; IM_MUL_II; IM_CX; RE_CX; REAL_NEG_0;
                REAL_EXP_0; REAL_MUL_LID] THEN
    MP_TAC(SPECL [`pi / &3`; `x:real`] COS_MONO_LE) THEN
    MP_TAC(SPECL [`x:real`; `&2 * pi / &3`] COS_MONO_LE) THEN
    REWRITE_TAC[REAL_ARITH `&2 * pi / &3 = pi - pi / &3`] THEN
    REWRITE_TAC[COS_SUB; COS_PI3; SIN_PI3; COS_PI; SIN_PI] THEN
    MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1 MODULAR_CAP_BOUNDS) THEN
    ASM_REWRITE_TAC[NORM_CEXP_II; REAL_LE_REFL] THEN
    REWRITE_TAC[IM_CEXP; RE_MUL_II; IM_MUL_II; IM_CX; RE_CX; REAL_NEG_0;
                REAL_EXP_0; REAL_MUL_LID] THEN
    MATCH_MP_TAC SIN_POS_PI THEN MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC]);;

let MODULAR_CAP_PATH = prove
 (`valid_path
    (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
     partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)) /\
   rectifiable_path
    (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
     partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)) /\
   pathfinish
    (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
     partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)) =
   pathstart
    (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
     partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)) /\
   path_image
    (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
     partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)) SUBSET
   {z | norm z <= &1 /\ sqrt(&3) / &2 <= Im z} /\
   convex {z | norm z <= &1 /\ sqrt(&3) / &2 <= Im z}`,
  SUBGOAL_THEN
   `pathfinish
     (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
               Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2))) =
    pathstart(partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3))`
  ASSUME_TAC THENL
   [REWRITE_TAC[PATHFINISH_LINEPATH; PATHSTART_PARTCIRCLEPATH;
                CEXP_II_PI3] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `convex {z | norm z <= &1 /\ sqrt(&3) / &2 <= Im z}`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{z | norm z <= &1 /\ sqrt(&3) / &2 <= Im z} =
      cball(Cx(&0),&1) INTER {z | Im z >= sqrt(&3) / &2}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_CBALL; dist;
                  COMPLEX_SUB_LZERO; NORM_NEG; real_ge];
      SIMP_TAC[CONVEX_INTER; CONVEX_CBALL; CONVEX_HALFSPACE_IM_GE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VALID_PATH_JOIN; VALID_PATH_LINEPATH;
               VALID_PATH_PARTCIRCLEPATH; RECTIFIABLE_PATH_JOIN;
               RECTIFIABLE_PATH_LINEPATH; RECTIFIABLE_PATH_PARTCIRCLEPATH;
               PATHSTART_JOIN; PATHFINISH_JOIN; PATH_IMAGE_JOIN] THEN
  REWRITE_TAC[PATHSTART_LINEPATH; PATHFINISH_PARTCIRCLEPATH; CEXP_II_PI3] THEN
  CONJ_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[UNION_SUBSET; PATH_IMAGE_LINEPATH] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SEGMENT_SUBSET_CONVEX THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[COMPLEX_NORM_1_BOUNDS; RE_ADD; IM_ADD; RE_CX; IM_CX;
                RE_MUL_II; IM_MUL_II; REAL_ADD_LID; REAL_ADD_RID;
                REAL_NEG_0; REAL_LE_REFL; SQRT_3_DIV_2] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP PATH_IMAGE_MODULAR_ARC) THEN
    REAL_ARITH_TAC]);;

let WINDING_NUMBER_MODULAR_CAP = prove
 (`(!z. norm z < &1 /\ sqrt(&3) / &2 < Im z
        ==> winding_number
             (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                       Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
              partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3),z) = Cx(&1)) /\
   (!z. ~(norm z <= &1 /\ sqrt(&3) / &2 <= Im z)
        ==> winding_number
             (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                       Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
              partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3),z) = Cx(&0))`,
  STRIP_ASSUME_TAC MODULAR_CAP_PATH THEN CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WINDING_NUMBER_ZERO_OUTSIDE THEN
    EXISTS_TAC `{z | norm z <= &1 /\ sqrt(&3) / &2 <= Im z}` THEN
    ASM_SIMP_TAC[VALID_PATH_IMP_PATH] THEN ASM_REWRITE_TAC[IN_ELIM_THM]] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  ABBREV_TAC
   `c = linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                 Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2))` THEN
  ABBREV_TAC `a = partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)` THEN
  SUBGOAL_THEN
   `~(z IN path_image(c:real^1->complex)) /\
    ~(z IN path_image(a:real^1->complex))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c"; "a"] THEN
    REWRITE_TAC[PATH_IMAGE_LINEPATH] THEN CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o MATCH_MP IN_SEGMENT_RE_IM) THEN
      REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o MATCH_MP PATH_IMAGE_MODULAR_ARC) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `path(c:real^1->complex) /\ path(a:real^1->complex) /\ valid_path a /\
    pathfinish c = pathstart a`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c"; "a"] THEN
    REWRITE_TAC[PATH_LINEPATH; PATH_PARTCIRCLEPATH;
                VALID_PATH_PARTCIRCLEPATH; PATHFINISH_LINEPATH;
                PATHSTART_PARTCIRCLEPATH; CEXP_II_PI3] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC WINDING_NUMBER_EQ_1 THEN
  ASM_SIMP_TAC[PATH_IMAGE_JOIN; IN_UNION; WINDING_NUMBER_JOIN; RE_ADD] THEN
  SUBGOAL_THEN
   `&0 < Re(winding_number(c,z)) /\
    abs(Re(winding_number(c,z))) < &1 / &2 /\
    &0 < Re(winding_number(a,z)) /\
    Re(winding_number(a,z)) < &1`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC WINDING_NUMBER_LINEPATH_POS_LT THEN
    REWRITE_TAC[COMPLEX_RING `(a + ii * s) - (b + ii * s) = a - b`;
                GSYM CX_SUB] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[COMPLEX_MUL_LID; IM_CNJ; IM_SUB; IM_ADD; IM_CX; IM_MUL_II;
                RE_CX] THEN
    ASM_REAL_ARITH_TAC;
    EXPAND_TAC "c" THEN MATCH_MP_TAC WINDING_NUMBER_LT_HALF_LINEPATH THEN
    UNDISCH_TAC `~(z IN path_image(c:real^1->complex))` THEN
    EXPAND_TAC "c" THEN
    REWRITE_TAC[PATH_IMAGE_LINEPATH];
    EXPAND_TAC "a" THEN MATCH_MP_TAC WINDING_NUMBER_PARTCIRCLEPATH_POS_LT THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN MP_TAC PI_POS THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC WINDING_NUMBER_LT_1 THEN EXISTS_TAC `z - ii` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC II_NZ THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN EXPAND_TAC "a" THEN
    DISCH_THEN(MP_TAC o MATCH_MP PATH_IMAGE_MODULAR_ARC) THEN
    REWRITE_TAC[COMPLEX_RING `z + t * ((z - ii) - z) = z - ii * t`] THEN
    UNDISCH_TAC `norm(z:complex) < &1` THEN
    REWRITE_TAC[COMPLEX_NORM_1_BOUNDS; RE_SUB; IM_SUB; RE_MUL_II; IM_MUL_II;
                RE_CX; IM_CX; REAL_NEG_0; REAL_SUB_RZERO] THEN
    STRIP_ASSUME_TAC SQRT_3_DIV_2 THEN
    DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`Im z - t`; `Im z`] REAL_LT_SQUARE_ABS) THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The fundamental domain cut at the height Y >= 1 is the rectangle          *)
(* -1/2 <= Re z <= 1/2, sqrt 3 / 2 <= Im z <= Y without the cap: off the     *)
(* four lines and the unit circle, the winding number of the boundary of     *)
(* the rectangle minus that of the boundary of the cap is the indicator      *)
(* function of the cut domain. Green's theorem for both paths gives          *)
(* Green's theorem on the cut domain, for functions that are continuously    *)
(* differentiable on the upper half-plane.                                   *)
(* ------------------------------------------------------------------------- *)

let WINDING_NUMBER_MODULAR_CUT_DOMAIN = prove
 (`!Y z. &1 <= Y /\
         ~(Re z = --(&1 / &2)) /\ ~(Re z = &1 / &2) /\
         ~(Im z = sqrt(&3) / &2) /\ ~(Im z = Y) /\ ~(norm z = &1)
         ==> winding_number
              (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                        Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
               linepath(Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2),
                        Cx(&1 / &2) + ii * Cx Y) ++
               linepath(Cx(&1 / &2) + ii * Cx Y,
                        Cx(--(&1 / &2)) + ii * Cx Y) ++
               linepath(Cx(--(&1 / &2)) + ii * Cx Y,
                        Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)),z) -
             winding_number
              (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                        Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
               partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3),z) =
             if z IN modular_fundamental_domain /\ Im z <= Y
             then Cx(&1) else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC SQRT_3_DIV_2 THEN
  REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN
  ASM_CASES_TAC
   `--(&1 / &2) < Re z /\ Re z < &1 / &2 /\
    sqrt(&3) / &2 < Im z /\ Im z < Y`
  THENL
   [FIRST_ASSUM(SUBST1_TAC o MATCH_MP WINDING_NUMBER_RECTANGLE) THEN
    FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
    ASM_CASES_TAC `norm(z:complex) < &1` THENL
     [MP_TAC(SPEC `z:complex` (CONJUNCT1 WINDING_NUMBER_MODULAR_CAP)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[REAL_ARITH `x < &1 ==> ~(&1 <= x)`] THEN
      CONV_TAC COMPLEX_RING;
      MP_TAC(SPEC `z:complex` (CONJUNCT2 WINDING_NUMBER_MODULAR_CAP)) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `&0 < Im z /\ abs(Re z) <= &1 / &2 /\ &1 <= norm z /\ Im z <= Y`
       (fun th -> REWRITE_TAC[th])
      THENL [ASM_REAL_ARITH_TAC; CONV_TAC COMPLEX_RING]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(z IN interval[Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                    Cx(&1 / &2) + ii * Cx Y])`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTERVAL_CX_II] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`--(&1 / &2)`; `&1 / &2`; `sqrt(&3) / &2`; `Y:real`]
    RECTANGLE_PATH) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
     linepath(Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx Y) ++
     linepath(Cx(&1 / &2) + ii * Cx Y,
              Cx(--(&1 / &2)) + ii * Cx Y) ++
     linepath(Cx(--(&1 / &2)) + ii * Cx Y,
              Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2))`;
    `interval[Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx Y]`; `z:complex`]
   WINDING_NUMBER_ZERO_OUTSIDE) THEN
  ASM_SIMP_TAC[VALID_PATH_IMP_PATH; CONVEX_INTERVAL] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `~(norm z <= &1 /\ sqrt(&3) / &2 <= Im z)` ASSUME_TAC THENL
   [DISCH_THEN(fun th -> ASSUME_TAC th THEN
      MP_TAC(MATCH_MP (CONJUNCT2 MODULAR_CAP_BOUNDS) th)) THEN
    UNDISCH_TAC
     `~(z IN interval[Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                      Cx(&1 / &2) + ii * Cx Y])` THEN
    REWRITE_TAC[IN_INTERVAL_CX_II] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o
    MATCH_MP (CONJUNCT2 WINDING_NUMBER_MODULAR_CAP)) THEN
  COND_CASES_TAC THENL [ALL_TAC; CONV_TAC COMPLEX_RING] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (CONJUNCT1 MODULAR_CAP_BOUNDS) o
    MATCH_MP (TAUT `a /\ b /\ c ==> b /\ c /\ a`)) THEN
  UNDISCH_TAC
   `~(z IN interval[Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                    Cx(&1 / &2) + ii * Cx Y])` THEN
  REWRITE_TAC[IN_INTERVAL_CX_II] THEN ASM_REAL_ARITH_TAC);;

let COMPLEX_GREEN_MODULAR_CUT_DOMAIN = prove
 (`!h Y.
        continuously_differentiable 1 upper_halfplane h /\ &1 <= Y
        ==> wirtinger_dbar h integrable_on
            {z | z IN modular_fundamental_domain /\ Im z <= Y} /\
            path_integral
             (linepath(Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2),
                       Cx(&1 / &2) + ii * Cx Y)) h +
            path_integral
             (linepath(Cx(&1 / &2) + ii * Cx Y,
                       Cx(--(&1 / &2)) + ii * Cx Y)) h +
            path_integral
             (linepath(Cx(--(&1 / &2)) + ii * Cx Y,
                       Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2))) h -
            path_integral
             (partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)) h =
            Cx(&2) * ii *
            integral {z | z IN modular_fundamental_domain /\ Im z <= Y}
                     (wirtinger_dbar h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC SQRT_3_DIV_2 THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [MATCH_MP CONTINUOUSLY_DIFFERENTIABLE_1_OPEN OPEN_UPPER_HALFPLANE]) THEN
  MP_TAC(SPECL [`--(&1 / &2)`; `&1 / &2`; `sqrt(&3) / &2`; `Y:real`]
    RECTANGLE_PATH) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  STRIP_ASSUME_TAC MODULAR_CAP_PATH THEN
  SUBGOAL_THEN
   `interval[Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
             Cx(&1 / &2) + ii * Cx Y] SUBSET upper_halfplane /\
    {z | norm z <= &1 /\ sqrt(&3) / &2 <= Im z} SUBSET upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTERVAL_CX_II; IN_UPPER_HALFPLANE;
                IN_ELIM_THM] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:complex->complex`;
    `linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
     linepath(Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx Y) ++
     linepath(Cx(&1 / &2) + ii * Cx Y,
              Cx(--(&1 / &2)) + ii * Cx Y) ++
     linepath(Cx(--(&1 / &2)) + ii * Cx Y,
              Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2))`;
    `upper_halfplane`] COMPLEX_GREEN) THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_CONTINUOUS_RECTIFIABLE_VALID_PATH THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[RECTIFIABLE_PATH_JOIN; RECTIFIABLE_PATH_LINEPATH;
               PATHSTART_JOIN; PATHFINISH_JOIN; PATHSTART_LINEPATH;
               PATHFINISH_LINEPATH];
      REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
       [TRANS_TAC SUBSET_TRANS
         `interval[Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                   Cx(&1 / &2) + ii * Cx Y]` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INSIDE_SUBSET_CONVEX THEN
        REWRITE_TAC[CONVEX_INTERVAL] THEN ASM SET_TAC[];
        ASM SET_TAC[]]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`h:complex->complex`;
    `linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
     partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)`;
    `upper_halfplane`] COMPLEX_GREEN) THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_CONTINUOUS_RECTIFIABLE_VALID_PATH THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
       [TRANS_TAC SUBSET_TRANS
         `{z | norm z <= &1 /\ sqrt(&3) / &2 <= Im z}` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INSIDE_SUBSET_CONVEX THEN
        ASM_REWRITE_TAC[];
        ASM SET_TAC[]]];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `(wirtinger_dbar h has_integral
     (integral (:complex)
       (\z. winding_number
             (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                       Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
              linepath(Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2),
                       Cx(&1 / &2) + ii * Cx Y) ++
              linepath(Cx(&1 / &2) + ii * Cx Y,
                       Cx(--(&1 / &2)) + ii * Cx Y) ++
              linepath(Cx(--(&1 / &2)) + ii * Cx Y,
                       Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)),z) *
            wirtinger_dbar h z) -
      integral (:complex)
       (\z. winding_number
             (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                       Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
              partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3),z) *
            wirtinger_dbar h z)))
    {z | z IN modular_fundamental_domain /\ Im z <= Y}`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM HAS_INTEGRAL_RESTRICT_UNIV] THEN
    MATCH_MP_TAC HAS_INTEGRAL_SPIKE THEN
    EXISTS_TAC
     `\z. winding_number
           (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                     Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
            linepath(Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2),
                     Cx(&1 / &2) + ii * Cx Y) ++
            linepath(Cx(&1 / &2) + ii * Cx Y,
                     Cx(--(&1 / &2)) + ii * Cx Y) ++
            linepath(Cx(--(&1 / &2)) + ii * Cx Y,
                     Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)),z) *
          wirtinger_dbar h z -
          winding_number
           (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                     Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
            partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3),z) *
          wirtinger_dbar h z` THEN
    EXISTS_TAC
     `{z | Re z = --(&1 / &2)} UNION {z | Re z = &1 / &2} UNION
      {z | Im z = sqrt(&3) / &2} UNION {z | Im z = Y} UNION
      {z:complex | norm z = &1}` THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[NEGLIGIBLE_UNION_EQ] THEN
      REWRITE_TAC[RE_DEF; IM_DEF; NEGLIGIBLE_STANDARD_HYPERPLANE] THEN
      SUBGOAL_THEN `{z:complex | norm z = &1} = sphere(Cx(&0),&1)`
      SUBST1_TAC THENL
       [REWRITE_TAC[sphere; dist; COMPLEX_SUB_LZERO; NORM_NEG];
        REWRITE_TAC[NEGLIGIBLE_SPHERE]];
      X_GEN_TAC `z:complex` THEN
      REWRITE_TAC[IN_DIFF; IN_UNIV; IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`Y:real`; `z:complex`]
        WINDING_NUMBER_MODULAR_CUT_DOMAIN) THEN
      ASM_REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB] THEN
      DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
      MATCH_MP_TAC HAS_INTEGRAL_SUB THEN
      ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[HAS_INTEGRAL_INTEGRABLE]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  UNDISCH_TAC
   `h path_integrable_on
    linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
             Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
    partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)` THEN
  UNDISCH_TAC
   `h path_integrable_on
    linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
             Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
    linepath(Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2),
             Cx(&1 / &2) + ii * Cx Y) ++
    linepath(Cx(&1 / &2) + ii * Cx Y,
             Cx(--(&1 / &2)) + ii * Cx Y) ++
    linepath(Cx(--(&1 / &2)) + ii * Cx Y,
             Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2))` THEN
  SIMP_TAC[PATH_INTEGRAL_JOIN; PATH_INTEGRABLE_JOIN; VALID_PATH_JOIN;
               VALID_PATH_LINEPATH; VALID_PATH_PARTCIRCLEPATH;
               PATHSTART_JOIN; PATHFINISH_JOIN; PATHSTART_LINEPATH;
               PATHFINISH_LINEPATH] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> is_eq(concl th) && free_in `Cx(&2)` (rand(concl th))))) THEN
  ASM_SIMP_TAC[PATH_INTEGRAL_JOIN; PATH_INTEGRABLE_JOIN; VALID_PATH_JOIN;
               VALID_PATH_LINEPATH; VALID_PATH_PARTCIRCLEPATH;
               PATHSTART_JOIN; PATHFINISH_JOIN; PATHSTART_LINEPATH;
               PATHFINISH_LINEPATH] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Functions of weight 2 for the modular group. If h(-1/z) = z^2 h(z),       *)
(* the integral of h over the arc of the unit circle from the angle t to     *)
(* the angle pi - t vanishes, since z |-> -1/z reverses the arc and leaves   *)
(* h dz invariant. With h(z + 1) = h(z) the integrals over the vertical      *)
(* sides cancel, and Green's theorem says that 2 i times the integral of     *)
(* dbar h over the cut domain is minus the constant term of h at the         *)
(* height Y. So the integral of dbar h over the fundamental domain is 0 if   *)
(* h tends to 0 at +i oo (and dbar h is absolutely integrable).              *)
(* ------------------------------------------------------------------------- *)

let PATH_INTEGRAL_UNIT_ARC_INVERSION = prove
 (`!h t. &0 < t /\ t <= pi / &2 /\
         h continuous_on upper_halfplane /\
         (!z. z IN upper_halfplane ==> h(--inv z) = z pow 2 * h z)
         ==> path_integral (partcirclepath(Cx(&0),&1,t,pi - t)) h = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN interval[vec 0:real^1,vec 1]
        ==> linepath(Cx t,Cx(pi - t)) x =
            Cx((&1 - drop x) * t + drop x * (pi - t)) /\
            linepath(Cx(pi - t),Cx t) x =
            Cx(pi - ((&1 - drop x) * t + drop x * (pi - t))) /\
            &0 < (&1 - drop x) * t + drop x * (pi - t) /\
            (&1 - drop x) * t + drop x * (pi - t) < pi`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; DROP_VEC] THEN
    STRIP_TAC THEN
    REWRITE_TAC[linepath; COMPLEX_CMUL; GSYM CX_MUL; GSYM CX_ADD; CX_INJ] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= drop x * (pi - &2 * t) /\
                  drop x * (pi - &2 * t) <= &1 * (pi - &2 * t)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL; MATCH_MP_TAC REAL_LE_RMUL] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `path_image(partcirclepath(Cx(&0),&1,t,pi - t)) SUBSET upper_halfplane`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `t <= pi - t` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[PATH_IMAGE_PARTCIRCLEPATH; REAL_POS] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_UPPER_HALFPLANE;
                COMPLEX_ADD_LID; COMPLEX_MUL_LID] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    REWRITE_TAC[IM_CEXP; RE_MUL_II; IM_MUL_II; IM_CX; RE_CX; REAL_NEG_0;
                REAL_EXP_0; REAL_MUL_LID] THEN
    MATCH_MP_TAC SIN_POS_PI THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:complex->complex`; `partcirclepath(Cx(&0),&1,t,pi - t)`]
   PATH_INTEGRAL_REVERSEPATH) THEN
  REWRITE_TAC[VALID_PATH_PARTCIRCLEPATH] THEN ANTS_TAC THENL
   [MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_PARTCIRCLEPATH THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `reversepath(partcirclepath(Cx(&0),&1,t,pi - t)) =
    partcirclepath(Cx(&0),&1,pi - t,t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[partcirclepath;
                GSYM(ISPECL [`Cx t`; `Cx(pi - t)`] REVERSEPATH_LINEPATH)] THEN
    REWRITE_TAC[reversepath];
    ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_RING `a = b ==> a = --b ==> b = Cx(&0)`) THEN
  REWRITE_TAC[PATH_INTEGRAL_INTEGRAL; VECTOR_DERIVATIVE_PARTCIRCLEPATH] THEN
  MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^1`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = (&1 - drop x) * t + drop x * (pi - t)` THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[partcirclepath; COMPLEX_ADD_LID; COMPLEX_MUL_LID] THEN
  REWRITE_TAC[CX_SUB; COMPLEX_SUB_LDISTRIB; CEXP_SUB; CEXP_II_PI] THEN
  ABBREV_TAC `e = cexp(ii * Cx a)` THEN
  SUBGOAL_THEN `~(e = Cx(&0)) /\ e IN upper_halfplane` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[CEXP_NZ; IN_UPPER_HALFPLANE] THEN
    REWRITE_TAC[IM_CEXP; RE_MUL_II; IM_MUL_II; IM_CX; RE_CX; REAL_NEG_0;
                REAL_EXP_0; REAL_MUL_LID] THEN
    MATCH_MP_TAC SIN_POS_PI THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `--Cx(&1) / e = --inv e` SUBST1_TAC THENL
   [UNDISCH_TAC `~(e = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `~(e = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let COMPLEX_GREEN_MODULAR_CUT_DOMAIN_INVARIANT = prove
 (`!h Y.
        continuously_differentiable 1 upper_halfplane h /\
        (!z. z IN upper_halfplane ==> h(z + Cx(&1)) = h z) /\
        (!z. z IN upper_halfplane ==> h(--inv z) = z pow 2 * h z) /\
        &1 <= Y
        ==> wirtinger_dbar h integrable_on
            {z | z IN modular_fundamental_domain /\ Im z <= Y} /\
            Cx(&2) * ii *
            integral {z | z IN modular_fundamental_domain /\ Im z <= Y}
                     (wirtinger_dbar h) =
            --horocycle_coefficient h (&0) Y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:complex->complex`; `Y:real`]
    COMPLEX_GREEN_MODULAR_CUT_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  STRIP_ASSUME_TAC SQRT_3_DIV_2 THEN
  SUBGOAL_THEN `(h:complex->complex) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON THEN
    EXISTS_TAC `1` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:complex->complex`; `pi / &3`]
    PATH_INTEGRAL_UNIT_ARC_INVERSION) THEN
  ASM_REWRITE_TAC[REAL_ARITH `pi - pi / &3 = &2 * pi / &3`] THEN
  ANTS_TAC THENL
   [MP_TAC PI_POS THEN REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(\t. (h:complex->complex)(Cx(&1 / &2) + ii * Cx(drop t)))
    integrable_on interval[lift(sqrt(&3) / &2),lift Y]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_VERTICAL_LINE THEN
    ASM_REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `J = integral
         (interval[lift(sqrt(&3) / &2),lift Y])
         (\t. (h:complex->complex)(Cx(&1 / &2) + ii * Cx(drop t)))` THEN
  SUBGOAL_THEN
   `(h has_path_integral ii * J)
    (linepath(Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx Y)) /\
    (h has_path_integral ii * J)
    (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(--(&1 / &2)) + ii * Cx Y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HAS_PATH_INTEGRAL_VERTICAL_LINEPATH THEN
    (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THENL
     [EXPAND_TAC "J" THEN ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL];
      MATCH_MP_TAC HAS_INTEGRAL_EQ THEN
      EXISTS_TAC `\t. (h:complex->complex)(Cx(&1 / &2) + ii * Cx(drop t))` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `t:real^1` THEN
        REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `Cx(--(&1 / &2)) + ii * Cx(drop t)` o
          check (fun th -> free_in `Cx(&1)` (concl th))) THEN
        REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
                    REAL_ADD_LID] THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
        REWRITE_TAC[COMPLEX_RING `(a + ii * t) + b = (a + b) + ii * t`;
                    GSYM CX_ADD] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV;
        EXPAND_TAC "J" THEN ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP HAS_PATH_INTEGRAL_REVERSE_LINEPATH) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
  MP_TAC(ISPECL
   [`h:complex->complex`; `Cx(&1 / &2) + ii * Cx Y`;
    `Cx(--(&1 / &2)) + ii * Cx Y`] PATH_INTEGRAL_REVERSE_LINEPATH) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      CONTINUOUS_ON_SUBSET)) THEN
    MATCH_MP_TAC SEGMENT_SUBSET_CONVEX THEN
    REWRITE_TAC[CONVEX_UPPER_HALFPLANE; IN_UPPER_HALFPLANE; IM_ADD; IM_CX;
                IM_MUL_II; RE_CX] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `path_integral
     (linepath(Cx(--(&1 / &2)) + ii * Cx Y,Cx(&1 / &2) + ii * Cx Y)) h =
    horocycle_coefficient (\z. h(z + Cx(--(&1 / &2)))) (&0) Y`
  SUBST1_TAC THENL
   [REWRITE_TAC[PATH_INTEGRAL_INTEGRAL; horocycle_coefficient;
                VECTOR_DERIVATIVE_LINEPATH_AT] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[linepath; COMPLEX_CMUL; int_of_num_th; COMPLEX_MUL_LZERO;
                COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0] THEN
    BINOP_TAC THENL [AP_TERM_TAC; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_SUB; IM_SUB; RE_MUL_CX;
                IM_MUL_CX; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`h:complex->complex`; `--(&1 / &2)`; `&0:int`; `Y:real`]
   HOROCYCLE_COEFFICIENT_TRANSLATION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
              CEXP_0] THEN
  CONV_TAC COMPLEX_RING);;

let COMPLEX_GREEN_MODULAR_FUNDAMENTAL_DOMAIN = prove
 (`!h. continuously_differentiable 1 upper_halfplane h /\
       (!z. z IN upper_halfplane ==> h(z + Cx(&1)) = h z) /\
       (!z. z IN upper_halfplane ==> h(--inv z) = z pow 2 * h z) /\
       (h --> Cx(&0)) at_im_posinfinity /\
       wirtinger_dbar h absolutely_integrable_on modular_fundamental_domain
       ==> integral modular_fundamental_domain (wirtinger_dbar h) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC
   `\n. integral {z | z IN modular_fundamental_domain /\ Im z <= &n + &1}
                 (wirtinger_dbar h)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  SUBGOAL_THEN
   `!n. wirtinger_dbar h integrable_on
        {z | z IN modular_fundamental_domain /\ Im z <= &n + &1} /\
        Cx(&2) * ii *
        integral {z | z IN modular_fundamental_domain /\ Im z <= &n + &1}
                 (wirtinger_dbar h) =
        --horocycle_coefficient h (&0) (&n + &1)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COMPLEX_GREEN_MODULAR_CUT_DOMAIN_INVARIANT THEN
    ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `n:num` REAL_POS) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\n z. if z IN {z | z IN modular_fundamental_domain /\
                         Im z <= &n + &1}
             then wirtinger_dbar h z else vec 0`;
      `\z. if z IN modular_fundamental_domain
           then wirtinger_dbar h z else vec 0`;
      `\z. if z IN modular_fundamental_domain
           then lift(norm(wirtinger_dbar h z)) else vec 0`;
      `(:complex)`] DOMINATED_CONVERGENCE) THEN
    REWRITE_TAC[INTEGRAL_RESTRICT_UNIV; INTEGRABLE_RESTRICT_UNIV; ETA_AX] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
       [absolutely_integrable_on]) THEN
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`n:num`; `z:complex`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `z IN modular_fundamental_domain` THEN
      ASM_REWRITE_TAC[] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      REWRITE_TAC[LIFT_DROP; DROP_VEC; NORM_0; REAL_LE_REFL; NORM_POS_LE];
      X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `z IN modular_fundamental_domain` THEN
      ASM_REWRITE_TAC[LIM_CONST] THEN MATCH_MP_TAC LIM_EVENTUALLY THEN
      REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
      MP_TAC(SPEC `Im z` REAL_ARCH_SIMPLE) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
      X_GEN_TAC `n:num` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `Im z <= &n + &1` (fun th -> REWRITE_TAC[th]) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[LIM_SEQUENTIALLY; dist; COMPLEX_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LIM_AT_IM_POSINFINITY]) THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
  ASM_REWRITE_TAC[dist; COMPLEX_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  MP_TAC(SPEC `b:real` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `norm(horocycle_coefficient h (&0) (&n + &1)) <= e`
  MP_TAC THENL
   [MATCH_MP_TAC HOROCYCLE_COEFFICIENT_BOUND THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON THEN
      EXISTS_TAC `1` THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC;
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o SPEC `n:num`) THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_II;
              NORM_NEG; REAL_ABS_NUM; REAL_MUL_LID] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `!m. &0 < e /\ &2 * x = m /\ m <= e ==> x < e`) THEN
  EXISTS_TAC `norm(horocycle_coefficient h (&0) (&n + &1))` THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The vanishing of the shadow.                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let f be continuously differentiable of weight k for G with xi_k f        *)
(* holomorphic, r a set of representatives of the cosets G x, and            *)
(* S_x = xi_k f |_(2-k) x. The function h = sum over x in r of               *)
(* (f |_k x) S_x is continuously differentiable, h(z + 1) = h(z),            *)
(* h(-1/z) = z^2 h(z), and dbar h = (i / 2) sum S_x cnj(S_x) y^(-k). So by   *)
(* Green's theorem the integral over the cut fundamental domain of           *)
(* sum S_x cnj(S_x) y^((2-k)-2), the integrand of the Petersson products     *)
(* of weight 2 - k, is the constant term of h at the height Y.               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_TRACE_MUL_SHADOW_OPERATOR = prove
 (`!k G r f.
        G subgroup_of modular_group /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        continuously_differentiable 1 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        shadow_operator k f holomorphic_on upper_halfplane
        ==> continuously_differentiable 1 upper_halfplane
              (\z. vsum r
                    (\x. modular_slash k x f z *
                         modular_slash (&2 - k) x (shadow_operator k f) z)) /\
            (!z. z IN upper_halfplane
                 ==> vsum r
                      (\x. modular_slash k x f (z + Cx(&1)) *
                           modular_slash (&2 - k) x (shadow_operator k f)
                             (z + Cx(&1))) =
                     vsum r
                      (\x. modular_slash k x f z *
                           modular_slash (&2 - k) x (shadow_operator k f)
                             z)) /\
            (!z. z IN upper_halfplane
                 ==> vsum r
                      (\x. modular_slash k x f (--inv z) *
                           modular_slash (&2 - k) x (shadow_operator k f)
                             (--inv z)) =
                     z pow 2 *
                     vsum r
                      (\x. modular_slash k x f z *
                           modular_slash (&2 - k) x (shadow_operator k f)
                             z)) /\
            (!z. z IN upper_halfplane
                 ==> wirtinger_dbar
                      (\z. vsum r
                            (\x. modular_slash k x f z *
                                 modular_slash (&2 - k) x
                                   (shadow_operator k f) z)) z =
                     ii / Cx(&2) *
                     vsum r
                      (\x. modular_slash (&2 - k) x (shadow_operator k f) z *
                           cnj(modular_slash (&2 - k) x
                                 (shadow_operator k f) z) *
                           Cx(Im z zpow ((&2 - k) - &2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ABBREV_TAC `s = shadow_operator k f` THEN
  SUBGOAL_THEN
   `!x:int^2^2. x IN r
                ==> x IN group_carrier modular_group /\
                    &0 < ring_matrix_det integer_ring x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x IN group_carrier modular_group` MP_TAC THENL
     [ASM SET_TAC[]; SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN r
        ==> continuously_differentiable 1 upper_halfplane
              (modular_slash k x f) /\
            modular_slash (&2 - k) x s holomorphic_on upper_halfplane /\
            (!z. z IN upper_halfplane
                 ==> shadow_operator k (modular_slash k x f) z =
                     modular_slash (&2 - k) x s z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:int`; `x:int^2^2`; `f:complex->complex`]
      SHADOW_OPERATOR_MODULAR_SLASH_HOLOMORPHIC) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_MODULAR_SLASH;
                 HOLOMORPHIC_ON_MODULAR_SLASH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
          ==> modular_slash (&2) g (\w. f w * s w) z =
              modular_slash k g f z * modular_slash (&2 - k) g s z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `&2 - k:int`; `g:int^2^2`; `f:complex->complex`;
      `s:complex->complex`; `z:complex`] MODULAR_SLASH_PRODUCT) THEN
    REWRITE_TAC[INT_ARITH `k + &2 - k:int = &2`] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP; IN_UPPER_HALFPLANE]) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
          ==> modular_slash (&2) g
               (\z. vsum r
                     (\x. modular_slash k x f z *
                          modular_slash (&2 - k) x s z)) z =
              vsum r
               (\x. modular_slash k x f z * modular_slash (&2 - k) x s z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL
     [`&2:int`; `G:int^2^2->bool`; `r:int^2^2->bool`;
      `\w. (f:complex->complex) w * s w`]
     MODULAR_SLASH_TRACE_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`g':int^2^2`; `w:complex`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `g' IN group_carrier modular_group` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(SPECL [`k:int`; `G:int^2^2->bool`; `f:complex->complex`]
        MODULAR_SLASH_SHADOW_OPERATOR_INVARIANT) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`g:int^2^2`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[]
     `(a:complex) = a' /\ b = b' ==> a' = b' ==> a = b`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_SLASH_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_VSUM THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; ETA_AX;
                 CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`sl2_t`; `z:complex`]) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS; MODULAR_SLASH_T];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`sl2_s`; `z:complex`]) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS; MODULAR_SLASH_S;
                    COMPLEX_ZPOW_2] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP UPPER_HALFPLANE_NONZERO) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x w. modular_slash k x f w * modular_slash (&2 - k) x s w`;
    `r:int^2^2->bool`; `z:complex`] WIRTINGER_DBAR_VSUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT THEN
    MAP_EVERY EXISTS_TAC [`1`; `upper_halfplane`] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; ETA_AX;
                 CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:int^2^2` o check
   (fun th -> is_forall(concl th) &&
              free_in `shadow_operator` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\w. modular_slash k x f w * modular_slash (&2 - k) x s w) =
    (\w. modular_slash (&2 - k) x s w * modular_slash k x f w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_SYM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`modular_slash k x f`; `modular_slash (&2 - k) x s`;
    `complex_derivative (modular_slash (&2 - k) x s) z`; `z:complex`]
   WIRTINGER_DBAR_HOLOMORPHIC_MUL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE];
      MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT THEN
      MAP_EVERY EXISTS_TAC [`1`; `upper_halfplane`] THEN
      ASM_REWRITE_TAC[ARITH_EQ]];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[shadow_operator; CNJ_MUL; CNJ_CX; CNJ_II; CNJ_CNJ] THEN
  REWRITE_TAC[INT_ARITH `(&2 - k) - &2:int = --k`; REAL_ZPOW_NEG; CX_INV] THEN
  SUBGOAL_THEN `~(Cx(Im z zpow k) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_ZPOW_EQ_0] THEN ASM_REAL_ARITH_TAC;
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD]);;

let SHADOW_OPERATOR_PETERSSON_CUT_DOMAIN = prove
 (`!k G r f Y.
        G subgroup_of modular_group /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        continuously_differentiable 1 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        shadow_operator k f holomorphic_on upper_halfplane /\ &1 <= Y
        ==> (\z. vsum r
                  (\x. modular_slash (&2 - k) x (shadow_operator k f) z *
                       cnj(modular_slash (&2 - k) x (shadow_operator k f) z) *
                       Cx(Im z zpow ((&2 - k) - &2))))
            integrable_on
            {z | z IN modular_fundamental_domain /\ Im z <= Y} /\
            integral {z | z IN modular_fundamental_domain /\ Im z <= Y}
             (\z. vsum r
                   (\x. modular_slash (&2 - k) x (shadow_operator k f) z *
                        cnj(modular_slash (&2 - k) x
                              (shadow_operator k f) z) *
                        Cx(Im z zpow ((&2 - k) - &2)))) =
            horocycle_coefficient
             (\z. vsum r
                   (\x. modular_slash k x f z *
                        modular_slash (&2 - k) x (shadow_operator k f) z))
             (&0) Y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `G:int^2^2->bool`; `r:int^2^2->bool`; `f:complex->complex`]
   MODULAR_SLASH_TRACE_MUL_SHADOW_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. vsum r
          (\x. modular_slash k x f z *
               modular_slash (&2 - k) x (shadow_operator k f) z)`;
    `Y:real`] COMPLEX_GREEN_MODULAR_CUT_DOMAIN_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `--(Cx(&2) * ii)` o
    MATCH_MP INTEGRABLE_COMPLEX_LMUL) THEN
  SUBGOAL_THEN
   `!z. z IN {z | z IN modular_fundamental_domain /\ Im z <= Y}
        ==> --(Cx(&2) * ii) *
            wirtinger_dbar
             (\z. vsum r
                   (\x. modular_slash k x f z *
                        modular_slash (&2 - k) x (shadow_operator k f) z))
             z =
            vsum r
             (\x. modular_slash (&2 - k) x (shadow_operator k f) z *
                  cnj(modular_slash (&2 - k) x (shadow_operator k f) z) *
                  Cx(Im z zpow ((&2 - k) - &2)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                    SUBSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      INTEGRABLE_EQ)) THEN
    ASM_REWRITE_TAC[];
    TRANS_TAC EQ_TRANS
     `integral {z | z IN modular_fundamental_domain /\ Im z <= Y}
       (\z. --(Cx(&2) * ii) *
            wirtinger_dbar
             (\z. vsum r
                   (\x. modular_slash k x f z *
                        modular_slash (&2 - k) x (shadow_operator k f) z))
             z)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_EQ THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        free_in `horocycle_coefficient` (concl th))) THEN
      MP_TAC(ISPECL
       [`wirtinger_dbar
          (\z. vsum r
                (\x. modular_slash k x f z *
                     modular_slash (&2 - k) x (shadow_operator k f) z))`;
        `{z | z IN modular_fundamental_domain /\ Im z <= Y}`;
        `--(Cx(&2) * ii)`] INTEGRAL_COMPLEX_LMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[COMPLEX_MUL_LNEG; GSYM COMPLEX_MUL_ASSOC; th;
                    COMPLEX_NEG_NEG])]]);;

(* ------------------------------------------------------------------------- *)
(* If that constant term is small at arbitrarily large heights, xi_k f       *)
(* vanishes: the integral of the nonnegative integrand over the square       *)
(* -1/4 <= Re z <= 1/4, 7/4 <= Im z <= 9/4 is 0, so S_x vanishes on an       *)
(* open set and then everywhere. This is the case if f tends to 0 at every   *)
(* cusp (xi_k f is then bounded at the cusps); so such an f is a             *)
(* holomorphic cusp form.                                                    *)
(* ------------------------------------------------------------------------- *)

let SHADOW_OPERATOR_EQ_0_HOROCYCLE = prove
 (`!k G r f.
        G subgroup_of modular_group /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        continuously_differentiable 1 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        shadow_operator k f holomorphic_on upper_halfplane /\
        (!e c. &0 < e
               ==> ?y. c <= y /\
                       norm(horocycle_coefficient
                             (\z. vsum r
                                   (\x. modular_slash k x f z *
                                        modular_slash (&2 - k) x
                                          (shadow_operator k f) z))
                             (&0) y) < e)
        ==> !z. z IN upper_halfplane ==> shadow_operator k f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(GEN `Y:real` (SPECL
   [`k:int`; `G:int^2^2->bool`; `r:int^2^2->bool`; `f:complex->complex`;
    `Y:real`] SHADOW_OPERATOR_PETERSSON_CUT_DOMAIN)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `s = shadow_operator k f` THEN
  ABBREV_TAC
   `q = \z. vsum r
             (\x. modular_slash (&2 - k) x s z *
                  cnj(modular_slash (&2 - k) x s z) *
                  Cx(Im z zpow ((&2 - k) - &2)))` THEN
  ABBREV_TAC
   `b = interval[Cx(--(&1 / &4)) + ii * Cx(&7 / &4),
                 Cx(&1 / &4) + ii * Cx(&9 / &4)]` THEN
  DISCH_THEN(LABEL_TAC "*") THEN
  SUBGOAL_THEN
   `!z. &0 < Im z
        ==> &0 <= Re((q:complex->complex) z) /\
            !x. x IN r
                ==> norm(modular_slash (&2 - k) x s z) pow 2 *
                    Im z zpow ((&2 - k) - &2) <= Re(q z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN EXPAND_TAC "q" THEN
    ASM_SIMP_TAC[RE_VSUM_MUL_CNJ_CX] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE; DISCH_TAC THEN MATCH_MP_TAC SUM_POS_BOUND] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_POW_2; REAL_ZPOW_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN b ==> &0 < Im z) /\
    (!Y. &3 <= Y
         ==> b SUBSET {z | z IN modular_fundamental_domain /\ Im z <= Y})`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN
    REWRITE_TAC[SUBSET; IN_INTERVAL_CX_II; IN_ELIM_THM;
                IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; REPEAT STRIP_TAC] THEN
    MP_TAC(SPEC `x:complex` COMPLEX_NORM_GE_RE_IM) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Y. &3 <= Y
        ==> (q:complex->complex) integrable_on b /\
            &0 <= Re(integral b q) /\
            Re(integral b q) <=
            norm(horocycle_coefficient
                  (\z. vsum r
                        (\x. modular_slash k x f z *
                             modular_slash (&2 - k) x s z))
                  (&0) Y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `Y:real` THEN DISCH_TAC THEN
    USE_THEN "*" (MP_TAC o SPEC `Y:real`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "b" THEN MATCH_MP_TAC INTEGRABLE_ON_SUBINTERVAL THEN
      EXISTS_TAC `{z | z IN modular_fundamental_domain /\ Im z <= Y}` THEN
      ASM_SIMP_TAC[];
      DISCH_TAC] THEN
    REWRITE_TAC[RE_DEF] THEN CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_COMPONENT_POS THEN
      ASM_SIMP_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `(integral {z | z IN modular_fundamental_domain /\ Im z <= Y}
                  (q:complex->complex))$1` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC INTEGRAL_SUBSET_COMPONENT_LE THEN
        ASM_SIMP_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF; IN_ELIM_THM;
                     IN_MODULAR_FUNDAMENTAL_DOMAIN];
        REWRITE_TAC[GSYM RE_DEF] THEN
        MESON_TAC[COMPLEX_NORM_GE_RE_IM;
                  REAL_ARITH `abs x <= n ==> x <= n`]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(q:complex->complex) integrable_on b /\ Re(integral b q) = &0`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `&3`) THEN REWRITE_TAC[REAL_LE_REFL] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!e c. &0 < e
            ==> ?y. c <= y /\
                    norm(horocycle_coefficient
                          (\z. vsum r
                                (\x. modular_slash k x f z *
                                     modular_slash (&2 - k) x s z))
                          (&0) y) < e` THEN
    DISCH_THEN(MP_TAC o SPECL
     [`Re(integral b (q:complex->complex))`; `&3`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Y:real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Y:real`) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `negligible {z | z IN b /\ ~(lift(Re((q:complex->complex) z)) = vec 0)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\z. lift(Re((q:complex->complex) z))`; `b:complex->bool`]
     HAS_INTEGRAL_NEGLIGIBLE_EQ) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[DIMINDEX_1] THEN
      MAP_EVERY X_GEN_TAC [`z:complex`; `i:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM drop; LIFT_DROP];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP INTEGRABLE_INTEGRAL) THEN
    GEN_REWRITE_TAC LAND_CONV [HAS_INTEGRAL_COMPONENTWISE] THEN
    DISCH_THEN(MP_TAC o SPEC `1`) THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF; LIFT_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x:int^2^2. x IN r` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `!g. g IN group_carrier modular_group
          ==> ?!x. x IN r /\ g IN right_coset modular_group G x` THEN
    DISCH_THEN(MP_TAC o SPEC `group_id modular_group`) THEN
    REWRITE_TAC[GROUP_ID] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_slash (&2 - k) x s holomorphic_on upper_halfplane`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP]) THEN
    ASM_REWRITE_TAC[INT_LT_01];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = interval(Cx(--(&1 / &4)) + ii * Cx(&7 / &4),
                 Cx(&1 / &4) + ii * Cx(&9 / &4))` THEN
  SUBGOAL_THEN
   `open u /\ u SUBSET b /\ u SUBSET upper_halfplane /\
    Cx(&0) + ii * Cx(&2) IN u`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "b"] THEN
    REWRITE_TAC[OPEN_INTERVAL; INTERVAL_OPEN_SUBSET_CLOSED] THEN
    REWRITE_TAC[SUBSET; IN_INTERVAL_CX_II; IN_UPPER_HALFPLANE; RE_ADD;
                IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN u ==> modular_slash (&2 - k) x s z = Cx(&0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`modular_slash (&2 - k) x s`; `u:complex->bool`;
      `(:complex) DIFF {Cx(&0)}`] CONTINUOUS_OPEN_PREIMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; CONTINUOUS_ON_SUBSET];
        MATCH_MP_TAC OPEN_DIFF THEN REWRITE_TAC[OPEN_UNIV; CLOSED_SING]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] OPEN_NOT_NEGLIGIBLE)) THEN
    MATCH_MP_TAC(TAUT `(q ==> r) /\ p ==> (~q ==> ~p) ==> r`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; IN_DIFF; IN_UNIV;
                  IN_SING] THEN
      MESON_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        NEGLIGIBLE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING] THEN
      X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP; DROP_VEC] THEN
      SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET; IN_UPPER_HALFPLANE]; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `!a. &0 < a /\ a <= b ==> ~(b = &0)`) THEN
      EXISTS_TAC
       `norm(modular_slash (&2 - k) x s z) pow 2 *
        Im z zpow ((&2 - k) - &2)` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_SIMP_TAC[REAL_ZPOW_LT; REAL_POW_LT; COMPLEX_NORM_NZ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`modular_slash (&2 - k) x s`; `upper_halfplane`; `u:complex->bool`;
    `Cx(&0) + ii * Cx(&2)`] ANALYTIC_CONTINUATION) THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE;
               LIMPT_OF_OPEN] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_TAC] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&2 - k:int`; `x:int^2^2`; `s:complex->complex`; `w:complex`]
   MODULAR_SLASH_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [MODULAR_SLASH] THEN
  SUBGOAL_THEN
   `modular_slash (&2 - k) x s
     (fractional_linear (group_inv modular_group x) w) = Cx(&0)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[GROUP_INV];
    REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO]]);;

let SHADOW_OPERATOR_EQ_0_CUSPIDAL = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        continuously_differentiable 1 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        shadow_operator k f holomorphic_on upper_halfplane /\
        (!g. g IN group_carrier modular_group
             ==> (modular_slash k g f --> Cx(&0)) at_im_posinfinity)
        ==> !z. z IN upper_halfplane ==> shadow_operator k f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `G:int^2^2->bool` MODULAR_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SHADOW_OPERATOR_EQ_0_HOROCYCLE THEN
  MAP_EVERY EXISTS_TAC [`G:int^2^2->bool`; `r:int^2^2->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:int`; `G:int^2^2->bool`; `f:complex->complex`]
    SHADOW_OPERATOR_MODULAR_FORMS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LIM_IMP_EVENTUALLY_BOUNDED THEN
    EXISTS_TAC `Cx(&0)` THEN ASM_SIMP_TAC[ETA_AX];
    REWRITE_TAC[IN_MODULAR_FORMS] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `((\z. vsum r
           (\x. modular_slash k x f z *
                modular_slash (&2 - k) x (shadow_operator k f) z)) -->
     Cx(&0)) at_im_posinfinity`
  MP_TAC THENL
   [SUBGOAL_THEN `Cx(&0) = vsum (r:int^2^2->bool) (\x. Cx(&0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]; ALL_TAC] THEN
    MATCH_MP_TAC LIM_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL_EVENTUALLY_BOUNDED THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[LIM_AT_IM_POSINFINITY; dist; COMPLEX_SUB_RZERO] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`e:real`; `c:real`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  EXISTS_TAC `max c (max b (&1))` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < e /\ x <= e / &2 ==> x < e`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HOROCYCLE_COEFFICIENT_BOUND THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON THEN
    EXISTS_TAC `1` THEN
    MP_TAC(SPECL
     [`k:int`; `G:int^2^2->bool`; `r:int^2^2->bool`; `f:complex->complex`]
     MODULAR_SLASH_TRACE_MUL_SHADOW_OPERATOR) THEN
    ASM_SIMP_TAC[];
    REAL_ARITH_TAC;
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN REAL_ARITH_TAC]);;

let CUSP_FORMS_SHADOW_OPERATOR_HOLOMORPHIC = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        continuously_differentiable 1 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        shadow_operator k f holomorphic_on upper_halfplane /\
        (!g. g IN group_carrier modular_group
             ==> (modular_slash k g f --> Cx(&0)) at_im_posinfinity)
        ==> f IN cusp_forms k G`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SHADOW_OPERATOR_EQ_0_IMP_CUSP_FORMS THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SHADOW_OPERATOR_EQ_0_CUSPIDAL THEN
  EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The condition at the cusps is needed. The function                        *)
(* E_2(z) - 3 / (pi y), which has the weight 2 for the modular group, is     *)
(* bounded at +i oo and does not tend to 0 there; its shadow is the          *)
(* constant 3 / pi, a modular form of weight 0 that does not vanish.         *)
(* ------------------------------------------------------------------------- *)

let SHADOW_OPERATOR_EISENSTEIN_E_2_NONHOLOMORPHIC = prove
 (`!z. z IN upper_halfplane
       ==> shadow_operator (&2)
             (\z. eisenstein_e 2 z - Cx(&3 / (pi * Im z))) z =
           Cx(&3 / pi)`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\w. Cx(Im w rpow (-- &1))) differentiable (at z) /\
    eisenstein_e 2 complex_differentiable (at z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[differentiable] THEN
      EXISTS_TAC `\h. Cx(-- &1 * Im z rpow (-- &1 - &1)) * Cx(Im h)` THEN
      MATCH_MP_TAC HAS_DERIVATIVE_CX_IM_RPOW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_REWRITE_TAC[HOLOMORPHIC_ON_EISENSTEIN_E; OPEN_UPPER_HALFPLANE;
                      IN_UPPER_HALFPLANE]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `shadow_operator (&2)
     (\w. eisenstein_e 2 w +
          Cx(--(&3 / pi)) * Cx(Im w rpow (-- &1))) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SHADOW_OPERATOR_EQ THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; IN_UPPER_HALFPLANE] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[complex_sub] THEN AP_TERM_TAC THEN
    REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1; GSYM CX_MUL; GSYM CX_NEG;
                CX_INJ; real_div; REAL_INV_MUL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&2:int`; `eisenstein_e 2`;
    `\w. Cx(--(&3 / pi)) * Cx(Im w rpow (-- &1))`; `z:complex`]
   SHADOW_OPERATOR_ADD) THEN
  ASM_SIMP_TAC[COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE;
               DIFFERENTIABLE_COMPLEX_LMUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SHADOW_OPERATOR_COMPLEX_DIFFERENTIABLE; SHADOW_OPERATOR_LMUL;
               COMPLEX_ADD_LID] THEN
  ASM_SIMP_TAC[shadow_operator; WIRTINGER_DBAR_CX_IM_RPOW] THEN
  REWRITE_TAC[REAL_ZPOW_2; REAL_ARITH `-- &1 - &1 = -- &2`; RPOW_NEG;
              RPOW_POW; CNJ_MUL; CNJ_DIV; CNJ_CX; CNJ_II; CX_MUL; CX_NEG;
              CX_INV; CX_POW; CX_DIV] THEN
  SUBGOAL_THEN `~(Cx(Im z) = Cx(&0)) /\ ~(Cx pi = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ; PI_NZ] THEN ASM_REAL_ARITH_TAC;
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD]);;

(* ========================================================================= *)
(* Square integrable harmonic functions of weight one.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let f be continuously differentiable of weight one for G with xi_1 f      *)
(* holomorphic and |f |_1 g|^2 / y integrable over the strip                 *)
(* 0 <= Re z <= 1, 1 <= Im z for every g in the modular group. Then xi_1 f   *)
(* is a cusp form of weight one for G, the constant term of the function h   *)
(* above is small at arbitrarily large heights (Bessel's inequality on the   *)
(* horocycle, Fubini's theorem and INTEGRABLE_HALFLINE_LT_INV), so xi_1 f    *)
(* vanishes and f is a holomorphic cusp form of weight one. For the law      *)
(* with a Dirichlet character mod n take G = Gamma_1(n).                     *)
(* ------------------------------------------------------------------------- *)

let SHADOW_OPERATOR_CUSP_FORMS_SQUARE_INTEGRABLE = prove
 (`!G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        continuously_differentiable 1 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash (&1) g f z = f z) /\
        shadow_operator (&1) f holomorphic_on upper_halfplane /\
        (!g. g IN group_carrier modular_group
             ==> (\z. lift(norm(modular_slash (&1) g f z) pow 2 / Im z))
                 integrable_on
                 {z | &0 <= Re z /\ Re z <= &1 /\ &1 <= Im z})
        ==> shadow_operator (&1) f IN cusp_forms (&1) G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[IN_CUSP_FORMS] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`&1:int`; `G:int^2^2->bool`; `f:complex->complex`]
      MODULAR_SLASH_SHADOW_OPERATOR_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&1:int`; `g:int^2^2`; `f:complex->complex`]
    SHADOW_OPERATOR_MODULAR_SLASH_HOLOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN STRIP_TAC THEN
  MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`] MODULAR_CUSP_WIDTH_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`modular_slash (&1) g f`; `&(modular_cusp_width G g)`; `&1`]
   SHADOW_OPERATOR_PERIODIC_SQUARE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MODULAR_SLASH THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP]) THEN
      ASM_REWRITE_TAC[INT_LT_01];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`&1:int`; `G:int^2^2->bool`; `f:complex->complex`; `g:int^2^2`;
        `&(modular_cusp_width G g):int`; `z:complex`]
       MODULAR_SLASH_PERIODIC) THEN
      ASM_SIMP_TAC[MODULAR_CUSP_WIDTH; int_of_num_th];
      MATCH_MP_TAC MODULAR_SLASH_SQUARE_INTEGRABLE_STRIP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] LIM_TRANSFORM_EVENTUALLY) THEN
  MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  ASM_SIMP_TAC[]);;

let SHADOW_OPERATOR_EQ_0_SQUARE_INTEGRABLE = prove
 (`!G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        continuously_differentiable 1 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash (&1) g f z = f z) /\
        shadow_operator (&1) f holomorphic_on upper_halfplane /\
        (!g. g IN group_carrier modular_group
             ==> (\z. lift(norm(modular_slash (&1) g f z) pow 2 / Im z))
                 integrable_on
                 {z | &0 <= Re z /\ Re z <= &1 /\ &1 <= Im z})
        ==> !z. z IN upper_halfplane ==> shadow_operator (&1) f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `G:int^2^2->bool` MODULAR_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC SHADOW_OPERATOR_EQ_0_HOROCYCLE THEN
  MAP_EVERY EXISTS_TAC [`G:int^2^2->bool`; `r:int^2^2->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
  MP_TAC(SPECL [`G:int^2^2->bool`; `f:complex->complex`]
    SHADOW_OPERATOR_CUSP_FORMS_SQUARE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[IN_CUSP_FORMS] THEN STRIP_TAC THEN
  ABBREV_TAC `s = shadow_operator (&1) f` THEN
  SUBGOAL_THEN
   `!x. x IN r
        ==> x IN group_carrier modular_group /\
            modular_slash (&1) x f continuous_on upper_halfplane /\
            modular_slash (&1) x s continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (x:int^2^2)`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP]) THEN
      ASM_REWRITE_TAC[INT_LT_01];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON THEN
      EXISTS_TAC `1` THEN
      ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_MODULAR_SLASH];
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_MODULAR_SLASH]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(r:int^2^2->bool = {})` ASSUME_TAC THENL
   [UNDISCH_TAC
     `!g. g IN group_carrier modular_group
          ==> ?!x. x IN r /\ g IN right_coset modular_group G x` THEN
    DISCH_THEN(MP_TAC o SPEC `group_id modular_group`) THEN
    REWRITE_TAC[GROUP_ID] THEN SET_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`e:real`; `c:real`] THEN DISCH_TAC THEN
  ABBREV_TAC `d = e / (&(CARD(r:int^2^2->bool)) + &1)` THEN
  SUBGOAL_THEN `&0 < d /\ &(CARD(r:int^2^2->bool)) * d < e`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    MP_TAC(SPEC `CARD(r:int^2^2->bool)` REAL_POS) THEN
    SPEC_TAC(`&(CARD(r:int^2^2->bool))`,`n:real`) THEN GEN_TAC THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&0 < n + &1` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
    UNDISCH_TAC `&0 < e` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`at_im_posinfinity`;
    `\x z. norm(modular_slash (&1) x s z) < d`;
    `r:int^2^2->bool`] EVENTUALLY_FORALL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:int^2^2` o check
     (fun th -> free_in `at_im_posinfinity` (concl th))) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[tendsto] THEN
    DISCH_THEN(MP_TAC o SPEC `d:real`) THEN
    ASM_REWRITE_TAC[dist; COMPLEX_SUB_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY] THEN
  DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
  SUBGOAL_THEN
   `!x y. x IN r /\ &0 < y
          ==> (\t. norm(modular_slash (&1) x f (Cx t + ii * Cx y)) pow 2)
              real_integrable_on real_interval[&0,&1] /\
              &0 <= real_integral (real_interval[&0,&1])
                     (\t. norm(modular_slash (&1) x f
                                 (Cx t + ii * Cx y)) pow 2)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\t. modular_slash (&1) x f (Cx(drop t) + ii * Cx y)`; `&0`; `&1`]
       REAL_INTEGRABLE_NORM_POW_2) THEN
      REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_ON_HOROCYCLE THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_POS THEN
      ASM_REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\y. vsum r
          (\x. lift(real_integral (real_interval[&0,&1])
                  (\t. norm(modular_slash (&1) x f
                              (Cx t + ii * Cx(drop y))) pow 2) / drop y))`;
    `&1`; `max c b0`] INTEGRABLE_HALFLINE_LT_INV) THEN
  REWRITE_TAC[DROP_VSUM; o_DEF; LIFT_DROP] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_VSUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC FUBINI_HOROCYCLE_STRIP_NORM_POW_2 THEN
      ASM_SIMP_TAC[REAL_LT_01; ETA_AX];
      X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUM_POS_LE THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:int^2^2`; `drop y`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MAX_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:real^1` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `drop y` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < drop y` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x z. modular_slash (&1) x f z * modular_slash (&1) x s z`;
    `r:int^2^2->bool`; `&0:int`; `drop y`] HOROCYCLE_COEFFICIENT_VSUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_SIMP_TAC[ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `&(CARD(r:int^2^2->bool)) * d` THEN ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_NORM o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC SUM_BOUND THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`modular_slash (&1) x f`; `modular_slash (&1) x s`; `&0:int`; `drop y`;
    `d:real`] HOROCYCLE_COEFFICIENT_MUL_BOUND) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o
      REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] o check
       (fun th -> free_in `b0:real` (concl th))) THEN
    ASM_REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,&1])
                  (\t. norm(modular_slash (&1) x f
                              (Cx t + ii * Cx(drop y))) pow 2) <= &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\x. real_integral (real_interval[&0,&1])
                  (\t. norm(modular_slash (&1) x f
                              (Cx t + ii * Cx(drop y))) pow 2) / drop y`;
      `inv(drop(y:real^1))`; `r:int^2^2->bool`] SUM_POS_BOUND) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ANTS_TAC THENL
     [X_GEN_TAC `x':int^2^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      DISCH_THEN(MP_TAC o SPEC `x:int^2^2`)] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[real_div] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM REAL_MUL_LID] THEN
    ASM_SIMP_TAC[REAL_LE_RMUL_EQ; REAL_LT_INV_EQ];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < d /\ abs x <= abs d ==> x <= d`) THEN
  ASM_REWRITE_TAC[REAL_LE_SQUARE_ABS] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `a <= b ==> b <= c ==> a <= c`)) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]);;

let HARMONIC_WEIGHT_ONE_CUSP_FORMS = prove
 (`!G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        continuously_differentiable 1 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash (&1) g f z = f z) /\
        shadow_operator (&1) f holomorphic_on upper_halfplane /\
        (!g. g IN group_carrier modular_group
             ==> (\z. lift(norm(modular_slash (&1) g f z) pow 2 / Im z))
                 integrable_on
                 {z | &0 <= Re z /\ Re z <= &1 /\ &1 <= Im z})
        ==> f IN cusp_forms (&1) G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(SPECL [`G:int^2^2->bool`; `f:complex->complex`]
    SHADOW_OPERATOR_EQ_0_SQUARE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SHADOW_OPERATOR_EQ_0_IMP_CUSP_FORMS THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`] MODULAR_CUSP_WIDTH_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_PERIODIC_SQUARE_INTEGRABLE THEN
  MAP_EVERY EXISTS_TAC [`&(modular_cusp_width G g)`; `&1`] THEN
  REWRITE_TAC[REAL_LT_01] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP]) THEN
      ASM_REWRITE_TAC[INT_LT_01];
      MATCH_MP_TAC SHADOW_OPERATOR_EQ_0_IMP_HOLOMORPHIC THEN
      EXISTS_TAC `&1:int` THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`&1:int`; `G:int^2^2->bool`; `f:complex->complex`; `g:int^2^2`;
      `&(modular_cusp_width G g):int`; `z:complex`]
     MODULAR_SLASH_PERIODIC) THEN
    ASM_SIMP_TAC[MODULAR_CUSP_WIDTH; int_of_num_th];
    MATCH_MP_TAC MODULAR_SLASH_SQUARE_INTEGRABLE_STRIP THEN
    ASM_REWRITE_TAC[]]);;

let HARMONIC_WEIGHT_ONE_HOLOMORPHIC = prove
 (`!n c f.
        ~(n = 0) /\ dirichlet_character n c /\
        continuously_differentiable 1 upper_halfplane f /\
        (!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> modular_slash (&1) g f z =
                   c(num_of_int(g$2$2 rem &n)) * f z) /\
        shadow_operator (&1) f holomorphic_on upper_halfplane /\
        (!g. g IN group_carrier modular_group
             ==> (\z. lift(norm(modular_slash (&1) g f z) pow 2 / Im z))
                 integrable_on
                 {z | &0 <= Re z /\ Re z <= &1 /\ &1 <= Im z})
        ==> f IN cusp_forms_character (&1) n c`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HARMONIC_WEIGHT_ONE_CUSP_FORMS_CHARACTER THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SHADOW_OPERATOR_EQ_0_SQUARE_INTEGRABLE THEN
  EXISTS_TAC `congruence_subgroup_1 n` THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1] THEN
  MATCH_MP_TAC MODULAR_SLASH_CHARACTER_CONGRUENCE_SUBGROUP_1 THEN
  EXISTS_TAC `c:num->complex` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Maass cusp forms at the lowest eigenvalue.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a Maass form f of weight k for G the function y^(-k/2) f is twice     *)
(* continuously differentiable and has the weight k for G; it tends to 0     *)
(* at every cusp if f is a Maass cusp form; and its shadow is holomorphic    *)
(* if the eigenvalue is (k/2) (1 - k/2).                                     *)
(* ------------------------------------------------------------------------- *)

let MAASS_FORMS_RPOW_NEG_MUL = prove
 (`!k G lam f.
        G SUBSET group_carrier modular_group /\ f IN maass_forms k G lam
        ==> continuously_differentiable 2 upper_halfplane
              (\z. Cx(Im z rpow (--(real_of_int k / &2))) * f z) /\
            (!g z. g IN G /\ z IN upper_halfplane
                   ==> modular_slash k g
                         (\z. Cx(Im z rpow (--(real_of_int k / &2))) * f z)
                         z =
                       Cx(Im z rpow (--(real_of_int k / &2))) * f z)`,
  REWRITE_TAC[IN_MAASS_FORMS] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`2`; `--(real_of_int k / &2)`;
      `\z. Cx(Im z rpow (--(real_of_int k / &2))) * (f:complex->complex) z`;
      `f:complex->complex`] CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW_MUL_EQ) THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `g IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MODULAR_SLASH_RPOW_NEG_MUL]]);;

let MAASS_CUSP_FORMS_MODULAR_SLASH_LIM = prove
 (`!k G lam f g.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN maass_cusp_forms k G lam /\ g IN group_carrier modular_group
        ==> (modular_slash k g
              (\z. Cx(Im z rpow (--(real_of_int k / &2))) * f z) --> Cx(&0))
            at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `G:int^2^2->bool`; `lam:complex`; `f:complex->complex`;
    `g:int^2^2`; `&1`] MAASS_CUSP_FORMS_EXPONENTIAL_DECAY) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  ABBREV_TAC `c = inv(&2 * &(modular_cusp_width G g))` THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC REAL_LT_INV THEN
    MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`] MODULAR_CUSP_WIDTH_POS) THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LIM_AT_IM_POSINFINITY; dist; COMPLEX_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`--(real_of_int k / &2)`; `c:real`]
    REALLIM_RPOW_MUL_EXP_NEG) THEN
  ASM_REWRITE_TAC[REALLIM_AT_POSINFINITY; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `e / (abs B + &1)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < abs B + &1`] THEN
  DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
  EXISTS_TAC `max b0 (&1)` THEN X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_SLASH_RPOW_NEG_MUL] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Im z`) THEN
  ASM_REWRITE_TAC[real_ge] THEN
  SUBGOAL_THEN `&0 < Im z rpow (--(real_of_int k / &2))` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_EXP;
               REAL_ARITH `&0 < x ==> abs x = x`] THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH `&0 < abs B + &1`] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> y < e ==> x < e`) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `exp(--(Im z / (&2 * &(modular_cusp_width G g)))) = exp(--(c * Im z))`
  SUBST1_TAC THENL
   [EXPAND_TAC "c" THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= v /\ B * v <= abs B * v
    ==> x <= B * v ==> x <= v * (abs B + &1)`) THEN
  REWRITE_TAC[REAL_EXP_POS_LE] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_EXP_POS_LE] THEN REAL_ARITH_TAC);;

let MAASS_FORMS_SHADOW_OPERATOR_HOLOMORPHIC = prove
 (`!k G f.
        f IN maass_forms k G
              (Cx(real_of_int k / &2 * (&1 - real_of_int k / &2)))
        ==> shadow_operator k
              (\z. Cx(Im z rpow (--(real_of_int k / &2))) * f z)
            holomorphic_on upper_halfplane`,
  REWRITE_TAC[IN_MAASS_FORMS] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `p = \z. Cx(Im z rpow (--(real_of_int k / &2))) *
            (f:complex->complex) z` THEN
  SUBGOAL_THEN
   `continuously_differentiable 2 upper_halfplane (p:complex->complex)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`2`; `--(real_of_int k / &2)`; `p:complex->complex`;
      `f:complex->complex`] CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW_MUL_EQ) THEN
    EXPAND_TAC "p" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_SHADOW_OPERATOR_EIGENFUNCTION] THEN
  MP_TAC(ISPECL
   [`real_of_int k`;
    `Cx(real_of_int k / &2 * (&1 - real_of_int k / &2))`;
    `f:complex->complex`;
    `\w. Cx(Im w rpow (real_of_int k / &2)) * (p:complex->complex) w`;
    `upper_halfplane`] HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_EQ) THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_TAC THEN EXPAND_TAC "p" THEN REWRITE_TAC[RPOW_NEG; CX_INV] THEN
  SUBGOAL_THEN `~(Cx(Im w rpow (real_of_int k / &2)) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ; RPOW_POS_LT];
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* So a Maass cusp form of weight k with the eigenvalue (k/2) (1 - k/2)      *)
(* is y^(k/2) times a holomorphic cusp form of weight k, for every integer   *)
(* k; it vanishes if k <= 0. The conjugates give the mirror statement for    *)
(* the eigenvalue (-k/2) (1 + k/2).                                          *)
(* ------------------------------------------------------------------------- *)

let MAASS_CUSP_FORMS_LOWEST_EIGENVALUE = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN maass_cusp_forms k G
              (Cx(real_of_int k / &2 * (&1 - real_of_int k / &2)))
        ==> (\z. Cx(Im z rpow (--(real_of_int k / &2))) * f z) IN
            cusp_forms k G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAASS_CUSP_FORMS_IMP_MAASS_FORMS) THEN
  MP_TAC(SPECL
   [`k:int`; `G:int^2^2->bool`;
    `Cx(real_of_int k / &2 * (&1 - real_of_int k / &2))`;
    `f:complex->complex`] MAASS_FORMS_RPOW_NEG_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC CUSP_FORMS_SHADOW_OPERATOR_HOLOMORPHIC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MONO THEN EXISTS_TAC `2` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC MAASS_FORMS_SHADOW_OPERATOR_HOLOMORPHIC THEN
    EXISTS_TAC `G:int^2^2->bool` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC MAASS_CUSP_FORMS_MODULAR_SLASH_LIM THEN
    MAP_EVERY EXISTS_TAC
     [`G:int^2^2->bool`;
      `Cx(real_of_int k / &2 * (&1 - real_of_int k / &2))`] THEN
    ASM_REWRITE_TAC[]]);;

let MAASS_CUSP_FORMS_LOWEST_EIGENVALUE_EQ = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G)
        ==> (f IN maass_cusp_forms k G
                   (Cx(real_of_int k / &2 * (&1 - real_of_int k / &2))) <=>
             ?p. p IN cusp_forms k G /\
                 !z. z IN upper_halfplane
                     ==> f z = Cx(Im z rpow (real_of_int k / &2)) * p z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    EXISTS_TAC `\z. Cx(Im z rpow (--(real_of_int k / &2))) *
                    (f:complex->complex) z` THEN
    ASM_SIMP_TAC[MAASS_CUSP_FORMS_LOWEST_EIGENVALUE] THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    DISCH_TAC THEN REWRITE_TAC[RPOW_NEG; CX_INV] THEN
    SUBGOAL_THEN `~(Cx(Im z rpow (real_of_int k / &2)) = Cx(&0))`
    MP_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ; RPOW_POS_LT];
      CONV_TAC COMPLEX_FIELD];
    DISCH_THEN(X_CHOOSE_THEN `p:complex->complex` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC MAASS_CUSP_FORMS_EQ THEN
    EXISTS_TAC `\z. Cx(Im z rpow (real_of_int k / &2)) *
                    (p:complex->complex) z` THEN
    ASM_SIMP_TAC[CUSP_FORMS_MAASS_CUSP_FORMS]]);;

let MAASS_CUSP_FORMS_LOWEST_EIGENVALUE_EQ_0 = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\ k <= &0 /\
        f IN maass_cusp_forms k G
              (Cx(real_of_int k / &2 * (&1 - real_of_int k / &2)))
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `G:int^2^2->bool`;
    `\z. Cx(Im z rpow (--(real_of_int k / &2))) * (f:complex->complex) z`]
   CUSP_FORMS_NONPOSITIVE_WEIGHT_GEN) THEN
  ASM_SIMP_TAC[MAASS_CUSP_FORMS_LOWEST_EIGENVALUE] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ] THEN
  MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
  MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC RPOW_POS_LT THEN
  ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE]);;

let MAASS_CUSP_FORMS_WEIGHT_ZERO_HARMONIC = prove
 (`!G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN maass_cusp_forms (&0) G (Cx(&0))
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MAASS_CUSP_FORMS_LOWEST_EIGENVALUE_EQ_0 THEN
  MAP_EVERY EXISTS_TAC [`&0:int`; `G:int^2^2->bool`] THEN
  ASM_REWRITE_TAC[INT_LE_REFL; int_of_num_th] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let MAASS_CUSP_FORMS_LOWEST_EIGENVALUE_CNJ = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        f IN maass_cusp_forms k G
              (Cx(real_of_int(--k) / &2 * (&1 - real_of_int(--k) / &2)))
        ==> (\z. Cx(Im z rpow (real_of_int k / &2)) * cnj(f z)) IN
            cusp_forms (--k) G`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP MAASS_CUSP_FORMS_CNJ) THEN
  REWRITE_TAC[CNJ_CX] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`--k:int`; `G:int^2^2->bool`; `\z. cnj((f:complex->complex) z)`]
   MAASS_CUSP_FORMS_LOWEST_EIGENVALUE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[int_neg_th; REAL_ARITH `--(--k / &2) = k / &2`]);;

let MAASS_CUSP_FORMS_LOWEST_EIGENVALUE_CNJ_EQ = prove
 (`!k G f.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G)
        ==> (f IN maass_cusp_forms k G
                   (Cx(real_of_int(--k) / &2 *
                       (&1 - real_of_int(--k) / &2))) <=>
             ?p. p IN cusp_forms (--k) G /\
                 !z. z IN upper_halfplane
                     ==> f z = Cx(Im z rpow (real_of_int(--k) / &2)) *
                               cnj(p z))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    EXISTS_TAC `\z. Cx(Im z rpow (real_of_int k / &2)) *
                    cnj((f:complex->complex) z)` THEN
    ASM_SIMP_TAC[MAASS_CUSP_FORMS_LOWEST_EIGENVALUE_CNJ] THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    DISCH_TAC THEN
    REWRITE_TAC[int_neg_th; REAL_ARITH `--k / &2 = --(k / &2)`; RPOW_NEG;
                CX_INV; CNJ_MUL; CNJ_CX; CNJ_CNJ] THEN
    SUBGOAL_THEN `~(Cx(Im z rpow (real_of_int k / &2)) = Cx(&0))`
    MP_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ; RPOW_POS_LT];
      CONV_TAC COMPLEX_FIELD];
    DISCH_THEN(X_CHOOSE_THEN `p:complex->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`--k:int`; `G:int^2^2->bool`; `p:complex->complex`]
      CUSP_FORMS_MAASS_CUSP_FORMS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MAASS_CUSP_FORMS_CNJ) THEN
    REWRITE_TAC[INT_NEG_NEG; CNJ_CX; CNJ_MUL] THEN
    DISCH_TAC THEN MATCH_MP_TAC MAASS_CUSP_FORMS_EQ THEN
    EXISTS_TAC `\z. Cx(Im z rpow (real_of_int(--k) / &2)) *
                    cnj((p:complex->complex) z)` THEN
    ASM_SIMP_TAC[]]);;
