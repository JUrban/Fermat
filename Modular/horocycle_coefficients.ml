(* ========================================================================= *)
(* Fourier coefficients on horocycles: the coefficients of a function on the *)
(* upper half-plane along the horizontal lines Im z = y, for functions that  *)
(* need not be holomorphic, and the hyperbolic Laplacian of weight k.        *)
(*                                                                           *)
(*   continuously_differentiable n s f                                       *)
(*                      f:real^M->real^N is n times continuously             *)
(*                      differentiable on s: for n = 0, f continuous_on s;   *)
(*                      for n + 1, f is differentiable at every point of s   *)
(*                      and all the functions                                *)
(*                      \x. frechet_derivative f (at x) h are n times        *)
(*                      continuously differentiable on s. It is meant for    *)
(*                      open s, where the first condition is                 *)
(*                      f differentiable_on s                                *)
(*                      (CONTINUOUSLY_DIFFERENTIABLE_SUC_OPEN).              *)
(*   hyperbolic_laplacian k f z                                              *)
(*                      = -y^2 (f_xx + f_yy) + i k y f_x at z = x + i y,     *)
(*                      the Laplacian of weight k (k real) of                *)
(*                      f:complex->complex.                                  *)
(*   horocycle_coefficient f m y                                             *)
(*                      = integral over 0 <= x <= 1 of                       *)
(*                      f(x + i y) exp(-2 pi i m x), for an integer m.       *)
(*                                                                           *)
(* The partial derivatives of f:complex->complex have no constants of their  *)
(* own: f_x(z) is frechet_derivative f (at z) (Cx(&1)) and f_y(z) is         *)
(* frechet_derivative f (at z) ii; they are the derivatives of f along the   *)
(* horizontal and the vertical line through z                                *)
(* (HAS_VECTOR_DERIVATIVE_FRECHET_DERIVATIVE_CX, _II).                       *)
(*                                                                           *)
(* Main results, for f continuous on the upper half-plane and y > 0; "of     *)
(* period 1" is !z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z:            *)
(*                                                                           *)
(*   HAS_INTEGRAL_HOROCYCLE_COEFFICIENT, HOROCYCLE_COEFFICIENT_ADD, _SUB,    *)
(*     _NEG, _LMUL, _IM_LMUL, _VSUM, _CONST, _EQ,                            *)
(*     HOROCYCLE_COEFFICIENT_BOUND, CONTINUOUS_ON_HOROCYCLE_COEFFICIENT: the *)
(*     integral exists; the coefficient is linear in f (and the coefficient  *)
(*     of h(Im z) f(z) is h(y) c_m(y)), depends only on the values of f on   *)
(*     the segment, is bounded by any bound for |f| on the segment, and is   *)
(*     continuous in y.                                                      *)
(*   HOROCYCLE_COEFFICIENT_BESSEL, HOROCYCLE_COEFFICIENT_BESSEL_BOUND:       *)
(*     Bessel's inequality. For every finite set s of integers the sum over  *)
(*     s of |c_m(y)|^2 is at most the integral of |f(x + i y)|^2 over        *)
(*     0 <= x <= 1, so at most B^2 if |f| <= B there.                        *)
(*   HOROCYCLE_COEFFICIENT_SYMMETRIC_SUMS, HOROCYCLE_COEFFICIENT_FAMILY_SUMS,*)
(*     HOROCYCLE_COEFFICIENT_EQ_0, HOROCYCLE_COEFFICIENT_CONSTANT: for f of  *)
(*     period 1, if the sums over |m| <= n of c_m(y) exp(2 pi i m x) have a  *)
(*     limit, the limit is f(x + i y); if the c_m(y) are summable over the   *)
(*     integers (family_summable, that is, absolutely summable), f(x + i y)  *)
(*     is the sum of the family c_m(y) exp(2 pi i m x); if all c_m(y)        *)
(*     vanish, f vanishes on the horocycle, and if they vanish for all m     *)
(*     other than 0, f is constant there.                                    *)
(*   HOROCYCLE_COEFFICIENT_FRECHET_DERIVATIVE_CX: for f continuously         *)
(*     differentiable of period 1 the coefficient of f_x is                  *)
(*     2 pi i m c_m(y).                                                      *)
(*   HAS_VECTOR_DERIVATIVE_HOROCYCLE_COEFFICIENT: for f continuously         *)
(*     differentiable, y |-> c_m(y) is differentiable at every y > 0 and     *)
(*     its derivative is the coefficient of f_y; stated with                 *)
(*     has_vector_derivative for the function \t. c_m(drop t) of t:real^1,   *)
(*     the form in which the library states differential equations           *)
(*     (PICARD_LINDELOF_RIGHT).                                              *)
(*   HOROCYCLE_COEFFICIENT_HYPERBOLIC_LAPLACIAN: for f twice continuously    *)
(*     differentiable of period 1, the coefficient of the Laplacian of       *)
(*     weight k of f is                                                      *)
(*       -y^2 c(f_yy) + (4 pi^2 m^2 y^2 - 2 pi k m y) c_m(y),                *)
(*     where c(f_yy) is the second derivative of c_m by the previous         *)
(*     theorem applied twice. So for an eigenfunction with the eigenvalue    *)
(*     lam the coefficients satisfy                                          *)
(*       c_m'' = (4 pi^2 m^2 - 2 pi k m / y - lam / y^2) c_m.                *)
(*   HOROCYCLE_COEFFICIENT_DIFFERENTIAL_EQUATION: this equation, as a system *)
(*     for c_m and the coefficient d_m of f_y: \t. c_m(drop t) has the       *)
(*     derivative d_m(y) at lift y, and \t. d_m(drop t) has the derivative   *)
(*     (4 pi^2 m^2 - 2 pi k m / y - lam / y^2) c_m(y) there (in the last     *)
(*     section of the file).                                                 *)
(*   HOROCYCLE_COEFFICIENT_TRANSLATION, HOROCYCLE_COEFFICIENT_REFLECTION,    *)
(*     HOROCYCLE_COEFFICIENT_CNJ: for f of period 1 the coefficient of       *)
(*     f(z + t), t real, is exp(2 pi i m t) c_m(y), and that of f(-cnj z)    *)
(*     is c_(-m)(y); the coefficient of cnj(f z) is cnj(c_(-m)(y)).          *)
(*                                                                           *)
(* The hyperbolic Laplacian: it depends only on the values of f near z, is   *)
(* linear on twice continuously differentiable functions                     *)
(* (HYPERBOLIC_LAPLACIAN_EQ, _ADD, _SUB, _LMUL, _CONST), and for a           *)
(* holomorphic f and every real a                                            *)
(*   Delta_k (y^a f) = a (1 - a) y^a f + i (k - 2 a) y^(a+1) f'              *)
(* (HYPERBOLIC_LAPLACIAN_RPOW_MUL_HOLOMORPHIC_GEN); so y^(k/2) f is an       *)
(* eigenfunction with the eigenvalue (k/2) (1 - k/2)                         *)
(* (HYPERBOLIC_LAPLACIAN_RPOW_MUL_HOLOMORPHIC), and Delta_k f = i k y f'     *)
(* (HYPERBOLIC_LAPLACIAN_HOLOMORPHIC). The function y^a itself is n times    *)
(* continuously differentiable on the upper half-plane for every n           *)
(* (CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW).                                 *)
(*                                                                           *)
(* General lemmas, in the first sections, not about horocycles:              *)
(*                                                                           *)
(*   - n times continuously differentiable functions: monotone in n and s    *)
(*     (CONTINUOUSLY_DIFFERENTIABLE_MONO, _SUBSET), the explicit forms for   *)
(*     n = 1 and n = 2, the rule CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE  *)
(*     (a function with a derivative f' x at every point x of an open set    *)
(*     whose values f' x h are n times continuously differentiable in x is   *)
(*     n + 1 times so), and on open sets: constants, linear maps, sums,      *)
(*     differences, finite sums, bilinear and complex products, linear maps  *)
(*     after f, f after affine maps, holomorphic functions after f, and      *)
(*     holomorphic functions themselves                                      *)
(*     (CONTINUOUSLY_DIFFERENTIABLE_BILINEAR, _COMPLEX_MUL,                  *)
(*     _LINEAR_COMPOSE, _COMPOSE_AFFINE, _HOLOMORPHIC_COMPOSE,               *)
(*     _HOLOMORPHIC).                                                        *)
(*   - Frechet derivatives as functions of the point                         *)
(*     (FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN, _ADD, _LINEAR_COMPOSE,     *)
(*     _COMPLEX_DIFFERENTIABLE, _PERIODIC), and the derivative along a line  *)
(*     (HAS_VECTOR_DERIVATIVE_ALONG_LINE).                                   *)
(*   - Integrals depending on a real parameter, with an integrable           *)
(*     majorant: continuity (CONTINUOUS_ON_INTEGRAL_PARAMETER) and           *)
(*     differentiation under the integral sign                               *)
(*     (HAS_VECTOR_DERIVATIVE_INTEGRAL), the analogue for a real parameter   *)
(*     of HAS_COMPLEX_DERIVATIVE_INTEGRAL in Multivariate/cauchy.ml,         *)
(*     with the same proof by dominated convergence.                         *)
(*   - The integral of a periodic vector function over a period does not     *)
(*     depend on the period (HAS_INTEGRAL_PERIODIC_OFFSET,                   *)
(*     HAS_INTEGRAL_PERIODIC_INTERVAL; the real case is in 100/fourier.ml),  *)
(*     and integrals of conjugates (HAS_INTEGRAL_CNJ_EQ, INTEGRAL_CNJ).      *)
(*   - Bessel's inequality for a finite orthonormal family of complex        *)
(*     functions on any set (BESSEL_INEQUALITY_COMPLEX).                     *)
(*   - The derivative of the dot product of two vector functions of a real   *)
(*     variable (HAS_REAL_DERIVATIVE_DOT), and u . (q u) = Re q |u|^2 for    *)
(*     complex numbers as vectors (COMPLEX_DOT_MUL_SELF); both stand in the  *)
(*     last section, with the differential equation.                         *)
(*   - Fourier series of a continuous g:real^1->complex of period 1, with    *)
(*     the coefficients c(m) = integral over [0,1] of g(x) exp(-2 pi i m x): *)
(*     orthogonality (HAS_INTEGRAL_CEXP_UNIT_PERIOD), Bessel's inequality    *)
(*     (BESSEL_INEQUALITY_UNIT_PERIOD), the coefficients of a translate      *)
(*     (FOURIER_COEFFICIENT_TRANSLATION_UNIT_PERIOD), and uniqueness and     *)
(*     expansion: if the symmetric partial sums of the Fourier series        *)
(*     converge at a point, the limit is the value of g there                *)
(*     (FOURIER_SERIES_SYMMETRIC_SUMS_UNIT_PERIOD, _FAMILY_SUMS_,            *)
(*     FOURIER_SERIES_UNIQUE_UNIT_PERIOD).                                   *)
(*                                                                           *)
(* Method. Bessel's inequality is the expansion of the integral of           *)
(* |g - p|^2 >= 0 for the partial sum p. Uniqueness and expansion come from  *)
(* Fejer's theorem in the form FOURIER_COSINE_SERIES_UNIT_PERIOD of          *)
(* Multivariate/poisson_summation.ml (a real continuous function of period   *)
(* 1 is the sum of its cosine series at 0 if that converges), applied to     *)
(* u |-> Re(w g(a + u)) for w = 1 and w = -i: the cosine coefficients of     *)
(* this function are the real parts of w (c(k) e(k a) + c(-k) e(-k a)) / 2.  *)
(* The coefficient of f_x is an integration by parts over a period; the      *)
(* derivative in y is differentiation under the integral sign, with a        *)
(* bound for f_y on a compact rectangle as the majorant.                     *)
(* ========================================================================= *)

needs "Multivariate/poisson_summation.ml";;
needs "Multivariate/family_sums.ml";;
needs "Modular/modular_group.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: n times continuously differentiable functions.            *)
(* ------------------------------------------------------------------------- *)

let continuously_differentiable = define
 `(continuously_differentiable 0 s (f:real^M->real^N) <=>
        f continuous_on s) /\
  (continuously_differentiable (SUC n) s f <=>
        (!x. x IN s ==> f differentiable (at x)) /\
        (!h. continuously_differentiable n s
               (\x. frechet_derivative f (at x) h)))`;;

let CONTINUOUSLY_DIFFERENTIABLE_1 = prove
 (`!f:real^M->real^N s.
        continuously_differentiable 1 s f <=>
        (!x. x IN s ==> f differentiable (at x)) /\
        (!h. (\x. frechet_derivative f (at x) h) continuous_on s)`,
  REWRITE_TAC[ONE; continuously_differentiable]);;

let CONTINUOUSLY_DIFFERENTIABLE_2 = prove
 (`!f:real^M->real^N s.
        continuously_differentiable 2 s f <=>
        (!x. x IN s ==> f differentiable (at x)) /\
        (!h x. x IN s
               ==> (\x. frechet_derivative f (at x) h) differentiable
                   (at x)) /\
        (!h h'. (\x. frechet_derivative
                       (\x. frechet_derivative f (at x) h) (at x) h')
                continuous_on s)`,
  REWRITE_TAC[TWO; ONE; continuously_differentiable] THEN MESON_TAC[]);;

let CONTINUOUSLY_DIFFERENTIABLE_SUC_OPEN = prove
 (`!n (f:real^M->real^N) s.
        open s
        ==> (continuously_differentiable (SUC n) s f <=>
             f differentiable_on s /\
             !h. continuously_differentiable n s
                   (\x. frechet_derivative f (at x) h))`,
  SIMP_TAC[continuously_differentiable;
           DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT]);;

let CONTINUOUSLY_DIFFERENTIABLE_1_OPEN = prove
 (`!f:real^M->real^N s.
        open s
        ==> (continuously_differentiable 1 s f <=>
             f differentiable_on s /\
             !h. (\x. frechet_derivative f (at x) h) continuous_on s)`,
  SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_1;
           DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT]);;

let CONTINUOUSLY_DIFFERENTIABLE_FRECHET_DERIVATIVE = prove
 (`!n (f:real^M->real^N) s h.
        continuously_differentiable (SUC n) s f
        ==> continuously_differentiable n s
              (\x. frechet_derivative f (at x) h)`,
  SIMP_TAC[continuously_differentiable]);;

let CONTINUOUSLY_DIFFERENTIABLE_MONO = prove
 (`!f:real^M->real^N s m n.
        continuously_differentiable n s f /\ m <= n
        ==> continuously_differentiable m s f`,
  SUBGOAL_THEN
   `!n (f:real^M->real^N) s.
        continuously_differentiable (SUC n) s f
        ==> continuously_differentiable n s f`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[continuously_differentiable] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      ASM_SIMP_TAC[DIFFERENTIABLE_IMP_CONTINUOUS_AT];
      REPEAT GEN_TAC THEN
      ONCE_REWRITE_TAC[continuously_differentiable] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ_ALT] THEN
    MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
    REPEAT(CONJ_TAC THENL [CONV_TAC TAUT; ALL_TAC]) THEN
    ASM_REWRITE_TAC[]]);;

let CONTINUOUSLY_DIFFERENTIABLE_SUBSET = prove
 (`!n (f:real^M->real^N) s t.
        continuously_differentiable n s f /\ t SUBSET s
        ==> continuously_differentiable n t f`,
  INDUCT_TAC THEN REWRITE_TAC[continuously_differentiable] THENL
   [MESON_TAC[CONTINUOUS_ON_SUBSET]; ALL_TAC] THEN
  REPEAT STRIP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s:real^M->bool` THEN
  ASM_REWRITE_TAC[]);;

let CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON = prove
 (`!n (f:real^M->real^N) s.
        continuously_differentiable n s f ==> f continuous_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `s:real^M->bool`; `0`; `n:num`]
    CONTINUOUSLY_DIFFERENTIABLE_MONO) THEN
  ASM_REWRITE_TAC[LE_0; continuously_differentiable]);;

let CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT = prove
 (`!n (f:real^M->real^N) s x.
        continuously_differentiable n s f /\ ~(n = 0) /\ x IN s
        ==> f differentiable (at x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `s:real^M->bool`; `1`; `n:num`]
    CONTINUOUSLY_DIFFERENTIABLE_MONO) THEN
  ASM_SIMP_TAC[LE_1; CONTINUOUSLY_DIFFERENTIABLE_1]);;

let CONTINUOUSLY_DIFFERENTIABLE_EQ = prove
 (`!n (f:real^M->real^N) g s.
        open s /\ (!x. x IN s ==> f x = g x) /\
        continuously_differentiable n s f
        ==> continuously_differentiable n s g`,
  INDUCT_TAC THEN REWRITE_TAC[continuously_differentiable] THENL
   [MESON_TAC[CONTINUOUS_ON_EQ]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN s
        ==> ((g:real^M->real^N) has_derivative frechet_derivative f (at x))
            (at x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC [`f:real^M->real^N`; `s:real^M->bool`] THEN
    ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[differentiable]; ALL_TAC] THEN
  X_GEN_TAC `h:real^M` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `\x. frechet_derivative (f:real^M->real^N) (at x) h` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  AP_THM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN ASM_SIMP_TAC[]);;

let CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE = prove
 (`!n (f:real^M->real^N) f' s.
        open s /\
        (!x. x IN s ==> (f has_derivative f' x) (at x)) /\
        (!h. continuously_differentiable n s (\x. f' x h))
        ==> continuously_differentiable (SUC n) s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[continuously_differentiable] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[differentiable]; ALL_TAC] THEN
  X_GEN_TAC `h:real^M` THEN MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ THEN
  EXISTS_TAC `\x. (f':real^M->real^M->real^N) x h` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  AP_THM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN ASM_SIMP_TAC[]);;

let CONTINUOUSLY_DIFFERENTIABLE_CONST = prove
 (`!n s c:real^N. continuously_differentiable n s (\x:real^M. c)`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[continuously_differentiable; CONTINUOUS_ON_CONST;
                  DIFFERENTIABLE_CONST; FRECHET_DERIVATIVE_CONST_AT]);;

let CONTINUOUSLY_DIFFERENTIABLE_LINEAR = prove
 (`!n s f:real^M->real^N. linear f ==> continuously_differentiable n s f`,
  INDUCT_TAC THEN REWRITE_TAC[continuously_differentiable] THEN
  SIMP_TAC[LINEAR_CONTINUOUS_ON; DIFFERENTIABLE_LINEAR] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. frechet_derivative (f:real^M->real^N) (at x) = f`
   (fun th -> REWRITE_TAC[th; CONTINUOUSLY_DIFFERENTIABLE_CONST]) THEN
  GEN_TAC THEN MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN
  ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR]);;

let CONTINUOUSLY_DIFFERENTIABLE_ID = prove
 (`!n s. continuously_differentiable n s (\x:real^N. x)`,
  SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LINEAR; LINEAR_ID]);;

let CONTINUOUSLY_DIFFERENTIABLE_ADD = prove
 (`!n (f:real^M->real^N) g s.
        open s /\ continuously_differentiable n s f /\
        continuously_differentiable n s g
        ==> continuously_differentiable n s (\x. f x + g x)`,
  INDUCT_TAC THENL
   [SIMP_TAC[continuously_differentiable; CONTINUOUS_ON_ADD]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE THEN
  EXISTS_TAC `\x h. frechet_derivative (f:real^M->real^N) (at x) h +
                    frechet_derivative g (at x) h` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[continuously_differentiable]) THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN
  ASM_SIMP_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS]);;

let CONTINUOUSLY_DIFFERENTIABLE_LINEAR_COMPOSE = prove
 (`!n (f:real^M->real^N) (g:real^N->real^P) s.
        open s /\ linear g /\ continuously_differentiable n s f
        ==> continuously_differentiable n s (\x. g(f x))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[continuously_differentiable] THEN REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE THEN
  EXISTS_TAC `\x h. (g:real^N->real^P)
                    (frechet_derivative (f:real^M->real^N) (at x) h)` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[continuously_differentiable]) THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `g:real^N->real^P`;
                 `frechet_derivative (f:real^M->real^N) (at x)`;
                 `g:real^N->real^P`; `x:real^M`] DIFF_CHAIN_AT) THEN
  ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS; HAS_DERIVATIVE_LINEAR] THEN
  REWRITE_TAC[o_DEF]);;

let CONTINUOUSLY_DIFFERENTIABLE_NEG = prove
 (`!n (f:real^M->real^N) s.
        open s /\ continuously_differentiable n s f
        ==> continuously_differentiable n s (\x. --f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `f:real^M->real^N`; `(--):real^N->real^N`;
                 `s:real^M->bool`]
    CONTINUOUSLY_DIFFERENTIABLE_LINEAR_COMPOSE) THEN
  ASM_REWRITE_TAC[LINEAR_NEGATION]);;

let CONTINUOUSLY_DIFFERENTIABLE_CMUL = prove
 (`!n (f:real^M->real^N) c s.
        open s /\ continuously_differentiable n s f
        ==> continuously_differentiable n s (\x. c % f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `f:real^M->real^N`; `\x:real^N. c % x`;
                 `s:real^M->bool`]
    CONTINUOUSLY_DIFFERENTIABLE_LINEAR_COMPOSE) THEN
  ASM_REWRITE_TAC[LINEAR_SCALING]);;

let CONTINUOUSLY_DIFFERENTIABLE_SUB = prove
 (`!n (f:real^M->real^N) g s.
        open s /\ continuously_differentiable n s f /\
        continuously_differentiable n s g
        ==> continuously_differentiable n s (\x. f x - g x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VECTOR_SUB] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_ADD THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_NEG]);;

let CONTINUOUSLY_DIFFERENTIABLE_VSUM = prove
 (`!n (f:A->real^M->real^N) k s.
        open s /\ FINITE k /\
        (!i. i IN k ==> continuously_differentiable n s (f i))
        ==> continuously_differentiable n s (\x. vsum k (\i. f i x))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; CONTINUOUSLY_DIFFERENTIABLE_CONST;
           FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_ADD THEN
  ASM_SIMP_TAC[ETA_AX]);;

let CONTINUOUSLY_DIFFERENTIABLE_BILINEAR = prove
 (`!n (h:real^N->real^P->real^Q) (f:real^M->real^N) g s.
        open s /\ bilinear h /\ continuously_differentiable n s f /\
        continuously_differentiable n s g
        ==> continuously_differentiable n s (\x. h (f x) (g x))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[continuously_differentiable] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC BILINEAR_CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `continuously_differentiable n s (f:real^M->real^N) /\
    continuously_differentiable n s (g:real^M->real^P)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MONO THEN
    EXISTS_TAC `SUC n` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[continuously_differentiable]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE THEN
  EXISTS_TAC
   `\x d. (h:real^N->real^P->real^Q) (f x)
            (frechet_derivative (g:real^M->real^P) (at x) d) +
          h (frechet_derivative (f:real^M->real^N) (at x) d) (g x)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_BILINEAR_AT THEN
    ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
    ALL_TAC] THEN
  X_GEN_TAC `d:real^M` THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_ADD THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`h:real^N->real^P->real^Q`; `f:real^M->real^N`;
      `\x. frechet_derivative (g:real^M->real^P) (at x) d`;
      `s:real^M->bool`]);
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`h:real^N->real^P->real^Q`;
      `\x. frechet_derivative (f:real^M->real^N) (at x) d`;
      `g:real^M->real^P`; `s:real^M->bool`])] THEN
  ASM_REWRITE_TAC[]);;

let CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL = prove
 (`!n (f:real^M->complex) g s.
        open s /\ continuously_differentiable n s f /\
        continuously_differentiable n s g
        ==> continuously_differentiable n s (\x. f x * g x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `( * ):complex->complex->complex`;
                 `f:real^M->complex`; `g:real^M->complex`; `s:real^M->bool`]
    CONTINUOUSLY_DIFFERENTIABLE_BILINEAR) THEN
  ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL]);;

let CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_LMUL = prove
 (`!n (f:real^M->complex) c s.
        open s /\ continuously_differentiable n s f
        ==> continuously_differentiable n s (\x. c * f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `f:real^M->complex`; `\z:complex. c * z`;
                 `s:real^M->bool`]
    CONTINUOUSLY_DIFFERENTIABLE_LINEAR_COMPOSE) THEN
  ASM_REWRITE_TAC[LINEAR_COMPLEX_MUL]);;

let CONTINUOUSLY_DIFFERENTIABLE_CNJ = prove
 (`!n (f:real^M->complex) s.
        open s /\ continuously_differentiable n s f
        ==> continuously_differentiable n s (\x. cnj(f x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `f:real^M->complex`; `cnj`; `s:real^M->bool`]
    CONTINUOUSLY_DIFFERENTIABLE_LINEAR_COMPOSE) THEN
  ASM_REWRITE_TAC[LINEAR_CNJ]);;

let CONTINUOUSLY_DIFFERENTIABLE_COMPOSE_AFFINE = prove
 (`!n (f:real^N->real^P) (g:real^M->real^N) c s t.
        open t /\ linear g /\ continuously_differentiable n s f /\
        (!x. x IN t ==> g x + c IN s)
        ==> continuously_differentiable n t (\x. f(g x + c))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[continuously_differentiable] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\x. (f:real^N->real^P)((g:real^M->real^N) x + c)) =
      f o (\x. g x + c)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_ADD; LINEAR_CONTINUOUS_ON;
                 CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `s:real^N->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE THEN
  EXISTS_TAC
   `\x h. frechet_derivative (f:real^N->real^P) (at (g x + c))
                             ((g:real^M->real^N) h)` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[continuously_differentiable]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\x:real^M. (g:real^M->real^N) x + c`; `f:real^N->real^P`;
      `g:real^M->real^N`;
      `frechet_derivative (f:real^N->real^P) (at (g(x:real^M) + c))`;
      `x:real^M`] DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
    MP_TAC(ISPECL
     [`g:real^M->real^N`; `g:real^M->real^N`; `\x:real^M. c:real^N`;
      `\h:real^M. vec 0:real^N`; `at(x:real^M)`] HAS_DERIVATIVE_ADD) THEN
    ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR; HAS_DERIVATIVE_CONST] THEN
    REWRITE_TAC[VECTOR_ADD_RID; ETA_AX];
    X_GEN_TAC `h:real^M` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`\x. frechet_derivative (f:real^N->real^P) (at x)
                              ((g:real^M->real^N) h)`;
      `g:real^M->real^N`; `c:real^N`; `s:real^N->bool`;
      `t:real^M->bool`]) THEN
    ASM_REWRITE_TAC[]]);;

let CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC_COMPOSE = prove
 (`!n (f:real^M->complex) g s t.
        open s /\ open t /\ g holomorphic_on t /\
        continuously_differentiable n s f /\ (!x. x IN s ==> f x IN t)
        ==> continuously_differentiable n s (\x. g(f x))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[continuously_differentiable] THEN REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `t:complex->bool` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `continuously_differentiable n s (f:real^M->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MONO THEN
    EXISTS_TAC `SUC n` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[continuously_differentiable]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE THEN
  EXISTS_TAC
   `\x h. complex_derivative g ((f:real^M->complex) x) *
          frechet_derivative f (at x) h` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`f:real^M->complex`; `g:complex->complex`;
      `frechet_derivative (f:real^M->complex) (at x)`;
      `\h. complex_derivative g ((f:real^M->complex) x) * h`;
      `x:real^M`] DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
    REWRITE_TAC[GSYM has_complex_derivative;
                HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    ASM_SMT_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT];
    X_GEN_TAC `h:real^M` THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`f:real^M->complex`; `complex_derivative g`; `s:real^M->bool`;
      `t:complex->bool`]) THEN
    ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE]]);;

let CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC = prove
 (`!n f s. open s /\ f holomorphic_on s
           ==> continuously_differentiable n s f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`n:num`; `\x:complex. x`; `f:complex->complex`; `s:complex->bool`;
    `s:complex->bool`] CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC_COMPOSE) THEN
  ASM_REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_ID; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: Frechet derivatives, and derivatives along lines.         *)
(* ------------------------------------------------------------------------- *)

let FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN = prove
 (`!f g:real^M->real^N s x.
        open s /\ x IN s /\ (!y. y IN s ==> f y = g y)
        ==> frechet_derivative f (at x) = frechet_derivative g (at x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[frechet_derivative] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `f':real^M->real^N` THEN EQ_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THENL
   [MAP_EVERY EXISTS_TAC [`f:real^M->real^N`; `s:real^M->bool`];
    MAP_EVERY EXISTS_TAC [`g:real^M->real^N`; `s:real^M->bool`]] THEN
  ASM_SIMP_TAC[]);;

let FRECHET_DERIVATIVE_ADD = prove
 (`!f g:real^M->real^N x.
        f differentiable (at x) /\ g differentiable (at x)
        ==> frechet_derivative (\x. f x + g x) (at x) =
            \h. frechet_derivative f (at x) h + frechet_derivative g (at x) h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN
  MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN
  ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS; ETA_AX]);;

let FRECHET_DERIVATIVE_LINEAR_COMPOSE = prove
 (`!f:real^M->real^N g:real^N->real^P x.
        f differentiable (at x) /\ linear g
        ==> frechet_derivative (\x. g(f x)) (at x) =
            \h. g(frechet_derivative f (at x) h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `g:real^N->real^P`;
                 `frechet_derivative (f:real^M->real^N) (at x)`;
                 `g:real^N->real^P`; `x:real^M`] DIFF_CHAIN_AT) THEN
  ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS; HAS_DERIVATIVE_LINEAR] THEN
  REWRITE_TAC[o_DEF]);;

let FRECHET_DERIVATIVE_COMPLEX_DIFFERENTIABLE = prove
 (`!f z. f complex_differentiable (at z)
         ==> frechet_derivative f (at z) = \h. complex_derivative f z * h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN
  ASM_REWRITE_TAC[GSYM has_complex_derivative;
                  HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE]);;

let FRECHET_DERIVATIVE_PERIODIC = prove
 (`!f:real^M->real^N s a x.
        open s /\ (!y. y IN s ==> f(y + a) = f y) /\ x IN s /\
        f differentiable (at (x + a))
        ==> frechet_derivative f (at (x + a)) = frechet_derivative f (at x)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `frechet_derivative (\y. (f:real^M->real^N)(y + a)) (at x)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN
    MP_TAC(ISPECL
     [`\y:real^M. y + a`; `f:real^M->real^N`; `\h:real^M. h`;
      `frechet_derivative (f:real^M->real^N) (at (x + a))`; `x:real^M`]
     DIFF_CHAIN_AT) THEN
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS; o_DEF; ETA_AX] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`\y:real^M. y`; `\h:real^M. h`; `\y:real^M. a:real^M`;
      `\h:real^M. vec 0:real^M`; `at(x:real^M)`] HAS_DERIVATIVE_ADD) THEN
    REWRITE_TAC[HAS_DERIVATIVE_ID; HAS_DERIVATIVE_CONST; VECTOR_ADD_RID];
    MATCH_MP_TAC FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_SIMP_TAC[]]);;

let HAS_VECTOR_DERIVATIVE_ALONG_LINE = prove
 (`!f:real^M->real^N a v t.
        f differentiable (at (a + drop t % v))
        ==> ((\t. f(a + drop t % v)) has_vector_derivative
             frechet_derivative f (at (a + drop t % v)) v) (at t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[has_vector_derivative] THEN
  MP_TAC(ISPECL
   [`\t. (a:real^M) + drop t % v`; `f:real^M->real^N`;
    `\h. drop h % (v:real^M)`;
    `frechet_derivative (f:real^M->real^N) (at (a + drop t % v))`;
    `t:real^1`] DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS; o_DEF] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`\t:real^1. a:real^M`; `\h:real^1. vec 0:real^M`;
      `\t. drop t % (v:real^M)`; `\h. drop h % (v:real^M)`;
      `at(t:real^1)`] HAS_DERIVATIVE_ADD) THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST; VECTOR_ADD_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC;
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `h:real^1` THEN
    MATCH_MP_TAC LINEAR_CMUL THEN ASM_SIMP_TAC[LINEAR_FRECHET_DERIVATIVE]]);;

let HAS_VECTOR_DERIVATIVE_FRECHET_DERIVATIVE_CX = prove
 (`!f:complex->complex x y.
        f differentiable (at (Cx(drop x) + ii * Cx y))
        ==> ((\x. f(Cx(drop x) + ii * Cx y)) has_vector_derivative
             frechet_derivative f (at (Cx(drop x) + ii * Cx y)) (Cx(&1)))
            (at x)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `ii * Cx y`; `Cx(&1)`; `x:real^1`]
    HAS_VECTOR_DERIVATIVE_ALONG_LINE) THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_RID;
              ISPEC `ii * Cx y` COMPLEX_ADD_SYM]);;

let HAS_VECTOR_DERIVATIVE_FRECHET_DERIVATIVE_II = prove
 (`!f:complex->complex x y.
        f differentiable (at (Cx x + ii * Cx(drop y)))
        ==> ((\y. f(Cx x + ii * Cx(drop y))) has_vector_derivative
             frechet_derivative f (at (Cx x + ii * Cx(drop y))) ii)
            (at y)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `Cx x`; `ii`; `y:real^1`]
    HAS_VECTOR_DERIVATIVE_ALONG_LINE) THEN
  REWRITE_TAC[COMPLEX_CMUL; ISPECL [`Cx t`; `ii`] COMPLEX_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: integrals depending on a real parameter.                  *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_ON_INTEGRAL_PARAMETER = prove
 (`!f:real^P->real^M->real^N s k g.
        (!x. x IN k ==> (\t. f t x) continuous_on s) /\
        (!t. t IN s ==> (f t) integrable_on k) /\
        g integrable_on k /\
        (!t x. t IN s /\ x IN k ==> norm(f t x) <= drop(g x))
        ==> (\t. integral k (f t)) continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTINUOUS_ON_SEQUENTIALLY] THEN
  MAP_EVERY X_GEN_TAC [`x:num->real^P`; `a:real^P`] THEN STRIP_TAC THEN
  REWRITE_TAC[o_DEF] THEN
  MP_TAC(ISPECL
   [`\n:num. (f:real^P->real^M->real^N) (x n)`;
    `(f:real^P->real^M->real^N) a`;
    `g:real^M->real^1`; `k:real^M->bool`] DOMINATED_CONVERGENCE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:real^M`) THEN
  ASM_REWRITE_TAC[CONTINUOUS_ON_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:num->real^P`; `a:real^P`]) THEN
  ASM_REWRITE_TAC[o_DEF]);;

let HAS_VECTOR_DERIVATIVE_INTEGRAL = prove
 (`!f:real^1->real^M->real^N f' s k g t.
        open s /\
        (!u x. u IN s /\ x IN k
               ==> ((\u. f u x) has_vector_derivative f' u x) (at u)) /\
        (!u. u IN s ==> (f u) integrable_on k) /\
        g integrable_on k /\
        (!u x. u IN s /\ x IN k ==> norm(f' u x) <= drop(g x)) /\
        t IN s
        ==> (f' t) integrable_on k /\
            ((\u. integral k (f u)) has_vector_derivative
             integral k (f' t)) (at t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "der") STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `t:real^1` o
    GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x u. x IN k /\ u IN ball(t,e)
          ==> norm((f:real^1->real^M->real^N) u x - f t x)
              <= drop(g x) * norm(u - t)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\u. (f:real^1->real^M->real^N) u x`;
      `\u h. drop h % (f':real^1->real^M->real^N) u x`;
      `ball(t:real^1,e)`; `drop((g:real^M->real^1) x)`]
     DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[CONVEX_BALL] THEN ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `v:real^1` THEN DISCH_TAC THENL
       [MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
        REWRITE_TAC[GSYM has_vector_derivative] THEN
        USE_THEN "der" MATCH_MP_TAC THEN ASM SET_TAC[];
        W(MP_TAC o PART_MATCH (lhand o rand) ONORM_LE_EQ o snd) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN
          CONJ_TAC THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC;
          DISCH_THEN SUBST1_TAC] THEN
        X_GEN_TAC `h:real^1` THEN REWRITE_TAC[NORM_MUL; NORM_1] THEN
        GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN
        REWRITE_TAC[REAL_ABS_POS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM SET_TAC[]];
      DISCH_THEN(MP_TAC o SPECL [`u:real^1`; `t:real^1`]) THEN
      ASM_SIMP_TAC[CENTRE_IN_BALL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:num->real^1.
        (!n. x n IN ball(t,e) DELETE t) /\ (x --> t) sequentially
        ==> (f' t:real^M->real^N) integrable_on k /\
            ((\n. inv(drop(x n - t)) %
                  (integral k (f(x n)) - integral k (f t))) -->
             integral k (f' t)) sequentially`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num->real^1` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n. (x:num->real^1) n IN s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\n y. inv(drop((x:num->real^1) n - t)) %
             ((f:real^1->real^M->real^N) (x n) y - f t y)`;
      `(f':real^1->real^M->real^N) t`;
      `g:real^M->real^1`; `k:real^M->bool`] DOMINATED_CONVERGENCE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN
        MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_SIMP_TAC[ETA_AX];
        ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`n:num`; `y:real^M`] THEN DISCH_TAC THEN
        REWRITE_TAC[NORM_MUL; REAL_ABS_INV] THEN
        ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
        SUBGOAL_THEN `&0 < abs(drop((x:num->real^1) n - t))`
        ASSUME_TAC THENL
         [ASM_REWRITE_TAC[GSYM NORM_1; NORM_POS_LT; VECTOR_SUB_EQ];
          ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REWRITE_TAC[GSYM NORM_1] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN
        REMOVE_THEN "der" (MP_TAC o SPECL [`t:real^1`; `y:real^M`]) THEN
        ASM_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_AT_1D; LIM_AT_SEQUENTIALLY] THEN
        DISCH_THEN(MP_TAC o SPEC `x:num->real^1`) THEN
        ASM_REWRITE_TAC[o_DEF]];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `(\y. (f:real^1->real^M->real^N) (x(n:num)) y - f t y) integrable_on k`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_CMUL] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`(f:real^1->real^M->real^N) (x(n:num))`;
      `(f:real^1->real^M->real^N) t`; `k:real^M->bool`] INTEGRAL_SUB) THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`t:real^1`; `ball(t:real^1,e)`] LIMPT_SEQUENTIAL) THEN
    ASM_SIMP_TAC[LIMPT_BALL; CENTRE_IN_CBALL; REAL_LT_IMP_LE] THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_AT_1D] THEN
    MP_TAC(ISPECL
     [`\y. inv(drop(y - t)) %
           (integral k ((f:real^1->real^M->real^N) y) - integral k (f t))`;
      `integral k ((f':real^1->real^M->real^N) t)`;
      `t:real^1`; `ball(t:real^1,e)`] LIM_WITHIN_OPEN) THEN
    ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[LIM_WITHIN_SEQUENTIALLY] THEN
    X_GEN_TAC `x:num->real^1` THEN STRIP_TAC THEN REWRITE_TAC[o_DEF] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:num->real^1`) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: integrals of periodic functions over a period, and        *)
(* integrals of conjugates.                                                  *)
(* ------------------------------------------------------------------------- *)

let HAS_INTEGRAL_PERIODIC_OFFSET = prove
 (`!f:real^1->real^N i a b c.
        (!x. f(x + (b - a)) = f x) /\ (f has_integral i) (interval[a,b])
        ==> ((\x. f(x + c)) has_integral i) (interval[a,b])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ONCE_REWRITE_TAC[HAS_INTEGRAL_COMPONENTWISE] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `j:num` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\t. (f:real^1->real^N)(lift t)$j`; `(i:real^N)$j`;
    `drop a`; `drop b`; `drop c`] HAS_REAL_INTEGRAL_PERIODIC_OFFSET) THEN
  REWRITE_TAC[has_real_integral; o_DEF; IMAGE_LIFT_REAL_INTERVAL] THEN
  ASM_REWRITE_TAC[LIFT_ADD; LIFT_SUB; LIFT_DROP]);;

let INTEGRAL_PERIODIC_OFFSET = prove
 (`!f:real^1->real^N a b c.
        (!x. f(x + (b - a)) = f x) /\ f integrable_on interval[a,b]
        ==> integral (interval[a,b]) (\x. f(x + c)) =
            integral (interval[a,b]) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_INTEGRAL_PERIODIC_OFFSET THEN
  ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL]);;

let HAS_INTEGRAL_PERIODIC_INTERVAL = prove
 (`!f:real^1->real^N i a b c.
        (!x. f(x + (b - a)) = f x) /\ (f has_integral i) (interval[a,b])
        ==> (f has_integral i) (interval[a + c,b + c])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `c:real^1` o
    MATCH_MP HAS_INTEGRAL_PERIODIC_OFFSET) THEN
  ONCE_REWRITE_TAC[VECTOR_ADD_SYM] THEN
  REWRITE_TAC[HAS_INTEGRAL_TRANSLATION; GSYM INTERVAL_TRANSLATION]);;

let HAS_INTEGRAL_CNJ_EQ = prove
 (`!f:real^N->complex i s.
        ((\x. cnj(f x)) has_integral cnj i) s <=> (f has_integral i) s`,
  REPEAT GEN_TAC THEN EQ_TAC THEN
  DISCH_THEN(MP_TAC o ISPEC `cnj` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_LINEAR)) THEN
  REWRITE_TAC[LINEAR_CNJ; o_DEF; CNJ_CNJ; ETA_AX]);;

let INTEGRAL_CNJ = prove
 (`!f:real^N->complex s.
        f integrable_on s
        ==> integral s (\x. cnj(f x)) = cnj(integral s f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  ASM_REWRITE_TAC[HAS_INTEGRAL_CNJ_EQ; GSYM HAS_INTEGRAL_INTEGRAL]);;

let REAL_INTEGRABLE_NORM_POW_2 = prove
 (`!g:real^1->real^N a b.
        g continuous_on interval[lift a,lift b]
        ==> (\x. norm(g(lift x)) pow 2) real_integrable_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON; o_DEF; LIFT_DROP;
              IMAGE_LIFT_REAL_INTERVAL] THEN
  MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
  MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
  ASM_REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: Bessel's inequality for a finite orthonormal family of    *)
(* complex functions.                                                        *)
(* ------------------------------------------------------------------------- *)

let BESSEL_INEQUALITY_COMPLEX = prove
 (`!(e:A->real^N->complex) g k s.
        FINITE s /\
        (\x. g x * cnj(g x)) integrable_on k /\
        (!m. m IN s ==> (\x. g x * cnj(e m x)) integrable_on k) /\
        (!m n. m IN s /\ n IN s
               ==> ((\x. e m x * cnj(e n x)) has_integral
                    (if m = n then Cx(&1) else Cx(&0))) k)
        ==> sum s (\m. norm(integral k (\x. g x * cnj(e m x))) pow 2)
            <= Re(integral k (\x. g x * cnj(g x)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `c = \m. integral k
             (\x. (g:real^N->complex) x *
                  cnj((e:A->real^N->complex) m x))` THEN
  ABBREV_TAC
   `p = \x. vsum s (\m. (c:A->complex) m * (e:A->real^N->complex) m x)` THEN
  SUBGOAL_THEN
   `!m. m IN s
        ==> ((\x. (g:real^N->complex) x * cnj((e:A->real^N->complex) m x))
             has_integral c m) k`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[GSYM HAS_INTEGRAL_INTEGRAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n IN s
        ==> ((\x. (p:real^N->complex) x * cnj((e:A->real^N->complex) n x))
             has_integral c n) k`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:A` THEN DISCH_TAC THEN EXPAND_TAC "p" THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
    SUBGOAL_THEN
     `(c:A->complex) n =
      vsum s (\m. c m * (if m = n then Cx(&1) else Cx(&0)))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       `vsum s (\m:A. if m = n then (c:A->complex) n else vec 0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:A` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
        ASM_REWRITE_TAC[VSUM_DELTA]];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_INTEGRAL_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:A` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. ((g:real^N->complex) x - p x) * cnj(p x)) has_integral Cx(&0)) k`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!x. ((g:real^N->complex) x - p x) * cnj(p x) =
          vsum s (\n. cnj(c n) *
                      (g x * cnj((e:A->real^N->complex) n x) -
                       p x * cnj(e n x)))`
     (fun th -> REWRITE_TAC[th])
    THENL
     [GEN_TAC THEN EXPAND_TAC "p" THEN
      ASM_SIMP_TAC[CNJ_VSUM; GSYM VSUM_COMPLEX_LMUL] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[CNJ_MUL] THEN
      REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `Cx(&0) = vsum s (\n:A. cnj(c n) * (c n - c n))`
    SUBST1_TAC THENL
     [REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_RZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_INTEGRAL_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
    MATCH_MP_TAC HAS_INTEGRAL_SUB THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x. ((g:real^N->complex) x - p x) * cnj(g x)) has_integral
     (integral k (\x. g x * cnj(g x)) -
      Cx(sum s (\m:A. norm(c m:complex) pow 2)))) k`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN MATCH_MP_TAC HAS_INTEGRAL_SUB THEN
    ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
    SUBGOAL_THEN
     `!x. (p:real^N->complex) x * cnj(g x) =
          vsum s (\m. c m * cnj(g x * cnj((e:A->real^N->complex) m x)))`
     (fun th -> REWRITE_TAC[th])
    THENL
     [GEN_TAC THEN EXPAND_TAC "p" THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
      REWRITE_TAC[CNJ_MUL; CNJ_CNJ] THEN MATCH_MP_TAC VSUM_EQ THEN
      REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM VSUM_CX; CX_POW; GSYM COMPLEX_MUL_CNJ] THEN
    MATCH_MP_TAC HAS_INTEGRAL_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
    ASM_SIMP_TAC[HAS_INTEGRAL_CNJ_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x. ((g:real^N->complex) x - p x) * cnj(g x - p x)`;
    `k:real^N->bool`;
    `integral k (\x. (g:real^N->complex) x * cnj(g x)) -
     Cx(sum s (\m:A. norm(c m:complex) pow 2)) - Cx(&0)`;
    `1`] HAS_INTEGRAL_COMPONENT_POS) THEN
  REWRITE_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF; RE_SUB; RE_CX] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[CNJ_SUB; COMPLEX_SUB_LDISTRIB] THEN
      MATCH_MP_TAC HAS_INTEGRAL_SUB THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; RE_CX] THEN
      REWRITE_TAC[REAL_LE_POW_2]];
    EXPAND_TAC "c" THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the functions exp(2 pi i m x) on the unit interval.       *)
(* ------------------------------------------------------------------------- *)

let CEXP_2PI_II_INT = prove
 (`!n. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n)) = Cx(&1)`,
  GEN_TAC THEN MP_TAC(SPEC `real_of_int n` CEXP_INTEGER_2PI) THEN
  REWRITE_TAC[INTEGER_REAL_OF_INT; CX_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

let CEXP_2PI_II_INT_PERIODIC = prove
 (`!m x. cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                 Cx(drop(x + vec 1)))) =
         cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x)))`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `m:int` CEXP_2PI_II_INT) THEN
  REWRITE_TAC[COMPLEX_RING
   `a * b * c * d * e:complex = (a * b * c * d) * e`] THEN
  SPEC_TAC(`Cx(&2) * Cx pi * ii * Cx(real_of_int m)`,`c:complex`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[DROP_ADD; DROP_VEC; CX_ADD; COMPLEX_ADD_LDISTRIB] THEN
  ASM_REWRITE_TAC[COMPLEX_NEG_ADD; CEXP_ADD; COMPLEX_MUL_RID; CEXP_NEG;
                  COMPLEX_INV_1]);;

let NORM_CEXP_2PI_II_INT = prove
 (`!m x. norm(cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx x))) =
         &1`,
  REWRITE_TAC[NORM_CEXP; RE_NEG; GSYM CX_MUL; RE_MUL_CX; RE_MUL_II; IM_CX;
              REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0]);;

let CONTINUOUS_ON_CEXP_CX_DROP = prove
 (`!c s. (\x:real^1. cexp(c * Cx(drop x))) continuous_on s`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
  SIMP_TAC[CONTINUOUS_ON_CX_DROP; CONTINUOUS_ON_ID]);;

let CONTINUOUS_ON_CEXP_2PI_II_INT = prove
 (`!m s. (\x. cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                      Cx(drop x)))) continuous_on s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_RING
   `--(a * b * c * d * e):complex = (--(a * b * c * d)) * e`] THEN
  REWRITE_TAC[CONTINUOUS_ON_CEXP_CX_DROP]);;

let HAS_VECTOR_DERIVATIVE_CEXP_2PI_II_INT = prove
 (`!m x. ((\x. cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                       Cx(drop x))))
          has_vector_derivative
          --(Cx(&2) * Cx pi * ii * Cx(real_of_int m)) *
          cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x))))
         (at x)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
  COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING);;

let HAS_INTEGRAL_CEXP_UNIT_PERIOD = prove
 (`!n. ((\x. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * Cx(drop x)))
        has_integral (if n = &0 then Cx(&1) else Cx(&0)))
       (interval[vec 0,vec 1])`,
  GEN_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                    CEXP_0] THEN
    MP_TAC(ISPECL [`vec 0:real^1`; `vec 1:real^1`; `Cx(&1)`]
      HAS_INTEGRAL_CONST) THEN
    REWRITE_TAC[CONTENT_UNIT_1; VECTOR_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING
   `a * b * c * d * e:complex = (a * b * c * d) * e`] THEN
  SUBGOAL_THEN
   `~(Cx(&2) * Cx pi * ii * Cx(real_of_int n) = Cx(&0)) /\
    cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n)) = Cx(&1)`
  MP_TAC THENL
   [REWRITE_TAC[CEXP_2PI_II_INT; COMPLEX_ENTIRE; CX_INJ; II_NZ; PI_NZ;
                REAL_OF_NUM_EQ; ARITH_EQ] THEN
    ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
    ALL_TAC] THEN
  SPEC_TAC(`Cx(&2) * Cx pi * ii * Cx(real_of_int n)`,`c:complex`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:real^1. cexp(c * Cx(drop x)) / c`;
    `\x:real^1. cexp(c * Cx(drop x))`;
    `vec 0:real^1`; `vec 1:real^1`] FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_REWRITE_TAC[DROP_VEC; REAL_POS; COMPLEX_MUL_RZERO; COMPLEX_MUL_RID;
                  CEXP_0; COMPLEX_SUB_REFL] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
  COMPLEX_DIFF_TAC THEN
  UNDISCH_TAC `~(c = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: Fourier coefficients and Fourier series of continuous     *)
(* complex functions of period 1.                                            *)
(* ------------------------------------------------------------------------- *)

let BESSEL_INEQUALITY_UNIT_PERIOD = prove
 (`!g:real^1->complex s.
        g continuous_on interval[vec 0,vec 1] /\ FINITE s
        ==> sum s (\m. norm(integral (interval[vec 0,vec 1])
                         (\x. g x *
                              cexp(--(Cx(&2) * Cx pi * ii *
                                      Cx(real_of_int m) * Cx(drop x)))))
                       pow 2)
            <= real_integral (real_interval[&0,&1])
                             (\x. norm(g(lift x)) pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(m:int) (x:real^1).
        cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x))`;
    `g:real^1->complex`; `interval[vec 0:real^1,vec 1]`; `s:int->bool`]
   BESSEL_INEQUALITY_COMPLEX) THEN
  ASM_REWRITE_TAC[CNJ_CEXP; CNJ_MUL; CNJ_CX; CNJ_II; GSYM CEXP_ADD] THEN
  REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON_COMPOSE THEN
      ASM_REWRITE_TAC[LINEAR_CNJ];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[COMPLEX_RING
       `--(a * b * c * d * e):complex = (--(a * b * c * d)) * e`] THEN
      REWRITE_TAC[CONTINUOUS_ON_CEXP_CX_DROP];
      MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN STRIP_TAC THEN
      MP_TAC(SPEC `m - n:int` HAS_INTEGRAL_CEXP_UNIT_PERIOD) THEN
      REWRITE_TAC[INT_SUB_0; int_sub_th; CX_SUB] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a:real = b ==> x <= a ==> x <= b`) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MP_TAC(ISPECL
   [`\x. (g:real^1->complex) x * cnj(g x)`;
    `integral (interval[vec 0,vec 1])
              (\x. (g:real^1->complex) x * cnj(g x))`;
    `real_interval[&0,&1]`] HAS_REAL_INTEGRAL_RE_IM) THEN
  REWRITE_TAC[IMAGE_LIFT_REAL_INTERVAL; LIFT_NUM] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LINEAR_CONTINUOUS_ON_COMPOSE THEN
    ASM_REWRITE_TAC[LINEAR_CNJ];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; RE_CX]]);;

let FOURIER_INTEGRAND_UNIT_PERIOD = prove
 (`!g:real^1->complex m i c.
        (!x. g(x + vec 1) = g x) /\
        ((\x. g x * cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                            Cx(drop x))))
         has_integral i) (interval[vec 0,vec 1])
        ==> ((\x. g x * cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                                Cx(drop x))))
             has_integral i) (interval[c,vec 1 + c])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x. (g:real^1->complex) x *
         cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x)))`;
    `i:complex`; `vec 0:real^1`; `vec 1:real^1`; `c:real^1`]
   HAS_INTEGRAL_PERIODIC_INTERVAL) THEN
  ASM_REWRITE_TAC[VECTOR_SUB_RZERO; VECTOR_ADD_LID;
                  CEXP_2PI_II_INT_PERIODIC]);;

let FOURIER_COEFFICIENT_TRANSLATION_UNIT_PERIOD = prove
 (`!g:real^1->complex a m.
        g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x)
        ==> integral (interval[vec 0,vec 1])
              (\x. g(x + a) *
                   cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                           Cx(drop x)))) =
            cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop a)) *
            integral (interval[vec 0,vec 1])
              (\x. g x *
                   cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                           Cx(drop x))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `m:int` CEXP_2PI_II_INT) THEN
  REWRITE_TAC[COMPLEX_RING
   `a * b * c * d * e:complex = (a * b * c * d) * e`] THEN
  SPEC_TAC(`Cx(&2) * Cx pi * ii * Cx(real_of_int m)`,`c:complex`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `f = \x. (g:real^1->complex) x * cexp(--(c * Cx(drop x)))` THEN
  SUBGOAL_THEN
   `(f:real^1->complex) continuous_on (:real^1) /\
    (!x. f(x + (vec 1 - vec 0)) = f x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_LNEG; CONTINUOUS_ON_CEXP_CX_DROP];
      ASM_REWRITE_TAC[VECTOR_SUB_RZERO; DROP_ADD; DROP_VEC; CX_ADD] THEN
      REWRITE_TAC[COMPLEX_ADD_LDISTRIB; COMPLEX_NEG_ADD; CEXP_ADD] THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID; CEXP_NEG; COMPLEX_INV_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. (g:real^1->complex)(x + a) * cexp(--(c * Cx(drop x)))) =
    (\x. cexp(c * Cx(drop a)) * f(x + a))`
  SUBST1_TAC THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[FUN_EQ_THM; DROP_ADD; CX_ADD] THEN
    REWRITE_TAC[COMPLEX_ADD_LDISTRIB; COMPLEX_NEG_ADD; CEXP_ADD] THEN
    X_GEN_TAC `x:real^1` THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `u * v = Cx(&1) ==> gx * ex = u * gx * ex * v`) THEN
    REWRITE_TAC[GSYM CEXP_ADD; COMPLEX_ADD_RINV; CEXP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. (f:real^1->complex)(x + a)) integrable_on interval[vec 0,vec 1]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST] THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_COMPLEX_LMUL] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC INTEGRAL_PERIODIC_OFFSET THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]);;

let FOURIER_SERIES_SYMMETRIC_SUMS_UNIT_PERIOD = prove
 (`!g:real^1->complex l a.
        g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x) /\
        ((\m. integral (interval[vec 0,vec 1])
                (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                   Cx(real_of_int m) * Cx(drop x)))) *
              cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop a)))
         symmetric_sums l) (:int)
        ==> g a = l`,
  let lemma1 = prove
   (`!g:real^1->complex w k.
        g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x)
        ==> ((\u. Re(w * g(lift u)) * cos(&2 * pi * &k * u))
             has_real_integral
             Re(w * (integral (interval[vec 0,vec 1])
                       (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                          Cx(real_of_int(&k)) * Cx(drop x)))) +
                     integral (interval[vec 0,vec 1])
                       (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                          Cx(real_of_int(-- &k)) *
                                          Cx(drop x)))))) / &2)
            (real_interval[--(&1 / &2),&1 / &2])`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!m. ((\x. (g:real^1->complex) x *
                cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x))))
           has_integral
           integral (interval[vec 0,vec 1])
             (\x. g x * cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                                Cx(drop x)))))
          (interval[lift(--(&1 / &2)),lift(&1 / &2)])`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `lift(&1 / &2) = vec 1 + lift(--(&1 / &2))` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM LIFT_NUM; GSYM LIFT_ADD] THEN AP_TERM_TAC THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC FOURIER_INTEGRAND_UNIT_PERIOD THEN
      ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
      MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
      REWRITE_TAC[CONTINUOUS_ON_CEXP_2PI_II_INT] THEN
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP HAS_INTEGRAL_ADD
      (CONJ (SPEC `&k:int` th) (SPEC `-- &k:int` th)))) THEN
    DISCH_THEN(MP_TAC o SPEC `w:complex` o
      MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
    REWRITE_TAC[GSYM IMAGE_LIFT_REAL_INTERVAL] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP HAS_REAL_INTEGRAL_RE_IM) THEN
    DISCH_THEN(MP_TAC o SPEC `inv(&2)` o MATCH_MP HAS_REAL_INTEGRAL_RMUL) THEN
    REWRITE_TAC[GSYM real_div; LIFT_DROP] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ABS_TAC THEN
    REWRITE_TAC[COMPLEX_RING
     `w * (g * a + g * b):complex = (w * g) * (a + b)`] THEN
    SUBGOAL_THEN
     `cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(&k)) * Cx x)) +
      cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(-- &k)) * Cx x)) =
      Cx(&2 * cos(&2 * pi * &k * x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG; CX_MUL; CX_COS; ccos] THEN
      SUBGOAL_THEN
       `--(Cx(&2) * Cx pi * ii * Cx(&k) * Cx x) =
        --ii * (Cx(&2) * Cx pi * Cx(&k) * Cx x) /\
        --(Cx(&2) * Cx pi * ii * --Cx(&k) * Cx x) =
        ii * (Cx(&2) * Cx pi * Cx(&k) * Cx x)`
       (fun th -> REWRITE_TAC[th])
      THENL [CONJ_TAC THEN CONV_TAC COMPLEX_RING; CONV_TAC COMPLEX_FIELD];
      REWRITE_TAC[RE_MUL_CX] THEN REAL_ARITH_TAC]) in
  let lemma2 = prove
   (`!g:real^1->complex l.
        g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x) /\
        ((\m. integral (interval[vec 0,vec 1])
                (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                   Cx(real_of_int m) * Cx(drop x)))))
         symmetric_sums l) (:int)
        ==> g(vec 0) = l`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!w. Re(w * (g:real^1->complex)(vec 0)) = Re(w * l)`
    ASSUME_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[COMPLEX_EQ] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&1)`) THEN
        REWRITE_TAC[COMPLEX_MUL_LID];
        FIRST_X_ASSUM(MP_TAC o SPEC `--ii`) THEN
        REWRITE_TAC[COMPLEX_MUL_LNEG; RE_NEG; RE_MUL_II; REAL_NEG_NEG]]] THEN
    X_GEN_TAC `w:complex` THEN
    FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [SYMMETRIC_SUMS_SERIES_ALT]) THEN
    DISCH_THEN(MP_TAC o SPEC `w:complex` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_SUMS_RE) THEN
    DISCH_THEN(MP_TAC o SPEC `inv(&2)` o MATCH_MP REAL_SERIES_RMUL) THEN
    REWRITE_TAC[o_DEF; GSYM real_div] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(!k. real_integral (real_interval[--(&1 / &2),&1 / &2])
             (\u. Re(w * (g:real^1->complex)(lift u)) *
                  cos(&2 * pi * &k * u)) =
           Re(w * (integral (interval[vec 0,vec 1])
                     (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                        Cx(real_of_int(&k)) *
                                        Cx(drop x)))) +
                   integral (interval[vec 0,vec 1])
                     (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                        Cx(real_of_int(-- &k)) *
                                        Cx(drop x)))))) / &2) /\
      real_integral (real_interval[--(&1 / &2),&1 / &2])
             (\u. Re(w * (g:real^1->complex)(lift u))) =
      Re(w * integral (interval[vec 0,vec 1])
                     (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                        Cx(real_of_int(&0)) *
                                        Cx(drop x)))))`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
        MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o SPEC `0`) THEN
        REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; COS_0; REAL_MUL_RID;
                    INT_NEG_0; ETA_AX] THEN
        DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[COMPLEX_ADD_LDISTRIB; RE_ADD] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPEC `\u. Re(w * (g:real^1->complex)(lift u))`
      FOURIER_COSINE_SERIES_UNIT_PERIOD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `Re(w * (l - integral (interval[vec 0,vec 1])
                     (\x. (g:real^1->complex) x *
                          cexp(--(Cx(&2) * Cx pi * ii *
                                  Cx(real_of_int(&0)) * Cx(drop x)))))) /
      &2`) THEN
    ASM_REWRITE_TAC[LIFT_ADD; LIFT_NUM] THEN ANTS_TAC THENL
     [REWRITE_TAC[REAL_CONTINUOUS_ON; o_DEF; IMAGE_LIFT_UNIV; LIFT_DROP] THEN
      REWRITE_TAC[RE_DEF] THEN
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_SUB_LDISTRIB; RE_SUB] THEN REAL_ARITH_TAC]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. (g:real^1->complex)(x + a)`; `l:complex`] lemma2) THEN
  REWRITE_TAC[VECTOR_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST] THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    GEN_TAC THEN
    ONCE_REWRITE_TAC[VECTOR_ARITH `(x + v) + a:real^1 = (x + a) + v`] THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ABS_TAC THEN
    ASM_SIMP_TAC[FOURIER_COEFFICIENT_TRANSLATION_UNIT_PERIOD] THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM]);;

let FOURIER_SERIES_FAMILY_SUMS_UNIT_PERIOD = prove
 (`!g:real^1->complex a.
        g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x) /\
        family_summable (:int)
          (\m. integral (interval[vec 0,vec 1])
                (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                   Cx(real_of_int m) * Cx(drop x)))))
        ==> ((\m. integral (interval[vec 0,vec 1])
                   (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                      Cx(real_of_int m) * Cx(drop x)))) *
                  cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                       Cx(drop a)))
             family_sums g a) (:int)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `family_summable (:int)
     (\m. integral (interval[vec 0,vec 1])
           (\x. (g:real^1->complex) x *
                cexp(--(Cx(&2) * Cx pi * ii *
                        Cx(real_of_int m) * Cx(drop x)))) *
          cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop a)))`
  MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM FAMILY_SUMMABLE_NORM] THEN
    FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [GSYM FAMILY_SUMMABLE_NORM]) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_MUL_CX; RE_MUL_II; IM_CX;
                REAL_MUL_RZERO; REAL_MUL_LZERO; REAL_NEG_0; REAL_EXP_0;
                REAL_MUL_RID; GSYM CX_MUL; RE_CX];
    REWRITE_TAC[family_summable] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:complex` ASSUME_TAC) THEN
    SUBGOAL_THEN `(g:real^1->complex) a = l`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC FOURIER_SERIES_SYMMETRIC_SUMS_UNIT_PERIOD THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FAMILY_SUMS_IMP_SYMMETRIC_SUMS THEN ASM_REWRITE_TAC[]]);;

let FOURIER_SERIES_UNIQUE_UNIT_PERIOD = prove
 (`!g:real^1->complex.
        g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x) /\
        (!m. integral (interval[vec 0,vec 1])
               (\x. g x * cexp(--(Cx(&2) * Cx pi * ii *
                                  Cx(real_of_int m) * Cx(drop x)))) =
             Cx(&0))
        ==> !x. g x = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FOURIER_SERIES_SYMMETRIC_SUMS_UNIT_PERIOD THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; SYMMETRIC_SUMS_0]);;

(* ------------------------------------------------------------------------- *)
(* The hyperbolic Laplacian of weight k.                                     *)
(* ------------------------------------------------------------------------- *)

let hyperbolic_laplacian = new_definition
 `hyperbolic_laplacian (k:real) (f:complex->complex) (z:complex) =
        --Cx(Im z pow 2) *
        (frechet_derivative
           (\w. frechet_derivative f (at w) (Cx(&1))) (at z) (Cx(&1)) +
         frechet_derivative
           (\w. frechet_derivative f (at w) ii) (at z) ii) +
        ii * Cx(k * Im z) * frechet_derivative f (at z) (Cx(&1))`;;

let HYPERBOLIC_LAPLACIAN_EQ = prove
 (`!k f g s z.
        open s /\ z IN s /\ (!w. w IN s ==> f w = g w)
        ==> hyperbolic_laplacian k f z = hyperbolic_laplacian k g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hyperbolic_laplacian] THEN
  SUBGOAL_THEN
   `!w. w IN s
        ==> frechet_derivative (f:complex->complex) (at w) =
            frechet_derivative g (at w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC `s:complex->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. frechet_derivative
          (\w. frechet_derivative (f:complex->complex) (at w) h) (at z) =
        frechet_derivative (\w. frechet_derivative g (at w) h) (at z)`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  EXISTS_TAC `s:complex->bool` THEN ASM_SIMP_TAC[]);;

let HYPERBOLIC_LAPLACIAN_ADD = prove
 (`!k f g s z.
        open s /\ continuously_differentiable 2 s f /\
        continuously_differentiable 2 s g /\ z IN s
        ==> hyperbolic_laplacian k (\w. f w + g w) z =
            hyperbolic_laplacian k f z + hyperbolic_laplacian k g z`,
  REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_2] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!h. frechet_derivative
          (\w. frechet_derivative (\w. (f:complex->complex) w + g w)
                                  (at w) h) (at z) =
        \d. frechet_derivative (\w. frechet_derivative f (at w) h) (at z) d +
            frechet_derivative (\w. frechet_derivative g (at w) h) (at z) d`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    TRANS_TAC EQ_TRANS
     `frechet_derivative
       (\w. frechet_derivative (f:complex->complex) (at w) h +
            frechet_derivative g (at w) h) (at z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      EXISTS_TAC `s:complex->bool` THEN
      ASM_SIMP_TAC[FRECHET_DERIVATIVE_ADD];
      MATCH_MP_TAC FRECHET_DERIVATIVE_ADD THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[hyperbolic_laplacian; FRECHET_DERIVATIVE_ADD] THEN
  CONV_TAC COMPLEX_RING);;

let HYPERBOLIC_LAPLACIAN_LMUL = prove
 (`!k f c s z.
        open s /\ continuously_differentiable 2 s f /\ z IN s
        ==> hyperbolic_laplacian k (\w. c * f w) z =
            c * hyperbolic_laplacian k f z`,
  REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_2] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN s
        ==> frechet_derivative (\w. c * (f:complex->complex) w) (at w) =
            \h. c * frechet_derivative f (at w) h`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `\z:complex. c * z`; `w:complex`]
      FRECHET_DERIVATIVE_LINEAR_COMPOSE) THEN
    ASM_SIMP_TAC[LINEAR_COMPLEX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. frechet_derivative
          (\w. frechet_derivative (\w. c * (f:complex->complex) w)
                                  (at w) h) (at z) =
        \d. c * frechet_derivative
                  (\w. frechet_derivative f (at w) h) (at z) d`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    TRANS_TAC EQ_TRANS
     `frechet_derivative
       (\w. c * frechet_derivative (f:complex->complex) (at w) h) (at z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      EXISTS_TAC `s:complex->bool` THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`\w. frechet_derivative (f:complex->complex) (at w) h`;
        `\z:complex. c * z`; `z:complex`]
       FRECHET_DERIVATIVE_LINEAR_COMPOSE) THEN
      ASM_SIMP_TAC[LINEAR_COMPLEX_MUL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[hyperbolic_laplacian] THEN CONV_TAC COMPLEX_RING);;

let HYPERBOLIC_LAPLACIAN_SUB = prove
 (`!k f g s z.
        open s /\ continuously_differentiable 2 s f /\
        continuously_differentiable 2 s g /\ z IN s
        ==> hyperbolic_laplacian k (\w. f w - g w) z =
            hyperbolic_laplacian k f z - hyperbolic_laplacian k g z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\w. (f:complex->complex) w - g w) = (\w. f w + --Cx(&1) * g w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:real`; `f:complex->complex`; `\w. --Cx(&1) * (g:complex->complex) w`;
    `s:complex->bool`; `z:complex`] HYPERBOLIC_LAPLACIAN_ADD) THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_LMUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:real`; `g:complex->complex`; `--Cx(&1)`;
    `s:complex->bool`; `z:complex`] HYPERBOLIC_LAPLACIAN_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_RING);;

let HYPERBOLIC_LAPLACIAN_CONST = prove
 (`!k c z. hyperbolic_laplacian k (\w. c) z = Cx(&0)`,
  REWRITE_TAC[hyperbolic_laplacian; FRECHET_DERIVATIVE_CONST_AT] THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ADD_RID; COMPLEX_MUL_RZERO]);;

let HYPERBOLIC_LAPLACIAN_HOLOMORPHIC = prove
 (`!k f s z.
        open s /\ f holomorphic_on s /\ z IN s
        ==> hyperbolic_laplacian k f z =
            ii * Cx(k * Im z) * complex_derivative f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!w. w IN s ==> f complex_differentiable (at w)) /\
    (!w. w IN s ==> (complex_derivative f) complex_differentiable (at w))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT;
                  HOLOMORPHIC_COMPLEX_DERIVATIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. frechet_derivative
          (\w. frechet_derivative (f:complex->complex) (at w) h) (at z) =
        \d. (complex_derivative (complex_derivative f) z * d) * h`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    TRANS_TAC EQ_TRANS
     `frechet_derivative (\w. complex_derivative f w * h) (at z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      EXISTS_TAC `s:complex->bool` THEN
      ASM_SIMP_TAC[FRECHET_DERIVATIVE_COMPLEX_DIFFERENTIABLE];
      MP_TAC(ISPECL
       [`complex_derivative f`; `\u:complex. u * h`; `z:complex`]
       FRECHET_DERIVATIVE_LINEAR_COMPOSE) THEN
      ASM_SIMP_TAC[FRECHET_DERIVATIVE_COMPLEX_DIFFERENTIABLE;
                   COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE;
                   LINEAR_COMPLEX_RMUL; LINEAR_ID]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[hyperbolic_laplacian;
               FRECHET_DERIVATIVE_COMPLEX_DIFFERENTIABLE] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The Laplacian of y^a times a holomorphic function.                        *)
(* ------------------------------------------------------------------------- *)

let HAS_DERIVATIVE_CX_IM_RPOW = prove
 (`!b w. &0 < Im w
         ==> ((\w. Cx(Im w rpow b)) has_derivative
              (\h. Cx(b * Im w rpow (b - &1)) * Cx(Im h))) (at w)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC [`\w. Cx(Im w) cpow Cx b`; `{w | Im w > &0}`] THEN
  ASM_SIMP_TAC[OPEN_HALFSPACE_IM_GT; IN_ELIM_THM; real_gt; CX_RPOW] THEN
  MP_TAC(ISPECL
   [`\w. Cx(Im w)`; `\u. u cpow Cx b`; `\h. Cx(Im h)`;
    `\d. (Cx b * Cx(Im w) cpow (Cx b - Cx(&1))) * d`; `w:complex`]
   DIFF_CHAIN_AT) THEN
  REWRITE_TAC[o_DEF; GSYM has_complex_derivative] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`Cx o Im`; `at(w:complex)`] HAS_DERIVATIVE_LINEAR) THEN
      REWRITE_TAC[LINEAR_CX_IM; o_DEF];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CPOW THEN
      ASM_REWRITE_TAC[RE_CX]];
    ASM_SIMP_TAC[CX_MUL; CX_RPOW; CX_SUB]]);;

let HAS_DERIVATIVE_CX_IM_RPOW_MUL = prove
 (`!b g g' w.
        &0 < Im w /\ (g has_complex_derivative g') (at w)
        ==> ((\w. Cx(Im w rpow b) * g w) has_derivative
             (\h. Cx(Im w rpow b) * g' * h +
                  (Cx(b * Im w rpow (b - &1)) * Cx(Im h)) * g w)) (at w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`( * ):complex->complex->complex`; `\w. Cx(Im w rpow b)`;
    `g:complex->complex`;
    `\h. Cx(b * Im w rpow (b - &1)) * Cx(Im h)`;
    `\h:complex. g' * h`; `w:complex`] HAS_DERIVATIVE_BILINEAR_AT) THEN
  ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL; HAS_DERIVATIVE_CX_IM_RPOW;
               GSYM has_complex_derivative]);;

let FRECHET_DERIVATIVE_CX_IM_RPOW_MUL = prove
 (`!b g g' w.
        &0 < Im w /\ (g has_complex_derivative g') (at w)
        ==> frechet_derivative (\w. Cx(Im w rpow b) * g w) (at w) =
            \h. Cx(Im w rpow b) * g' * h +
                (Cx(b * Im w rpow (b - &1)) * Cx(Im h)) * g w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN
  MATCH_MP_TAC HAS_DERIVATIVE_CX_IM_RPOW_MUL THEN ASM_REWRITE_TAC[]);;

let CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW = prove
 (`!n a. continuously_differentiable n upper_halfplane
           (\z. Cx(Im z rpow a))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ THEN
  EXISTS_TAC `\z. Cx(Im z) cpow Cx a` THEN
  SIMP_TAC[OPEN_UPPER_HALFPLANE; IN_UPPER_HALFPLANE; CX_RPOW] THEN
  MP_TAC(ISPECL
   [`n:num`; `\z. Cx(Im z)`; `\u. u cpow Cx a`; `upper_halfplane`;
    `{u | Re u > &0}`] CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC_COMPOSE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE; OPEN_HALFSPACE_RE_GT; IN_ELIM_THM;
              RE_CX; real_gt; IN_UPPER_HALFPLANE] THEN
  CONJ_TAC THENL
   [SIMP_TAC[HOLOMORPHIC_ON_OPEN; REWRITE_RULE[real_gt] OPEN_HALFSPACE_RE_GT;
             IN_ELIM_THM] THEN
    X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
    EXISTS_TAC `Cx a * u cpow (Cx a - Cx(&1))` THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CPOW THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`n:num`; `upper_halfplane`; `Cx o Im`]
      CONTINUOUSLY_DIFFERENTIABLE_LINEAR) THEN
    REWRITE_TAC[LINEAR_CX_IM; o_DEF]]);;

let HYPERBOLIC_LAPLACIAN_RPOW_MUL_HOLOMORPHIC_GEN = prove
 (`!k a f s z.
        open s /\ s SUBSET upper_halfplane /\ f holomorphic_on s /\ z IN s
        ==> hyperbolic_laplacian k (\w. Cx(Im w rpow a) * f w) z =
            Cx(a * (&1 - a)) * Cx(Im z rpow a) * f z +
            ii * Cx((k - &2 * a) * Im z) * Cx(Im z rpow a) *
            complex_derivative f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!w. w IN s ==> &0 < Im w) /\
    (!w. w IN s
         ==> (f has_complex_derivative complex_derivative f w) (at w)) /\
    (!w. w IN s
         ==> (complex_derivative f has_complex_derivative
              complex_derivative (complex_derivative f) w) (at w))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; IN_UPPER_HALFPLANE]) THEN
    ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT;
                  HOLOMORPHIC_COMPLEX_DERIVATIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN s
        ==> frechet_derivative (\w. Cx(Im w rpow a) * f w) (at w) =
            \h. Cx(Im w rpow a) * complex_derivative f w * h +
                (Cx(a * Im w rpow (a - &1)) * Cx(Im h)) * f w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FRECHET_DERIVATIVE_CX_IM_RPOW_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. frechet_derivative
          (\w. frechet_derivative (\w. Cx(Im w rpow a) * f w) (at w) v)
          (at z) =
        \h. (Cx(Im z rpow a) *
             (complex_derivative (complex_derivative f) z * v) * h +
             (Cx(a * Im z rpow (a - &1)) * Cx(Im h)) *
             (complex_derivative f z * v)) +
            (Cx(Im z rpow (a - &1)) *
             ((Cx a * Cx(Im v)) * complex_derivative f z) * h +
             (Cx((a - &1) * Im z rpow (a - &1 - &1)) * Cx(Im h)) *
             ((Cx a * Cx(Im v)) * f z))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    TRANS_TAC EQ_TRANS
     `frechet_derivative
       (\w. Cx(Im w rpow a) * (complex_derivative f w * v) +
            Cx(Im w rpow (a - &1)) * ((Cx a * Cx(Im v)) * f w)) (at z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      EXISTS_TAC `s:complex->bool` THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[CX_MUL] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN
    MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`a:real`; `\w. complex_derivative f w * v`;
        `complex_derivative (complex_derivative f) z * v`; `z:complex`]
       HAS_DERIVATIVE_CX_IM_RPOW_MUL) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_RMUL_AT THEN
      ASM_SIMP_TAC[ETA_AX];
      MP_TAC(ISPECL
       [`a - &1`; `\w. (Cx a * Cx(Im v)) * (f:complex->complex) w`;
        `(Cx a * Cx(Im v)) * complex_derivative f z`; `z:complex`]
       HAS_DERIVATIVE_CX_IM_RPOW_MUL) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
      ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[hyperbolic_laplacian] THEN
  REWRITE_TAC[IM_CX; IM_II; COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_RID; COMPLEX_MUL_RID] THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1] THEN
  REWRITE_TAC[CX_MUL; CX_DIV; CX_SUB; CX_POW] THEN
  SUBGOAL_THEN `~(Cx(Im z) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let HYPERBOLIC_LAPLACIAN_RPOW_MUL_HOLOMORPHIC = prove
 (`!k f s z.
        open s /\ s SUBSET upper_halfplane /\ f holomorphic_on s /\ z IN s
        ==> hyperbolic_laplacian k (\w. Cx(Im w rpow (k / &2)) * f w) z =
            Cx(k / &2 * (&1 - k / &2)) * Cx(Im z rpow (k / &2)) * f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:real`; `k / &2`; `f:complex->complex`; `s:complex->bool`;
    `z:complex`] HYPERBOLIC_LAPLACIAN_RPOW_MUL_HOLOMORPHIC_GEN) THEN
  ASM_REWRITE_TAC[REAL_ARITH `k - &2 * k / &2 = &0`; REAL_MUL_LZERO;
                  COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* Fourier coefficients on horocycles: existence, linearity, bounds and      *)
(* continuity.                                                               *)
(* ------------------------------------------------------------------------- *)

let horocycle_coefficient = new_definition
 `!f m y. horocycle_coefficient (f:complex->complex) (m:int) (y:real) =
        integral (interval[vec 0,vec 1])
          (\x. f(Cx(drop x) + ii * Cx y) *
               cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                       Cx(drop x))))`;;

let CONTINUOUS_ON_HOROCYCLE = prove
 (`!f:complex->complex y s.
        f continuous_on upper_halfplane /\ &0 < y
        ==> (\x. f(Cx(drop x) + ii * Cx y)) continuous_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^1. (f:complex->complex)(Cx(drop x) + ii * Cx y)) =
    f o (\x. Cx(drop x) + ii * Cx y)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_CX_DROP; CONTINUOUS_ON_ID;
           CONTINUOUS_ON_CONST] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UPPER_HALFPLANE; IM_ADD;
                  IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID]);;

let CONTINUOUS_ON_VERTICAL_LINE = prove
 (`!f:complex->complex x s.
        f continuous_on upper_halfplane /\ (!t. t IN s ==> &0 < drop t)
        ==> (\t. f(Cx x + ii * Cx(drop t))) continuous_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. (f:complex->complex)(Cx x + ii * Cx(drop t))) =
    f o (\t. Cx x + ii * Cx(drop t))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_COMPLEX_LMUL;
           CONTINUOUS_ON_CX_DROP; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_UPPER_HALFPLANE; IM_ADD;
               IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID]);;

let HOROCYCLE_PERIODIC = prove
 (`!f:complex->complex y.
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < y
        ==> !x. f(Cx(drop(x + vec 1)) + ii * Cx y) =
                f(Cx(drop x) + ii * Cx y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DROP_ADD; DROP_VEC; CX_ADD] THEN
  ONCE_REWRITE_TAC[COMPLEX_RING `(a + b) + c:complex = (a + c) + b`] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
                  REAL_ADD_LID]);;

let BOUNDED_ON_HOROCYCLE_STRIP = prove
 (`!f:complex->real^N a b.
        f continuous_on upper_halfplane /\ &0 < a
        ==> ?B. !x y. &0 <= x /\ x <= &1 /\ a <= y /\ y <= b
                      ==> norm(f(Cx x + ii * Cx y)) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->real^N`; `interval[complex(&0,a),complex(&1,b)]`]
   COMPACT_CONTINUOUS_IMAGE) THEN
  REWRITE_TAC[COMPACT_INTERVAL] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[SUBSET; IN_UPPER_HALFPLANE; IN_INTERVAL; DIMINDEX_2;
                    FORALL_2; GSYM RE_DEF; GSYM IM_DEF; RE; IM] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[bounded; FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN DISCH_TAC THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
                    GSYM IM_DEF; RE; IM; RE_ADD; IM_ADD; RE_CX; IM_CX;
                    RE_MUL_II; IM_MUL_II] THEN
    ASM_REAL_ARITH_TAC]);;

let HAS_INTEGRAL_HOROCYCLE_COEFFICIENT = prove
 (`!f m y.
        f continuous_on upper_halfplane /\ &0 < y
        ==> ((\x. f(Cx(drop x) + ii * Cx y) *
                  cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                          Cx(drop x))))
             has_integral horocycle_coefficient f m y)
            (interval[vec 0,vec 1])`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[horocycle_coefficient; GSYM HAS_INTEGRAL_INTEGRAL] THEN
  MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_HOROCYCLE; CONTINUOUS_ON_CEXP_2PI_II_INT]);;

let HOROCYCLE_COEFFICIENT_EQ = prove
 (`!f g m y.
        (!x. &0 <= x /\ x <= &1
             ==> f(Cx x + ii * Cx y) = g(Cx x + ii * Cx y))
        ==> horocycle_coefficient f m y = horocycle_coefficient g m y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[horocycle_coefficient] THEN
  MATCH_MP_TAC INTEGRAL_EQ THEN
  REWRITE_TAC[IN_INTERVAL_1; DROP_VEC] THEN ASM_SIMP_TAC[]);;

let HOROCYCLE_COEFFICIENT_ADD = prove
 (`!f g m y.
        f continuous_on upper_halfplane /\ g continuous_on upper_halfplane /\
        &0 < y
        ==> horocycle_coefficient (\z. f z + g z) m y =
            horocycle_coefficient f m y + horocycle_coefficient g m y`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [horocycle_coefficient] THEN
  REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_INTEGRAL_ADD THEN
  ASM_SIMP_TAC[HAS_INTEGRAL_HOROCYCLE_COEFFICIENT]);;

let HOROCYCLE_COEFFICIENT_SUB = prove
 (`!f g m y.
        f continuous_on upper_halfplane /\ g continuous_on upper_halfplane /\
        &0 < y
        ==> horocycle_coefficient (\z. f z - g z) m y =
            horocycle_coefficient f m y - horocycle_coefficient g m y`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [horocycle_coefficient] THEN
  REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_INTEGRAL_SUB THEN
  ASM_SIMP_TAC[HAS_INTEGRAL_HOROCYCLE_COEFFICIENT]);;

let HOROCYCLE_COEFFICIENT_NEG = prove
 (`!f m y.
        f continuous_on upper_halfplane /\ &0 < y
        ==> horocycle_coefficient (\z. --(f z)) m y =
            --(horocycle_coefficient f m y)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [horocycle_coefficient] THEN
  REWRITE_TAC[COMPLEX_MUL_LNEG] THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_INTEGRAL_NEG THEN
  ASM_SIMP_TAC[HAS_INTEGRAL_HOROCYCLE_COEFFICIENT]);;

let HOROCYCLE_COEFFICIENT_LMUL = prove
 (`!f c m y.
        f continuous_on upper_halfplane /\ &0 < y
        ==> horocycle_coefficient (\z. c * f z) m y =
            c * horocycle_coefficient f m y`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [horocycle_coefficient] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
  ASM_SIMP_TAC[HAS_INTEGRAL_HOROCYCLE_COEFFICIENT]);;

let HOROCYCLE_COEFFICIENT_IM_LMUL = prove
 (`!f (h:real->complex) m y.
        f continuous_on upper_halfplane /\ &0 < y
        ==> horocycle_coefficient (\z. h(Im z) * f z) m y =
            h y * horocycle_coefficient f m y`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `horocycle_coefficient (\z. (h:real->complex) y * f z) m y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOROCYCLE_COEFFICIENT_EQ THEN
    REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID];
    MATCH_MP_TAC HOROCYCLE_COEFFICIENT_LMUL THEN ASM_REWRITE_TAC[]]);;

let HOROCYCLE_COEFFICIENT_VSUM = prove
 (`!f:A->complex->complex s m y.
        FINITE s /\ (!i. i IN s ==> (f i) continuous_on upper_halfplane) /\
        &0 < y
        ==> horocycle_coefficient (\z. vsum s (\i. f i z)) m y =
            vsum s (\i. horocycle_coefficient (f i) m y)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [horocycle_coefficient] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_INTEGRAL_VSUM THEN
  ASM_SIMP_TAC[HAS_INTEGRAL_HOROCYCLE_COEFFICIENT]);;

let HOROCYCLE_COEFFICIENT_CONST = prove
 (`!c m y. horocycle_coefficient (\z. c) m y =
           if m = &0 then c else Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[horocycle_coefficient] THEN
  MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MP_TAC(SPEC `--m:int` HAS_INTEGRAL_CEXP_UNIT_PERIOD) THEN
  REWRITE_TAC[int_neg_th; CX_NEG; INT_NEG_EQ_0; COMPLEX_MUL_LNEG;
              COMPLEX_MUL_RNEG] THEN
  DISCH_THEN(MP_TAC o SPEC `c:complex` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]);;

let HOROCYCLE_COEFFICIENT_BOUND = prove
 (`!f m y B.
        f continuous_on upper_halfplane /\ &0 < y /\
        (!x. &0 <= x /\ x <= &1 ==> norm(f(Cx x + ii * Cx y)) <= B)
        ==> norm(horocycle_coefficient f m y) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x. (f:complex->complex)(Cx(drop x) + ii * Cx y) *
         cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x)))`;
    `vec 0:real^1`; `vec 1:real^1`; `horocycle_coefficient f m y`;
    `B:real`] HAS_INTEGRAL_BOUND) THEN
  ASM_SIMP_TAC[HAS_INTEGRAL_HOROCYCLE_COEFFICIENT; CONTENT_UNIT_1;
               REAL_MUL_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP_2PI_II_INT; REAL_MUL_RID] THEN
  ASM_SIMP_TAC[IN_INTERVAL_1; DROP_VEC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN
  REWRITE_TAC[REAL_LE_REFL; REAL_POS] THEN CONV_TAC NORM_ARITH);;

let CONTINUOUS_ON_HOROCYCLE_COEFFICIENT = prove
 (`!f m. f continuous_on upper_halfplane
         ==> (\y. horocycle_coefficient f m (drop y)) continuous_on
             {y | &0 < drop y}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open {y:real^1 | &0 < drop y}` ASSUME_TAC THENL
   [REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; IN_ELIM_THM] THEN
  X_GEN_TAC `y0:real^1` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\y. horocycle_coefficient f m (drop y)) continuous_on
    interval(lift(drop y0 / &2),lift(&2 * drop y0))`
  MP_TAC THENL
   [ALL_TAC;
    SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_INTERVAL] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
    ASM_REAL_ARITH_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `drop y0 / &2`; `&2 * drop y0`]
    BOUNDED_ON_HOROCYCLE_STRIP) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  REWRITE_TAC[horocycle_coefficient] THEN
  MATCH_MP_TAC CONTINUOUS_ON_INTEGRAL_PARAMETER THEN
  EXISTS_TAC `\x:real^1. lift B` THEN
  REWRITE_TAC[INTEGRABLE_CONST; IN_INTERVAL_1; LIFT_DROP; DROP_VEC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:real^1` THEN STRIP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_VERTICAL_LINE THEN
    ASM_REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `t:real^1` THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_INTEGRAL_INTEGRABLE THEN
    EXISTS_TAC `horocycle_coefficient f m (drop t)` THEN
    MATCH_MP_TAC HAS_INTEGRAL_HOROCYCLE_COEFFICIENT THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`t:real^1`; `x:real^1`] THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP_2PI_II_INT; REAL_MUL_RID] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Bessel's inequality on a horocycle.                                       *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_BESSEL = prove
 (`!f y s.
        f continuous_on upper_halfplane /\ &0 < y /\ FINITE s
        ==> sum s (\m. norm(horocycle_coefficient f m y) pow 2)
            <= real_integral (real_interval[&0,&1])
                             (\x. norm(f(Cx x + ii * Cx y)) pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. (f:complex->complex)(Cx(drop x) + ii * Cx y)`;
                 `s:int->bool`] BESSEL_INEQUALITY_UNIT_PERIOD) THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_HOROCYCLE; LIFT_DROP; horocycle_coefficient]);;

let HOROCYCLE_COEFFICIENT_BESSEL_BOUND = prove
 (`!f y s B.
        f continuous_on upper_halfplane /\ &0 < y /\ FINITE s /\
        (!x. &0 <= x /\ x <= &1 ==> norm(f(Cx x + ii * Cx y)) <= B)
        ==> sum s (\m. norm(horocycle_coefficient f m y) pow 2) <= B pow 2`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `real_integral (real_interval[&0,&1])
      (\x. norm((f:complex->complex)(Cx x + ii * Cx y)) pow 2)` THEN
  ASM_SIMP_TAC[HOROCYCLE_COEFFICIENT_BESSEL] THEN
  MP_TAC(INST [`(B:real) pow 2`,`B:real`] (ISPECL
   [`\x. norm((f:complex->complex)(Cx x + ii * Cx y)) pow 2`; `&0`; `&1`;
    `real_integral (real_interval[&0,&1])
                   (\x. norm((f:complex->complex)(Cx x + ii * Cx y)) pow 2)`]
   HAS_REAL_INTEGRAL_UBOUND)) THEN
  REWRITE_TAC[REAL_POS; REAL_SUB_RZERO; REAL_MUL_RID; IN_REAL_INTERVAL] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MP_TAC(ISPECL [`\x. (f:complex->complex)(Cx(drop x) + ii * Cx y)`;
                   `&0`; `&1`] REAL_INTEGRABLE_NORM_POW_2) THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_HOROCYCLE; LIFT_DROP];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_SIMP_TAC[NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness and expansion.                                                 *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_SYMMETRIC_SUMS = prove
 (`!f y x l.
        f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < y /\
        ((\m. horocycle_coefficient f m y *
              cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx x))
         symmetric_sums l) (:int)
        ==> f(Cx x + ii * Cx y) = l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. (f:complex->complex)(Cx(drop x) + ii * Cx y)`;
                 `l:complex`; `lift x`]
    FOURIER_SERIES_SYMMETRIC_SUMS_UNIT_PERIOD) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_HOROCYCLE; HOROCYCLE_PERIODIC] THEN
  ASM_REWRITE_TAC[GSYM horocycle_coefficient]);;

let HOROCYCLE_COEFFICIENT_FAMILY_SUMS = prove
 (`!f y x.
        f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < y /\
        family_summable (:int) (\m. horocycle_coefficient f m y)
        ==> ((\m. horocycle_coefficient f m y *
                  cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx x))
             family_sums f(Cx x + ii * Cx y)) (:int)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. (f:complex->complex)(Cx(drop x) + ii * Cx y)`;
                 `lift x`]
    FOURIER_SERIES_FAMILY_SUMS_UNIT_PERIOD) THEN
  REWRITE_TAC[LIFT_DROP; GSYM horocycle_coefficient] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_HOROCYCLE; HOROCYCLE_PERIODIC]);;

let HOROCYCLE_COEFFICIENT_EQ_0 = prove
 (`!f y. f continuous_on upper_halfplane /\
         (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < y /\
         (!m. horocycle_coefficient f m y = Cx(&0))
         ==> !x. f(Cx x + ii * Cx y) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `\x. (f:complex->complex)(Cx(drop x) + ii * Cx y)`
    FOURIER_SERIES_UNIQUE_UNIT_PERIOD) THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_HOROCYCLE; HOROCYCLE_PERIODIC] THEN
  ASM_REWRITE_TAC[GSYM horocycle_coefficient] THEN
  DISCH_THEN(MP_TAC o SPEC `lift x`) THEN REWRITE_TAC[LIFT_DROP]);;

let HOROCYCLE_COEFFICIENT_CONSTANT = prove
 (`!f y. f continuous_on upper_halfplane /\
         (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < y /\
         (!m. ~(m = &0) ==> horocycle_coefficient f m y = Cx(&0))
         ==> !x. f(Cx x + ii * Cx y) = horocycle_coefficient f (&0) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. (f:complex->complex) z - horocycle_coefficient f (&0) y`;
    `y:real`] HOROCYCLE_COEFFICIENT_EQ_0) THEN
  REWRITE_TAC[COMPLEX_SUB_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUB THEN
    ASM_REWRITE_TAC[CONTINUOUS_ON_CONST];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `m:int` THEN
    MP_TAC(ISPECL
     [`f:complex->complex`; `\z:complex. horocycle_coefficient f (&0) y`;
      `m:int`; `y:real`] HOROCYCLE_COEFFICIENT_SUB) THEN
    ASM_REWRITE_TAC[CONTINUOUS_ON_CONST] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[HOROCYCLE_COEFFICIENT_CONST] THEN COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_SUB_REFL];
      REWRITE_TAC[COMPLEX_SUB_RZERO] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of the partial derivatives and of the Laplacian.         *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_FRECHET_DERIVATIVE_CX = prove
 (`!f m y.
        continuously_differentiable 1 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < y
        ==> horocycle_coefficient
              (\z. frechet_derivative f (at z) (Cx(&1))) m y =
            Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
            horocycle_coefficient f m y`,
  REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_1] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SPEC `Cx(&1)`))
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(f:complex->complex) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_IMP_CONTINUOUS_AT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x. (f:complex->complex)(Cx(drop x) + ii * Cx y) *
         cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x)))`;
    `\x. --(Cx(&2) * Cx pi * ii * Cx(real_of_int m)) *
         (f:complex->complex)(Cx(drop x) + ii * Cx y) *
         cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x))) +
         frechet_derivative f (at (Cx(drop x) + ii * Cx y)) (Cx(&1)) *
         cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x)))`;
    `vec 0:real^1`; `vec 1:real^1`] FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[DROP_VEC; REAL_POS] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    MP_TAC(ISPECL
     [`( * ):complex->complex->complex`;
      `\x. (f:complex->complex)(Cx(drop x) + ii * Cx y)`;
      `\x. cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x)))`;
      `frechet_derivative (f:complex->complex)
                          (at (Cx(drop x) + ii * Cx y)) (Cx(&1))`;
      `--(Cx(&2) * Cx pi * ii * Cx(real_of_int m)) *
       cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x)))`;
      `x:real^1`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
    REWRITE_TAC[BILINEAR_COMPLEX_MUL;
                HAS_VECTOR_DERIVATIVE_CEXP_2PI_II_INT] THEN
    REWRITE_TAC[COMPLEX_RING `f * c * e:complex = c * f * e`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_FRECHET_DERIVATIVE_CX THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
                    REAL_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:complex->complex)(Cx(&1) + ii * Cx y) *
    cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(&1))) -
    f(Cx(&0) + ii * Cx y) *
    cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(&0))) = Cx(&0)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(f:complex->complex)(Cx(&1) + ii * Cx y) = f(Cx(&0) + ii * Cx y)`
    SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[COMPLEX_RING
       `Cx(&1) + z = (Cx(&0) + z) + Cx(&1)`] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
                      REAL_ADD_LID];
      REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0;
                  CEXP_NEG; CEXP_2PI_II_INT; COMPLEX_INV_1;
                  COMPLEX_SUB_REFL]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `m:int`; `y:real`]
    HAS_INTEGRAL_HOROCYCLE_COEFFICIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `--(Cx(&2) * Cx pi * ii * Cx(real_of_int m))` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  MP_TAC(ISPECL
   [`\z. frechet_derivative (f:complex->complex) (at z) (Cx(&1))`;
    `m:int`; `y:real`] HAS_INTEGRAL_HOROCYCLE_COEFFICIENT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_IMP] THEN ONCE_REWRITE_TAC[CONJ_SYM] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_ADD) THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> DISCH_THEN(fun th' ->
    MP_TAC(MATCH_MP HAS_INTEGRAL_UNIQUE (CONJ th' th)))) THEN
  CONV_TAC COMPLEX_RING);;

let HAS_VECTOR_DERIVATIVE_HOROCYCLE_COEFFICIENT = prove
 (`!f m y.
        continuously_differentiable 1 upper_halfplane f /\ &0 < y
        ==> ((\t. horocycle_coefficient f m (drop t)) has_vector_derivative
             horocycle_coefficient (\z. frechet_derivative f (at z) ii) m y)
            (at (lift y))`,
  REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_1] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SPEC `ii`)) ASSUME_TAC) THEN
  SUBGOAL_THEN `(f:complex->complex) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_IMP_CONTINUOUS_AT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. frechet_derivative (f:complex->complex) (at z) ii`;
    `y / &2`; `&2 * y`] BOUNDED_ON_HOROCYCLE_STRIP) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  MP_TAC(ISPECL
   [`\t x. (f:complex->complex)(Cx(drop x) + ii * Cx(drop t)) *
           cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x)))`;
    `\t x. frechet_derivative (f:complex->complex)
                              (at (Cx(drop x) + ii * Cx(drop t))) ii *
           cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x)))`;
    `interval(lift(y / &2),lift(&2 * y))`;
    `interval[vec 0:real^1,vec 1]`;
    `\x:real^1. lift B`; `lift y`] HAS_VECTOR_DERIVATIVE_INTEGRAL) THEN
  REWRITE_TAC[OPEN_INTERVAL; IN_INTERVAL_1; LIFT_DROP; INTEGRABLE_CONST;
              DROP_VEC; horocycle_coefficient] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:real^1`; `x:real^1`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`( * ):complex->complex->complex`;
      `\t. (f:complex->complex)(Cx(drop x) + ii * Cx(drop t))`;
      `\t:real^1. cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                          Cx(drop x)))`;
      `frechet_derivative (f:complex->complex)
                          (at (Cx(drop x) + ii * Cx(drop t))) ii`;
      `Cx(&0)`; `t:real^1`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
    REWRITE_TAC[BILINEAR_COMPLEX_MUL; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID;
                GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_FRECHET_DERIVATIVE_II THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
                REAL_ADD_LID] THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `t:real^1` THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_INTEGRAL_INTEGRABLE THEN
    EXISTS_TAC `horocycle_coefficient f m (drop t)` THEN
    MATCH_MP_TAC HAS_INTEGRAL_HOROCYCLE_COEFFICIENT THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`t:real^1`; `x:real^1`] THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP_2PI_II_INT; REAL_MUL_RID] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let HOROCYCLE_COEFFICIENT_HYPERBOLIC_LAPLACIAN = prove
 (`!k f m y.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < y
        ==> horocycle_coefficient (hyperbolic_laplacian k f) m y =
            --Cx(y pow 2) *
            horocycle_coefficient
              (\z. frechet_derivative
                     (\w. frechet_derivative f (at w) ii) (at z) ii) m y +
            Cx(&4 * pi pow 2 * real_of_int m pow 2 * y pow 2 -
               &2 * pi * k * real_of_int m * y) *
            horocycle_coefficient f m y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `continuously_differentiable 1 upper_halfplane (f:complex->complex) /\
    continuously_differentiable 1 upper_halfplane
      (\w. frechet_derivative (f:complex->complex) (at w) (Cx(&1)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MONO THEN EXISTS_TAC `2` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_FRECHET_DERIVATIVE THEN
      ASM_REWRITE_TAC[GSYM TWO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> frechet_derivative (f:complex->complex) (at (z + Cx(&1)))
                               (Cx(&1)) =
            frechet_derivative f (at z) (Cx(&1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN AP_THM_TAC THEN
    MATCH_MP_TAC FRECHET_DERIVATIVE_PERIODIC THEN
    EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT THEN
    MAP_EVERY EXISTS_TAC [`1`; `upper_halfplane`] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONTINUOUSLY_DIFFERENTIABLE_2]) THEN
  SUBGOAL_THEN
   `(f:complex->complex) continuous_on upper_halfplane /\
    (!h. (\z. frechet_derivative f (at z) h) continuous_on upper_halfplane)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN TRY GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_IMP_CONTINUOUS_AT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`hyperbolic_laplacian k f`;
    `\z. --Cx(y pow 2) *
         (frechet_derivative
            (\w. frechet_derivative (f:complex->complex) (at w) (Cx(&1)))
            (at z) (Cx(&1)) +
          frechet_derivative
            (\w. frechet_derivative f (at w) ii) (at z) ii) +
         ii * Cx(k * y) * frechet_derivative f (at z) (Cx(&1))`;
    `m:int`; `y:real`] HOROCYCLE_COEFFICIENT_EQ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[hyperbolic_laplacian; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
                REAL_ADD_LID];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[HOROCYCLE_COEFFICIENT_ADD; HOROCYCLE_COEFFICIENT_LMUL;
               CONTINUOUS_ON_ADD; CONTINUOUS_ON_COMPLEX_LMUL] THEN
  MP_TAC(ISPECL
   [`\w. frechet_derivative (f:complex->complex) (at w) (Cx(&1))`;
    `m:int`; `y:real`] HOROCYCLE_COEFFICIENT_FRECHET_DERIVATIVE_CX) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[HOROCYCLE_COEFFICIENT_FRECHET_DERIVATIVE_CX] THEN
  REWRITE_TAC[CX_SUB; CX_MUL; CX_POW] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Translations, reflection and conjugation.                                 *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_TRANSLATION = prove
 (`!f t m y.
        f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < y
        ==> horocycle_coefficient (\z. f(z + Cx t)) m y =
            cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx t) *
            horocycle_coefficient f m y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. (f:complex->complex)(Cx(drop x) + ii * Cx y)`;
                 `lift t`; `m:int`]
    FOURIER_COEFFICIENT_TRANSLATION_UNIT_PERIOD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_HOROCYCLE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HOROCYCLE_PERIODIC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[horocycle_coefficient; LIFT_DROP; DROP_ADD; CX_ADD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN ABS_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

let HOROCYCLE_COEFFICIENT_REFLECTION = prove
 (`!f m y.
        f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < y
        ==> horocycle_coefficient (\z. f(--cnj z)) m y =
            horocycle_coefficient f (--m) y`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [horocycle_coefficient] THEN
  MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MP_TAC(ISPECL
   [`\x. (f:complex->complex)(Cx(drop x) + ii * Cx y)`; `--m:int`;
    `horocycle_coefficient f (--m) y`; `--vec 1:real^1`]
   FOURIER_INTEGRAND_UNIT_PERIOD) THEN
  REWRITE_TAC[VECTOR_ADD_RINV] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HOROCYCLE_PERIODIC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HAS_INTEGRAL_HOROCYCLE_COEFFICIENT THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM HAS_INTEGRAL_REFLECT] THEN
  REWRITE_TAC[VECTOR_NEG_NEG; VECTOR_NEG_0] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ABS_TAC THEN BINOP_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CNJ_ADD; CNJ_CX; CNJ_MUL; CNJ_II; DROP_NEG; CX_NEG;
              int_neg_th] THEN
  CONV_TAC COMPLEX_RING);;

let HOROCYCLE_COEFFICIENT_CNJ = prove
 (`!f m y.
        f continuous_on upper_halfplane /\ &0 < y
        ==> horocycle_coefficient (\z. cnj(f z)) m y =
            cnj(horocycle_coefficient f (--m) y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `--m:int`; `y:real`]
    HAS_INTEGRAL_HOROCYCLE_COEFFICIENT) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM HAS_INTEGRAL_CNJ_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[horocycle_coefficient] THEN AP_TERM_TAC THEN ABS_TAC THEN
  REWRITE_TAC[CNJ_MUL; CNJ_CEXP; CNJ_NEG; CNJ_CX; CNJ_II; int_neg_th;
              CX_NEG; COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG;
              COMPLEX_NEG_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The differential equation of the coefficients of an eigenfunction of the  *)
(* hyperbolic Laplacian,                                                     *)
(*   c_m'' = (4 pi^2 m^2 - 2 pi k m / y - lam / y^2) c_m,                    *)
(* as a system for c_m and the coefficient of f_y, from                      *)
(* HOROCYCLE_COEFFICIENT_HYPERBOLIC_LAPLACIAN and                            *)
(* HAS_VECTOR_DERIVATIVE_HOROCYCLE_COEFFICIENT. Before it two general lemmas *)
(* that go with second order equations for vector functions u of a real      *)
(* variable: the derivative of a dot product, and u . (q u) = Re q |u|^2.    *)
(* ------------------------------------------------------------------------- *)

let HAS_REAL_DERIVATIVE_DOT = prove
 (`!(u:real^1->real^N) w u' w' t.
        (u has_vector_derivative u') (at t) /\
        (w has_vector_derivative w') (at t)
        ==> ((\s. u(lift s) dot w(lift s)) has_real_derivative
             (u t dot w' + u' dot w t)) (atreal(drop t))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; o_DEF; LIFT_DROP] THEN
  MP_TAC(ISPECL
   [`\x y:real^N. lift(x dot y)`; `u:real^1->real^N`; `w:real^1->real^N`;
    `u':real^N`; `w':real^N`; `t:real^1`]
   HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
  ASM_REWRITE_TAC[BILINEAR_DOT; LIFT_ADD]);;

let COMPLEX_DOT_MUL_SELF = prove
 (`!q u:complex. u dot (q * u) = Re q * norm u pow 2 /\
                 (q * u) dot u = Re q * norm u pow 2`,
  REWRITE_TAC[NORM_POW_2; DOT_2; GSYM RE_DEF; GSYM IM_DEF; complex_mul;
              RE; IM] THEN
  REAL_ARITH_TAC);;

let HOROCYCLE_COEFFICIENT_DIFFERENTIAL_EQUATION = prove
 (`!n lam f m y.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian n f z = lam * f z) /\
        &0 < y
        ==> ((\t. horocycle_coefficient f m (drop t)) has_vector_derivative
             horocycle_coefficient (\z. frechet_derivative f (at z) ii) m y)
            (at (lift y)) /\
            ((\t. horocycle_coefficient
                    (\z. frechet_derivative f (at z) ii) m (drop t))
             has_vector_derivative
             (Cx(&4 * pi pow 2 * real_of_int m pow 2 -
                 &2 * pi * n * real_of_int m / y) -
              lam / Cx(y pow 2)) *
             horocycle_coefficient f m y) (at (lift y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `continuously_differentiable 1 upper_halfplane (f:complex->complex) /\
    continuously_differentiable 1 upper_halfplane
      (\z. frechet_derivative (f:complex->complex) (at z) ii)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MONO THEN EXISTS_TAC `2` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_FRECHET_DERIVATIVE THEN
      ASM_REWRITE_TAC[GSYM TWO]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HAS_VECTOR_DERIVATIVE_HOROCYCLE_COEFFICIENT] THEN
  MP_TAC(ISPECL
   [`\z. frechet_derivative (f:complex->complex) (at z) ii`;
    `m:int`; `y:real`] HAS_VECTOR_DERIVATIVE_HOROCYCLE_COEFFICIENT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`n:real`; `f:complex->complex`; `m:int`; `y:real`]
    HOROCYCLE_COEFFICIENT_HYPERBOLIC_LAPLACIAN) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `horocycle_coefficient (hyperbolic_laplacian n f) m y =
    lam * horocycle_coefficient f m y`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `horocycle_coefficient (\z. lam * (f:complex->complex) z) m y` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOROCYCLE_COEFFICIENT_EQ THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
                      REAL_ADD_LID];
      MATCH_MP_TAC HOROCYCLE_COEFFICIENT_LMUL THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON]];
    ALL_TAC] THEN
  REWRITE_TAC[CX_SUB; CX_MUL; CX_DIV; CX_POW] THEN
  SPEC_TAC(`horocycle_coefficient
     (\z. frechet_derivative
            (\w. frechet_derivative (f:complex->complex) (at w) ii)
            (at z) ii) m y`,`d:complex`) THEN
  SPEC_TAC(`horocycle_coefficient f m y`,`c:complex`) THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `~(Cx y = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;
