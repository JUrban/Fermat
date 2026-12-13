(* ========================================================================= *)
(* Decay of the Fourier coefficients on horocycles: an eigenfunction of the  *)
(* hyperbolic Laplacian of weight k on the upper half-plane that is square   *)
(* integrable near the cusp and has no constant term is bounded there        *)
(* ("Maass cusp forms are bounded"), and a function that is automorphic in   *)
(* absolute value for a subgroup of finite index of the modular group and    *)
(* is such an eigenfunction at every cusp is bounded on the half-plane.      *)
(*                                                                           *)
(* No new constants. The functions are f:complex->complex, c_m(y) is         *)
(* horocycle_coefficient f m y, the Fourier coefficient of f along the line  *)
(* Im z = y (Modular/horocycle_coefficients.ml), the weight k is real, the   *)
(* eigenvalue lam is complex, and the hypotheses on f are written            *)
(*                                                                           *)
(*   (E1) continuously_differentiable 2 upper_halfplane f                    *)
(*   (E2) !z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z                   *)
(*   (E3) !z. z IN upper_halfplane                                           *)
(*            ==> hyperbolic_laplacian k f z = lam * f z                     *)
(*   (E4) &0 < y0 and                                                        *)
(*        (\z. lift(norm(f z) pow 2 / Im z pow 2)) integrable_on             *)
(*        {z | &0 <= Re z /\ Re z <= &1 /\ y0 <= Im z}                       *)
(*        that is, |f|^2 is integrable for the hyperbolic area dx dy / y^2   *)
(*        over the strip 0 <= x <= 1, y >= y0 (the function is nonnegative,  *)
(*        so that integrable_on and absolutely_integrable_on say the same).  *)
(*                                                                           *)
(* Main results ((E1) to (E4) are assumed in the first two items):           *)
(*                                                                           *)
(*   HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_BOUNDED: if c_0(y) = 0 for y >= y0,  *)
(*     then for every y1 > y0 there is B with |f(z)| <= B for Im z >= y1.    *)
(*     HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_BOUNDED_GEN: with no hypothesis on *)
(*     c_0, |f(z) - c_0(Im z)| <= B for Im z >= y1.                          *)
(*   HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_CONSTANT_TERM: if lam = 1/4, then    *)
(*     c_0(y) = 0 for all y > 0. So for this eigenvalue f is bounded on      *)
(*     Im z >= y1 with no hypothesis on c_0                                  *)
(*     (HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_BOUNDED_QUARTER).                 *)
(*   HYPERBOLIC_LAPLACIAN_DILATION: under (E1) and for a > 0 the Laplacian   *)
(*     of weight k of z |-> f(a z) at z is that of f at a z.                 *)
(*     HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_DILATION: if f has the period      *)
(*     p > 0 in place of 1 and (E4) holds on the strip 0 <= x <= p, then     *)
(*     z |-> f(p z) satisfies (E1) to (E4), with y0 / p for y0.              *)
(*   HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_BOUNDED_PERIOD,                      *)
(*   HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_CONSTANT_TERM_PERIOD,                *)
(*   HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_BOUNDED_PERIOD_QUARTER: the same     *)
(*     three theorems for f of period p > 0 (p real) with the strip          *)
(*     0 <= x <= p, y >= y0; the constant term is that of z |-> f(p z),      *)
(*     horocycle_coefficient (\z. f(Cx p * z)) (&0) y, which is the mean of  *)
(*     f over a period on the line Im z = p y.                               *)
(*   HYPERBOLIC_LAPLACIAN_AUTOMORPHIC_EIGENFUNCTION_BOUNDED: let G be a      *)
(*     subgroup of finite index of the modular group and f:complex->real^N   *)
(*     with |f(g z)| = |f(z)| for g in G and z in the half-plane. Suppose    *)
(*     that for every g in the modular group there are p > 0 and psi with    *)
(*     |psi(z)| = |f(g z)| on the half-plane, such that psi satisfies (E1)   *)
(*     and (E3), has the period p, satisfies (E4) on the strip 0 <= x <= p,  *)
(*     y >= 1/2, and the constant term of z |-> psi(p z) vanishes at the     *)
(*     heights y with p y >= 1/2 (k and lam the same for all g). Then f is   *)
(*     bounded on the upper half-plane. For lam = 1/4 the hypothesis on the  *)
(*     constant terms is not needed                                          *)
(*     (HYPERBOLIC_LAPLACIAN_AUTOMORPHIC_EIGENFUNCTION_BOUNDED_QUARTER).     *)
(*     The eigen-equation of each psi is a hypothesis: the invariance of     *)
(*     the Laplacian under the action of weight k is not proved here.        *)
(*                                                                           *)
(* The steps, with Q_m(y) = 4 pi^2 m^2 - 2 pi k m / y - lam / y^2:           *)
(*                                                                           *)
(*   HOROCYCLE_COEFFICIENT_DIFFERENTIAL_EQUATION (of                         *)
(*     horocycle_coefficients.ml): c_m'' = Q_m c_m on y > 0, and             *)
(*     HAS_REAL_DERIVATIVE_HOROCYCLE_COEFFICIENT_NORM_POW_2: v = |c_m|^2     *)
(*     has v' = 2 c_m . c_m' and v'' = 2 |c_m'|^2 + 2 Re(Q_m) v (dot         *)
(*     products of complex numbers as vectors).                              *)
(*   HOROCYCLE_POTENTIAL_LOWER_BOUND: there is c > 0, depending on k and     *)
(*     Re lam, with Re Q_m(y) >= m^2 whenever |m| y >= c.                    *)
(*   HOROCYCLE_COEFFICIENT_SQUARE_INTEGRAL_BOUND: for f continuous with      *)
(*     (E4), a finite set s of integers and y0 <= a <= b, the sum over s of  *)
(*     the integrals of |c_m(y)|^2 / y^2 over [a,b] is at most the integral  *)
(*     of |f|^2 / y^2 over the strip.                                        *)
(*   HOROCYCLE_COEFFICIENT_DECREASING: if Re Q_m >= 0 on [a,oo), a >= y0,    *)
(*     then |c_m| is nonincreasing there.                                    *)
(*   HOROCYCLE_COEFFICIENT_SQUARE_SUM_BOUND: for y > y0 and a finite set s   *)
(*     of integers m with Re Q_m >= 0 on [y0,oo), the sum over s of          *)
(*     |c_m(y)|^2 is at most y^2 / (y - y0) times the integral over the      *)
(*     strip.                                                                *)
(*   HOROCYCLE_COEFFICIENT_DECAY: if 2 Re Q_m >= mu^2 on [a,oo), a >= y0,    *)
(*     mu > 0, then |c_m(y)|^2 <= |c_m(a)|^2 exp(-mu (y - a)) for y >= a.    *)
(*   HOROCYCLE_COEFFICIENT_BOUNDED: for y1 > 0 there is one bound for all    *)
(*     |c_m(y)| with m other than 0 and y >= y1.                             *)
(*   HOROCYCLE_COEFFICIENT_SUM_BOUND: for y1 > y0 there is B such that the   *)
(*     sum of |c_m(y)| over every finite set of integers m other than 0 is   *)
(*     at most B for all y >= y1.                                            *)
(*                                                                           *)
(* General lemmas, in the first sections:                                    *)
(*                                                                           *)
(*   - REAL_INTEGRAL_BOUND_IMP_LT_INV: if the integrals of g over [a,b],     *)
(*     a > 0, are bounded above for all b >= a, then for d > 0 and c >= a    *)
(*     there is x >= c with g x < d / x (the integral of 1 / x diverges).    *)
(*     REAL_CONVEX_ON_INTEGRAL_BOUND_DECREASING: a convex function f on      *)
(*     [a,oo), a > 0, for which the integrals of f x / x^2 over [a,b] are    *)
(*     bounded above, is nonincreasing.                                      *)
(*     REAL_SECOND_DERIVATIVE_EXPONENTIAL_DECAY: if f'' >= mu^2 f, mu > 0,   *)
(*     and f is bounded above on [a,oo), then f x <= f a exp(-mu (x - a)).   *)
(*     FAMILY_SUMMABLE_EXP_NEG_ABS_INT: the family exp(-d |m|), m an         *)
(*     integer, is summable for d > 0.                                       *)
(*   - FUBINI_HAS_INTEGRAL_INTERVAL, FUBINI_HAS_INTEGRAL_INTERVAL_ALT: for f *)
(*     absolutely integrable on an interval of real^(M,N)finite_sum the      *)
(*     inner integrals have the integral of f as their integral, in either   *)
(*     order; FUBINI_HAS_INTEGRAL_COMPLEX_INTERVAL: the same for an interval *)
(*     [a,b] of complex numbers, as the integral over Im a <= y <= Im b of   *)
(*     the integrals over Re a <= x <= Re b.                                 *)
(*   - HAS_VECTOR_DERIVATIVE_COMPLEX_MUL (the product rule for complex       *)
(*     functions of t:real^1), HAS_VECTOR_DERIVATIVE_ZERO_CONSTANT,          *)
(*     FRECHET_DERIVATIVE_COMPOSE_LINEAR and                                 *)
(*     FRECHET_DERIVATIVE_COMPLEX_DILATION (the derivative of f(g x) for a   *)
(*     linear g and of f(a z) for a real a).                                 *)
(*   - EULER_EQUATION_DOUBLE_ROOT_SOLUTIONS: if u'' = -u / (4 t^2) on t > 0  *)
(*     (as a system u' = v, v' = -u / (4 t^2), for u:real^1->complex), then  *)
(*     u(t) = sqrt t (a + b log t) for some complex a and b.                 *)
(*                                                                           *)
(* Method. Bessel's inequality on each horocycle and Fubini's theorem on     *)
(* the rectangles [0,1] x [a,b] bound the integrals of |c_m(y)|^2 / y^2.     *)
(* Where Re Q_m >= 0 the function v = |c_m|^2 is convex; if it increased     *)
(* somewhere it would grow at least linearly from there on, and the          *)
(* integral of v / y^2 would diverge like that of 1 / y: so v is             *)
(* nonincreasing. This holds for |m| y >= c: for the m with |m| y0 >= c on   *)
(* all of [y0,oo), which gives the bound for the sum of the v(y2),           *)
(* y2 = (y0 + y1) / 2, and for every m other than 0 on [c,oo), which         *)
(* together with the bound of f on a compact part of the strip gives one     *)
(* bound for all c_m. For |m| y0 >= c, moreover, v'' >= m^2 v on [y0,oo)     *)
(* and v is bounded, so v(y) <= v(y2) exp(-|m| (y - y2)): the function       *)
(* (v' + |m| v) exp(-|m| y) is nondecreasing and cannot become positive,     *)
(* since v' would then be at least 1 from some point on. Hence               *)
(* |c_m(y)| <= (v(y2) + exp(-|m| (y1 - y2))) / 2 for y >= y1, the sum of a   *)
(* term with bounded sums and a geometric one, and the Fourier series of f   *)
(* on the horocycle converges absolutely, with a sum bounded independently   *)
(* of y >= y1; it represents f by the expansion theorem of                   *)
(* horocycle_coefficients.ml. For lam = 1/4 the constant term solves         *)
(* Euler's equation with a double root. A function of period p is reduced    *)
(* to period 1 by a dilation, under which dx dy / y^2 is invariant. For      *)
(* the last theorem, every point of the half-plane is g z with g in the      *)
(* modular group and z in the standard fundamental domain, where             *)
(* Im z >= 3/4; |f(g z)| depends only on the coset G g, and there are        *)
(* finitely many cosets.                                                     *)
(* ========================================================================= *)

needs "Modular/horocycle_coefficients.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: real functions of one variable. If the integrals of g     *)
(* over [a,b] are bounded above for all b, then g is below d / x at points   *)
(* beyond any given one (the integral of 1 / x diverges); a convex function  *)
(* on [a,oo) whose integrals against dx / x^2 are bounded is nonincreasing;  *)
(* a function with f'' >= mu^2 f that is bounded above on [a,oo) decays      *)
(* like exp(-mu x); the two-sided geometric series.                          *)
(* ------------------------------------------------------------------------- *)

let REAL_INTEGRAL_BOUND_IMP_LT_INV = prove
 (`!g a c d B.
        &0 < a /\ a <= c /\ &0 < d /\
        (!b. a <= b
             ==> g real_integrable_on real_interval[a,b] /\
                 real_integral (real_interval[a,b]) g <= B)
        ==> ?x. c <= x /\ g x < d / x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "int")))) THEN
  REWRITE_TAC[MESON[REAL_NOT_LE]
   `(?x:real. c <= x /\ g x < d / x) <=>
    ~(!x. c <= x ==> d / x <= g x)`] THEN
  DISCH_THEN(LABEL_TAC "low") THEN
  ABBREV_TAC `J = real_integral (real_interval[a,c]) g` THEN
  ABBREV_TAC `K = (abs(B - J) + &1) / d` THEN
  SUBGOAL_THEN `&0 < K /\ d * K = abs(B - J) + &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `c <= c * exp K` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MP_TAC(SPEC `K:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "int" (MP_TAC o SPEC `c * exp K`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`g:real->real`; `a:real`; `c * exp K`; `c:real`]
    REAL_INTEGRAL_COMBINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\x. d / x) has_real_integral d * K) (real_interval[c,c * exp K])`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\x. d * log x`; `\x:real. d / x`; `c:real`; `c * exp K`]
     REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_EXP_POS_LT; LOG_EXP] THEN
    REWRITE_TAC[REAL_ARITH `(d:real) * (l + K) - d * l = d * K`] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    REAL_DIFF_TAC THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:real. d / x`; `g:real->real`; `real_interval[c,c * exp K]`;
    `(d:real) * K`;
    `real_integral (real_interval[c,c * exp K]) g`]
   HAS_REAL_INTEGRAL_LE) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL; NOT_IMP] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN
    MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
    MAP_EVERY EXISTS_TAC [`a:real`; `c * exp K`] THEN
    ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ASM_MESON_TAC[];
    ASM_REAL_ARITH_TAC]);;

let REAL_CONVEX_ON_INTEGRAL_BOUND_DECREASING = prove
 (`!f a B.
        &0 < a /\ f real_convex_on {x | a <= x} /\
        (!b. a <= b
             ==> (\x. f x / x pow 2) real_integrable_on real_interval[a,b] /\
                 real_integral (real_interval[a,b]) (\x. f x / x pow 2) <= B)
        ==> !x y. a <= x /\ x <= y ==> f y <= f x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "cvx") (LABEL_TAC "int"))) THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `x < y` ASSUME_TAC THENL
   [ASM_CASES_TAC `x:real = y` THENL
     [ASM_MESON_TAC[REAL_LT_REFL]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `s = ((f:real->real) y - f x) / (y - x)` THEN
  SUBGOAL_THEN `&0 < s /\ s * (y - x) = f y - f x` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `x < y` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. y <= t ==> f x + s * (t - x) <= f t`
   (LABEL_TAC "lin")
  THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    USE_THEN "cvx" (MP_TAC o SPECL [`x:real`; `t:real`; `y:real`] o
      GEN_REWRITE_RULE I [REAL_CONVEX_ON_LEFT_SECANT_MUL]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_REAL_SEGMENT] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `x < y ==> abs(y - x) = y - x`;
                 REAL_ARITH `x < y /\ y <= t ==> abs(t - x) = t - x`] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_ARITH
     `((s:real) * (y - x)) * (t - x) = (s * (t - x)) * (y - x)`] THEN
    ASM_SIMP_TAC[REAL_LE_RMUL_EQ; REAL_SUB_LT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `q = ((s:real) * x - f x) / s` THEN
  SUBGOAL_THEN `(s:real) * q = s * x - f x` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x. (f:real->real) x / x pow 2`; `a:real`; `y + abs(&2 * q)`;
    `s / &2`; `B:real`] REAL_INTEGRAL_BOUND_IMP_LT_INV) THEN
  ASM_REWRITE_TAC[REAL_HALF; NOT_IMP] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `t:real` THEN
  REWRITE_TAC[TAUT `~(p /\ q) <=> p ==> ~q`; REAL_NOT_LT] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(s / &2) / t = (s / &2 * t) / t pow 2` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_POW_LT] THEN
  REMOVE_THEN "lin" (MP_TAC o SPEC `t:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s * &2 * q <= s * t` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[REAL_ARITH `s * &2 * q = &2 * s * q`] THEN
    REAL_ARITH_TAC]);;

let REAL_SECOND_DERIVATIVE_EXPONENTIAL_DECAY = prove
 (`!f f' f'' a mu B.
        &0 < mu /\
        (!x. a <= x ==> (f has_real_derivative f' x) (atreal x)) /\
        (!x. a <= x ==> (f' has_real_derivative f'' x) (atreal x)) /\
        (!x. a <= x ==> mu pow 2 * f x <= f'' x) /\
        (!x. a <= x ==> f x <= B)
        ==> !x. a <= x ==> f x <= f a * exp(--(mu * (x - a)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "d1")
   (CONJUNCTS_THEN2 (LABEL_TAC "d2") (CONJUNCTS_THEN2 (LABEL_TAC "ineq")
     (LABEL_TAC "bd"))))) THEN
  SUBGOAL_THEN `!c:real. is_realinterval {x | c <= x}` ASSUME_TAC THENL
   [REWRITE_TAC[is_realinterval; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. ((\x. exp(--(mu * x))) has_real_derivative
          --mu * exp(--(mu * z))) (atreal z)) /\
    (!z. ((\x. exp(mu * x)) has_real_derivative
          mu * exp(mu * z)) (atreal z))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN REAL_DIFF_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. a <= x /\ x <= y
          ==> (f' x + mu * f x) * exp(--(mu * x)) <=
              (f' y + mu * f y) * exp(--(mu * y))`
   (LABEL_TAC "mono")
  THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\x. ((f':real->real) x + mu * f x) * exp(--(mu * x))`;
      `\x. ((f'':real->real) x - mu pow 2 * f x) * exp(--(mu * x))`;
      `{x:real | a <= x}`; `x:real`; `y:real`]
     HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `z:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MP_TAC(ISPECL
       [`\x. (f':real->real) x + mu * f x`;
        `(f'':real->real) z + mu * f' z`;
        `\x. exp(--(mu * x))`; `--mu * exp(--(mu * z))`; `z:real`]
       HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN
        ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_LMUL_ATREAL];
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        CONV_TAC REAL_RING];
      X_GEN_TAC `z:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      REWRITE_TAC[REAL_SUB_LE] THEN ASM_SIMP_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. a <= x ==> f' x + mu * f x <= &0` (LABEL_TAC "neg")
  THENL
   [X_GEN_TAC `b:real` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    ABBREV_TAC `c0 = ((f':real->real) b + mu * f b) * exp(--(mu * b))` THEN
    SUBGOAL_THEN `&0 < c0` ASSUME_TAC THENL
     [EXPAND_TAC "c0" THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. b <= t ==> c0 * (&1 + mu * t) - mu * B <= (f':real->real) t`
     (LABEL_TAC "low")
    THENL
     [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      USE_THEN "mono" (MP_TAC o SPECL [`b:real`; `t:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `c0 * exp(mu * t) <= (f':real->real) t + mu * f t`
      MP_TAC THENL
       [SUBGOAL_THEN
         `(f':real->real) t + mu * f t =
          (((f':real->real) t + mu * f t) * exp(--(mu * t))) * exp(mu * t)`
        SUBST1_TAC THENL
         [REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
          REWRITE_TAC[REAL_ADD_LINV; REAL_EXP_0; REAL_MUL_RID];
          MATCH_MP_TAC REAL_LE_RMUL THEN
          ASM_REWRITE_TAC[REAL_EXP_POS_LE]];
        ALL_TAC] THEN
      SUBGOAL_THEN `c0 * (&1 + mu * t) <= c0 * exp(mu * t)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_LE_X];
        ALL_TAC] THEN
      SUBGOAL_THEN `mu * (f:real->real) t <= mu * B` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        USE_THEN "bd" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    ABBREV_TAC `t2 = max b (abs((mu * B + &1) / (c0 * mu)))` THEN
    SUBGOAL_THEN `!t. t2 <= t ==> &1 <= (f':real->real) t` (LABEL_TAC "one")
    THENL
     [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      USE_THEN "low" (MP_TAC o SPEC `t:real`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `mu * B + &1 <= (c0 * mu) * t` MP_TAC THENL
       [ALL_TAC; UNDISCH_TAC `&0 < c0` THEN REAL_ARITH_TAC] THEN
      SUBGOAL_THEN `&0 < c0 * mu` ASSUME_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\x. (f:real->real) x - x`; `\x. (f':real->real) x - &1`;
      `{x:real | t2 <= x}`; `t2:real`;
      `t2 + abs B + abs((f:real->real) t2) + &1`]
     HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; NOT_IMP] THEN
    SUBGOAL_THEN `a <= t2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `z:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN
      USE_THEN "d1" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `z:real` THEN DISCH_TAC THEN REWRITE_TAC[REAL_SUB_LE] THEN
      USE_THEN "one" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      USE_THEN "bd" (MP_TAC o SPEC
       `t2 + abs B + abs((f:real->real) t2) + &1`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\x. --((f:real->real) x * exp(mu * x))`;
    `\x. --(((f':real->real) x + mu * f x) * exp(mu * x))`;
    `{x:real | a <= x}`; `a:real`; `x:real`]
   HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; REAL_LE_REFL] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `z:real` THEN DISCH_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN
      MP_TAC(ISPECL
       [`f:real->real`; `(f':real->real) z`;
        `\x. exp(mu * x)`; `mu * exp(mu * z)`; `z:real`]
       HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC REAL_RING;
      REWRITE_TAC[REAL_ARITH `&0 <= --(x * y) <=> &0 <= --x * y`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      REWRITE_TAC[REAL_NEG_GE0] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_LE_NEG2] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:real->real) x =
    (f x * exp(mu * x)) * exp(--(mu * x)) /\
    f a * exp(--(mu * (x - a))) =
    (f a * exp(mu * a)) * exp(--(mu * x))`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
    REWRITE_TAC[REAL_ADD_RINV; REAL_EXP_0; REAL_MUL_RID] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]]);;

let FAMILY_SUMMABLE_EXP_NEG_ABS_INT = prove
 (`!d. &0 < d
       ==> family_summable (:int)
             (\m. lift(exp(--(d * abs(real_of_int m)))))`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[ISPECL
   [`\m:int. lift(exp(--(d * abs(real_of_int m))))`; `0`; `0`]
   FAMILY_SUMMABLE_INT] THEN
  REWRITE_TAC[NORM_LIFT; REAL_ABS_EXP; int_neg_th; int_of_num_th;
              REAL_ABS_NEG; REAL_ABS_NUM] THEN
  REWRITE_TAC[REAL_ARITH `--(d * &k) = &k * --d`; REAL_EXP_N] THEN
  MP_TAC(ISPECL [`exp(--d)`; `from 0`] REAL_SUMMABLE_GP) THEN
  REWRITE_TAC[REAL_ABS_EXP; REAL_SUMMABLE; o_DEF] THEN
  ANTS_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC;
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: Fubini's theorem on a compact interval in the form        *)
(* "has_integral" (the inner integrals are integrable and their integral is  *)
(* the double integral), and its form for an interval of complex numbers.    *)
(* ------------------------------------------------------------------------- *)

let FUBINI_HAS_INTEGRAL_INTERVAL = prove
 (`!f:real^(M,N)finite_sum->real^P a b c d.
        f absolutely_integrable_on interval[pastecart a c,pastecart b d]
        ==> ((\x. integral (interval[c,d]) (\y. f(pastecart x y)))
             has_integral
             integral (interval[pastecart a c,pastecart b d]) f)
            (interval[a,b])`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FUBINI_ABSOLUTELY_INTEGRABLE) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[INTEGRAL_RESTRICT_UNIV] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM HAS_INTEGRAL_RESTRICT_UNIV] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^M` THEN
  REWRITE_TAC[PASTECART_IN_PCROSS; GSYM PCROSS_INTERVAL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[INTEGRAL_0] THEN
  REWRITE_TAC[INTEGRAL_RESTRICT_UNIV]);;

let FUBINI_HAS_INTEGRAL_INTERVAL_ALT = prove
 (`!f:real^(M,N)finite_sum->real^P a b c d.
        f absolutely_integrable_on interval[pastecart a c,pastecart b d]
        ==> ((\y. integral (interval[a,b]) (\x. f(pastecart x y)))
             has_integral
             integral (interval[pastecart a c,pastecart b d]) f)
            (interval[c,d])`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[GSYM ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FUBINI_ABSOLUTELY_INTEGRABLE_ALT) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[INTEGRAL_RESTRICT_UNIV] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM HAS_INTEGRAL_RESTRICT_UNIV] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^N` THEN
  REWRITE_TAC[PASTECART_IN_PCROSS; GSYM PCROSS_INTERVAL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[INTEGRAL_0] THEN
  REWRITE_TAC[INTEGRAL_RESTRICT_UNIV]);;

let FUBINI_HAS_INTEGRAL_COMPLEX_INTERVAL = prove
 (`!f:complex->real^N a b.
        f absolutely_integrable_on interval[a,b]
        ==> ((\y. integral (interval[lift(Re a),lift(Re b)])
                           (\x. f(complex(drop x,drop y))))
             has_integral integral (interval[a,b]) f)
            (interval[lift(Im a),lift(Im b)])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y:real^1. (lambda i. (pastecart x y)$i):complex =
                 complex(drop x,drop y)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; complex;
             VECTOR_2] THEN
    SIMP_TAC[pastecart; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_1; ARITH;
             drop];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `interval[a:complex,b] =
    IMAGE (\x:real^(1,1)finite_sum. (lambda i. x$i):complex)
          (interval[pastecart (lift(Re a)) (lift(Im a)),
                    pastecart (lift(Re b)) (lift(Im b))])`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:num->num`;
      `pastecart (lift(Re a)) (lift(Im a)):real^(1,1)finite_sum`;
      `pastecart (lift(Re b)) (lift(Im b)):real^(1,1)finite_sum`]
     (INST_TYPE [`:(1,1)finite_sum`,`:M`; `:2`,`:N`]
        IMAGE_TWIZZLE_INTERVAL)) THEN
    REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2; ARITH;
                PERMUTES_I; I_THM] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[LIFT_DROP; COMPLEX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->real^N`;
    `interval[pastecart (lift(Re a)) (lift(Im a)),
              pastecart (lift(Re b)) (lift(Im b))]
     :real^(1,1)finite_sum->bool`;
    `I:num->num`] ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
  MP_TAC(ISPECL
   [`f:complex->real^N`;
    `interval[pastecart (lift(Re a)) (lift(Im a)),
              pastecart (lift(Re b)) (lift(Im b))]
     :real^(1,1)finite_sum->bool`;
    `I:num->num`] INTEGRAL_TWIZZLE_EQ) THEN
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2; ARITH;
              PERMUTES_I; I_THM] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FUBINI_HAS_INTEGRAL_INTERVAL_ALT) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: derivatives. The product rule for complex functions of    *)
(* a real variable, functions with derivative zero, the Frechet derivative   *)
(* of f(g x) for a linear g and of f(a z) for a real a.                      *)
(* ------------------------------------------------------------------------- *)

let HAS_VECTOR_DERIVATIVE_COMPLEX_MUL = prove
 (`!f g f' g' x:real^1.
        (f has_vector_derivative f') (at x) /\
        (g has_vector_derivative g') (at x)
        ==> ((\t. f t * g t) has_vector_derivative (f x * g' + f' * g x))
            (at x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`( * ):complex->complex->complex`; `f:real^1->complex`;
    `g:real^1->complex`;
    `f':complex`; `g':complex`; `x:real^1`]
   HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
  ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL]);;

let HAS_VECTOR_DERIVATIVE_ZERO_CONSTANT = prove
 (`!(f:real^1->real^N) s.
        convex s /\
        (!x. x IN s ==> (f has_vector_derivative vec 0) (at x within s))
        ==> ?c. !x. x IN s ==> f x = c`,
  REWRITE_TAC[has_vector_derivative; VECTOR_MUL_RZERO;
              HAS_DERIVATIVE_ZERO_CONSTANT]);;

let FRECHET_DERIVATIVE_COMPOSE_LINEAR = prove
 (`!(f:real^N->real^P) (g:real^M->real^N) x.
        linear g /\ f differentiable (at (g x))
        ==> frechet_derivative (\x. f(g x)) (at x) =
            \h. frechet_derivative f (at (g x)) (g h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN
  MP_TAC(ISPECL
   [`g:real^M->real^N`; `f:real^N->real^P`; `g:real^M->real^N`;
    `frechet_derivative (f:real^N->real^P) (at ((g:real^M->real^N) x))`;
    `x:real^M`] DIFF_CHAIN_AT) THEN
  ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS; HAS_DERIVATIVE_LINEAR] THEN
  REWRITE_TAC[o_DEF]);;

let FRECHET_DERIVATIVE_COMPLEX_DILATION = prove
 (`!(f:complex->real^N) a z.
        f differentiable (at (Cx a * z))
        ==> frechet_derivative (\w. f(Cx a * w)) (at z) =
            \h. a % frechet_derivative f (at (Cx a * z)) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->real^N`; `\w. Cx a * w`; `z:complex`]
   FRECHET_DERIVATIVE_COMPOSE_LINEAR) THEN
  ASM_REWRITE_TAC[LINEAR_COMPLEX_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `h:complex` THEN
  REWRITE_TAC[GSYM COMPLEX_CMUL] THEN MATCH_MP_TAC LINEAR_CMUL THEN
  REWRITE_TAC[COMPLEX_CMUL] THEN ASM_SIMP_TAC[LINEAR_FRECHET_DERIVATIVE]);;

(* ------------------------------------------------------------------------- *)
(* General lemma: the solutions of Euler's equation u'' = -u / (4 t^2) on    *)
(* t > 0 (the case of a double root) are sqrt t (a + b log t). Reduction of  *)
(* order: (t u' - u / 2) / sqrt t is constant, b say, and then               *)
(* u / sqrt t - b log t is constant.                                         *)
(* ------------------------------------------------------------------------- *)

let EULER_EQUATION_DOUBLE_ROOT_SOLUTIONS = prove
 (`!(u:real^1->complex) u'.
        (!t. &0 < drop t
             ==> (u has_vector_derivative u' t) (at t) /\
                 (u' has_vector_derivative --(u t / Cx(&4 * drop t pow 2)))
                 (at t))
        ==> ?a b. !t. &0 < drop t
                      ==> u t = Cx(sqrt(drop t)) *
                                (a + b * Cx(log(drop t)))`,
  let lemma = prove
   (`!t. &0 < drop t
         ==> ((\t. Cx(drop t)) has_vector_derivative Cx(&1)) (at t) /\
             ((\t. inv(csqrt(Cx(drop t)))) has_vector_derivative
              --(inv(csqrt(Cx(drop t))) / (Cx(&2) * Cx(drop t)))) (at t) /\
             ((\t. clog(Cx(drop t))) has_vector_derivative
              inv(Cx(drop t))) (at t) /\
             ~(csqrt(Cx(drop t)) = Cx(&0)) /\ ~(Cx(drop t) = Cx(&0))`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(Cx(drop t) = Cx(&0))` ASSUME_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[CSQRT_EQ_0] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`\z:complex. z`; `Cx(&1)`; `t:real^1`]
       (GEN_ALL HAS_VECTOR_DERIVATIVE_REAL_COMPLEX)) THEN
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_ID];
      MP_TAC(ISPECL [`\z. inv(csqrt z)`;
                     `--(inv(csqrt(Cx(drop t))) / (Cx(&2) * Cx(drop t)))`;
                     `t:real^1`]
        (GEN_ALL HAS_VECTOR_DERIVATIVE_REAL_COMPLEX)) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC[RE_CX; CSQRT_EQ_0; CSQRT] THEN
      SUBGOAL_THEN `~(csqrt(Cx(drop t)) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CSQRT_EQ_0]; ALL_TAC] THEN
      UNDISCH_TAC `~(Cx(drop t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      MP_TAC(ISPECL [`clog`; `inv(Cx(drop t))`; `t:real^1`]
        (GEN_ALL HAS_VECTOR_DERIVATIVE_REAL_COMPLEX)) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CLOG THEN
      ASM_REWRITE_TAC[RE_CX]]) in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "ode") THEN
  SUBGOAL_THEN `convex {t:real^1 | &0 < drop t}` ASSUME_TAC THENL
   [REWRITE_TAC[drop; GSYM real_gt; CONVEX_HALFSPACE_COMPONENT_GT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. inv(csqrt(Cx(drop t))) *
         (Cx(drop t) * (u':real^1->complex) t - Cx(&1 / &2) * u t)`;
    `{t:real^1 | &0 < drop t}`] HAS_VECTOR_DERIVATIVE_ZERO_CONSTANT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    USE_THEN "ode" (MP_TAC o SPEC `t:real^1`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP lemma) THEN
    MP_TAC(ISPECL
     [`\t. inv(csqrt(Cx(drop t)))`;
      `\t. Cx(drop t) * (u':real^1->complex) t - Cx(&1 / &2) * u t`;
      `--(inv(csqrt(Cx(drop t))) / (Cx(&2) * Cx(drop t)))`;
      `(Cx(drop t) * --((u:real^1->complex) t / Cx(&4 * drop t pow 2)) +
        Cx(&1) * (u':real^1->complex) t) -
       Cx(&1 / &2) * u' t`;
      `t:real^1`] HAS_VECTOR_DERIVATIVE_COMPLEX_MUL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`\t. Cx(drop t)`; `u':real^1->complex`; `Cx(&1)`;
          `--((u:real^1->complex) t / Cx(&4 * drop t pow 2))`; `t:real^1`]
         HAS_VECTOR_DERIVATIVE_COMPLEX_MUL) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[COMPLEX_VEC_0; CX_MUL; CX_POW; CX_DIV] THEN
      UNDISCH_TAC `~(Cx(drop t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex` (LABEL_TAC "b")) THEN
  MP_TAC(ISPECL
   [`\t. inv(csqrt(Cx(drop t))) * (u:real^1->complex) t -
         b * clog(Cx(drop t))`;
    `{t:real^1 | &0 < drop t}`] HAS_VECTOR_DERIVATIVE_ZERO_CONSTANT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    USE_THEN "ode" (MP_TAC o SPEC `t:real^1`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP lemma) THEN
    MP_TAC(ISPECL
     [`\t. inv(csqrt(Cx(drop t))) * (u:real^1->complex) t`;
      `inv(csqrt(Cx(drop t))) * (u':real^1->complex) t +
       --(inv(csqrt(Cx(drop t))) / (Cx(&2) * Cx(drop t))) * u t`;
      `\t. b * clog(Cx(drop t))`; `b * inv(Cx(drop t))`; `at(t:real^1)`]
     HAS_VECTOR_DERIVATIVE_SUB) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_MUL THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "b" (MP_TAC o SPEC `t:real^1`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[COMPLEX_VEC_0; CX_DIV] THEN
      UNDISCH_TAC `~(Cx(drop t) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:complex` (LABEL_TAC "a")) THEN
  MAP_EVERY EXISTS_TAC [`a:complex`; `b:complex`] THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CX_SQRT; CX_LOG; REAL_LT_IMP_LE] THEN
  USE_THEN "a" (MP_TAC o SPEC `t:real^1`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP lemma) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The first and the second derivative of |c_m|^2, from the differential     *)
(* equation of the horocycle coefficients of an eigenfunction                *)
(* (HOROCYCLE_COEFFICIENT_DIFFERENTIAL_EQUATION, HAS_REAL_DERIVATIVE_DOT and *)
(* COMPLEX_DOT_MUL_SELF of horocycle_coefficients.ml).                       *)
(* ------------------------------------------------------------------------- *)

let HAS_REAL_DERIVATIVE_HOROCYCLE_COEFFICIENT_NORM_POW_2 = prove
 (`!k lam f m y.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = lam * f z) /\
        &0 < y
        ==> ((\t. norm(horocycle_coefficient f m t) pow 2)
             has_real_derivative
             &2 * (horocycle_coefficient f m y dot
                   horocycle_coefficient
                     (\z. frechet_derivative f (at z) ii) m y))
            (atreal y) /\
            ((\t. &2 * (horocycle_coefficient f m t dot
                        horocycle_coefficient
                          (\z. frechet_derivative f (at z) ii) m t))
             has_real_derivative
             &2 * norm(horocycle_coefficient
                         (\z. frechet_derivative f (at z) ii) m y) pow 2 +
             &2 * (&4 * pi pow 2 * real_of_int m pow 2 -
                   &2 * pi * k * real_of_int m / y - Re lam / y pow 2) *
                  norm(horocycle_coefficient f m y) pow 2)
            (atreal y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:real`; `lam:complex`; `f:complex->complex`; `m:int`; `y:real`]
   HOROCYCLE_COEFFICIENT_DIFFERENTIAL_EQUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\t. horocycle_coefficient f m (drop t)`;
      `\t. horocycle_coefficient f m (drop t)`;
      `horocycle_coefficient (\z. frechet_derivative f (at z) ii) m y`;
      `horocycle_coefficient (\z. frechet_derivative f (at z) ii) m y`;
      `lift y`] HAS_REAL_DERIVATIVE_DOT) THEN
    ASM_REWRITE_TAC[LIFT_DROP; GSYM NORM_POW_2] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [DOT_SYM] THEN
    REAL_ARITH_TAC;
    MP_TAC(ISPECL
     [`\t. horocycle_coefficient f m (drop t)`;
      `\t. horocycle_coefficient
             (\z. frechet_derivative f (at z) ii) m (drop t)`;
      `horocycle_coefficient (\z. frechet_derivative f (at z) ii) m y`;
      `(Cx(&4 * pi pow 2 * real_of_int m pow 2 -
           &2 * pi * k * real_of_int m / y) -
        lam / Cx(y pow 2)) *
       horocycle_coefficient f m y`;
      `lift y`] HAS_REAL_DERIVATIVE_DOT) THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN
    DISCH_THEN(MP_TAC o SPEC `&2` o
      MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[COMPLEX_DOT_MUL_SELF; GSYM NORM_POW_2] THEN
    REWRITE_TAC[RE_SUB; RE_CX; RE_DIV_CX] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The real part of the potential Q_m(y) = 4 pi^2 m^2 - 2 pi k m / y -       *)
(* lam / y^2 is at least m^2 as soon as |m| y >= c, for a c that depends     *)
(* on k and Re lam only (here x stands for m and l for Re lam).              *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_POTENTIAL_LOWER_BOUND = prove
 (`!k l. ?c. &0 < c /\
             !x y. &0 < y /\ c <= abs x * y
                   ==> x pow 2 <=
                       &4 * pi pow 2 * x pow 2 - &2 * pi * k * x / y -
                       l / y pow 2`,
  REPEAT GEN_TAC THEN EXISTS_TAC `&1 + &2 * pi * abs k + abs l` THEN
  SUBGOAL_THEN `&0 <= &2 * pi * abs k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MP_TAC PI_POS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  ABBREV_TAC `u = abs x * y` THEN
  SUBGOAL_THEN
   `&2 * pi * abs k * u + abs l <= (&4 * pi pow 2 - &2) * u pow 2 + u pow 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `&0 <= p /\ &0 <= u /\ a + b <= (u - &1) * u
      ==> a + b <= p + u pow 2`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MP_TAC(SPECL [`&1`; `pi`; `&1`; `pi`] REAL_LE_MUL2) THEN
      MP_TAC PI_APPROX_32 THEN REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&2 * pi * abs k + abs l) * u` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_ARITH
         `&2 * pi * k * u + l <= (&2 * pi * k + l) * u <=>
          l * &1 <= l * u`] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&4 * pi pow 2 * x pow 2 - &2 * pi * k * x / y - l / y pow 2 - x pow 2 =
    ((&4 * pi pow 2 - &2) * u pow 2 + u pow 2 -
     &2 * pi * k * (x * y) - l) / y pow 2`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[REAL_POW_MUL; REAL_POW2_ABS] THEN
    UNDISCH_TAC `&0 < y` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_LE] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `&2 * pi * k * (x * y) <= &2 * pi * abs k * u` MP_TAC THENL
   [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  REWRITE_TAC[REAL_ARITH
   `&2 * pi * k * xy <= &2 * pi * an * u <=>
    (&2 * pi) * k * xy <= (&2 * pi) * an * u`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  EXPAND_TAC "u" THEN
  MATCH_MP_TAC(REAL_ARITH `abs(a) = b ==> a <= b`) THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < y ==> abs y = y`]);;

(* ------------------------------------------------------------------------- *)
(* Bessel's inequality under the integral sign: for every finite set s of    *)
(* integers the sum over s of the integrals of |c_m(y)|^2 / y^2 over [a,b]   *)
(* is at most the integral of |f|^2 / y^2 over the strip.                    *)
(* ------------------------------------------------------------------------- *)

let REAL_INTEGRABLE_HOROCYCLE_COEFFICIENT_NORM_POW_2 = prove
 (`!f m a b.
        f continuous_on upper_halfplane /\ &0 < a
        ==> (\y. norm(horocycle_coefficient f m y) pow 2 / y pow 2)
            real_integrable_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON; IMAGE_LIFT_REAL_INTERVAL; o_DEF] THEN
  REWRITE_TAC[GSYM CONTINUOUS_ON_CX_LIFT; CX_DIV; CX_POW] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN
  REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ; ARITH_EQ; IN_INTERVAL_1;
              LIFT_DROP] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
    SUBGOAL_THEN
     `(\x. Cx(norm(horocycle_coefficient f m (drop x)))) =
      (\w. Cx(norm w)) o (\x. horocycle_coefficient f m (drop x))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    REWRITE_TAC[CONTINUOUS_ON_CX_NORM] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `{y | &0 < drop y}` THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_HOROCYCLE_COEFFICIENT] THEN
    REWRITE_TAC[SUBSET; IN_INTERVAL_1; IN_ELIM_THM; LIFT_DROP] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
    MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID];
    ASM_REAL_ARITH_TAC]);;

let CONTINUOUS_ON_NORM_POW_2_DIV_IM_POW_2 = prove
 (`!(f:complex->real^N) s.
        f continuous_on s /\ s SUBSET upper_halfplane
        ==> (\z. lift(norm(f z) pow 2 / Im z pow 2)) continuous_on s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM CONTINUOUS_ON_CX_LIFT; CX_DIV; CX_POW] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN
  REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ; ARITH_EQ] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
    SUBGOAL_THEN
     `(\z. Cx(norm((f:complex->real^N) z))) = (\w. Cx(norm w)) o f`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    ASM_REWRITE_TAC[CONTINUOUS_ON_CX_NORM];
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
    REWRITE_TAC[REWRITE_RULE[o_DEF] CONTINUOUS_ON_CX_IM];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < Im z` MP_TAC THENL
     [ASM_MESON_TAC[SUBSET; IN_UPPER_HALFPLANE]; REAL_ARITH_TAC]]);;

let HOROCYCLE_COEFFICIENT_SQUARE_INTEGRAL_BOUND = prove
 (`!f y0 a b s.
        f continuous_on upper_halfplane /\ &0 < y0 /\
        (\z. lift(norm(f z) pow 2 / Im z pow 2)) integrable_on
        {z | &0 <= Re z /\ Re z <= &1 /\ y0 <= Im z} /\
        y0 <= a /\ a <= b /\ FINITE s
        ==> sum s (\m. real_integral (real_interval[a,b])
                         (\y. norm(horocycle_coefficient f m y) pow 2 /
                              y pow 2))
            <= drop(integral {z | &0 <= Re z /\ Re z <= &1 /\ y0 <= Im z}
                             (\z. lift(norm(f z) pow 2 / Im z pow 2)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN interval[complex(&0,a),complex(&1,b)] <=>
        &0 <= Re z /\ Re z <= &1 /\ a <= Im z /\ Im z <= b`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; GSYM RE_DEF; GSYM IM_DEF;
                RE; IM] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. lift(norm((f:complex->complex) z) pow 2 / Im z pow 2))
    continuous_on interval[complex(&0,a),complex(&1,b)]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_NORM_POW_2_DIV_IM_POW_2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `upper_halfplane` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SUBSET; IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `drop(integral (interval[complex(&0,a),complex(&1,b)])
                  (\z. lift(norm((f:complex->complex) z) pow 2 /
                            Im z pow 2)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC INTEGRAL_SUBSET_DROP_LE THEN
    ASM_SIMP_TAC[INTEGRABLE_CONTINUOUS; LIFT_DROP] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
      REWRITE_TAC[REAL_LE_POW_2]]] THEN
  MP_TAC(ISPECL
   [`\z. lift(norm((f:complex->complex) z) pow 2 / Im z pow 2)`;
    `complex(&0,a)`; `complex(&1,b)`]
   FUBINI_HAS_INTEGRAL_COMPLEX_INTERVAL) THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CONTINUOUS; RE; IM; LIFT_NUM] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `((\y. sum s (\m. norm(horocycle_coefficient f m y) pow 2 / y pow 2))
     has_real_integral
     sum s (\m. real_integral (real_interval[a,b])
                 (\y. norm(horocycle_coefficient f m y) pow 2 / y pow 2)))
    (real_interval[a,b])`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN
    MATCH_MP_TAC REAL_INTEGRABLE_HOROCYCLE_COEFFICIENT_NORM_POW_2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[HAS_REAL_INTEGRAL; o_DEF] THEN
  DISCH_THEN(fun th1 -> FIRST_X_ASSUM(fun th2 ->
    MP_TAC(MATCH_MP (MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_DROP_LE)
                              th1) th2))) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `y:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < drop y` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. norm((f:complex->complex)(Cx x + ii * Cx(drop y))) pow 2)
    real_integrable_on real_interval[&0,&1]`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\x. (f:complex->complex)(Cx(drop x) + ii * Cx(drop y))`;
      `&0`; `&1`] REAL_INTEGRABLE_NORM_POW_2) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_HOROCYCLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `drop y`; `s:int->bool`]
    HOROCYCLE_COEFFICIENT_BESSEL) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REAL_INTEGRABLE_ON]) THEN
  REWRITE_TAC[IMAGE_LIFT_REAL_INTERVAL; LIFT_NUM; o_DEF] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_TRAD] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(a:real) / b = inv b * a`] THEN
  REWRITE_TAC[LIFT_CMUL; SUM_LMUL] THEN
  ASM_SIMP_TAC[INTEGRAL_CMUL; DROP_CMUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
  REWRITE_TAC[REAL_LE_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* Where Re Q_m >= 0 the function |c_m|^2 is convex, hence nonincreasing;    *)
(* so its value at y is at most y^2 / (y - y0) times its integral against    *)
(* dy / y^2 over [y0,y], and the sum of these values over m is bounded by    *)
(* the integral of |f|^2 / y^2 over the strip.                               *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_DECREASING = prove
 (`!k lam f m y0 a.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = lam * f z) /\
        &0 < y0 /\
        (\z. lift(norm(f z) pow 2 / Im z pow 2)) integrable_on
        {z | &0 <= Re z /\ Re z <= &1 /\ y0 <= Im z} /\
        y0 <= a /\
        (!y. a <= y
             ==> &0 <= &4 * pi pow 2 * real_of_int m pow 2 -
                       &2 * pi * k * real_of_int m / y - Re lam / y pow 2)
        ==> !x y. a <= x /\ x <= y
                  ==> norm(horocycle_coefficient f m y) <=
                      norm(horocycle_coefficient f m x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\y. norm(horocycle_coefficient f m y) pow 2`; `a:real`;
    `drop(integral {z | &0 <= Re z /\ Re z <= &1 /\ y0 <= Im z}
                   (\z. lift(norm((f:complex->complex) z) pow 2 /
                             Im z pow 2)))`]
   REAL_CONVEX_ON_INTEGRAL_BOUND_DECREASING) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\y. norm(horocycle_coefficient f m y) pow 2`;
        `\y. &2 * (horocycle_coefficient f m y dot
                   horocycle_coefficient
                     (\z. frechet_derivative f (at z) ii) m y)`;
        `\y. &2 * norm(horocycle_coefficient
                         (\z. frechet_derivative f (at z) ii) m y) pow 2 +
             &2 * (&4 * pi pow 2 * real_of_int m pow 2 -
                   &2 * pi * k * real_of_int m / y - Re lam / y pow 2) *
                  norm(horocycle_coefficient f m y) pow 2`;
        `{x:real | a <= x}`] REAL_CONVEX_ON_SECOND_DERIVATIVE) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [REWRITE_TAC[is_realinterval; IN_ELIM_THM] THEN REAL_ARITH_TAC;
          REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; NOT_EXISTS_THM] THEN
          X_GEN_TAC `c:real` THEN
          DISCH_THEN(fun th -> MP_TAC(SPEC `a:real` th) THEN
                               MP_TAC(SPEC `a + &1` th)) THEN
          REAL_ARITH_TAC;
          X_GEN_TAC `y:real` THEN DISCH_TAC THEN
          MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
          MP_TAC(ISPECL
           [`k:real`; `lam:complex`; `f:complex->complex`; `m:int`;
            `y:real`]
           HAS_REAL_DERIVATIVE_HOROCYCLE_COEFFICIENT_NORM_POW_2) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          SIMP_TAC[];
          X_GEN_TAC `y:real` THEN DISCH_TAC THEN
          MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
          MP_TAC(ISPECL
           [`k:real`; `lam:complex`; `f:complex->complex`; `m:int`;
            `y:real`]
           HAS_REAL_DERIVATIVE_HOROCYCLE_COEFFICIENT_NORM_POW_2) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          SIMP_TAC[]];
        DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
        MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS; REAL_LE_POW_2] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_POW_2]];
      X_GEN_TAC `b:real` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[REAL_INTEGRABLE_HOROCYCLE_COEFFICIENT_NORM_POW_2] THEN
      MP_TAC(ISPECL
       [`f:complex->complex`; `y0:real`; `a:real`; `b:real`; `{m:int}`]
       HOROCYCLE_COEFFICIENT_SQUARE_INTEGRAL_BOUND) THEN
      ASM_REWRITE_TAC[FINITE_SING; SUM_SING]];
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
    ASM_SIMP_TAC[ARITH_EQ; NORM_POS_LE]]);;

let HOROCYCLE_COEFFICIENT_SQUARE_SUM_BOUND = prove
 (`!k lam f y0 y s.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = lam * f z) /\
        &0 < y0 /\
        (\z. lift(norm(f z) pow 2 / Im z pow 2)) integrable_on
        {z | &0 <= Re z /\ Re z <= &1 /\ y0 <= Im z} /\
        y0 < y /\ FINITE s /\
        (!m t. m IN s /\ y0 <= t
               ==> &0 <= &4 * pi pow 2 * real_of_int m pow 2 -
                         &2 * pi * k * real_of_int m / t - Re lam / t pow 2)
        ==> sum s (\m. norm(horocycle_coefficient f m y) pow 2) <=
            y pow 2 / (y - y0) *
            drop(integral {z | &0 <= Re z /\ Re z <= &1 /\ y0 <= Im z}
                          (\z. lift(norm(f z) pow 2 / Im z pow 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < y /\ &0 < y - y0` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < y pow 2 / (y - y0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `y pow 2 / (y - y0) *
    sum s (\m. real_integral (real_interval[y0,y])
                 (\t. norm(horocycle_coefficient f m t) pow 2 / t pow 2))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC HOROCYCLE_COEFFICIENT_SQUARE_INTEGRAL_BOUND THEN
    ASM_SIMP_TAC[REAL_LE_REFL; REAL_LT_IMP_LE]] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `norm(horocycle_coefficient f m y) pow 2 / y pow 2 * (y - y0) <=
    real_integral (real_interval[y0,y])
      (\t. norm(horocycle_coefficient f m t) pow 2 / t pow 2)`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_LE THEN
    MAP_EVERY EXISTS_TAC
     [`\t:real. norm(horocycle_coefficient f m y) pow 2 / y pow 2`;
      `\t. norm(horocycle_coefficient f m t) pow 2 / t pow 2`;
      `real_interval[y0,y]`] THEN
    ASM_SIMP_TAC[HAS_REAL_INTEGRAL_CONST; REAL_LT_IMP_LE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN
      MATCH_MP_TAC REAL_INTEGRABLE_HOROCYCLE_COEFFICIENT_NORM_POW_2 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_LE_POW_2; REAL_LE_INV_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      MP_TAC(ISPECL
       [`k:real`; `lam:complex`; `f:complex->complex`; `m:int`; `y0:real`;
        `y0:real`] HOROCYCLE_COEFFICIENT_DECREASING) THEN
      ASM_SIMP_TAC[REAL_LE_REFL];
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `norm(horocycle_coefficient f m y) pow 2 =
      y pow 2 / (y - y0) *
      (norm(horocycle_coefficient f m y) pow 2 / y pow 2 * (y - y0))`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&0 < y`; `&0 < y - y0`] THEN
      CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]]);;

(* ------------------------------------------------------------------------- *)
(* Exponential decay where 2 Re Q_m >= mu^2 > 0, a bound for all c_m with    *)
(* m other than 0 at once, and the uniform bound for the finite sums of      *)
(* the |c_m(y)|, m other than 0, on y >= y1 > y0.                            *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_DECAY = prove
 (`!k lam f m y0 a mu.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = lam * f z) /\
        &0 < y0 /\
        (\z. lift(norm(f z) pow 2 / Im z pow 2)) integrable_on
        {z | &0 <= Re z /\ Re z <= &1 /\ y0 <= Im z} /\
        y0 <= a /\ &0 < mu /\
        (!y. a <= y
             ==> mu pow 2 <=
                 &2 * (&4 * pi pow 2 * real_of_int m pow 2 -
                       &2 * pi * k * real_of_int m / y - Re lam / y pow 2))
        ==> !y. a <= y
                ==> norm(horocycle_coefficient f m y) pow 2 <=
                    norm(horocycle_coefficient f m a) pow 2 *
                    exp(--(mu * (y - a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\y. norm(horocycle_coefficient f m y) pow 2`;
    `\y. &2 * (horocycle_coefficient f m y dot
               horocycle_coefficient
                 (\z. frechet_derivative f (at z) ii) m y)`;
    `\y. &2 * norm(horocycle_coefficient
                     (\z. frechet_derivative f (at z) ii) m y) pow 2 +
         &2 * (&4 * pi pow 2 * real_of_int m pow 2 -
               &2 * pi * k * real_of_int m / y - Re lam / y pow 2) *
              norm(horocycle_coefficient f m y) pow 2`;
    `a:real`; `mu:real`; `norm(horocycle_coefficient f m a) pow 2`]
   REAL_SECOND_DERIVATIVE_EXPONENTIAL_DECAY) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `y:real` THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`k:real`; `lam:complex`; `f:complex->complex`; `m:int`;
      `y:real`] HAS_REAL_DERIVATIVE_HOROCYCLE_COEFFICIENT_NORM_POW_2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:real`; `lam:complex`; `f:complex->complex`; `m:int`;
      `y:real`] HAS_REAL_DERIVATIVE_HOROCYCLE_COEFFICIENT_NORM_POW_2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[];
    REWRITE_TAC[REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= d /\ &0 <= (q - mu) * v ==> mu * v <= &2 * d + q * v`) THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    REWRITE_TAC[REAL_SUB_LE; GSYM REAL_MUL_ASSOC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    MP_TAC(ISPECL
     [`k:real`; `lam:complex`; `f:complex->complex`; `m:int`; `y0:real`;
      `a:real`] HOROCYCLE_COEFFICIENT_DECREASING) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `mu:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL]]]);;

let HOROCYCLE_COEFFICIENT_BOUNDED = prove
 (`!k lam f y0 y1.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = lam * f z) /\
        &0 < y0 /\
        (\z. lift(norm(f z) pow 2 / Im z pow 2)) integrable_on
        {z | &0 <= Re z /\ Re z <= &1 /\ y0 <= Im z} /\
        &0 < y1
        ==> ?B. !m y. ~(m = &0) /\ y1 <= y
                      ==> norm(horocycle_coefficient f m y) <= B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON]; ALL_TAC] THEN
  X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC
   (SPECL [`k:real`; `Re lam`] HOROCYCLE_POTENTIAL_LOWER_BOUND) THEN
  MP_TAC(ISPECL [`f:complex->complex`; `y1:real`; `(y0:real) + y1 + c`]
    BOUNDED_ON_HOROCYCLE_STRIP) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `B:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!m y. y1 <= y /\ y <= y0 + y1 + c
          ==> norm(horocycle_coefficient f m y) <= B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOROCYCLE_COEFFICIENT_BOUND THEN
    ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `y:real`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `y <= y0 + y1 + c` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `norm(horocycle_coefficient f m (y0 + y1 + c))` THEN
  CONJ_TAC THENL
   [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC] THEN
  MP_TAC(ISPECL
   [`k:real`; `lam:complex`; `f:complex->complex`; `m:int`; `y0:real`;
    `(y0:real) + y1 + c`] HOROCYCLE_COEFFICIENT_DECREASING) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `real_of_int m pow 2` THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&1 * t` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MP_TAC(INT_ARITH `~(m:int = &0) ==> &1 <= abs m`) THEN
    ASM_REWRITE_TAC[int_le; int_abs_th; int_of_num_th];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

let HOROCYCLE_COEFFICIENT_SUM_BOUND = prove
 (`!k lam f y0 y1.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = lam * f z) /\
        &0 < y0 /\
        (\z. lift(norm(f z) pow 2 / Im z pow 2)) integrable_on
        {z | &0 <= Re z /\ Re z <= &1 /\ y0 <= Im z} /\
        y0 < y1
        ==> ?B. !y t. y1 <= y /\ FINITE t /\ ~(&0 IN t)
                      ==> sum t (\m. norm(horocycle_coefficient f m y)) <= B`,
  let lemma = prove
   (`!x a e. &0 <= x /\ &0 <= a /\ &0 <= e /\ x pow 2 <= a * e
             ==> x <= (a + e) / &2`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_LE2_REV THEN
    EXISTS_TAC `2` THEN REWRITE_TAC[ARITH_EQ] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `a - e:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC
   (SPECL [`k:real`; `Re lam`] HOROCYCLE_POTENTIAL_LOWER_BOUND) THEN
  ABBREV_TAC `y2 = (y0 + y1) / &2` THEN
  SUBGOAL_THEN
   `y0 < y2 /\ y2 < y1 /\ &0 < y2 /\ &0 < y1 /\ &0 < y1 - y2`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `(y1:real) - y2` FAMILY_SUMMABLE_EXP_NEG_ABS_INT) THEN
  ASM_REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; NORM_LIFT; REAL_ABS_EXP;
                  SUBSET_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:real` (LABEL_TAC "G")) THEN
  MP_TAC(ISPECL
   [`k:real`; `lam:complex`; `f:complex->complex`; `y0:real`; `y1:real`]
   HOROCYCLE_COEFFICIENT_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B8:real` (LABEL_TAC "B8")) THEN
  SUBGOAL_THEN `&0 <= B8` ASSUME_TAC THENL
   [USE_THEN "B8" (MP_TAC o SPECL [`&1:int`; `y1:real`]) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN
    ANTS_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> x <= b ==> &0 <= b`) THEN
    REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  ABBREV_TAC `small = {m:int | abs(real_of_int m) * y0 < c}` THEN
  SUBGOAL_THEN `FINITE(small:int->bool)` ASSUME_TAC THENL
   [X_CHOOSE_TAC `N:num` (SPEC `(c:real) / y0` REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{i:int | abs i <= &N}` THEN
    REWRITE_TAC[FINITE_INT_ABS_LE] THEN EXPAND_TAC "small" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; int_le; int_abs_th; int_of_num_th] THEN
    X_GEN_TAC `m:int` THEN ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `(y2 pow 2 / (y2 - y0) *
     drop(integral {z | &0 <= Re z /\ Re z <= &1 /\ y0 <= Im z}
                   (\z. lift(norm((f:complex->complex) z) pow 2 /
                             Im z pow 2))) + G) / &2 +
    &(CARD(small:int->bool)) * B8` THEN
  MAP_EVERY X_GEN_TAC [`y:real`; `t:int->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`t:int->bool`; `\m:int. c <= abs(real_of_int m) * y0`;
    `\m. norm(horocycle_coefficient f m y)`;
    `\m. norm(horocycle_coefficient f m y)`] SUM_CASES) THEN
  ASM_REWRITE_TAC[COND_ID; ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
   [ABBREV_TAC `t1 = {x:int | x IN t /\ c <= abs(real_of_int x) * y0}` THEN
    SUBGOAL_THEN `FINITE(t1:int->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "t1" THEN ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!m t. m IN t1 /\ y0 <= t
            ==> &0 < abs(real_of_int m) /\
                real_of_int m pow 2 <=
                &4 * pi pow 2 * real_of_int m pow 2 -
                &2 * pi * k * real_of_int m / t - Re lam / t pow 2`
     (LABEL_TAC "pot")
    THENL
     [EXPAND_TAC "t1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`m:int`; `u:real`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`&0`; `abs(real_of_int m)`; `y0:real`]
          REAL_LT_RMUL_EQ) THEN
        ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REAL_ARITH_TAC;
        DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        TRANS_TAC REAL_LE_TRANS `abs(real_of_int m) * y0` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum t1 (\m. (norm(horocycle_coefficient f m y2) pow 2 +
                   exp(--((y1 - y2) * abs(real_of_int m)))) / &2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `m:int` THEN DISCH_TAC THEN
      MATCH_MP_TAC lemma THEN
      REWRITE_TAC[NORM_POS_LE; REAL_LE_POW_2; REAL_EXP_POS_LE] THEN
      USE_THEN "pot" (MP_TAC o SPECL [`m:int`; `y0:real`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[REAL_LE_REFL];
        DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
      MP_TAC(ISPECL
       [`k:real`; `lam:complex`; `f:complex->complex`; `m:int`; `y0:real`;
        `y2:real`; `abs(real_of_int m)`] HOROCYCLE_COEFFICIENT_DECAY) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ANTS_TAC THENL
       [X_GEN_TAC `u:real` THEN DISCH_TAC THEN
        REWRITE_TAC[REAL_POW2_ABS] THEN
        USE_THEN "pot" (MP_TAC o SPECL [`m:int`; `u:real`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(SPEC `real_of_int m` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `y:real`) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_LE_POW_2; REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
      GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[real_div; SUM_RMUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    ASM_SIMP_TAC[SUM_ADD] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM real_div] THEN
    MATCH_MP_TAC HOROCYCLE_COEFFICIENT_SQUARE_SUM_BOUND THEN
    MAP_EVERY EXISTS_TAC [`k:real`; `lam:complex`] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`m:int`; `u:real`] THEN DISCH_TAC THEN
    USE_THEN "pot" (MP_TAC o SPECL [`m:int`; `u:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `real_of_int m` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    SUBGOAL_THEN
     `{x:int | x IN t /\ ~(c <= abs(real_of_int x) * y0)} SUBSET small`
    ASSUME_TAC THENL
     [EXPAND_TAC "small" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `&(CARD {x:int | x IN t /\ ~(c <= abs(real_of_int x) * y0)}) * B8` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_BOUND THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `m:int` THEN STRIP_TAC THEN
      USE_THEN "B8" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
      MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem at one cusp: f minus its constant term is bounded on     *)
(* every half-plane Im z >= y1 > y0, and f itself if the constant term       *)
(* vanishes.                                                                 *)
(* ------------------------------------------------------------------------- *)

let HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_BOUNDED_GEN = prove
 (`!k lam f y0 y1.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = lam * f z) /\
        &0 < y0 /\
        (\z. lift(norm(f z) pow 2 / Im z pow 2)) integrable_on
        {z | &0 <= Re z /\ Re z <= &1 /\ y0 <= Im z} /\
        y0 < y1
        ==> ?B. !z. y1 <= Im z
                    ==> norm(f z - horocycle_coefficient f (&0) (Im z)) <= B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:real`; `lam:complex`; `f:complex->complex`; `y0:real`; `y1:real`]
   HOROCYCLE_COEFFICIENT_SUM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `B:real` THEN DISCH_THEN(LABEL_TAC "B") THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t /\ t SUBSET ((:int) DELETE &0)
        ==> sum t (\m. norm(horocycle_coefficient f m (Im z))) <= B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "B" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `family_summable (:int) (\m. horocycle_coefficient f m (Im z))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`(:int)`; `\m. horocycle_coefficient f m (Im z)`; `&0:int`]
     FAMILY_SUMMABLE_DELETE) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `Im z`; `Re z`]
    HOROCYCLE_COEFFICIENT_FAMILY_SUMS) THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_EXPAND] THEN
  DISCH_THEN(MP_TAC o SPEC `&0:int` o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_DELETE)) THEN
  REWRITE_TAC[IN_UNIV; int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
              CEXP_0; COMPLEX_MUL_RID] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  MATCH_MP_TAC FAMILY_SUM_NORM_LE THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_MUL_CX; RE_MUL_II;
              GSYM CX_MUL; IM_CX; REAL_NEG_0; REAL_MUL_RZERO; REAL_EXP_0;
              REAL_MUL_RID] THEN
  ASM_REWRITE_TAC[]);;

let HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_BOUNDED = prove
 (`!k lam f y0 y1.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = lam * f z) /\
        &0 < y0 /\
        (\z. lift(norm(f z) pow 2 / Im z pow 2)) integrable_on
        {z | &0 <= Re z /\ Re z <= &1 /\ y0 <= Im z} /\
        (!y. y0 <= y ==> horocycle_coefficient f (&0) y = Cx(&0)) /\
        y0 < y1
        ==> ?B. !z. y1 <= Im z ==> norm(f z) <= B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:real`; `lam:complex`; `f:complex->complex`; `y0:real`; `y1:real`]
   HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_BOUNDED_GEN) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `B:real` THEN MATCH_MP_TAC MONO_FORALL THEN
  X_GEN_TAC `z:complex` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `horocycle_coefficient f (&0) (Im z) = Cx(&0)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[COMPLEX_SUB_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The constant term for the eigenvalue 1/4: c_0'' = -c_0 / (4 y^2), so      *)
(* c_0 = sqrt y (a + b log y), and |c_0|^2 / y^2 = |a + b log y|^2 / y has   *)
(* bounded integrals only if a = b = 0.                                      *)
(* ------------------------------------------------------------------------- *)

let HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_CONSTANT_TERM = prove
 (`!k f y0.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = Cx(&1 / &4) * f z) /\
        &0 < y0 /\
        (\z. lift(norm(f z) pow 2 / Im z pow 2)) integrable_on
        {z | &0 <= Re z /\ Re z <= &1 /\ y0 <= Im z}
        ==> !y. &0 < y ==> horocycle_coefficient f (&0) y = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. horocycle_coefficient f (&0) (drop t)`;
    `\t. horocycle_coefficient (\z. frechet_derivative f (at z) ii) (&0)
                               (drop t)`]
   EULER_EQUATION_DOUBLE_ROOT_SOLUTIONS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:real`; `Cx(&1 / &4)`; `f:complex->complex`; `&0:int`; `drop t`]
     HOROCYCLE_COEFFICIENT_DIFFERENTIAL_EQUATION) THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[int_of_num_th; REAL_MUL_RZERO; real_div; REAL_MUL_LZERO;
                REAL_SUB_REFL; REAL_POW_ZERO; ARITH_EQ] THEN
    REWRITE_TAC[GSYM real_div; CX_MUL; CX_POW; CX_DIV; CX_INV] THEN
    SUBGOAL_THEN `~(Cx(drop t) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:complex` (X_CHOOSE_THEN `b:complex`
    (LABEL_TAC "sol"))) THEN
  SUBGOAL_THEN
   `!y. &0 < y
        ==> horocycle_coefficient f (&0) y =
            Cx(sqrt y) * (a + b * Cx(log y))`
   (LABEL_TAC "sol'")
  THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    USE_THEN "sol" (MP_TAC o SPEC `lift y`) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d. y0 <= c /\ &0 < d
          ==> ?x. c <= x /\ norm(a + b * Cx(log x)) pow 2 < d`
   (LABEL_TAC "small")
  THENL
   [MAP_EVERY X_GEN_TAC [`c:real`; `d:real`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\y. norm(horocycle_coefficient f (&0) y) pow 2 / y pow 2`;
      `y0:real`; `c:real`; `d:real`;
      `drop(integral {z | &0 <= Re z /\ Re z <= &1 /\ y0 <= Im z}
                     (\z. lift(norm((f:complex->complex) z) pow 2 /
                               Im z pow 2)))`]
     REAL_INTEGRAL_BOUND_IMP_LT_INV) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `u:real` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[REAL_INTEGRABLE_HOROCYCLE_COEFFICIENT_NORM_POW_2] THEN
      MP_TAC(ISPECL
       [`f:complex->complex`; `y0:real`; `y0:real`; `u:real`; `{&0:int}`]
       HOROCYCLE_COEFFICIENT_SQUARE_INTEGRAL_BOUND) THEN
      ASM_REWRITE_TAC[FINITE_SING; SUM_SING; REAL_LE_REFL];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:real` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_POW_MUL;
                 REAL_POW2_ABS; SQRT_POW_2; REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN
     `(x * norm(a + b * Cx(log x)) pow 2) / x pow 2 =
      norm(a + b * Cx(log x)) pow 2 / x`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_DIV2_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `b = Cx(&0)` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
    REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
    USE_THEN "small" (MP_TAC o SPECL
     [`y0 + exp((norm(a:complex) + &1) / norm(b:complex))`; `&1`]) THEN
    REWRITE_TAC[REAL_LT_01; NOT_IMP; NOT_EXISTS_THM] THEN CONJ_TAC THENL
     [MP_TAC(SPEC `(norm(a:complex) + &1) / norm(b:complex)`
        REAL_EXP_POS_LT) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN
    REWRITE_TAC[TAUT `~(p /\ q) <=> p ==> ~q`; REAL_NOT_LT] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    SUBGOAL_THEN `(norm(a:complex) + &1) / norm(b:complex) <= log x`
    MP_TAC THENL
     [MP_TAC(SPECL
       [`exp((norm(a:complex) + &1) / norm(b:complex))`; `x:real`]
       LOG_MONO_LE_IMP) THEN
      REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH
     `!nw. l * nb <= nw /\ nw - na <= k
           ==> na + &1 <= l * nb ==> &1 <= k`) THEN
    EXISTS_TAC `norm(b * Cx(log x))` THEN CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      REAL_ARITH_TAC;
      CONV_TAC NORM_ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `a = Cx(&0)` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
    REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
    USE_THEN "small" (MP_TAC o SPECL
     [`y0:real`; `norm(a:complex) pow 2`]) THEN
    REWRITE_TAC[REAL_LE_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID;
                REAL_LT_REFL] THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    USE_THEN "sol'" (MP_TAC o SPEC `y:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; COMPLEX_MUL_RZERO]]);;

let HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_BOUNDED_QUARTER = prove
 (`!k f y0 y1.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = Cx(&1 / &4) * f z) /\
        &0 < y0 /\
        (\z. lift(norm(f z) pow 2 / Im z pow 2)) integrable_on
        {z | &0 <= Re z /\ Re z <= &1 /\ y0 <= Im z} /\
        y0 < y1
        ==> ?B. !z. y1 <= Im z ==> norm(f z) <= B`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_BOUNDED THEN
  MAP_EVERY EXISTS_TAC [`k:real`; `Cx(&1 / &4)`; `y0:real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:real`; `f:complex->complex`; `y0:real`]
    HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_CONSTANT_TERM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Dilations z |-> a z, a > 0, commute with the Laplacian of weight k; so    *)
(* an eigenfunction of period p becomes one of period 1, and the theorems    *)
(* hold for every period p > 0, with the strip 0 <= Re z <= p.               *)
(* ------------------------------------------------------------------------- *)

let HYPERBOLIC_LAPLACIAN_DILATION = prove
 (`!k f a z.
        &0 < a /\ continuously_differentiable 2 upper_halfplane f /\
        z IN upper_halfplane
        ==> hyperbolic_laplacian k (\w. f(Cx a * w)) z =
            hyperbolic_laplacian k f (Cx a * z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!w. w IN upper_halfplane ==> Cx a * w IN upper_halfplane`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
    ASM_SIMP_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONTINUOUSLY_DIFFERENTIABLE_2]) THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> frechet_derivative (\w. (f:complex->complex)(Cx a * w)) (at w) =
            \h. a % frechet_derivative f (at (Cx a * w)) h`
   (LABEL_TAC "d1")
  THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FRECHET_DERIVATIVE_COMPLEX_DILATION THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. frechet_derivative
          (\w. frechet_derivative (\w. (f:complex->complex)(Cx a * w))
                                  (at w) e) (at z) =
        \h. a % a % frechet_derivative
                      (\w. frechet_derivative f (at w) e) (at (Cx a * z)) h`
   (LABEL_TAC "d2")
  THENL
   [X_GEN_TAC `e:complex` THEN
    TRANS_TAC EQ_TRANS
     `frechet_derivative
        (\w. a % (\w. frechet_derivative (f:complex->complex) (at w) e)
                 (Cx a * w)) (at z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\w. (\w. frechet_derivative (f:complex->complex) (at w) e)
           (Cx a * w)`;
      `\v:complex. a % v`; `z:complex`] FRECHET_DERIVATIVE_LINEAR_COMPOSE) THEN
    REWRITE_TAC[LINEAR_SCALING] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`\w. Cx a * w`;
        `\w. frechet_derivative (f:complex->complex) (at w) e`;
        `z:complex`] DIFFERENTIABLE_CHAIN_AT) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_COMPLEX_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`\w. frechet_derivative (f:complex->complex) (at w) e`;
      `a:real`; `z:complex`] FRECHET_DERIVATIVE_COMPLEX_DILATION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "d1" (MP_TAC o SPEC `z:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[hyperbolic_laplacian] THEN
  REWRITE_TAC[COMPLEX_CMUL; IM_MUL_CX; CX_MUL; CX_POW] THEN
  CONV_TAC COMPLEX_RING);;

let HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_DILATION = prove
 (`!k lam f p y0.
        continuously_differentiable 2 upper_halfplane f /\
        &0 < p /\
        (!z. z IN upper_halfplane ==> f(z + Cx p) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = lam * f z) /\
        (\z. lift(norm(f z) pow 2 / Im z pow 2)) integrable_on
        {z | &0 <= Re z /\ Re z <= p /\ y0 <= Im z}
        ==> continuously_differentiable 2 upper_halfplane
              (\z. f(Cx p * z)) /\
            (!z. z IN upper_halfplane
                 ==> f(Cx p * (z + Cx(&1))) = f(Cx p * z)) /\
            (!z. z IN upper_halfplane
                 ==> hyperbolic_laplacian k (\z. f(Cx p * z)) z =
                     lam * f(Cx p * z)) /\
            (\z. lift(norm(f(Cx p * z)) pow 2 / Im z pow 2)) integrable_on
            {z | &0 <= Re z /\ Re z <= &1 /\ y0 / p <= Im z}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w. w IN upper_halfplane ==> Cx p * w IN upper_halfplane`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
    ASM_SIMP_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`2`; `f:complex->complex`; `\z. Cx p * z`; `Cx(&0)`;
      `upper_halfplane`; `upper_halfplane`]
     CONTINUOUSLY_DIFFERENTIABLE_COMPOSE_AFFINE) THEN
    ASM_SIMP_TAC[COMPLEX_ADD_RID; OPEN_UPPER_HALFPLANE;
                 LINEAR_COMPLEX_MUL];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_ADD_LDISTRIB; COMPLEX_MUL_RID] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[HYPERBOLIC_LAPLACIAN_DILATION];
    MP_TAC(ISPECL
     [`\z. lift(norm((f:complex->complex) z) pow 2 / Im z pow 2)`;
      `{z | &0 <= Re z /\ Re z <= p /\ y0 <= Im z}`; `p:real`; `Cx(&0)`]
     INTEGRABLE_AFFINITY) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_RZERO; COMPLEX_NEG_0;
                COMPLEX_ADD_RID; IM_MUL_CX] THEN
    SUBGOAL_THEN
     `IMAGE (\x. Cx(inv p) * x)
            {z | &0 <= Re z /\ Re z <= p /\ y0 <= Im z} =
      {z | &0 <= Re z /\ Re z <= &1 /\ y0 / p <= Im z}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SURJECTIVE_IMAGE_EQ THEN
      REWRITE_TAC[IN_ELIM_THM; RE_MUL_CX; IM_MUL_CX] THEN CONJ_TAC THENL
       [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
        EXISTS_TAC `Cx p * z` THEN
        REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
        ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; COMPLEX_MUL_LID];
        X_GEN_TAC `w:complex` THEN
        ONCE_REWRITE_TAC[REAL_ARITH `inv p * (x:real) = x / p`] THEN
        ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; REAL_LE_DIV2_EQ;
                     REAL_MUL_LZERO; REAL_MUL_LID]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(p:real) pow 2` o
      MATCH_MP INTEGRABLE_CMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ; REAL_POW_MUL; real_div;
                REAL_INV_MUL] THEN
    REWRITE_TAC[REAL_ARITH
     `p2 * N * ip2 * iy:real = (p2 * ip2) * N * iy`] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_POW_EQ_0; REAL_LT_IMP_NZ;
                 REAL_MUL_LID]]);;

let HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_BOUNDED_PERIOD = prove
 (`!k lam f p y0 y1.
        continuously_differentiable 2 upper_halfplane f /\
        &0 < p /\
        (!z. z IN upper_halfplane ==> f(z + Cx p) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = lam * f z) /\
        &0 < y0 /\
        (\z. lift(norm(f z) pow 2 / Im z pow 2)) integrable_on
        {z | &0 <= Re z /\ Re z <= p /\ y0 <= Im z} /\
        (!y. y0 <= p * y
             ==> horocycle_coefficient (\z. f(Cx p * z)) (&0) y = Cx(&0)) /\
        y0 < y1
        ==> ?B. !z. y1 <= Im z ==> norm(f z) <= B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:real`; `lam:complex`; `f:complex->complex`; `p:real`; `y0:real`]
   HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_DILATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:real`; `lam:complex`; `\z. (f:complex->complex)(Cx p * z)`;
    `(y0:real) / p`; `(y1:real) / p`]
   HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_BOUNDED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_DIV2_EQ] THEN
    X_GEN_TAC `y:real` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN DISCH_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx(inv p) * z`) THEN
  REWRITE_TAC[IM_MUL_CX; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; COMPLEX_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ONCE_REWRITE_TAC[REAL_ARITH `inv p * (x:real) = x / p`] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ]);;

let HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_CONSTANT_TERM_PERIOD = prove
 (`!k f p y0.
        continuously_differentiable 2 upper_halfplane f /\
        &0 < p /\
        (!z. z IN upper_halfplane ==> f(z + Cx p) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = Cx(&1 / &4) * f z) /\
        &0 < y0 /\
        (\z. lift(norm(f z) pow 2 / Im z pow 2)) integrable_on
        {z | &0 <= Re z /\ Re z <= p /\ y0 <= Im z}
        ==> !y. &0 < y
                ==> horocycle_coefficient (\z. f(Cx p * z)) (&0) y = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:real`; `Cx(&1 / &4)`; `f:complex->complex`; `p:real`; `y0:real`]
   HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_DILATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:real`; `\z. (f:complex->complex)(Cx p * z)`; `(y0:real) / p`]
   HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_CONSTANT_TERM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[REAL_LT_DIV]);;

let HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_BOUNDED_PERIOD_QUARTER = prove
 (`!k f p y0 y1.
        continuously_differentiable 2 upper_halfplane f /\
        &0 < p /\
        (!z. z IN upper_halfplane ==> f(z + Cx p) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian k f z = Cx(&1 / &4) * f z) /\
        &0 < y0 /\
        (\z. lift(norm(f z) pow 2 / Im z pow 2)) integrable_on
        {z | &0 <= Re z /\ Re z <= p /\ y0 <= Im z} /\
        y0 < y1
        ==> ?B. !z. y1 <= Im z ==> norm(f z) <= B`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_BOUNDED_PERIOD THEN
  MAP_EVERY EXISTS_TAC [`k:real`; `Cx(&1 / &4)`; `p:real`; `y0:real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:real`; `f:complex->complex`; `p:real`; `y0:real`]
    HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_CONSTANT_TERM_PERIOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`&0`; `y:real`; `p:real`] REAL_LT_LMUL_EQ) THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Functions that are automorphic in absolute value for a subgroup of        *)
(* finite index of the modular group: if every translate is, in absolute     *)
(* value, a square integrable eigenfunction with vanishing constant term     *)
(* near the cusp, the function is bounded on the upper half-plane.           *)
(* ------------------------------------------------------------------------- *)

let HYPERBOLIC_LAPLACIAN_AUTOMORPHIC_EIGENFUNCTION_BOUNDED = prove
 (`!k lam (f:complex->real^N) G.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> norm(f(fractional_linear g z)) = norm(f z)) /\
        (!g. g IN group_carrier modular_group
             ==> ?p psi.
                    &0 < p /\
                    continuously_differentiable 2 upper_halfplane psi /\
                    (!z. z IN upper_halfplane ==> psi(z + Cx p) = psi z) /\
                    (!z. z IN upper_halfplane
                         ==> hyperbolic_laplacian k psi z = lam * psi z) /\
                    (\z. lift(norm(psi z) pow 2 / Im z pow 2)) integrable_on
                    {z | &0 <= Re z /\ Re z <= p /\ &1 / &2 <= Im z} /\
                    (!y. &1 / &2 <= p * y
                         ==> horocycle_coefficient
                               (\z. psi(Cx p * z)) (&0) y = Cx(&0)) /\
                    (!z. z IN upper_halfplane
                         ==> norm(psi z) = norm(f(fractional_linear g z))))
        ==> ?B. !z. z IN upper_halfplane ==> norm(f z) <= B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier modular_group
        ==> ?B. !z. &3 / &4 <= Im z
                    ==> norm((f:complex->real^N)(fractional_linear g z)) <= B`
  MP_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:real` (X_CHOOSE_THEN `psi:complex->complex`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`k:real`; `lam:complex`; `psi:complex->complex`; `p:real`;
      `&1 / &2`; `&3 / &4`]
     HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_BOUNDED_PERIOD) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= B ==> y <= B`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "bd") THEN
  MP_TAC(ISPECL [`modular_group`; `G:int^2^2->bool`]
    RIGHT_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rep"))) THEN
  SUBGOAL_THEN `FINITE(r:int^2^2->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`modular_group`; `G:int^2^2->bool`; `r:int^2^2->bool`]
      RIGHT_COSET_REPRESENTATIVES_CARD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "bd" (MP_TAC o
    GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int^2^2->real` (LABEL_TAC "b")) THEN
  EXISTS_TAC `sum r (\x:int^2^2. abs(b x))` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPEC `z:complex` MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:int^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `w = fractional_linear g0 z` THEN
  SUBGOAL_THEN `&3 / &4 <= Im w /\ w IN upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IM_POW2) THEN
    FIRST_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [IN_MODULAR_FUNDAMENTAL_DOMAIN]) THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`Im w`; `&3 / &4`; `Im w`; `&3 / &4`] REAL_LT_MUL2) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REWRITE_TAC[GSYM REAL_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `h = group_inv modular_group g0` THEN
  SUBGOAL_THEN
   `h IN group_carrier modular_group /\ fractional_linear h w = z`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN EXPAND_TAC "w" THEN
    ASM_SIMP_TAC[GROUP_INV; FRACTIONAL_LINEAR_MODULAR_INV];
    ALL_TAC] THEN
  USE_THEN "rep" (MP_TAC o SPEC `h:int^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `(h:int^2^2) IN right_coset modular_group G x` THEN
  REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `x IN group_carrier modular_group /\ g IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; subgroup_of]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(b:int^2^2->real) x` THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `z = fractional_linear g (fractional_linear x w)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`modular_group`; `upper_halfplane`; `fractional_linear`;
        `g:int^2^2`; `x:int^2^2`; `w:complex`] GROUP_ACTION_MUL) THEN
      ASM_REWRITE_TAC[GROUP_ACTION_FRACTIONAL_LINEAR] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
    TRANS_TAC REAL_LE_TRANS `sum {x:int^2^2} (\x. abs(b x))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUM_SING] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_REWRITE_TAC[SING_SUBSET; REAL_ABS_POS]]]);;

let HYPERBOLIC_LAPLACIAN_AUTOMORPHIC_EIGENFUNCTION_BOUNDED_QUARTER = prove
 (`!k (f:complex->real^N) G.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> norm(f(fractional_linear g z)) = norm(f z)) /\
        (!g. g IN group_carrier modular_group
             ==> ?p psi.
                    &0 < p /\
                    continuously_differentiable 2 upper_halfplane psi /\
                    (!z. z IN upper_halfplane ==> psi(z + Cx p) = psi z) /\
                    (!z. z IN upper_halfplane
                         ==> hyperbolic_laplacian k psi z =
                             Cx(&1 / &4) * psi z) /\
                    (\z. lift(norm(psi z) pow 2 / Im z pow 2)) integrable_on
                    {z | &0 <= Re z /\ Re z <= p /\ &1 / &2 <= Im z} /\
                    (!z. z IN upper_halfplane
                         ==> norm(psi z) = norm(f(fractional_linear g z))))
        ==> ?B. !z. z IN upper_halfplane ==> norm(f z) <= B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HYPERBOLIC_LAPLACIAN_AUTOMORPHIC_EIGENFUNCTION_BOUNDED THEN
  MAP_EVERY EXISTS_TAC [`k:real`; `Cx(&1 / &4)`; `G:int^2^2->bool`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `psi:complex->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:real`; `psi:complex->complex`; `p:real`; `&1 / &2`]
    HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_CONSTANT_TERM_PERIOD) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`&0`; `y:real`; `p:real`] REAL_LT_LMUL_EQ) THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REAL_ARITH_TAC);;
