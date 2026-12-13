(* ========================================================================= *)
(* Rankin's estimate for Hecke eigenfunctions on the upper half-plane, by    *)
(* Bessel's inequality on horocycles: for a bounded eigenfunction f of the   *)
(* hyperbolic Laplacian of period 1 that is not identically 0, has no        *)
(* constant term and satisfies the Hecke relations with the eigenvalues a(p) *)
(* at the primes p outside a set s, the sum over these primes of             *)
(* |a(p)|^2 p^(-x) is at most log(1 / (x - 1)) + C for 1 < x < 2. Nothing is *)
(* assumed on the size of the a(p).                                          *)
(*                                                                           *)
(* No new constants. The functions are f:complex->complex on the upper       *)
(* half-plane, c_m(y) is horocycle_coefficient f m y, the Fourier            *)
(* coefficient of f along the line Im z = y (m an integer, y > 0), and the   *)
(* hypotheses on f are written as follows (n real, lam complex):             *)
(*                                                                           *)
(*   (A1) continuously_differentiable 2 upper_halfplane f                    *)
(*   (A2) !z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z                   *)
(*   (A3) !z. z IN upper_halfplane ==> norm(f z) <= M                        *)
(*   (A4) !z. z IN upper_halfplane                                           *)
(*            ==> hyperbolic_laplacian n f z = lam * f z                     *)
(*   (H)  a * f z = (omega * f(Cx(&p) * z) +                                 *)
(*                   vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p)))) /      *)
(*                  Cx(sqrt(&p))            for all z in the half-plane:     *)
(*        the Hecke relation at p with the eigenvalue a and the character    *)
(*        value omega, a p * f = p^(-1/2) (omega p * f(p z) + sum over b     *)
(*        mod p of f((z + b) / p)). For a holomorphic eigenform g of weight  *)
(*        k with character chi, f = y^(k/2) g, a(p) is the eigenvalue of     *)
(*        T_p divided by p^((k-1)/2) and omega = chi.                        *)
(*                                                                           *)
(* Main results:                                                             *)
(*                                                                           *)
(*   HOROCYCLE_COEFFICIENT_DIFFERENTIAL_EQUATION (of                         *)
(*     horocycle_coefficients.ml): under (A1), (A2), (A4) the coefficient    *)
(*     c_m is twice differentiable in y and                                  *)
(*       c_m'' = (4 pi^2 m^2 - 2 pi n m / y - lam / y^2) c_m ;               *)
(*     stated as a system: \t. c_m(drop t) has the derivative d_m(y) at      *)
(*     lift y, and \t. d_m(drop t) has the derivative                        *)
(*     (4 pi^2 m^2 - 2 pi n m / y - lam / y^2) c_m(y) there, where d_m is    *)
(*     the coefficient of the derivative of f in the direction ii.           *)
(*     HOROCYCLE_COEFFICIENT_DIFFERENTIAL_EQUATION_SCALED: for m = sg k,     *)
(*     sg = 1 or -1, k > 0, u(t) = c_m(t / k) solves u'' = q u with          *)
(*       q(t) = 4 pi^2 - 2 pi n sg / t - lam / t^2 ,                         *)
(*     an equation that depends on m only through its sign.                  *)
(*   BOUNDED_SOLUTIONS_DEPENDENT (general): two solutions of u'' = q u on    *)
(*     c < t that are bounded on t0 <= t, where Re q >= 0 (q complex,        *)
(*     bounded on compact subsets of c < t), are linearly dependent; so the  *)
(*     bounded solutions form a space of dimension at most 1.                *)
(*   HOROCYCLE_COEFFICIENT_PROPORTIONAL, HOROCYCLE_COEFFICIENT_FACTORIZATION:*)
(*     under (A1) to (A4), for integers m, m' of the same sign and s, t > 0  *)
(*       c_m(s/|m|) c_m'(t/|m'|) = c_m(t/|m|) c_m'(s/|m'|) ;                 *)
(*     hence there are A and W with c_m(y) = A m * W (int_sgn m) (|m| y)     *)
(*     for all integers m other than 0 and all y > 0.                        *)
(*   HOROCYCLE_COEFFICIENT_MEAN_SQUARE: under (A1) to (A4), for a sign e     *)
(*     (e = &1 or e = -- &1, an integer) and t > 0 there is C with           *)
(*       sum over 1 <= k <= N of k |c_(e k)(t / k)|^2 <= C N  for all N.     *)
(*     In terms of the factorization this is the mean square bound for       *)
(*     lambda(m) = |m|^(1/2) A(m): k |c_(e k)(t / k)|^2 is                   *)
(*     |lambda(e k)|^2 |W(t)|^2.                                             *)
(*   HOROCYCLE_COEFFICIENT_DILATION, HOROCYCLE_COEFFICIENT_CONTRACTION_SUM:  *)
(*     for continuous f and p > 0 the coefficient c_m(y) of f(p z) is        *)
(*     c_(m/p)(p y) of f if p divides m and 0 otherwise (f of period 1),     *)
(*     and that of the sum over b < p of f((z + b) / p) is p c_(p m)(y / p). *)
(*   HOROCYCLE_COEFFICIENT_HECKE: for continuous f of period 1 with (H)      *)
(*     at p (any natural number p > 0, complex numbers a, omega)             *)
(*       a c_m(y) = p^(-1/2) (omega [p | m] c_(m/p)(p y) + p c_(p m)(y/p)).  *)
(*     HOROCYCLE_COEFFICIENT_HECKE_NORMALIZED: for a sign e, t > 0 and       *)
(*     l(k) = k^(1/2) c_(e k)(t / k), k a natural number other than 0,       *)
(*       a l(k) = omega [p | k] l(k / p) + l(p k) ;                          *)
(*     HOROCYCLE_COEFFICIENT_HECKE_COPRIME: if p does not divide k,          *)
(*       p k |c_(e p k)(t / (p k))|^2 = |a|^2 k |c_(e k)(t / k)|^2 ;         *)
(*     HOROCYCLE_COEFFICIENT_HECKE_POWER: if p does not divide k,            *)
(*       l(p^r k) = sig(r) l(k)  for all r,                                  *)
(*     for every sequence sig with sig(0) = 1, sig(1) = a and                *)
(*     sig(r + 2) = a sig(r + 1) - omega sig(r).                             *)
(*   HECKE_EULER_PRODUCT_BOUND_GEN: under (A1) to (A4) and (H) for the       *)
(*     primes p outside a set s (with a p, omega p), if c_m(y) is not 0 for  *)
(*     some integer m other than 0 and some y > 0, there is C such that for  *)
(*     every finite set t of primes outside s that do not divide m,          *)
(*     1 < x < 2, every J:num->num and all sequences sig p with              *)
(*     sig p 0 = 1, sig p 1 = a p and sig p (r + 2) = a p * sig p (r + 1) -  *)
(*     omega p * sig p r, the product over t of the sums over r <= J p of    *)
(*     |sig p r|^2 p^(-r x) is at most C / (x - 1): the products of the      *)
(*     partial sums of the full local factors. Nothing is assumed on the     *)
(*     size of a p or omega p.                                               *)
(*     HECKE_EULER_PRODUCT_BOUND: the case J p = 1, the product over t of    *)
(*     1 + |a p|^2 p^(-x).                                                   *)
(*   HECKE_EIGENFUNCTION_NONZERO_COEFFICIENT: if f is continuous, of period  *)
(*     1, bounded and not identically 0 on the half-plane, s is finite, and  *)
(*     (H) holds for the primes p outside s with |a p| <= B and              *)
(*     |omega p| <= 1, then c_m(y) is not 0 for some integer m other than 0  *)
(*     and some y > 0.                                                       *)
(*     HOROCYCLE_COEFFICIENT_NONZERO_CUSPIDAL: the same conclusion if f is   *)
(*     continuous, of period 1, not identically 0 on the half-plane and      *)
(*     c_0(y) = 0 for all y > 0;                                             *)
(*     HOROCYCLE_COEFFICIENT_NONZERO_HOLOMORPHIC: and if f is holomorphic on *)
(*     the half-plane, of period 1 and not constant there.                   *)
(*   RANKIN_ESTIMATE_GEN: under (A1) to (A4), |omega p| <= 1 and (H) for     *)
(*     the primes p outside s, if c_m(y) is not 0 for some integer m other   *)
(*     than 0 and some y > 0, there is C such that for 1 < x < 2 the series  *)
(*     of the |a p|^2 p^(-x) over the primes p outside s converges and its   *)
(*     sum is at most log(1 / (x - 1)) + C. No bound on the a p is assumed,  *)
(*     and s is any set.                                                     *)
(*     RANKIN_ESTIMATE_CUSPIDAL: the same conclusion if instead f is not     *)
(*     identically 0 on the half-plane and c_0(y) = 0 for all y > 0. A       *)
(*     hypothesis that excludes the constants is needed: the function 1      *)
(*     satisfies (A1) to (A4) with n = 0, lam = 0 and (H) at every prime     *)
(*     with omega p = 1 and a p = (1 + p) / sqrt p, and the series diverges  *)
(*     for x <= 2.                                                           *)
(*   RANKIN_ESTIMATE: the same conclusion under (A1) to (A4), f not          *)
(*     identically 0 on the half-plane, s finite, |a p| <= B, |omega p| <= 1 *)
(*     and (H) for the primes p outside s; here the bound on the a p         *)
(*     excludes the constants (HECKE_EIGENFUNCTION_NONZERO_COEFFICIENT).     *)
(*     RANKIN_ESTIMATE_NONZERO_COEFFICIENT: the same conclusion from         *)
(*     |a p| <= B and a nonzero coefficient c_m(y), m other than 0, with no  *)
(*     hypothesis on omega.                                                  *)
(*   RANKIN_ESTIMATE_HOLOMORPHIC: the case f = y^(k/2) g of a holomorphic g  *)
(*     of period 1 (k real) with y^(k/2) |g| bounded, g not constant on the  *)
(*     half-plane, and lam p g(z) = p^(k-1) chi p g(p z) + (1/p) sum over    *)
(*     b < p of g((z + b) / p) for the primes p outside s, where             *)
(*     |chi p| <= 1: the estimate holds for a p = lam p / p^((k-1)/2), with  *)
(*     no bound on the lam p. (If k is not 0, a g that is not identically 0  *)
(*     is not constant, since a nonzero constant violates the bound.)        *)
(*                                                                           *)
(* General lemmas, in the first sections:                                    *)
(*                                                                           *)
(*   - REAL_CONVEX_BOUNDED_ABOVE_DECREASING (a real function with f'' >= 0   *)
(*     that is bounded above on a <= x is nonincreasing there),              *)
(*     REAL_GRONWALL_EQ_0 (f >= 0 with |f'| <= K f on an interval and a      *)
(*     zero is 0),                                                           *)
(*     LOG_LOWER_BOUND_QUADRATIC (t - t^2/2 <= log(1 + t) for t >= 0),       *)
(*     SUM_RPOW_NEG_LE (the sum of k^(-x) over 1 <= k <= n is at most        *)
(*     x / (x - 1) for x > 1), SUM_ABEL_INEQUALITY (if the partial sums of   *)
(*     b are at most C n and w is nonnegative and nonincreasing, the sum of  *)
(*     b k * w k over 1 <= k <= n is at most C times the sum of w k).        *)
(*   - The equation u'' = q u for u:real^1->complex, as a system u' = v,     *)
(*     v' = q u: LINEAR_ODE_UNIQUE_ZERO (a solution with u = v = 0 at a      *)
(*     point is 0), BOUNDED_SOLUTION_EQ_0 (a solution bounded on t0 <= t,    *)
(*     where Re q >= 0, with a zero at t0 is 0), BOUNDED_SOLUTIONS_DEPENDENT.*)
(*   - HAS_INTEGRAL_DILATION_INTERVAL (the integral of f(r x) over an        *)
(*     interval, r > 0), INTEGRAL_SPLIT_UNIT_INTERVALS (the integral over    *)
(*     [0,n] as the sum of the integrals of the translates over [0,1]), and  *)
(*     for g:real^1->complex continuous and the coefficients                 *)
(*     c(m) = integral over [0,1] of g(x) exp(-2 pi i m x):                  *)
(*     FOURIER_COEFFICIENT_DILATION_UNIT_PERIOD (the coefficient m of        *)
(*     g(p x), g of period 1, is c(m / p) if p divides m and 0 otherwise),   *)
(*     FOURIER_COEFFICIENT_CONTRACTION_SUM_UNIT_PERIOD (the coefficient m    *)
(*     of the sum over b < p of g((x + b) / p) is p c(p m)).                 *)
(*   - INT_SIGN_MUL_NUM, INT_SIGN_MUL_NUM_EXISTS: integers written as e k    *)
(*     with a sign e and a natural number k.                                 *)
(*   - EULER_PRODUCT_LE_PARTIAL_SUM_GEN: for b >= 0 on the natural numbers   *)
(*     with b(p^j k) = c p j * b(k) for j <= J p whenever p in t does not    *)
(*     divide k (k not 0), t a finite set of primes that do not divide k0:   *)
(*     the product over t of the sums over j <= J p of c p j * p^(-j x),     *)
(*     times b(k0) k0^(-x), is at most a partial sum of the series of        *)
(*     b(k) k^(-x). EULER_PRODUCT_LE_PARTIAL_SUM: the case J p = 1, with     *)
(*     b(p k) = c(p) b(k) and the factors 1 + c(p) p^(-x).                   *)
(*   - For complex numbers c, d and a sequence b with b(0) = 1, b(1) = c     *)
(*     and b(r + 2) = c b(r + 1) - d b(r) (the recurrence of                 *)
(*     SERIES_HECKE_RECURRENCE in Multivariate/zeta.ml;                      *)
(*     HECKE_RECURRENCE_EXISTS), and for real x:                             *)
(*     SERIES_HECKE_RECURRENCE_NORM_POW_2 (if the series of the              *)
(*     |b(r)|^2 x^r has the sum g, then D g = 1 - |d|^2 x^2, where           *)
(*     D = 1 - |c|^2 x + (2 Re(c^2 cnj d) - 2 |d|^2) x^2 - |c|^2 |d|^2 x^3   *)
(*     + |d|^4 x^4), HECKE_RECURRENCE_NORM_POW_2_LOWER_BOUND (if x >= 0 and  *)
(*     all partial sums of this series are at most M, then                   *)
(*     (1 - |d|^2 x^2) exp(|c|^2 x - |d|^2 x^2) <= M).                       *)
(*                                                                           *)
(* Method (the estimate is Rankin's, in the form of Deligne and Serre,       *)
(* "Formes modulaires de poids 1", (5.1) and section 8.2, who derive it      *)
(* from the Rankin-Selberg convolution; the route here avoids Eisenstein     *)
(* series and uses no group action, fundamental domain or automorphy).       *)
(* Differentiating under the integral, the equation Delta_n f = lam f and    *)
(* two integrations by parts give the differential equation of c_m           *)
(* (horocycle_coefficients.ml); after the scaling t = |m| y it depends only  *)
(* on the sign of m. For a bounded solution u of u'' = q u the function      *)
(* |u|^2 has the second derivative 2 |u'|^2 + 2 Re q |u|^2 >= 0 where        *)
(* Re q >= 0, so it is convex and bounded, hence nonincreasing; a bounded    *)
(* solution with a zero at t0 therefore vanishes beyond t0, and everywhere   *)
(* by uniqueness (an energy estimate and Gronwall's lemma). So the bounded   *)
(* solutions are proportional: c_m(y) = A(m) W(|m| y). If W is not 0, it     *)
(* is bounded below on some interval [t, r t], r > 1, and Bessel's           *)
(* inequality at the height r t / N bounds the sum of |A(m)|^2 over          *)
(* N / r <= |m| <= N; summing over N, N / r, N / r^2, ... gives the mean     *)
(* square bound, and by partial summation the sum of |lambda(m)|^2 |m|^(-x)  *)
(* is at most 2 C / (x - 1). The Hecke relation on coefficients is a         *)
(* substitution in the integrals; it gives lambda(p^r m) = sig(r) lambda(m)  *)
(* for p not dividing m, with sig(0) = 1, sig(1) = a(p) and                  *)
(* sig(r + 2) = a(p) sig(r + 1) - omega(p) sig(r), so that the product over  *)
(* a finite set of primes of partial sums of the series of the               *)
(* |sig(r)|^2 p^(-r x) is a part of that sum. For T >= 0 the sum P of the    *)
(* series of the |sig(r)|^2 T^r satisfies D P = 1 - |omega|^2 T^2, because   *)
(* the |sig(r)|^2 satisfy a linear recurrence of order 4; and with the       *)
(* roots al, be of X^2 - a X + omega                                         *)
(*   D = (1 - |al|^2 T) (1 - |be|^2 T) |1 - al cnj(be) T|^2                  *)
(*     <= exp(-(|a|^2 T - |omega|^2 T^2))    if |omega| T < 1,               *)
(* by 1 + u <= exp u (if one of the first two factors is negative, the       *)
(* other is not). Hence P >= (1 - |omega|^2 T^2) exp(|a|^2 T -               *)
(* |omega|^2 T^2), which is at least exp(|a|^2 T - 3 T^2) if |omega| <= 1    *)
(* and T <= 1/2. For T = p^(-x) the product of these lower bounds over a     *)
(* finite set of primes is at most C / (x - 1) (one prime at a time), and    *)
(* its logarithm, with the convergence of the sum of p^(-2), gives the       *)
(* estimate. If all c_m with m other than 0 vanish, f depends on y only;     *)
(* then f is 0 if c_0 vanishes as well, a holomorphic f is constant, and in  *)
(* RANKIN_ESTIMATE (H) at a large prime p gives sup |f| <= (3/4) sup |f|.    *)
(* There log(1 + t) >= t - t^2/2 and the bound on a(p) turn the bound for    *)
(* the products of the 1 + |a(p)|^2 p^(-x) into the bound for the sums.      *)
(* ========================================================================= *)

needs "Modular/horocycle_coefficients.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: real functions of one variable, logarithms and sums.      *)
(* ------------------------------------------------------------------------- *)

let REAL_CONVEX_BOUNDED_ABOVE_DECREASING = prove
 (`!f f' f'' a B.
        (!x. a <= x ==> (f has_real_derivative f' x) (atreal x)) /\
        (!x. a <= x ==> (f' has_real_derivative f'' x) (atreal x)) /\
        (!x. a <= x ==> &0 <= f'' x) /\
        (!x. a <= x ==> f x <= B)
        ==> !x y. a <= x /\ x <= y ==> f y <= f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c:real. is_realinterval {x | c <= x}` ASSUME_TAC THENL
   [REWRITE_TAC[is_realinterval; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. a <= x /\ x <= y ==> (f':real->real) x <= f' y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_INCREASING_IMP THEN
    MAP_EVERY EXISTS_TAC [`f'':real->real`; `{x:real | a <= x}`] THEN
    ASM_SIMP_TAC[IN_ELIM_THM; HAS_REAL_DERIVATIVE_ATREAL_WITHIN] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. a <= x ==> (f':real->real) x <= &0` ASSUME_TAC THENL
   [X_GEN_TAC `x0:real` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\y. (f:real->real) y - (f':real->real) x0 * y`;
      `\y. (f':real->real) y - f' (x0:real)`;
      `{x:real | x0 <= x}`; `x0:real`;
      `x0 + (B - (f:real->real) x0) / (f':real->real) x0 + &1`]
     HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; REAL_LE_REFL; NOT_IMP] THEN
    SUBGOAL_THEN `&0 <= (B - (f:real->real) x0) / (f':real->real) x0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_SUB_LE];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          free_in `f:real->real` (concl th) &&
          not(free_in `B:real` (concl th)))) THEN
        ASM_REAL_ARITH_TAC;
        REAL_DIFF_TAC THEN REAL_ARITH_TAC];
      X_GEN_TAC `y:real` THEN DISCH_TAC THEN REWRITE_TAC[REAL_SUB_LE] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o
        SPEC `x0 + (B - (f:real->real) x0) / (f':real->real) x0 + &1` o
        check (fun th -> free_in `B:real` (concl th) &&
                         is_forall(concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `(f':real->real) x0 * (x0 + (B - (f:real->real) x0) / f' x0 + &1) =
        f' x0 * x0 + (B - f x0) + f' x0`
      SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < (f':real->real) x0` THEN CONV_TAC REAL_FIELD;
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\y. --((f:real->real) y)`; `\y. --((f':real->real) y)`;
    `{x:real | a <= x}`; `x:real`; `y:real`]
   HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; HAS_REAL_DERIVATIVE_NEG;
               HAS_REAL_DERIVATIVE_ATREAL_WITHIN; REAL_NEG_GE0] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let REAL_GRONWALL_EQ_0 = prove
 (`!f f' a b c K.
        (!x. x IN real_interval[a,b]
             ==> (f has_real_derivative f' x)
                 (atreal x within real_interval[a,b])) /\
        (!x. x IN real_interval[a,b]
             ==> &0 <= f x /\ abs(f' x) <= K * f x) /\
        c IN real_interval[a,b] /\ f c = &0
        ==> !x. x IN real_interval[a,b] ==> f x = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:real->real) x <= &0`
   (fun th -> ASM_MESON_TAC[th; REAL_LE_ANTISYM]) THEN
  DISJ_CASES_TAC(REAL_ARITH `c <= x \/ x <= c`) THENL
   [MP_TAC(ISPECL
     [`\s. --((f:real->real) s * exp(--(K * s)))`;
      `\s. --((f:real->real) s * (--K * exp(--(K * s))) +
              (f':real->real) s * exp(--(K * s)))`;
      `real_interval[a,b]`; `c:real`; `x:real`]
     HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
    ASM_REWRITE_TAC[IS_REALINTERVAL_INTERVAL; REAL_MUL_LZERO;
                    REAL_NEG_0] THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `s:real` THEN DISCH_TAC THENL
       [MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_WITHIN THEN
        ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
        REAL_DIFF_TAC THEN REAL_ARITH_TAC;
        FIRST_X_ASSUM(MP_TAC o SPEC `s:real` o
          check (fun th -> free_in `K:real` (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        REWRITE_TAC[REAL_RING
         `--(f * --K * e + f' * e):real = (K * f - f') * e`] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
        ASM_REAL_ARITH_TAC];
      REWRITE_TAC[REAL_ARITH `&0 <= --(f * e) <=> f * e <= &0`] THEN
      SIMP_TAC[GSYM REAL_LE_RDIV_EQ; REAL_EXP_POS_LT] THEN
      REWRITE_TAC[real_div; REAL_MUL_LZERO]];
    MP_TAC(ISPECL
     [`\s. (f:real->real) s * exp(K * s)`;
      `\s. (f:real->real) s * (K * exp(K * s)) +
           (f':real->real) s * exp(K * s)`;
      `real_interval[a,b]`; `x:real`; `c:real`]
     HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
    ASM_REWRITE_TAC[IS_REALINTERVAL_INTERVAL; REAL_MUL_LZERO] THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `s:real` THEN DISCH_TAC THENL
       [MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_WITHIN THEN
        ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
        REAL_DIFF_TAC THEN REAL_ARITH_TAC;
        FIRST_X_ASSUM(MP_TAC o SPEC `s:real` o
          check (fun th -> free_in `K:real` (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        REWRITE_TAC[REAL_RING
         `f * K * e + f' * e:real = (K * f + f') * e`] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
        ASM_REAL_ARITH_TAC];
      SIMP_TAC[GSYM REAL_LE_RDIV_EQ; REAL_EXP_POS_LT] THEN
      REWRITE_TAC[real_div; REAL_MUL_LZERO]]]);;

let LOG_LOWER_BOUND_QUADRATIC = prove
 (`!t. &0 <= t ==> t - t pow 2 / &2 <= log(&1 + t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t. log(&1 + t) - (t - t pow 2 / &2)`; `\t. t pow 2 / (&1 + t)`;
    `real_interval[&0,t]`; `&0`; `t:real`]
   HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
  REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
     [X_GEN_TAC `u:real` THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      REAL_DIFF_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&0 <= u` THEN CONV_TAC REAL_FIELD;
      X_GEN_TAC `u:real` THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[REAL_ADD_RID; LOG_1] THEN REAL_ARITH_TAC]);;

let SUM_RPOW_NEG_LE = prove
 (`!x n. &1 < x ==> sum(1..n) (\k. &k rpow (--x)) <= x / (x - &1)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_EQ] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES_LEFT; ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN
  REWRITE_TAC[RPOW_ONE; ARITH] THEN
  MATCH_MP_TAC(REAL_ARITH
   `s <= &1 / (x - &1) /\ &1 + &1 / (x - &1) = x / (x - &1)
    ==> &1 + s <= x / (x - &1)`) THEN
  CONJ_TAC THENL
   [ALL_TAC; UNDISCH_TAC `&1 < x` THEN CONV_TAC REAL_FIELD] THEN
  ASM_CASES_TAC `2 <= n` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[SUM_TRIV_NUMSEG; ARITH_RULE `~(2 <= n) ==> n < 2`] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC] THEN
  MP_TAC(ISPECL
   [`\u. u rpow (--x)`; `\u. u rpow (&1 - x) / (&1 - x)`; `2`; `n:num`]
   REAL_SUM_INTEGRAL_UBOUND_DECREASING) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `u:real` THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MP_TAC(ISPECL [`u:real`; `&1 - x`] HAS_REAL_DERIVATIVE_RPOW) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `inv(&1 - x)` o
        MATCH_MP HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
      REWRITE_TAC[GSYM real_div] THEN MATCH_MP_TAC EQ_IMP THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[REAL_ARITH `&1 - x - &1 = --x`] THEN
      UNDISCH_TAC `&1 < x` THEN CONV_TAC REAL_FIELD;
      MAP_EVERY X_GEN_TAC [`u:real`; `v:real`] THEN STRIP_TAC THEN
      REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[RPOW_ONE] THEN
  MATCH_MP_TAC(REAL_ARITH `g <= b ==> s <= g ==> s <= b`) THEN
  SUBGOAL_THEN `&0 <= &n rpow (&1 - x)` MP_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  SPEC_TAC(`&n rpow (&1 - x)`,`r:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `r / (&1 - x) - &1 / (&1 - x) = &1 / (x - &1) - r / (x - &1)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&1 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> x - y <= x`) THEN
  MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC);;

let SUM_ABEL_INEQUALITY = prove
 (`!b w C.
        (!n. sum(1..n) b <= C * &n) /\
        (!k. &0 <= w k) /\
        (!k. 1 <= k ==> w(k + 1) <= w k)
        ==> !n. sum(1..n) (\k. b k * w k) <= C * sum(1..n) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. sum(1..n) (\k. b k * w k) + (C * &n - sum(1..n) b) * w n
        <= C * sum(1..n) w`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`; ARITH_EQ] THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
    ASM_CASES_TAC `n = 0` THENL
     [UNDISCH_TAC `n = 0` THEN DISCH_THEN SUBST_ALL_TAC THEN
      REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`C * &n - sum(1..n) b`; `(w:num->real)(SUC n)`;
                   `(w:num->real) n`] REAL_LE_LMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_SUB_LE; ADD1] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    POP_ASSUM(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> x + y <= z ==> x <= z`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_SUB_LE]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the linear differential equation u'' = q u, written as    *)
(* the system u' = v, v' = q u for u, v:real^1->complex. Uniqueness, and     *)
(* the bounded solutions where Re q >= 0.                                    *)
(* ------------------------------------------------------------------------- *)

let LINEAR_ODE_UNIQUE_ZERO = prove
 (`!q (u:real^1->complex) u' c t1.
        (!a b. c < a
               ==> ?K. !t. a <= drop t /\ drop t <= b ==> norm(q t) <= K) /\
        (!t. c < drop t
             ==> (u has_vector_derivative u' t) (at t) /\
                 (u' has_vector_derivative q t * u t) (at t)) /\
        c < drop t1 /\ u t1 = Cx(&0) /\ u' t1 = Cx(&0)
        ==> !t. c < drop t ==> u t = Cx(&0)`,
  let lemma = prove
   (`!nu nv nq K.
        &0 <= nu /\ &0 <= nv /\ &0 <= nq /\ nq <= K
        ==> &2 * nu * nv + &2 * nv * nq * nu
            <= (K + &1) * (nu pow 2 + nv pow 2)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&2 * nu * nv <= nu pow 2 + nv pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `nu - nv:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`nq:real`; `K:real`; `&2 * nu * nv`;
                  `(nu:real) pow 2 + nv pow 2`] REAL_LE_MUL2) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS] THEN ASM_REAL_ARITH_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "loc")
   (CONJUNCTS_THEN2 (LABEL_TAC "ode") STRIP_ASSUME_TAC)) THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
  REMOVE_THEN "loc" (MP_TAC o SPECL
   [`min (drop t) (drop t1)`; `max (drop t) (drop t1)`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` (LABEL_TAC "K")) THEN
  MP_TAC(ISPECL
   [`\s. (u:real^1->complex)(lift s) dot u(lift s) +
         (u':real^1->complex)(lift s) dot u'(lift s)`;
    `\s. ((u:real^1->complex)(lift s) dot (u':real^1->complex)(lift s) +
          u'(lift s) dot u(lift s)) +
         (u'(lift s) dot (q(lift s) * u(lift s)) +
          (q(lift s) * u(lift s)) dot u'(lift s))`;
    `min (drop t) (drop t1)`; `max (drop t) (drop t1)`; `drop t1`;
    `K + &1`] REAL_GRONWALL_EQ_0) THEN
  ASM_REWRITE_TAC[LIFT_DROP; IN_REAL_INTERVAL] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; DOT_LZERO; REAL_ADD_LID] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `s:real` THEN STRIP_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      USE_THEN "ode" (MP_TAC o SPEC `lift s`) THEN
      REWRITE_TAC[LIFT_DROP] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`u:real^1->complex`; `u:real^1->complex`;
          `(u':real^1->complex)(lift s)`; `(u':real^1->complex)(lift s)`;
          `lift s`] HAS_REAL_DERIVATIVE_DOT);
        MP_TAC(ISPECL
         [`u':real^1->complex`; `u':real^1->complex`;
          `(q:real^1->complex)(lift s) * (u:real^1->complex)(lift s)`;
          `(q:real^1->complex)(lift s) * (u:real^1->complex)(lift s)`;
          `lift s`] HAS_REAL_DERIVATIVE_DOT)] THEN
      ASM_REWRITE_TAC[LIFT_DROP];
      X_GEN_TAC `s:real` THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM NORM_POW_2] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2];
        ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH
       `!x y. abs a <= x /\ abs b <= x /\ abs c <= y /\ abs d <= y /\
              &2 * x + &2 * y <= z
              ==> abs((a + b) + (c + d)) <= z`) THEN
      MAP_EVERY EXISTS_TAC
       [`norm((u:real^1->complex)(lift s)) *
         norm((u':real^1->complex)(lift s))`;
        `norm((u':real^1->complex)(lift s)) *
         norm((q:real^1->complex)(lift s)) *
         norm((u:real^1->complex)(lift s))`] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[NORM_CAUCHY_SCHWARZ_ABS];
        ONCE_REWRITE_TAC[DOT_SYM] THEN REWRITE_TAC[NORM_CAUCHY_SCHWARZ_ABS];
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM COMPLEX_NORM_MUL] THEN
        REWRITE_TAC[NORM_CAUCHY_SCHWARZ_ABS];
        ONCE_REWRITE_TAC[DOT_SYM] THEN
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM COMPLEX_NORM_MUL] THEN
        REWRITE_TAC[NORM_CAUCHY_SCHWARZ_ABS];
        MATCH_MP_TAC lemma THEN REWRITE_TAC[NORM_POS_LE] THEN
        USE_THEN "K" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LIFT_DROP]];
      REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `drop t`) THEN
    REWRITE_TAC[LIFT_DROP; GSYM NORM_POW_2] THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM NORM_EQ_0] THEN
    SUBGOAL_THEN `norm((u:real^1->complex) t) pow 2 = &0` MP_TAC THENL
     [MP_TAC(SPEC `norm((u':real^1->complex) t)` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `norm((u:real^1->complex) t)` REAL_LE_POW_2) THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ]]]);;

let BOUNDED_SOLUTION_EQ_0 = prove
 (`!q (u:real^1->complex) u' c t0 B.
        (!a b. c < a
               ==> ?K. !t. a <= drop t /\ drop t <= b ==> norm(q t) <= K) /\
        (!t. c < drop t
             ==> (u has_vector_derivative u' t) (at t) /\
                 (u' has_vector_derivative q t * u t) (at t)) /\
        c < drop t0 /\
        (!t. drop t0 <= drop t ==> &0 <= Re(q t)) /\
        (!t. drop t0 <= drop t ==> norm(u t) <= B) /\
        u t0 = Cx(&0)
        ==> !t. c < drop t ==> u t = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "loc")
   (CONJUNCTS_THEN2 (LABEL_TAC "ode") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!t. drop t0 <= drop t ==> (u:real^1->complex) t = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\s. (u:real^1->complex)(lift s) dot u(lift s)`;
      `\s. (u:real^1->complex)(lift s) dot (u':real^1->complex)(lift s) +
           u'(lift s) dot u(lift s)`;
      `\s. ((u:real^1->complex)(lift s) dot
            ((q:real^1->complex)(lift s) * u(lift s)) +
            (u':real^1->complex)(lift s) dot u'(lift s)) +
           (u'(lift s) dot u'(lift s) +
            (q(lift s) * u(lift s)) dot u(lift s))`;
      `drop t0`; `(B:real) pow 2`]
     REAL_CONVEX_BOUNDED_ABOVE_DECREASING) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
      USE_THEN "ode" (MP_TAC o SPEC `lift s`) THEN
      REWRITE_TAC[LIFT_DROP] THEN
      (ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC]) THENL
       [MP_TAC(ISPECL
         [`u:real^1->complex`; `u:real^1->complex`;
          `(u':real^1->complex)(lift s)`; `(u':real^1->complex)(lift s)`;
          `lift s`] HAS_REAL_DERIVATIVE_DOT) THEN
        ASM_REWRITE_TAC[LIFT_DROP];
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THENL
         [MP_TAC(ISPECL
           [`u:real^1->complex`; `u':real^1->complex`;
            `(u':real^1->complex)(lift s)`;
            `(q:real^1->complex)(lift s) * (u:real^1->complex)(lift s)`;
            `lift s`] HAS_REAL_DERIVATIVE_DOT);
          MP_TAC(ISPECL
           [`u':real^1->complex`; `u:real^1->complex`;
            `(q:real^1->complex)(lift s) * (u:real^1->complex)(lift s)`;
            `(u':real^1->complex)(lift s)`;
            `lift s`] HAS_REAL_DERIVATIVE_DOT)] THEN
        ASM_REWRITE_TAC[LIFT_DROP];
        REWRITE_TAC[COMPLEX_DOT_MUL_SELF; GSYM NORM_POW_2] THEN
        MATCH_MP_TAC(REAL_ARITH
         `&0 <= a /\ &0 <= b ==> &0 <= (a + b) + (b + a)`) THEN
        REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL THEN
        REWRITE_TAC[REAL_LE_POW_2] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[LIFT_DROP];
        REWRITE_TAC[GSYM NORM_POW_2] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
        REWRITE_TAC[NORM_POS_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[LIFT_DROP]];
      DISCH_THEN(MP_TAC o SPECL [`drop t0`; `drop t`]) THEN
      ASM_REWRITE_TAC[REAL_LE_REFL; LIFT_DROP] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; DOT_LZERO] THEN
      REWRITE_TAC[GSYM NORM_POW_2; GSYM NORM_EQ_0] THEN DISCH_TAC THEN
      SUBGOAL_THEN `norm((u:real^1->complex) t) pow 2 = &0` MP_TAC THENL
       [MP_TAC(SPEC `norm((u:real^1->complex) t)` REAL_LE_POW_2) THEN
        ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ]]];
    ALL_TAC] THEN
  MATCH_MP_TAC LINEAR_ODE_UNIQUE_ZERO THEN
  MAP_EVERY EXISTS_TAC
   [`q:real^1->complex`; `u':real^1->complex`; `t0 + lift(&1)`] THEN
  USE_THEN "loc" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ode" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[DROP_ADD; LIFT_DROP] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[DROP_ADD; LIFT_DROP] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
    MAP_EVERY EXISTS_TAC [`u:real^1->complex`; `t0 + lift(&1)`] THEN
    CONJ_TAC THENL
     [USE_THEN "ode" (MP_TAC o SPEC `t0 + lift(&1)`) THEN
      REWRITE_TAC[DROP_ADD; LIFT_DROP] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      MAP_EVERY EXISTS_TAC
       [`\x:real^1. (vec 0:complex)`; `{x:real^1 | x$1 > drop t0}`] THEN
      REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; HAS_VECTOR_DERIVATIVE_CONST;
                  IN_ELIM_THM; GSYM drop; DROP_ADD; LIFT_DROP] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_VEC_0] THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]]);;

let BOUNDED_SOLUTIONS_DEPENDENT = prove
 (`!q (u1:real^1->complex) u1' u2 u2' c t0 B.
        (!a b. c < a
               ==> ?K. !t. a <= drop t /\ drop t <= b ==> norm(q t) <= K) /\
        (!t. c < drop t
             ==> (u1 has_vector_derivative u1' t) (at t) /\
                 (u1' has_vector_derivative q t * u1 t) (at t)) /\
        (!t. c < drop t
             ==> (u2 has_vector_derivative u2' t) (at t) /\
                 (u2' has_vector_derivative q t * u2 t) (at t)) /\
        c < drop t0 /\
        (!t. drop t0 <= drop t ==> &0 <= Re(q t)) /\
        (!t. drop t0 <= drop t ==> norm(u1 t) <= B /\ norm(u2 t) <= B)
        ==> ?a b. ~(a = Cx(&0) /\ b = Cx(&0)) /\
                  !t. c < drop t ==> a * u1 t + b * u2 t = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "loc")
   (CONJUNCTS_THEN2 (LABEL_TAC "o1")
     (CONJUNCTS_THEN2 (LABEL_TAC "o2") STRIP_ASSUME_TAC))) THEN
  ASM_CASES_TAC `(u1:real^1->complex) t0 = Cx(&0) /\ u2 t0 = Cx(&0)` THENL
   [MAP_EVERY EXISTS_TAC [`Cx(&1)`; `Cx(&0)`] THEN
    REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    CONJ_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC BOUNDED_SOLUTION_EQ_0 THEN
    MAP_EVERY EXISTS_TAC
     [`q:real^1->complex`; `u1':real^1->complex`; `t0:real^1`; `B:real`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(u2:real^1->complex) t0`; `--((u1:real^1->complex) t0)`] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NEG_EQ_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:real^1->complex`;
    `\t. (u2:real^1->complex) t0 * (u1:real^1->complex) t +
         --(u1 t0) * u2 t`;
    `\t. (u2:real^1->complex) t0 * (u1':real^1->complex) t +
         --((u1:real^1->complex) t0) * (u2':real^1->complex) t`;
    `c:real`; `t0:real^1`;
    `(norm((u2:real^1->complex) t0) + norm((u1:real^1->complex) t0)) * B`]
   BOUNDED_SOLUTION_EQ_0) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    USE_THEN "o1" (MP_TAC o SPEC `t:real^1`) THEN
    USE_THEN "o2" (MP_TAC o SPEC `t:real^1`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN
      ASM_SIMP_TAC[HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL];
      REWRITE_TAC[COMPLEX_RING
       `q * (a * u + b * v):complex = a * q * u + b * q * v`] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN
      ASM_SIMP_TAC[HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL]];
    X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real^1` o
      check (fun th -> free_in `B:real` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm a <= x /\ norm b <= y ==> norm(a + b:complex) <= x + y`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; NORM_NEG] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; NORM_POS_LE];
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: integrals over dilated intervals and over [0,n], and      *)
(* the Fourier coefficients of g(p x) and of the sum of the g((x + b) / p)   *)
(* for a continuous function g on the line.                                  *)
(* ------------------------------------------------------------------------- *)

let HAS_INTEGRAL_DILATION_INTERVAL = prove
 (`!f:real^M->real^N i a b r.
        &0 < r /\ (f has_integral i) (interval[r % a,r % b])
        ==> ((\x. f(r % x)) has_integral (inv(r pow dimindex(:M)) % i))
            (interval[a,b])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:real^M->real^N`; `i:real^N`; `interval[r % a:real^M,r % b]`;
    `r:real`; `vec 0:real^M`] HAS_INTEGRAL_AFFINITY) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ; VECTOR_ADD_RID; VECTOR_MUL_RZERO;
               VECTOR_NEG_0; REAL_ARITH `&0 < r ==> abs r = r`] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r % a:real^M`; `r % b:real^M`; `inv r:real`;
                 `vec 0:real^M`] IMAGE_AFFINITY_INTERVAL) THEN
  REWRITE_TAC[VECTOR_ADD_RID] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; VECTOR_MUL_ASSOC;
               REAL_MUL_LINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[INTERVAL_EQ_EMPTY; VECTOR_MUL_COMPONENT] THEN
  ASM_SIMP_TAC[REAL_LT_LMUL_EQ]);;

let INTEGRAL_SPLIT_UNIT_INTERVALS = prove
 (`!f:real^1->real^N n.
        f integrable_on interval[vec 0,lift(&n)]
        ==> integral (interval[vec 0,lift(&n)]) f =
            vsum {j | j < n}
                 (\j. integral (interval[vec 0,vec 1])
                               (\x. f(x + lift(&j))))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LIFT_NUM; INTEGRAL_REFL; LT; EMPTY_GSPEC; VSUM_CLAUSES];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `{j | j < SUC n} = n INSERT {j | j < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  MP_TAC(ISPECL [`f:real^1->real^N`; `vec 0:real^1`; `lift(&(SUC n))`;
                 `lift(&n)`] INTEGRAL_COMBINE) THEN
  ASM_REWRITE_TAC[LIFT_DROP; DROP_VEC; REAL_POS; REAL_OF_NUM_LE] THEN
  ANTS_TAC THENL [ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  GEN_REWRITE_TAC RAND_CONV [VECTOR_ADD_SYM] THEN BINOP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      INTEGRABLE_SUBINTERVAL)) THEN
    REWRITE_TAC[SUBSET_INTERVAL_1; LIFT_DROP; DROP_VEC; REAL_OF_NUM_LE] THEN
    REWRITE_TAC[REAL_LE_REFL] THEN ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  ONCE_REWRITE_TAC[VECTOR_ADD_SYM] THEN
  REWRITE_TAC[HAS_INTEGRAL_TRANSLATION; GSYM INTERVAL_TRANSLATION] THEN
  REWRITE_TAC[VECTOR_ADD_RID; GSYM LIFT_NUM; GSYM LIFT_ADD;
              REAL_OF_NUM_ADD; ADD1] THEN
  REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    INTEGRABLE_SUBINTERVAL)) THEN
  REWRITE_TAC[SUBSET_INTERVAL_1; LIFT_DROP; DROP_VEC; REAL_OF_NUM_LE;
              GSYM ADD1; REAL_POS] THEN
  REWRITE_TAC[REAL_LE_REFL] THEN ARITH_TAC);;

let FOURIER_COEFFICIENT_DILATION_UNIT_PERIOD = prove
 (`!g p m.
        g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x) /\ ~(p = 0)
        ==> integral (interval[vec 0,vec 1])
              (\x. g(&p % x) *
                   cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                           Cx(drop x)))) =
            if &p divides m
            then integral (interval[vec 0,vec 1])
                   (\x. g x *
                        cexp(--(Cx(&2) * Cx pi * ii *
                                Cx(real_of_int(m div &p)) * Cx(drop x))))
            else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  ABBREV_TAC `w = --(Cx(&2) * Cx pi * ii * Cx(real_of_int m)) / Cx(&p)` THEN
  SUBGOAL_THEN `!j x. (g:real^1->complex)(x + lift(&j)) = g x`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[SPEC `0` LIFT_NUM; VECTOR_ADD_RID] THEN
    GEN_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; LIFT_ADD; VECTOR_ADD_ASSOC] THEN
    ASM_REWRITE_TAC[SPEC `1` LIFT_NUM];
    ALL_TAC] THEN
  ABBREV_TAC `G = \u:real^1. g u * cexp(w * Cx(drop u))` THEN
  SUBGOAL_THEN `(G:real^1->complex) continuous_on (:real^1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_ON_CEXP_CX_DROP; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. (G:real^1->complex) integrable_on interval[a,b]`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. g(&p % x) *
         cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x)))) =
    (\x:real^1. (G:real^1->complex)(&p % x))`
  SUBST1_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:real^1` THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "w" THEN
    REWRITE_TAC[DROP_CMUL; CX_MUL] THEN
    UNDISCH_TAC `~(Cx(&p) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:real^1->complex`;
    `integral (interval[vec 0,lift(&p)]) (G:real^1->complex)`;
    `vec 0:real^1`; `vec 1:real^1`; `&p`]
   HAS_INTEGRAL_DILATION_INTERVAL) THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; DIMINDEX_1; REAL_POW_1] THEN
  SUBGOAL_THEN `&p % vec 1:real^1 = lift(&p)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; DROP_VEC; LIFT_DROP; REAL_MUL_RID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL; REAL_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  ASM_SIMP_TAC[INTEGRAL_SPLIT_UNIT_INTERVALS] THEN
  SUBGOAL_THEN
   `!j x. (G:real^1->complex)(x + lift(&j)) = cexp w pow j * G x`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "G" THEN
    ASM_REWRITE_TAC[DROP_ADD; LIFT_DROP; CX_ADD; COMPLEX_ADD_LDISTRIB;
                    CEXP_ADD; GSYM CEXP_N] THEN
    REWRITE_TAC[SPECL [`Cx(&j)`; `w:complex`] COMPLEX_MUL_SYM] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_COMPLEX_LMUL] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
  MP_TAC(ISPECL [`p:num`; `cexp w`] VSUM_ROOT_UNITY_POWERS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM CEXP_N] THEN EXPAND_TAC "w" THEN
    SUBGOAL_THEN
     `Cx(&p) * --(Cx(&2) * Cx pi * ii * Cx(real_of_int m)) / Cx(&p) =
      --(Cx(&2) * Cx pi * ii * Cx(real_of_int m))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~(Cx(&p) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[CEXP_NEG; CEXP_2PI_II_INT; COMPLEX_INV_1]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `cexp w = Cx(&1) <=> &p divides m` SUBST1_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[CEXP_EQ_1] THEN
    SUBGOAL_THEN
     `--(Cx(&2) * Cx pi * ii * Cx(real_of_int m)) / Cx(&p) =
      ii * Cx(--(&2 * pi * real_of_int m / &p))`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_NEG; CX_MUL; CX_DIV] THEN
      UNDISCH_TAC `~(Cx(&p) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[RE_MUL_II; IM_MUL_II; RE_CX; IM_CX; REAL_NEG_0] THEN
    REWRITE_TAC[GSYM INT_CONG_0_DIVIDES; REAL_INT_CONGRUENCE;
                INT_OF_NUM_EQ; int_of_num_th; REAL_SUB_RZERO] THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `real_of_int m / &p = --n` SUBST1_TAC THENL
       [MP_TAC PI_POS THEN POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD;
        ASM_REWRITE_TAC[INTEGER_NEG]];
      DISCH_TAC THEN EXISTS_TAC `--(real_of_int m / &p)` THEN
      ASM_REWRITE_TAC[INTEGER_NEG] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_CMUL; COMPLEX_MUL_RZERO]] THEN
  SUBGOAL_THEN
   `G = \x:real^1.
          g x * cexp(--(Cx(&2) * Cx pi * ii *
                        Cx(real_of_int(m div &p)) * Cx(drop x)))`
  SUBST1_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:real^1` THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "w" THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
     [GSYM(CONJUNCT1 INT_MUL_DIV_EQ)]) THEN
    DISCH_THEN(MP_TAC o AP_TERM `real_of_int`) THEN
    REWRITE_TAC[int_mul_th; int_of_num_th] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[CX_MUL] THEN
    UNDISCH_TAC `~(Cx(&p) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_CMUL; CX_INV] THEN
  UNDISCH_TAC `~(Cx(&p) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let FOURIER_COEFFICIENT_CONTRACTION_SUM_UNIT_PERIOD = prove
 (`!g p m.
        g continuous_on (:real^1) /\ ~(p = 0)
        ==> integral (interval[vec 0,vec 1])
              (\x. vsum {b | b < p} (\b. g(inv(&p) % (x + lift(&b)))) *
                   cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
                           Cx(drop x)))) =
            Cx(&p) *
            integral (interval[vec 0,vec 1])
              (\x. g x *
                   cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(&p * m)) *
                           Cx(drop x))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0)) /\ &0 < &p` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; REAL_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  ABBREV_TAC
   `H = \u:real^1.
          g u * cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int(&p * m)) *
                        Cx(drop u)))` THEN
  SUBGOAL_THEN `(H:real^1->complex) continuous_on (:real^1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_ON_CEXP_2PI_II_INT; ETA_AX];
    ALL_TAC] THEN
  ABBREV_TAC `K = \u:real^1. (H:real^1->complex)(inv(&p) % u)` THEN
  SUBGOAL_THEN `(K:real^1->complex) continuous_on (:real^1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_ON_COMPOSE) THEN
    SIMP_TAC[CONTINUOUS_ON_CMUL; CONTINUOUS_ON_ID] THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a b. (K:real^1->complex) integrable_on interval[a,b]) /\
    (!b. (\x. (K:real^1->complex)(x + lift(&b))) integrable_on
         interval[vec 0,vec 1]) /\
    (H:real^1->complex) integrable_on interval[vec 0,vec 1]`
  STRIP_ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THENL
     [ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_ON_COMPOSE) THEN
      SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST] THEN
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. vsum {b | b < p} (\b. g(inv(&p) % (x + lift(&b)))) *
         cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x)))) =
    (\x:real^1. vsum {b | b < p} (\b. (K:real^1->complex)(x + lift(&b))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^1` THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN EXPAND_TAC "K" THEN EXPAND_TAC "H" THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    REWRITE_TAC[DROP_CMUL; DROP_ADD; LIFT_DROP; CX_MUL; CX_ADD; CX_INV] THEN
    SUBGOAL_THEN
     `--(Cx(&2) * Cx pi * ii * Cx(real_of_int(&p * m)) *
         inv(Cx(&p)) * (Cx(drop x) + Cx(&b))) =
      --(Cx(&2) * Cx pi * ii * Cx(real_of_int m) * Cx(drop x)) +
      --(Cx(&2) * Cx pi * ii * Cx(real_of_int(m * &b)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
      UNDISCH_TAC `~(Cx(&p) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      REWRITE_TAC[CEXP_ADD; CEXP_NEG; CEXP_2PI_II_INT; COMPLEX_INV_1;
                  COMPLEX_MUL_RID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\b x:real^1. (K:real^1->complex)(x + lift(&b))`;
    `interval[vec 0:real^1,vec 1]`; `{b:num | b < p}`] INTEGRAL_VSUM) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`K:real^1->complex`; `p:num`]
    INTEGRAL_SPLIT_UNIT_INTERVALS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`H:real^1->complex`;
    `integral (interval[vec 0,vec 1]) (H:real^1->complex)`;
    `vec 0:real^1`; `lift(&p)`; `inv(&p)`]
   HAS_INTEGRAL_DILATION_INTERVAL) THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; DIMINDEX_1; REAL_POW_1; REAL_INV_INV] THEN
  SUBGOAL_THEN `inv(&p) % lift(&p) = vec 1:real^1` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; DROP_VEC; LIFT_DROP] THEN
    UNDISCH_TAC `&0 < &p` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL; REAL_LT_INV_EQ] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[COMPLEX_CMUL]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: integers as products of a sign and a natural number, and  *)
(* Euler products over finitely many primes as parts of a Dirichlet series.  *)
(* ------------------------------------------------------------------------- *)

let INT_SIGN_MUL_NUM = prove
 (`!e:int. e = &1 \/ e = -- &1
           ==> (!k. abs(real_of_int(e * &k)) = &k) /\
               (!k k'. e * &k = e * &k' <=> k = k') /\
               (!k k'. 0 < k /\ 0 < k' ==> &0 < (e * &k) * (e * &k')) /\
               (!p k. &p divides e * &k <=> p divides k) /\
               (!p k. &p * (e * &k) = e * &(p * k))`,
  GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_MUL_LNEG; INT_MUL_RNEG; INT_MUL_LID; INT_NEG_MUL2;
                  INT_EQ_NEG2; INT_DIVIDES_RNEG; GSYM num_divides;
                  int_neg_th; int_of_num_th; REAL_ABS_NEG; REAL_ABS_NUM;
                  INT_OF_NUM_EQ; INT_OF_NUM_MUL; INT_OF_NUM_LT; LT_MULT]);;

let INT_SIGN_MUL_NUM_EXISTS = prove
 (`!m:int. ~(m = &0)
           ==> ?e k. (e = &1 \/ e = -- &1) /\ ~(k = 0) /\ m = e * &k`,
  GEN_TAC THEN DISCH_TAC THEN
  DISJ_CASES_TAC(INT_ARITH `&0 <= m \/ &0 <= --m:int`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` ASSUME_TAC o
    GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THENL
   [EXISTS_TAC `&1:int`; EXISTS_TAC `-- &1:int`] THEN
  EXISTS_TAC `k:num` THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  ASM_INT_ARITH_TAC);;

let EULER_PRODUCT_LE_PARTIAL_SUM_GEN = prove
 (`!b c x k0 t J.
        (!k. &0 <= b k) /\ ~(k0 = 0) /\ FINITE t /\
        (!p. p IN t ==> prime p /\ ~(p divides k0)) /\
        (!p j k. p IN t /\ j <= J p /\ ~(k = 0) /\ ~(p divides k)
                 ==> b(p EXP j * k) = c p j * b k)
        ==> ?n. product t
                  (\p. sum(0..J p) (\j. c p j * (&p rpow (--x)) pow j)) *
                b k0 * &k0 rpow (--x)
                <= sum(1..n) (\k. b k * &k rpow (--x))`,
  let lemma = prove
   (`!q i i' j j'.
          prime q /\ ~(q divides j) /\ ~(q divides j') /\
          q EXP i * j = q EXP i' * j'
          ==> i = i' /\ j = j'`,
    GEN_TAC THEN MATCH_MP_TAC WLOG_LE THEN CONJ_TAC THENL
     [MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `i':num`] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST1_TAC o
      GEN_REWRITE_RULE I [LE_EXISTS]) THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `j':num`] THEN
    REWRITE_TAC[EXP_ADD; GSYM MULT_ASSOC] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[EQ_MULT_LCANCEL; EXP_EQ_0] THEN
    ASM_CASES_TAC `e = 0` THEN
    ASM_SIMP_TAC[EXP; MULT_CLAUSES; ADD_CLAUSES] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(q divides q EXP e * j')` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN MATCH_MP_TAC DIVIDES_REXP THEN
    ASM_REWRITE_TAC[DIVIDES_REFL]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
     (LABEL_TAC "mult"))))) THEN
  SUBGOAL_THEN
   `!u. FINITE u
        ==> u SUBSET t
            ==> ?d. FINITE d /\
                    (!j. j IN d
                         ==> ~(j = 0) /\
                             !q. prime q /\ q divides j ==> q IN u) /\
                    product u
                     (\p. sum(0..J p) (\j. c p j * (&p rpow (--x)) pow j)) *
                    b k0 * &k0 rpow (--x) =
                    sum d (\j. b(k0 * j) * &(k0 * j) rpow (--x))`
  (MP_TAC o SPEC `t:num->bool`) THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `{1}` THEN
      REWRITE_TAC[FINITE_SING; IN_SING; PRODUCT_CLAUSES; SUM_SING;
                  MULT_CLAUSES; REAL_MUL_LID; NOT_IN_EMPTY] THEN
      MESON_TAC[DIVIDES_ONE; PRIME_1; ARITH_RULE `~(1 = 0)`];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`q:num`; `u:num->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    STRIP_TAC THEN REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `IMAGE (\z. q EXP (FST z) * SND z) ((0..J q) CROSS (d:num->bool))` THEN
    SUBGOAL_THEN `prime q /\ ~(q divides k0)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN `!j. j IN d ==> ~(q divides j)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_INSERT] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `r:num` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`r:num`; `q EXP i`; `j:num`] PRIME_DIVPROD) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\z:num#num. q EXP (FST z) * SND z`;
      `\j. b(k0 * j) * &(k0 * j) rpow (--x)`;
      `(0..(J:num->num) q) CROSS (d:num->bool)`] SUM_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`q:num`; `p1:num`; `p1':num`; `p2:num`; `p2':num`]
        lemma) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    MP_TAC(ISPECL
     [`0..(J:num->num) q`; `\i:num. (d:num->bool)`;
      `\i j. b(k0 * q EXP i * j) * &(k0 * q EXP i * j) rpow (--x)`]
     SUM_SUM_PRODUCT) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; GSYM CROSS] THEN
    REWRITE_TAC[LAMBDA_PAIR_THM; FST; SND] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[PRODUCT_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_binop `( * ):real->real->real`
        (lhand(concl th)))) THEN
    REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(k0:num) * q EXP i * j = q EXP i * (k0 * j)`
    SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(b:num->real)(q EXP i * k0 * j) = c q i * b(k0 * j)`
    SUBST1_TAC THENL
     [USE_THEN "mult" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MULT_EQ_0] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`q:num`; `k0:num`; `j:num`] PRIME_DIVPROD) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; RPOW_MUL] THEN
    SUBGOAL_THEN `(&q pow i) rpow (--x) = (&q rpow (--x)) pow i`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `&0 < &q` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_LT_IMP_LE;
                   RPOW_POS_LT] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\j:num. k0 * j`; `d:num->bool`] UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\j:num. k0 * j`; `\k. b k * &k rpow (--x)`; `d:num->bool`]
   SUM_IMAGE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[EQ_MULT_LCANCEL]; ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0];
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS]]);;

let EULER_PRODUCT_LE_PARTIAL_SUM = prove
 (`!b c x k0 t.
        (!k. &0 <= b k) /\ ~(k0 = 0) /\ FINITE t /\
        (!p. p IN t ==> prime p /\ ~(p divides k0)) /\
        (!p k. p IN t /\ ~(k = 0) /\ ~(p divides k)
               ==> b(p * k) = c p * b k)
        ==> ?n. product t (\p. &1 + c p * &p rpow (--x)) *
                b k0 * &k0 rpow (--x)
                <= sum(1..n) (\k. b k * &k rpow (--x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`b:num->real`; `\p j. if j = 0 then &1 else (c:num->real) p`;
    `x:real`; `k0:num`; `t:num->bool`; `\p:num. 1`]
   EULER_PRODUCT_LE_PARTIAL_SUM_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:num`; `j:num`; `k:num`] THEN
    REWRITE_TAC[ARITH_RULE `j <= 1 <=> j = 0 \/ j = 1`] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[EXP; EXP_1; MULT_CLAUSES; REAL_MUL_LID; ARITH_EQ];
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
  REWRITE_TAC[ARITH_EQ; real_pow; REAL_POW_1; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: sequences with b(0) = 1, b(1) = c and the recurrence      *)
(* b(r + 2) = c b(r + 1) - d b(r) for complex numbers c and d, as in         *)
(* SERIES_HECKE_RECURRENCE of Multivariate/zeta.ml, and the series of the    *)
(* |b(r)|^2 x^r for real x. Its sum g satisfies                              *)
(* D g = 1 - |d|^2 x^2 with a polynomial D of degree 4 in x: for the roots   *)
(* al, be of X^2 - c X + d, D is the product of 1 - |al|^2 x, 1 - |be|^2 x   *)
(* and |1 - al cnj(be) x|^2. For x >= 0 every upper bound of the partial     *)
(* sums is at least (1 - |d|^2 x^2) exp(|c|^2 x - |d|^2 x^2).                *)
(* ------------------------------------------------------------------------- *)

let HECKE_RECURRENCE_EXISTS = prove
 (`!c d:complex.
        ?b. b 0 = Cx(&1) /\ b 1 = c /\
            (!r. b(r + 2) = c * b(r + 1) - d * b r)`,
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC(prove_general_recursive_function_exists
   `?b. b 0 = Cx(&1) /\ b 1 = c /\
        (!r. b(r + 2) = c * b(r + 1) - d * b r)`));;

let SERIES_HECKE_RECURRENCE_NORM_POW_2 = prove
 (`!b c d x g.
        b 0 = Cx(&1) /\ b 1 = c /\
        (!r. b(r + 2) = c * b(r + 1) - d * b r) /\
        ((\r. norm(b r) pow 2 * x pow r) real_sums g) (from 0)
        ==> (&1 - norm c pow 2 * x +
             (&2 * Re(c pow 2 * cnj d) - &2 * norm d pow 2) * x pow 2 -
             norm c pow 2 * norm d pow 2 * x pow 3 +
             norm d pow 4 * x pow 4) * g =
            &1 - norm d pow 2 * x pow 2`,
  let lemma1 = prove
   (`!b c d.
          (!r. b(r + 2) = c * b(r + 1) - d * b r)
          ==> !r. norm(b(r + 4)) pow 2 =
                  norm c pow 2 * norm(b(r + 3)) pow 2 -
                  (&2 * Re(c pow 2 * cnj d) - &2 * norm d pow 2) *
                  norm(b(r + 2)) pow 2 +
                  (norm c pow 2 * norm d pow 2) * norm(b(r + 1)) pow 2 -
                  (norm d pow 2) pow 2 * norm(b r:complex) pow 2`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `r:num` THEN
    SUBGOAL_THEN
     `(b:num->complex)(r + 4) = c * b(r + 3) - d * b(r + 2) /\
      b(r + 3) = c * b(r + 2) - d * b(r + 1)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `r + 2`);
        FIRST_X_ASSUM(MP_TAC o SPEC `r + 1`)] THEN
      REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_SUB; CX_MUL; CX_POW;
                COMPLEX_NORM_POW_2; CX_RE_CNJ] THEN
    REWRITE_TAC[CNJ_SUB; CNJ_MUL; CNJ_POW; CNJ_CNJ] THEN
    REWRITE_TAC[COMPLEX_FIELD `Cx(&2) * z / Cx(&2) = z`] THEN
    CONV_TAC COMPLEX_RING) in
  let lemma2 = prove
   (`!b c d x.
          b 0 = Cx(&1) /\ b 1 = c /\
          (!r. b(r + 2) = c * b(r + 1) - d * b r)
          ==> (\n. sum(0..n + 4) (\r. norm(b r) pow 2 * x pow r) -
                   (norm c pow 2 * x) *
                   sum(0..n + 3) (\r. norm(b r) pow 2 * x pow r) +
                   ((&2 * Re(c pow 2 * cnj d) - &2 * norm d pow 2) *
                    x pow 2) *
                   sum(0..n + 2) (\r. norm(b r) pow 2 * x pow r) -
                   (norm c pow 2 * norm d pow 2 * x pow 3) *
                   sum(0..n + 1) (\r. norm(b r) pow 2 * x pow r) +
                   ((norm d pow 2) pow 2 * x pow 4) *
                   sum(0..n) (\r. norm(b r) pow 2 * x pow r)) =
              (\n. &1 - norm d pow 2 * (x:real) pow 2)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "rec"))) THEN
    USE_THEN "rec" (LABEL_TAC "rec4" o MATCH_MP lemma1) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN MATCH_MP_TAC num_INDUCTION THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN
      CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
      SUBGOAL_THEN
       `(b:num->complex) 2 = c * c - d /\
        b 3 = c * (c * c - d) - d * c /\
        b 4 = c * (c * (c * c - d) - d * c) - d * (c * c - d)`
      STRIP_ASSUME_TAC THENL
       [USE_THEN "rec" (fun th ->
          MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `1` th) THEN
          MP_TAC(SPEC `0` th)) THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN
        REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th]));
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_SUB; CX_MUL; CX_POW;
                  COMPLEX_NORM_POW_2; CX_RE_CNJ] THEN
      REWRITE_TAC[CNJ_SUB; CNJ_MUL; CNJ_POW; CNJ_CNJ; CNJ_CX] THEN
      REWRITE_TAC[COMPLEX_FIELD `Cx(&2) * z / Cx(&2) = z`] THEN
      CONV_TAC COMPLEX_RING;
      X_GEN_TAC `n:num` THEN
      USE_THEN "rec4" (MP_TAC o SPEC `SUC n`) THEN
      REWRITE_TAC[ADD_CLAUSES; SUM_CLAUSES_NUMSEG; LE_0; real_pow;
                  REAL_POW_ADD] THEN
      CONV_TAC REAL_RING]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[real_sums; FROM_INTER_NUMSEG] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONV_RULE(DEPTH_CONV BETA_CONV) o
    MATCH_MP REAL_SEQ_OFFSET) THEN
  SUBGOAL_THEN `norm(d:complex) pow 4 = (norm d pow 2) pow 2` SUBST1_TAC
  THENL [REWRITE_TAC[REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV;
         ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC `\n:num. &1 - norm(d:complex) pow 2 * (x:real) pow 2` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; REALLIM_CONST] THEN
  MP_TAC(ISPECL [`b:num->complex`; `c:complex`; `d:complex`; `x:real`]
    lemma2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `(&1 - norm c pow 2 * x +
     (&2 * Re(c pow 2 * cnj d) - &2 * norm d pow 2) * x pow 2 -
     norm c pow 2 * norm d pow 2 * x pow 3 +
     (norm d pow 2) pow 2 * x pow 4) * g =
    g - (norm c pow 2 * x) * g +
    ((&2 * Re(c pow 2 * cnj d) - &2 * norm d pow 2) * x pow 2) * g -
    (norm c pow 2 * norm d pow 2 * x pow 3) * g +
    ((norm d pow 2) pow 2 * x pow 4) * (g:real)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT((MATCH_MP_TAC REALLIM_ADD ORELSE MATCH_MP_TAC REALLIM_SUB) THEN
         CONJ_TAC) THEN
  TRY(MATCH_MP_TAC REALLIM_LMUL) THEN ASM_REWRITE_TAC[]);;

let HECKE_RECURRENCE_NORM_POW_2_LOWER_BOUND = prove
 (`!b c d x M.
        b 0 = Cx(&1) /\ b 1 = c /\
        (!r. b(r + 2) = c * b(r + 1) - d * b r) /\
        &0 <= x /\
        (!n. sum(0..n) (\r. norm(b r) pow 2 * x pow r) <= M)
        ==> (&1 - norm d pow 2 * x pow 2) *
            exp(norm c pow 2 * x - norm d pow 2 * x pow 2) <= M`,
  let lemma1 = prove
   (`!u v w. &0 <= u /\ &0 <= v /\ u * v < &1 /\ &0 <= &1 - w + u * v
             ==> (&1 - u) * (&1 - v) * (&1 - w + u * v)
                 <= exp(--(u + v + w - u * v))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `exp(--(u + v + w - u * v)) = exp(--u) * exp(--v) * exp(--w + u * v)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `--u:real` REAL_EXP_LE_X) THEN
    MP_TAC(SPEC `--v:real` REAL_EXP_LE_X) THEN
    MP_TAC(SPEC `--w + u * v:real` REAL_EXP_LE_X) THEN
    REPEAT DISCH_TAC THEN
    ASM_CASES_TAC `u <= &1 /\ v <= &1` THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&0` THEN CONJ_TAC THENL
     [ALL_TAC;
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      REWRITE_TAC[REAL_EXP_POS_LE]] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= --x * y ==> x * y <= &0`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH
     `--((&1 - u) * (&1 - v)) = (u - &1) * (&1 - v)`] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (REAL_ARITH
     `~(u <= &1 /\ v <= &1) ==> &1 < u \/ &1 < v`))
    THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN
      MP_TAC(SPECL [`u:real`; `&1`; `v:real`] REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH
       `(u - &1) * (&1 - v) = (&1 - u) * (v - &1)`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      MP_TAC(SPECL [`v:real`; `&1`; `u:real`] REAL_LE_LMUL) THEN
      ASM_REAL_ARITH_TAC]) in
  let lemma2 = prove
   (`!c d x.
          &0 <= x /\ norm d pow 2 * x pow 2 < &1
          ==> &1 - norm c pow 2 * x +
              (&2 * Re(c pow 2 * cnj d) - &2 * norm d pow 2) * x pow 2 -
              norm c pow 2 * norm d pow 2 * x pow 3 +
              norm d pow 4 * x pow 4
              <= exp(--(norm c pow 2 * x - norm d pow 2 * x pow 2))`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `?al be. al + be = c /\ al * be = d:complex`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `(c + csqrt(c pow 2 - Cx(&4) * d)) / Cx(&2)` THEN
      EXISTS_TAC `(c - csqrt(c pow 2 - Cx(&4) * d)) / Cx(&2)` THEN
      MP_TAC(SPEC `c pow 2 - Cx(&4) * d` CSQRT) THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
    SUBGOAL_THEN
     `norm(al + be) pow 2 =
      norm al pow 2 + norm be pow 2 + &2 * Re(al * cnj be) /\
      norm(al * be) pow 2 = norm al pow 2 * norm be pow 2 /\
      norm(al * be) pow 4 = (norm al pow 2 * norm be pow 2) pow 2 /\
      &2 * Re((al + be) pow 2 * cnj(al * be)) =
      (norm al pow 2 + norm be pow 2) * &2 * Re(al * cnj be) +
      &4 * norm al pow 2 * norm be pow 2`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[COMPLEX_NORM_MUL; REAL_POW_MUL; REAL_POW_POW] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[GSYM REAL_POW_MUL; GSYM COMPLEX_NORM_MUL] THEN
      REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_SUB; CX_MUL; CX_POW;
                  COMPLEX_NORM_POW_2; CX_RE_CNJ] THEN
      REWRITE_TAC[CNJ_ADD; CNJ_SUB; CNJ_MUL; CNJ_POW; CNJ_CNJ] THEN
      REWRITE_TAC[COMPLEX_FIELD `Cx(&2) * z / Cx(&2) = z`] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&0 <= &1 - (&2 * Re(al * cnj be)) * x +
            (norm al pow 2 * x) * (norm be pow 2 * x)`
    ASSUME_TAC THENL
     [MP_TAC(SPEC `norm(Cx(&1) - Cx x * al * cnj be)` REAL_LE_POW_2) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_SUB; CX_MUL; CX_POW;
                  COMPLEX_NORM_POW_2; CX_RE_CNJ] THEN
      REWRITE_TAC[CNJ_ADD; CNJ_SUB; CNJ_MUL; CNJ_POW; CNJ_CNJ; CNJ_CX] THEN
      REWRITE_TAC[COMPLEX_FIELD `Cx(&2) * z / Cx(&2) = z`] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL
     [`norm(al:complex) pow 2 * x`; `norm(be:complex) pow 2 * x`;
      `(&2 * Re(al * cnj be)) * x`] lemma1) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
        POP_ASSUM MP_TAC THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `x = x' /\ y = y' ==> x <= y ==> x' <= y'`) THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; AP_TERM_TAC THEN REAL_ARITH_TAC]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "bd"))))) THEN
  ABBREV_TAC `sm = \n. sum(0..n) (\r. norm((b:num->complex) r) pow 2 *
                                      (x:real) pow r)` THEN
  SUBGOAL_THEN `!n:num. (sm:num->real) n <= M` (LABEL_TAC "bd'") THENL
   [EXPAND_TAC "sm" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(sm:num->real) 0 = &1` ASSUME_TAC THENL
   [EXPAND_TAC "sm" THEN
    ASM_REWRITE_TAC[SUM_SING_NUMSEG; COMPLEX_NORM_CX; REAL_ABS_NUM;
                    real_pow] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `!m n. m <= n ==> (sm:num->real) m <= sm n` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "sm" THEN
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; SUBSET_NUMSEG; LE_REFL] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_POW_2; REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n:num. &1 <= (sm:num->real) n` ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `n:num`]) THEN
    ASM_REWRITE_TAC[LE_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `norm(d:complex) pow 2 * x pow 2 < &1` THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&0` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= --x * y ==> x * y <= &0`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      ASM_REAL_ARITH_TAC;
      USE_THEN "bd'" (MP_TAC o SPEC `0`) THEN ASM_REAL_ARITH_TAC]] THEN
  MP_TAC(ISPECL [`sm:num->real`; `M:real`] CONVERGENT_BOUNDED_MONOTONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&1 <= s /\ s <= M ==> abs s <= M`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:real`) THEN
  SUBGOAL_THEN `&1 <= g /\ g <= M` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND);
      MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UBOUND)] THEN
    EXISTS_TAC `sm:num->real` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`b:num->complex`; `c:complex`; `d:complex`; `x:real`; `g:real`]
   SERIES_HECKE_RECURRENCE_NORM_POW_2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[real_sums; FROM_INTER_NUMSEG] THEN
    UNDISCH_TAC `((sm:num->real) ---> g) sequentially` THEN
    EXPAND_TAC "sm" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:complex`; `d:complex`; `x:real`] lemma2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `exp(norm c pow 2 * x - norm d pow 2 * x pow 2) =
    inv(exp(--(norm(c:complex) pow 2 * x - norm(d:complex) pow 2 *
               x pow 2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_NEG; REAL_NEG_NEG]; ALL_TAC] THEN
  MP_TAC(SPEC `--(norm(c:complex) pow 2 * x - norm(d:complex) pow 2 *
                  x pow 2)` REAL_EXP_POS_LT) THEN
  SPEC_TAC(`exp(--(norm(c:complex) pow 2 * x - norm(d:complex) pow 2 *
                   x pow 2))`,`ee:real`) THEN
  SPEC_TAC(`&1 - norm c pow 2 * x +
            (&2 * Re(c pow 2 * cnj d) - &2 * norm d pow 2) * x pow 2 -
            norm c pow 2 * norm d pow 2 * x pow 3 +
            norm d pow 4 * x pow 4`,`dd:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `g:real` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Supplements to horocycle_coefficients.ml: the coefficients of f(p z) and  *)
(* of the sum over b < p of f((z + b) / p).                                  *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_DILATION = prove
 (`!f p m y.
        f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        ~(p = 0) /\ &0 < y
        ==> horocycle_coefficient (\z. f(Cx(&p) * z)) m y =
            if &p divides m
            then horocycle_coefficient f (m div &p) (&p * y)
            else Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[horocycle_coefficient] THEN
  SUBGOAL_THEN `&0 < &p * y` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:real^1. (f:complex->complex)(Cx(drop x) + ii * Cx(&p * y))`;
    `p:num`; `m:int`] FOURIER_COEFFICIENT_DILATION_UNIT_PERIOD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_HOROCYCLE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC HOROCYCLE_PERIODIC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN ABS_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[DROP_CMUL; CX_MUL] THEN CONV_TAC COMPLEX_RING);;

let HOROCYCLE_COEFFICIENT_CONTRACTION_SUM = prove
 (`!f p m y.
        f continuous_on upper_halfplane /\ ~(p = 0) /\ &0 < y
        ==> horocycle_coefficient
              (\z. vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p)))) m y =
            Cx(&p) * horocycle_coefficient f (&p * m) (y / &p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[horocycle_coefficient] THEN
  SUBGOAL_THEN `&0 < y / &p /\ ~(Cx(&p) = Cx(&0))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; LT_NZ; CX_INJ;
                 REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:real^1. (f:complex->complex)(Cx(drop x) + ii * Cx(y / &p))`;
    `p:num`; `m:int`] FOURIER_COEFFICIENT_CONTRACTION_SUM_UNIT_PERIOD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_HOROCYCLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN ABS_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `b:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  REWRITE_TAC[DROP_CMUL; DROP_ADD; LIFT_DROP; CX_MUL; CX_ADD; CX_INV;
              CX_DIV] THEN
  UNDISCH_TAC `~(Cx(&p) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The differential equation of the coefficients of an eigenfunction of the  *)
(* hyperbolic Laplacian (HOROCYCLE_COEFFICIENT_DIFFERENTIAL_EQUATION of      *)
(* horocycle_coefficients.ml) after scaling, and the factorization           *)
(* c_m(y) = A(m) W(|m| y) of the coefficients.                               *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_DIFFERENTIAL_EQUATION_SCALED = prove
 (`!n lam f m k sg t.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian n f z = lam * f z) /\
        &0 < k /\ real_of_int m = sg * k /\ abs sg = &1 /\ &0 < drop t
        ==> ((\t. horocycle_coefficient f m (drop t / k))
             has_vector_derivative
             Cx(inv k) *
             horocycle_coefficient (\z. frechet_derivative f (at z) ii)
                                   m (drop t / k)) (at t) /\
            ((\t. Cx(inv k) *
                  horocycle_coefficient (\z. frechet_derivative f (at z) ii)
                                        m (drop t / k))
             has_vector_derivative
             (Cx(&4 * pi pow 2 - &2 * pi * n * sg / drop t) -
              lam / Cx(drop t pow 2)) *
             horocycle_coefficient f m (drop t / k)) (at t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`n:real`; `lam:complex`; `f:complex->complex`; `m:int`; `drop t / k`]
   HOROCYCLE_COEFFICIENT_DIFFERENTIAL_EQUATION) THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((\t:real^1. lift(drop t / k)) has_vector_derivative lift(inv k)) (at t)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\x:real^1. x`; `vec 1:real^1`; `at (t:real^1)`; `inv(k:real)`]
     HAS_VECTOR_DERIVATIVE_CMUL) THEN
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN
      GEN_TAC THEN REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP; DROP_VEC] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\t:real^1. lift(drop t / k)`;
      `\t:real^1. horocycle_coefficient f m (drop t)`;
      `lift(inv k)`;
      `horocycle_coefficient (\z. frechet_derivative f (at z) ii)
                             m (drop t / k)`;
      `t:real^1`] VECTOR_DIFF_CHAIN_AT) THEN
    ASM_REWRITE_TAC[o_DEF; LIFT_DROP; COMPLEX_CMUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real^1. lift(drop t / k)`;
    `\t:real^1. horocycle_coefficient
                  (\z. frechet_derivative f (at z) ii) m (drop t)`;
    `lift(inv k)`;
    `(Cx(&4 * pi pow 2 * real_of_int m pow 2 -
         &2 * pi * n * real_of_int m / (drop t / k)) -
      lam / Cx((drop t / k) pow 2)) *
     horocycle_coefficient f m (drop t / k)`;
    `t:real^1`] VECTOR_DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[o_DEF; LIFT_DROP; COMPLEX_CMUL] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(inv k)` o
    MATCH_MP HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `real_of_int m = sg * k` THEN DISCH_THEN SUBST1_TAC THEN
  SPEC_TAC(`horocycle_coefficient f (m:int) (drop t / k)`,`c:complex`) THEN
  GEN_TAC THEN
  REWRITE_TAC[CX_SUB; CX_MUL; CX_DIV; CX_POW; CX_INV] THEN
  SUBGOAL_THEN `~(Cx k = Cx(&0)) /\ ~(Cx(drop t) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (REAL_ARITH
   `abs sg = &1 ==> sg = &1 \/ sg = -- &1`)) THEN
  REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_FIELD);;

let HOROCYCLE_COEFFICIENT_PROPORTIONAL = prove
 (`!n lam f B (m:int) m' s t.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane ==> norm(f z) <= B) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian n f z = lam * f z) /\
        &0 < m * m' /\ &0 < s /\ &0 < t
        ==> horocycle_coefficient f m (s / abs(real_of_int m)) *
            horocycle_coefficient f m' (t / abs(real_of_int m')) =
            horocycle_coefficient f m (t / abs(real_of_int m)) *
            horocycle_coefficient f m' (s / abs(real_of_int m'))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[int_lt; int_mul_th; int_of_num_th] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?sg. abs sg = &1 /\
         real_of_int m = sg * abs(real_of_int m) /\
         real_of_int m' = sg * abs(real_of_int m') /\
         &0 < abs(real_of_int m) /\ &0 < abs(real_of_int m')`
  MP_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o GEN_REWRITE_RULE I [REAL_MUL_POS_LT]) THENL
     [EXISTS_TAC `&1`; EXISTS_TAC `-- &1`] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `k = abs(real_of_int m)` THEN
  ABBREV_TAC `k' = abs(real_of_int m')` THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!j y. &0 < y ==> norm(horocycle_coefficient f j y) <= B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOROCYCLE_COEFFICIENT_BOUND THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_ADD; IM_CX; IM_MUL_II;
                RE_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real^1. Cx(&4 * pi pow 2 - &2 * pi * n * sg / drop t) -
                lam / Cx(drop t pow 2)`;
    `\t:real^1. horocycle_coefficient f m (drop t / k)`;
    `\t:real^1. Cx(inv k) *
                horocycle_coefficient (\z. frechet_derivative f (at z) ii)
                                      m (drop t / k)`;
    `\t:real^1. horocycle_coefficient f m' (drop t / k')`;
    `\t:real^1. Cx(inv k') *
                horocycle_coefficient (\z. frechet_derivative f (at z) ii)
                                      m' (drop t / k')`;
    `&0`; `lift(&1 + abs n + norm(lam:complex))`; `B:real`]
   BOUNDED_SOLUTIONS_DEPENDENT) THEN
  REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN DISCH_TAC THEN
      EXISTS_TAC `(&4 * pi pow 2 + (&2 * pi * abs n) * inv a) +
                  norm(lam:complex) * inv(a pow 2)` THEN
      X_GEN_TAC `u:real^1` THEN STRIP_TAC THEN
      MATCH_MP_TAC(NORM_ARITH
       `!x y:complex.
          norm x <= a /\ norm y <= b ==> norm(x - y) <= a + b`) THEN
      REWRITE_TAC[COMPLEX_NORM_CX; COMPLEX_NORM_DIV; REAL_ABS_POW] THEN
      SUBGOAL_THEN `&0 < drop u` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH
         `&0 <= x /\ abs y <= c ==> abs(x - y) <= x + c`) THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
          REWRITE_TAC[REAL_LE_POW_2];
          ALL_TAC] THEN
        REWRITE_TAC[real_div; REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_INV] THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; PI_POS] THEN
        REWRITE_TAC[REAL_MUL_LID; GSYM REAL_MUL_ASSOC] THEN
        REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [REWRITE_TAC[REAL_POS; REAL_ABS_POS; PI_POS_LE]; ALL_TAC]) THEN
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
        ASM_SIMP_TAC[REAL_POW_LT] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
        ASM_REAL_ARITH_TAC];
      X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`n:real`; `lam:complex`; `f:complex->complex`;
                     `m:int`; `k:real`; `sg:real`; `u:real^1`]
        HOROCYCLE_COEFFICIENT_DIFFERENTIAL_EQUATION_SCALED) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`n:real`; `lam:complex`; `f:complex->complex`;
                     `m':int`; `k':real`; `sg:real`; `u:real^1`]
        HOROCYCLE_COEFFICIENT_DIFFERENTIAL_EQUATION_SCALED) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPEC `lam:complex` NORM_POS_LE) THEN REAL_ARITH_TAC;
      X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN
      REWRITE_TAC[RE_SUB; RE_CX; RE_DIV_CX] THEN
      SUBGOAL_THEN `&1 <= drop u /\ abs n <= drop u /\
                    norm(lam:complex) <= drop u`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPEC `lam:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `abs(n * sg / drop u) <= &1 /\
                    abs(Re lam / drop u pow 2) <= &1`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_POW] THEN
        ASM_SIMP_TAC[REAL_ARITH `&1 <= x ==> abs x = x`] THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_POW_LT;
                     REAL_ARITH `&1 <= x ==> &0 < x`;
                     REAL_ARITH `a * &1 / b = a / b`] THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(ISPEC `lam:complex` COMPLEX_NORM_GE_RE_IM) THEN
        MP_TAC(ISPECL [`1`; `2`; `drop u`] REAL_POW_MONO) THEN
        REWRITE_TAC[REAL_POW_1; ARITH] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `pi * n * sg / drop u <= pi * &1 /\ pi * &1 <= pi * pi`
      MP_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        REWRITE_TAC[PI_POS_LE] THEN MP_TAC PI_APPROX_32 THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC PI_APPROX_32 THEN REWRITE_TAC[REAL_POW_2] THEN
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN CONJ_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `lam:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:complex` (X_CHOOSE_THEN `b:complex`
   (CONJUNCTS_THEN2 MP_TAC (fun th ->
      MP_TAC(SPEC `lift t` th) THEN MP_TAC(SPEC `lift s` th))))) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN
  SPEC_TAC(`horocycle_coefficient f (m:int) (s / k)`,`x1:complex`) THEN
  SPEC_TAC(`horocycle_coefficient f (m':int) (s / k')`,`y1:complex`) THEN
  SPEC_TAC(`horocycle_coefficient f (m:int) (t / k)`,`x2:complex`) THEN
  SPEC_TAC(`horocycle_coefficient f (m':int) (t / k')`,`y2:complex`) THEN
  CONV_TAC COMPLEX_RING);;

let HOROCYCLE_COEFFICIENT_FACTORIZATION = prove
 (`!n lam f B.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane ==> norm(f z) <= B) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian n f z = lam * f z)
        ==> ?A W. !m y. ~(m = &0) /\ &0 < y
                        ==> horocycle_coefficient f m y =
                            A m * W (int_sgn m) (abs(real_of_int m) * y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?M Y. !sg:int.
        (?m1 t1. int_sgn m1 = sg /\ &0 < t1 /\
                 ~(horocycle_coefficient f m1 (t1 / abs(real_of_int m1)) =
                   Cx(&0)))
        ==> int_sgn(M sg) = sg /\ &0 < Y sg /\
            ~(horocycle_coefficient f (M sg)
                (Y sg / abs(real_of_int(M sg))) = Cx(&0))`
  (X_CHOOSE_THEN `M:int->int` (X_CHOOSE_THEN `Y:int->real` ASSUME_TAC))
  THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM]; ALL_TAC] THEN
  EXISTS_TAC
   `\m:int. if ?m1 t1. int_sgn m1 = int_sgn m /\ &0 < t1 /\
                       ~(horocycle_coefficient f m1
                           (t1 / abs(real_of_int m1)) = Cx(&0))
            then horocycle_coefficient f m
                   (Y(int_sgn m) / abs(real_of_int m)) /
                 horocycle_coefficient f (M(int_sgn m))
                   (Y(int_sgn m) / abs(real_of_int(M(int_sgn m))))
            else Cx(&0)` THEN
  EXISTS_TAC
   `\sg t. horocycle_coefficient f ((M:int->int) sg)
             (t / abs(real_of_int(M sg)))` THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `y:real`] THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < abs(real_of_int m)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_ABS_NZ] THEN
    UNDISCH_TAC `~(m:int = &0)` THEN
    REWRITE_TAC[int_eq; int_of_num_th];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abs(real_of_int m) * y) / abs(real_of_int m) = y`
  ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < abs(real_of_int m)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `int_sgn m`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`n:real`; `lam:complex`; `f:complex->complex`; `B:real`; `m:int`;
      `(M:int->int)(int_sgn m)`; `abs(real_of_int m) * y`;
      `(Y:int->real)(int_sgn m)`] HOROCYCLE_COEFFICIENT_PROPORTIONAL) THEN
    ASM_SIMP_TAC[REAL_LT_MUL] THEN ANTS_TAC THENL
     [ONCE_REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 INT_SGN_INEQS))] THEN
      ASM_REWRITE_TAC[INT_SGN_MUL] THEN
      MP_TAC(SPEC `m:int` INT_SGN_CASES) THEN
      REWRITE_TAC[CONJUNCT1 INT_SGN_EQ] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    UNDISCH_TAC
     `~(horocycle_coefficient f ((M:int->int)(int_sgn m))
         (Y(int_sgn m) / abs(real_of_int(M(int_sgn m)))) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:int`; `abs(real_of_int m) * y`] o
      REWRITE_RULE[NOT_EXISTS_THM] o check (is_neg o concl)) THEN
    ASM_SIMP_TAC[REAL_LT_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The mean square of the coefficients along a hyperbola |m| y = t.          *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_MEAN_SQUARE = prove
 (`!n lam f B e t.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane ==> norm(f z) <= B) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian n f z = lam * f z) /\
        (e = &1 \/ e = -- &1) /\ &0 < t
        ==> ?C. !N. sum(1..N)
                      (\k. &k * norm(horocycle_coefficient f (e * &k)
                                       (t / &k)) pow 2)
                    <= C * &N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (STRIP_ASSUME_TAC o MATCH_MP INT_SIGN_MUL_NUM)) THEN
  SUBGOAL_THEN `(f:complex->complex) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k k0 s u.
        0 < k /\ 0 < k0 /\ &0 < s /\ &0 < u
        ==> horocycle_coefficient f (e * &k) (s / &k) *
            horocycle_coefficient f (e * &k0) (u / &k0) =
            horocycle_coefficient f (e * &k) (u / &k) *
            horocycle_coefficient f (e * &k0) (s / &k0)`
  (LABEL_TAC "prop") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`n:real`; `lam:complex`; `f:complex->complex`; `B:real`;
      `e * &k:int`; `e * &k0:int`; `s:real`; `u:real`]
     HOROCYCLE_COEFFICIENT_PROPORTIONAL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y a b. &0 < y
            ==> sum(a..b) (\k. norm(horocycle_coefficient f (e * &k) y) pow 2)
                <= B pow 2`
  (LABEL_TAC "bessel") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`f:complex->complex`; `y:real`; `IMAGE (\k. (e:int) * &k) (a..b)`;
      `B:real`] HOROCYCLE_COEFFICIENT_BESSEL_BOUND) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; SUM_IMAGE; o_DEF] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_ADD; IM_CX; IM_MUL_II;
                RE_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!k. 0 < k ==> horocycle_coefficient f (e * &k) (t / &k) = Cx(&0)`
  THENL
   [EXISTS_TAC `&0` THEN GEN_TAC THEN REWRITE_TAC[REAL_MUL_LZERO] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= k ==> 0 < k`; COMPLEX_NORM_0] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `k0:num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `w0 = horocycle_coefficient f (e * &k0) (t / &k0)` THEN
  SUBGOAL_THEN
   `?r. &1 < r /\
        !u. t <= u /\ u <= r * t
            ==> norm(w0:complex) / &2 <=
                norm(horocycle_coefficient f (e * &k0) (u / &k0))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:complex->complex`; `e * &k0:int`]
      CONTINUOUS_ON_HOROCYCLE_COEFFICIENT) THEN
    ASM_REWRITE_TAC[continuous_on; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `lift(t / &k0)`) THEN
    ASM_SIMP_TAC[LIFT_DROP; REAL_LT_DIV; REAL_OF_NUM_LT] THEN
    DISCH_THEN(MP_TAC o SPEC `norm(w0:complex) / &2`) THEN
    ASM_SIMP_TAC[REAL_HALF; COMPLEX_NORM_NZ] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `&1 + d * &k0 / (&2 * t)` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH `&1 < &1 + x <=> &0 < x`] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_SIMP_TAC[REAL_OF_NUM_LT; REAL_LT_MUL; REAL_ARITH `&0 < &2`];
      ALL_TAC] THEN
    X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `lift(u / &k0)`) THEN
    REWRITE_TAC[LIFT_DROP; DIST_LIFT] THEN ANTS_TAC THENL
     [ALL_TAC; CONV_TAC NORM_ARITH] THEN
    SUBGOAL_THEN `&0 < &k0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_div; GSYM REAL_SUB_RDISTRIB] THEN
    REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_LT_LDIV_EQ;
                 REAL_ARITH `&0 < x ==> abs x = x`] THEN
    SUBGOAL_THEN `(&1 + d * &k0 / (&2 * t)) * t = t + (d * &k0) / &2`
    MP_TAC THENL
     [UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < d * &k0` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N N'. 0 < N /\ &N / r < &N' + &1
           ==> sum(N'+1..N)
                 (\k. &k * norm(horocycle_coefficient f (e * &k)
                                  (t / &k)) pow 2)
               <= &4 * B pow 2 * &N`
  (LABEL_TAC "block") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
    ABBREV_TAC `y = r * t / &N` THEN
    SUBGOAL_THEN `&0 < y /\ y * &N = r * t` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_SIMP_TAC[REAL_LT_DIV] THEN ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `&0 < &N` THEN CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum(N'+1..N)
        (\k. &N * &4 * norm(horocycle_coefficient f (e * &k) y) pow 2)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[SUM_LMUL] THEN
      REWRITE_TAC[REAL_ARITH `&4 * b * n = n * &4 * b`] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_POS]; ALL_TAC]) THEN
      ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE; REAL_LE_POW_2] THEN
    SUBGOAL_THEN `0 < k /\ &0 < &k` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `t <= &k * y /\ &k * y <= r * t` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `&N` THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(&k * y) * &N = t * (&k * r)` SUBST1_TAC THENL
         [UNDISCH_TAC `y * &N = r * t` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `(&N' + &1) * r` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LT_IMP_LE THEN
          UNDISCH_TAC `&N / r < &N' + &1` THEN
          ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH `&1 < r ==> &0 < r`];
          MATCH_MP_TAC REAL_LE_RMUL THEN
          ASM_REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN
          ASM_REAL_ARITH_TAC];
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check
         (fun th -> is_eq(concl th) && rand(concl th) = `(r:real) * t`)) THEN
        GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_OF_NUM_LE]];
      ALL_TAC] THEN
    USE_THEN "prop" (MP_TAC o SPECL
     [`k:num`; `k0:num`; `t:real`; `&k * y`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `(&k * y) / &k = y` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < &k` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&k * y`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < norm(w0:complex)` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
    MP_TAC(ISPEC `horocycle_coefficient f (e * &k) (t / &k)` NORM_POS_LE) THEN
    SPEC_TAC(`norm(horocycle_coefficient f (e * &k) (t / &k))`,`a:real`)
    THEN
    SPEC_TAC(`norm(horocycle_coefficient f (e * &k) y)`,`b:real`) THEN
    SPEC_TAC(`norm(horocycle_coefficient f (e * &k0) ((&k * y) / &k0))`,
             `v:real`) THEN
    SPEC_TAC(`norm(w0:complex)`,`w:real`) THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `a <= &2 * b` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `w:real` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`a:real`; `w / &2`; `v:real`] REAL_LE_LMUL) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 * b) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `&4 * B pow 2 * r / (r - &1)` THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `N = 0` THENL
   [ASM_SIMP_TAC[SUM_TRIV_NUMSEG; ARITH_RULE `0 < 1`; REAL_MUL_RZERO;
                 REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &N /\ &0 < r /\ &0 < r - &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `&N / r` FLOOR) THEN
  MP_TAC(SPEC `&N / r` FLOOR_POS) THEN
  ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `N':num` SUBST1_TAC) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(N':num) < N` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&N / r` THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N':num`) THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "block" (MP_TAC o SPECL [`N:num`; `N':num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LT_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\k. &k * norm(horocycle_coefficient f (e * &k) (t / &k)) pow 2`;
    `1`; `N':num`; `N:num`] SUM_COMBINE_R) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `(&4 * B pow 2 * r / (r - &1)) * &N' <=
    (&4 * B pow 2 * r / (r - &1)) * &N / r /\
    (&4 * B pow 2 * r / (r - &1)) * &N / r + &4 * B pow 2 * &N =
    (&4 * B pow 2 * r / (r - &1)) * &N`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POS; REAL_LE_POW_2; REAL_LE_DIV; REAL_LT_IMP_LE];
    UNDISCH_TAC `&0 < r - &1` THEN UNDISCH_TAC `&0 < r` THEN
    CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke relations on the coefficients.                                  *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_HECKE = prove
 (`!f a omega p m y.
        f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        ~(p = 0) /\
        (!z. z IN upper_halfplane
             ==> a * f z =
                 (omega * f(Cx(&p) * z) +
                  vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p)))) /
                 Cx(sqrt(&p))) /\
        &0 < y
        ==> a * horocycle_coefficient f m y =
            (omega * (if &p divides m
                      then horocycle_coefficient f (m div &p) (&p * y)
                      else Cx(&0)) +
             Cx(&p) * horocycle_coefficient f (&p * m) (y / &p)) /
            Cx(sqrt(&p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hecke")
     ASSUME_TAC)))) THEN
  SUBGOAL_THEN `&0 < &p` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. (f:complex->complex)(Cx(&p) * z)) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_ON_COMPOSE) THEN
    SIMP_TAC[CONTINUOUS_ON_COMPLEX_LMUL; CONTINUOUS_ON_ID] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      CONTINUOUS_ON_SUBSET)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; upper_halfplane; IN_ELIM_THM;
                IM_MUL_CX] THEN
    ASM_SIMP_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. vsum {b | b < p} (\b. (f:complex->complex)((z + Cx(&b)) / Cx(&p))))
    continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_VSUM THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_ON_COMPOSE) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[complex_div] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
      SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      CONTINUOUS_ON_SUBSET) o check (fun th -> rator(concl th) =
        `(continuous_on) (f:complex->complex)`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; upper_halfplane; IN_ELIM_THM;
                IM_DIV_CX; IM_ADD; IM_CX; REAL_ADD_RID] THEN
    ASM_SIMP_TAC[REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. omega * (f:complex->complex)(Cx(&p) * z))
    continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. omega * (f:complex->complex)(Cx(&p) * z) +
         vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p))))
    continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `a * horocycle_coefficient f m y =
    horocycle_coefficient
     (\z. inv(Cx(sqrt(&p))) *
          (omega * f(Cx(&p) * z) +
           vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p))))) m y`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM HOROCYCLE_COEFFICIENT_LMUL] THEN
    MATCH_MP_TAC HOROCYCLE_COEFFICIENT_EQ THEN X_GEN_TAC `x:real` THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "hecke" (MP_TAC o SPEC `Cx x + ii * Cx y`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_ADD; IM_CX; IM_MUL_II;
                  RE_CX] THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[complex_div] THEN
      MATCH_ACCEPT_TAC COMPLEX_MUL_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. omega * (f:complex->complex)(Cx(&p) * z) +
         vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p)))`;
    `inv(Cx(sqrt(&p)))`; `m:int`; `y:real`] HOROCYCLE_COEFFICIENT_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`\z. omega * (f:complex->complex)(Cx(&p) * z)`;
    `\z. vsum {b | b < p} (\b. (f:complex->complex)((z + Cx(&b)) / Cx(&p)))`;
    `m:int`; `y:real`] HOROCYCLE_COEFFICIENT_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`\z. (f:complex->complex)(Cx(&p) * z)`; `omega:complex`; `m:int`;
    `y:real`] HOROCYCLE_COEFFICIENT_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[HOROCYCLE_COEFFICIENT_DILATION;
               HOROCYCLE_COEFFICIENT_CONTRACTION_SUM] THEN
  REWRITE_TAC[complex_div] THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM);;

let HOROCYCLE_COEFFICIENT_HECKE_NORMALIZED = prove
 (`!f a omega e p k t.
        f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> a * f z =
                 (omega * f(Cx(&p) * z) +
                  vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p)))) /
                 Cx(sqrt(&p))) /\
        (e = &1 \/ e = -- &1) /\
        ~(p = 0) /\ ~(k = 0) /\ &0 < t
        ==> a * Cx(sqrt(&k)) * horocycle_coefficient f (e * &k) (t / &k) =
            omega *
            (if p divides k
             then Cx(sqrt(&(k DIV p))) *
                  horocycle_coefficient f (e * &(k DIV p)) (t / &(k DIV p))
             else Cx(&0)) +
            Cx(sqrt(&(p * k))) *
            horocycle_coefficient f (e * &(p * k)) (t / &(p * k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hecke") (CONJUNCTS_THEN2
     (fun th -> let th' = MATCH_MP INT_SIGN_MUL_NUM th in
                STRIP_ASSUME_TAC th' THEN
                LABEL_TAC "mul" (el 4 (CONJUNCTS th')))
     STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `&0 < &p /\ &0 < &k` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(sqrt(&p)) = Cx(&0)) /\ Cx(sqrt(&p)) pow 2 = Cx(&p)`
  MP_TAC THENL
   [REWRITE_TAC[CX_INJ; GSYM CX_POW] THEN
    ASM_SIMP_TAC[SQRT_POW_2; SQRT_POS_LT; REAL_LT_IMP_LE; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `a:complex`; `omega:complex`; `p:num`;
    `e * &k:int`; `t / &k`] HOROCYCLE_COEFFICIENT_HECKE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `t / &k / &p = t / &(p * k)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; real_div; REAL_INV_MUL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `p divides k` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    SUBGOAL_THEN `(e * &(p * q)) div &p = e * &q` SUBST1_TAC THENL
     [USE_THEN "mul" (fun th -> REWRITE_TAC[GSYM th]) THEN
      ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `&p * t / &(p * q) = t / &q` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
      UNDISCH_TAC `&0 < &p` THEN UNDISCH_TAC `&0 < &(p * q)` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; SQRT_MUL; CX_MUL] THEN
    CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; SQRT_MUL; CX_MUL] THEN
    CONV_TAC COMPLEX_FIELD]);;

let HOROCYCLE_COEFFICIENT_HECKE_COPRIME = prove
 (`!f a omega e p k t.
        f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> a * f z =
                 (omega * f(Cx(&p) * z) +
                  vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p)))) /
                 Cx(sqrt(&p))) /\
        (e = &1 \/ e = -- &1) /\
        ~(p = 0) /\ ~(k = 0) /\ ~(p divides k) /\ &0 < t
        ==> &(p * k) *
            norm(horocycle_coefficient f (e * &(p * k)) (t / &(p * k))) pow 2 =
            norm a pow 2 *
            &k * norm(horocycle_coefficient f (e * &k) (t / &k)) pow 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hecke") (CONJUNCTS_THEN2
     (STRIP_ASSUME_TAC o MATCH_MP INT_SIGN_MUL_NUM) STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `&0 < &p /\ &0 < &k` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&p) pow 2 = &p /\ &0 < sqrt(&p)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POW_2; SQRT_POS_LT; REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `a:complex`; `omega:complex`; `p:num`;
    `e * &k:int`; `t / &k`] HOROCYCLE_COEFFICIENT_HECKE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID] THEN
  SUBGOAL_THEN `t / &k / &p = t / &(p * k)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; real_div; REAL_INV_MUL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; COMPLEX_NORM_CX;
              REAL_ABS_NUM] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x:real. x pow 2`) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  UNDISCH_TAC `&0 < sqrt(&p)` THEN UNDISCH_TAC `sqrt(&p) pow 2 = &p` THEN
  SPEC_TAC(`sqrt(&p)`,`s:real`) THEN GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC REAL_FIELD);;

let HOROCYCLE_COEFFICIENT_HECKE_POWER = prove
 (`!f a omega sig e p k t.
        f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> a * f z =
                 (omega * f(Cx(&p) * z) +
                  vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p)))) /
                 Cx(sqrt(&p))) /\
        sig 0 = Cx(&1) /\ sig 1 = a /\
        (!r. sig(r + 2) = a * sig(r + 1) - omega * sig r) /\
        (e = &1 \/ e = -- &1) /\
        ~(p = 0) /\ ~(k = 0) /\ ~(p divides k) /\ &0 < t
        ==> !r. Cx(sqrt(&(p EXP r * k))) *
                horocycle_coefficient f (e * &(p EXP r * k))
                                      (t / &(p EXP r * k)) =
                sig r * Cx(sqrt(&k)) *
                horocycle_coefficient f (e * &k) (t / &k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hecke") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rec")
       (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))))))) THEN
  ABBREV_TAC
   `l = \k. Cx(sqrt(&k)) *
            horocycle_coefficient f (e * &k) (t / &k)` THEN
  SUBGOAL_THEN
   `!j. ~(j = 0)
        ==> (l:num->complex)(p * j) =
            a * l j - omega * (if p divides j then l(j DIV p) else Cx(&0))`
  (LABEL_TAC "norm") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`f:complex->complex`; `a:complex`; `omega:complex`; `e:int`;
      `p:num`; `j:num`; `t:real`]
     HOROCYCLE_COEFFICIENT_HECKE_NORMALIZED) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "l" THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. (l:num->complex)(p EXP r * k) = sig r * l k /\
        l(p EXP (SUC r) * k) = sig(SUC r) * l k`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[EXP; MULT_CLAUSES] THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID; ARITH_RULE `SUC 0 = 1`] THEN
      ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "norm" (MP_TAC o SPEC `p EXP (SUC r) * k`) THEN
    REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `p divides (p EXP SUC r * k) /\
      (p EXP SUC r * k) DIV p = p EXP r * k /\
      p EXP SUC(SUC r) * k = p * p EXP SUC r * k`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[EXP; GSYM MULT_ASSOC] THEN ASM_SIMP_TAC[DIV_MULT] THEN
      MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "rec" (MP_TAC o SPEC `r:num`) THEN
    REWRITE_TAC[ARITH_RULE `r + 2 = SUC(SUC r) /\ r + 1 = SUC r`] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  EXPAND_TAC "l" THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The bound for the Euler products.                                         *)
(* ------------------------------------------------------------------------- *)

let HECKE_EULER_PRODUCT_BOUND_GEN = prove
 (`!n lam f M s a omega m y.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane ==> norm(f z) <= M) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian n f z = lam * f z) /\
        (!p z. prime p /\ ~(p IN s) /\ z IN upper_halfplane
               ==> a p * f z =
                   (omega p * f(Cx(&p) * z) +
                    vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p)))) /
                   Cx(sqrt(&p))) /\
        ~(m = &0) /\ &0 < y /\ ~(horocycle_coefficient f m y = Cx(&0))
        ==> ?C. !t x sig J.
                  FINITE t /\
                  (!p. p IN t
                       ==> prime p /\ ~(p IN s) /\ ~(&p divides m) /\
                           sig p 0 = Cx(&1) /\ sig p 1 = a p /\
                           (!r. sig p (r + 2) =
                                a p * sig p (r + 1) - omega p * sig p r)) /\
                  &1 < x /\ x < &2
                  ==> product t
                        (\p. sum(0..J p)
                               (\r. norm(sig p r) pow 2 *
                                    (&p rpow (--x)) pow r))
                      <= C / (x - &1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "hecke") MP_TAC))))) THEN
  ASM_CASES_TAC `m:int = &0` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `k0:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) o
    MATCH_MP INT_SIGN_MUL_NUM_EXISTS) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INT_SIGN_MUL_NUM) THEN
  SUBGOAL_THEN `(f:complex->complex) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON];
    ALL_TAC] THEN
  ABBREV_TAC `t0 = &k0 * y` THEN
  SUBGOAL_THEN `&0 < &k0 /\ &0 < t0 /\ t0 / &k0 = y` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
    DISCH_TAC THEN EXPAND_TAC "t0" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `&0 < &k0` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n:real`; `lam:complex`; `f:complex->complex`; `M:real`; `e:int`;
    `t0:real`] HOROCYCLE_COEFFICIENT_MEAN_SQUARE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (LABEL_TAC "ms")) THEN
  SUBGOAL_THEN `&0 <= C1` ASSUME_TAC THENL
   [USE_THEN "ms" (MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[SUM_SING_NUMSEG; REAL_MUL_RID] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> x <= c ==> &0 <= c`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS; REAL_LE_POW_2];
    ALL_TAC] THEN
  ABBREV_TAC
   `delta = (&k0 * norm(horocycle_coefficient f (e * &k0) y) pow 2) *
            &k0 rpow (-- &2)` THEN
  SUBGOAL_THEN `&0 < delta` ASSUME_TAC THENL
   [EXPAND_TAC "delta" THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LT THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_NZ];
    ALL_TAC] THEN
  EXISTS_TAC `&2 * C1 / delta` THEN
  MAP_EVERY X_GEN_TAC
   [`t:num->bool`; `x:real`; `sig:num->num->complex`; `J:num->num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "t")
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`\k:num. &k * norm(horocycle_coefficient f (e * &k) (t0 / &k)) pow 2`;
    `\p r. norm((sig:num->num->complex) p r) pow 2`; `x:real`; `k0:num`;
    `t:num->bool`; `J:num->num`] EULER_PRODUCT_LE_PARTIAL_SUM_GEN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_POS; REAL_LE_POW_2];
      ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`p:num`; `j:num`; `k:num`] THEN STRIP_TAC THEN
      USE_THEN "t" (MP_TAC o SPEC `p:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL
       [`f:complex->complex`; `(a:num->complex) p`;
        `(omega:num->complex) p`; `(sig:num->num->complex) p`; `e:int`;
        `p:num`; `k:num`; `t0:real`] HOROCYCLE_COEFFICIENT_HECKE_POWER) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN USE_THEN "hecke" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          ASM_SMT_TAC[PRIME_0]];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real` o SPEC `j:num`) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\x:real. x pow 2`) THEN
      REWRITE_TAC[REAL_POW_MUL; REAL_POW2_ABS] THEN
      SIMP_TAC[SQRT_POW_2; REAL_POS] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` MP_TAC) THEN
  MP_TAC(ISPECL
   [`\k:num. &k * norm(horocycle_coefficient f (e * &k) (t0 / &k)) pow 2`;
    `\k:num. &k rpow (--x)`; `C1:real`] SUM_ABEL_INEQUALITY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS];
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[RPOW_NEG] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
        ASM_ARITH_TAC;
        MATCH_MP_TAC RPOW_LE2 THEN REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN
        CONJ_TAC THENL [ARITH_TAC; ASM_REAL_ARITH_TAC]]];
    DISCH_THEN(MP_TAC o SPEC `N:num`)] THEN
  MP_TAC(SPECL [`x:real`; `N:num`] SUM_RPOW_NEG_LE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `&0 <= product t
            (\p. sum(0..J p)
                   (\r. norm((sig:num->num->complex) p r) pow 2 *
                        (&p rpow (--x)) pow r))`
  MP_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    SIMP_TAC[REAL_LE_POW_2; REAL_POW_LE; RPOW_POS_LE; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&k0 rpow (-- &2) <= &k0 rpow (--x)` MP_TAC THENL
   [MATCH_MP_TAC RPOW_MONO_LE THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= &k0 * norm(horocycle_coefficient f (e * &k0) y) pow 2`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS; REAL_LE_POW_2];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `delta:real`)) THEN
  UNDISCH_TAC `&0 < delta` THEN
  SPEC_TAC(`product t
             (\p. sum(0..J p)
                    (\r. norm((sig:num->num->complex) p r) pow 2 *
                         (&p rpow (--x)) pow r))`,`P:real`) THEN
  SPEC_TAC(`sum (1..N)
     (\k. (&k * norm(horocycle_coefficient f (e * &k) (t0 / &k)) pow 2) *
          &k rpow (--x))`,`S:real`) THEN
  SPEC_TAC(`sum (1..N) (\k. &k rpow (--x))`,`Z:real`) THEN
  SPEC_TAC(`&k0 * norm(horocycle_coefficient f (e * &k0) y) pow 2`,
           `bk:real`) THEN
  SPEC_TAC(`&k0 rpow (--x)`,`w0:real`) THEN
  SPEC_TAC(`&k0 rpow (-- &2)`,`r2:real`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "d") THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `P * delta <= P * bk * w0` ASSUME_TAC THENL
   [USE_THEN "d" SUBST1_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "d" (K ALL_TAC) THEN
  SUBGOAL_THEN `&0 < x - &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  SUBGOAL_THEN `Z * (x - &1) <= &2` ASSUME_TAC THENL
   [UNDISCH_TAC `Z <= x / (x - &1)` THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P * delta) * (x - &1) <= (C1 * Z) * (x - &1) /\
    C1 * (Z * (x - &1)) <= C1 * &2`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    REAL_ARITH_TAC]);;

let HECKE_EULER_PRODUCT_BOUND = prove
 (`!n lam f M s a omega m y.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane ==> norm(f z) <= M) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian n f z = lam * f z) /\
        (!p z. prime p /\ ~(p IN s) /\ z IN upper_halfplane
               ==> a p * f z =
                   (omega p * f(Cx(&p) * z) +
                    vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p)))) /
                   Cx(sqrt(&p))) /\
        ~(m = &0) /\ &0 < y /\ ~(horocycle_coefficient f m y = Cx(&0))
        ==> ?C. !t x. FINITE t /\
                      (!p. p IN t
                           ==> prime p /\ ~(p IN s) /\ ~(&p divides m)) /\
                      &1 < x /\ x < &2
                      ==> product t (\p. &1 + norm(a p) pow 2 * &p rpow (--x))
                          <= C / (x - &1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (LABEL_TAC "gen") o
    MATCH_MP HECKE_EULER_PRODUCT_BOUND_GEN) THEN
  EXISTS_TAC `C:real` THEN
  MAP_EVERY X_GEN_TAC [`t:num->bool`; `x:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?sig. !p. sig p 0 = Cx(&1) /\ sig p 1 = (a:num->complex) p /\
              !r. sig p (r + 2) = a p * sig p (r + 1) - omega p * sig p r`
  (X_CHOOSE_TAC `sig:num->num->complex`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN GEN_TAC THEN
    MATCH_ACCEPT_TAC HECKE_RECURRENCE_EXISTS;
    ALL_TAC] THEN
  REMOVE_THEN "gen" (MP_TAC o SPECL
   [`t:num->bool`; `x:real`; `sig:num->num->complex`; `\p:num. 1`]) THEN
  ASM_SIMP_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_SUM_CONV) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; real_pow; REAL_POW_1] THEN
  REWRITE_TAC[REAL_POW_ONE; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* A Hecke eigenfunction with bounded eigenvalues has a nonzero coefficient  *)
(* c_m with m other than 0.                                                  *)
(* ------------------------------------------------------------------------- *)

let HECKE_EIGENFUNCTION_NONZERO_COEFFICIENT = prove
 (`!f M B s a omega.
        f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane ==> norm(f z) <= M) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        FINITE s /\
        (!p. prime p /\ ~(p IN s) ==> norm(a p) <= B /\ norm(omega p) <= &1) /\
        (!p z. prime p /\ ~(p IN s) /\ z IN upper_halfplane
               ==> a p * f z =
                   (omega p * f(Cx(&p) * z) +
                    vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p)))) /
                   Cx(sqrt(&p)))
        ==> ?m y. ~(m = &0) /\ &0 < y /\
                  ~(horocycle_coefficient f m y = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "bd") (CONJUNCTS_THEN2 (LABEL_TAC "nz")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ab")
      (LABEL_TAC "hecke"))))))) THEN
  REFUTE_THEN(LABEL_TAC "zero" o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`]) THEN
  ABBREV_TAC `g = \y. horocycle_coefficient f (&0) y` THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane ==> (f:complex->complex) z = g(Im z)`
  (LABEL_TAC "fg") THENL
   [X_GEN_TAC `z:complex` THEN REWRITE_TAC[upper_halfplane; IN_ELIM_THM] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `Im z`]
      HOROCYCLE_COEFFICIENT_CONSTANT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "zero" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `Re z`) THEN
    REWRITE_TAC[GSYM COMPLEX_EXPAND] THEN EXPAND_TAC "g" THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. &0 < y ==> norm((g:real->complex) y) <= M`
  (LABEL_TAC "gbd") THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    USE_THEN "fg" (MP_TAC o SPEC `ii * Cx y`) THEN
    USE_THEN "bd" (MP_TAC o SPEC `ii * Cx y`) THEN
    REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_II; RE_CX] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `&4 * B pow 2 + &4` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  SUBGOAL_THEN `?p. prime p /\ ~(p IN s) /\ N0 <= p` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`{p | prime p}`; `s UNION {p:num | p < N0}`]
      INFINITE_DIFF_FINITE) THEN
    ASM_REWRITE_TAC[PRIMES_INFINITE; FINITE_UNION; FINITE_NUMSEG_LT] THEN
    DISCH_THEN(MP_TAC o MATCH_MP INFINITE_NONEMPTY) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_DIFF; IN_UNION; IN_ELIM_THM;
                DE_MORGAN_THM; NOT_LT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 * B pow 2 <= &p /\ &4 <= &p /\ &0 < &p`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `B:real` REAL_LE_POW_2) THEN
    UNDISCH_TAC `(N0:num) <= p` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&p) pow 2 = &p /\ &0 < sqrt(&p) /\ &2 * B <= sqrt(&p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POW_2; SQRT_POS_LT; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "ab" (MP_TAC o SPEC `p:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!y. &0 < y
        ==> a p * g y =
            (omega p * g(&p * y) + Cx(&p) * (g:real->complex)(y / &p)) /
            Cx(sqrt(&p))`
  (LABEL_TAC "rel") THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    USE_THEN "hecke" (MP_TAC o SPECL [`p:num`; `ii * Cx y`]) THEN
    USE_THEN "fg" (fun th ->
      MP_TAC(SPEC `ii * Cx y` th) THEN
      MP_TAC(SPEC `Cx(&p) * ii * Cx y` th) THEN
      MP_TAC(GEN `b:num` (SPEC `(ii * Cx y + Cx(&b)) / Cx(&p)` th))) THEN
    REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_MUL_II; IM_MUL_CX;
                IM_DIV_CX; IM_ADD; IM_CX; RE_CX; REAL_ADD_RID] THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV] THEN
    REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
    SIMP_TAC[VSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; COMPLEX_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. &0 < y
        ==> &p * norm((g:real->complex)(y / &p))
            <= sqrt(&p) * B * norm(g y) + norm(g(&p * y))`
  (LABEL_TAC "ineq") THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    USE_THEN "rel" (MP_TAC o SPEC `y:real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(Cx(sqrt(&p)) = Cx(&0))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_FIELD
     `ag = (wg + pg) / s ==> ~(s = Cx(&0)) ==> pg = s * ag - wg`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(NORM_ARITH
     `!x y:complex. norm x <= a /\ norm y <= b ==> norm(x - y) <= a + b`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j y. &0 < y ==> norm((g:real->complex) y) <= (&3 / &4) pow j * M`
  (LABEL_TAC "dec") THENL
   [MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[real_pow; REAL_MUL_LID]; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    USE_THEN "ineq" (MP_TAC o SPEC `&p * y`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `(&p * y) / &p = y` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < &p` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    USE_THEN "ih" (MP_TAC o SPEC `&p * y`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
    USE_THEN "ih" (MP_TAC o SPEC `&p * &p * y`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
    REWRITE_TAC[real_pow; GSYM REAL_MUL_ASSOC] THEN
    MP_TAC(ISPEC `(g:real->complex)(&p * y)` NORM_POS_LE) THEN
    SPEC_TAC(`norm((g:real->complex) y)`,`X:real`) THEN
    SPEC_TAC(`norm((g:real->complex)(&p * y))`,`G1:real`) THEN
    SPEC_TAC(`norm((g:real->complex)(&p * &p * y))`,`G2:real`) THEN
    SPEC_TAC(`(&3 / &4) pow j * M`,`Y:real`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `&p` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`sqrt(&p)`; `&2 * B`; `sqrt(&p)`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `sqrt(&p) * sqrt(&p) = &p` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM REAL_POW_2]; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`sqrt(&p) * B`; `&p / &2`; `G1:real`] REAL_LE_RMUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`&p / &2`; `G1:real`; `Y:real`] REAL_LE_LMUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`&1`; `&p / &4`; `Y:real`] REAL_LE_RMUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "nz" MP_TAC THEN REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  USE_THEN "fg" (MP_TAC o SPEC `z:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
   [UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[upper_halfplane; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
  REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < M` ASSUME_TAC THENL
   [USE_THEN "gbd" (MP_TAC o SPEC `Im z`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&3 / &4`; `norm((g:real->complex)(Im z)) / M`]
    REAL_ARCH_POW_INV) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_RDIV_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` MP_TAC) THEN
  USE_THEN "dec" (MP_TAC o SPECL [`j:num`; `Im z`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Nonzero coefficients c_m with m other than 0 of a function without        *)
(* constant term, and of a holomorphic function that is not constant.        *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_NONZERO_CUSPIDAL = prove
 (`!f. f continuous_on upper_halfplane /\
       (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
       ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
       (!y. &0 < y ==> horocycle_coefficient f (&0) y = Cx(&0))
       ==> ?m y. ~(m = &0) /\ &0 < y /\
                 ~(horocycle_coefficient f m y = Cx(&0))`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN
  DISCH_TAC THEN X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[upper_halfplane; IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `Im z`]
    HOROCYCLE_COEFFICIENT_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:int` THEN
    ASM_CASES_TAC `m:int = &0` THEN ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o SPEC `Re z`) THEN
    REWRITE_TAC[GSYM COMPLEX_EXPAND]]);;

let HOROCYCLE_COEFFICIENT_NONZERO_HOLOMORPHIC = prove
 (`!f. f holomorphic_on upper_halfplane /\
       (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
       ~(?c. !z. z IN upper_halfplane ==> f z = c)
       ==> ?m y. ~(m = &0) /\ &0 < y /\
                 ~(horocycle_coefficient f m y = Cx(&0))`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN
  DISCH_THEN(LABEL_TAC "zero") THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ZERO_CONSTANT THEN
  REWRITE_TAC[CONVEX_UPPER_HALFPLANE] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
   [UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[upper_halfplane; IN_ELIM_THM];
    ALL_TAC] THEN
  UNDISCH_TAC `f holomorphic_on upper_halfplane` THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON th) THEN
    MP_TAC th) THEN
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UPPER_HALFPLANE] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `f':complex`) THEN
  SUBGOAL_THEN `f' = Cx(&0)` (fun th -> ASM_MESON_TAC[th]) THEN
  MP_TAC(ISPECL [`f:complex->complex`; `lift(Re z)`; `Im z`]
    HAS_VECTOR_DERIVATIVE_FRECHET_DERIVATIVE_CX) THEN
  REWRITE_TAC[LIFT_DROP; GSYM COMPLEX_EXPAND] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[differentiable; has_complex_derivative]; ALL_TAC] THEN
  SUBGOAL_THEN
   `frechet_derivative f (at z) = (\h. f' * h)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
    ASM_REWRITE_TAC[GSYM has_complex_derivative];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_RID] THEN
  SUBGOAL_THEN
   `(\x. (f:complex->complex)(Cx(drop x) + ii * Cx(Im z))) =
    (\x:real^1. horocycle_coefficient f (&0) (Im z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^1` THEN
    MP_TAC(ISPECL [`f:complex->complex`; `Im z`]
      HOROCYCLE_COEFFICIENT_CONSTANT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "zero" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
  MAP_EVERY EXISTS_TAC
   [`\x:real^1. horocycle_coefficient f (&0) (Im z)`; `lift(Re z)`] THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST]);;

(* ------------------------------------------------------------------------- *)
(* Rankin's estimate.                                                        *)
(* ------------------------------------------------------------------------- *)

let RANKIN_ESTIMATE_NONZERO_COEFFICIENT = prove
 (`!n lam f M B s a omega m y.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane ==> norm(f z) <= M) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian n f z = lam * f z) /\
        (!p. prime p /\ ~(p IN s) ==> norm(a p) <= B) /\
        (!p z. prime p /\ ~(p IN s) /\ z IN upper_halfplane
               ==> a p * f z =
                   (omega p * f(Cx(&p) * z) +
                    vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p)))) /
                   Cx(sqrt(&p))) /\
        ~(m = &0) /\ &0 < y /\ ~(horocycle_coefficient f m y = Cx(&0))
        ==> ?C. !x. &1 < x /\ x < &2
                    ==> real_summable {p | prime p /\ ~(p IN s)}
                          (\p. norm(a p) pow 2 * &p rpow (--x)) /\
                        real_infsum {p | prime p /\ ~(p IN s)}
                          (\p. norm(a p) pow 2 * &p rpow (--x))
                        <= log(&1 / (x - &1)) + C`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ab") (CONJUNCTS_THEN2 (LABEL_TAC "hecke")
       STRIP_ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL
   [`n:real`; `lam:complex`; `f:complex->complex`; `M:real`;
    `s:num->bool`; `a:num->complex`; `omega:num->complex`; `m:int`;
    `y:real`] HECKE_EULER_PRODUCT_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C3:real` (LABEL_TAC "euler")) THEN
  SUBGOAL_THEN `&0 < C3` ASSUME_TAC THENL
   [USE_THEN "euler" (MP_TAC o SPECL [`{}:num->bool`; `&3 / &2`]) THEN
    REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; PRODUCT_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `k0:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) o
    MATCH_MP INT_SIGN_MUL_NUM_EXISTS) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_SIGN_MUL_NUM) THEN
  DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `m:int`)) THEN
  DISCH_THEN(LABEL_TAC "div") THEN
  EXISTS_TAC `log C3 + B pow 4 + &k0 * B pow 2` THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\p:num. if p IN {p | prime p /\ ~(p IN s)}
             then norm((a:num->complex) p) pow 2 * &p rpow (--x) else &0`;
    `0`; `log(&1 / (x - &1)) + log C3 + B pow 4 + &k0 * B pow 2`]
   REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
  REWRITE_TAC[FROM_0; LE_0] THEN
  MP_TAC(ISPECL
   [`\p:num. norm((a:num->complex) p) pow 2 * &p rpow (--x)`;
    `{p | prime p /\ ~(p IN s)}`] REAL_SUMMABLE_RESTRICT) THEN
  MP_TAC(ISPECL
   [`{p | prime p /\ ~(p IN s)}`;
    `\p:num. norm((a:num->complex) p) pow 2 * &p rpow (--x)`]
   REAL_INFSUM_RESTRICT) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> REWRITE_TAC[th1; th2])) THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `p:num` THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_LE_REFL] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    SIMP_TAC[REAL_LE_POW_2; RPOW_POS_LE; REAL_POS];
    ALL_TAC] THEN
  X_GEN_TAC `N:num` THEN REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
  ABBREV_TAC `t = {p | p IN 0..N /\ p IN {p | prime p /\ ~(p IN s)}}` THEN
  SUBGOAL_THEN
   `FINITE(t:num->bool) /\
    !p. p IN t ==> prime p /\ ~(p IN s) /\ p <= N`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN
    SIMP_TAC[IN_ELIM_THM; IN_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN t
        ==> &0 <= norm((a:num->complex) p) pow 2 * &p rpow (--x) /\
            norm(a p) pow 2 <= B pow 2 /\ &1 <= &p`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN
      SIMP_TAC[REAL_LE_POW_2; RPOW_POS_LE; REAL_POS];
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      USE_THEN "ab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_OF_NUM_LE] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum t (\p. norm((a:num->complex) p) pow 2 * &p rpow (--x)) =
    sum {p | p IN t /\ ~(p divides k0)}
        (\p. norm(a p) pow 2 * &p rpow (--x)) +
    sum {p | p IN t /\ p divides k0}
        (\p. norm(a p) pow 2 * &p rpow (--x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SUM_RESTRICT_SET] THEN ASM_SIMP_TAC[GSYM SUM_ADD] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `s1 <= l + c + b4 /\ s2 <= kb ==> s1 + s2 <= l + c + b4 + kb`) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `&0 <= B pow 4 / &2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
      REWRITE_TAC[ARITH_RULE `4 = 2 * 2`; GSYM REAL_POW_POW;
                  REAL_LE_POW_2];
      ALL_TAC] THEN
    ABBREV_TAC `u = {p | p IN t /\ ~(p divides k0)}` THEN
    SUBGOAL_THEN
     `FINITE(u:num->bool) /\ (!p. p IN u ==> p IN t /\ ~(p divides k0))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "euler" (MP_TAC o SPECL [`u:num->bool`; `x:real`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; DISCH_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum u (\p. log(&1 + norm((a:num->complex) p) pow 2 * &p rpow (--x)) +
                 (norm(a p) pow 2 * &p rpow (--x)) pow 2 / &2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `t - t2 <= l ==> t <= l + t2`) THEN
      MATCH_MP_TAC LOG_LOWER_BOUND_QUADRATIC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_ADD] THEN
    MATCH_MP_TAC(REAL_ARITH
     `s1 <= l + c /\ s2 <= b4 ==> s1 + s2 <= l + c + b4`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\p:num. &1 + norm((a:num->complex) p) pow 2 * &p rpow (--x)`;
        `u:num->bool`] LOG_PRODUCT) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= t ==> &0 < &1 + t`) THEN
        ASM_SMT_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      SUBGOAL_THEN `log(&1 / (x - &1)) + log C3 = log(C3 / (x - &1))`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `C3 / (x - &1) = C3 * &1 / (x - &1)` SUBST1_TAC THENL
         [REWRITE_TAC[real_div; REAL_MUL_LID]; ALL_TAC] THEN
        MP_TAC(ISPECL [`C3:real`; `&1 / (x - &1)`] LOG_MUL) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[REAL_LT_DIV; REAL_SUB_LT; REAL_LT_01];
          REAL_ARITH_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC PRODUCT_POS_LT THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= t ==> &0 < &1 + t`) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum u (\p. B pow 4 / &2 * &p rpow (-- &2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN
      DISCH_TAC THEN REWRITE_TAC[REAL_POW_MUL] THEN
      SUBGOAL_THEN `(p:num) IN t` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      USE_THEN "pt" (MP_TAC o SPEC `p:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH
       `a * r <= b * q ==> (a * r) / &2 <= b / &2 * q`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `(B:real) pow 4 = (B pow 2) pow 2` SUBST1_TAC THENL
         [REWRITE_TAC[REAL_POW_POW; ARITH]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
        ALL_TAC] THEN
      SUBGOAL_THEN `&p rpow (-- &2) = (&p rpow (-- &1)) pow 2`
      SUBST1_TAC THENL
       [REWRITE_TAC[REAL_POW_2] THEN
        SUBGOAL_THEN `&0 < &p` (fun th -> SIMP_TAC[GSYM RPOW_ADD; th]) THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        AP_TERM_TAC THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN
      SIMP_TAC[RPOW_POS_LE; REAL_POS] THEN
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[SUM_LMUL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `B pow 4 / &2 * sum(1..N) (\k. &k rpow (-- &2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_NUMSEG] THEN X_GEN_TAC `p:num` THEN
        DISCH_TAC THEN
        SUBGOAL_THEN `prime p /\ p <= N` STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS]];
      MP_TAC(SPECL [`&2`; `N:num`] SUM_RPOW_NEG_LE) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B pow 4 / &2 * &2` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&(CARD {p | p IN t /\ p divides k0}) * B pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_BOUND THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "pt" (MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_LE_POW_2; RPOW_POS_LE; REAL_POS] THEN
    MP_TAC(ISPECL [`--x:real`; `&0`; `&p`] RPOW_MONO_LE) THEN
    REWRITE_TAC[RPOW_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_LE_POW_2; REAL_OF_NUM_LE] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD(1..k0)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN
    REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `prime p` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    REWRITE_TAC[CARD_NUMSEG_1; LE_REFL]]);;

let RANKIN_ESTIMATE = prove
 (`!n lam f M B s a omega.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane ==> norm(f z) <= M) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian n f z = lam * f z) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        FINITE s /\
        (!p. prime p /\ ~(p IN s) ==> norm(a p) <= B /\ norm(omega p) <= &1) /\
        (!p z. prime p /\ ~(p IN s) /\ z IN upper_halfplane
               ==> a p * f z =
                   (omega p * f(Cx(&p) * z) +
                    vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p)))) /
                   Cx(sqrt(&p)))
        ==> ?C. !x. &1 < x /\ x < &2
                    ==> real_summable {p | prime p /\ ~(p IN s)}
                          (\p. norm(a p) pow 2 * &p rpow (--x)) /\
                        real_infsum {p | prime p /\ ~(p IN s)}
                          (\p. norm(a p) pow 2 * &p rpow (--x))
                        <= log(&1 / (x - &1)) + C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `M:real`; `B:real`; `s:num->bool`;
    `a:num->complex`; `omega:num->complex`]
   HECKE_EIGENFUNCTION_NONZERO_COEFFICIENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `y:real`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC RANKIN_ESTIMATE_NONZERO_COEFFICIENT THEN
  MAP_EVERY EXISTS_TAC
   [`n:real`; `lam:complex`; `f:complex->complex`; `M:real`; `B:real`;
    `omega:num->complex`; `m:int`; `y:real`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Rankin's estimate without a bound on the eigenvalues: from a nonzero      *)
(* coefficient, for functions without constant term, and for holomorphic     *)
(* functions that are not constant.                                          *)
(* ------------------------------------------------------------------------- *)

let RANKIN_ESTIMATE_GEN = prove
 (`!n lam f M s a omega m y.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane ==> norm(f z) <= M) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian n f z = lam * f z) /\
        (!p. prime p /\ ~(p IN s) ==> norm(omega p) <= &1) /\
        (!p z. prime p /\ ~(p IN s) /\ z IN upper_halfplane
               ==> a p * f z =
                   (omega p * f(Cx(&p) * z) +
                    vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p)))) /
                   Cx(sqrt(&p))) /\
        ~(m = &0) /\ &0 < y /\ ~(horocycle_coefficient f m y = Cx(&0))
        ==> ?C. !x. &1 < x /\ x < &2
                    ==> real_summable {p | prime p /\ ~(p IN s)}
                          (\p. norm(a p) pow 2 * &p rpow (--x)) /\
                        real_infsum {p | prime p /\ ~(p IN s)}
                          (\p. norm(a p) pow 2 * &p rpow (--x))
                        <= log(&1 / (x - &1)) + C`,
  let lemma1 = prove
   (`!(f:A->B->real) l t M.
          FINITE t /\
          (!p. p IN t
               ==> (!j. &0 < f p j) /\ &0 <= l p /\
                   (!B. (!j. f p j <= B) ==> l p <= B)) /\
          (!J. product t (\p. f p (J p)) <= M)
          ==> product t l <= M`,
    GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[PRODUCT_CLAUSES; NOT_IN_EMPTY] THEN
    MAP_EVERY X_GEN_TAC [`q:A`; `t:A->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[PRODUCT_CLAUSES; FORALL_IN_INSERT] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "fq") (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "sq"))) (LABEL_TAC "t")) THEN
    X_GEN_TAC `M:real` THEN DISCH_THEN(LABEL_TAC "bd") THEN
    REMOVE_THEN "ih" MP_TAC THEN
    ANTS_TAC THENL [USE_THEN "t" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "ih")] THEN
    SUBGOAL_THEN
     `!J:A->B. &0 < product t (\p. (f:A->B->real) p (J p))`
    (LABEL_TAC "pos") THENL
     [GEN_TAC THEN MATCH_MP_TAC PRODUCT_POS_LT THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j J. (f:A->B->real) q j * product t (\p. f p (J p)) <= M`
    (LABEL_TAC "bd'") THENL
     [MAP_EVERY X_GEN_TAC [`j:B`; `J:A->B`] THEN
      USE_THEN "bd" (MP_TAC o SPEC `\p:A. if p = q then (j:B) else J p`) THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN
      MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `p:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(l:A->real) q = &0` THENL
     [ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN
      USE_THEN "bd'" (MP_TAC o SPECL [`ARB:B`; `\p:A. (ARB:B)`]) THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> x <= M ==> &0 <= M`) THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (l:A->real) q` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ] THEN
    USE_THEN "ih" MATCH_MP_TAC THEN
    X_GEN_TAC `J:A->B` THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    USE_THEN "pos" (ASSUME_TAC o SPEC `J:A->B`) THEN
    ASM_SIMP_TAC[GSYM REAL_LE_RDIV_EQ] THEN
    USE_THEN "sq" MATCH_MP_TAC THEN X_GEN_TAC `j:B` THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ]) in
  let lemma2 = prove
   (`!u w t. &0 <= w /\ w <= &1 /\ &0 <= t /\ t <= &1 / &2
             ==> exp(u * t - &3 * t pow 2)
                 <= (&1 - w * t pow 2) * exp(u * t - w * t pow 2)`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `exp(u * t - &3 * (w * t pow 2))` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      MP_TAC(SPECL [`w:real`; `&1`; `(t:real) pow 2`] REAL_LE_RMUL) THEN
      ASM_REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= w * t pow 2 /\ w * t pow 2 <= &1 / &4` MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
        ALL_TAC] THEN
      MP_TAC(SPECL [`w:real`; `&1`; `(t:real) pow 2`; `(&1 / &2) pow 2`]
        REAL_LE_MUL2) THEN
      ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ANTS_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
        CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    SPEC_TAC(`w * (t:real) pow 2`,`v:real`) THEN GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `exp(u * t - v) = exp(u * t - &3 * v) * exp(&2 * v)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= e * ((&1 - v) * d - &1) ==> e <= (&1 - v) * e * d`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE; REAL_SUB_LE] THEN
    MP_TAC(SPEC `&2 * v` REAL_EXP_LE_X) THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&1 - v) * (&1 + &2 * v)` THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`v:real`; `&1 - &2 * v`] REAL_LE_MUL) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "om") (CONJUNCTS_THEN2 (LABEL_TAC "hecke")
       STRIP_ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL
   [`n:real`; `lam:complex`; `f:complex->complex`; `M:real`;
    `s:num->bool`; `a:num->complex`; `omega:num->complex`; `m:int`;
    `y:real`] HECKE_EULER_PRODUCT_BOUND_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C3:real` (LABEL_TAC "euler")) THEN
  SUBGOAL_THEN
   `?sig. !p. sig p 0 = Cx(&1) /\ sig p 1 = (a:num->complex) p /\
              !r. sig p (r + 2) = a p * sig p (r + 1) - omega p * sig p r`
  (X_CHOOSE_THEN `sig:num->num->complex` (LABEL_TAC "sig")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN GEN_TAC THEN
    MATCH_ACCEPT_TAC HECKE_RECURRENCE_EXISTS;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < C3` ASSUME_TAC THENL
   [USE_THEN "euler" (MP_TAC o SPECL
     [`{}:num->bool`; `&3 / &2`; `sig:num->num->complex`; `\p:num. 0`]) THEN
    REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; PRODUCT_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:int` (X_CHOOSE_THEN `k0:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) o
    MATCH_MP INT_SIGN_MUL_NUM_EXISTS) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_SIGN_MUL_NUM) THEN
  DISCH_THEN(LABEL_TAC "div" o el 3 o CONJUNCTS) THEN
  EXISTS_TAC
   `log C3 + &6 +
    sum {p | prime p /\ ~(p IN s) /\ p divides k0}
        (\p. norm((a:num->complex) p) pow 2)` THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\p:num. if p IN {p | prime p /\ ~(p IN s)}
             then norm((a:num->complex) p) pow 2 * &p rpow (--x) else &0`;
    `0`;
    `log(&1 / (x - &1)) + log C3 + &6 +
     sum {p | prime p /\ ~(p IN s) /\ p divides k0}
         (\p. norm((a:num->complex) p) pow 2)`]
   REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
  REWRITE_TAC[FROM_0; LE_0] THEN
  MP_TAC(ISPECL
   [`\p:num. norm((a:num->complex) p) pow 2 * &p rpow (--x)`;
    `{p | prime p /\ ~(p IN s)}`] REAL_SUMMABLE_RESTRICT) THEN
  MP_TAC(ISPECL
   [`{p | prime p /\ ~(p IN s)}`;
    `\p:num. norm((a:num->complex) p) pow 2 * &p rpow (--x)`]
   REAL_INFSUM_RESTRICT) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> REWRITE_TAC[th1; th2])) THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `p:num` THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_LE_REFL] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    SIMP_TAC[REAL_LE_POW_2; RPOW_POS_LE; REAL_POS];
    ALL_TAC] THEN
  X_GEN_TAC `N:num` THEN REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
  ABBREV_TAC `t = {p | p IN 0..N /\ p IN {p | prime p /\ ~(p IN s)}}` THEN
  SUBGOAL_THEN
   `FINITE(t:num->bool) /\
    !p. p IN t ==> prime p /\ ~(p IN s) /\ p <= N`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN
    SIMP_TAC[IN_ELIM_THM; IN_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN t
        ==> &0 < &p /\ &1 <= &p /\ &0 <= &p rpow (--x) /\
            &p rpow (--x) <= &1 / &2`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&2 <= &p` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_SIMP_TAC[PRIME_GE_2];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      SIMP_TAC[RPOW_POS_LE; REAL_POS];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&p rpow (-- &1)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1;
                     REAL_ARITH `&2 <= p ==> &0 < p`] THEN
        REWRITE_TAC[real_div; REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum t (\p. norm((a:num->complex) p) pow 2 * &p rpow (--x)) =
    sum {p | p IN t /\ ~(p divides k0)}
        (\p. norm(a p) pow 2 * &p rpow (--x)) +
    sum {p | p IN t /\ p divides k0}
        (\p. norm(a p) pow 2 * &p rpow (--x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SUM_RESTRICT_SET] THEN ASM_SIMP_TAC[GSYM SUM_ADD] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `s1 <= l + c + b4 /\ s2 <= kb ==> s1 + s2 <= l + c + b4 + kb`) THEN
  CONJ_TAC THENL
   [ABBREV_TAC `u = {p | p IN t /\ ~(p divides k0)}` THEN
    SUBGOAL_THEN
     `FINITE(u:num->bool) /\ (!p. p IN u ==> p IN t /\ ~(p divides k0))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\p j. sum(0..j) (\r. norm((sig:num->num->complex) p r) pow 2 *
                             (&p rpow (--x)) pow r)`;
      `\p:num. exp(norm((a:num->complex) p) pow 2 * &p rpow (--x) -
                   &3 * (&p rpow (--x)) pow 2)`;
      `u:num->bool`; `C3 / (x - &1)`] lemma1) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(p:num) IN t` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `prime p /\ ~(p IN s)` STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        USE_THEN "pt" (MP_TAC o SPEC `p:num`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        USE_THEN "sig" (STRIP_ASSUME_TAC o SPEC `p:num`) THEN
        REWRITE_TAC[REAL_EXP_POS_LE] THEN CONJ_TAC THENL
         [GEN_TAC THEN SIMP_TAC[SUM_CLAUSES_LEFT; LE_0] THEN
          ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; real_pow] THEN
          MATCH_MP_TAC(REAL_ARITH
           `&0 <= s ==> &0 < &1 pow 2 * &1 + s`) THEN
          MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
          REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
          ASM_SIMP_TAC[REAL_LE_POW_2; REAL_POW_LE];
          ALL_TAC] THEN
        X_GEN_TAC `B:real` THEN DISCH_TAC THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         `(&1 - norm((omega:num->complex) p) pow 2 *
                (&p rpow (--x)) pow 2) *
          exp(norm((a:num->complex) p) pow 2 * &p rpow (--x) -
              norm(omega p) pow 2 * (&p rpow (--x)) pow 2)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC lemma2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
          MATCH_MP_TAC REAL_POW_1_LE THEN REWRITE_TAC[NORM_POS_LE] THEN
          USE_THEN "om" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC HECKE_RECURRENCE_NORM_POW_2_LOWER_BOUND THEN
          EXISTS_TAC `(sig:num->num->complex) p` THEN ASM_REWRITE_TAC[]];
        X_GEN_TAC `J:num->num` THEN
        USE_THEN "euler" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM REAL_EXP_SUM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`exp(sum u (\p. norm((a:num->complex) p) pow 2 * &p rpow (--x) -
                      &3 * (&p rpow (--x)) pow 2))`;
      `C3 / (x - &1)`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT; LOG_EXP] THEN
    SUBGOAL_THEN `log(C3 / (x - &1)) = log(&1 / (x - &1)) + log C3`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `C3 / (x - &1) = C3 * &1 / (x - &1)` SUBST1_TAC THENL
       [REWRITE_TAC[real_div; REAL_MUL_LID]; ALL_TAC] THEN
      MP_TAC(ISPECL [`C3:real`; `&1 / (x - &1)`] LOG_MUL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_DIV; REAL_SUB_LT; REAL_LT_01];
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_SUB; SUM_LMUL] THEN
    MATCH_MP_TAC(REAL_ARITH
     `z <= &2 ==> s - &3 * z <= l + c ==> s <= l + c + &6`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum u (\p. &p rpow (-- &2))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(p:num) IN t` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      USE_THEN "pt" (MP_TAC o SPEC `p:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_SIMP_TAC[GSYM RPOW_POW; RPOW_POS_LT; RPOW_RPOW;
                   REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum(1..N) (\k. &k rpow (-- &2))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_NUMSEG] THEN X_GEN_TAC `p:num` THEN
        DISCH_TAC THEN
        SUBGOAL_THEN `prime p /\ p <= N` STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS]];
      MP_TAC(SPECL [`&2`; `N:num`] SUM_RPOW_NEG_LE) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum {p | p IN t /\ p divides k0}
        (\p. norm((a:num->complex) p) pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "pt" (MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:num | p divides k0}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    REWRITE_TAC[REAL_LE_POW_2]]);;

let RANKIN_ESTIMATE_CUSPIDAL = prove
 (`!n lam f M s a omega.
        continuously_differentiable 2 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane ==> norm(f z) <= M) /\
        (!z. z IN upper_halfplane
             ==> hyperbolic_laplacian n f z = lam * f z) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        (!y. &0 < y ==> horocycle_coefficient f (&0) y = Cx(&0)) /\
        (!p. prime p /\ ~(p IN s) ==> norm(omega p) <= &1) /\
        (!p z. prime p /\ ~(p IN s) /\ z IN upper_halfplane
               ==> a p * f z =
                   (omega p * f(Cx(&p) * z) +
                    vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p)))) /
                   Cx(sqrt(&p)))
        ==> ?C. !x. &1 < x /\ x < &2
                    ==> real_summable {p | prime p /\ ~(p IN s)}
                          (\p. norm(a p) pow 2 * &p rpow (--x)) /\
                        real_infsum {p | prime p /\ ~(p IN s)}
                          (\p. norm(a p) pow 2 * &p rpow (--x))
                        <= log(&1 / (x - &1)) + C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:complex->complex`
    HOROCYCLE_COEFFICIENT_NONZERO_CUSPIDAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `y:real`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC RANKIN_ESTIMATE_GEN THEN
  MAP_EVERY EXISTS_TAC
   [`n:real`; `lam:complex`; `f:complex->complex`; `M:real`;
    `omega:num->complex`; `m:int`; `y:real`] THEN
  ASM_SIMP_TAC[]);;

let RANKIN_ESTIMATE_HOLOMORPHIC = prove
 (`!k f M s lam chi.
        f holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> Im z rpow (k / &2) * norm(f z) <= M) /\
        ~(?c. !z. z IN upper_halfplane ==> f z = c) /\
        (!p. prime p /\ ~(p IN s) ==> norm(chi p) <= &1) /\
        (!p z. prime p /\ ~(p IN s) /\ z IN upper_halfplane
               ==> lam p * f z =
                   Cx(&p rpow (k - &1)) * chi p * f(Cx(&p) * z) +
                   vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p))) / Cx(&p))
        ==> ?C. !x. &1 < x /\ x < &2
                    ==> real_summable {p | prime p /\ ~(p IN s)}
                          (\p. norm(lam p / Cx(&p rpow ((k - &1) / &2)))
                               pow 2 * &p rpow (--x)) /\
                        real_infsum {p | prime p /\ ~(p IN s)}
                          (\p. norm(lam p / Cx(&p rpow ((k - &1) / &2)))
                               pow 2 * &p rpow (--x))
                        <= log(&1 / (x - &1)) + C`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "per")
   (CONJUNCTS_THEN2 (LABEL_TAC "bd") (CONJUNCTS_THEN2 (LABEL_TAC "nc")
    (CONJUNCTS_THEN2 (LABEL_TAC "ab") (LABEL_TAC "hecke")))))) THEN
  MP_TAC(ISPEC `f:complex->complex`
    HOROCYCLE_COEFFICIENT_NONZERO_HOLOMORPHIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `y:real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:real`; `Cx(k / &2 * (&1 - k / &2))`;
    `\z. Cx(Im z rpow (k / &2)) * (f:complex->complex) z`;
    `M:real`; `s:num->bool`;
    `\p:num. (lam:num->complex) p / Cx(&p rpow ((k - &1) / &2))`;
    `chi:num->complex`; `m:int`; `y:real`] RANKIN_ESTIMATE_GEN) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane ==> &0 < Im z rpow (k / &2)`
  (LABEL_TAC "pos") THENL
   [REWRITE_TAC[upper_halfplane; IN_ELIM_THM] THEN SIMP_TAC[RPOW_POS_LT];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
    REWRITE_TAC[OPEN_UPPER_HALFPLANE;
                CONTINUOUSLY_DIFFERENTIABLE_CX_IM_RPOW] THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID] THEN AP_TERM_TAC THEN
    USE_THEN "per" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    USE_THEN "bd" (MP_TAC o SPEC `z:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "pos" (MP_TAC o SPEC `z:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC HYPERBOLIC_LAPLACIAN_RPOW_MUL_HOLOMORPHIC THEN
    EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; SUBSET_REFL];
    MAP_EVERY X_GEN_TAC [`p:num`; `z:complex`] THEN STRIP_TAC THEN
    REWRITE_TAC[IM_MUL_CX; IM_DIV_CX; IM_ADD; IM_CX; REAL_ADD_RID] THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    USE_THEN "hecke" (MP_TAC o SPECL [`p:num`; `z:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &p` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&p rpow (k - &1) =
      &p rpow ((k - &1) / &2) * &p rpow ((k - &1) / &2) /\
      &p rpow (k / &2) = &p rpow ((k - &1) / &2) * sqrt(&p)`
    (fun th -> REWRITE_TAC[RPOW_MUL; RPOW_DIV; th]) THENL
     [ASM_SIMP_TAC[GSYM RPOW_SQRT; GSYM RPOW_ADD; REAL_LT_IMP_LE] THEN
      CONJ_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(Cx(&p rpow ((k - &1) / &2)) = Cx(&0)) /\
      ~(Cx(sqrt(&p)) = Cx(&0)) /\
      Cx(sqrt(&p)) pow 2 = Cx(&p)`
    MP_TAC THENL
     [REWRITE_TAC[CX_INJ; GSYM CX_POW] THEN
      ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE; REAL_LT_IMP_NZ; RPOW_POS_LT;
                   SQRT_POS_LT];
      ALL_TAC] THEN
    REWRITE_TAC[CX_MUL; CX_DIV] THEN
    SPEC_TAC(`vsum {b | b < p}
                (\b. (f:complex->complex)((z + Cx(&b)) / Cx(&p)))`,
             `S:complex`) THEN
    SPEC_TAC(`(f:complex->complex)(Cx(&p) * z)`,`F1:complex`) THEN
    SPEC_TAC(`(f:complex->complex) z`,`F0:complex`) THEN
    SPEC_TAC(`Cx(&p rpow ((k - &1) / &2))`,`U:complex`) THEN
    SPEC_TAC(`Cx(sqrt(&p))`,`V:complex`) THEN
    SPEC_TAC(`Cx(&p)`,`P:complex`) THEN
    SPEC_TAC(`Cx(Im z rpow (k / &2))`,`Y:complex`) THEN
    SPEC_TAC(`(lam:num->complex) p`,`L:complex`) THEN
    SPEC_TAC(`(chi:num->complex) p`,`X:complex`) THEN
    CONV_TAC COMPLEX_FIELD;
    MP_TAC(ISPECL
     [`f:complex->complex`; `\y:real. Cx(y rpow (k / &2))`; `m:int`;
      `y:real`] HOROCYCLE_COEFFICIENT_IM_LMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON];
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ] THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC RPOW_POS_LT THEN
    ASM_REWRITE_TAC[]]);;
