(* ========================================================================= *)
(* Harmonic functions of weight one on the upper half-plane: the shadow of   *)
(* a square integrable function with the transformation law of a modular     *)
(* form of weight one is a holomorphic cusp form of weight one.              *)
(*                                                                           *)
(* For an integer k and a function f:complex->complex,                       *)
(*                                                                           *)
(*   shadow_operator k f z =                                                 *)
(*     Cx(&2) * ii * Cx(Im z zpow k) * cnj(wirtinger_dbar f z)               *)
(*                                                                           *)
(* is 2 i y^k cnj(dbar f(z)) at z = x + i y, with the Wirtinger derivative   *)
(* dbar f = (f_x + i f_y) / 2 = wirtinger_dbar f of 100/green.ml. It is the  *)
(* operator usually called xi_k in the theory of harmonic Maass forms, and   *)
(* its value on such a form is called the shadow. "Continuously              *)
(* differentiable" is continuously_differentiable 1 upper_halfplane f of     *)
(* Modular/horocycle_coefficients.ml, f_x(z) and f_y(z) are                  *)
(* frechet_derivative f (at z) (Cx(&1)) and frechet_derivative f (at z) ii,  *)
(* and "f has the character c at the level n" is the law of                  *)
(* cusp_forms_character (Modular/congruence_forms.ml):                       *)
(*                                                                           *)
(*   !g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane              *)
(*         ==> modular_slash k g f z = c(num_of_int(g$2$2 rem &n)) * f z     *)
(*                                                                           *)
(* Square integrability near the cusps is stated with integrals over         *)
(* subsets of complex = real^2 (Multivariate/integration.ml), in weight one  *)
(* for the function |f|^2 / y:                                               *)
(*                                                                           *)
(*   (\z. lift(norm(f z) pow 2 / Im z)) integrable_on                        *)
(*   {z | &0 <= Re z /\ Re z <= h /\ b <= Im z}                              *)
(*                                                                           *)
(* Main results (H is the upper half-plane):                                 *)
(*   SHADOW_OPERATOR_MODULAR_SLASH, SHADOW_OPERATOR_MODULAR_SLASH_GEN,       *)
(*     MODULAR_SLASH_CNJ_SHADOW_OPERATOR, SHADOW_OPERATOR_AFFINE,            *)
(*     SHADOW_OPERATOR_DILATION, SHADOW_OPERATOR_PERIODIC,                   *)
(*     SHADOW_OPERATOR_EQ, _ADD, _LMUL, _VSUM, _EQ_0: the rules.             *)
(*     xi_k(f |_k g) = (xi_k f) |_(2-k) g for g in the modular group, with   *)
(*     the factor det(g)^(1-k) for an integer matrix g of positive           *)
(*     determinant; the slash of weight 2 - k of \z. cnj(xi_k f(--cnj z))    *)
(*     by the matrix with the rows (a,b), (c,d) is the function of this      *)
(*     kind for the slash of f by the matrix with the rows (a,-b), (-c,d);   *)
(*     xi_k of f(r z + t), r and t real, is r^(1-k) (xi_k f)(r z + t);       *)
(*     xi_k is conjugate linear, depends only on f near z, and for a         *)
(*     differentiable f it vanishes at a point z off the real axis iff f     *)
(*     is complex differentiable at z.                                       *)
(*   HOLOMORPHIC_PERIODIC_SQUARE_INTEGRABLE, _QSERIES: a holomorphic f on H  *)
(*     of period h > 0 with |f|^2 / y integrable over a strip                *)
(*     0 <= Re z <= h, b <= Im z tends to 0 at +i oo; so it is the sum on    *)
(*     H of its series in nome h with vanishing constant term.               *)
(*   SHADOW_OPERATOR_PERIODIC_SQUARE_INTEGRABLE, _QSERIES: let f be          *)
(*     continuously differentiable on H, of period h, with |f|^2 / y         *)
(*     integrable over such a strip. If xi_1 f is holomorphic on H, it       *)
(*     tends to 0 at +i oo and is the sum of its series in nome h with       *)
(*     vanishing constant term.                                              *)
(*   HOLOMORPHIC_ON_SHADOW_OPERATOR, WIRTINGER_DBAR_SHADOW_OPERATOR: for f   *)
(*     twice continuously differentiable on an open set s, xi_1 f is         *)
(*     holomorphic on s iff y (f_xx + f_yy) = i f_x - f_y on s, the Laplace  *)
(*     equation of weight one. HOLOMORPHIC_ON_SHADOW_OPERATOR_HYPERBOLIC_    *)
(*     LAPLACIAN: on H this says that sqrt(y) f is an eigenfunction with     *)
(*     the eigenvalue 1/4 of hyperbolic_laplacian (&1), by                   *)
(*     HYPERBOLIC_LAPLACIAN_RPOW_MUL: Delta_k (y^a f) =                      *)
(*     y^a (Delta_k f - 2 a y f_y) + a (1 - a) y^a f.                        *)
(*   SHADOW_OPERATOR_CUSP_FORMS_CHARACTER,                                   *)
(*     CNJ_SHADOW_OPERATOR_CUSP_FORMS_CHARACTER: let n > 0, c a Dirichlet    *)
(*     character mod n, and f continuously differentiable on H with the      *)
(*     character c at the level n in weight one, such that xi_1 f is         *)
(*     holomorphic on H and, for every g in the modular group,               *)
(*     |f |_1 g|^2 / y is integrable over the strip 0 <= Re z <= 1,          *)
(*     1 <= Im z. Then xi_1 f is in cusp_forms_character (&1) n of the       *)
(*     conjugate character, and \z. cnj(xi_1 f(--cnj z)) is in               *)
(*     cusp_forms_character (&1) n c.                                        *)
(*   CUSP_FORMS_CHARACTER_SQUARE_INTEGRABLE,                                 *)
(*     HARMONIC_WEIGHT_ONE_CUSP_FORMS_CHARACTER: a holomorphic f with the    *)
(*     character c that is square integrable in this sense is in             *)
(*     cusp_forms_character (&1) n c; so is f in the last theorem if         *)
(*     xi_1 f vanishes on H.                                                 *)
(*   SHADOW_OPERATOR_HECKE_RELATION, CNJ_SHADOW_OPERATOR_HECKE_RELATION: if  *)
(*     a f(z) = w f(p z) + (1 / p) sum_(b < p) f((z + b) / p) on H for a     *)
(*     number p > 0 and complex a and w, then the same relation holds for    *)
(*     xi_1 f with cnj a and cnj w, and, if f has the period 1, for          *)
(*     \z. cnj(xi_1 f(--cnj z)) with a and w.                                *)
(*   HARMONIC_WEIGHT_ONE_HECKE_CUSP_FORM: under the hypotheses of            *)
(*     SHADOW_OPERATOR_CUSP_FORMS_CHARACTER a function f that does not       *)
(*     vanish on H yields an element of cusp_forms_character (&1) n c that   *)
(*     does not vanish on H and satisfies every relation of this form that   *)
(*     f satisfies: f itself if xi_1 f = 0, the reflected shadow otherwise.  *)
(*   HYPERBOLIC_LAPLACIAN_NEG_CNJ: the Laplacian of weight k of              *)
(*     \w. f(--cnj w) at z is the Laplacian of weight -k of f at --cnj z.    *)
(*                                                                           *)
(* General lemmas, in the first sections:                                    *)
(*   - CONTINUOUSLY_DIFFERENTIABLE_COMPOSE: the composition of n times       *)
(*     continuously differentiable maps; FRECHET_DERIVATIVE_SYMMETRIC,       *)
(*     CONTINUOUSLY_DIFFERENTIABLE_2_SYMMETRIC: the second derivative is     *)
(*     symmetric (for f differentiable near z whose derivatives in the       *)
(*     directions h and k are differentiable at z), from                     *)
(*     SECOND_DIFFERENCE_FRECHET_DERIVATIVE.                                 *)
(*   - Wirtinger derivatives: the derivative of a differentiable f is        *)
(*     h |-> dz f * h + dbar f * cnj h, and this determines dz f and dbar f  *)
(*     (FRECHET_DERIVATIVE_WIRTINGER, WIRTINGER_UNIQUE); hence the rules     *)
(*     for sums, products, conjugates, finite sums and compositions with     *)
(*     holomorphic maps (WIRTINGER_DBAR_ADD, _LMUL, _MUL, _VSUM,             *)
(*     _HOLOMORPHIC_MUL, _HOLOMORPHIC_COMPOSE, _CNJ_WIRTINGER_DZ).           *)
(*   - FUBINI_COMPLEX: Fubini's theorem on complex = real^2, in the          *)
(*     coordinates complex(x,y). INTEGRABLE_HALFLINE_LT_INV: a nonnegative   *)
(*     integrable function on a half-line is less than 1 / x at              *)
(*     arbitrarily large x (NOT_INTEGRABLE_INV_HALFLINE: 1 / x is not        *)
(*     integrable there).                                                    *)
(*   - HAS_VECTOR_DERIVATIVE_RE_INCREASING, HAS_VECTOR_DERIVATIVE_EXP_DIV_   *)
(*     GROWTH: a complex function u of a real variable with                  *)
(*     u' = exp(2 a y) / y for y > 0, a >= 0, has exp(-a y) |u(y)| >= e > 0  *)
(*     for all large y.                                                      *)
(*   - HOLOMORPHIC_PERIODIC_QCOEFFICIENT_LIM_NULL: a periodic holomorphic    *)
(*     function on a half-plane that tends to 0 at +i oo is the sum of its   *)
(*     series in the nome, with vanishing constant term.                     *)
(*                                                                           *)
(* Method. The Fourier coefficients c_m(y) of f on horocycles                *)
(* (horocycle_coefficient f m y) satisfy                                     *)
(*   (exp(2 pi m y) c_m(y))' = -2 i exp(2 pi m y) c_m(dbar f)(y)             *)
(* (HAS_VECTOR_DERIVATIVE_HOROCYCLE_COEFFICIENT_DBAR), since the             *)
(* coefficient of f_x is 2 pi i m c_m and that of f_y is c_m'. So a          *)
(* holomorphic f of period 1 has c_m(y) = a_m exp(-2 pi m y)                 *)
(* (HOROCYCLE_COEFFICIENT_HOLOMORPHIC), and it is the sum of the a_m q^m if  *)
(* a_m = 0 for m < 0 (HOROCYCLE_COEFFICIENT_QSERIES, from the expansion      *)
(* theorem HOROCYCLE_COEFFICIENT_SYMMETRIC_SUMS of                           *)
(* Modular/horocycle_coefficients.ml). By Fubini's theorem and Bessel's      *)
(* inequality, square integrability over the strip makes every c_m(y)        *)
(* small at arbitrarily large y                                              *)
(* (HOROCYCLE_COEFFICIENT_SQUARE_INTEGRABLE_SMALL); this is the only use     *)
(* of the hypothesis. For holomorphic f it gives a_m = 0 for m <= 0. For     *)
(* the shadow s = xi_1 f with the coefficients s_m exp(-2 pi m y),           *)
(*   (exp(2 pi m y) c_m(y))' = cnj(s_(-m)) exp(4 pi m y) / y                 *)
(* (HAS_VECTOR_DERIVATIVE_HOROCYCLE_COEFFICIENT_SHADOW), so for m >= 0 a     *)
(* nonzero s_(-m) makes |c_m(y)| >= e > 0 for all large y, like log y for    *)
(* m = 0 and like exp(2 pi m y) / y for m > 0; hence s_m = 0 for m <= 0.     *)
(* Other periods and the cusps are reduced to this by z |-> h z and by       *)
(* the slash rule; the period n of f |_1 g and the strip of width n come     *)
(* from the translates g T^j.                                                *)
(* ========================================================================= *)

needs "Modular/horocycle_coefficients.ml";;
needs "Modular/congruence_forms.ml";;
needs "100/green.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: compositions of n times continuously differentiable       *)
(* maps, and the symmetry of the second derivative.                          *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUSLY_DIFFERENTIABLE_COMPOSE = prove
 (`!n (f:real^N->real^P) (g:real^M->real^N) s t.
        open s /\ open t /\
        continuously_differentiable n s g /\
        continuously_differentiable n t f /\
        (!x. x IN s ==> g x IN t)
        ==> continuously_differentiable n s (\x. f(g x))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[continuously_differentiable] THEN REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `t:real^N->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `continuously_differentiable n s (g:real^M->real^N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MONO THEN
    EXISTS_TAC `SUC n` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[continuously_differentiable]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HAS_DERIVATIVE THEN
  EXISTS_TAC
   `\x h. frechet_derivative (f:real^N->real^P) (at (g x))
            (frechet_derivative (g:real^M->real^N) (at x) h)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`g:real^M->real^N`; `f:real^N->real^P`;
      `frechet_derivative (g:real^M->real^N) (at x)`;
      `frechet_derivative (f:real^N->real^P) (at (g(x:real^M)))`;
      `x:real^M`] DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
    ALL_TAC] THEN
  X_GEN_TAC `h:real^M` THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ THEN
  EXISTS_TAC
   `\x. vsum (1..dimindex(:N))
          (\i. (frechet_derivative (g:real^M->real^N) (at x) h)$i %
               frechet_derivative (f:real^N->real^P) (at (g x))
                                  (basis i))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `linear(frechet_derivative (f:real^N->real^P) (at (g(x:real^M))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM BASIS_EXPANSION] THEN
    ASM_SIMP_TAC[LINEAR_VSUM; FINITE_NUMSEG; o_DEF; LINEAR_CMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_VSUM THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`n:num`; `\(a:real^1) (v:real^P). drop a % v`;
    `\x. lift((frechet_derivative (g:real^M->real^N) (at x) h)$i)`;
    `\x. frechet_derivative (f:real^N->real^P) (at (g(x:real^M))) (basis i)`;
    `s:real^M->bool`] CONTINUOUSLY_DIFFERENTIABLE_BILINEAR) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[bilinear; linear; DROP_ADD; DROP_CMUL] THEN
    REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC;
    MP_TAC(ISPECL
     [`n:num`; `\x. frechet_derivative (g:real^M->real^N) (at x) h`;
      `\v:real^N. lift(v$i)`; `s:real^M->bool`]
     CONTINUOUSLY_DIFFERENTIABLE_LINEAR_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                LIFT_ADD; LIFT_CMUL];
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`\w. frechet_derivative (f:real^N->real^P) (at w) (basis i)`;
      `g:real^M->real^N`; `s:real^M->bool`; `t:real^N->bool`]) THEN
    ASM_REWRITE_TAC[]]);;

let DIFFERENTIABLE_COMPLEX_LMUL = prove
 (`!f:real^N->complex c z.
        f differentiable (at z) ==> (\x. c * f x) differentiable (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^N->complex`; `\u:complex. c * u`; `z:real^N`]
    DIFFERENTIABLE_CHAIN_AT) THEN
  ASM_SIMP_TAC[o_DEF; DIFFERENTIABLE_LINEAR; LINEAR_COMPLEX_MUL]);;

let FRECHET_DERIVATIVE_NEG_CNJ = prove
 (`!f:complex->real^N z.
        f differentiable (at (--cnj z))
        ==> frechet_derivative (\w. f(--cnj w)) (at z) =
            \h. frechet_derivative f (at (--cnj z)) (--cnj h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN
  MP_TAC(ISPECL
   [`\w:complex. --cnj w`; `f:complex->real^N`; `\w:complex. --cnj w`;
    `frechet_derivative (f:complex->real^N) (at (--cnj z))`; `z:complex`]
   DIFF_CHAIN_AT) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
  REWRITE_TAC[linear; CNJ_ADD; COMPLEX_CMUL; CNJ_MUL; CNJ_CX] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let SECOND_DIFFERENCE_FRECHET_DERIVATIVE = prove
 (`!f:real^M->real^N s z h k e.
        open s /\ z IN s /\ (!x. x IN s ==> f differentiable (at x)) /\
        (\x. frechet_derivative f (at x) h) differentiable (at z) /\ &0 < e
        ==> ?d. &0 < d /\
                !t. &0 < t /\ t < d
                    ==> norm(f(z + t % h + t % k) - f(z + t % h) -
                             f(z + t % k) + f z -
                             t pow 2 %
                             frechet_derivative
                               (\x. frechet_derivative f (at x) h) (at z) k)
                        <= e * t pow 2`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `l = frechet_derivative
          (\x. frechet_derivative (f:real^M->real^N) (at x) h) (at z)` THEN
  SUBGOAL_THEN
   `&0 < &2 * norm(h:real^M) + norm(k:real^M) + &1 /\
    &0 < norm(h:real^M) + norm(k:real^M) + &1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `h:real^M` NORM_POS_LE) THEN
    MP_TAC(ISPEC `k:real^M` NORM_POS_LE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FRECHET_DERIVATIVE_WORKS]) THEN
  ASM_REWRITE_TAC[HAS_DERIVATIVE_AT_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC
   `e / (&2 * norm(h:real^M) + norm(k:real^M) + &1)`)) THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d1"))) THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:real^M` o
    GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  ASM_REWRITE_TAC[SUBSET; IN_BALL; dist] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ball"))) THEN
  EXISTS_TAC `min r d1 / (norm(h:real^M) + norm(k:real^M) + &1)` THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MIN; REAL_LT_RDIV_EQ] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u. &0 <= u /\ u <= t
        ==> norm(u % h:real^M) <= t * norm h /\
            norm(t % k + u % h:real^M) <= t * (norm h + norm k) /\
            norm(u % h:real^M) < r /\ norm(u % h:real^M) < d1 /\
            norm(t % k + u % h:real^M) < r /\
            norm(t % k + u % h:real^M) < d1`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `norm(u % h:real^M) <= t * norm h /\
      norm(t % k + u % h:real^M) <= t * (norm h + norm k)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [REWRITE_TAC[NORM_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        REWRITE_TAC[NORM_POS_LE] THEN ASM_REAL_ARITH_TAC;
        DISCH_TAC THEN
        TRANS_TAC REAL_LE_TRANS
         `norm(t % k:real^M) + norm(u % h:real^M)` THEN
        REWRITE_TAC[NORM_TRIANGLE; REAL_ADD_LDISTRIB] THEN
        MATCH_MP_TAC(REAL_ARITH
         `a = y /\ b <= x ==> a + b <= x + y`) THEN
        ASM_REWRITE_TAC[NORM_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `t * norm(h:real^M) <= t * (norm h + norm(k:real^M) + &1) /\
      t * (norm(h:real^M) + norm(k:real^M)) <= t * (norm h + norm k + &1)`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      MP_TAC(ISPEC `k:real^M` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &0 <= drop x /\ drop x <= t
        ==> ((\u. (f:real^M->real^N)((z + t % k) + drop u % h) -
                  f(z + drop u % h) -
                  drop u % (t % (l:real^M->real^N) k))
             has_vector_derivative
             (frechet_derivative f (at ((z + t % k) + drop x % h)) h -
              frechet_derivative f (at (z + drop x % h)) h -
              t % l k)) (at x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^1` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `drop x`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ALONG_LINE THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN USE_THEN "ball" MATCH_MP_TAC THEN
      REWRITE_TAC[VECTOR_ARITH `z - ((z + a) + b):real^M = --(a + b)`;
                  VECTOR_ARITH `z - (z + b):real^M = --b`; NORM_NEG] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[has_vector_derivative] THEN
      MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN
      CONJ_TAC THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u. (f:real^M->real^N)((z + t % k) + drop u % h) -
         f(z + drop u % h) - drop u % (t % (l:real^M->real^N) k)`;
    `\x:real^1. \v:real^1.
        drop v %
        (frechet_derivative (f:real^M->real^N)
           (at ((z + t % k) + drop x % h)) h -
         frechet_derivative f (at (z + drop x % h)) h -
         t % (l:real^M->real^N) k)`;
    `vec 0:real^1`; `lift t`] MVT_GENERAL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; DROP_VEC; GSYM has_vector_derivative] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `x:real^1` THEN
      REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; DROP_VEC] THEN STRIP_TAC THEN
      MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE THEN
      ASM_SMT_TAC[];
      X_GEN_TAC `x:real^1` THEN
      REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; DROP_VEC] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; DROP_VEC; DROP_SUB; REAL_SUB_RZERO;
              VECTOR_MUL_LZERO; VECTOR_ADD_RID; VECTOR_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real^1` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `drop x` o check (is_forall o concl)) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `norm(frechet_derivative (f:real^M->real^N)
           (at ((z + t % k) + drop x % h)) h -
         frechet_derivative f (at (z + drop x % h)) h -
         t % (l:real^M->real^N) k) <= e * t`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `frechet_derivative (f:real^M->real^N)
           (at ((z + t % k) + drop x % h)) h -
      frechet_derivative f (at (z + drop x % h)) h -
      t % (l:real^M->real^N) k =
      (frechet_derivative f (at ((z + t % k) + drop x % h)) h -
       frechet_derivative f (at z) h -
       l(((z + t % k) + drop x % h) - z)) -
      (frechet_derivative f (at (z + drop x % h)) h -
       frechet_derivative f (at z) h -
       l((z + drop x % h) - z))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(VECTOR_ARITH
       `l1 - l2:real^N = c ==> a - b - c = (a - w - l1) - (b - w - l2)`) THEN
      ASM_SIMP_TAC[GSYM LINEAR_SUB; GSYM LINEAR_CMUL] THEN AP_TERM_TAC THEN
      VECTOR_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `e / (&2 * norm(h:real^M) + norm(k:real^M) + &1) *
      norm(((z + t % k) + drop x % h) - z:real^M) +
      e / (&2 * norm(h:real^M) + norm(k:real^M) + &1) *
      norm((z + drop x % h) - z:real^M)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(NORM_ARITH
       `norm(a:real^N) <= e1 /\ norm(b:real^N) <= e2
        ==> norm(a - b) <= e1 + e2`) THEN
      CONJ_TAC THENL
       [USE_THEN "d1" (MP_TAC o SPEC `(z + t % k) + drop x % h:real^M`) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[VECTOR_ARITH `((z + a) + b) - z:real^M = a + b`];
        USE_THEN "d1" (MP_TAC o SPEC `z + drop x % h:real^M`) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[VECTOR_ARITH `(z + b) - z:real^M = b`]];
      REWRITE_TAC[VECTOR_ARITH `((z + a) + b) - z:real^M = a + b`;
                  VECTOR_ARITH `(z + b) - z:real^M = b`] THEN
      REWRITE_TAC[GSYM REAL_ADD_LDISTRIB; real_div; GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      SUBGOAL_THEN
       `t * (norm(h:real^M) + norm(k:real^M)) + t * norm h <=
        t * (&2 * norm h + norm k + &1)`
      MP_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:real^M->real^N)(z + t % h + t % k) - f(z + t % h) -
    f(z + t % k) + f z - t pow 2 % (l:real^M->real^N) k =
    (f((z + t % k) + t % h) - f(z + t % h) - t % t % l k) -
    (f(z + t % k) - f z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[VECTOR_ARITH `(z + a) + b:real^M = z + b + a`;
                VECTOR_MUL_ASSOC; REAL_POW_2] THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    REAL_LE_TRANS)) THEN
  REWRITE_TAC[NORM_MUL; REAL_POW_2] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_RING `e * t * t:real = t * e * t`] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> abs t = t`; REAL_LE_LMUL_EQ]);;

let FRECHET_DERIVATIVE_SYMMETRIC = prove
 (`!f:real^M->real^N s z h k.
        open s /\ z IN s /\ (!x. x IN s ==> f differentiable (at x)) /\
        (\x. frechet_derivative f (at x) h) differentiable (at z) /\
        (\x. frechet_derivative f (at x) k) differentiable (at z)
        ==> frechet_derivative (\x. frechet_derivative f (at x) h) (at z) k =
            frechet_derivative (\x. frechet_derivative f (at x) k) (at z) h`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `a = frechet_derivative
          (\x. frechet_derivative (f:real^M->real^N) (at x) h) (at z) k` THEN
  ABBREV_TAC
   `b = frechet_derivative
          (\x. frechet_derivative (f:real^M->real^N) (at x) k) (at z) h` THEN
  ASM_CASES_TAC `a:real^N = b` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < norm(a - b:real^N) / &3` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ARITH `&0 < x / &3 <=> &0 < x`; NORM_POS_LT;
                    VECTOR_SUB_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:real^M->real^N`; `s:real^M->bool`; `z:real^M`; `h:real^M`;
    `k:real^M`; `norm(a - b:real^N) / &3`]
   SECOND_DIFFERENCE_FRECHET_DERIVATIVE) THEN
  MP_TAC(ISPECL
   [`f:real^M->real^N`; `s:real^M->bool`; `z:real^M`; `k:real^M`;
    `h:real^M`; `norm(a - b:real^N) / &3`]
   SECOND_DIFFERENCE_FRECHET_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `t = min d1 d2 / &2` THEN
  SUBGOAL_THEN `&0 < t /\ t < d1 /\ t < d2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o
    check (is_forall o concl))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `z + t % k + t % h:real^M = z + t % h + t % k`
  SUBST1_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(MATCH_MP (NORM_ARITH
     `norm(p - q - r + w - x:real^N) <= e /\
      norm(p - r - q + w - y:real^N) <= e
      ==> norm(x - y) <= &2 * e`) (CONJ th1 th2)))) THEN
  REWRITE_TAC[GSYM VECTOR_SUB_LDISTRIB; NORM_MUL; REAL_ABS_POW;
              REAL_NOT_LE] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> abs t = t`] THEN
  REWRITE_TAC[REAL_ARITH `&2 * n / &3 * t = t * &2 * n / &3`] THEN
  MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
  MP_TAC(ISPECL [`a:real^N`; `b:real^N`] NORM_SUB) THEN
  ASM_REAL_ARITH_TAC);;

let CONTINUOUSLY_DIFFERENTIABLE_2_SYMMETRIC = prove
 (`!f:real^M->real^N s z h k.
        open s /\ continuously_differentiable 2 s f /\ z IN s
        ==> frechet_derivative (\x. frechet_derivative f (at x) h) (at z) k =
            frechet_derivative (\x. frechet_derivative f (at x) k) (at z) h`,
  REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_2] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FRECHET_DERIVATIVE_SYMMETRIC THEN
  EXISTS_TAC `s:real^M->bool` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: Wirtinger derivatives. The derivative of f at z is        *)
(* h |-> wirtinger_dz f z * h + wirtinger_dbar f z * cnj h, and the two      *)
(* coefficients are determined by this.                                      *)
(* ------------------------------------------------------------------------- *)

let FRECHET_DERIVATIVE_WIRTINGER = prove
 (`!f z h. f differentiable (at z)
           ==> frechet_derivative f (at z) h =
               wirtinger_dz f z * h + wirtinger_dbar f z * cnj h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`;
                 `frechet_derivative (f:complex->complex) (at z)`;
                 `z:complex`] FRECHET_WIRTINGER) THEN
  ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let WIRTINGER_UNIQUE = prove
 (`!f f' a b z.
        (f has_derivative f') (at z) /\ (!h. f' h = a * h + b * cnj h)
        ==> wirtinger_dz f z = a /\ wirtinger_dbar f z = b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP FRECHET_WIRTINGER) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `Cx(&1)` th) THEN MP_TAC(SPEC `ii` th)) THEN
  REWRITE_TAC[CNJ_II; CNJ_CX] THEN MP_TAC II_NZ THEN
  CONV_TAC COMPLEX_FIELD);;

let WIRTINGER_DBAR_COMPLEX_DIFFERENTIABLE = prove
 (`!f z. f complex_differentiable (at z) ==> wirtinger_dbar f z = Cx(&0)`,
  MESON_TAC[WIRTINGER_DBAR_EQ_ZERO;
            COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE]);;

let WIRTINGER_DBAR_TRANSFORM_WITHIN_OPEN = prove
 (`!f g s z.
        open s /\ z IN s /\ (!w. w IN s ==> f w = g w)
        ==> wirtinger_dbar f z = wirtinger_dbar g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WIRTINGER_DBAR_FRECHET] THEN
  SUBGOAL_THEN
   `frechet_derivative (f:complex->complex) (at z) =
    frechet_derivative g (at z)`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  EXISTS_TAC `s:complex->bool` THEN ASM_REWRITE_TAC[]);;

let WIRTINGER_DBAR_ADD = prove
 (`!f g z.
        f differentiable (at z) /\ g differentiable (at z)
        ==> wirtinger_dbar (\w. f w + g w) z =
            wirtinger_dbar f z + wirtinger_dbar g z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\w:complex. (f:complex->complex) w + g w`;
    `\h. frechet_derivative (f:complex->complex) (at z) h +
         frechet_derivative (g:complex->complex) (at z) h`;
    `wirtinger_dz f z + wirtinger_dz g z`;
    `wirtinger_dbar f z + wirtinger_dbar g z`; `z:complex`]
   WIRTINGER_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS; ETA_AX];
    X_GEN_TAC `h:complex` THEN
    ASM_SIMP_TAC[FRECHET_DERIVATIVE_WIRTINGER] THEN
    CONV_TAC COMPLEX_RING]);;

let WIRTINGER_DBAR_LMUL = prove
 (`!f c z.
        f differentiable (at z)
        ==> wirtinger_dbar (\w. c * f w) z = c * wirtinger_dbar f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\w:complex. c * (f:complex->complex) w`;
    `\h. c * frechet_derivative (f:complex->complex) (at z) h`;
    `c * wirtinger_dz f z`; `c * wirtinger_dbar f z`; `z:complex`]
   WIRTINGER_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`f:complex->complex`; `\u:complex. c * u`;
      `frechet_derivative (f:complex->complex) (at z)`;
      `\u:complex. c * u`; `z:complex`] DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS; HAS_DERIVATIVE_LINEAR;
                 LINEAR_COMPLEX_MUL];
    X_GEN_TAC `h:complex` THEN
    ASM_SIMP_TAC[FRECHET_DERIVATIVE_WIRTINGER] THEN
    CONV_TAC COMPLEX_RING]);;

let WIRTINGER_DBAR_VSUM = prove
 (`!f:A->complex->complex s z.
        FINITE s /\ (!i. i IN s ==> (f i) differentiable (at z))
        ==> wirtinger_dbar (\w. vsum s (\i. f i w)) z =
            vsum s (\i. wirtinger_dbar (f i) z)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    MATCH_MP_TAC WIRTINGER_DBAR_COMPLEX_DIFFERENTIABLE THEN
    REWRITE_TAC[COMPLEX_DIFFERENTIABLE_CONST];
    MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN STRIP_TAC THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`(f:A->complex->complex) a`;
      `\w. vsum s (\i. (f:A->complex->complex) i w)`; `z:complex`]
     WIRTINGER_DBAR_ADD) THEN
    ASM_SIMP_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC DIFFERENTIABLE_VSUM THEN ASM_SIMP_TAC[]]);;

let WIRTINGER_DBAR_MUL = prove
 (`!f g z.
        f differentiable (at z) /\ g differentiable (at z)
        ==> wirtinger_dbar (\w. f w * g w) z =
            wirtinger_dbar f z * g z + f z * wirtinger_dbar g z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\w:complex. (f:complex->complex) w * (g:complex->complex) w`;
    `\h. (f:complex->complex) z *
         frechet_derivative (g:complex->complex) (at z) h +
         frechet_derivative f (at z) h * g z`;
    `wirtinger_dz f z * (g:complex->complex) z +
     (f:complex->complex) z * wirtinger_dz g z`;
    `wirtinger_dbar f z * (g:complex->complex) z +
     (f:complex->complex) z * wirtinger_dbar g z`; `z:complex`]
   WIRTINGER_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`( * ):complex->complex->complex`; `f:complex->complex`;
      `g:complex->complex`;
      `frechet_derivative (f:complex->complex) (at z)`;
      `frechet_derivative (g:complex->complex) (at z)`; `z:complex`]
     HAS_DERIVATIVE_BILINEAR_AT) THEN
    ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL; GSYM FRECHET_DERIVATIVE_WORKS];
    X_GEN_TAC `h:complex` THEN
    ASM_SIMP_TAC[FRECHET_DERIVATIVE_WIRTINGER] THEN
    CONV_TAC COMPLEX_RING]);;

let WIRTINGER_DBAR_CNJ_WIRTINGER_DZ = prove
 (`!f z. f differentiable (at z)
         ==> wirtinger_dbar (\w. cnj(f w)) z = cnj(wirtinger_dz f z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\w:complex. cnj((f:complex->complex) w)`;
    `\h. cnj(frechet_derivative (f:complex->complex) (at z) h)`;
    `cnj(wirtinger_dbar f z)`; `cnj(wirtinger_dz f z)`; `z:complex`]
   WIRTINGER_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`f:complex->complex`; `cnj`;
      `frechet_derivative (f:complex->complex) (at z)`; `cnj`; `z:complex`]
     DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS; HAS_DERIVATIVE_LINEAR;
                 LINEAR_CNJ];
    X_GEN_TAC `h:complex` THEN
    ASM_SIMP_TAC[FRECHET_DERIVATIVE_WIRTINGER; CNJ_ADD; CNJ_MUL; CNJ_CNJ] THEN
    CONV_TAC COMPLEX_RING]);;

let WIRTINGER_DBAR_CX_IM = prove
 (`!z. wirtinger_dbar (\w. Cx(Im w)) z = ii / Cx(&2)`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`\w:complex. Cx(Im w)`; `\h:complex. Cx(Im h)`;
    `--ii / Cx(&2)`; `ii / Cx(&2)`; `z:complex`]
   WIRTINGER_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`Cx o Im`; `at(z:complex)`] HAS_DERIVATIVE_LINEAR) THEN
    REWRITE_TAC[LINEAR_CX_IM; o_DEF];
    X_GEN_TAC `h:complex` THEN
    REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX; RE_ADD; IM_ADD; complex_div;
                RE_MUL_CX; IM_MUL_CX; GSYM COMPLEX_MUL_ASSOC;
                COMPLEX_MUL_LNEG; RE_NEG; IM_NEG; RE_MUL_II; IM_MUL_II;
                GSYM CX_INV; RE_CNJ; IM_CNJ] THEN
    REAL_ARITH_TAC]);;

let WIRTINGER_DBAR_HOLOMORPHIC_COMPOSE = prove
 (`!f g g' z.
        (g has_complex_derivative g') (at z) /\ f differentiable (at (g z))
        ==> wirtinger_dbar (\w. f(g w)) z =
            wirtinger_dbar f (g z) * cnj g'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\w:complex. (f:complex->complex)(g w)`;
    `\h. frechet_derivative (f:complex->complex) (at (g(z:complex)))
                            (g' * h)`;
    `wirtinger_dz f ((g:complex->complex) z) * g'`;
    `wirtinger_dbar f ((g:complex->complex) z) * cnj g'`; `z:complex`]
   WIRTINGER_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`g:complex->complex`; `f:complex->complex`; `\h:complex. g' * h`;
      `frechet_derivative (f:complex->complex) (at (g(z:complex)))`;
      `z:complex`] DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS;
                    GSYM has_complex_derivative];
    X_GEN_TAC `h:complex` THEN
    ASM_SIMP_TAC[FRECHET_DERIVATIVE_WIRTINGER; CNJ_MUL] THEN
    CONV_TAC COMPLEX_RING]);;

let WIRTINGER_DBAR_HOLOMORPHIC_MUL = prove
 (`!f u u' z.
        (u has_complex_derivative u') (at z) /\ f differentiable (at z)
        ==> wirtinger_dbar (\w. u w * f w) z = u z * wirtinger_dbar f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\w:complex. (u:complex->complex) w * (f:complex->complex) w`;
    `\h. (u:complex->complex) z *
         frechet_derivative (f:complex->complex) (at z) h +
         (u' * h) * f z`;
    `(u:complex->complex) z * wirtinger_dz f z + u' * f z`;
    `(u:complex->complex) z * wirtinger_dbar f z`; `z:complex`]
   WIRTINGER_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`( * ):complex->complex->complex`; `u:complex->complex`;
      `f:complex->complex`; `\h:complex. u' * h`;
      `frechet_derivative (f:complex->complex) (at z)`; `z:complex`]
     HAS_DERIVATIVE_BILINEAR_AT) THEN
    ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL; GSYM FRECHET_DERIVATIVE_WORKS;
                    GSYM has_complex_derivative];
    X_GEN_TAC `h:complex` THEN
    ASM_SIMP_TAC[FRECHET_DERIVATIVE_WIRTINGER] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: Fubini's theorem on the complex plane (from the           *)
(* theorem for real^(1,1)finite_sum), and integrable functions on a          *)
(* half-line.                                                                *)
(* ------------------------------------------------------------------------- *)

let FUBINI_COMPLEX = prove
 (`!f:complex->real^N.
        f absolutely_integrable_on (:complex)
        ==> negligible {y | ~((\x. f(complex(drop x,drop y)))
                              absolutely_integrable_on (:real^1))} /\
            (\y. integral (:real^1) (\x. f(complex(drop x,drop y))))
            absolutely_integrable_on (:real^1) /\
            integral (:real^1)
              (\y. integral (:real^1) (\x. f(complex(drop x,drop y)))) =
            integral (:complex) f`,
  let lemma1 = prove
   (`!x y:real^1.
        (lambda i. (pastecart x y)$i):complex = complex(drop x,drop y)`,
    REPEAT GEN_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; complex;
             VECTOR_2] THEN
    SIMP_TAC[pastecart; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_1; ARITH;
             drop])
  and lemma2 = prove
   (`IMAGE (\w:real^(1,1)finite_sum. (lambda i. w$i):complex)
           (:real^(1,1)finite_sum) = (:complex)`,
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `z:complex` THEN
    EXISTS_TAC `pastecart (lift(Re z)) (lift(Im z))` THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; pastecart;
             DIMINDEX_FINITE_SUM; DIMINDEX_1; ARITH; RE_DEF; IM_DEF;
             lift])
  and lemma3 = prove
   (`dimindex(:(1,1)finite_sum) = dimindex(:2)`,
    REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2] THEN
    ARITH_TAC) in
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `\w:real^(1,1)finite_sum. (f:complex->real^N)(lambda i. w$i)`
    FUBINI_HAS_ABSOLUTE_INTEGRAL_ALT) THEN
  REWRITE_TAC[lemma1] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`f:complex->real^N`; `(:real^(1,1)finite_sum)`;
                   `I:num->num`] ABSOLUTELY_INTEGRABLE_TWIZZLE_EQ) THEN
    REWRITE_TAC[lemma3; PERMUTES_I; I_THM; lemma2] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:complex->real^N`; `(:real^(1,1)finite_sum)`;
                 `I:num->num`] INTEGRAL_TWIZZLE_EQ) THEN
  REWRITE_TAC[lemma3; PERMUTES_I; I_THM; lemma2] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let INTEGRABLE_HALFLINE_LT_INV = prove
 (`!g a c.
        g integrable_on {x | a <= drop x} /\
        (!x. a <= drop x ==> &0 <= drop(g x))
        ==> ?x. a <= drop x /\ c <= drop x /\ drop(g x) < inv(drop x)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `?x. a <= drop x /\ c <= drop x /\
        drop((g:real^1->real^1) x) < inv(drop x)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; REAL_NOT_LT;
    TAUT `~(p /\ q /\ r) <=> p /\ q ==> ~r`]) THEN
  ABBREV_TAC `i = drop(integral {x | a <= drop x} (g:real^1->real^1))` THEN
  ABBREV_TAC `d = max (max a c) (&1)` THEN
  SUBGOAL_THEN `a <= d /\ c <= d /\ &0 < d` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `d <= d * exp(abs i + &1)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MP_TAC(SPEC `abs i + &1` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`log`; `inv:real->real`; `d:real`; `d * exp(abs i + &1)`]
   REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LOG THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_MUL; REAL_EXP_POS_LT; LOG_EXP] THEN
  REWRITE_TAC[has_real_integral; o_DEF; IMAGE_LIFT_REAL_INTERVAL] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `interval[lift d,lift(d * exp(abs i + &1))] SUBSET
    {x:real^1 | a <= drop x}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTERVAL_1; IN_ELIM_THM; LIFT_DROP] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:real^1->real^1) integrable_on
    interval[lift d,lift(d * exp(abs i + &1))]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_ON_SUBINTERVAL THEN
    EXISTS_TAC `{x:real^1 | a <= drop x}` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(log d + abs i + &1) - log d <=
    drop(integral (interval[lift d,lift(d * exp(abs i + &1))])
                  (g:real^1->real^1))`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`\x:real^1. lift(inv(drop x))`; `g:real^1->real^1`;
      `interval[lift d,lift(d * exp(abs i + &1))]`;
      `lift((log d + abs i + &1) - log d)`;
      `integral (interval[lift d,lift(d * exp(abs i + &1))])
                (g:real^1->real^1)`] HAS_INTEGRAL_DROP_LE) THEN
    ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL; LIFT_DROP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`g:real^1->real^1`; `interval[lift d,lift(d * exp(abs i + &1))]`;
    `{x:real^1 | a <= drop x}`] INTEGRAL_SUBSET_DROP_LE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC);;

let NOT_INTEGRABLE_INV_HALFLINE = prove
 (`!a. &0 < a
       ==> ~((\x. lift(inv(drop x))) integrable_on {x | a <= drop x})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^1. lift(inv(drop x))`; `a:real`; `a:real`]
    INTEGRABLE_HALFLINE_LT_INV) THEN
  ASM_REWRITE_TAC[LIFT_DROP; REAL_LT_REFL; REAL_LE_INV_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: complex functions of a real variable. If the derivative   *)
(* has a nonnegative real part, the real part does not decrease; and a       *)
(* function with the derivative exp(2 a y) / y is bounded below by a         *)
(* multiple of exp(a y) for large y.                                         *)
(* ------------------------------------------------------------------------- *)

let HAS_VECTOR_DERIVATIVE_CX_EXP_DROP = prove
 (`!a t. ((\t. Cx(exp(a * drop t))) has_vector_derivative
          Cx(a * exp(a * drop t))) (at t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CX_EXP; CX_MUL] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
  COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING);;

let HAS_VECTOR_DERIVATIVE_RE_INCREASING = prove
 (`!f:real^1->complex f' a b.
        drop a <= drop b /\
        (!x. x IN interval[a,b]
             ==> (f has_vector_derivative f' x) (at x within interval[a,b]) /\
                 &0 <= Re(f' x))
        ==> Re(f a) <= Re(f b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^1->complex`; `f':real^1->complex`;
                 `a:real^1`; `b:real^1`]
    FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f':real^1->complex`; `interval[a:real^1,b]`;
    `(f:real^1->complex) b - f a`; `1`] HAS_INTEGRAL_COMPONENT_POS) THEN
  ASM_SIMP_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF; RE_SUB] THEN
  REAL_ARITH_TAC);;

let HAS_VECTOR_DERIVATIVE_EXP_DIV_GROWTH = prove
 (`!u:real^1->complex a.
        &0 <= a /\
        (!y. &0 < y
             ==> (u has_vector_derivative Cx(exp(&2 * a * y) / y))
                 (at (lift y)))
        ==> ?e c. &0 < e /\
                  !y. c <= y ==> e <= exp(--(a * y)) * norm(u(lift y))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `a = &0` THENL
   [UNDISCH_TAC
     `!y. &0 < y
          ==> ((u:real^1->complex) has_vector_derivative
               Cx(exp(&2 * a * y) / y)) (at (lift y))` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_NEG_0;
                    REAL_EXP_0; REAL_MUL_LID] THEN
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`&1`; `exp(&1 + norm((u:real^1->complex)(lift(&1))))`] THEN
    REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&1 <= y` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
       `e <= y ==> &1 <= e ==> &1 <= y`)) THEN
      MP_TAC(SPEC `&1 + norm((u:real^1->complex)(lift(&1)))`
        REAL_EXP_LE_X) THEN
      MP_TAC(ISPEC `(u:real^1->complex)(lift(&1))` NORM_POS_LE) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\t. (u:real^1->complex) t - clog(Cx(drop t))`;
      `\t:real^1. Cx(&1 / drop t) - inv(Cx(drop t))`;
      `lift(&1)`; `lift y`] HAS_VECTOR_DERIVATIVE_RE_INCREASING) THEN
    ASM_REWRITE_TAC[LIFT_DROP; IN_INTERVAL_1] THEN ANTS_TAC THENL
     [X_GEN_TAC `x:real^1` THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o SPEC `drop x`) THEN
          REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
          MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CLOG THEN
          REWRITE_TAC[RE_CX] THEN ASM_REAL_ARITH_TAC];
        REWRITE_TAC[GSYM CX_INV; GSYM CX_SUB; RE_CX; real_div;
                    REAL_MUL_LID; REAL_SUB_REFL; REAL_LE_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM CX_LOG; REAL_LT_01; LOG_1; RE_SUB; RE_CX] THEN
    SUBGOAL_THEN
     `&1 + norm((u:real^1->complex)(lift(&1))) <= log y`
    MP_TAC THENL
     [ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN
      ASM_SIMP_TAC[EXP_LOG];
      ALL_TAC] THEN
    MP_TAC(SPEC `(u:real^1->complex)(lift y)` COMPLEX_NORM_GE_RE_IM) THEN
    MP_TAC(SPEC `(u:real^1->complex)(lift(&1))` COMPLEX_NORM_GE_RE_IM) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `k = Re((u:real^1->complex)(lift(&1))) - exp(&2 * a) / (&2 * a)` THEN
  MAP_EVERY EXISTS_TAC [`&1 / &4`; `&1 + &4 * abs k / a`] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= y /\ &4 * abs k <= a * y` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= &4 * abs k / a` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&4 * abs k = a * (&4 * abs k / a)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. (u:real^1->complex) t -
         cexp(Cx(&2 * a) * Cx(drop t)) / (Cx(&2 * a) * Cx(drop t))`;
    `\t:real^1. Cx(exp(&2 * a * drop t) / drop t) -
                (cexp(Cx(&2 * a) * Cx(drop t)) / Cx(drop t) -
                 cexp(Cx(&2 * a) * Cx(drop t)) /
                 (Cx(&2 * a) * Cx(drop t) pow 2))`;
    `lift(&1)`; `lift y`] HAS_VECTOR_DERIVATIVE_RE_INCREASING) THEN
  ASM_REWRITE_TAC[LIFT_DROP; IN_INTERVAL_1] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:real^1` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < drop x` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `drop x`) THEN
        ASM_REWRITE_TAC[LIFT_DROP];
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
        COMPLEX_DIFF_TAC THEN
        SUBGOAL_THEN `~(Cx(&2 * a) = Cx(&0)) /\ ~(Cx(drop x) = Cx(&0))`
        MP_TAC THENL
         [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC;
          CONV_TAC COMPLEX_FIELD]];
      REWRITE_TAC[GSYM CX_MUL; GSYM CX_EXP; GSYM CX_DIV; GSYM CX_POW;
                  GSYM CX_SUB; RE_CX; GSYM REAL_MUL_ASSOC] THEN
      REWRITE_TAC[REAL_ARITH `&0 <= e - (e - d) <=> &0 <= d`] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_EXP; GSYM CX_DIV; RE_SUB; RE_CX;
              REAL_MUL_RID] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `v = exp(a * y)` THEN
  SUBGOAL_THEN `&0 < y /\ &0 < a * y` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `a * y <= v /\ &0 < v` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    MP_TAC(SPEC `a * y:real` REAL_EXP_LE_X) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp((&2 * a) * y) = v * v` SUBST_ALL_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[GSYM REAL_EXP_ADD] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_NEG] THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  SUBGOAL_THEN `v / &2 <= (v * v) / ((&2 * a) * y)` MP_TAC THENL
   [SUBGOAL_THEN `&0 < (&2 * a) * y` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    REWRITE_TAC[REAL_ARITH `v / &2 * (&2 * a) * y = v * a * y`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `(u:real^1->complex)(lift y)` COMPLEX_NORM_GE_RE_IM) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: a periodic holomorphic function that tends to 0 at        *)
(* +i oo is the sum of its series in the nome, without a constant term.      *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_PERIODIC_QCOEFFICIENT_LIM_NULL = prove
 (`!h f b.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (f --> Cx(&0)) at_im_posinfinity
        ==> qcoefficient h f 0 = Cx(&0) /\
            !z. b < Im z
                ==> ((\n. qcoefficient h f n * nome h z pow n) sums f z)
                    (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `b:real`]
    HOLOMORPHIC_PERIODIC_QCOEFFICIENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC LIM_IMP_EVENTUALLY_BOUNDED THEN
    EXISTS_TAC `Cx(&0)` THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`h:real`; `f:complex->complex`; `qcoefficient h f`; `b:real`]
   QSERIES_LIM_NULL) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Fourier coefficients on horocycles and the Wirtinger derivative: the      *)
(* coefficients of dbar f, the derivative of exp(2 pi m y) c_m(y), the       *)
(* coefficients of a holomorphic function, and the expansion of a function   *)
(* whose coefficients are a_m exp(-2 pi m y) with a_m = 0 for m < 0.         *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_WIRTINGER_DBAR = prove
 (`!f m y.
        continuously_differentiable 1 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < y
        ==> horocycle_coefficient (wirtinger_dbar f) m y =
            (Cx(&2) * Cx pi * ii * Cx(real_of_int m) *
             horocycle_coefficient f m y +
             ii * horocycle_coefficient
                    (\z. frechet_derivative f (at z) ii) m y) / Cx(&2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONTINUOUSLY_DIFFERENTIABLE_1]) THEN
  SUBGOAL_THEN
   `wirtinger_dbar f =
    \z. inv(Cx(&2)) *
        (frechet_derivative f (at z) (Cx(&1)) +
         ii * frechet_derivative f (at z) ii)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; WIRTINGER_DBAR_FRECHET] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[HOROCYCLE_COEFFICIENT_ADD; HOROCYCLE_COEFFICIENT_LMUL;
               CONTINUOUS_ON_ADD; CONTINUOUS_ON_COMPLEX_LMUL;
               HOROCYCLE_COEFFICIENT_FRECHET_DERIVATIVE_CX] THEN
  CONV_TAC COMPLEX_FIELD);;

let HAS_VECTOR_DERIVATIVE_HOROCYCLE_COEFFICIENT_DBAR = prove
 (`!f m y.
        continuously_differentiable 1 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < y
        ==> ((\t. Cx(exp(&2 * pi * real_of_int m * drop t)) *
                  horocycle_coefficient f m (drop t))
             has_vector_derivative
             --(Cx(&2) * ii) * Cx(exp(&2 * pi * real_of_int m * y)) *
             horocycle_coefficient (wirtinger_dbar f) m y) (at (lift y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`( * ):complex->complex->complex`;
    `\t. Cx(exp((&2 * pi * real_of_int m) * drop t))`;
    `\t. horocycle_coefficient f m (drop t)`;
    `Cx((&2 * pi * real_of_int m) *
        exp((&2 * pi * real_of_int m) * drop(lift y)))`;
    `horocycle_coefficient (\z. frechet_derivative f (at z) ii) m y`;
    `lift y`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
  ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL; HAS_VECTOR_DERIVATIVE_CX_EXP_DROP;
               HAS_VECTOR_DERIVATIVE_HOROCYCLE_COEFFICIENT] THEN
  REWRITE_TAC[LIFT_DROP; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[HOROCYCLE_COEFFICIENT_WIRTINGER_DBAR] THEN
  REWRITE_TAC[CX_MUL] THEN MP_TAC COMPLEX_POW_II_2 THEN
  CONV_TAC COMPLEX_FIELD);;

let HOROCYCLE_COEFFICIENT_HOLOMORPHIC = prove
 (`!f m. f holomorphic_on upper_halfplane /\
         (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z)
         ==> ?a. !y. &0 < y
                     ==> horocycle_coefficient f m y =
                         a * Cx(exp(--(&2 * pi * real_of_int m * y)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `continuously_differentiable 1 upper_halfplane (f:complex->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. Cx(exp(&2 * pi * real_of_int m * drop t)) *
         horocycle_coefficient f m (drop t)`;
    `{t:real^1 | &0 < drop t}`] HAS_DERIVATIVE_ZERO_CONSTANT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[drop; GSYM real_gt; CONVEX_HALFSPACE_COMPONENT_GT];
      ALL_TAC] THEN
    X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
    MP_TAC(ISPECL [`f:complex->complex`; `m:int`; `drop t`]
      HAS_VECTOR_DERIVATIVE_HOROCYCLE_COEFFICIENT_DBAR) THEN
    ASM_REWRITE_TAC[LIFT_DROP; has_vector_derivative] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `h:real^1` THEN
    SUBGOAL_THEN
     `horocycle_coefficient (wirtinger_dbar f) m (drop t) = Cx(&0)`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `horocycle_coefficient (\z. Cx(&0)) m (drop t)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HOROCYCLE_COEFFICIENT_EQ THEN REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC WIRTINGER_DBAR_COMPLEX_DIFFERENTIABLE THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `upper_halfplane` THEN
        ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; IN_UPPER_HALFPLANE; IM_ADD;
                        IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID];
        REWRITE_TAC[HOROCYCLE_COEFFICIENT_CONST; COND_ID]];
      REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VECTOR_MUL_RZERO]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `a:complex` THEN DISCH_TAC THEN X_GEN_TAC `y:real` THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `lift y`) THEN
  ASM_REWRITE_TAC[LIFT_DROP; REAL_EXP_NEG; CX_INV] THEN
  SUBGOAL_THEN `~(Cx(exp(&2 * pi * real_of_int m * y)) = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_EXP_NZ]; CONV_TAC COMPLEX_FIELD]);;

let HOROCYCLE_COEFFICIENT_QSERIES = prove
 (`!f a.
        f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!m y. &0 < y
               ==> horocycle_coefficient f m y =
                   a m * Cx(exp(--(&2 * pi * real_of_int m * y)))) /\
        (!m. m < &0 ==> a m = Cx(&0))
        ==> !z. z IN upper_halfplane
                ==> ((\n. a(&n) * nome (&1) z pow n) sums f z) (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `Im z / &2`; `Im z / &2`]
    BOUNDED_ON_HOROCYCLE_STRIP) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  SUBGOAL_THEN
   `!m:int. norm(a m:complex) *
            exp(--(&2 * pi * real_of_int m * Im z / &2)) <= B`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:int` THEN
    MP_TAC(ISPECL [`f:complex->complex`; `m:int`; `Im z / &2`; `B:real`]
      HOROCYCLE_COEFFICIENT_BOUND) THEN
    ASM_SIMP_TAC[REAL_HALF; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
                 REAL_ABS_EXP] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0:int`) THEN
    REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_NEG_0;
                REAL_EXP_0; REAL_MUL_RID] THEN
    MP_TAC(ISPEC `(a:int->complex) (&0)` NORM_POS_LE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. norm(a(&n:int) * nome (&1) z pow n) <=
        B * exp(--(pi * Im z)) pow n`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; NORM_NOME] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&n:int`) THEN
    REWRITE_TAC[int_of_num_th; GSYM REAL_EXP_N; REAL_DIV_1] THEN
    DISCH_THEN(MP_TAC o SPEC `exp(&n * --(pi * Im z))` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] REAL_LE_RMUL)) THEN
    REWRITE_TAC[REAL_EXP_POS_LE; GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `summable (from 0) (\n. a(&n:int) * nome (&1) z pow n)`
  MP_TAC THENL
   [MATCH_MP_TAC SERIES_COMPARISON_COMPLEX THEN
    EXISTS_TAC `\n. Cx B * Cx(exp(--(pi * Im z))) pow n` THEN
    REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; REAL_CX; RE_CX;
                COMPLEX_NORM_CX] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CX_MUL; CX_POW] THEN
      MATCH_MP_TAC SUMMABLE_COMPLEX_LMUL THEN MATCH_MP_TAC SUMMABLE_GP THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_EXP] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
      REWRITE_TAC[REAL_EXP_MONO_LT; REAL_NEG_LT0] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[PI_POS];
      GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_EXP_POS_LE];
      EXISTS_TAC `0` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= abs y`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[summable] THEN DISCH_THEN(X_CHOOSE_TAC `l:complex`) THEN
  SUBGOAL_THEN `(f:complex->complex) z = l`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`f:complex->complex`; `Im z`; `Re z`; `l:complex`]
    HOROCYCLE_COEFFICIENT_SYMMETRIC_SUMS) THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_EXPAND] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SYMMETRIC_SUMS_SERIES] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    SUMS_EQ)) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `nome (&1) z pow n =
    Cx(exp(--(&2 * pi * real_of_int(&n) * Im z))) *
    cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&n)) * Cx(Re z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[nome; GSYM CEXP_N; CX_EXP; GSYM CEXP_ADD] THEN
    AP_TERM_TAC THEN REWRITE_TAC[int_of_num_th; CX_NEG; CX_MUL] THEN
    MP_TAC(SPEC `z:complex` COMPLEX_EXPAND) THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:int->complex)(-- &n) = Cx(&0)` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `~(n = 0)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; COMPLEX_MUL_ASSOC]]);;

let HOROCYCLE_COEFFICIENT_QSERIES_LIM_NULL = prove
 (`!f a.
        f continuous_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!m y. &0 < y
               ==> horocycle_coefficient f m y =
                   a m * Cx(exp(--(&2 * pi * real_of_int m * y)))) /\
        (!m. m <= &0 ==> a m = Cx(&0))
        ==> (f --> Cx(&0)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `a:int->complex`]
    HOROCYCLE_COEFFICIENT_QSERIES) THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_INT_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `\n. (a:int->complex)(&n)`; `&0`]
   QSERIES_LIM_NULL) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Square integrability over a strip: by Fubini's theorem the integrals      *)
(* over the horocycles, divided by y, are integrable in y; so each           *)
(* Fourier coefficient is small at arbitrarily large y. Dilations and        *)
(* translates of the strip.                                                  *)
(* ------------------------------------------------------------------------- *)

let FUBINI_HOROCYCLE_STRIP_NORM_POW_2 = prove
 (`!f:complex->complex b.
        f continuous_on upper_halfplane /\ &0 < b /\
        (\z. lift(norm(f z) pow 2 / Im z)) integrable_on
        {z | &0 <= Re z /\ Re z <= &1 /\ b <= Im z}
        ==> (\y. lift(real_integral (real_interval[&0,&1])
                        (\x. norm(f(Cx x + ii * Cx(drop y))) pow 2) /
                      drop y))
            integrable_on {y | b <= drop y}`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM INTEGRABLE_RESTRICT_UNIV] THEN
  MP_TAC(ISPEC
   `\z. if z IN {z | &0 <= Re z /\ Re z <= &1 /\ b <= Im z}
        then lift(norm((f:complex->complex) z) pow 2 / Im z)
        else vec 0`
   FUBINI_COMPLEX) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
    MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN
    ASM_REWRITE_TAC[DIMINDEX_1; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM drop; LIFT_DROP] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE o
    CONJUNCT1 o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^1` THEN
  REWRITE_TAC[IN_ELIM_THM; RE; IM] THEN
  ASM_CASES_TAC `b <= drop(y:real^1)` THEN ASM_REWRITE_TAC[INTEGRAL_0] THEN
  MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MP_TAC(ISPECL
   [`\x. (f:complex->complex)(Cx(drop x) + ii * Cx(drop(y:real^1)))`;
    `&0`; `&1`] REAL_INTEGRABLE_NORM_POW_2) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_HOROCYCLE THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP; HAS_REAL_INTEGRAL_INTEGRAL] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(drop(y:real^1))` o
    MATCH_MP HAS_REAL_INTEGRAL_RMUL) THEN
  REWRITE_TAC[GSYM real_div; has_real_integral; o_DEF;
              IMAGE_LIFT_REAL_INTERVAL; LIFT_NUM] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM HAS_INTEGRAL_RESTRICT_UNIV] THEN
  REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; COMPLEX_TRAD]);;

let HOROCYCLE_COEFFICIENT_SQUARE_INTEGRABLE_SMALL = prove
 (`!(f:complex->complex) b m e c.
        f continuous_on upper_halfplane /\ &0 < b /\
        (\z. lift(norm(f z) pow 2 / Im z)) integrable_on
        {z | &0 <= Re z /\ Re z <= &1 /\ b <= Im z} /\
        &0 < e
        ==> ?y. b <= y /\ c <= y /\ norm(horocycle_coefficient f m y) < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `b:real`]
    FUBINI_HOROCYCLE_STRIP_NORM_POW_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `inv((e:real) pow 2)` o MATCH_MP
   (MESON[INTEGRABLE_CMUL]
     `!f:real^1->real^1 s. f integrable_on s
                           ==> !c. (\x. c % f x) integrable_on s`)) THEN
  DISCH_THEN(MP_TAC o SPEC `c:real` o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] INTEGRABLE_HALFLINE_LT_INV)) THEN
  REWRITE_TAC[DROP_CMUL; LIFT_DROP] THEN
  SUBGOAL_THEN
   `!y. b <= y
        ==> norm(horocycle_coefficient f m y) pow 2 <=
            real_integral (real_interval[&0,&1])
              (\x. norm(f(Cx x + ii * Cx y)) pow 2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `y:real`; `{m:int}`]
      HOROCYCLE_COEFFICIENT_BESSEL) THEN
    ASM_REWRITE_TAC[FINITE_SING; SUM_SING] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `drop x`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> x <= y ==> &0 <= y`) THEN
      REWRITE_TAC[REAL_LE_POW_2];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real^1` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `drop x` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `drop x`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < e /\ ~(e <= x) ==> x < e`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `e pow 2 <= norm(horocycle_coefficient f m (drop x)) pow 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < drop x /\ &0 < e pow 2` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC
   `inv(e pow 2) *
    real_integral (real_interval[&0,&1])
      (\x':real. norm((f:complex->complex)(Cx x' + ii * Cx(drop x))) pow 2) /
    drop x < inv(drop x)` THEN
  REWRITE_TAC[REAL_NOT_LT; real_div] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `a * b * c:real = c * a * b`] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
  TRANS_TAC REAL_LE_TRANS
   `norm(horocycle_coefficient f m (drop x)) pow 2` THEN
  ASM_REWRITE_TAC[]);;

let SQUARE_INTEGRABLE_STRIP_DILATION = prove
 (`!f:complex->complex h b.
        &0 < h /\ &0 < b /\
        (\z. lift(norm(f z) pow 2 / Im z)) integrable_on
        {z | &0 <= Re z /\ Re z <= h /\ b <= Im z}
        ==> (\z. lift(norm(f(Cx h * z)) pow 2 / Im z)) integrable_on
            {z | &0 <= Re z /\ Re z <= &1 /\ b / h <= Im z}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z:complex. lift(norm((f:complex->complex) z) pow 2 / Im z)`;
    `{z | &0 <= Re z /\ Re z <= h /\ b <= Im z}`;
    `h:real`; `vec 0:complex`] ABSOLUTELY_INTEGRABLE_AFFINITY) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN
    ASM_REWRITE_TAC[DIMINDEX_1; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM drop; LIFT_DROP] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_ADD_RID; VECTOR_MUL_RZERO; VECTOR_NEG_0; COMPLEX_CMUL;
              IM_MUL_CX] THEN
  DISCH_THEN(MP_TAC o SPEC `h:real` o MATCH_MP
   (MESON[INTEGRABLE_CMUL]
     `!f:complex->real^1 s. f integrable_on s
                            ==> !c. (\x. c % f x) integrable_on s`) o
   MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
  SUBGOAL_THEN
   `IMAGE (\x. Cx(inv h) * x) {z | &0 <= Re z /\ Re z <= h /\ b <= Im z} =
    {z | &0 <= Re z /\ Re z <= &1 /\ b / h <= Im z}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SURJECTIVE_IMAGE_EQ THEN
    REWRITE_TAC[IN_ELIM_THM; RE_MUL_CX; IM_MUL_CX] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
      EXISTS_TAC `Cx h * z` THEN REWRITE_TAC[CX_INV] THEN
      SUBGOAL_THEN `~(Cx h = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC;
        CONV_TAC COMPLEX_FIELD];
      X_GEN_TAC `z:complex` THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; REAL_LE_DIV2_EQ] THEN
      REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_LID]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] INTEGRABLE_EQ) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM LIFT_CMUL] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `&0 < Im z` MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `c <= y ==> &0 < c ==> &0 < y`)) THEN
    ASM_SIMP_TAC[REAL_LT_DIV];
    UNDISCH_TAC `&0 < h` THEN CONV_TAC REAL_FIELD]);;

let SQUARE_INTEGRABLE_STRIP_TRANSLATES = prove
 (`!f:complex->complex b n.
        (!j. j < n
             ==> (\z. lift(norm(f(z + Cx(&j))) pow 2 / Im z)) integrable_on
                 {z | &0 <= Re z /\ Re z <= &1 /\ b <= Im z})
        ==> (\z. lift(norm(f z) pow 2 / Im z)) integrable_on
            {z | &0 <= Re z /\ Re z <= &n /\ b <= Im z}`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC INTEGRABLE_ON_NEGLIGIBLE THEN
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `{z:complex | z$1 = &0}` THEN
    REWRITE_TAC[NEGLIGIBLE_STANDARD_HYPERPLANE; SUBSET; IN_ELIM_THM;
                GSYM RE_DEF] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `{z | &0 <= Re z /\ Re z <= &(SUC n) /\ b <= Im z} =
    {z | &0 <= Re z /\ Re z <= &n /\ b <= Im z} UNION
    IMAGE (\x. Cx(&n) + x) {z | &0 <= Re z /\ Re z <= &1 /\ b <= Im z}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[COMPLEX_RING `z = n + x <=> x = z - n`] THEN
    REWRITE_TAC[UNWIND_THM2; RE_SUB; IM_SUB; RE_CX; IM_CX;
                GSYM REAL_OF_NUM_SUC] THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRABLE_UNION THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[GSYM INTEGRABLE_TRANSLATION] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[LT; IM_ADD; IM_CX; REAL_ADD_LID] THEN
    REWRITE_TAC[COMPLEX_ADD_SYM];
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `{z:complex | z$1 = &n}` THEN
    REWRITE_TAC[NEGLIGIBLE_STANDARD_HYPERPLANE; SUBSET; IN_ELIM_THM;
                IN_INTER; IN_IMAGE; GSYM RE_DEF] THEN
    X_GEN_TAC `z:complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:complex` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `Re z <= &n` THEN
    ASM_REWRITE_TAC[RE_ADD; RE_CX] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Periodic holomorphic functions that are square integrable over a strip    *)
(* tend to 0 at +i oo.                                                       *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_SQUARE_INTEGRABLE_UNIT_PERIOD = prove
 (`!f b. f holomorphic_on upper_halfplane /\
         (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < b /\
         (\z. lift(norm(f z) pow 2 / Im z)) integrable_on
         {z | &0 <= Re z /\ Re z <= &1 /\ b <= Im z}
         ==> (f --> Cx(&0)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON]; ALL_TAC] THEN
  MP_TAC(ISPEC `f:complex->complex` HOROCYCLE_COEFFICIENT_HOLOMORPHIC) THEN
  ASM_REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:int->complex`) THEN
  MATCH_MP_TAC HOROCYCLE_COEFFICIENT_QSERIES_LIM_NULL THEN
  EXISTS_TAC `a:int->complex` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `b:real`; `m:int`; `norm((a:int->complex) m)`;
    `b:real`] HOROCYCLE_COEFFICIENT_SQUARE_INTEGRABLE_SMALL) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_NZ; NOT_EXISTS_THM] THEN
  X_GEN_TAC `y:real` THEN
  ASM_CASES_TAC `b <= y` THEN ASM_REWRITE_TAC[REAL_NOT_LT] THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_EXP_0] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  REWRITE_TAC[REAL_ARITH
   `&0 <= --(&2 * p * m * y) <=> &0 <= p * (--m) * y`] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[PI_POS; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [int_le]) THEN
  REWRITE_TAC[int_of_num_th] THEN REAL_ARITH_TAC);;

let HOLOMORPHIC_PERIODIC_SQUARE_INTEGRABLE = prove
 (`!f h b.
        &0 < h /\ &0 < b /\ f holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx h) = f z) /\
        (\z. lift(norm(f z) pow 2 / Im z)) integrable_on
        {z | &0 <= Re z /\ Re z <= h /\ b <= Im z}
        ==> (f --> Cx(&0)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. (f:complex->complex)(Cx h * z)`; `(b:real) / h`]
    HOLOMORPHIC_SQUARE_INTEGRABLE_UNIT_PERIOD) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; SQUARE_INTEGRABLE_STRIP_DILATION] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `Cx(&0)`; `h:real`; `Cx(&0)`]
    LIM_AT_IM_POSINFINITY_AFFINE) THEN
  ASM_REWRITE_TAC[COMPLEX_ADD_RID] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
    EXISTS_TAC `upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID;
             IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
    ASM_SIMP_TAC[REAL_LT_MUL];
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    DISCH_TAC THEN REWRITE_TAC[COMPLEX_ADD_LDISTRIB; COMPLEX_MUL_RID] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX; REAL_LT_MUL]]);;

let HOLOMORPHIC_PERIODIC_SQUARE_INTEGRABLE_QSERIES = prove
 (`!f h b.
        &0 < h /\ &0 < b /\ f holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx h) = f z) /\
        (\z. lift(norm(f z) pow 2 / Im z)) integrable_on
        {z | &0 <= Re z /\ Re z <= h /\ b <= Im z}
        ==> qcoefficient h f 0 = Cx(&0) /\
            !z. z IN upper_halfplane
                ==> ((\n. qcoefficient h f n * nome h z pow n) sums f z)
                    (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP HOLOMORPHIC_PERIODIC_SQUARE_INTEGRABLE) THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  MATCH_MP_TAC HOLOMORPHIC_PERIODIC_QCOEFFICIENT_LIM_NULL THEN
  ASM_REWRITE_TAC[GSYM upper_halfplane; GSYM IN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The shadow operator xi_k f = 2 i y^k cnj(dbar f) of integer weight k.     *)
(* ------------------------------------------------------------------------- *)

let shadow_operator = new_definition
 `shadow_operator (k:int) (f:complex->complex) (z:complex) =
        Cx(&2) * ii * Cx(Im z zpow k) * cnj(wirtinger_dbar f z)`;;

let SHADOW_OPERATOR_EQ = prove
 (`!k f g s z.
        open s /\ z IN s /\ (!w. w IN s ==> f w = g w)
        ==> shadow_operator k f z = shadow_operator k g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[shadow_operator] THEN
  REPEAT AP_TERM_TAC THEN
  MATCH_MP_TAC WIRTINGER_DBAR_TRANSFORM_WITHIN_OPEN THEN
  EXISTS_TAC `s:complex->bool` THEN ASM_REWRITE_TAC[]);;

let SHADOW_OPERATOR_ADD = prove
 (`!k f g z.
        f differentiable (at z) /\ g differentiable (at z)
        ==> shadow_operator k (\w. f w + g w) z =
            shadow_operator k f z + shadow_operator k g z`,
  SIMP_TAC[shadow_operator; WIRTINGER_DBAR_ADD; CNJ_ADD] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let SHADOW_OPERATOR_LMUL = prove
 (`!k f c z.
        f differentiable (at z)
        ==> shadow_operator k (\w. c * f w) z =
            cnj c * shadow_operator k f z`,
  SIMP_TAC[shadow_operator; WIRTINGER_DBAR_LMUL; CNJ_MUL] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let SHADOW_OPERATOR_VSUM = prove
 (`!k (f:A->complex->complex) s z.
        FINITE s /\ (!i. i IN s ==> (f i) differentiable (at z))
        ==> shadow_operator k (\w. vsum s (\i. f i w)) z =
            vsum s (\i. shadow_operator k (f i) z)`,
  SIMP_TAC[shadow_operator; WIRTINGER_DBAR_VSUM; CNJ_VSUM;
           VSUM_COMPLEX_LMUL]);;

let SHADOW_OPERATOR_COMPLEX_DIFFERENTIABLE = prove
 (`!k f z. f complex_differentiable (at z)
           ==> shadow_operator k f z = Cx(&0)`,
  SIMP_TAC[shadow_operator; WIRTINGER_DBAR_COMPLEX_DIFFERENTIABLE] THEN
  REWRITE_TAC[CNJ_CX; COMPLEX_MUL_RZERO]);;

let SHADOW_OPERATOR_EQ_0 = prove
 (`!k f z. f differentiable (at z) /\ ~(Im z = &0)
           ==> (shadow_operator k f z = Cx(&0) <=>
                f complex_differentiable (at z))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[shadow_operator; COMPLEX_ENTIRE; CX_INJ; II_NZ; CNJ_EQ_0;
               REAL_ZPOW_EQ_0; WIRTINGER_DBAR_EQ_ZERO] THEN
  REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ]);;

let SHADOW_OPERATOR_AFFINE = prove
 (`!k f r t z.
        ~(r = &0) /\ f differentiable (at (Cx r * z + Cx t))
        ==> shadow_operator k (\w. f(Cx r * w + Cx t)) z =
            Cx(r zpow (&1 - k)) *
            shadow_operator k f (Cx r * z + Cx t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[shadow_operator] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `\w. Cx r * w + Cx t`; `Cx r`; `z:complex`]
   WIRTINGER_DBAR_HOLOMORPHIC_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CNJ_MUL; CNJ_CNJ; CNJ_CX; IM_ADD; IM_MUL_CX; IM_CX;
              REAL_ADD_RID; REAL_ZPOW_MUL; CX_MUL] THEN
  ASM_SIMP_TAC[REAL_ZPOW_SUB; REAL_ZPOW_1; CX_DIV] THEN
  SUBGOAL_THEN `~(Cx(r zpow k) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_ZPOW_EQ_0]; CONV_TAC COMPLEX_FIELD]);;

let SHADOW_OPERATOR_DILATION = prove
 (`!k f r z.
        ~(r = &0) /\ f differentiable (at (Cx r * z))
        ==> shadow_operator k (\w. f(Cx r * w)) z =
            Cx(r zpow (&1 - k)) * shadow_operator k f (Cx r * z)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:int`; `f:complex->complex`; `r:real`; `&0`; `z:complex`]
    SHADOW_OPERATOR_AFFINE) THEN
  REWRITE_TAC[COMPLEX_ADD_RID]);;

let SHADOW_OPERATOR_PERIODIC = prove
 (`!k f t z.
        (!w. w IN upper_halfplane ==> f differentiable (at w)) /\
        (!w. w IN upper_halfplane ==> f(w + Cx t) = f w) /\
        z IN upper_halfplane
        ==> shadow_operator k f (z + Cx t) = shadow_operator k f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:int`; `f:complex->complex`; `&1`; `t:real`; `z:complex`]
    SHADOW_OPERATOR_AFFINE) THEN
  REWRITE_TAC[COMPLEX_MUL_LID; REAL_ZPOW_ONE; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SHADOW_OPERATOR_EQ THEN EXISTS_TAC `upper_halfplane` THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The shadow operator and the slash operator: xi_k(f |_k g) is              *)
(* det(g)^(1-k) (xi_k f) |_(2-k) g for an integer matrix g of positive       *)
(* determinant. The slash of an n times continuously differentiable          *)
(* function is n times continuously differentiable.                          *)
(* ------------------------------------------------------------------------- *)

let WIRTINGER_DBAR_MODULAR_SLASH = prove
 (`!k g f z.
        &0 < ring_matrix_det integer_ring g /\ z IN upper_halfplane /\
        f differentiable (at (fractional_linear g z))
        ==> wirtinger_dbar (modular_slash k g f) z =
            wirtinger_dbar f (fractional_linear g z) *
            cnj(Cx(real_of_int(ring_matrix_det integer_ring g)) /
                automorphy_factor g z pow 2) /
            complex_zpow (automorphy_factor g z) k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(automorphy_factor g z = Cx(&0))` ASSUME_TAC THENL
   [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_slash k g f =
    \w. modular_slash k g (\z. Cx(&1)) w * (\w. f(fractional_linear g w)) w`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; MODULAR_SLASH] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w. (f:complex->complex)(fractional_linear g w)`;
    `modular_slash k g (\z. Cx(&1))`;
    `complex_derivative (modular_slash k g (\z. Cx(&1))) z`; `z:complex`]
   WIRTINGER_DBAR_HOLOMORPHIC_MUL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN
      ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST];
      MP_TAC(ISPECL
       [`fractional_linear g`; `f:complex->complex`; `z:complex`]
       DIFFERENTIABLE_CHAIN_AT) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE THEN
      REWRITE_TAC[complex_differentiable] THEN
      ASM_MESON_TAC[HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `fractional_linear g`;
    `Cx(real_of_int(ring_matrix_det integer_ring (g:int^2^2))) /
     automorphy_factor g z pow 2`; `z:complex`]
   WIRTINGER_DBAR_HOLOMORPHIC_COMPOSE) THEN
  ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MODULAR_SLASH] THEN
  CONV_TAC COMPLEX_FIELD);;

let SHADOW_OPERATOR_MODULAR_SLASH_GEN = prove
 (`!k g f z.
        &0 < ring_matrix_det integer_ring g /\ z IN upper_halfplane /\
        f differentiable (at (fractional_linear g z))
        ==> shadow_operator k (modular_slash k g f) z =
            Cx(real_of_int(ring_matrix_det integer_ring g) zpow (&1 - k)) *
            modular_slash (&2 - k) g (shadow_operator k f) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(automorphy_factor g z = Cx(&0)) /\
    ~(Cx(real_of_int(ring_matrix_det integer_ring (g:int^2^2))) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
      ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
      REWRITE_TAC[CX_INJ; REAL_OF_INT_CLAUSES] THEN ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[shadow_operator; MODULAR_SLASH;
               WIRTINGER_DBAR_MODULAR_SLASH; CX_ZPOW] THEN
  SUBGOAL_THEN
   `Cx(Im(fractional_linear g z)) =
    Cx(real_of_int(ring_matrix_det integer_ring g)) * Cx(Im z) /
    (automorphy_factor g z * cnj(automorphy_factor g z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[IM_FRACTIONAL_LINEAR; COMPLEX_MUL_CNJ; CX_MUL; CX_DIV;
                CX_POW];
    ALL_TAC] THEN
  REWRITE_TAC[CX_ZPOW; CNJ_DIV; CNJ_MUL; CNJ_CNJ; CNJ_ZPOW; CNJ_CX;
              CNJ_POW] THEN
  ASM_SIMP_TAC[COMPLEX_ZPOW_SUB; COMPLEX_ZPOW_1; COMPLEX_ZPOW_2;
               COMPLEX_ZPOW_DIV; COMPLEX_ZPOW_MUL] THEN
  SUBGOAL_THEN
   `~(complex_zpow (automorphy_factor g z) k = Cx(&0)) /\
    ~(complex_zpow
       (Cx(real_of_int(ring_matrix_det integer_ring (g:int^2^2)))) k =
      Cx(&0))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC `~(automorphy_factor g z = Cx(&0))` THEN
  UNDISCH_TAC
   `~(Cx(real_of_int(ring_matrix_det integer_ring (g:int^2^2))) =
      Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let SHADOW_OPERATOR_MODULAR_SLASH = prove
 (`!k g f z.
        g IN group_carrier modular_group /\ z IN upper_halfplane /\
        f differentiable (at (fractional_linear g z))
        ==> shadow_operator k (modular_slash k g f) z =
            modular_slash (&2 - k) g (shadow_operator k f) z`,
  REWRITE_TAC[IN_MODULAR_GROUP] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:int`; `g:int^2^2`; `f:complex->complex`; `z:complex`]
    SHADOW_OPERATOR_MODULAR_SLASH_GEN) THEN
  ASM_REWRITE_TAC[INT_LT_01; int_of_num_th; REAL_ZPOW_ONE;
                  COMPLEX_MUL_LID]);;

let MODULAR_SLASH_CNJ_SHADOW_OPERATOR = prove
 (`!k a b c d f z.
        a * d - b * c = &1 /\ z IN upper_halfplane /\
        (!w. w IN upper_halfplane ==> f differentiable (at w))
        ==> modular_slash (&2 - k) (ring_mat2 a b c d)
              (\z. cnj(shadow_operator k f (--cnj z))) z =
            cnj(shadow_operator k
                  (modular_slash k (ring_mat2 a (--b) (--c) d) f)
                  (--cnj z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_SLASH_CNJ] THEN
  REWRITE_TAC[ETA_AX] THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SHADOW_OPERATOR_MODULAR_SLASH THEN
  SUBGOAL_THEN
   `ring_mat2 a (--b) (--c) d IN group_carrier modular_group /\
    --cnj z IN upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN CONJ_TAC THENL
     [ASM_INT_ARITH_TAC;
      UNDISCH_TAC `z IN upper_halfplane` THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_NEG; IM_CNJ; REAL_NEG_NEG]];
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]]);;

let CONTINUOUSLY_DIFFERENTIABLE_MODULAR_SLASH = prove
 (`!n k g f.
        &0 < ring_matrix_det integer_ring g /\
        continuously_differentiable n upper_halfplane f
        ==> continuously_differentiable n upper_halfplane
              (modular_slash k g f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_slash k g f =
    \w. modular_slash k g (\z. Cx(&1)) w * (\w. f(fractional_linear g w)) w`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; MODULAR_SLASH] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE; ETA_AX] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC THEN
    REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN
    ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST];
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPOSE THEN
    EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE;
                 FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC THEN
    REWRITE_TAC[OPEN_UPPER_HALFPLANE; ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_FRACTIONAL_LINEAR THEN
    ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The shadow of a periodic function that is square integrable over a        *)
(* strip: its Fourier coefficients, the derivative of exp(2 pi m y) c_m(y)   *)
(* in terms of the shadow, and the theorem that a holomorphic shadow         *)
(* tends to 0 at +i oo.                                                      *)
(* ------------------------------------------------------------------------- *)

let HOROCYCLE_COEFFICIENT_SHADOW_OPERATOR = prove
 (`!k f m y.
        continuously_differentiable 1 upper_halfplane f /\ &0 < y
        ==> horocycle_coefficient (shadow_operator k f) m y =
            Cx(&2) * ii * Cx(y zpow k) *
            cnj(horocycle_coefficient (wirtinger_dbar f) (--m) y)`,
  REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_1] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(wirtinger_dbar f) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:complex->complex`; `upper_halfplane`]
      WIRTINGER_DBAR_CONTINUOUS) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `horocycle_coefficient
     (\z. (Cx(&2) * ii * Cx(y zpow k)) * cnj(wirtinger_dbar f z)) m y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOROCYCLE_COEFFICIENT_EQ THEN
    REWRITE_TAC[shadow_operator; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
                REAL_ADD_LID; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. cnj(wirtinger_dbar f z)`; `Cx(&2) * ii * Cx(y zpow k)`;
    `m:int`; `y:real`] HOROCYCLE_COEFFICIENT_LMUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC LINEAR_CONTINUOUS_ON_COMPOSE THEN
    ASM_REWRITE_TAC[LINEAR_CNJ; ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`wirtinger_dbar f`; `m:int`; `y:real`]
    HOROCYCLE_COEFFICIENT_CNJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

let HAS_VECTOR_DERIVATIVE_HOROCYCLE_COEFFICIENT_SHADOW = prove
 (`!k f m y.
        continuously_differentiable 1 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < y
        ==> ((\t. Cx(exp(&2 * pi * real_of_int m * drop t)) *
                  horocycle_coefficient f m (drop t))
             has_vector_derivative
             Cx(exp(&2 * pi * real_of_int m * y) / y zpow k) *
             cnj(horocycle_coefficient (shadow_operator k f) (--m) y))
            (at (lift y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `m:int`; `y:real`]
    HAS_VECTOR_DERIVATIVE_HOROCYCLE_COEFFICIENT_DBAR) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[HOROCYCLE_COEFFICIENT_SHADOW_OPERATOR; INT_NEG_NEG] THEN
  REWRITE_TAC[CNJ_MUL; CNJ_CNJ; CNJ_CX; CNJ_II; CX_DIV] THEN
  SUBGOAL_THEN `~(Cx(y zpow k) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_ZPOW_EQ_0] THEN ASM_REAL_ARITH_TAC;
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD]);;

let SHADOW_OPERATOR_SQUARE_INTEGRABLE_UNIT_PERIOD = prove
 (`!f b. continuously_differentiable 1 upper_halfplane f /\
         (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
         shadow_operator (&1) f holomorphic_on upper_halfplane /\ &0 < b /\
         (\z. lift(norm(f z) pow 2 / Im z)) integrable_on
         {z | &0 <= Re z /\ Re z <= &1 /\ b <= Im z}
         ==> (shadow_operator (&1) f --> Cx(&0)) at_im_posinfinity`,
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
        ==> shadow_operator (&1) f (z + Cx(&1)) = shadow_operator (&1) f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SHADOW_OPERATOR_PERIODIC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `shadow_operator (&1) f` HOROCYCLE_COEFFICIENT_HOLOMORPHIC) THEN
  ASM_REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `s:int->complex`) THEN
  MATCH_MP_TAC HOROCYCLE_COEFFICIENT_QSERIES_LIM_NULL THEN
  EXISTS_TAC `s:int->complex` THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= &2 * pi * real_of_int(--m)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[PI_POS; REAL_LT_IMP_LE] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [int_le]) THEN
    REWRITE_TAC[int_of_num_th; int_neg_th] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. inv(cnj((s:int->complex) m)) *
         Cx(exp(&2 * pi * real_of_int(--m) * drop t)) *
         horocycle_coefficient f (--m) (drop t)`;
    `&2 * pi * real_of_int(--m)`]
   HAS_VECTOR_DERIVATIVE_EXP_DIV_GROWTH) THEN
  ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`&1:int`; `f:complex->complex`; `--m:int`; `y:real`]
      HAS_VECTOR_DERIVATIVE_HOROCYCLE_COEFFICIENT_SHADOW) THEN
    ASM_REWRITE_TAC[INT_NEG_NEG; REAL_ZPOW_1] THEN
    DISCH_THEN(MP_TAC o SPEC `inv(cnj((s:int->complex) m))` o
      MATCH_MP HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `exp(&2 * (&2 * pi * real_of_int(--m)) * y) =
      exp(&2 * pi * real_of_int(--m) * y) *
      exp(--(&2 * pi * real_of_int m * y))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD; int_neg_th] THEN AP_TERM_TAC THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[CNJ_MUL; CNJ_CX; CX_DIV; CX_MUL] THEN
    SUBGOAL_THEN `~(cnj((s:int->complex) m) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CNJ_EQ_0]; CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e:real`; `c:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; REAL_NOT_LE] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `b:real`; `--m:int`;
    `e * norm((s:int->complex) m)`; `c:real`]
   HOROCYCLE_COEFFICIENT_SQUARE_INTEGRABLE_SMALL) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; COMPLEX_NORM_NZ] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LIFT_DROP; COMPLEX_NORM_MUL; COMPLEX_NORM_INV;
                  COMPLEX_NORM_CNJ; COMPLEX_NORM_CX; REAL_ABS_EXP] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  ONCE_REWRITE_TAC[REAL_ARITH
   `a * n * b * N:real = (a * b) * n * N`] THEN
  REWRITE_TAC[REAL_EXP_NEG_MUL2; REAL_MUL_LID] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ; COMPLEX_NORM_NZ]);;

let SHADOW_OPERATOR_PERIODIC_SQUARE_INTEGRABLE = prove
 (`!f h b.
        &0 < h /\ &0 < b /\
        continuously_differentiable 1 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx h) = f z) /\
        shadow_operator (&1) f holomorphic_on upper_halfplane /\
        (\z. lift(norm(f z) pow 2 / Im z)) integrable_on
        {z | &0 <= Re z /\ Re z <= h /\ b <= Im z}
        ==> (shadow_operator (&1) f --> Cx(&0)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane ==> Cx h * z IN upper_halfplane`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX; REAL_LT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> shadow_operator (&1) (\w. f(Cx h * w)) z =
            shadow_operator (&1) f (Cx h * z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`&1:int`; `f:complex->complex`; `h:real`; `&0`; `z:complex`]
     SHADOW_OPERATOR_AFFINE) THEN
    REWRITE_TAC[COMPLEX_ADD_RID; INT_SUB_REFL; REAL_ZPOW_0;
                COMPLEX_MUL_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT THEN
    MAP_EVERY EXISTS_TAC [`1`; `upper_halfplane`] THEN
    ASM_SIMP_TAC[ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z. (f:complex->complex)(Cx h * z)`; `(b:real) / h`]
    SHADOW_OPERATOR_SQUARE_INTEGRABLE_UNIT_PERIOD) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; SQUARE_INTEGRABLE_STRIP_DILATION] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPOSE THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN
      MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC THEN
      SIMP_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_MUL;
               HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_ADD_LDISTRIB; COMPLEX_MUL_RID] THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`\z. shadow_operator (&1) f (Cx h * z)`;
        `shadow_operator (&1) (\w. f(Cx h * w))`; `upper_halfplane`]
       HOLOMORPHIC_EQ) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`\z:complex. Cx h * z`; `shadow_operator (&1) f`;
        `upper_halfplane`; `upper_halfplane`]
       HOLOMORPHIC_ON_COMPOSE_GEN) THEN
      ASM_SIMP_TAC[o_DEF; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
                   HOLOMORPHIC_ON_ID]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`shadow_operator (&1) f`; `Cx(&0)`; `h:real`; `Cx(&0)`]
    LIM_AT_IM_POSINFINITY_AFFINE) THEN
  ASM_REWRITE_TAC[COMPLEX_ADD_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    LIM_TRANSFORM_EVENTUALLY)) THEN
  MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  ASM_SIMP_TAC[]);;

let SHADOW_OPERATOR_PERIODIC_SQUARE_INTEGRABLE_QSERIES = prove
 (`!f h b.
        &0 < h /\ &0 < b /\
        continuously_differentiable 1 upper_halfplane f /\
        (!z. z IN upper_halfplane ==> f(z + Cx h) = f z) /\
        shadow_operator (&1) f holomorphic_on upper_halfplane /\
        (\z. lift(norm(f z) pow 2 / Im z)) integrable_on
        {z | &0 <= Re z /\ Re z <= h /\ b <= Im z}
        ==> qcoefficient h (shadow_operator (&1) f) 0 = Cx(&0) /\
            !z. z IN upper_halfplane
                ==> ((\n. qcoefficient h (shadow_operator (&1) f) n *
                          nome h z pow n)
                     sums shadow_operator (&1) f z) (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    SHADOW_OPERATOR_PERIODIC_SQUARE_INTEGRABLE) THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  MATCH_MP_TAC HOLOMORPHIC_PERIODIC_QCOEFFICIENT_LIM_NULL THEN
  ASM_REWRITE_TAC[GSYM upper_halfplane; GSYM IN_UPPER_HALFPLANE] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SHADOW_OPERATOR_PERIODIC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONTINUOUSLY_DIFFERENTIABLE_1]) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Laplace equation of weight one: for twice continuously                *)
(* differentiable f the shadow xi_1 f is holomorphic iff                     *)
(* y (f_xx + f_yy) = i f_x - f_y, that is, iff sqrt(y) f is an               *)
(* eigenfunction with the eigenvalue 1/4 of the hyperbolic Laplacian of      *)
(* weight one. The Laplacian of y^a f, and of z |-> f(-cnj z).               *)
(* ------------------------------------------------------------------------- *)

let WIRTINGER_DBAR_SHADOW_OPERATOR = prove
 (`!f s z.
        open s /\ continuously_differentiable 2 s f /\ z IN s
        ==> shadow_operator (&1) f differentiable (at z) /\
            wirtinger_dbar (shadow_operator (&1) f) z =
            ii / Cx(&2) *
            cnj(Cx(Im z) *
                (frechet_derivative
                   (\w. frechet_derivative f (at w) (Cx(&1))) (at z)
                   (Cx(&1)) +
                 frechet_derivative
                   (\w. frechet_derivative f (at w) ii) (at z) ii) -
                (ii * frechet_derivative f (at z) (Cx(&1)) -
                 frechet_derivative f (at z) ii))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `s:complex->bool`; `z:complex`; `ii`; `Cx(&1)`]
   CONTINUOUSLY_DIFFERENTIABLE_2_SYMMETRIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONTINUOUSLY_DIFFERENTIABLE_2]) THEN
  ABBREV_TAC
   `g = \w. frechet_derivative (f:complex->complex) (at w) (Cx(&1)) +
            ii * frechet_derivative f (at w) ii` THEN
  SUBGOAL_THEN
   `wirtinger_dbar f = \w. inv(Cx(&2)) * (g:complex->complex) w`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[FUN_EQ_THM; WIRTINGER_DBAR_FRECHET] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:complex->complex) differentiable (at z) /\
    frechet_derivative g (at z) =
    \h. frechet_derivative
          (\w. frechet_derivative (f:complex->complex) (at w) (Cx(&1)))
          (at z) h +
        ii * frechet_derivative
               (\w. frechet_derivative f (at w) ii) (at z) h`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    SUBGOAL_THEN
     `(\w. ii * frechet_derivative (f:complex->complex) (at w) ii)
      differentiable (at z) /\
      frechet_derivative
       (\w. ii * frechet_derivative (f:complex->complex) (at w) ii) (at z) =
      \h. ii * frechet_derivative
                 (\w. frechet_derivative f (at w) ii) (at z) h`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC DIFFERENTIABLE_COMPLEX_LMUL THEN ASM_SIMP_TAC[];
        MP_TAC(ISPECL
         [`\w. frechet_derivative (f:complex->complex) (at w) ii`;
          `\u:complex. ii * u`; `z:complex`]
         FRECHET_DERIVATIVE_LINEAR_COMPOSE) THEN
        ASM_SIMP_TAC[LINEAR_COMPLEX_MUL]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIFFERENTIABLE_ADD THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`\w. frechet_derivative (f:complex->complex) (at w) (Cx(&1))`;
        `\w. ii * frechet_derivative (f:complex->complex) (at w) ii`;
        `z:complex`] FRECHET_DERIVATIVE_ADD) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\w. cnj(wirtinger_dbar f w)) differentiable (at z) /\
    wirtinger_dbar (\w. cnj(wirtinger_dbar f w)) z =
    cnj(inv(Cx(&2)) * wirtinger_dz g z)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\w. inv(Cx(&2)) * (g:complex->complex) w) differentiable (at z)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DIFFERENTIABLE_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\w. inv(Cx(&2)) * (g:complex->complex) w`; `cnj`; `z:complex`]
       DIFFERENTIABLE_CHAIN_AT) THEN
      ASM_SIMP_TAC[o_DEF; DIFFERENTIABLE_LINEAR; LINEAR_CNJ];
      MP_TAC(ISPECL
       [`\w. inv(Cx(&2)) * (g:complex->complex) w`; `z:complex`]
       WIRTINGER_DBAR_CNJ_WIRTINGER_DZ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL
       [`\w. inv(Cx(&2)) * (g:complex->complex) w`;
        `\h. inv(Cx(&2)) * frechet_derivative (g:complex->complex) (at z) h`;
        `inv(Cx(&2)) * wirtinger_dz g z`;
        `inv(Cx(&2)) * wirtinger_dbar g z`; `z:complex`]
       WIRTINGER_UNIQUE) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`g:complex->complex`; `\u:complex. inv(Cx(&2)) * u`;
          `frechet_derivative (g:complex->complex) (at z)`;
          `\u:complex. inv(Cx(&2)) * u`; `z:complex`] DIFF_CHAIN_AT) THEN
        REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS; HAS_DERIVATIVE_LINEAR;
                     LINEAR_COMPLEX_MUL];
        X_GEN_TAC `h:complex` THEN
        MP_TAC(ISPECL [`g:complex->complex`; `z:complex`; `h:complex`]
          FRECHET_DERIVATIVE_WIRTINGER) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        CONV_TAC COMPLEX_RING]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\w. Cx(Im w)) differentiable (at z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`at(z:complex)`; `Cx o Im`] DIFFERENTIABLE_LINEAR) THEN
    REWRITE_TAC[LINEAR_CX_IM; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `shadow_operator (&1) f =
    \w. (Cx(&2) * ii) *
        (\w. Cx(Im w) * (\w. cnj(wirtinger_dbar f w)) w) w`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; shadow_operator; REAL_ZPOW_1;
                COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\w. Cx(Im w) * (\w. cnj(wirtinger_dbar f w)) w) differentiable (at z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`( * ):complex->complex->complex`; `\w:complex. Cx(Im w)`;
      `\w. cnj(wirtinger_dbar f w)`;
      `frechet_derivative (\w:complex. Cx(Im w)) (at z)`;
      `frechet_derivative (\w. cnj(wirtinger_dbar f w)) (at z)`;
      `z:complex`] HAS_DERIVATIVE_BILINEAR_AT) THEN
    ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL; GSYM FRECHET_DERIVATIVE_WORKS] THEN
    REWRITE_TAC[differentiable] THEN MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[WIRTINGER_DBAR_LMUL] THEN
  MP_TAC(ISPECL
   [`\w:complex. Cx(Im w)`; `\w. cnj(wirtinger_dbar f w)`; `z:complex`]
   WIRTINGER_DBAR_MUL) THEN
  ASM_REWRITE_TAC[WIRTINGER_DBAR_CX_IM] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[WIRTINGER_DZ_FRECHET] THEN
  EXPAND_TAC "g" THEN
  REWRITE_TAC[CNJ_MUL; CNJ_ADD; CNJ_SUB; CNJ_DIV; CNJ_INV; CNJ_CX; CNJ_II] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let HOLOMORPHIC_ON_SHADOW_OPERATOR = prove
 (`!f s. open s /\ continuously_differentiable 2 s f
         ==> (shadow_operator (&1) f holomorphic_on s <=>
              !z. z IN s
                  ==> Cx(Im z) *
                      (frechet_derivative
                         (\w. frechet_derivative f (at w) (Cx(&1))) (at z)
                         (Cx(&1)) +
                       frechet_derivative
                         (\w. frechet_derivative f (at w) ii) (at z) ii) =
                      ii * frechet_derivative f (at z) (Cx(&1)) -
                      frechet_derivative f (at z) ii)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN; GSYM complex_differentiable] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `(z:complex) IN s` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `s:complex->bool`; `z:complex`]
    WIRTINGER_DBAR_SHADOW_OPERATOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`shadow_operator (&1) f`; `z:complex`]
    WIRTINGER_DBAR_EQ_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[COMPLEX_ENTIRE; CNJ_EQ_0; COMPLEX_SUB_0; complex_div;
              COMPLEX_INV_EQ_0; II_NZ; CX_INJ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]);;

let HAS_DERIVATIVE_CX_IM_RPOW_MUL_GEN = prove
 (`!b g g' w.
        &0 < Im w /\ (g has_derivative g') (at w)
        ==> ((\w. Cx(Im w rpow b) * g w) has_derivative
             (\h. Cx(Im w rpow b) * g' h +
                  (Cx(b * Im w rpow (b - &1)) * Cx(Im h)) * g w)) (at w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`( * ):complex->complex->complex`; `\w. Cx(Im w rpow b)`;
    `g:complex->complex`;
    `\h. Cx(b * Im w rpow (b - &1)) * Cx(Im h)`;
    `g':complex->complex`; `w:complex`] HAS_DERIVATIVE_BILINEAR_AT) THEN
  ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL; HAS_DERIVATIVE_CX_IM_RPOW]);;

let HYPERBOLIC_LAPLACIAN_RPOW_MUL = prove
 (`!k a f s z.
        open s /\ s SUBSET upper_halfplane /\
        continuously_differentiable 2 s f /\ z IN s
        ==> hyperbolic_laplacian k (\w. Cx(Im w rpow a) * f w) z =
            Cx(Im z rpow a) *
            (hyperbolic_laplacian k f z -
             Cx(&2 * a * Im z) * frechet_derivative f (at z) ii) +
            Cx(a * (&1 - a)) * Cx(Im z rpow a) * f z`,
  REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_2] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!w. w IN s ==> &0 < Im w` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; IN_UPPER_HALFPLANE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN s
        ==> frechet_derivative (\w. Cx(Im w rpow a) * f w) (at w) =
            \h. Cx(Im w rpow a) * frechet_derivative f (at w) h +
                (Cx(a * Im w rpow (a - &1)) * Cx(Im h)) * f w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN
    MATCH_MP_TAC HAS_DERIVATIVE_CX_IM_RPOW_MUL_GEN THEN
    ASM_SIMP_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. frechet_derivative
          (\w. frechet_derivative (\w. Cx(Im w rpow a) * f w) (at w) v)
          (at z) =
        \h. (Cx(Im z rpow a) *
             frechet_derivative
               (\w. frechet_derivative f (at w) v) (at z) h +
             (Cx(a * Im z rpow (a - &1)) * Cx(Im h)) *
             frechet_derivative f (at z) v) +
            (Cx(Im z rpow (a - &1)) *
             ((Cx a * Cx(Im v)) * frechet_derivative f (at z) h) +
             (Cx((a - &1) * Im z rpow (a - &1 - &1)) * Cx(Im h)) *
             ((Cx a * Cx(Im v)) * f z))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    TRANS_TAC EQ_TRANS
     `frechet_derivative
       (\w. Cx(Im w rpow a) * frechet_derivative f (at w) v +
            Cx(Im w rpow (a - &1)) * ((Cx a * Cx(Im v)) * f w)) (at z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      EXISTS_TAC `s:complex->bool` THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[CX_MUL] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN
    MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`a:real`; `\w. frechet_derivative (f:complex->complex) (at w) v`;
        `frechet_derivative
          (\w. frechet_derivative (f:complex->complex) (at w) v) (at z)`;
        `z:complex`] HAS_DERIVATIVE_CX_IM_RPOW_MUL_GEN) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
      MP_TAC(ISPECL
       [`a - &1`; `\w. (Cx a * Cx(Im v)) * (f:complex->complex) w`;
        `\h. (Cx a * Cx(Im v)) *
             frechet_derivative (f:complex->complex) (at z) h`;
        `z:complex`] HAS_DERIVATIVE_CX_IM_RPOW_MUL_GEN) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL
       [`f:complex->complex`; `\u:complex. (Cx a * Cx(Im v)) * u`;
        `frechet_derivative (f:complex->complex) (at z)`;
        `\u:complex. (Cx a * Cx(Im v)) * u`; `z:complex`] DIFF_CHAIN_AT) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS; HAS_DERIVATIVE_LINEAR;
                   LINEAR_COMPLEX_MUL]];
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

let HOLOMORPHIC_ON_SHADOW_OPERATOR_HYPERBOLIC_LAPLACIAN = prove
 (`!f. continuously_differentiable 2 upper_halfplane f
       ==> (shadow_operator (&1) f holomorphic_on upper_halfplane <=>
            !z. z IN upper_halfplane
                ==> hyperbolic_laplacian (&1)
                      (\w. Cx(Im w rpow (&1 / &2)) * f w) z =
                    Cx(&1 / &4) * Cx(Im z rpow (&1 / &2)) * f z)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_SHADOW_OPERATOR; OPEN_UPPER_HALFPLANE] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `z IN upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`&1`; `&1 / &2`; `f:complex->complex`; `upper_halfplane`; `z:complex`]
   HYPERBOLIC_LAPLACIAN_RPOW_MUL) THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; SUBSET_REFL] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[hyperbolic_laplacian] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_ARITH `&2 * &1 / &2 * y = y`; REAL_MUL_LID; CX_POW] THEN
  SUBGOAL_THEN
   `~(Cx(Im z) = Cx(&0)) /\ ~(Cx(Im z rpow (&1 / &2)) = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; RPOW_POS_LT];
    CONV_TAC COMPLEX_FIELD]);;

let HYPERBOLIC_LAPLACIAN_NEG_CNJ = prove
 (`!k f s z.
        open s /\ continuously_differentiable 2 s f /\ --cnj z IN s
        ==> hyperbolic_laplacian k (\w. f(--cnj w)) z =
            hyperbolic_laplacian (--k) f (--cnj z)`,
  REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_2] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = {w | --cnj w IN (s:complex->bool)}` THEN
  SUBGOAL_THEN `open(t:complex->bool) /\ z IN t` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
      REWRITE_TAC[linear; CNJ_ADD; COMPLEX_CMUL; CNJ_MUL; CNJ_CX] THEN
      CONJ_TAC THEN REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[IN_ELIM_THM] THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. frechet_derivative
          (\w. frechet_derivative (\w. (f:complex->complex)(--cnj w))
                                  (at w) h) (at z) =
        \d. frechet_derivative
              (\x. frechet_derivative f (at x) (--cnj h)) (at (--cnj z))
              (--cnj d)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    TRANS_TAC EQ_TRANS
     `frechet_derivative
       (\w. (\x. frechet_derivative (f:complex->complex) (at x) (--cnj h))
            (--cnj w)) (at z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      EXISTS_TAC `t:complex->bool` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[FRECHET_DERIVATIVE_NEG_CNJ];
      MATCH_MP_TAC FRECHET_DERIVATIVE_NEG_CNJ THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frechet_derivative
      (\x. frechet_derivative (f:complex->complex) (at x) (--Cx(&1)))
      (at (--cnj z)) =
    \d. --(frechet_derivative
            (\x. frechet_derivative f (at x) (Cx(&1))) (at (--cnj z)) d)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `frechet_derivative
       (\x. --(frechet_derivative (f:complex->complex) (at x) (Cx(&1))))
       (at (--cnj z))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      EXISTS_TAC `s:complex->bool` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC LINEAR_NEG THEN
      MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`\x. frechet_derivative (f:complex->complex) (at x) (Cx(&1))`;
        `(--):complex->complex`; `--cnj z`]
       FRECHET_DERIVATIVE_LINEAR_COMPOSE) THEN
      ASM_SIMP_TAC[LINEAR_NEGATION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. frechet_derivative
          (\x. frechet_derivative (f:complex->complex) (at x) (Cx(&1)))
          (at (--cnj z)) (--d) =
        --(frechet_derivative
            (\x. frechet_derivative f (at x) (Cx(&1))) (at (--cnj z)) d) /\
        frechet_derivative f (at (--cnj z)) (--d) =
        --(frechet_derivative f (at (--cnj z)) d)`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC LINEAR_NEG THEN
    MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[hyperbolic_laplacian; FRECHET_DERIVATIVE_NEG_CNJ] THEN
  ASM_REWRITE_TAC[CNJ_CX; CNJ_II; COMPLEX_NEG_NEG; IM_NEG; IM_CNJ;
                  REAL_NEG_NEG; CX_MUL; CX_NEG] THEN
  BINOP_TAC THENL [REFL_TAC; CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Functions with a Dirichlet character at the level n: the slash by an      *)
(* element of the modular group has the period n and is square integrable    *)
(* over the strip of width n. A holomorphic function of this kind is a       *)
(* cusp form of weight one, and so is the shadow of a continuously           *)
(* differentiable one, if it is holomorphic.                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_CHARACTER_PERIODIC = prove
 (`!k n c f g z.
        ~(n = 0) /\ dirichlet_character n c /\
        (!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> modular_slash k g f z =
                   c(num_of_int(g$2$2 rem &n)) * f z) /\
        g IN group_carrier modular_group /\ z IN upper_halfplane
        ==> modular_slash k g f (z + Cx(&n)) = modular_slash k g f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `congruence_subgroup_1 n`; `f:complex->complex`; `g:int^2^2`;
    `&n:int`; `z:complex`] MODULAR_SLASH_PERIODIC) THEN
  REWRITE_TAC[int_of_num_th] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               CONGRUENCE_SUBGROUP_1_CONJUGATION_TRANSLATION] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_CHARACTER_CONGRUENCE_SUBGROUP_1 THEN
    EXISTS_TAC `c:num->complex` THEN ASM_REWRITE_TAC[];
    CONV_TAC INTEGER_RULE]);;

let MODULAR_SLASH_SQUARE_INTEGRABLE_STRIP = prove
 (`!k f g n.
        g IN group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> (\z. lift(norm(modular_slash k g f z) pow 2 / Im z))
                 integrable_on
                 {z | &0 <= Re z /\ Re z <= &1 /\ &1 <= Im z})
        ==> (\z. lift(norm(modular_slash k g f z) pow 2 / Im z))
            integrable_on {z | &0 <= Re z /\ Re z <= &n /\ &1 <= Im z}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SQUARE_INTEGRABLE_STRIP_TRANSLATES THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `group_mul modular_group g (ring_mat2 (&1) (&j) (&0) (&1))`) THEN
  ASM_SIMP_TAC[GROUP_MUL; MODULAR_GROUP_TRANSLATION] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] INTEGRABLE_EQ) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_SLASH_MUL_MODULAR; MODULAR_GROUP_TRANSLATION;
               MODULAR_SLASH_TRANSLATION; int_of_num_th]);;

let CUSP_FORMS_CHARACTER_SQUARE_INTEGRABLE = prove
 (`!n c f.
        ~(n = 0) /\ dirichlet_character n c /\
        f holomorphic_on upper_halfplane /\
        (!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> modular_slash (&1) g f z =
                   c(num_of_int(g$2$2 rem &n)) * f z) /\
        (!g. g IN group_carrier modular_group
             ==> (\z. lift(norm(modular_slash (&1) g f z) pow 2 / Im z))
                 integrable_on
                 {z | &0 <= Re z /\ Re z <= &1 /\ &1 <= Im z})
        ==> f IN cusp_forms_character (&1) n c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORMS_CHARACTER_FROM_SLASH THEN
  EXISTS_TAC `{}:int^2^2->bool` THEN
  ASM_REWRITE_TAC[IN_CUSP_FORMS; NOT_IN_EMPTY] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_PERIODIC_SQUARE_INTEGRABLE THEN
  MAP_EVERY EXISTS_TAC [`&n:real`; `&1:real`] THEN
  ASM_SIMP_TAC[REAL_LT_01; REAL_OF_NUM_LT; LT_NZ;
               MODULAR_SLASH_SQUARE_INTEGRABLE_STRIP] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `g IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_SLASH_CHARACTER_PERIODIC THEN
    EXISTS_TAC `c:num->complex` THEN ASM_REWRITE_TAC[]]);;

let SHADOW_OPERATOR_CUSP_FORMS_CHARACTER = prove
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
        ==> shadow_operator (&1) f IN
            cusp_forms_character (&1) n (\m. cnj(c m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane ==> (f:complex->complex) differentiable (at w)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
     [CONTINUOUSLY_DIFFERENTIABLE_1]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
          ==> shadow_operator (&1) (modular_slash (&1) g f) z =
              modular_slash (&1) g (shadow_operator (&1) f) z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`&1:int`; `g:int^2^2`; `f:complex->complex`; `z:complex`]
      SHADOW_OPERATOR_MODULAR_SLASH) THEN
    REWRITE_TAC[INT_ARITH `&2 - &1:int = &1`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  MATCH_MP_TAC CUSP_FORMS_CHARACTER_FROM_SLASH THEN
  EXISTS_TAC `{}:int^2^2->bool` THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CNJ; IN_CUSP_FORMS; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (g:int^2^2)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `g IN group_carrier modular_group` THEN
      SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
      ALL_TAC] THEN
    MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `shadow_operator (&1) (modular_slash (&1) g f)` THEN
    CONJ_TAC THENL
     [MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SHADOW_OPERATOR_PERIODIC_SQUARE_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC [`&n:real`; `&1:real`] THEN
    ASM_SIMP_TAC[REAL_LT_01; REAL_OF_NUM_LT; LT_NZ;
                 MODULAR_SLASH_SQUARE_INTEGRABLE_STRIP;
                 CONTINUOUSLY_DIFFERENTIABLE_MODULAR_SLASH] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MODULAR_SLASH_CHARACTER_PERIODIC THEN
      EXISTS_TAC `c:num->complex` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`modular_slash (&1) g (shadow_operator (&1) f)`;
        `shadow_operator (&1) (modular_slash (&1) g f)`;
        `upper_halfplane`] HOLOMORPHIC_EQ) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `g IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:int^2^2`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `shadow_operator (&1)
        (\w. c(num_of_int((g:int^2^2)$2$2 rem &n)) * f w) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SHADOW_OPERATOR_EQ THEN EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE];
      MATCH_MP_TAC SHADOW_OPERATOR_LMUL THEN ASM_SIMP_TAC[]]]);;

let CNJ_SHADOW_OPERATOR_CUSP_FORMS_CHARACTER = prove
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
        ==> (\z. cnj(shadow_operator (&1) f (--cnj z))) IN
            cusp_forms_character (&1) n c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP SHADOW_OPERATOR_CUSP_FORMS_CHARACTER) THEN
  DISCH_THEN(MP_TAC o MATCH_MP CUSP_FORMS_CHARACTER_CNJ) THEN
  REWRITE_TAC[CNJ_CNJ; ETA_AX]);;

let HARMONIC_WEIGHT_ONE_CUSP_FORMS_CHARACTER = prove
 (`!n c f.
        ~(n = 0) /\ dirichlet_character n c /\
        continuously_differentiable 1 upper_halfplane f /\
        (!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> modular_slash (&1) g f z =
                   c(num_of_int(g$2$2 rem &n)) * f z) /\
        (!z. z IN upper_halfplane ==> shadow_operator (&1) f z = Cx(&0)) /\
        (!g. g IN group_carrier modular_group
             ==> (\z. lift(norm(modular_slash (&1) g f z) pow 2 / Im z))
                 integrable_on
                 {z | &0 <= Re z /\ Re z <= &1 /\ &1 <= Im z})
        ==> f IN cusp_forms_character (&1) n c`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CUSP_FORMS_CHARACTER_SQUARE_INTEGRABLE THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UPPER_HALFPLANE] THEN
  REWRITE_TAC[GSYM complex_differentiable] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`&1:int`; `f:complex->complex`; `z:complex`]
    SHADOW_OPERATOR_EQ_0) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT THEN
    MAP_EVERY EXISTS_TAC [`1`; `upper_halfplane`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Hecke relations pass from f to its shadow and to the reflected shadow;    *)
(* hence a nonzero f yields a nonzero cusp form of weight one with the       *)
(* same relations.                                                           *)
(* ------------------------------------------------------------------------- *)

let SHADOW_OPERATOR_HECKE_RELATION = prove
 (`!f p a w.
        ~(p = 0) /\
        (!z. z IN upper_halfplane ==> f differentiable (at z)) /\
        (!z. z IN upper_halfplane
             ==> a * f z =
                 w * f(Cx(&p) * z) +
                 vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p))) / Cx(&p))
        ==> !z. z IN upper_halfplane
                ==> cnj a * shadow_operator (&1) f z =
                    cnj w * shadow_operator (&1) f (Cx(&p) * z) +
                    vsum {b | b < p}
                         (\b. shadow_operator (&1) f
                                ((z + Cx(&b)) / Cx(&p))) / Cx(&p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &p /\ &0 < inv(&p)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b u. (u + Cx(&b)) / Cx(&p) = Cx(inv(&p)) * u + Cx(&b / &p)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[CX_INV; CX_DIV] THEN
    SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN upper_halfplane ==> Cx(&p) * z IN upper_halfplane) /\
    (!b z. z IN upper_halfplane
           ==> Cx(inv(&p)) * z + Cx(&b / &p) IN upper_halfplane)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_MUL_CX; IM_CX;
                 REAL_ADD_RID; REAL_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN upper_halfplane
         ==> (\u. (f:complex->complex)(Cx(&p) * u)) differentiable (at z)) /\
    (!b z. z IN upper_halfplane
           ==> (\u. (f:complex->complex)(Cx(inv(&p)) * u + Cx(&b / &p)))
               differentiable (at z))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL
       [`\u:complex. Cx(&p) * u`; `f:complex->complex`; `z:complex`]
       DIFFERENTIABLE_CHAIN_AT);
      MP_TAC(ISPECL
       [`\u:complex. Cx(inv(&p)) * u + Cx(&b / &p)`; `f:complex->complex`;
        `z:complex`] DIFFERENTIABLE_CHAIN_AT)] THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE THEN
    COMPLEX_DIFFERENTIABLE_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [COMPLEX_FIELD `x / y:complex = inv y * x`]) THEN
  ASM_REWRITE_TAC[COMPLEX_FIELD `x / y:complex = inv y * x`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1:int`; `\u. a * (f:complex->complex) u`;
    `\u. w * (f:complex->complex)(Cx(&p) * u) +
         inv(Cx(&p)) *
         vsum {b | b < p} (\b. f(Cx(inv(&p)) * u + Cx(&b / &p)))`;
    `upper_halfplane`; `z:complex`] SHADOW_OPERATOR_EQ) THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; SHADOW_OPERATOR_LMUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`&1:int`; `\u. w * (f:complex->complex)(Cx(&p) * u)`;
    `\u. inv(Cx(&p)) *
         vsum {b | b < p}
              (\b. (f:complex->complex)(Cx(inv(&p)) * u + Cx(&b / &p)))`;
    `z:complex`] SHADOW_OPERATOR_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_COMPLEX_LMUL THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC DIFFERENTIABLE_VSUM THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`&1:int`; `\u. (f:complex->complex)(Cx(&p) * u)`; `w:complex`;
    `z:complex`] SHADOW_OPERATOR_LMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`&1:int`;
    `\u. vsum {b | b < p}
              (\b. (f:complex->complex)(Cx(inv(&p)) * u + Cx(&b / &p)))`;
    `inv(Cx(&p))`; `z:complex`] SHADOW_OPERATOR_LMUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_VSUM THEN ASM_SIMP_TAC[FINITE_NUMSEG_LT];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`&1:int`;
    `\b u. (f:complex->complex)(Cx(inv(&p)) * u + Cx(&b / &p))`;
    `{b:num | b < p}`; `z:complex`] SHADOW_OPERATOR_VSUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SHADOW_OPERATOR_DILATION; SHADOW_OPERATOR_AFFINE;
               REAL_LT_IMP_NZ; INT_SUB_REFL; REAL_ZPOW_0; COMPLEX_MUL_LID] THEN
  REWRITE_TAC[CNJ_INV; CNJ_CX]);;

let CNJ_SHADOW_OPERATOR_HECKE_RELATION = prove
 (`!f p a w.
        ~(p = 0) /\
        (!z. z IN upper_halfplane ==> f differentiable (at z)) /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
        (!z. z IN upper_halfplane
             ==> a * f z =
                 w * f(Cx(&p) * z) +
                 vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p))) / Cx(&p))
        ==> !z. z IN upper_halfplane
                ==> a * cnj(shadow_operator (&1) f (--cnj z)) =
                    w * cnj(shadow_operator (&1) f (--cnj(Cx(&p) * z))) +
                    vsum {b | b < p}
                         (\b. cnj(shadow_operator (&1) f
                                   (--cnj((z + Cx(&b)) / Cx(&p))))) /
                    Cx(&p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `--cnj z IN upper_halfplane` ASSUME_TAC THENL
   [UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_NEG; IM_CNJ; REAL_NEG_NEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `p:num`; `a:complex`; `w:complex`]
    SHADOW_OPERATOR_HECKE_RELATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `--cnj z`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
  SIMP_TAC[CNJ_ADD; CNJ_MUL; CNJ_CNJ; CNJ_DIV; CNJ_CX; CNJ_VSUM;
           FINITE_NUMSEG_LT] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CNJ_MUL; CNJ_CX; COMPLEX_MUL_RNEG] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC
   [`\b:num. if b = 0 then 0 else p - b`;
    `\b:num. if b = 0 then 0 else p - b`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `b = 0` THEN ASM_REWRITE_TAC[LT_NZ] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `b = 0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[LT_NZ] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN
   `--((cnj z + Cx(&(p - b))) / Cx(&p)) IN upper_halfplane`
  ASSUME_TAC THENL
   [UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_NEG; IM_DIV_CX; IM_ADD; IM_CX;
                IM_CNJ; REAL_ADD_RID] THEN
    DISCH_TAC THEN
    REWRITE_TAC[real_div; REAL_MUL_LNEG; REAL_NEG_NEG] THEN
    REWRITE_TAC[GSYM real_div] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&1:int`; `f:complex->complex`; `&1`;
    `--((cnj z + Cx(&(p - b))) / Cx(&p))`] SHADOW_OPERATOR_PERIODIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE; CX_SUB] THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

let HARMONIC_WEIGHT_ONE_HECKE_CUSP_FORM = prove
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
                 {z | &0 <= Re z /\ Re z <= &1 /\ &1 <= Im z}) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
        ==> ?h. h IN cusp_forms_character (&1) n c /\
                ~(!z. z IN upper_halfplane ==> h z = Cx(&0)) /\
                !p a w.
                    ~(p = 0) /\
                    (!z. z IN upper_halfplane
                         ==> a * f z =
                             w * f(Cx(&p) * z) +
                             vsum {b | b < p}
                                  (\b. f((z + Cx(&b)) / Cx(&p))) / Cx(&p))
                    ==> !z. z IN upper_halfplane
                            ==> a * h z =
                                w * h(Cx(&p) * z) +
                                vsum {b | b < p}
                                     (\b. h((z + Cx(&b)) / Cx(&p))) /
                                Cx(&p)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `!z. z IN upper_halfplane ==> shadow_operator (&1) f z = Cx(&0)`
  THENL
   [EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC HARMONIC_WEIGHT_ONE_CUSP_FORMS_CHARACTER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\z. cnj(shadow_operator (&1) f (--cnj z))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CNJ_SHADOW_OPERATOR_CUSP_FORMS_CHARACTER THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `--cnj z`) THEN
    REWRITE_TAC[CNJ_NEG; CNJ_CNJ; COMPLEX_NEG_NEG; CNJ_EQ_0] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_NEG; IM_CNJ; REAL_NEG_NEG];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CNJ_SHADOW_OPERATOR_HECKE_RELATION THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
       [CONTINUOUSLY_DIFFERENTIABLE_1]) THEN
      SIMP_TAC[];
      MP_TAC(ISPECL [`n:num`; `&1:int`; `c:num->complex`;
                     `f:complex->complex`]
        MODULAR_SLASH_CHARACTER_CONGRUENCE_SUBGROUP_1) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `sl2_t`) THEN
      REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; MODULAR_SLASH_T]]]);;
