(* ========================================================================= *)
(* L-functions of modular forms of level n: analytic continuation and the    *)
(* functional equation through the Fricke involution.                        *)
(*                                                                           *)
(* For a modular form f of weight k (a natural number) for Gamma_1(n),       *)
(* n > 0, with q-coefficients a(m) = qcoefficient (&1) f m, and with         *)
(* W f = fricke_involution n (&k) f of Modular/atkin_lehner.ml and its       *)
(* coefficients b(m) = qcoefficient (&1) (W f) m,                            *)
(*                                                                           *)
(*   modular_lfunction_level n k f s   is the L-function of f on the whole   *)
(*                                     plane, the continuation of the        *)
(*                                     Dirichlet series sum_{m >= 1}         *)
(*                                     a(m) / m^s.                           *)
(*                                                                           *)
(* It is defined in closed form, like modular_lfunction of                   *)
(* Modular/lfunction.ml. With F(t) = f(i t / sqrt(n)) - a(0),                *)
(* G(t) = (W f)(i t / sqrt(n)) - b(0) and                                    *)
(*   X(s) = int_1^oo t^(s-1) F(t) dt + i^k int_1^oo t^(k-s-1) G(t) dt,       *)
(* an entire function of s, the definition is                                *)
(*   L(s) = (2 pi / sqrt(n))^s (X(s) / Gamma(s) - a(0) / Gamma(s + 1)        *)
(*                              - i^k b(0) / (Gamma(s) (k - s)))             *)
(* where 1 / Gamma is the entire function inv o cgamma, so that the formula  *)
(* makes sense for every s other than k. For n = 1 and a form of level one,  *)
(* where W f = f, this is modular_lfunction k f s                            *)
(* (MODULAR_LFUNCTION_LEVEL_1).                                              *)
(*                                                                           *)
(* Absolute convergence, for a subgroup G of finite index of the modular     *)
(* group (G subgroup_of modular_group /\                                     *)
(* FINITE(group_cosets modular_group G)) that contains T:                    *)
(*   MODULAR_FORMS_LSERIES_ABSCONV_GEN, CUSP_FORMS_LSERIES_ABSCONV_GEN: the  *)
(*     Dirichlet series of the coefficients of a form of weight k converges  *)
(*     absolutely for Re s > k + 1, and for Re s > k / 2 + 1 for cusp forms  *)
(*     (by the bounds |a(m)| <= C m^k and, for cusp forms, |a(m)|^2 <= C m^k *)
(*     of Modular/subgroup_forms.ml).                                        *)
(*                                                                           *)
(* The facts on the growth of forms for G and on their values on the         *)
(* imaginary axis (the continuity of t |-> f(i t / c), the decay of          *)
(* f(i t) - a(0), and the integrability of t^w (f(i t / c) - a(0)) over      *)
(* [1,oo)) that are used here are in Modular/subgroup_forms.ml and           *)
(* Modular/lfunction.ml; the relation f(i / (sqrt(n) t)) =                   *)
(* i^k t^k (W f)(i t / sqrt(n)) and the coefficients of W (W f) are in       *)
(* Modular/atkin_lehner.ml.                                                  *)
(*                                                                           *)
(* The L-function, for f in modular_forms (&k) (congruence_subgroup_1 n) and *)
(* n > 0:                                                                    *)
(*   MODULAR_LFUNCTION_LEVEL_COMPLETED_EXPLICIT,                             *)
(*   MODULAR_LFUNCTION_LEVEL_COMPLETED: X, as a function of f and s, is      *)
(*     entire in s and bounded on vertical strips,                           *)
(*     X f (k - s) = i^k X (W f) s, the Mellin transform                     *)
(*     int_0^oo t^(s-1) F(t) dt is X f s - a(0) / s - i^k b(0) / (k - s)     *)
(*     for Re s > k (for Re s > 0 if b(0) = 0, for all s if also a(0) = 0),  *)
(*     and Gamma(s) (sqrt(n) / (2 pi))^s L(s) =                              *)
(*     X f s - a(0) / s - i^k b(0) / (k - s) for all s other than            *)
(*     0, -1, -2, ...                                                        *)
(*   MODULAR_LFUNCTION_LEVEL_SUMS: for Re s > k + 1 the series of            *)
(*     a(m) / m^s over m >= 1 sums to L(s);                                  *)
(*     MODULAR_LFUNCTION_LEVEL_SUMS_CUSP_FORMS: the same for cusp forms and  *)
(*     Re s > k / 2 + 1; MODULAR_LFUNCTION_LEVEL_SUMS_ABSCONV: the same      *)
(*     wherever the series converges absolutely and Re s > k (or Re s > 0    *)
(*     and b(0) = 0).                                                        *)
(*   HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL: L is holomorphic away from k;   *)
(*     HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_CUSP_FORMS: it is entire for   *)
(*     cusp forms; HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_MINUS_POLE: in     *)
(*     general L(s) - i^k b(0) (2 pi / sqrt(n))^s / (Gamma(s) (s - k)) is    *)
(*     entire; MODULAR_LFUNCTION_LEVEL_POLE: (s - k) L(s) tends to           *)
(*     (2 pi i / sqrt(n))^k b(0) / Gamma(k) at k.                            *)
(*   MODULAR_LFUNCTION_LEVEL_0: L(0) = -a(0);                                *)
(*     MODULAR_LFUNCTION_LEVEL_NEG_NUM: L(-m) = 0 for m >= 1 (these hold for *)
(*     every k and f, by the definition).                                    *)
(*   MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION: with                       *)
(*     Lambda(f,s) = Gamma(s) (sqrt(n) / (2 pi))^s L(f,s),                   *)
(*       Lambda(f, k - s) = i^k Lambda(W f, s)                               *)
(*     for all s other than 0, -1, -2, ... and k, k + 1, k + 2, ... (the     *)
(*     poles of the two gamma factors, where cgamma is 0 in HOL Light).      *)
(*     MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION_ALT: the same in the form *)
(*       L(f, k - s) / (c^(k-s) Gamma(s)) = i^k L(W f, s) / (c^s Gamma(k-s)) *)
(*     with c = 2 pi / sqrt(n) and the entire function inv o cgamma, for all *)
(*     s other than 0 and k;                                                 *)
(*     MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION_CUSP_FORMS: for every s   *)
(*     if f is a cusp form.                                                  *)
(*     MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION_EIGEN: if W f = e f on    *)
(*     the upper half-plane then Lambda(f, k - s) = i^k e Lambda(f, s);      *)
(*     MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION_CHARACTER (and _CUSP_):   *)
(*     for a form with the Dirichlet character c mod n, where W f has the    *)
(*     character \m. cnj(c m).                                               *)
(*   MODULAR_LFUNCTION_LEVEL_EQ, _CMUL, _ADD: L depends only on the values   *)
(*     of f on the upper half-plane (for all functions f) and is linear in   *)
(*     f.                                                                    *)
(*   MODULAR_LFUNCTION_LEVEL_UNIQUE: a function that is holomorphic on the   *)
(*     plane without k and is the sum of the Dirichlet series for            *)
(*     Re s > k + 1 agrees with L away from k. Hence, for s other than k:    *)
(*     MODULAR_LFUNCTION_LEVEL_INDEPENDENT, MODULAR_LFUNCTION_LEVEL_MUL: the *)
(*     L-functions of f for two levels agree, in particular for n and a      *)
(*     multiple n d; MODULAR_LFUNCTION_LEVEL_LEVEL_ONE: for a form of level  *)
(*     one it is modular_lfunction k f s, at every level;                    *)
(*     MODULAR_LFUNCTION_LEVEL_DILATION: the L-function of f(d z), of level  *)
(*     n d, is L(f,s) / d^s (by DIRICHLET_SERIES_DILATION of                 *)
(*     Multivariate/zeta.ml). The five theorems with the same                *)
(*     names and _CUSP_FORMS at the end are the same statements for cusp     *)
(*     forms, where they hold for every s.                                   *)
(*   FRICKE_INVOLUTION_EQ_II_CX: the converse of the relation on the         *)
(*     imaginary axis. For holomorphic f and g, f = c i^k W_n g follows from *)
(*     f(i y / sqrt n) = c y^-k g(i / (sqrt(n) y)) for y > 0.                *)
(*   HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_NO_POLE,                         *)
(*   MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION_NO_POLE: if the constant    *)
(*     term b(0) of W f vanishes then L is entire, and if a(0) vanishes as   *)
(*     well then the functional equation holds for every s (as for cusp      *)
(*     forms).                                                               *)
(*                                                                           *)
(* Growth and the cusps, for a subgroup G of finite index of the modular     *)
(* group and a function f that is invariant under G in weight k:             *)
(*   MODULAR_SLASH_GROWTH, LIM_NULL_MODULAR_SLASH_GROWTH,                    *)
(*   EVENTUALLY_BOUNDED_MODULAR_SLASH_GROWTH: if |f(z)| <= K Im(z)^-d for    *)
(*     Im z <= 1, then for x in the modular group with nonzero lower left    *)
(*     entry the slash of f by x is O(Im(z)^(d-k)) for Im z >= 1; so it      *)
(*     tends to 0 at +i oo if d < k, and if f is holomorphic it is bounded   *)
(*     there for every d.                                                    *)
(*   IN_MODULAR_FORMS_GROWTH, IN_CUSP_FORMS_GROWTH: so a holomorphic f with  *)
(*     such a bound is a modular form for G if it is bounded at +i oo, and a *)
(*     cusp form if d < k and it tends to 0 at +i oo.                        *)
(*   CUSP_FORMS_QCOEFFICIENT_BOUND_RPOW: the coefficients of a cusp form of  *)
(*     weight k for G, T in G, satisfy |a(m)| <= C m^(k/2), in terms of      *)
(*     rpow.                                                                 *)
(*                                                                           *)
(* Method. As in Modular/lfunction.ml, with two functions instead of one.    *)
(* The definition of the Fricke involution is the relation                   *)
(* F(t) + a(0) = i^k t^-k (G(1/t) + b(0)), so that Hecke's lemma             *)
(* (HECKE_MELLIN_GEN of Multivariate/mellin.ml) applies to F and G: X is     *)
(* entire and the Mellin transform of F is                                   *)
(* X(s) - a(0) / s - i^k b(0) / (k - s). On the other hand F is an           *)
(* exponential series, whose Mellin transform is                             *)
(* Gamma(s) (sqrt(n) / (2 pi))^s sum a(m) / m^s                              *)
(* (HAS_INTEGRAL_MELLIN_EXP_SERIES). Since W (W f) = (-1)^k f, exchanging f  *)
(* and W f in X gives X f (k - s) = i^k X (W f) s, which is the functional   *)
(* equation. The statements that compare two L-functions away from k are     *)
(* instances of the identity theorem (ANALYTIC_CONTINUATION). For the        *)
(* criteria in terms of growth, the slash of f by x is periodic, and on a    *)
(* vertical strip the automorphy factor of x is comparable to Im z; a        *)
(* holomorphic function of this kind is bounded at +i oo since its product   *)
(* with the nome tends to 0.                                                 *)
(* ========================================================================= *)

needs "Modular/lfunction.ml";;
needs "Modular/atkin_lehner.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Hence the bounds for the q-coefficients, if T is in G: |a(n)| <= C n^k    *)
(* for a modular form of weight k, and |a(n)|^2 <= C n^k for a cusp form     *)
(* (Hecke), by Cauchy's inequality on the line Im z = 1 / n; and the         *)
(* Dirichlet series of the coefficients converges absolutely for             *)
(* Re s > k + 1, and for Re s > k / 2 + 1 for cusp forms.                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_LSERIES_ABSCONV_GEN = prove
 (`!k G f s.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\ sl2_t IN G /\
        f IN modular_forms (&k) G /\ &k + &1 < Re s
        ==> real_summable (from 1)
              (\n. norm(qcoefficient (&1) f n / Cx(&n) cpow s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `G:int^2^2->bool`; `f:complex->complex`]
    MODULAR_FORMS_QCOEFFICIENT_BOUND_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  MATCH_MP_TAC REAL_SUMMABLE_DIRICHLET_SERIES_BOUND THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `&k:real`] THEN
  ASM_REWRITE_TAC[RPOW_POW]);;

let CUSP_FORMS_LSERIES_ABSCONV_GEN = prove
 (`!k G f s.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\ sl2_t IN G /\
        f IN cusp_forms (&k) G /\ &k / &2 + &1 < Re s
        ==> real_summable (from 1)
              (\n. norm(qcoefficient (&1) f n / Cx(&n) cpow s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `G:int^2^2->bool`; `f:complex->complex`]
    CUSP_FORMS_QCOEFFICIENT_BOUND_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  MATCH_MP_TAC REAL_SUMMABLE_DIRICHLET_SERIES_BOUND THEN
  MAP_EVERY EXISTS_TAC [`sqrt C`; `&k / &2`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&n rpow (&k / &2) = sqrt(&n pow k)` SUBST1_TAC THENL
   [SIMP_TAC[GSYM RPOW_SQRT; REAL_POW_LE; REAL_POS] THEN
    SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_POS] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[GSYM SQRT_MUL] THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The L-function of level n, and its relation to the entire function X of   *)
(* Hecke's lemma: the sum of the two integrals over [1,oo) in the            *)
(* definition, a function of the form f and of s.                            *)
(* ------------------------------------------------------------------------- *)

let modular_lfunction_level = new_definition
 `modular_lfunction_level n k (f:complex->complex) s =
        (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s *
        ((integral {t | &1 <= drop t}
            (\t. Cx(drop t) cpow (s - Cx(&1)) *
                 (f(ii * Cx(drop t / sqrt(&n))) - qcoefficient (&1) f 0)) +
          ii pow k *
          integral {t | &1 <= drop t}
            (\t. Cx(drop t) cpow (Cx(&k) - s - Cx(&1)) *
                 (fricke_involution n (&k) f (ii * Cx(drop t / sqrt(&n))) -
                  qcoefficient (&1) (fricke_involution n (&k) f) 0))) *
         inv(cgamma s) -
         qcoefficient (&1) f 0 * inv(cgamma(s + Cx(&1))) -
         ii pow k * qcoefficient (&1) (fricke_involution n (&k) f) 0 *
         inv(cgamma s) / (Cx(&k) - s))`;;

let MODULAR_LFUNCTION_LEVEL_COMPLETED_EXPLICIT = prove
 (`!n k f X.
        ~(n = 0) /\ f IN modular_forms (&k) (congruence_subgroup_1 n) /\
        (!g s. X g s =
               integral {t | &1 <= drop t}
                 (\t. Cx(drop t) cpow (s - Cx(&1)) *
                      (g(ii * Cx(drop t / sqrt(&n))) -
                       qcoefficient (&1) g 0)) +
               ii pow k *
               integral {t | &1 <= drop t}
                 (\t. Cx(drop t) cpow (Cx(&k) - s - Cx(&1)) *
                      (fricke_involution n (&k) g
                         (ii * Cx(drop t / sqrt(&n))) -
                       qcoefficient (&1) (fricke_involution n (&k) g) 0)))
        ==> X f holomorphic_on (:complex) /\
            (!a b. bounded (IMAGE (X f) {s | a <= Re s /\ Re s <= b})) /\
            (!s. X f (Cx(&k) - s) =
                 ii pow k * X (fricke_involution n (&k) f) s) /\
            (!s. (qcoefficient (&1) f 0 = Cx(&0) \/ &0 < Re s) /\
                 (qcoefficient (&1) (fricke_involution n (&k) f) 0 =
                  Cx(&0) \/
                  &k < Re s)
                 ==> ((\t. Cx(drop t) cpow (s - Cx(&1)) *
                           (f(ii * Cx(drop t / sqrt(&n))) -
                            qcoefficient (&1) f 0))
                      has_integral
                      X f s - qcoefficient (&1) f 0 / s -
                      ii pow k *
                      qcoefficient (&1) (fricke_involution n (&k) f) 0 /
                      (Cx(&k) - s))
                     {t | &0 <= drop t}) /\
            (!s. modular_lfunction_level n k f s =
                 (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s *
                 (X f s * inv(cgamma s) -
                  qcoefficient (&1) f 0 * inv(cgamma(s + Cx(&1))) -
                  ii pow k *
                  qcoefficient (&1) (fricke_involution n (&k) f) 0 *
                  inv(cgamma s) / (Cx(&k) - s))) /\
            (!s. (!m. ~(s = --Cx(&m)))
                 ==> cgamma s * modular_lfunction_level n k f s /
                     (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s =
                     X f s - qcoefficient (&1) f 0 / s -
                     ii pow k *
                     qcoefficient (&1) (fricke_involution n (&k) f) 0 /
                     (Cx(&k) - s))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   MP_TAC)) THEN
  SUBGOAL_THEN
   `fricke_involution n (&k) f IN modular_forms (&k) (congruence_subgroup_1 n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FRICKE_INVOLUTION_MODULAR_FORMS_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&k:int`; `congruence_subgroup_1 n`; `f:complex->complex`; `sqrt(&n)`]
   MODULAR_FORMS_II_CX_MELLIN_TAIL) THEN
  MP_TAC(ISPECL
   [`&k:int`; `congruence_subgroup_1 n`; `fricke_involution n (&k) f`;
    `sqrt(&n)`] MODULAR_FORMS_II_CX_MELLIN_TAIL) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  ABBREV_TAC `h = fricke_involution n (&k) f` THEN
  ABBREV_TAC `a0 = qcoefficient (&1) (f:complex->complex) 0` THEN
  ABBREV_TAC `b0 = qcoefficient (&1) (h:complex->complex) 0` THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\t. (f:complex->complex)(ii * Cx(t / sqrt(&n))) - a0`;
    `\t. (h:complex->complex)(ii * Cx(t / sqrt(&n))) - b0`;
    `a0:complex`; `b0:complex`; `ii pow k`; `&k:real`;
    `(X:(complex->complex)->complex->complex) f`] HECKE_MELLIN_GEN) THEN
  ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; II_NZ] THEN
  DISCH_THEN(fun th -> DISCH_THEN(LABEL_TAC "X") THEN MP_TAC th) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_SUB_ADD] THEN
      MP_TAC(ISPECL [`n:num`; `k:num`; `f:complex->complex`; `inv t:real`]
        FRICKE_INVOLUTION_II_CX) THEN
      ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
      SUBGOAL_THEN `inv(sqrt(&n) * inv t) = t / sqrt(&n)` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_INV_MUL; REAL_INV_INV; real_div; REAL_MUL_AC];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[CPOW_NEG; CPOW_N; CX_INJ; REAL_LT_IMP_NZ; CX_INV;
                   COMPLEX_POW_INV];
      GEN_TAC THEN USE_THEN "X" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o CONJUNCT1))) THEN
  REPLICATE_TAC 2 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  MATCH_MP_TAC(TAUT
   `a /\ b /\ c /\ (c ==> d) ==> a /\ b /\ c /\ d`) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:complex` THEN
    USE_THEN "X" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_RING
     `Cx(&k) - (Cx(&k) - s) - Cx(&1) = s - Cx(&1)`] THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane
          ==> fricke_involution n (&k) h z = (--Cx(&1)) pow k * f z`
    ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN
      ASM_SIMP_TAC[FRICKE_INVOLUTION_SQUARE; COMPLEX_ZPOW_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (fricke_involution n (&k) h) 0 =
      (--Cx(&1)) pow k * a0`
    SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["h"; "a0"] THEN
      REWRITE_TAC[GSYM COMPLEX_ZPOW_NUM] THEN
      MATCH_MP_TAC QCOEFFICIENT_FRICKE_INVOLUTION_SQUARE THEN
      EXISTS_TAC `congruence_subgroup_1 n` THEN
      ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. integral {t | &1 <= drop t}
            (\t. Cx(drop t) cpow w *
                 (fricke_involution n (&k) h (ii * Cx(drop t / sqrt(&n))) -
                  (--Cx(&1)) pow k * a0)) =
          (--Cx(&1)) pow k *
          integral {t | &1 <= drop t}
            (\t. Cx(drop t) cpow w *
                 ((f:complex->complex)(ii * Cx(drop t / sqrt(&n))) - a0))`
     (fun th -> REWRITE_TAC[th])
    THENL
     [GEN_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `integral {t | &1 <= drop t}
          (\t. (--Cx(&1)) pow k *
               Cx(drop t) cpow w *
               ((f:complex->complex)(ii * Cx(drop t / sqrt(&n))) - a0))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `fricke_involution n (&k) h (ii * Cx(drop t / sqrt(&n))) =
          (--Cx(&1)) pow k * f(ii * Cx(drop t / sqrt(&n)))`
        SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN
          REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX] THEN
          MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
          CONV_TAC COMPLEX_RING];
        MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL THEN
        MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
        EXPAND_TAC "a0" THEN
        MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MODULAR_FORMS_MELLIN_TAIL THEN
        MAP_EVERY EXISTS_TAC [`&k:int`; `congruence_subgroup_1 n`] THEN
        ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1]];
      ALL_TAC] THEN
    MATCH_MP_TAC(COMPLEX_RING
     `e * e * m = Cx(&1) ==> a + e * b = e * (b + e * m * a)`) THEN
    REWRITE_TAC[GSYM COMPLEX_POW_MUL] THEN
    REWRITE_TAC[COMPLEX_RING `ii * ii * --Cx(&1) = Cx(&1)`;
                COMPLEX_POW_ONE];
    FIRST_ASSUM ACCEPT_TAC;
    GEN_TAC THEN REWRITE_TAC[modular_lfunction_level] THEN
    USE_THEN "X" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(s = Cx(&0)) /\ ~(cgamma s = Cx(&0))` ASSUME_TAC THENL
     [REWRITE_TAC[CGAMMA_EQ_0; COMPLEX_RING
       `s + n = Cx(&0) <=> s = --n`] THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[COMPLEX_NEG_0];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[CGAMMA_RECURRENCE; CONJUNCT1 th]) THEN
    SUBGOAL_THEN `~((Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s = Cx(&0))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[CPOW_EQ_0; COMPLEX_ENTIRE; complex_div;
                      COMPLEX_INV_EQ_0; CX_INJ; PI_NZ; SQRT_EQ_0;
                      REAL_OF_NUM_EQ; ARITH_EQ];
      ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[complex_div] THEN
    MAP_EVERY SPEC_TAC
     [(`inv(Cx(&k) - s)`,`d:complex`);
      (`(Cx(&2) * Cx pi * inv(Cx(sqrt(&n)))) cpow s`,`p:complex`);
      (`cgamma s`,`g:complex`);
      (`(X:(complex->complex)->complex->complex) f s`,`x:complex`)] THEN
    CONV_TAC COMPLEX_FIELD]);;

let MODULAR_LFUNCTION_LEVEL_COMPLETED = prove
 (`!n k. ~(n = 0)
         ==> ?X. !f. f IN modular_forms (&k) (congruence_subgroup_1 n)
                     ==> X f holomorphic_on (:complex) /\
                         (!a b. bounded
                                 (IMAGE (X f) {s | a <= Re s /\ Re s <= b})) /\
                         (!s. X f (Cx(&k) - s) =
                              ii pow k * X (fricke_involution n (&k) f) s) /\
                         (!s. (qcoefficient (&1) f 0 = Cx(&0) \/
                               &0 < Re s) /\
                              (qcoefficient (&1)
                                 (fricke_involution n (&k) f) 0 = Cx(&0) \/
                               &k < Re s)
                              ==> ((\t. Cx(drop t) cpow (s - Cx(&1)) *
                                        (f(ii * Cx(drop t / sqrt(&n))) -
                                         qcoefficient (&1) f 0))
                                   has_integral
                                   X f s - qcoefficient (&1) f 0 / s -
                                   ii pow k *
                                   qcoefficient (&1)
                                     (fricke_involution n (&k) f) 0 /
                                   (Cx(&k) - s))
                                  {t | &0 <= drop t}) /\
                         (!s. modular_lfunction_level n k f s =
                              (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s *
                              (X f s * inv(cgamma s) -
                               qcoefficient (&1) f 0 *
                               inv(cgamma(s + Cx(&1))) -
                               ii pow k *
                               qcoefficient (&1)
                                 (fricke_involution n (&k) f) 0 *
                               inv(cgamma s) / (Cx(&k) - s))) /\
                         (!s. (!m. ~(s = --Cx(&m)))
                              ==> cgamma s * modular_lfunction_level n k f s /
                                  (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s =
                                  X f s - qcoefficient (&1) f 0 / s -
                                  ii pow k *
                                  qcoefficient (&1)
                                    (fricke_involution n (&k) f) 0 /
                                  (Cx(&k) - s))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `X = \g s. integral {t | &1 <= drop t}
                (\t. Cx(drop t) cpow (s - Cx(&1)) *
                     ((g:complex->complex)(ii * Cx(drop t / sqrt(&n))) -
                      qcoefficient (&1) g 0)) +
              ii pow k *
              integral {t | &1 <= drop t}
                (\t. Cx(drop t) cpow (Cx(&k) - s - Cx(&1)) *
                     (fricke_involution n (&k) g
                        (ii * Cx(drop t / sqrt(&n))) -
                      qcoefficient (&1) (fricke_involution n (&k) g) 0))` THEN
  EXISTS_TAC `X:(complex->complex)->complex->complex` THEN
  X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULAR_LFUNCTION_LEVEL_COMPLETED_EXPLICIT THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "X" THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Dirichlet series.                                                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LFUNCTION_LEVEL_SUMS_ABSCONV = prove
 (`!n k f s.
        ~(n = 0) /\ f IN modular_forms (&k) (congruence_subgroup_1 n) /\
        (qcoefficient (&1) (fricke_involution n (&k) f) 0 = Cx(&0) /\
         &0 < Re s \/
         &k < Re s) /\
        real_summable (from 1)
          (\m. norm(qcoefficient (&1) f m / Cx(&m) cpow s))
        ==> ((\m. qcoefficient (&1) f m / Cx(&m) cpow s) sums
             modular_lfunction_level n k f s) (from 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `&0 < Re s /\
    (qcoefficient (&1) (fricke_involution n (&k) f) 0 = Cx(&0) \/
     &k < Re s)`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `k:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `k:num`] MODULAR_LFUNCTION_LEVEL_COMPLETED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:(complex->complex)->complex->complex`
    (MP_TAC o SPEC `f:complex->complex`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> LABEL_TAC "M" (el 3 (CONJUNCTS th)) THEN
                       LABEL_TAC "L" (el 5 (CONJUNCTS th))) THEN
  ABBREV_TAC `a = qcoefficient (&1) (f:complex->complex)` THEN
  ABBREV_TAC `b0 = qcoefficient (&1) (fricke_involution n (&k) f) 0` THEN
  ABBREV_TAC `p = (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s` THEN
  SUBGOAL_THEN
   `!m. 1 <= m
        ==> Cx(&2 * pi * &m / sqrt(&n)) cpow s = p * Cx(&m) cpow s /\
            (&2 * pi * &m / sqrt(&n)) rpow Re s =
            norm(p:complex) * &m rpow Re s /\
            norm(Cx(&m) cpow s) = &m rpow Re s`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < &m /\ &0 < &2 * pi / sqrt(&n)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1; REAL_LT_MUL; REAL_LT_DIV; PI_POS;
                   ARITH];
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 * pi * &m / sqrt(&n) = (&2 * pi / sqrt(&n)) * &m`
    SUBST1_TAC THENL [REWRITE_TAC[real_div; REAL_MUL_AC]; ALL_TAC] THEN
    EXPAND_TAC "p" THEN REWRITE_TAC[GSYM CX_MUL; GSYM CX_DIV] THEN
    ASM_SIMP_TAC[NORM_CPOW; REAL_CX; RE_CX; COMPLEX_NORM_CX; RPOW_MUL;
                 REAL_ARITH `&0 < x ==> abs x = x`] THEN
    REWRITE_TAC[CX_MUL] THEN MATCH_MP_TAC CPOW_MUL_REAL THEN
    ASM_SIMP_TAC[GSYM CX_MUL; REAL_CX; RE_CX; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = Cx(&0)) /\ ~(cgamma s = Cx(&0))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN
    ASM_SIMP_TAC[CPOW_EQ_0; COMPLEX_ENTIRE; complex_div; COMPLEX_INV_EQ_0;
                 CX_INJ; PI_NZ; REAL_LT_IMP_NZ; CGAMMA_EQ_0] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (MP_TAC o AP_TERM `Re`)) THEN
    REWRITE_TAC[RE_ADD; RE_CX] THEN MP_TAC(SPEC `m:num` REAL_POS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cgamma s *
    infsum (from 1) (\m. a m / Cx(&2 * pi * &m / sqrt(&n)) cpow s) =
    X (f:complex->complex) s - a 0 / s - ii pow k * b0 / (Cx(&k) - s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`\t. Cx(drop t) cpow (s - Cx(&1)) *
           ((f:complex->complex)(ii * Cx(drop t / sqrt(&n))) - a 0)`;
      `{t:real^1 | &0 <= drop t}`] HAS_INTEGRAL_UNIQUE) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`a:num->complex`; `\m. &2 * pi * &m / sqrt(&n)`; `from 1`;
      `s:complex`] HAS_INTEGRAL_MELLIN_EXP_SERIES) THEN
    ASM_REWRITE_TAC[IN_FROM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
        REWRITE_TAC[PI_POS; REAL_OF_NUM_LT; ARITH] THEN
        MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_SUMMABLE_EQ THEN
      EXISTS_TAC
       `\m. inv(norm(p:complex)) *
            norm((a:num->complex) m / Cx(&m) cpow s)` THEN
      ASM_SIMP_TAC[REAL_SUMMABLE_LMUL; IN_FROM; COMPLEX_NORM_DIV] THEN
      REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_EQ) THEN
    X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_CASES_TAC `drop t = &0` THENL
     [ASM_REWRITE_TAC[CPOW_0; COMPLEX_MUL_LZERO]; ALL_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
    MP_TAC(ISPECL
     [`&k:int`; `congruence_subgroup_1 n`; `f:complex->complex`;
      `drop t / sqrt(&n)`] MODULAR_FORMS_II_CX_SERIES) THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ABS_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[real_div; REAL_MUL_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `summable (from 1) (\m. (a:num->complex) m / Cx(&m) cpow s)`
  MP_TAC THENL
   [MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN
    UNDISCH_TAC
     `real_summable (from 1)
        (\m. norm((a:num->complex) m / Cx(&m) cpow s))` THEN
    REWRITE_TAC[REAL_SUMMABLE; o_DEF];
    REWRITE_TAC[GSYM SUMS_INFSUM]] THEN
  ABBREV_TAC
   `l = infsum (from 1) (\m. (a:num->complex) m / Cx(&m) cpow s)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `infsum (from 1) (\m. a m / Cx(&2 * pi * &m / sqrt(&n)) cpow s) =
    inv p * l`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC INFSUM_UNIQUE THEN
    FIRST_ASSUM(MP_TAC o SPEC `inv(p:complex)` o
      MATCH_MP SERIES_COMPLEX_LMUL) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    ASM_SIMP_TAC[IN_FROM; complex_div; COMPLEX_INV_MUL] THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_lfunction_level n k f s = l`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  REMOVE_THEN "L" (MP_TAC o SPEC `s:complex`) THEN ANTS_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_NEG; RE_CX] THEN MP_TAC(SPEC `m:num` REAL_POS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_THEN
   `cgamma s * inv p * l =
    X (f:complex->complex) s - a 0 / s - ii pow k * b0 / (Cx(&k) - s)`
   (SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`~(p = Cx(&0))`; `~(cgamma s = Cx(&0))`] THEN
  CONV_TAC COMPLEX_FIELD);;

let MODULAR_LFUNCTION_LEVEL_SUMS = prove
 (`!n k f s.
        ~(n = 0) /\ f IN modular_forms (&k) (congruence_subgroup_1 n) /\
        &k + &1 < Re s
        ==> ((\m. qcoefficient (&1) f m / Cx(&m) cpow s) sums
             modular_lfunction_level n k f s) (from 1)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_LFUNCTION_LEVEL_SUMS_ABSCONV THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISJ2_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC MODULAR_FORMS_LSERIES_ABSCONV_GEN THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `congruence_subgroup_1 n`] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
                 SL2_T_IN_CONGRUENCE_SUBGROUP_1]]);;

let MODULAR_LFUNCTION_LEVEL_SUMS_CUSP_FORMS = prove
 (`!n k f s.
        ~(n = 0) /\ f IN cusp_forms (&k) (congruence_subgroup_1 n) /\
        &k / &2 + &1 < Re s
        ==> ((\m. qcoefficient (&1) f m / Cx(&m) cpow s) sums
             modular_lfunction_level n k f s) (from 1)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_LFUNCTION_LEVEL_SUMS_ABSCONV THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN CONJ_TAC THENL
   [DISJ1_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_QCOEFFICIENT_0 THEN
      MAP_EVERY EXISTS_TAC [`&k:int`; `congruence_subgroup_1 n`] THEN
      ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1;
                   FRICKE_INVOLUTION_CUSP_FORMS_1];
      MP_TAC(SPEC `k:num` REAL_POS) THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC CUSP_FORMS_LSERIES_ABSCONV_GEN THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `congruence_subgroup_1 n`] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
                 SL2_T_IN_CONGRUENCE_SUBGROUP_1]]);;

(* ------------------------------------------------------------------------- *)
(* Analytic continuation: the L-function is holomorphic away from k, where   *)
(* it has at most a simple pole; its values at 0, -1, -2, ...                *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_MINUS_POLE = prove
 (`!n k f.
        ~(n = 0) /\ f IN modular_forms (&k) (congruence_subgroup_1 n)
        ==> (\s. modular_lfunction_level n k f s -
                 ii pow k *
                 qcoefficient (&1) (fricke_involution n (&k) f) 0 *
                 (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s * inv(cgamma s) *
                 inv(s - Cx(&k)))
            holomorphic_on (:complex)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:num`] MODULAR_LFUNCTION_LEVEL_COMPLETED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:(complex->complex)->complex->complex`
    (MP_TAC o SPEC `f:complex->complex`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
                       ASSUME_TAC(el 4 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(\s. modular_lfunction_level n k f s -
         ii pow k *
         qcoefficient (&1) (fricke_involution n (&k) f) 0 *
         (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s * inv(cgamma s) *
         inv(s - Cx(&k))) =
    (\s. (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s *
         (X f s * inv(cgamma s) -
          qcoefficient (&1) f 0 * inv(cgamma(s + Cx(&1)))))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:complex` THEN
    SUBGOAL_THEN `inv(Cx(&k) - s) = --inv(s - Cx(&k))`
     (fun th -> REWRITE_TAC[complex_div; th]) THENL
     [REWRITE_TAC[GSYM COMPLEX_INV_NEG; COMPLEX_NEG_SUB];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`Cx(&2) * Cx pi / Cx(sqrt(&n))`; `\s:complex. s`; `(:complex)`]
     HOLOMORPHIC_ON_CPOW_RIGHT) THEN
    REWRITE_TAC[HOLOMORPHIC_ON_ID];
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THENL
   [REWRITE_TAC[REWRITE_RULE[o_DEF] HOLOMORPHIC_ON_RECIP_CGAMMA];
    MP_TAC(ISPECL
     [`\s. s + Cx(&1)`; `inv o cgamma`; `(:complex)`; `(:complex)`]
     HOLOMORPHIC_ON_COMPOSE_GEN) THEN
    REWRITE_TAC[HOLOMORPHIC_ON_RECIP_CGAMMA; IN_UNIV; o_DEF] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST]]);;

let HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL = prove
 (`!n k f t.
        ~(n = 0) /\ f IN modular_forms (&k) (congruence_subgroup_1 n) /\
        ~(Cx(&k) IN t)
        ==> modular_lfunction_level n k f holomorphic_on t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_lfunction_level n k f =
    \s. (modular_lfunction_level n k f s -
         ii pow k *
         qcoefficient (&1) (fricke_involution n (&k) f) 0 *
         (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s * inv(cgamma s) *
         inv(s - Cx(&k))) +
        ii pow k *
        qcoefficient (&1) (fricke_involution n (&k) f) 0 *
        (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s * inv(cgamma s) *
        inv(s - Cx(&k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_RING `(a - b) + b:complex = a`];
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_MINUS_POLE;
                 SUBSET_UNIV];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC) THEN
  REWRITE_TAC[HOLOMORPHIC_ON_CONST] THENL
   [MP_TAC(ISPECL
     [`Cx(&2) * Cx pi / Cx(sqrt(&n))`; `\s:complex. s`; `t:complex->bool`]
     HOLOMORPHIC_ON_CPOW_RIGHT) THEN
    REWRITE_TAC[HOLOMORPHIC_ON_ID];
    REWRITE_TAC[REWRITE_RULE[o_DEF] HOLOMORPHIC_ON_RECIP_CGAMMA];
    MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST] THEN
    REWRITE_TAC[COMPLEX_SUB_0] THEN ASM_MESON_TAC[]]);;

let HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_CUSP_FORMS = prove
 (`!n k f t.
        ~(n = 0) /\ f IN cusp_forms (&k) (congruence_subgroup_1 n)
        ==> modular_lfunction_level n k f holomorphic_on t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
  EXISTS_TAC `(:complex)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  MP_TAC(SPECL [`n:num`; `k:num`; `f:complex->complex`]
    HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_MINUS_POLE) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (fricke_involution n (&k) f) 0 = Cx(&0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_QCOEFFICIENT_0 THEN
    MAP_EVERY EXISTS_TAC [`&k:int`; `congruence_subgroup_1 n`] THEN
    ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1;
                 FRICKE_INVOLUTION_CUSP_FORMS_1];
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO;
                ETA_AX]]);;

let MODULAR_LFUNCTION_LEVEL_POLE = prove
 (`!n k f.
        ~(n = 0) /\ f IN modular_forms (&k) (congruence_subgroup_1 n)
        ==> ((\s. (s - Cx(&k)) * modular_lfunction_level n k f s) -->
             (Cx(&2) * Cx pi * ii / Cx(sqrt(&n))) pow k *
             qcoefficient (&1) (fricke_involution n (&k) f) 0 /
             cgamma(Cx(&k))) (at(Cx(&k)))`,
  let lemma = prove
   (`!g z. g holomorphic_on (:complex) ==> (g --> g z) (at z)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON) THEN
    SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV;
             CONTINUOUS_AT]) in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIM_TRANSFORM_AT THEN
  EXISTS_TAC
   `\s. (s - Cx(&k)) *
        (modular_lfunction_level n k f s -
         ii pow k *
         qcoefficient (&1) (fricke_involution n (&k) f) 0 *
         (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s * inv(cgamma s) *
         inv(s - Cx(&k))) +
        ii pow k *
        qcoefficient (&1) (fricke_involution n (&k) f) 0 *
        (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s * inv(cgamma s)` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:complex` THEN REWRITE_TAC[GSYM DIST_NZ] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MAP_EVERY SPEC_TAC
     [(`inv(cgamma s)`,`g:complex`);
      (`(Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s`,`p:complex`);
      (`modular_lfunction_level n k f s`,`z:complex`);
      (`qcoefficient (&1) (fricke_involution n (&k) f) 0`,`a:complex`);
      (`ii pow k`,`e:complex`)] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx(&2) * Cx pi * ii / Cx(sqrt(&n))) pow k *
    qcoefficient (&1) (fricke_involution n (&k) f) 0 / cgamma(Cx(&k)) =
    (Cx(&k) - Cx(&k)) *
    (\s. modular_lfunction_level n k f s -
         ii pow k *
         qcoefficient (&1) (fricke_involution n (&k) f) 0 *
         (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s * inv(cgamma s) *
         inv(s - Cx(&k)))
    (Cx(&k)) +
    (\s. ii pow k *
         qcoefficient (&1) (fricke_involution n (&k) f) 0 *
         (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s * inv(cgamma s)) (Cx(&k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
    ASM_REWRITE_TAC[CPOW_N; COMPLEX_ENTIRE; CX_INJ; PI_NZ; REAL_OF_NUM_EQ;
                    ARITH_EQ; COMPLEX_POW_MUL; complex_div;
                    COMPLEX_INV_EQ_0; SQRT_EQ_0] THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST; LIM_AT_ID];
      MATCH_MP_TAC lemma THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_MINUS_POLE]];
    MATCH_MP_TAC lemma THEN
    REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST;
                REWRITE_RULE[o_DEF] HOLOMORPHIC_ON_RECIP_CGAMMA] THEN
    MP_TAC(ISPECL
     [`Cx(&2) * Cx pi / Cx(sqrt(&n))`; `\s:complex. s`; `(:complex)`]
     HOLOMORPHIC_ON_CPOW_RIGHT) THEN
    REWRITE_TAC[HOLOMORPHIC_ON_ID]]);;

let MODULAR_LFUNCTION_LEVEL_0 = prove
 (`!n k f. ~(n = 0)
           ==> modular_lfunction_level n k f (Cx(&0)) =
               --(qcoefficient (&1) f 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_lfunction_level] THEN
  SUBGOAL_THEN
   `cgamma(Cx(&0)) = Cx(&0) /\
    (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow Cx(&0) = Cx(&1)`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[CGAMMA_EQ_0] THEN EXISTS_TAC `0` THEN
      REWRITE_TAC[COMPLEX_ADD_LID];
      ASM_REWRITE_TAC[CPOW_N; COMPLEX_ENTIRE; complex_div; COMPLEX_INV_EQ_0;
                      CX_INJ; PI_NZ; SQRT_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ;
                      complex_pow]];
    REWRITE_TAC[COMPLEX_ADD_LID; CGAMMA_1; COMPLEX_INV_0; COMPLEX_INV_1;
                complex_div; COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO;
                COMPLEX_SUB_RZERO; COMPLEX_MUL_LID; COMPLEX_MUL_RID;
                COMPLEX_SUB_LZERO]]);;

let MODULAR_LFUNCTION_LEVEL_NEG_NUM = prove
 (`!n k f m. 1 <= m ==> modular_lfunction_level n k f (--Cx(&m)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[modular_lfunction_level; CGAMMA_POLES] THEN
  SUBGOAL_THEN `cgamma(--Cx(&m) + Cx(&1)) = Cx(&0)` SUBST1_TAC THENL
   [REWRITE_TAC[CGAMMA_EQ_0] THEN EXISTS_TAC `m - 1` THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; CX_SUB] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[COMPLEX_INV_0; complex_div; COMPLEX_MUL_RZERO;
                COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The functional equation: Lambda(f, k - s) = i^k Lambda(W_n f, s) for the  *)
(* completed function Lambda(f, s) = Gamma(s) (sqrt(n) / (2 pi))^s L(f, s).  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION = prove
 (`!n k f s.
        ~(n = 0) /\ f IN modular_forms (&k) (congruence_subgroup_1 n) /\
        (!m. ~(s = --Cx(&m))) /\ (!m. ~(s = Cx(&(k + m))))
        ==> cgamma(Cx(&k) - s) *
            modular_lfunction_level n k f (Cx(&k) - s) /
            (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow (Cx(&k) - s) =
            ii pow k *
            cgamma s *
            modular_lfunction_level n k (fricke_involution n (&k) f) s /
            (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `fricke_involution n (&k) f IN modular_forms (&k) (congruence_subgroup_1 n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FRICKE_INVOLUTION_MODULAR_FORMS_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `k:num`] MODULAR_LFUNCTION_LEVEL_COMPLETED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:(complex->complex)->complex->complex`
   (fun th -> MP_TAC(SPEC `fricke_involution n (&k) f` th) THEN
              MP_TAC(SPEC `f:complex->complex` th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN
    MP_TAC(SPEC `Cx(&k) - s` (el 5 (CONJUNCTS th)))) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `m:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check
     (fun th -> free_in `(+):num->num->num` (concl th))) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD] THEN CONV_TAC COMPLEX_RING;
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:complex` o el 5 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`n:num`; `&k:int`; `congruence_subgroup_1 n`; `f:complex->complex`; `0`]
   QCOEFFICIENT_FRICKE_INVOLUTION_SQUARE) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; COMPLEX_ZPOW_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_RING `Cx(&k) - (Cx(&k) - s) = s`; complex_div] THEN
  SUBGOAL_THEN `ii pow k * ii pow k * (--Cx(&1)) pow k = Cx(&1)` MP_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_MUL] THEN
    REWRITE_TAC[COMPLEX_RING `ii * ii * --Cx(&1) = Cx(&1)`;
                COMPLEX_POW_ONE];
    ALL_TAC] THEN
  MAP_EVERY SPEC_TAC
   [(`(--Cx(&1)) pow k`,`m:complex`); (`ii pow k`,`e:complex`)] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The functional equation without gamma factors in the numerators:          *)
(* L(f, k - s) / (c^(k-s) Gamma(s)) = i^k L(W_n f, s) / (c^s Gamma(k - s))   *)
(* with c = 2 pi / sqrt(n), for all s other than 0 and k, and for every s    *)
(* if f is a cusp form.                                                      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION_ALT = prove
 (`!n k f s.
        ~(n = 0) /\ f IN modular_forms (&k) (congruence_subgroup_1 n) /\
        ~(s = Cx(&0)) /\ ~(s = Cx(&k))
        ==> inv(cgamma s) *
            modular_lfunction_level n k f (Cx(&k) - s) /
            (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow (Cx(&k) - s) =
            ii pow k *
            inv(cgamma(Cx(&k) - s)) *
            modular_lfunction_level n k (fricke_involution n (&k) f) s /
            (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `fricke_involution n (&k) f IN modular_forms (&k) (congruence_subgroup_1 n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FRICKE_INVOLUTION_MODULAR_FORMS_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `k:num`] MODULAR_LFUNCTION_LEVEL_COMPLETED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:(complex->complex)->complex->complex`
   (fun th -> MP_TAC(SPEC `fricke_involution n (&k) f` th) THEN
              MP_TAC(SPEC `f:complex->complex` th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN
    SUBST1_TAC(SPEC `Cx(&k) - s` (el 4 (CONJUNCTS th)))) THEN
  DISCH_THEN(SUBST1_TAC o SPEC `s:complex` o el 4 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`n:num`; `&k:int`; `congruence_subgroup_1 n`; `f:complex->complex`; `0`]
   QCOEFFICIENT_FRICKE_INVOLUTION_SQUARE) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; COMPLEX_ZPOW_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(Cx(&k) - s = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_SUB_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[CGAMMA_RECURRENCE; COMPLEX_INV_MUL; complex_div;
                  COMPLEX_RING `Cx(&k) - (Cx(&k) - s) = s`] THEN
  SUBGOAL_THEN
   `!w. ~((Cx(&2) * Cx pi * inv(Cx(sqrt(&n)))) cpow w = Cx(&0))`
   (fun th -> MP_TAC(SPEC `s:complex` th) THEN
              MP_TAC(SPEC `Cx(&k) - s` th))
  THENL
   [ASM_REWRITE_TAC[CPOW_EQ_0; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0; CX_INJ;
                    PI_NZ; SQRT_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `ii pow k * ii pow k * (--Cx(&1)) pow k = Cx(&1)` MP_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_MUL] THEN
    REWRITE_TAC[COMPLEX_RING `ii * ii * --Cx(&1) = Cx(&1)`;
                COMPLEX_POW_ONE];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`~(s = Cx(&0))`; `~(Cx(&k) - s = Cx(&0))`] THEN
  MAP_EVERY SPEC_TAC
   [(`(--Cx(&1)) pow k`,`m:complex`); (`ii pow k`,`e:complex`);
    (`(Cx(&2) * Cx pi * inv(Cx(sqrt(&n)))) cpow (Cx(&k) - s)`,`p:complex`);
    (`(Cx(&2) * Cx pi * inv(Cx(sqrt(&n)))) cpow s`,`q:complex`);
    (`inv(cgamma(Cx(&k) - s))`,`g:complex`);
    (`inv(cgamma s)`,`h:complex`);
    (`Cx(&k) - s`,`d:complex`)] THEN
  CONV_TAC COMPLEX_FIELD);;

let MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION_CUSP_FORMS = prove
 (`!n k f s.
        ~(n = 0) /\ f IN cusp_forms (&k) (congruence_subgroup_1 n)
        ==> inv(cgamma s) *
            modular_lfunction_level n k f (Cx(&k) - s) /
            (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow (Cx(&k) - s) =
            ii pow k *
            inv(cgamma(Cx(&k) - s)) *
            modular_lfunction_level n k (fricke_involution n (&k) f) s /
            (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  SUBGOAL_THEN
   `fricke_involution n (&k) f IN cusp_forms (&k) (congruence_subgroup_1 n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FRICKE_INVOLUTION_CUSP_FORMS_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  MP_TAC(SPECL [`n:num`; `k:num`] MODULAR_LFUNCTION_LEVEL_COMPLETED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:(complex->complex)->complex->complex`
   (fun th -> MP_TAC(SPEC `fricke_involution n (&k) f` th) THEN
              MP_TAC(SPEC `f:complex->complex` th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN
    SUBST1_TAC(SPEC `Cx(&k) - s` (el 4 (CONJUNCTS th)))) THEN
  DISCH_THEN(SUBST1_TAC o SPEC `s:complex` o el 4 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`n:num`; `&k:int`; `congruence_subgroup_1 n`; `f:complex->complex`; `0`]
   QCOEFFICIENT_FRICKE_INVOLUTION_SQUARE) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&1) f 0 = Cx(&0) /\
    qcoefficient (&1) (fricke_involution n (&k) f) 0 = Cx(&0)`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC CUSP_FORMS_QCOEFFICIENT_0 THEN
    MAP_EVERY EXISTS_TAC [`&k:int`; `congruence_subgroup_1 n`] THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                  COMPLEX_SUB_RZERO] THEN
  SUBGOAL_THEN
   `!w. ~((Cx(&2) * Cx pi * inv(Cx(sqrt(&n)))) cpow w = Cx(&0))`
   (fun th -> MP_TAC(SPEC `s:complex` th) THEN
              MP_TAC(SPEC `Cx(&k) - s` th))
  THENL
   [ASM_REWRITE_TAC[CPOW_EQ_0; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0; CX_INJ;
                    PI_NZ; SQRT_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MAP_EVERY SPEC_TAC
   [(`ii pow k`,`e:complex`);
    (`(Cx(&2) * Cx pi * inv(Cx(sqrt(&n)))) cpow (Cx(&k) - s)`,`p:complex`);
    (`(Cx(&2) * Cx pi * inv(Cx(sqrt(&n)))) cpow s`,`q:complex`);
    (`inv(cgamma(Cx(&k) - s))`,`g:complex`);
    (`inv(cgamma s)`,`h:complex`)] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The L-function depends only on the values of f on the upper half-plane,   *)
(* and for a form of level one and n = 1 it is the L-function of             *)
(* Modular/lfunction.ml.                                                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LFUNCTION_LEVEL_EQ = prove
 (`!n k f f' s.
        ~(n = 0) /\ (!z. z IN upper_halfplane ==> f' z = f z)
        ==> modular_lfunction_level n k f' s =
            modular_lfunction_level n k f s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_lfunction_level] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> fricke_involution n (&k) f' z = fricke_involution n (&k) f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FRICKE_INVOLUTION_EQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (f':complex->complex) = qcoefficient (&1) f /\
    qcoefficient (&1) (fricke_involution n (&k) f') =
    qcoefficient (&1) (fricke_involution n (&k) f)`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &1 <= drop t ==> ii * Cx(drop t / sqrt(&n)) IN upper_halfplane`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_SIMP_TAC[SQRT_POS_LT; REAL_OF_NUM_LT; LT_NZ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w a b.
        integral {t | &1 <= drop t}
          (\t. Cx(drop t) cpow w *
               ((f':complex->complex)(ii * Cx(drop t / sqrt(&n))) - a)) =
        integral {t | &1 <= drop t}
          (\t. Cx(drop t) cpow w *
               (f(ii * Cx(drop t / sqrt(&n))) - a)) /\
        integral {t | &1 <= drop t}
          (\t. Cx(drop t) cpow w *
               (fricke_involution n (&k) f' (ii * Cx(drop t / sqrt(&n))) -
                b)) =
        integral {t | &1 <= drop t}
          (\t. Cx(drop t) cpow w *
               (fricke_involution n (&k) f (ii * Cx(drop t / sqrt(&n))) -
                b))`
   (fun th -> REWRITE_TAC[th]) THEN
  REPEAT GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRAL_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[]);;

let MODULAR_LFUNCTION_LEVEL_1 = prove
 (`!k f s.
        f IN modular_forms (&k) (group_carrier modular_group)
        ==> modular_lfunction_level 1 k f s = modular_lfunction k f s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[modular_lfunction_level; modular_lfunction; SQRT_1;
              REAL_DIV_1; COMPLEX_DIV_1] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (fricke_involution 1 (&k) f) = qcoefficient (&1) f`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[FRICKE_INVOLUTION_1_LEVEL_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. integral {t | &1 <= drop t}
          (\t. Cx(drop t) cpow w *
               (fricke_involution 1 (&k) f (ii * Cx(drop t)) -
                qcoefficient (&1) f 0)) =
        integral {t | &1 <= drop t}
          (\t. Cx(drop t) cpow w *
               (f(ii * Cx(drop t)) - qcoefficient (&1) f 0))`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC FRICKE_INVOLUTION_1_LEVEL_ONE THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Linearity in f.                                                           *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LFUNCTION_LEVEL_CMUL = prove
 (`!n k c f s.
        ~(n = 0) /\ f IN modular_forms (&k) (congruence_subgroup_1 n)
        ==> modular_lfunction_level n k (\z. c * f z) s =
            c * modular_lfunction_level n k f s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[modular_lfunction_level; FRICKE_INVOLUTION_CMUL] THEN
  SUBGOAL_THEN
   `fricke_involution n (&k) f IN modular_forms (&k) (congruence_subgroup_1 n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FRICKE_INVOLUTION_MODULAR_FORMS_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `h = fricke_involution n (&k) f` THEN
  SUBGOAL_THEN
   `!g. g IN modular_forms (&k) (congruence_subgroup_1 n)
        ==> qcoefficient (&1) (\z. c * g z) 0 = c * qcoefficient (&1) g 0 /\
            !w. (\t. Cx(drop t) cpow w *
                     (g(ii * Cx(drop t / sqrt(&n))) - qcoefficient (&1) g 0))
                integrable_on {t | &1 <= drop t}`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_CMUL;
      GEN_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MODULAR_FORMS_MELLIN_TAIL] THEN
    MAP_EVERY EXISTS_TAC [`&k:int`; `congruence_subgroup_1 n`] THEN
    ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; SQRT_POS_LT;
                 REAL_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[COMPLEX_RING
   `p * (c * x - c * y) = c * p * (x - y):complex`] THEN
  ASM_SIMP_TAC[INTEGRAL_COMPLEX_LMUL] THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

let MODULAR_LFUNCTION_LEVEL_ADD = prove
 (`!n k f1 f2 s.
        ~(n = 0) /\ f1 IN modular_forms (&k) (congruence_subgroup_1 n) /\
        f2 IN modular_forms (&k) (congruence_subgroup_1 n)
        ==> modular_lfunction_level n k (\z. f1 z + f2 z) s =
            modular_lfunction_level n k f1 s +
            modular_lfunction_level n k f2 s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[modular_lfunction_level; FRICKE_INVOLUTION_ADD] THEN
  SUBGOAL_THEN
   `fricke_involution n (&k) f1 IN
    modular_forms (&k) (congruence_subgroup_1 n) /\
    fricke_involution n (&k) f2 IN
    modular_forms (&k) (congruence_subgroup_1 n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FRICKE_INVOLUTION_MODULAR_FORMS_1]; ALL_TAC] THEN
  ABBREV_TAC `h1 = fricke_involution n (&k) f1` THEN
  ABBREV_TAC `h2 = fricke_involution n (&k) f2` THEN
  SUBGOAL_THEN
   `(!g1 g2.
        g1 IN modular_forms (&k) (congruence_subgroup_1 n) /\
        g2 IN modular_forms (&k) (congruence_subgroup_1 n)
        ==> qcoefficient (&1) (\z. g1 z + g2 z) 0 =
            qcoefficient (&1) g1 0 + qcoefficient (&1) g2 0) /\
    (!g w. g IN modular_forms (&k) (congruence_subgroup_1 n)
           ==> (\t. Cx(drop t) cpow w *
                    (g(ii * Cx(drop t / sqrt(&n))) - qcoefficient (&1) g 0))
               integrable_on {t | &1 <= drop t})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_ADD;
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MODULAR_FORMS_MELLIN_TAIL] THEN
    MAP_EVERY EXISTS_TAC [`&k:int`; `congruence_subgroup_1 n`] THEN
    ASM_SIMP_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; SQRT_POS_LT;
                 REAL_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[COMPLEX_RING
   `p * ((x1 + x2) - (a1 + a2)) =
    p * (x1 - a1) + p * (x2 - a2):complex`] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD] THEN
  REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the continuation: a holomorphic function on the plane       *)
(* without k that is the sum of the Dirichlet series for Re s > k + 1 is     *)
(* the L-function away from k; for a cusp form, an entire function with      *)
(* this property is the L-function.                                          *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LFUNCTION_LEVEL_UNIQUE = prove
 (`!n k f l.
        ~(n = 0) /\ f IN modular_forms (&k) (congruence_subgroup_1 n) /\
        l holomorphic_on ((:complex) DELETE Cx(&k)) /\
        (!s. &k + &1 < Re s
             ==> ((\m. qcoefficient (&1) f m / Cx(&m) cpow s) sums l s)
                 (from 1))
        ==> !s. ~(s = Cx(&k)) ==> l s = modular_lfunction_level n k f s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\s. (l:complex->complex) s - modular_lfunction_level n k f s`;
    `(:complex) DELETE Cx(&k)`; `{s | Re s > &k + &1}`; `Cx(&k + &2)`]
   ANALYTIC_CONTINUATION) THEN
  REWRITE_TAC[IN_DELETE; IN_UNIV; COMPLEX_SUB_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[OPEN_DELETE; OPEN_UNIV];
    MATCH_MP_TAC CONNECTED_OPEN_DELETE THEN
    REWRITE_TAC[DIMINDEX_2; LE_REFL; OPEN_UNIV; CONNECTED_UNIV];
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL THEN
    ASM_REWRITE_TAC[IN_DELETE];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DELETE; IN_UNIV; real_gt] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[RE_CX] THEN REAL_ARITH_TAC;
    REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC INTERIOR_LIMIT_POINT THEN
    SIMP_TAC[INTERIOR_OPEN; OPEN_HALFSPACE_RE_GT] THEN
    REWRITE_TAC[IN_ELIM_THM; RE_CX] THEN REAL_ARITH_TAC;
    REWRITE_TAC[IN_ELIM_THM; real_gt] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\m. qcoefficient (&1) f m / Cx(&m) cpow w`; `from 1`] THEN
    ASM_SIMP_TAC[MODULAR_LFUNCTION_LEVEL_SUMS]]);;

let MODULAR_LFUNCTION_LEVEL_UNIQUE_CUSP_FORMS = prove
 (`!n k f l.
        ~(n = 0) /\ f IN cusp_forms (&k) (congruence_subgroup_1 n) /\
        l holomorphic_on (:complex) /\
        (!s. &k + &1 < Re s
             ==> ((\m. qcoefficient (&1) f m / Cx(&m) cpow s) sums l s)
                 (from 1))
        ==> !s. l s = modular_lfunction_level n k f s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  MP_TAC(ISPECL
   [`\s. (l:complex->complex) s - modular_lfunction_level n k f s`;
    `(:complex)`; `{s | Re s > &k + &1}`; `Cx(&k + &2)`]
   ANALYTIC_CONTINUATION) THEN
  REWRITE_TAC[IN_UNIV; COMPLEX_SUB_0; OPEN_UNIV; CONNECTED_UNIV;
              SUBSET_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_CUSP_FORMS THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC INTERIOR_LIMIT_POINT THEN
    SIMP_TAC[INTERIOR_OPEN; OPEN_HALFSPACE_RE_GT] THEN
    REWRITE_TAC[IN_ELIM_THM; RE_CX] THEN REAL_ARITH_TAC;
    REWRITE_TAC[IN_ELIM_THM; real_gt] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\m. qcoefficient (&1) f m / Cx(&m) cpow w`; `from 1`] THEN
    ASM_SIMP_TAC[MODULAR_LFUNCTION_LEVEL_SUMS]]);;

(* ------------------------------------------------------------------------- *)
(* Hence the L-function does not depend on the level, away from k (and       *)
(* everywhere for cusp forms): two levels, the levels n and n d, and a form  *)
(* of level one at the level n.                                              *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LFUNCTION_LEVEL_INDEPENDENT = prove
 (`!m n k f s.
        ~(m = 0) /\ ~(n = 0) /\
        f IN modular_forms (&k) (congruence_subgroup_1 m) /\
        f IN modular_forms (&k) (congruence_subgroup_1 n) /\
        ~(s = Cx(&k))
        ==> modular_lfunction_level m k f s =
            modular_lfunction_level n k f s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`n:num`; `k:num`; `f:complex->complex`; `modular_lfunction_level m k f`]
   MODULAR_LFUNCTION_LEVEL_UNIQUE) THEN
  ASM_SIMP_TAC[MODULAR_LFUNCTION_LEVEL_SUMS] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL THEN
    ASM_REWRITE_TAC[IN_DELETE];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let MODULAR_LFUNCTION_LEVEL_INDEPENDENT_CUSP_FORMS = prove
 (`!m n k f s.
        ~(m = 0) /\ ~(n = 0) /\
        f IN cusp_forms (&k) (congruence_subgroup_1 m) /\
        f IN cusp_forms (&k) (congruence_subgroup_1 n)
        ==> modular_lfunction_level m k f s =
            modular_lfunction_level n k f s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`n:num`; `k:num`; `f:complex->complex`; `modular_lfunction_level m k f`]
   MODULAR_LFUNCTION_LEVEL_UNIQUE_CUSP_FORMS) THEN
  ASM_SIMP_TAC[MODULAR_LFUNCTION_LEVEL_SUMS; CUSP_FORMS_IMP_MODULAR_FORMS;
               HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_CUSP_FORMS]);;

let MODULAR_LFUNCTION_LEVEL_MUL = prove
 (`!n d k f s.
        ~(n = 0) /\ ~(d = 0) /\
        f IN modular_forms (&k) (congruence_subgroup_1 n) /\ ~(s = Cx(&k))
        ==> modular_lfunction_level (n * d) k f s =
            modular_lfunction_level n k f s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_LFUNCTION_LEVEL_INDEPENDENT THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  MP_TAC(SPECL [`&k:int`; `n * d:num`; `n:num`]
    MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
  REWRITE_TAC[SUBSET] THEN ANTS_TAC THENL
   [CONV_TAC NUMBER_RULE; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let MODULAR_LFUNCTION_LEVEL_MUL_CUSP_FORMS = prove
 (`!n d k f s.
        ~(n = 0) /\ ~(d = 0) /\
        f IN cusp_forms (&k) (congruence_subgroup_1 n)
        ==> modular_lfunction_level (n * d) k f s =
            modular_lfunction_level n k f s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_LFUNCTION_LEVEL_INDEPENDENT_CUSP_FORMS THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  MP_TAC(SPECL [`&k:int`; `n * d:num`; `n:num`]
    CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
  REWRITE_TAC[SUBSET] THEN ANTS_TAC THENL
   [CONV_TAC NUMBER_RULE; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let MODULAR_LFUNCTION_LEVEL_LEVEL_ONE = prove
 (`!n k f s.
        ~(n = 0) /\ f IN modular_forms (&k) (group_carrier modular_group) /\
        ~(s = Cx(&k))
        ==> modular_lfunction_level n k f s = modular_lfunction k f s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `f IN modular_forms (&k) (congruence_subgroup_1 1) /\
    f IN modular_forms (&k) (congruence_subgroup_1 n)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[MODULAR_FORMS_CONGRUENCE_SUBGROUPS_LEVEL_ONE];
      MP_TAC(SPECL [`&k:int`; `n:num`; `1`]
        MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
      REWRITE_TAC[DIVIDES_1; SUBSET] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `f:complex->complex`; `s:complex`]
    MODULAR_LFUNCTION_LEVEL_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MODULAR_LFUNCTION_LEVEL_INDEPENDENT THEN
  ASM_REWRITE_TAC[ARITH_EQ]);;

let MODULAR_LFUNCTION_LEVEL_LEVEL_ONE_CUSP_FORMS = prove
 (`!n k f s.
        ~(n = 0) /\ f IN cusp_forms (&k) (group_carrier modular_group)
        ==> modular_lfunction_level n k f s = modular_lfunction k f s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `f IN cusp_forms (&k) (congruence_subgroup_1 1) /\
    f IN cusp_forms (&k) (congruence_subgroup_1 n)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[CUSP_FORMS_CONGRUENCE_SUBGROUPS_LEVEL_ONE];
      MP_TAC(SPECL [`&k:int`; `n:num`; `1`]
        CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
      REWRITE_TAC[DIVIDES_1; SUBSET] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:num`; `f:complex->complex`; `s:complex`]
    MODULAR_LFUNCTION_LEVEL_1) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MODULAR_LFUNCTION_LEVEL_INDEPENDENT_CUSP_FORMS THEN
  ASM_REWRITE_TAC[ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The L-function of f(d z) is d^-s times that of f.                         *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LFUNCTION_LEVEL_DILATION = prove
 (`!n d k f s.
        ~(n = 0) /\ ~(d = 0) /\
        f IN modular_forms (&k) (congruence_subgroup_1 n) /\ ~(s = Cx(&k))
        ==> modular_lfunction_level (n * d) k (\z. f(Cx(&d) * z)) s =
            modular_lfunction_level n k f s / Cx(&d) cpow s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`n * d:num`; `k:num`; `\z. (f:complex->complex)(Cx(&d) * z)`;
    `\s. modular_lfunction_level n k f s / Cx(&d) cpow s`]
   MODULAR_LFUNCTION_LEVEL_UNIQUE) THEN
  ASM_SIMP_TAC[MULT_EQ_0; MODULAR_FORMS_CONGRUENCE_SUBGROUP_1_DILATION] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `s:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL THEN
      ASM_REWRITE_TAC[IN_DELETE];
      MP_TAC(ISPECL
       [`Cx(&d)`; `\s:complex. s`; `(:complex) DELETE Cx(&k)`]
       HOLOMORPHIC_ON_CPOW_RIGHT) THEN
      REWRITE_TAC[HOLOMORPHIC_ON_ID];
      ASM_REWRITE_TAC[CPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ]];
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`&k:int`; `congruence_subgroup_1 n`; `d:num`; `f:complex->complex`]
     QCOEFFICIENT_MODULAR_FORMS_DILATION) THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC DIRICHLET_SERIES_DILATION THEN
    ASM_SIMP_TAC[MODULAR_LFUNCTION_LEVEL_SUMS]]);;

let MODULAR_LFUNCTION_LEVEL_DILATION_CUSP_FORMS = prove
 (`!n d k f s.
        ~(n = 0) /\ ~(d = 0) /\
        f IN cusp_forms (&k) (congruence_subgroup_1 n)
        ==> modular_lfunction_level (n * d) k (\z. f(Cx(&d) * z)) s =
            modular_lfunction_level n k f s / Cx(&d) cpow s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  MP_TAC(ISPECL
   [`n * d:num`; `k:num`; `\z. (f:complex->complex)(Cx(&d) * z)`;
    `\s. modular_lfunction_level n k f s / Cx(&d) cpow s`]
   MODULAR_LFUNCTION_LEVEL_UNIQUE_CUSP_FORMS) THEN
  ASM_SIMP_TAC[MULT_EQ_0; CUSP_FORMS_CONGRUENCE_SUBGROUP_1_DILATION] THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_CUSP_FORMS THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`Cx(&d)`; `\s:complex. s`; `(:complex)`]
        HOLOMORPHIC_ON_CPOW_RIGHT) THEN
      REWRITE_TAC[HOLOMORPHIC_ON_ID];
      ASM_REWRITE_TAC[CPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ]];
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`&k:int`; `congruence_subgroup_1 n`; `d:num`; `f:complex->complex`]
     QCOEFFICIENT_MODULAR_FORMS_DILATION) THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC DIRICHLET_SERIES_DILATION THEN
    ASM_SIMP_TAC[MODULAR_LFUNCTION_LEVEL_SUMS]]);;

(* ------------------------------------------------------------------------- *)
(* The functional equation for an eigenfunction of the Fricke involution,    *)
(* and for forms with a Dirichlet character, where W_n f has the conjugate   *)
(* character.                                                                *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION_EIGEN = prove
 (`!n k f e s.
        ~(n = 0) /\ f IN modular_forms (&k) (congruence_subgroup_1 n) /\
        (!z. z IN upper_halfplane
             ==> fricke_involution n (&k) f z = e * f z) /\
        (!m. ~(s = --Cx(&m))) /\ (!m. ~(s = Cx(&(k + m))))
        ==> cgamma(Cx(&k) - s) *
            modular_lfunction_level n k f (Cx(&k) - s) /
            (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow (Cx(&k) - s) =
            ii pow k * e *
            cgamma s * modular_lfunction_level n k f s /
            (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `k:num`; `f:complex->complex`; `s:complex`]
    MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `modular_lfunction_level n k (fricke_involution n (&k) f) s =
    e * modular_lfunction_level n k f s`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `modular_lfunction_level n k (\z. e * (f:complex->complex) z) s` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_LFUNCTION_LEVEL_EQ THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULAR_LFUNCTION_LEVEL_CMUL THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[complex_div; COMPLEX_MUL_AC]]);;

let MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION_CHARACTER = prove
 (`!n k c f s.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN modular_forms_character (&k) n c /\
        (!m. ~(s = --Cx(&m))) /\ (!m. ~(s = Cx(&(k + m))))
        ==> fricke_involution n (&k) f IN
            modular_forms_character (&k) n (\m. cnj(c m)) /\
            cgamma(Cx(&k) - s) *
            modular_lfunction_level n k f (Cx(&k) - s) /
            (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow (Cx(&k) - s) =
            ii pow k *
            cgamma s *
            modular_lfunction_level n k (fricke_involution n (&k) f) s /
            (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC FRICKE_INVOLUTION_MODULAR_FORMS_CHARACTER THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION THEN
    ASM_MESON_TAC[MODULAR_FORMS_CHARACTER_IMP_MODULAR_FORMS]]);;

let MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION_CUSP_CHARACTER = prove
 (`!n k c f s.
        ~(n = 0) /\ dirichlet_character n c /\
        f IN cusp_forms_character (&k) n c /\
        (!m. ~(s = --Cx(&m))) /\ (!m. ~(s = Cx(&(k + m))))
        ==> fricke_involution n (&k) f IN
            cusp_forms_character (&k) n (\m. cnj(c m)) /\
            cgamma(Cx(&k) - s) *
            modular_lfunction_level n k f (Cx(&k) - s) /
            (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow (Cx(&k) - s) =
            ii pow k *
            cgamma s *
            modular_lfunction_level n k (fricke_involution n (&k) f) s /
            (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC FRICKE_INVOLUTION_CUSP_FORMS_CHARACTER THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION THEN
    ASM_MESON_TAC[CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS;
                  CUSP_FORMS_IMP_MODULAR_FORMS]]);;

(* ------------------------------------------------------------------------- *)
(* The converse of FRICKE_INVOLUTION_II_CX: for holomorphic f and g the      *)
(* relation f(i y / sqrt n) = c y^-k g(i / (sqrt(n) y)) on the imaginary     *)
(* axis means that f = c i^k W_n g.                                          *)
(* ------------------------------------------------------------------------- *)

let FRICKE_INVOLUTION_EQ_II_CX = prove
 (`!n k c f g.
        ~(n = 0) /\
        f holomorphic_on upper_halfplane /\
        g holomorphic_on upper_halfplane /\
        (!y. &0 < y
             ==> f(ii * Cx(y / sqrt(&n))) =
                 c * g(ii * Cx(inv(sqrt(&n) * y))) / Cx y pow k)
        ==> !z. z IN upper_halfplane
                ==> f z = (c * ii pow k) * fricke_involution n (&k) g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ANALYTIC_CONTINUATION_UPPER_HALFPLANE_II_CX THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_FRICKE_INVOLUTION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&n)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t * sqrt(&n)`) THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN
  MP_TAC(ISPECL [`n:num`; `k:num`; `g:complex->complex`; `t * sqrt(&n)`]
    FRICKE_INVOLUTION_II_CX) THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(t * sqrt(&n)) / sqrt(&n) = t` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < sqrt(&n)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(Cx(t * sqrt(&n)) pow k = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; REAL_LT_MUL];
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* If the constant term of W_n f vanishes then the L-function of f is        *)
(* entire, and if the constant term of f vanishes as well then the           *)
(* functional equation holds for every s (for cusp forms these are           *)
(* HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_CUSP_FORMS and                     *)
(* MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION_CUSP_FORMS).                  *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_NO_POLE = prove
 (`!n k f t.
        ~(n = 0) /\ f IN modular_forms (&k) (congruence_subgroup_1 n) /\
        qcoefficient (&1) (fricke_involution n (&k) f) 0 = Cx(&0)
        ==> modular_lfunction_level n k f holomorphic_on t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
  EXISTS_TAC `(:complex)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  MP_TAC(SPECL [`n:num`; `k:num`; `f:complex->complex`]
    HOLOMORPHIC_ON_MODULAR_LFUNCTION_LEVEL_MINUS_POLE) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO;
                  ETA_AX]);;

let MODULAR_LFUNCTION_LEVEL_FUNCTIONAL_EQUATION_NO_POLE = prove
 (`!n k f s.
        ~(n = 0) /\ f IN modular_forms (&k) (congruence_subgroup_1 n) /\
        qcoefficient (&1) f 0 = Cx(&0) /\
        qcoefficient (&1) (fricke_involution n (&k) f) 0 = Cx(&0)
        ==> inv(cgamma s) *
            modular_lfunction_level n k f (Cx(&k) - s) /
            (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow (Cx(&k) - s) =
            ii pow k *
            inv(cgamma(Cx(&k) - s)) *
            modular_lfunction_level n k (fricke_involution n (&k) f) s /
            (Cx(&2) * Cx pi / Cx(sqrt(&n))) cpow s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `fricke_involution n (&k) f IN modular_forms (&k) (congruence_subgroup_1 n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FRICKE_INVOLUTION_MODULAR_FORMS_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `k:num`] MODULAR_LFUNCTION_LEVEL_COMPLETED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:(complex->complex)->complex->complex`
   (fun th -> MP_TAC(SPEC `fricke_involution n (&k) f` th) THEN
              MP_TAC(SPEC `f:complex->complex` th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN
    SUBST1_TAC(SPEC `Cx(&k) - s` (el 4 (CONJUNCTS th)))) THEN
  DISCH_THEN(SUBST1_TAC o SPEC `s:complex` o el 4 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`n:num`; `&k:int`; `congruence_subgroup_1 n`; `f:complex->complex`; `0`]
   QCOEFFICIENT_FRICKE_INVOLUTION_SQUARE) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                  COMPLEX_SUB_RZERO] THEN
  SUBGOAL_THEN
   `!w. ~((Cx(&2) * Cx pi * inv(Cx(sqrt(&n)))) cpow w = Cx(&0))`
   (fun th -> MP_TAC(SPEC `s:complex` th) THEN
              MP_TAC(SPEC `Cx(&k) - s` th))
  THENL
   [ASM_REWRITE_TAC[CPOW_EQ_0; COMPLEX_ENTIRE; COMPLEX_INV_EQ_0; CX_INJ;
                    PI_NZ; SQRT_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MAP_EVERY SPEC_TAC
   [(`ii pow k`,`e:complex`);
    (`(Cx(&2) * Cx pi * inv(Cx(sqrt(&n)))) cpow (Cx(&k) - s)`,`p:complex`);
    (`(Cx(&2) * Cx pi * inv(Cx(sqrt(&n)))) cpow s`,`q:complex`);
    (`inv(cgamma(Cx(&k) - s))`,`g:complex`);
    (`inv(cgamma s)`,`h:complex`)] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Growth. If f is invariant under a subgroup G of finite index and          *)
(* |f(z)| <= K Im(z)^-d for Im z <= 1, then for x in the modular group with  *)
(* nonzero lower left entry the slash of f by x is O(Im(z)^(d-k)) for        *)
(* Im z >= 1 (it is periodic, and on a vertical strip the automorphy factor  *)
(* is comparable to Im z). So it tends to 0 at +i oo if d < k; if f is       *)
(* holomorphic it is bounded there in any case, since its product with the   *)
(* nome tends to 0. Hence criteria for modular forms and for cusp forms in   *)
(* terms of growth. And the coefficients of a cusp form of weight k for G, T *)
(* in G, are O(m^(k/2)), in terms of rpow.                                   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_GROWTH = prove
 (`!k G f K d x.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        (!z. z IN upper_halfplane /\ Im z <= &1
             ==> norm(f z) <= K * inv(Im z) rpow d) /\
        x IN group_carrier modular_group /\ ~(x$2$1 = &0)
        ==> ?L. !z. &1 <= Im z
                    ==> norm(modular_slash k x f z) <=
                        L * Im z rpow (d - real_of_int k)`,
  let lemma = prove
   (`!M s y N. &0 < y /\ y <= N /\ N <= M * y
               ==> N rpow s <= max (&1) (M rpow s) * y rpow s`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= y rpow s` ASSUME_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `&0 <= s` THENL
     [TRANS_TAC REAL_LE_TRANS `(M * y) rpow s` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[RPOW_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
      TRANS_TAC REAL_LE_TRANS `y rpow s` THEN CONJ_TAC THENL
       [SUBGOAL_THEN `s:real = --(--s)` SUBST1_TAC THENL
         [REAL_ARITH_TAC; ALL_TAC] THEN
        GEN_REWRITE_TAC BINOP_CONV [RPOW_NEG] THEN
        MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC];
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
        REAL_ARITH_TAC]]) in
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `w = modular_cusp_width G (x:int^2^2)` THEN
  SUBGOAL_THEN `1 <= w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC MODULAR_CUSP_WIDTH_POS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &w` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN UNDISCH_TAC `1 <= w` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. &0 < Im z
        ==> modular_slash k x f (z + Cx(&w)) = modular_slash k x f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `G:int^2^2->bool`; `f:complex->complex`; `x:int^2^2`;
      `&w:int`; `z:complex`] MODULAR_SLASH_PERIODIC) THEN
    REWRITE_TAC[int_of_num_th] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(G:int^2^2->bool) subgroup_of modular_group` THEN
      SIMP_TAC[subgroup_of];
      EXPAND_TAC "w" THEN MATCH_MP_TAC MODULAR_CUSP_WIDTH THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL
   [UNDISCH_TAC
     `!z. z IN upper_halfplane /\ Im z <= &1
          ==> norm((f:complex->complex) z) <= K * inv(Im z) rpow d` THEN
    DISCH_THEN(MP_TAC o SPEC `ii`) THEN
    REWRITE_TAC[II_IN_UPPER_HALFPLANE; IM_II; REAL_INV_1; RPOW_ONE;
                REAL_MUL_RID; REAL_LE_REFL] THEN
    MP_TAC(ISPEC `(f:complex->complex) ii` NORM_POS_LE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (x:int^2^2) = &1`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM IN_MODULAR_GROUP]; ALL_TAC] THEN
  ABBREV_TAC `c1 = real_of_int((x:int^2^2)$2$1)` THEN
  ABBREV_TAC `c2 = real_of_int((x:int^2^2)$2$2)` THEN
  SUBGOAL_THEN `&1 <= abs c1` ASSUME_TAC THENL
   [EXPAND_TAC "c1" THEN REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN
    UNDISCH_TAC `~((x:int^2^2)$2$1 = &0)` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `M = abs c1 * (&w + &1) + abs c2` THEN
  EXISTS_TAC `K * max (&1) (M rpow (&2 * d - real_of_int k))` THEN
  SUBGOAL_THEN
   `!z. &0 <= Re z /\ Re z <= &w /\ &1 <= Im z
        ==> norm(modular_slash k x f z) <=
            (K * max (&1) (M rpow (&2 * d - real_of_int k))) *
            Im z rpow (d - real_of_int k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `J = automorphy_factor x z` THEN
    SUBGOAL_THEN `Re J = c1 * Re z + c2 /\ Im J = c1 * Im z`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["J"; "c1"; "c2"] THEN
      REWRITE_TAC[automorphy_factor; RE_ADD; RE_MUL_CX; RE_CX; IM_ADD;
                  IM_MUL_CX; IM_CX; REAL_ADD_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `Im z <= norm(J:complex)` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `abs(Im J)` THEN
      REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN
      ASM_REWRITE_TAC[REAL_ABS_MUL] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `norm(J:complex) <= M * Im z` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `abs(Re J) + abs(Im J)` THEN
      REWRITE_TAC[COMPLEX_NORM_LE_RE_IM] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `abs(c1 * Re z + c2) <= (abs c1 * &w + abs c2) * Im z /\
        abs(c1 * Im z) = abs c1 * Im z`
      MP_TAC THENL
       [CONJ_TAC THENL
         [TRANS_TAC REAL_LE_TRANS `abs c1 * &w + abs c2` THEN CONJ_TAC THENL
           [MATCH_MP_TAC(REAL_ARITH
             `abs(x) <= a ==> abs(x + d) <= a + abs d`) THEN
            REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
            ASM_REAL_ARITH_TAC;
            GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
            MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_ABS_POS] THEN
            MATCH_MP_TAC REAL_LE_MUL THEN
            ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE]];
          REWRITE_TAC[REAL_ABS_MUL] THEN AP_TERM_TAC THEN
          ASM_REAL_ARITH_TAC];
        EXPAND_TAC "M" THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < norm(J:complex)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `fractional_linear x z IN upper_halfplane` ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; INT_LT_01];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `Im(fractional_linear x z) = Im z / norm(J:complex) pow 2`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IM_FRACTIONAL_LINEAR; int_of_num_th; REAL_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `Im(fractional_linear x z) <= &1` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_POW_LT; REAL_MUL_LID] THEN
      TRANS_TAC REAL_LE_TRANS `Im z pow 2` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_POW_2] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[modular_slash; COMPLEX_NORM_DIV; COMPLEX_NORM_ZPOW] THEN
    TRANS_TAC REAL_LE_TRANS
     `(K * inv(Im z / norm(J:complex) pow 2) rpow d) /
      norm(J:complex) zpow k` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_ZPOW_LT] THEN
      UNDISCH_TAC
       `!z. z IN upper_halfplane /\ Im z <= &1
          ==> norm((f:complex->complex) z) <= K * inv(Im z) rpow d` THEN
      DISCH_THEN(MP_TAC o SPEC `fractional_linear x z`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_INV_DIV] THEN
    SUBGOAL_THEN
     `(K * (norm(J:complex) pow 2 / Im z) rpow d) / norm J zpow k =
      K * norm J rpow (&2 * d - real_of_int k) * Im z rpow (--d)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(norm(J:complex) pow 2 / Im z) rpow d =
        norm J rpow (&2 * d) * Im z rpow (--d)`
      SUBST1_TAC THENL
       [REWRITE_TAC[real_div; RPOW_MUL; RPOW_INV; RPOW_NEG;
                    GSYM RPOW_POW] THEN
        ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM RPOW_ZPOW] THEN ASM_SIMP_TAC[RPOW_SUB] THEN
      SUBGOAL_THEN `~(norm(J:complex) rpow real_of_int k = &0)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LT_IMP_NZ THEN ASM_SIMP_TAC[RPOW_POS_LT];
        CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `Im z rpow (d - real_of_int k) =
      Im z rpow (&2 * d - real_of_int k) * Im z rpow (--d)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`modular_slash k x f`; `&w:real`; `&0`]
    PERIODIC_INTEGER_MULTIPLE_HALFPLANE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`--floor(Re z / &w)`; `z:complex`]) THEN
  ASM_SIMP_TAC[INTEGER_NEG; FLOOR] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z + Cx(--floor(Re z / &w) * &w)` o
    check (can (find_term (fun t ->
      is_const t && fst(dest_const t) = "Re")) o concl)) THEN
  REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; REAL_ADD_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `Re z / &w` FLOOR) THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC);;

let LIM_NULL_MODULAR_SLASH_GROWTH = prove
 (`!k G f K d x.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        (!z. z IN upper_halfplane /\ Im z <= &1
             ==> norm(f z) <= K * inv(Im z) rpow d) /\
        d < real_of_int k /\
        x IN group_carrier modular_group /\ ~(x$2$1 = &0)
        ==> (modular_slash k x f --> Cx(&0)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `G:int^2^2->bool`; `f:complex->complex`; `K:real`; `d:real`;
    `x:int^2^2`] MODULAR_SLASH_GROWTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `L:real`) THEN
  REWRITE_TAC[LIM_AT_IM_POSINFINITY; dist; COMPLEX_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `s = real_of_int k - d` THEN
  SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (abs L / e) rpow inv s` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  EXISTS_TAC `&1 + (abs L / e) rpow inv s` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= Im z /\ &0 < Im z` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o
    check (can (find_term ((=) `L:real`)) o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b < e ==> a <= b ==> a < e`) THEN
  SUBGOAL_THEN `d - real_of_int k = --s` SUBST1_TAC THENL
   [EXPAND_TAC "s" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RPOW_NEG] THEN
  SUBGOAL_THEN `abs L / e < Im z rpow s` ASSUME_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `((abs L / e) rpow inv s) rpow s` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RPOW_RPOW; REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE;
                   REAL_MUL_LINV; REAL_LT_IMP_NZ] THEN
      REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_LE_REFL];
      MATCH_MP_TAC RPOW_LT2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LET_TRANS `abs L * inv(Im z rpow s)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_ABS_LE; REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ; RPOW_POS_LT] THEN
  UNDISCH_TAC `abs L / e < Im z rpow s` THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC);;

let EVENTUALLY_BOUNDED_MODULAR_SLASH_GROWTH = prove
 (`!k G f K d x.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
        f holomorphic_on upper_halfplane /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        (!z. z IN upper_halfplane /\ Im z <= &1
             ==> norm(f z) <= K * inv(Im z) rpow d) /\
        x IN group_carrier modular_group /\ ~(x$2$1 = &0)
        ==> ?B. eventually (\z. norm(modular_slash k x f z) <= B)
                           at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:int`; `G:int^2^2->bool`; `f:complex->complex`; `K:real`; `d:real`;
    `x:int^2^2`] MODULAR_SLASH_GROWTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `L:real`) THEN
  ABBREV_TAC `w = modular_cusp_width G (x:int^2^2)` THEN
  SUBGOAL_THEN `1 <= w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC MODULAR_CUSP_WIDTH_POS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &w /\ ~(&w = &0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_EQ] THEN
    UNDISCH_TAC `1 <= w` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. &0 < Im z
        ==> modular_slash k x f (z + Cx(&w)) = modular_slash k x f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `G:int^2^2->bool`; `f:complex->complex`; `x:int^2^2`;
      `&w:int`; `z:complex`] MODULAR_SLASH_PERIODIC) THEN
    REWRITE_TAC[int_of_num_th] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(G:int^2^2->bool) subgroup_of modular_group` THEN
      SIMP_TAC[subgroup_of];
      EXPAND_TAC "w" THEN MATCH_MP_TAC MODULAR_CUSP_WIDTH THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_slash k x f holomorphic_on upper_halfplane`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_SLASH THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(x:int^2^2) IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&w:real`; `\z. nome (&w) z * modular_slash k x f z`; `&0`]
   HOLOMORPHIC_PERIODIC_DIV_NOME_BOUNDED) THEN
  ASM_SIMP_TAC[NOME_NZ; NOME_ADD_PERIOD; GSYM upper_halfplane;
               HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_NOME; ETA_AX;
               COMPLEX_FIELD `~(q = Cx(&0)) ==> (q * y) / q = y`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ABBREV_TAC `t = max (d - real_of_int k) (&0)` THEN
  MATCH_MP_TAC LIM_NULL_COMPARISON_COMPLEX THEN
  EXISTS_TAC
   `\z. Cx(abs L * t rpow t * inv(pi / &w) rpow t) * nome (&2 * &w) z` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC LIM_NOME_AT_IM_POSINFINITY THEN
    ASM_REAL_ARITH_TAC] THEN
  REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY] THEN EXISTS_TAC `&1` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; NORM_NOME; COMPLEX_NORM_CX] THEN
  ABBREV_TAC `u = pi / &w * Im z` THEN
  SUBGOAL_THEN `&0 <= u /\ &0 < pi / &w` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_DIV; PI_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `exp(--(&2 * pi * Im z / &w)) = exp(--u) * exp(--u) /\
    exp(--(&2 * pi * Im z / (&2 * &w))) = exp(--u)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN CONJ_TAC THEN AP_TERM_TAC THEN
    EXPAND_TAC "u" THEN UNDISCH_TAC `~(&w = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= t /\ d - real_of_int k <= t` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(modular_slash k x f z) <=
    (abs L * t rpow t * inv(pi / &w) rpow t) * exp u`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs L * Im z rpow t` THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `L * Im z rpow (d - real_of_int k)` THEN
      ASM_SIMP_TAC[] THEN
      TRANS_TAC REAL_LE_TRANS `abs L * Im z rpow (d - real_of_int k)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
        MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
        MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN
    SUBGOAL_THEN `Im z rpow t = u rpow t * inv(pi / &w) rpow t`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM RPOW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      EXPAND_TAC "u" THEN MP_TAC PI_NZ THEN
      UNDISCH_TAC `~(&w = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV
     [REAL_ARITH `(a:real) * b * c = (a * c) * b`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE_EXP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs L * t rpow t * inv(pi / &w) rpow t`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  TRANS_TAC REAL_LE_TRANS
   `(exp(--u) * exp(--u)) *
    (abs L * t rpow t * inv(pi / &w) rpow t) * exp u` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    SUBGOAL_THEN `exp(--u) * exp u = &1` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_ADD_LINV; REAL_EXP_0];
      CONV_TAC REAL_RING]]);;

let IN_MODULAR_FORMS_GROWTH = prove
 (`!k G f K d.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
        f holomorphic_on upper_halfplane /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        (!z. z IN upper_halfplane /\ Im z <= &1
             ==> norm(f z) <= K * inv(Im z) rpow d) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> f IN modular_forms k G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN_MODULAR_FORMS] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:int^2^2)$2$1 = &0` THENL
   [MATCH_MP_TAC EVENTUALLY_BOUNDED_MODULAR_SLASH_UPPER_TRIANGULAR_GEN THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(x:int^2^2) IN group_carrier modular_group` THEN
      SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
      ASM_MESON_TAC[]];
    MATCH_MP_TAC EVENTUALLY_BOUNDED_MODULAR_SLASH_GROWTH THEN
    MAP_EVERY EXISTS_TAC [`G:int^2^2->bool`; `K:real`; `d:real`] THEN
    ASM_REWRITE_TAC[]]);;

let IN_CUSP_FORMS_GROWTH = prove
 (`!k G f K d.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
        f holomorphic_on upper_halfplane /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z) /\
        (!z. z IN upper_halfplane /\ Im z <= &1
             ==> norm(f z) <= K * inv(Im z) rpow d) /\
        d < real_of_int k /\ (f --> Cx(&0)) at_im_posinfinity
        ==> f IN cusp_forms k G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN_CUSP_FORMS] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:int^2^2)$2$1 = &0` THENL
   [MP_TAC(ISPECL [`k:int`; `x:int^2^2`; `f:complex->complex`; `Cx(&0)`]
      LIM_MODULAR_SLASH_UPPER_TRIANGULAR_GEN) THEN
    ASM_REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(x:int^2^2) IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
    MATCH_MP_TAC LIM_NULL_MODULAR_SLASH_GROWTH THEN
    MAP_EVERY EXISTS_TAC [`G:int^2^2->bool`; `K:real`; `d:real`] THEN
    ASM_REWRITE_TAC[]]);;

let CUSP_FORMS_QCOEFFICIENT_BOUND_RPOW = prove
 (`!k G f.
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
        sl2_t IN G /\ f IN cusp_forms (&k) G
        ==> ?C. !m. 1 <= m
                    ==> norm(qcoefficient (&1) f m) <= C * &m rpow (&k / &2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `G:int^2^2->bool`; `f:complex->complex`]
    CUSP_FORMS_QCOEFFICIENT_BOUND_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `sqrt(abs C)` THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &m` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN UNDISCH_TAC `1 <= m` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&m rpow (&k / &2) = sqrt(&m pow k)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_SQRT; REAL_POW_LE; REAL_LT_IMP_LE] THEN
    ASM_SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_LT_IMP_LE] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SQRT_MUL] THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
  TRANS_TAC REAL_LE_TRANS `C * &m pow k` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS]]);;
