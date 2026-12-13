(* ========================================================================= *)
(* L-functions of modular forms of level one.                                *)
(*                                                                           *)
(* For a modular form f of weight k (a natural number) and level one, with   *)
(* q-coefficients a(n) = qcoefficient (&1) f n,                              *)
(*                                                                           *)
(*   modular_lfunction k f s   is the L-function of f on the whole plane,    *)
(*                             the continuation of the Dirichlet series      *)
(*                             sum_{n >= 1} a(n) / n^s.                      *)
(*                                                                           *)
(* It is defined in closed form. With F(t) = f(i t) - a(0) and               *)
(*   X(s) = int_1^oo t^(s-1) F(t) dt + i^k int_1^oo t^(k-s-1) F(t) dt,       *)
(* an entire function of s, the definition is                                *)
(*   L(s) = (2 pi)^s (X(s) / Gamma(s) - a(0) / Gamma(s + 1)                  *)
(*                    - i^k a(0) / (Gamma(s) (k - s)))                       *)
(* where 1 / Gamma is the entire function inv o cgamma (cgamma is 0 at its   *)
(* poles in HOL Light), so that the formula makes sense for every s other    *)
(* than k. The integrals are over the set of t in real^1 with &1 <= drop t.  *)
(*                                                                           *)
(* Main results, for f in modular_forms (&k) (group_carrier modular_group):  *)
(*   MODULAR_FORMS_II_CX_SERIES, _CONTINUOUS, _DECAY, _INVERSION: on the     *)
(*     imaginary axis f(i t) = a(0) + sum_{n >= 1} a(n) exp(-2 pi n t), a    *)
(*     continuous function of t > 0 with |f(i t) - a(0)| <= C exp(-2 pi t)   *)
(*     for t >= 1 and f(i / t) = i^k t^k f(i t).                             *)
(*   MODULAR_LFUNCTION_COMPLETED_EXPLICIT, MODULAR_LFUNCTION_COMPLETED: X is *)
(*     entire, bounded on vertical strips, X(k - s) = i^k X(s), the Mellin   *)
(*     transform int_0^oo t^(s-1) F(t) dt is X(s) - a(0) / s - i^k a(0) /    *)
(*     (k - s) for Re s > k (for all s if a(0) = 0), and                     *)
(*     Gamma(s) L(s) / (2 pi)^s = X(s) - a(0) / s - i^k a(0) / (k - s)       *)
(*     for all s other than 0, -1, -2, ...                                   *)
(*   MODULAR_LFUNCTION_SUMS: for Re s > k + 1 the series of a(n) / n^s over  *)
(*     n >= 1 sums to L(s); MODULAR_LFUNCTION_SUMS_CUSP_FORMS: the same for  *)
(*     cusp forms and Re s > k / 2 + 1; MODULAR_LFUNCTION_SUMS_ABSCONV: the  *)
(*     same wherever the series converges absolutely and Re s > k (or        *)
(*     Re s > 0 and a(0) = 0). MODULAR_FORMS_LSERIES_ABSCONV,                *)
(*     CUSP_FORMS_LSERIES_ABSCONV: absolute convergence in these ranges.     *)
(*   HOLOMORPHIC_ON_MODULAR_LFUNCTION: L is holomorphic away from k;         *)
(*     HOLOMORPHIC_ON_MODULAR_LFUNCTION_CUSP_FORMS: it is entire for cusp    *)
(*     forms; HOLOMORPHIC_ON_MODULAR_LFUNCTION_MINUS_POLE: in general        *)
(*     L(s) - i^k a(0) (2 pi)^s / (Gamma(s) (s - k)) is entire;              *)
(*     MODULAR_LFUNCTION_POLE: (s - k) L(s) tends to                         *)
(*     (2 pi i)^k a(0) / Gamma(k) at k (that is (2 pi i)^k a(0) / (k - 1)!   *)
(*     for k >= 1).                                                          *)
(*   MODULAR_LFUNCTION_0: L(0) = -a(0); MODULAR_LFUNCTION_NEG_NUM: L(-n) = 0 *)
(*     for n >= 1 (these two hold for every k and f, by the definition).     *)
(*   MODULAR_LFUNCTION_FUNCTIONAL_EQUATION: with                             *)
(*     Lambda(s) = Gamma(s) L(s) / (2 pi)^s,                                 *)
(*       Lambda(k - s) = i^k Lambda(s)                                       *)
(*     for all s other than 0, -1, -2, ... and k, k + 1, k + 2, ... (the     *)
(*     poles of the two gamma factors, where cgamma is 0 in HOL Light).      *)
(*   MODULAR_LFUNCTION_EULER_PRODUCT: if a(1) = 1 and f is an eigenfunction  *)
(*     of all Hecke operators (the hypotheses of                             *)
(*     HECKE_EIGENFORM_QCOEFFICIENT), then for Re s > k + 1 the products     *)
(*     over the primes p <= n of 1 / (1 - a(p) / p^s + p^(k-1-2s)) tend to   *)
(*     L(s);                                                                 *)
(*     MODULAR_LFUNCTION_EULER_PRODUCT_CUSP_FORMS: the same for cusp forms   *)
(*     and Re s > k / 2 + 1; MODULAR_LFUNCTION_EULER_PRODUCT_ABSCONV: the    *)
(*     same wherever the series converges absolutely, as above.              *)
(*   MODULAR_LFUNCTION_EISENSTEIN_E: for even k >= 4 the L-function of the   *)
(*     Eisenstein series eisenstein_e k is                                   *)
(*       -(2 k / B_k) zeta(s) zeta(s - k + 1),   B_k = bernoulli k (&0),     *)
(*     for all s other than 1 and k (for Re s > k by                         *)
(*     DIRICHLET_SERIES_DIVISOR_SUM, the Dirichlet series of the divisor     *)
(*     power sums, an instance of DIRICHLET_SERIES_MUL, and elsewhere by     *)
(*     analytic continuation; at s = 1 the value of riemann_zeta is only the *)
(*     finite part).                                                         *)
(*                                                                           *)
(* The sign i^k is 1 or -1: a form of level one has even weight or vanishes  *)
(* identically (MODULAR_FORMS_LEVEL_ONE_II_POW).                             *)
(*                                                                           *)
(* For the L-functions of higher level, for a form f on any set G of         *)
(* matrices that contains T, and for the q-series of any sequence a:         *)
(*   MODULAR_FORMS_II_CX_CONTINUOUS_GEN, MODULAR_FORMS_II_CX_DECAY_GEN,      *)
(*     MODULAR_FORMS_II_CX_MELLIN_TAIL,                                      *)
(*     ABSOLUTELY_INTEGRABLE_MODULAR_FORMS_MELLIN_TAIL: t |-> f(i t / c) is  *)
(*     continuous for t > 0 (for every G), |f(i t) - a(0)| <= C exp(-2 pi t) *)
(*     for t >= b > 0, and t^w (f(i t / c) - a(0)) is absolutely integrable  *)
(*     over t >= 1, for every c > 0 and every complex w.                     *)
(*   SUMMABLE_QSERIES_DIRICHLET_ABSCONV, QSERIES_RPOW_BOUND: if the          *)
(*     Dirichlet series of a converges absolutely somewhere, or              *)
(*     |a(m)| <= C m^c for m >= 1, the q-series of a converges on the upper  *)
(*     half-plane; its sum is holomorphic there and has the q-coefficients   *)
(*     a.                                                                    *)
(*   QSERIES_RPOW_GROWTH: if |a(m)| <= C m^e with e >= 0, the sum of the     *)
(*     q-series differs from a(0) by at most K Im(z)^-(e+1) on the upper     *)
(*     half-plane.                                                           *)
(*                                                                           *)
(* Method. The coefficients satisfy |a(n)| <= C n^k for n >= 1, and          *)
(* |a(n)|^2 <= C n^k for cusp forms (MODULAR_FORMS_QCOEFFICIENT_BOUND and    *)
(* CUSP_FORMS_QCOEFFICIENT_BOUND of Modular/modular_forms.ml), which gives   *)
(* the absolute convergence of the Dirichlet series; and the q-series gives  *)
(* f(z) - a(0) = O(|q|) uniformly for Im z >= 1 (QSERIES_TAIL_BOUND of       *)
(* Multivariate/periodic_holomorphic.ml), which gives the decay of F. The    *)
(* transformation law under z |-> -1/z is the relation                       *)
(* F(t) + a(0) = i^k t^-k (F(1/t) + a(0)), so that Hecke's lemma             *)
(* (HECKE_MELLIN_GEN of Multivariate/mellin.ml) applies to F: X is entire    *)
(* and the Mellin transform of F is X(s) - a(0) / s - i^k a(0) / (k - s). On *)
(* the other hand F is an exponential series, whose Mellin transform is      *)
(* Gamma(s) (2 pi)^-s sum a(n) / n^s (HAS_INTEGRAL_MELLIN_EXP_SERIES). The   *)
(* Euler product is the general one for a multiplicative function with       *)
(* absolutely convergent sum (EULER_PRODUCT_MULTIPLICATIVE, by unordered     *)
(* sums over the numbers with all prime factors in a finite set,             *)
(* EULER_PRODUCT_FINITE), with the local factors summed by the recursion for *)
(* a(p^r) (SERIES_HECKE_RECURRENCE).                                         *)
(*                                                                           *)
(* The general facts on Dirichlet series and Euler products are in           *)
(* Multivariate/zeta.ml.                                                     *)
(* ========================================================================= *)

needs "Modular/hecke.ml";;
needs "Modular/eisenstein.ml";;
needs "Multivariate/zeta.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The values on the imaginary axis: an exponential series in t, continuous  *)
(* for t > 0, exponentially close to a(0) for t >= 1, and with               *)
(* f(i / t) = i^k t^k f(i t).                                                *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_II_CX_SERIES = prove
 (`!k G f t.
        sl2_t IN G /\ f IN modular_forms k G /\ &0 < t
        ==> ((\n. qcoefficient (&1) f n * cexp(--Cx(&2 * pi * &n * t)))
             sums (f(ii * Cx t) - qcoefficient (&1) f 0)) (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:int`; `G:int^2^2->bool`; `f:complex->complex`]
    MODULAR_FORMS_QSERIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `ii * Cx t`) THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\n. qcoefficient (&1) f n * nome (&1) (ii * Cx t) pow n`;
    `(f:complex->complex)(ii * Cx t)`; `0`; `1`] SUMS_OFFSET) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN AP_TERM_TAC THEN
  REWRITE_TAC[NOME_II_CX; GSYM CX_POW; GSYM REAL_EXP_N; GSYM CX_NEG;
              GSYM CX_EXP] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let MODULAR_FORMS_II_CX_CONTINUOUS = prove
 (`!k G f. f IN modular_forms k G
           ==> (\t. f(ii * Cx(drop t))) continuous_on {t | &0 < drop t}`,
  REWRITE_TAC[IN_MODULAR_FORMS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\t. (f:complex->complex)(ii * Cx(drop t))) = f o (\t. ii * Cx(drop t))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
    MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_UPPER_HALFPLANE;
                IM_MUL_II; RE_CX]]);;

let MODULAR_FORMS_II_CX_DECAY = prove
 (`!k G f. sl2_t IN G /\ f IN modular_forms k G
           ==> ?C. !t. &1 <= t
                       ==> norm(f(ii * Cx t) - qcoefficient (&1) f 0) <=
                           C * exp(--(&2 * pi * t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `qcoefficient (&1) f`; `&0`; `&1`]
   QSERIES_TAIL_BOUND) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `G:int^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ii * Cx t`) THEN
  ASM_REWRITE_TAC[IM_MUL_II; RE_CX; NORM_NOME; REAL_DIV_1]);;

let MODULAR_FORMS_II_CX_INVERSION = prove
 (`!k f t.
        f IN modular_forms (&k) (group_carrier modular_group) /\ &0 < t
        ==> f(ii * Cx(inv t)) = ii pow k * Cx t pow k * f(ii * Cx t)`,
  REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE_GENERATORS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ii * Cx t` o
    check (fun th -> free_in `complex_zpow` (concl th))) THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX; COMPLEX_ZPOW_NUM;
                  COMPLEX_POW_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[COMPLEX_INV_MUL; COMPLEX_INV_II; CX_INV] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The sign i^k of the functional equation is 1 or -1: a form of level one   *)
(* has even weight or vanishes identically.                                  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_LEVEL_ONE_II_POW = prove
 (`!k f. f IN modular_forms (&k) (group_carrier modular_group)
         ==> ii pow k * ii pow k = Cx(&1) \/
             (!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
             (!n. qcoefficient (&1) f n = Cx(&0))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `EVEN k` THENL
   [DISJ1_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
      GEN_REWRITE_RULE I [EVEN_EXISTS]) THEN
    REWRITE_TAC[GSYM COMPLEX_POW_MUL; GSYM COMPLEX_POW_2;
                COMPLEX_POW_II_2; COMPLEX_POW_NEG; EVEN_MULT; ARITH;
                COMPLEX_POW_ONE];
    DISJ2_TAC THEN MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_ODD_WEIGHT THEN
      MAP_EVERY EXISTS_TAC [`&k:int`; `group_carrier modular_group`] THEN
      ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2; GSYM num_divides; DIVIDES_2] THEN
      CONV_TAC INT_REDUCE_CONV;
      MP_TAC(ISPECL
       [`&k:int`; `group_carrier modular_group`; `f:complex->complex`]
       MODULAR_FORMS_EQ_0) THEN
      ASM_SIMP_TAC[MODULAR_GROUP_GENERATORS]]]);;

(* ------------------------------------------------------------------------- *)
(* The L-function, and its relation to the entire function X(s) of Hecke's   *)
(* lemma: the sum of the two integrals over [1,oo) in the definition.        *)
(* ------------------------------------------------------------------------- *)

let modular_lfunction = new_definition
 `modular_lfunction k (f:complex->complex) s =
        (Cx(&2) * Cx pi) cpow s *
        ((integral {t | &1 <= drop t}
            (\t. Cx(drop t) cpow (s - Cx(&1)) *
                 (f(ii * Cx(drop t)) - qcoefficient (&1) f 0)) +
          ii pow k *
          integral {t | &1 <= drop t}
            (\t. Cx(drop t) cpow (Cx(&k) - s - Cx(&1)) *
                 (f(ii * Cx(drop t)) - qcoefficient (&1) f 0))) *
         inv(cgamma s) -
         qcoefficient (&1) f 0 * inv(cgamma(s + Cx(&1))) -
         ii pow k * qcoefficient (&1) f 0 * inv(cgamma s) /
         (Cx(&k) - s))`;;

let MODULAR_LFUNCTION_COMPLETED_EXPLICIT = prove
 (`!k f X.
        f IN modular_forms (&k) (group_carrier modular_group) /\
        (!s. X s =
             integral {t | &1 <= drop t}
               (\t. Cx(drop t) cpow (s - Cx(&1)) *
                    (f(ii * Cx(drop t)) - qcoefficient (&1) f 0)) +
             ii pow k *
             integral {t | &1 <= drop t}
               (\t. Cx(drop t) cpow (Cx(&k) - s - Cx(&1)) *
                    (f(ii * Cx(drop t)) - qcoefficient (&1) f 0)))
        ==> X holomorphic_on (:complex) /\
            (!a b. bounded (IMAGE X {s | a <= Re s /\ Re s <= b})) /\
            (!s. X(Cx(&k) - s) = ii pow k * X s) /\
            (!s. qcoefficient (&1) f 0 = Cx(&0) \/ &k < Re s
                 ==> ((\t. Cx(drop t) cpow (s - Cx(&1)) *
                           (f(ii * Cx(drop t)) - qcoefficient (&1) f 0))
                      has_integral
                      X s - qcoefficient (&1) f 0 / s -
                      ii pow k * qcoefficient (&1) f 0 / (Cx(&k) - s))
                     {t | &0 <= drop t}) /\
            (!s. modular_lfunction k f s =
                 (Cx(&2) * Cx pi) cpow s *
                 (X s * inv(cgamma s) -
                  qcoefficient (&1) f 0 * inv(cgamma(s + Cx(&1))) -
                  ii pow k * qcoefficient (&1) f 0 * inv(cgamma s) /
                  (Cx(&k) - s))) /\
            (!s. (!n. ~(s = --Cx(&n)))
                 ==> cgamma s * modular_lfunction k f s /
                     (Cx(&2) * Cx pi) cpow s =
                     X s - qcoefficient (&1) f 0 / s -
                     ii pow k * qcoefficient (&1) f 0 / (Cx(&k) - s))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "X")) THEN
  ABBREV_TAC `a0 = qcoefficient (&1) f 0` THEN
  MP_TAC(ISPECL
   [`\t. (f:complex->complex)(ii * Cx t) - a0`;
    `\t. (f:complex->complex)(ii * Cx t) - a0`;
    `a0:complex`; `a0:complex`; `ii pow k`; `&k:real`;
    `X:complex->complex`] HECKE_MELLIN_GEN) THEN
  REWRITE_TAC[COMPLEX_POW_EQ_0; II_NZ] THEN
  SUBGOAL_THEN
   `(\t. (f:complex->complex)(ii * Cx(drop t)) - a0) measurable_on
    {t | &1 <= drop t}`
   (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_CLOSED_SUBSET THEN
    REWRITE_TAC[drop; GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE] THEN
    REWRITE_TAC[GSYM drop; real_ge] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUB THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `{t:real^1 | &0 < drop t}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORMS_II_CX_CONTINUOUS THEN ASM_MESON_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?C c. &0 < c /\
          !t. &1 <= t
              ==> norm((f:complex->complex)(ii * Cx t) - a0) <=
                  C * exp(--(c * t))`
   (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(ISPECL
     [`&k:int`; `group_carrier modular_group`; `f:complex->complex`]
     MODULAR_FORMS_II_CX_DECAY) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN
    DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `&2 * pi`] THEN
    ASM_SIMP_TAC[GSYM REAL_MUL_ASSOC; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH;
                 PI_POS];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; USE_THEN "X" ACCEPT_TAC] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_SUB_ADD] THEN
    MP_TAC(SPECL [`k:num`; `f:complex->complex`; `inv t:real`]
      MODULAR_FORMS_II_CX_INVERSION) THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ; REAL_INV_INV] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[CPOW_NEG; CPOW_N; CX_INJ; REAL_LT_IMP_NZ; CX_INV;
                 COMPLEX_POW_INV];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "M" o CONJUNCT1))) THEN
  REPLICATE_TAC 2 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  MATCH_MP_TAC(TAUT `(c /\ d) /\ (d ==> e) /\ b ==> b /\ c /\ d /\ e`) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "M" MATCH_MP_TAC THEN
    FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `k:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    GEN_TAC THEN REWRITE_TAC[modular_lfunction] THEN ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(s = Cx(&0)) /\ ~(cgamma s = Cx(&0))` STRIP_ASSUME_TAC
    THENL
     [REWRITE_TAC[CGAMMA_EQ_0; COMPLEX_RING
       `s + n = Cx(&0) <=> s = --n`] THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[COMPLEX_NEG_0];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[CGAMMA_RECURRENCE] THEN
    SUBGOAL_THEN `~((Cx(&2) * Cx pi) cpow s = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CPOW_EQ_0; COMPLEX_ENTIRE; CX_INJ; PI_NZ] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[complex_div] THEN
    MAP_EVERY SPEC_TAC
     [(`inv(Cx(&k) - s)`,`d:complex`);
      (`(Cx(&2) * Cx pi) cpow s`,`p:complex`);
      (`cgamma s`,`g:complex`); (`(X:complex->complex) s`,`x:complex`)] THEN
    CONV_TAC COMPLEX_FIELD;
    X_GEN_TAC `s:complex` THEN
    USE_THEN "X" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[COMPLEX_RING
     `Cx(&k) - (Cx(&k) - s) - Cx(&1) = s - Cx(&1)`] THEN
    FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP MODULAR_FORMS_LEVEL_ONE_II_POW) THENL
     [MATCH_MP_TAC(COMPLEX_RING
       `e * e = Cx(&1) ==> a + e * b = e * (b + e * a)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. integral {t | &1 <= drop t}
            (\t. Cx(drop t) cpow w *
                 ((f:complex->complex)(ii * Cx(drop t)) - a0)) = Cx(&0)`
     (fun th -> REWRITE_TAC[th] THEN CONV_TAC COMPLEX_RING) THEN
    GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC INTEGRAL_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN X_GEN_TAC `t:real^1` THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 (MP_TAC o SPEC `ii * Cx(drop t)`)
     (MP_TAC o SPEC `0`)) THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX] THEN
    DISCH_THEN SUBST1_TAC THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING]);;

let MODULAR_LFUNCTION_COMPLETED = prove
 (`!k f. f IN modular_forms (&k) (group_carrier modular_group)
         ==> ?X. X holomorphic_on (:complex) /\
                 (!a b. bounded (IMAGE X {s | a <= Re s /\ Re s <= b})) /\
                 (!s. X(Cx(&k) - s) = ii pow k * X s) /\
                 (!s. qcoefficient (&1) f 0 = Cx(&0) \/ &k < Re s
                      ==> ((\t. Cx(drop t) cpow (s - Cx(&1)) *
                                (f(ii * Cx(drop t)) - qcoefficient (&1) f 0))
                           has_integral
                           X s - qcoefficient (&1) f 0 / s -
                           ii pow k * qcoefficient (&1) f 0 / (Cx(&k) - s))
                          {t | &0 <= drop t}) /\
                 (!s. modular_lfunction k f s =
                      (Cx(&2) * Cx pi) cpow s *
                      (X s * inv(cgamma s) -
                       qcoefficient (&1) f 0 * inv(cgamma(s + Cx(&1))) -
                       ii pow k * qcoefficient (&1) f 0 * inv(cgamma s) /
                       (Cx(&k) - s))) /\
                 (!s. (!n. ~(s = --Cx(&n)))
                      ==> cgamma s * modular_lfunction k f s /
                          (Cx(&2) * Cx pi) cpow s =
                          X s - qcoefficient (&1) f 0 / s -
                          ii pow k * qcoefficient (&1) f 0 / (Cx(&k) - s))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `X = \s. integral {t | &1 <= drop t}
              (\t. Cx(drop t) cpow (s - Cx(&1)) *
                   ((f:complex->complex)(ii * Cx(drop t)) -
                    qcoefficient (&1) f 0)) +
            ii pow k *
            integral {t | &1 <= drop t}
              (\t. Cx(drop t) cpow (Cx(&k) - s - Cx(&1)) *
                   (f(ii * Cx(drop t)) - qcoefficient (&1) f 0))` THEN
  EXISTS_TAC `X:complex->complex` THEN
  MATCH_MP_TAC MODULAR_LFUNCTION_COMPLETED_EXPLICIT THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "X" THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Dirichlet series.                                                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LFUNCTION_SUMS_ABSCONV = prove
 (`!k f s.
        f IN modular_forms (&k) (group_carrier modular_group) /\
        (qcoefficient (&1) f 0 = Cx(&0) /\ &0 < Re s \/ &k < Re s) /\
        real_summable (from 1)
          (\n. norm(qcoefficient (&1) f n / Cx(&n) cpow s))
        ==> ((\n. qcoefficient (&1) f n / Cx(&n) cpow s) sums
             modular_lfunction k f s) (from 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `&0 < Re s /\ (qcoefficient (&1) f 0 = Cx(&0) \/ &k < Re s)`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `k:num` REAL_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `X:complex->complex`
   (fun th -> LABEL_TAC "M" (el 3 (CONJUNCTS th)) THEN
              LABEL_TAC "L" (el 5 (CONJUNCTS th))) o
    MATCH_MP MODULAR_LFUNCTION_COMPLETED) THEN
  ABBREV_TAC `a = qcoefficient (&1) (f:complex->complex)` THEN
  ABBREV_TAC `p = (Cx(&2) * Cx pi) cpow s` THEN
  SUBGOAL_THEN
   `!n. 1 <= n
        ==> Cx(&2 * pi * &n) cpow s = p * Cx(&n) cpow s /\
            (&2 * pi * &n) rpow Re s = norm(p:complex) * &n rpow Re s /\
            norm(Cx(&n) cpow s) = &n rpow Re s`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < &n /\ &0 < &2 * pi` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1; REAL_LT_MUL; PI_POS; ARITH];
      ALL_TAC] THEN
    EXPAND_TAC "p" THEN REWRITE_TAC[GSYM CX_MUL; REAL_MUL_ASSOC] THEN
    ASM_SIMP_TAC[NORM_CPOW; REAL_CX; RE_CX; COMPLEX_NORM_CX; RPOW_MUL;
                 REAL_ARITH `&0 < x ==> abs x = x`] THEN
    REWRITE_TAC[CX_MUL] THEN MATCH_MP_TAC CPOW_MUL_REAL THEN
    ASM_SIMP_TAC[GSYM CX_MUL; REAL_CX; RE_CX; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = Cx(&0)) /\ ~(cgamma s = Cx(&0))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN
    REWRITE_TAC[CPOW_EQ_0; COMPLEX_ENTIRE; CX_INJ; PI_NZ; CGAMMA_EQ_0] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (MP_TAC o AP_TERM `Re`)) THEN
    REWRITE_TAC[RE_ADD; RE_CX] THEN MP_TAC(SPEC `n:num` REAL_POS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cgamma s * infsum (from 1) (\n. a n / Cx(&2 * pi * &n) cpow s) =
    X s - a 0 / s - ii pow k * a 0 / (Cx(&k) - s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`\t. Cx(drop t) cpow (s - Cx(&1)) *
           ((f:complex->complex)(ii * Cx(drop t)) - a 0)`;
      `{t:real^1 | &0 <= drop t}`] HAS_INTEGRAL_UNIQUE) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`a:num->complex`; `\n. &2 * pi * &n`; `from 1`; `s:complex`]
     HAS_INTEGRAL_MELLIN_EXP_SERIES) THEN
    ASM_REWRITE_TAC[IN_FROM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; LE_1; PI_POS; ARITH];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_SUMMABLE_EQ THEN
      EXISTS_TAC
       `\n. inv(norm(p:complex)) *
            norm((a:num->complex) n / Cx(&n) cpow s)` THEN
      ASM_SIMP_TAC[REAL_SUMMABLE_LMUL; IN_FROM; COMPLEX_NORM_DIV] THEN
      REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_EQ) THEN
    X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_CASES_TAC `drop t = &0` THENL
     [ASM_REWRITE_TAC[CPOW_0; COMPLEX_MUL_LZERO]; ALL_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
    MP_TAC(ISPECL
     [`&k:int`; `group_carrier modular_group`; `f:complex->complex`;
      `drop t`] MODULAR_FORMS_II_CX_SERIES) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS; REAL_MUL_ASSOC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `summable (from 1) (\n. (a:num->complex) n / Cx(&n) cpow s)`
  MP_TAC THENL
   [MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN
    UNDISCH_TAC
     `real_summable (from 1)
        (\n. norm((a:num->complex) n / Cx(&n) cpow s))` THEN
    REWRITE_TAC[REAL_SUMMABLE; o_DEF];
    REWRITE_TAC[GSYM SUMS_INFSUM]] THEN
  ABBREV_TAC
   `l = infsum (from 1) (\n. (a:num->complex) n / Cx(&n) cpow s)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `infsum (from 1) (\n. a n / Cx(&2 * pi * &n) cpow s) = inv p * l`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC INFSUM_UNIQUE THEN
    FIRST_ASSUM(MP_TAC o SPEC `inv(p:complex)` o
      MATCH_MP SERIES_COMPLEX_LMUL) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    ASM_SIMP_TAC[IN_FROM; complex_div; COMPLEX_INV_MUL] THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_lfunction k f s = l`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  REMOVE_THEN "L" (MP_TAC o SPEC `s:complex`) THEN ANTS_TAC THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_NEG; RE_CX] THEN MP_TAC(SPEC `n:num` REAL_POS) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_THEN
   `cgamma s * inv p * l =
    X s - a 0 / s - ii pow k * a 0 / (Cx(&k) - s)`
   (SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`~(p = Cx(&0))`; `~(cgamma s = Cx(&0))`] THEN
  CONV_TAC COMPLEX_FIELD);;

let MODULAR_FORMS_LSERIES_ABSCONV = prove
 (`!k f s.
        f IN modular_forms (&k) (group_carrier modular_group) /\
        &k + &1 < Re s
        ==> real_summable (from 1)
              (\n. norm(qcoefficient (&1) f n / Cx(&n) cpow s))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o
    MATCH_MP MODULAR_FORMS_QCOEFFICIENT_BOUND) THEN
  MATCH_MP_TAC REAL_SUMMABLE_DIRICHLET_SERIES_BOUND THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `&k:real`] THEN
  ASM_REWRITE_TAC[RPOW_POW]);;

let CUSP_FORMS_LSERIES_ABSCONV = prove
 (`!k f s.
        f IN cusp_forms (&k) (group_carrier modular_group) /\
        &k / &2 + &1 < Re s
        ==> real_summable (from 1)
              (\n. norm(qcoefficient (&1) f n / Cx(&n) cpow s))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `C:real` o
    MATCH_MP CUSP_FORMS_QCOEFFICIENT_BOUND) THEN
  MATCH_MP_TAC REAL_SUMMABLE_DIRICHLET_SERIES_BOUND THEN
  MAP_EVERY EXISTS_TAC [`sqrt C`; `&k / &2`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&n rpow (&k / &2) = sqrt(&n pow k)` SUBST1_TAC THENL
   [SIMP_TAC[GSYM RPOW_SQRT; REAL_POW_LE; REAL_POS] THEN
    SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_POS] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[GSYM SQRT_MUL] THEN MATCH_MP_TAC REAL_LE_RSQRT THEN
    ASM_SIMP_TAC[]]);;

let MODULAR_LFUNCTION_SUMS = prove
 (`!k f s.
        f IN modular_forms (&k) (group_carrier modular_group) /\
        &k + &1 < Re s
        ==> ((\n. qcoefficient (&1) f n / Cx(&n) cpow s) sums
             modular_lfunction k f s) (from 1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_LFUNCTION_SUMS_ABSCONV THEN
  ASM_SIMP_TAC[MODULAR_FORMS_LSERIES_ABSCONV] THEN
  DISJ2_TAC THEN ASM_REAL_ARITH_TAC);;

let MODULAR_LFUNCTION_SUMS_CUSP_FORMS = prove
 (`!k f s.
        f IN cusp_forms (&k) (group_carrier modular_group) /\
        &k / &2 + &1 < Re s
        ==> ((\n. qcoefficient (&1) f n / Cx(&n) cpow s) sums
             modular_lfunction k f s) (from 1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_LFUNCTION_SUMS_ABSCONV THEN
  ASM_SIMP_TAC[CUSP_FORMS_LSERIES_ABSCONV; CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  DISJ1_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_QCOEFFICIENT_0 THEN
    MAP_EVERY EXISTS_TAC [`&k:int`; `group_carrier modular_group`] THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS];
    MP_TAC(SPEC `k:num` REAL_POS) THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Analytic continuation: the L-function is holomorphic away from k, where   *)
(* it has at most a simple pole; its values at 0, -1, -2, ...                *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_ON_MODULAR_LFUNCTION_MINUS_POLE = prove
 (`!k f. f IN modular_forms (&k) (group_carrier modular_group)
         ==> (\s. modular_lfunction k f s -
                  ii pow k * qcoefficient (&1) f 0 *
                  (Cx(&2) * Cx pi) cpow s * inv(cgamma s) * inv(s - Cx(&k)))
             holomorphic_on (:complex)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `X:complex->complex`
   (fun th -> ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
              ASSUME_TAC(el 4 (CONJUNCTS th))) o
    MATCH_MP MODULAR_LFUNCTION_COMPLETED) THEN
  SUBGOAL_THEN
   `(\s. modular_lfunction k f s -
         ii pow k * qcoefficient (&1) f 0 *
         (Cx(&2) * Cx pi) cpow s * inv(cgamma s) * inv(s - Cx(&k))) =
    (\s. (Cx(&2) * Cx pi) cpow s *
         (X s * inv(cgamma s) -
          qcoefficient (&1) f 0 * inv(cgamma(s + Cx(&1)))))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:complex` THEN
    SUBGOAL_THEN `inv(Cx(&k) - s) = --inv(s - Cx(&k))`
     (fun th -> REWRITE_TAC[complex_div; th]) THENL
     [REWRITE_TAC[GSYM COMPLEX_INV_NEG; COMPLEX_NEG_SUB];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`Cx(&2) * Cx pi`; `\s:complex. s`; `(:complex)`]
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

let HOLOMORPHIC_ON_MODULAR_LFUNCTION = prove
 (`!k f t.
        f IN modular_forms (&k) (group_carrier modular_group) /\
        ~(Cx(&k) IN t)
        ==> modular_lfunction k f holomorphic_on t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_lfunction k f =
    \s. (modular_lfunction k f s -
         ii pow k * qcoefficient (&1) f 0 *
         (Cx(&2) * Cx pi) cpow s * inv(cgamma s) * inv(s - Cx(&k))) +
        ii pow k * qcoefficient (&1) f 0 *
        (Cx(&2) * Cx pi) cpow s * inv(cgamma s) * inv(s - Cx(&k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_RING `(a - b) + b:complex = a`];
    ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_MODULAR_LFUNCTION_MINUS_POLE; SUBSET_UNIV];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC) THEN
  REWRITE_TAC[HOLOMORPHIC_ON_CONST] THENL
   [MP_TAC(ISPECL [`Cx(&2) * Cx pi`; `\s:complex. s`; `t:complex->bool`]
      HOLOMORPHIC_ON_CPOW_RIGHT) THEN
    REWRITE_TAC[HOLOMORPHIC_ON_ID];
    REWRITE_TAC[REWRITE_RULE[o_DEF] HOLOMORPHIC_ON_RECIP_CGAMMA];
    MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST] THEN
    REWRITE_TAC[COMPLEX_SUB_0] THEN ASM_MESON_TAC[]]);;

let HOLOMORPHIC_ON_MODULAR_LFUNCTION_CUSP_FORMS = prove
 (`!k f t.
        f IN cusp_forms (&k) (group_carrier modular_group)
        ==> modular_lfunction k f holomorphic_on t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
  EXISTS_TAC `(:complex)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HOLOMORPHIC_ON_MODULAR_LFUNCTION_MINUS_POLE o
    MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  SUBGOAL_THEN `qcoefficient (&1) f 0 = Cx(&0)` SUBST1_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_QCOEFFICIENT_0 THEN
    MAP_EVERY EXISTS_TAC [`&k:int`; `group_carrier modular_group`] THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS];
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO;
                ETA_AX]]);;

let MODULAR_LFUNCTION_POLE = prove
 (`!k f. f IN modular_forms (&k) (group_carrier modular_group)
         ==> ((\s. (s - Cx(&k)) * modular_lfunction k f s) -->
              (Cx(&2) * Cx pi * ii) pow k * qcoefficient (&1) f 0 /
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
        (modular_lfunction k f s -
         ii pow k * qcoefficient (&1) f 0 *
         (Cx(&2) * Cx pi) cpow s * inv(cgamma s) * inv(s - Cx(&k))) +
        ii pow k * qcoefficient (&1) f 0 *
        (Cx(&2) * Cx pi) cpow s * inv(cgamma s)` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:complex` THEN REWRITE_TAC[GSYM DIST_NZ] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MAP_EVERY SPEC_TAC
     [(`inv(cgamma s)`,`g:complex`);
      (`(Cx(&2) * Cx pi) cpow s`,`p:complex`);
      (`modular_lfunction k f s`,`z:complex`);
      (`qcoefficient (&1) f 0`,`a:complex`); (`ii pow k`,`e:complex`)] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx(&2) * Cx pi * ii) pow k * qcoefficient (&1) f 0 / cgamma(Cx(&k)) =
    (Cx(&k) - Cx(&k)) *
    (\s. modular_lfunction k f s -
         ii pow k * qcoefficient (&1) f 0 *
         (Cx(&2) * Cx pi) cpow s * inv(cgamma s) * inv(s - Cx(&k)))
    (Cx(&k)) +
    (\s. ii pow k * qcoefficient (&1) f 0 *
         (Cx(&2) * Cx pi) cpow s * inv(cgamma s)) (Cx(&k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
    REWRITE_TAC[CPOW_N; COMPLEX_ENTIRE; CX_INJ; PI_NZ; REAL_OF_NUM_EQ;
                ARITH_EQ; COMPLEX_POW_MUL; complex_div] THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST; LIM_AT_ID];
      MATCH_MP_TAC lemma THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_MODULAR_LFUNCTION_MINUS_POLE]];
    MATCH_MP_TAC lemma THEN
    REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST;
                REWRITE_RULE[o_DEF] HOLOMORPHIC_ON_RECIP_CGAMMA] THEN
    MP_TAC(ISPECL [`Cx(&2) * Cx pi`; `\s:complex. s`; `(:complex)`]
      HOLOMORPHIC_ON_CPOW_RIGHT) THEN
    REWRITE_TAC[HOLOMORPHIC_ON_ID]]);;

let MODULAR_LFUNCTION_0 = prove
 (`!k f. modular_lfunction k f (Cx(&0)) = --(qcoefficient (&1) f 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_lfunction] THEN
  SUBGOAL_THEN
   `cgamma(Cx(&0)) = Cx(&0) /\ (Cx(&2) * Cx pi) cpow Cx(&0) = Cx(&1)`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[CGAMMA_EQ_0] THEN EXISTS_TAC `0` THEN
      REWRITE_TAC[COMPLEX_ADD_LID];
      REWRITE_TAC[CPOW_N; COMPLEX_ENTIRE; CX_INJ; PI_NZ; complex_pow] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV];
    REWRITE_TAC[COMPLEX_ADD_LID; CGAMMA_1; COMPLEX_INV_0; COMPLEX_INV_1;
                complex_div; COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO;
                COMPLEX_SUB_RZERO; COMPLEX_MUL_LID; COMPLEX_MUL_RID;
                COMPLEX_SUB_LZERO]]);;

let MODULAR_LFUNCTION_NEG_NUM = prove
 (`!k f n. 1 <= n ==> modular_lfunction k f (--Cx(&n)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_lfunction; CGAMMA_POLES] THEN
  SUBGOAL_THEN `cgamma(--Cx(&n) + Cx(&1)) = Cx(&0)` SUBST1_TAC THENL
   [REWRITE_TAC[CGAMMA_EQ_0] THEN EXISTS_TAC `n - 1` THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; CX_SUB] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[COMPLEX_INV_0; complex_div; COMPLEX_MUL_RZERO;
                COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The functional equation.                                                  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LFUNCTION_FUNCTIONAL_EQUATION = prove
 (`!k f s.
        f IN modular_forms (&k) (group_carrier modular_group) /\
        (!n. ~(s = --Cx(&n))) /\ (!n. ~(s = Cx(&(k + n))))
        ==> cgamma(Cx(&k) - s) * modular_lfunction k f (Cx(&k) - s) /
            (Cx(&2) * Cx pi) cpow (Cx(&k) - s) =
            ii pow k *
            cgamma s * modular_lfunction k f s / (Cx(&2) * Cx pi) cpow s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `X:complex->complex`
   (fun th -> ASSUME_TAC(el 2 (CONJUNCTS th)) THEN
              LABEL_TAC "L" (el 5 (CONJUNCTS th))) o
    MATCH_MP MODULAR_LFUNCTION_COMPLETED) THEN
  USE_THEN "L" (MP_TAC o SPEC `Cx(&k) - s`) THEN
  REMOVE_THEN "L" (MP_TAC o SPEC `s:complex`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check
     (fun th -> free_in `(+):num->num->num` (concl th))) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD] THEN CONV_TAC COMPLEX_RING;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_RING `Cx(&k) - (Cx(&k) - s) = s`] THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP MODULAR_FORMS_LEVEL_ONE_II_POW) THENL
   [POP_ASSUM MP_TAC THEN REWRITE_TAC[complex_div] THEN
    CONV_TAC COMPLEX_RING;
    ASM_REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                    COMPLEX_SUB_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The Euler product of a normalized Hecke eigenform.                        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LFUNCTION_EULER_PRODUCT_ABSCONV = prove
 (`!k f lam s.
        f IN modular_forms (&k) (group_carrier modular_group) /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!n z. ~(n = 0) /\ z IN upper_halfplane
               ==> hecke_operator n (&k) f z = lam n * f z) /\
        (qcoefficient (&1) f 0 = Cx(&0) /\ &0 < Re s \/ &k < Re s) /\
        real_summable (from 1)
          (\n. norm(qcoefficient (&1) f n / Cx(&n) cpow s))
        ==> ((\n. cproduct {p | prime p /\ p <= n}
                    (\p. inv(Cx(&1) - qcoefficient (&1) f p / Cx(&p) cpow s +
                             Cx(&p) cpow (Cx(&k) - Cx(&1) - Cx(&2) * s))))
             --> modular_lfunction k f s) sequentially`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`&k:int`; `f:complex->complex`; `lam:num->complex`]
    HECKE_EIGENFORM_QCOEFFICIENT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:num`; `f:complex->complex`; `s:complex`]
    MODULAR_LFUNCTION_SUMS_ABSCONV) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = qcoefficient (&1) (f:complex->complex)` THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP INFSUM_UNIQUE) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `\n. (a:num->complex) n / Cx(&n) cpow s`
    EULER_PRODUCT_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[CPOW_1; COMPLEX_DIV_1] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
    SIMP_TAC[CPOW_MUL_REAL; REAL_CX; RE_CX; REAL_POS] THEN
    REWRITE_TAC[complex_div; COMPLEX_INV_MUL; COMPLEX_MUL_AC];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ABS_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD `y * g = Cx(&1) ==> g = inv y`) THEN
  MP_TAC(ISPECL [`\n. (a:num->complex) n / Cx(&n) cpow s`; `p:num`]
    SUMMABLE_PRIME_POWERS) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM SUMS_INFSUM] THEN
  SPEC_TAC(`infsum (from 0) (\r. a(p EXP r) / Cx(&(p EXP r)) cpow s)`,
           `g:complex`) THEN
  GEN_TAC THEN
  REWRITE_TAC[CPOW_NUM_EXP; complex_div; GSYM COMPLEX_POW_INV] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `Cx(&p) cpow (Cx(&k) - Cx(&1) - Cx(&2) * s) =
    complex_zpow (Cx(&p)) (&k - &1) * inv(Cx(&p) cpow s) pow 2`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[CX_INJ; REAL_OF_NUM_EQ; PRIME_IMP_NZ]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_ZPOW_SUB; COMPLEX_ZPOW_NUM; CPOW_SUB; CPOW_N;
                 COMPLEX_MUL_2; CPOW_ADD; COMPLEX_POW_1; COMPLEX_POW_2;
                 complex_div; COMPLEX_INV_MUL] THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    MATCH_MP_TAC SERIES_HECKE_RECURRENCE THEN
    EXISTS_TAC `\r. (a:num->complex)(p EXP r)` THEN
    ASM_SIMP_TAC[EXP; EXP_1]]);;

let MODULAR_LFUNCTION_EULER_PRODUCT = prove
 (`!k f lam s.
        f IN modular_forms (&k) (group_carrier modular_group) /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!n z. ~(n = 0) /\ z IN upper_halfplane
               ==> hecke_operator n (&k) f z = lam n * f z) /\
        &k + &1 < Re s
        ==> ((\n. cproduct {p | prime p /\ p <= n}
                    (\p. inv(Cx(&1) - qcoefficient (&1) f p / Cx(&p) cpow s +
                             Cx(&p) cpow (Cx(&k) - Cx(&1) - Cx(&2) * s))))
             --> modular_lfunction k f s) sequentially`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_LFUNCTION_EULER_PRODUCT_ABSCONV THEN
  EXISTS_TAC `lam:num->complex` THEN
  ASM_SIMP_TAC[MODULAR_FORMS_LSERIES_ABSCONV] THEN
  DISJ2_TAC THEN ASM_REAL_ARITH_TAC);;

let MODULAR_LFUNCTION_EULER_PRODUCT_CUSP_FORMS = prove
 (`!k f lam s.
        f IN cusp_forms (&k) (group_carrier modular_group) /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!n z. ~(n = 0) /\ z IN upper_halfplane
               ==> hecke_operator n (&k) f z = lam n * f z) /\
        &k / &2 + &1 < Re s
        ==> ((\n. cproduct {p | prime p /\ p <= n}
                    (\p. inv(Cx(&1) - qcoefficient (&1) f p / Cx(&p) cpow s +
                             Cx(&p) cpow (Cx(&k) - Cx(&1) - Cx(&2) * s))))
             --> modular_lfunction k f s) sequentially`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_LFUNCTION_EULER_PRODUCT_ABSCONV THEN
  EXISTS_TAC `lam:num->complex` THEN
  ASM_SIMP_TAC[CUSP_FORMS_LSERIES_ABSCONV; CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  DISJ1_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_QCOEFFICIENT_0 THEN
    MAP_EVERY EXISTS_TAC [`&k:int`; `group_carrier modular_group`] THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS];
    MP_TAC(SPEC `k:num` REAL_POS) THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The L-function of the Eisenstein series E_k.                              *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LFUNCTION_EISENSTEIN_E = prove
 (`!k s. EVEN k /\ 4 <= k /\ ~(s = Cx(&1)) /\ ~(s = Cx(&k))
         ==> modular_lfunction k (eisenstein_e k) s =
             --Cx(&2 * &k / bernoulli k (&0)) *
             riemann_zeta s * riemann_zeta(s - Cx(&k) + Cx(&1))`,
  let lemma = prove
   (`!k s. EVEN k /\ 4 <= k /\ &k < Re s
           ==> modular_lfunction k (eisenstein_e k) s =
               --Cx(&2 * &k / bernoulli k (&0)) *
               riemann_zeta s * riemann_zeta(s - Cx(&k) + Cx(&1))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k - 1`; `s:complex`] DIRICHLET_SERIES_DIVISOR_SUM) THEN
    SUBGOAL_THEN `&(k - 1) = &k - &1` SUBST1_TAC THENL
     [MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[CX_SUB; COMPLEX_RING
     `s - (k - Cx(&1)) = s - k + Cx(&1)`] THEN
    STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\n. qcoefficient (&1) (eisenstein_e k) n / Cx(&n) cpow s`;
      `from 1`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_LFUNCTION_SUMS_ABSCONV THEN
      ASM_SIMP_TAC[EISENSTEIN_E_MODULAR_FORM] THEN
      MATCH_MP_TAC REAL_SUMMABLE_EQ THEN
      EXISTS_TAC
       `\n. norm(--Cx(&2 * &k / bernoulli k (&0))) *
            norm(Cx(&(divisor_sum (k - 1) n)) / Cx(&n) cpow s)` THEN
      ASM_SIMP_TAC[REAL_SUMMABLE_LMUL] THEN
      SIMP_TAC[IN_FROM; QCOEFFICIENT_EISENSTEIN_E; LE_1] THEN
      REWRITE_TAC[GSYM COMPLEX_NORM_MUL; complex_div; COMPLEX_MUL_ASSOC];
      FIRST_X_ASSUM(MP_TAC o SPEC `--Cx(&2 * &k / bernoulli k (&0))` o
        MATCH_MP SERIES_COMPLEX_LMUL) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
      SIMP_TAC[IN_FROM; QCOEFFICIENT_EISENSTEIN_E; LE_1] THEN
      REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC]]) in
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  SUBGOAL_THEN `&4 <= &k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN (:complex) DIFF {Cx(&1),Cx(&k)}
        ==> (\s. modular_lfunction k (eisenstein_e k) s -
                 --Cx(&2 * &k / bernoulli k (&0)) *
                 riemann_zeta s * riemann_zeta(s - Cx(&k) + Cx(&1))) w =
            Cx(&0)`
  MP_TAC THENL
   [MATCH_MP_TAC ANALYTIC_CONTINUATION THEN
    MAP_EVERY EXISTS_TAC [`{s | Re s > &k}`; `Cx(&k + &1)`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_DIFF THEN REWRITE_TAC[OPEN_UNIV] THEN
      MATCH_MP_TAC FINITE_IMP_CLOSED THEN
      REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
      MATCH_MP_TAC CONNECTED_OPEN_DIFF_COUNTABLE THEN
      REWRITE_TAC[DIMINDEX_2; LE_REFL; OPEN_UNIV; CONNECTED_UNIV] THEN
      MATCH_MP_TAC FINITE_IMP_COUNTABLE THEN
      REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
      MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_MODULAR_LFUNCTION THEN
        ASM_SIMP_TAC[EISENSTEIN_E_MODULAR_FORM] THEN SET_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_RIEMANN_ZETA THEN
        SET_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`\s. s - Cx(&k) + Cx(&1)`; `riemann_zeta`;
        `(:complex) DIFF {Cx(&1),Cx(&k)}`; `(:complex) DELETE Cx(&1)`]
       HOLOMORPHIC_ON_COMPOSE_GEN) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
               HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_RIEMANN_ZETA;
               IN_DELETE] THEN
      REWRITE_TAC[IN_DIFF; IN_UNIV; IN_INSERT; NOT_IN_EMPTY; IN_DELETE] THEN
      GEN_TAC THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_INSERT;
                  NOT_IN_EMPTY; real_gt] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THEN
      DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
      REWRITE_TAC[RE_CX] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[IN_DIFF; IN_UNIV; IN_INSERT; NOT_IN_EMPTY; CX_INJ] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC INTERIOR_LIMIT_POINT THEN
      SIMP_TAC[INTERIOR_OPEN; OPEN_HALFSPACE_RE_GT] THEN
      REWRITE_TAC[IN_ELIM_THM; RE_CX] THEN REAL_ARITH_TAC;
      REWRITE_TAC[IN_ELIM_THM; real_gt; COMPLEX_SUB_0] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC lemma THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `s:complex`) THEN
    ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; IN_INSERT; NOT_IN_EMPTY]]);;

(* ------------------------------------------------------------------------- *)
(* The values on the imaginary axis, with a scale, for a form on any set G   *)
(* of matrices that contains T: continuity of t |-> f(i t / c) (for every    *)
(* G), the decay of f(i t) - a(0) for t >= b > 0, and hence the              *)
(* measurability, the decay and the absolute integrability of the tail of    *)
(* the Mellin integrand.                                                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_II_CX_CONTINUOUS_GEN = prove
 (`!k G f c.
        f IN modular_forms k G /\ &0 < c
        ==> (\t. f(ii * Cx(drop t / c))) continuous_on {t | &0 < drop t}`,
  REWRITE_TAC[IN_MODULAR_FORMS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\t. (f:complex->complex)(ii * Cx(drop t / c))) =
    f o (\t. ii * Cx(drop t / c))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
    REWRITE_TAC[real_div; CX_MUL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_RMUL THEN
    MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_UPPER_HALFPLANE;
                IM_MUL_II; RE_CX] THEN
    ASM_SIMP_TAC[REAL_LT_DIV]]);;

let MODULAR_FORMS_II_CX_DECAY_GEN = prove
 (`!k G f b.
        sl2_t IN G /\ f IN modular_forms k G /\ &0 < b
        ==> ?C. !t. b <= t
                    ==> norm(f(ii * Cx t) - qcoefficient (&1) f 0) <=
                        C * exp(--(&2 * pi * t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `qcoefficient (&1) f`; `&0`; `b:real`]
   QSERIES_TAIL_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC MODULAR_FORMS_QSERIES THEN
    MAP_EVERY EXISTS_TAC [`k:int`; `G:int^2^2->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ii * Cx t`) THEN
  ASM_REWRITE_TAC[IM_MUL_II; RE_CX; NORM_NOME; REAL_DIV_1]);;

let MODULAR_FORMS_II_CX_MELLIN_TAIL = prove
 (`!k G f c.
        sl2_t IN G /\ f IN modular_forms k G /\ &0 < c
        ==> (\t. f(ii * Cx(drop t / c)) - qcoefficient (&1) f 0)
            measurable_on {t | &1 <= drop t} /\
            (?C d. &0 < d /\
                   !t. &1 <= t
                       ==> norm(f(ii * Cx(t / c)) - qcoefficient (&1) f 0) <=
                           C * exp(--(d * t)))`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_CLOSED_SUBSET THEN
    REWRITE_TAC[drop; GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE] THEN
    REWRITE_TAC[GSYM drop; real_ge] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUB THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `{t:real^1 | &0 < drop t}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORMS_II_CX_CONTINUOUS_GEN THEN ASM_MESON_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC];
    MP_TAC(ISPECL
     [`k:int`; `G:int^2^2->bool`; `f:complex->complex`; `inv c:real`]
     MODULAR_FORMS_II_CX_DECAY_GEN) THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
    DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `&2 * pi / c`] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH; PI_POS] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t / c:real`) THEN ANTS_TAC THENL
     [REWRITE_TAC[real_div] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN
      REAL_ARITH_TAC]]);;

let ABSOLUTELY_INTEGRABLE_MODULAR_FORMS_MELLIN_TAIL = prove
 (`!k G f c w.
        sl2_t IN G /\ f IN modular_forms k G /\ &0 < c
        ==> (\t. Cx(drop t) cpow w *
                 (f(ii * Cx(drop t / c)) - qcoefficient (&1) f 0))
            absolutely_integrable_on {t | &1 <= drop t}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULAR_FORMS_II_CX_MELLIN_TAIL) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`\t. (f:complex->complex)(ii * Cx(t / c)) - qcoefficient (&1) f 0`;
    `C:real`; `d:real`; `w:complex`] ABSOLUTELY_INTEGRABLE_MELLIN_TAIL) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Dirichlet series and q-series of a sequence a. If the Dirichlet series of *)
(* a converges absolutely somewhere, or a(m) is O(m^c), the q-series of a    *)
(* converges on the upper half-plane, and its sum is holomorphic there with  *)
(* the q-coefficients a; if a(m) is O(m^e), e >= 0, the sum differs from     *)
(* a(0) by O(Im(z)^-(e+1)).                                                  *)
(* ------------------------------------------------------------------------- *)

let SUMMABLE_QSERIES_DIRICHLET_ABSCONV = prove
 (`!h a:num->complex c z.
        &0 < h /\
        real_summable (from 1) (\m. norm(a m / Cx(&m) cpow Cx c)) /\
        &0 < Im z
        ==> summable (from 0) (\m. a m * nome h z pow m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUMMABLE_FROM_ELSEWHERE THEN
  EXISTS_TAC `1` THEN MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN
  MP_TAC(ISPECL
   [`a:num->complex`; `\m:num. &m`; `from 1`; `max c (&1)`;
    `&2 * pi * Im z / h`] REAL_SUMMABLE_EXP_SERIES) THEN
  REWRITE_TAC[IN_FROM] THEN ANTS_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> 1 <= n`] THEN
    REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; PI_POS; REAL_OF_NUM_LT; ARITH];
      MP_TAC(ISPECL [`a:num->complex`; `Cx c`; `Cx(max c (&1))`]
        REAL_SUMMABLE_DIRICHLET_SERIES_MONO) THEN
      ASM_REWRITE_TAC[RE_CX] THEN
      ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_SUMMABLE_EQ) THEN
      SIMP_TAC[IN_FROM; COMPLEX_NORM_DIV; NORM_CPOW_REAL; REAL_CX; RE_CX;
               REAL_OF_NUM_LT; LE_1; rpow]];
    REWRITE_TAC[REAL_SUMMABLE; o_DEF] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `m:num` THEN AP_TERM_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; NORM_NOME;
                GSYM REAL_EXP_N] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC]);;

let QSERIES_RPOW_BOUND = prove
 (`!h a:num->complex C c.
        &0 < h /\ (!m. 1 <= m ==> norm(a m) <= C * &m rpow c)
        ==> (!z. &0 < Im z
                 ==> summable (from 0) (\m. a m * nome h z pow m)) /\
            (\z. infsum (from 0) (\m. a m * nome h z pow m)) holomorphic_on
            {z | &0 < Im z} /\
            qcoefficient h (\z. infsum (from 0) (\m. a m * nome h z pow m)) =
            a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUMMABLE_QSERIES_DIRICHLET_ABSCONV THEN
    EXISTS_TAC `c + &2` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_SUMMABLE_DIRICHLET_SERIES_BOUND THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `c:real`] THEN
    ASM_REWRITE_TAC[RE_CX] THEN REAL_ARITH_TAC;
    REWRITE_TAC[GSYM SUMS_INFSUM] THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC QSERIES_IMP_HOLOMORPHIC THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `a:num->complex`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC `&0` THEN
      ASM_REWRITE_TAC[]]]);;

let QSERIES_RPOW_GROWTH = prove
 (`!h a f C e.
        &0 < h /\ &0 <= e /\
        (!m. 1 <= m ==> norm(a m) <= C * &m rpow e) /\
        (!z. &0 < Im z ==> ((\m. a m * nome h z pow m) sums f z) (from 0))
        ==> ?K. &0 <= K /\
                !z. &0 < Im z
                    ==> norm(f z - a 0) <= K * inv(Im z) rpow (e + &1)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `abs C * e rpow e * (h / pi) rpow (e + &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; PI_POS];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ABBREV_TAC `u = pi * Im z / h` THEN
  SUBGOAL_THEN `&0 < u` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[PI_POS; REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(nome h z) = exp(--u) pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[NORM_NOME; GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN
    EXPAND_TAC "u" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] SUMS_OFFSET)) THEN
  ASM_REWRITE_TAC[ARITH; NUMSEG_SING; VSUM_SING; complex_pow;
                  COMPLEX_MUL_RID] THEN
  DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `abs C * e rpow e * inv u rpow e *
    (exp(--u) pow 1 / (&1 - exp(--u)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SERIES_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`\m. (a:num->complex) m * nome h z pow m`;
      `\m. abs C * e rpow e * inv u rpow e * exp(--u) pow m`;
      `from 1`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_SUMS] THEN
      REPEAT(MATCH_MP_TAC REAL_SERIES_LMUL) THEN
      MATCH_MP_TAC REAL_SUMS_GP THEN REWRITE_TAC[REAL_ABS_EXP] THEN
      ONCE_REWRITE_TAC[GSYM REAL_EXP_0] THEN
      REWRITE_TAC[REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
    SUBGOAL_THEN `norm((a:num->complex) m) <= abs C * &m rpow e`
    ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `C * &m rpow e` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
      MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&m rpow e <= (e rpow e * exp(&m * u)) * inv u rpow e`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `&m rpow e = (&m * u) rpow e * inv u rpow e`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM RPOW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        UNDISCH_TAC `&0 < u` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_LE_EXP THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE];
        MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(exp(--u) pow 2) pow m = exp(--u) pow m * exp(--u) pow m /\
      exp(&m * u) * exp(--u) pow m = &1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[REAL_POW_POW; GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN
        ARITH_TAC;
        REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_ADD] THEN
        REWRITE_TAC[REAL_ARITH `n * u + n * --u = &0`; REAL_EXP_0]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
     `(abs C * ((e rpow e * exp(&m * u)) * inv u rpow e)) *
      (exp(--u) pow m * exp(--u) pow m)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_EXP_POS_LE] THEN
      TRANS_TAC REAL_LE_TRANS `abs C * &m rpow e` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      UNDISCH_TAC `exp(&m * u) * exp(--u) pow m = &1` THEN
      CONV_TAC REAL_RING];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_1; GSYM REAL_MUL_ASSOC] THEN
  SUBGOAL_THEN
   `(h / pi) rpow (e + &1) * inv(Im z) rpow (e + &1) =
    inv u rpow e * inv u`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RPOW_MUL] THEN
    SUBGOAL_THEN `h / pi * inv(Im z) = inv u` SUBST1_TAC THENL
     [EXPAND_TAC "u" THEN MP_TAC PI_POS THEN
      UNDISCH_TAC `&0 < h` THEN UNDISCH_TAC `&0 < Im z` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < inv u` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_ADD] THEN REWRITE_TAC[RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC `u:real` REAL_EXP_LE_X) THEN
  SUBGOAL_THEN `exp(--u) * exp u = &1` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_ADD_LINV; REAL_EXP_0]; ALL_TAC] THEN
  UNDISCH_TAC `&0 < u` THEN
  SPEC_TAC(`exp(--u)`,`r:real`) THEN SPEC_TAC(`exp u`,`x:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(x - &1 = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `r / (&1 - r) = inv(x - &1)` SUBST1_TAC THENL
   [UNDISCH_TAC `r * x = &1` THEN UNDISCH_TAC `~(x - &1 = &0)` THEN
    CONV_TAC REAL_FIELD;
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]);;
