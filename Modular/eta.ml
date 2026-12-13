(* ========================================================================= *)
(* The Dedekind eta function and its transformation law under the modular    *)
(* group.                                                                    *)
(*                                                                           *)
(*   modular_eta_log z =                                                     *)
(*     Cx pi * ii * z / Cx(&12) +                                            *)
(*     infsum (from 1) (\n. clog(Cx(&1) - nome (&1) z pow n))                *)
(*   modular_eta z = cexp(modular_eta_log z)                                 *)
(*                                                                           *)
(* The two definitions and the first properties of eta stand in              *)
(* Modular/discriminant.ml, where the discriminant is defined as the 24th    *)
(* power of eta: for z in the upper half-plane, with q = exp(2 pi i z),      *)
(*   eta(z) = exp(pi i z / 12) prod_{n >= 1} (1 - q^n)                       *)
(* in terms of Euler's function (MODULAR_ETA_EULER_FUNCTION; here            *)
(* MODULAR_ETA_NOME, with nome (&24) z = exp(pi i z / 12)); eta has no zero  *)
(* at any complex number (MODULAR_ETA_NONZERO) and eta(z)^24 is the          *)
(* discriminant (MODULAR_ETA_POW_24). The eta function is defined as the     *)
(* exponential of modular_eta_log, and not as the product itself, so that    *)
(* it has no zero anywhere: the product converges only in the upper          *)
(* half-plane, and at a rational real point, where q is a root of unity,     *)
(* the partial products vanish from some index on. So modular_eta_log is a   *)
(* logarithm of eta everywhere (CEXP_MODULAR_ETA_LOG), and it is             *)
(* holomorphic on the upper half-plane.                                      *)
(*                                                                           *)
(* Main results. Here z is in the upper half-plane, g is a matrix of the     *)
(* modular group with the rows (a,b) and (c,d), g z = fractional_linear g z, *)
(* c z + d = automorphy_factor g z, s(d,c) is the Dedekind sum               *)
(* dedekind_sum d c of Library/dedekind_sums.ml, and csqrt and clog are the  *)
(* principal square root and logarithm.                                      *)
(*   HOLOMORPHIC_ON_MODULAR_ETA: eta is holomorphic.                         *)
(*   HAS_COMPLEX_DERIVATIVE_MODULAR_ETA,                                     *)
(*   HAS_COMPLEX_DERIVATIVE_MODULAR_ETA_LOG: the derivative of eta is        *)
(*     (pi i / 12) E_2(z) eta(z), and that of its logarithm is               *)
(*     (pi i / 12) E_2(z), where E_2 = eisenstein_e 2.                       *)
(*   EULER_FUNCTION_INTEGER_SERIES, MODULAR_ETA_QSERIES: Euler's function is *)
(*     the sum of a power series with integer coefficients a(n), a(0) = 1,   *)
(*     on the unit disc, so that eta(z) is the sum of the                    *)
(*     a(n) nome (&24) z pow (24 n + 1). LIM_MODULAR_ETA,                    *)
(*     LIM_MODULAR_ETA_DIV_NOME: eta(z) tends to 0 and eta(z) / nome (&24) z *)
(*     to 1 at +i oo.                                                        *)
(*   MODULAR_ETA_ADD_1, MODULAR_ETA_ADD_INT: eta(z + 1) = exp(pi i / 12)     *)
(*     eta(z), and eta(z + n) = exp(pi i n / 12) eta(z) for every integer n. *)
(*   MODULAR_ETA_INVERSION: eta(-1/z) = csqrt(-i z) eta(z).                  *)
(*   MODULAR_ETA_FRACTIONAL_LINEAR (Dedekind's functional equation): if      *)
(*     c > 0 then                                                            *)
(*       eta(g z) = exp(pi i Phi(g) / 12) csqrt(-i (c z + d)) eta(z)         *)
(*     with Rademacher's function Phi(g) = (a + d) / c - 12 s(d,c).          *)
(*     MODULAR_ETA_LOG_FRACTIONAL_LINEAR is its logarithmic form             *)
(*       log eta(g z) =                                                      *)
(*       log eta(z) + clog(-i (c z + d)) / 2 + pi i Phi(g) / 12              *)
(*     for the logarithm modular_eta_log, with MODULAR_ETA_LOG_ADD_INT and   *)
(*     MODULAR_ETA_LOG_INVERSION for translations and the inversion.         *)
(*   MODULAR_ETA_FRACTIONAL_LINEAR_ZERO, MODULAR_ETA_FRACTIONAL_LINEAR_NEG:  *)
(*     the other matrices. If c = 0 then g z = z + b d and                   *)
(*     eta(g z) = exp(pi i b d / 12) eta(z), and if c < 0 then               *)
(*       eta(g z) = exp(pi i ((a + d) / c + 12 s(d,-c)) / 12)                *)
(*                  csqrt(i (c z + d)) eta(z);                               *)
(*     MODULAR_ETA_LOG_FRACTIONAL_LINEAR_ZERO and                            *)
(*     MODULAR_ETA_LOG_FRACTIONAL_LINEAR_NEG are the logarithmic forms.      *)
(*   INTEGER_RADEMACHER_PHI, MODULAR_ETA_MULTIPLIER_POW_24: Phi(g) is an     *)
(*     integer, so the factor exp(pi i Phi(g) / 12) is a 24th root of unity. *)
(*   RADEMACHER_PHI_MUL, RADEMACHER_PHI_MUL_NEG: if the lower left entries   *)
(*     of g and h are positive, then Phi(g h) = Phi(g) + Phi(h) - 3 if that  *)
(*     of g h is positive, and Phi(-(g h)) = Phi(g) + Phi(h) + 3 if it is    *)
(*     negative.                                                             *)
(*   MODULAR_ETA_POW_2_FRACTIONAL_LINEAR: for every g there is a 12th root   *)
(*     of unity e such that eta(g z)^2 = e (c z + d) eta(z)^2 for all z;     *)
(*     hence MODULAR_ETA_FRACTIONAL_LINEAR_POW_24,                           *)
(*     eta(g z)^24 = (c z + d)^12 eta(z)^24, the law of the discriminant.    *)
(*   MODULAR_ETA_POW_8_FRACTIONAL_LINEAR: for every g,                       *)
(*       eta(g z)^8 = exp(2 pi i ((a + d) c - b d (c^2 - 1)) / 3)            *)
(*                    (c z + d)^4 eta(z)^8.                                  *)
(*   MODULAR_ETA_POW_3_FRACTIONAL_LINEAR,                                    *)
(*   MODULAR_ETA_POW_3_MULTIPLIER_POW_8: for c > 0 the third power of eta    *)
(*     has the multiplier exp(pi i Phi(g) / 4), an 8th root of unity.        *)
(*   MODULAR_ETA_FRACTIONAL_LINEAR_JACOBI (Petersson's formula): if c > 0 is *)
(*     odd then                                                              *)
(*       eta(g z) = (d/c) exp(pi i ((a + d) c - b d (c^2 - 1) - 3 c) / 12)   *)
(*                  csqrt(c z + d) eta(z)                                    *)
(*     with the Jacobi symbol (d/c) = int_jacobi(d,c).                       *)
(*                                                                           *)
(* Method. The 24th power of eta is the discriminant, which gives the        *)
(* derivative of eta and of its logarithm. By the law of E_2                 *)
(* (EISENSTEIN_E_2_INVERSION in Modular/eisenstein.ml) the two sides of the  *)
(* logarithmic law for the inversion have the same derivative, and they      *)
(* agree at z = i. A matrix with c > 1 is the product of a matrix with a     *)
(* smaller positive lower left entry, the inversion and a translation; this  *)
(* gives the logarithmic law by induction on c (RADEMACHER_PHI_INDUCT),      *)
(* where the constants are added up by Rademacher's step formula             *)
(* (RADEMACHER_PHI_STEP, a form of the reciprocity law of the Dedekind sums) *)
(* and the logarithms of the automorphy factors by CLOG_ADD_RE_POS_NEG_II.   *)
(* Dedekind's functional equation is the exponential of the logarithmic law. *)
(* The composition law of Phi follows from the logarithmic law at the point  *)
(* i, and the formulas for the 8th power and for odd c from the congruences  *)
(* of Phi modulo 3 and modulo 8 (RADEMACHER_PHI_CONG_3,                      *)
(* RADEMACHER_PHI_CONG_8).                                                   *)
(* ========================================================================= *)

needs "Modular/discriminant.ml";;
needs "Library/dedekind_sums.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Euler's function is the sum of a power series with integer coefficients   *)
(* on the unit disc. The partial products are polynomials with integer       *)
(* coefficients, and the n-th of them differs from Euler's function by       *)
(* O(q^(n+1)), so that its coefficients up to q^n are those of Euler's       *)
(* function (QSERIES_BOUNDED_DIV_NOME_POW, for the series in the nome).      *)
(* ------------------------------------------------------------------------- *)

let EULER_FUNCTION_PARTIAL_PRODUCT_BOUND = prove
 (`!q n. norm q <= &1 / &2
         ==> norm(euler_function q -
                  cproduct (1..n) (\m. Cx(&1) - q pow m)) <=
             &2 * exp(&1) * norm q pow (n + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `norm(q:complex) < &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `r = norm(q:complex)` THEN
  SUBGOAL_THEN `&0 <= r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. sum(1..k) (\i. r pow i) <= &1 - r pow k` ASSUME_TAC THENL
   [INDUCT_TAC THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH; real_pow;
                ARITH_RULE `1 <= SUC k`] THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `s <= &1 - p /\ &0 <= (&1 - &2 * r) * p
      ==> s + r * p <= &1 - r * p`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_POW_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. norm(cproduct (1..k) (\m. Cx(&1) - q pow m)) <= exp(&1)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NORM_CPRODUCT_LE_EXP o
      lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= (z:real)`) THEN
    REWRITE_TAC[REAL_EXP_MONO_LE; NORM_NEG; COMPLEX_NORM_POW;
                COMPLEX_RING `(Cx(&1) - w) - Cx(&1) = --w`] THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= p ==> s <= &1 - p ==> s <= &1`) THEN
    ASM_SIMP_TAC[REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. norm(cproduct (1..n + k) (\m. Cx(&1) - q pow m) -
             cproduct (1..n) (\m. Cx(&1) - q pow m)) <=
        exp(&1) * r pow (n + 1) * (&2 - &2 * r pow k)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES; VECTOR_SUB_REFL; NORM_0; real_pow] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES; CPRODUCT_CLAUSES_NUMSEG;
                ARITH_RULE `1 <= SUC k`] THEN
    REWRITE_TAC[COMPLEX_RING
     `a * (Cx(&1) - t) - b:complex = (a - b) - a * t`] THEN
    MATCH_MP_TAC(NORM_ARITH
     `!a b. norm(x:complex) <= a /\ norm(y:complex) <= b /\ a + b <= c
            ==> norm(x - y) <= c`) THEN
    MAP_EVERY EXISTS_TAC
     [`exp(&1) * r pow (n + 1) * (&2 - &2 * r pow k)`;
      `exp(&1) * r pow (SUC(n + k))`] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE];
      REWRITE_TAC[real_pow; REAL_POW_ADD; REAL_POW_1] THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= e * p * r * x * (&1 - &2 * r)
        ==> e * (p * r) * (&2 - &2 * x) + e * r * p * x <=
            e * (p * r) * (&2 - &2 * r * x)`) THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
  EXISTS_TAC
   `\k. cproduct (1..k) (\m. Cx(&1) - q pow m) -
        cproduct (1..n) (\m. Cx(&1) - q pow m)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST] THEN
    MATCH_MP_TAC EULER_FUNCTION_PRODUCT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `n:num` THEN
    X_GEN_TAC `m:num` THEN REWRITE_TAC[LE_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= e * p * x
      ==> a <= e * p * (&2 - &2 * x) ==> a <= &2 * e * p`) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_EXP_POS_LE]]);;

let EULER_FUNCTION_INTEGER_SERIES = prove
 (`?a. (!n. integer(a n)) /\ a 0 = &1 /\
       !q. norm q < &1
           ==> ((\n. Cx(a n) * q pow n) sums euler_function q) (from 0)`,
  let lemma = prove
   (`!m. ?a. (!n. integer(a n)) /\
             !z. &0 < Im z
                 ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                      cproduct (1..m) (\k. Cx(&1) - nome (&1) z pow k))
                     (from 0)`,
    INDUCT_TAC THEN
    REWRITE_TAC[CPRODUCT_CLAUSES_NUMSEG; ARITH; ARITH_RULE `1 <= SUC m`] THENL
     [MATCH_MP_TAC INTEGER_QSERIES_CONST THEN REWRITE_TAC[INTEGER_CLOSED];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGER_QSERIES_MUL THEN ASM_REWRITE_TAC[REAL_LT_01] THEN
    MATCH_MP_TAC INTEGER_QSERIES_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC INTEGER_QSERIES_CONST THEN REWRITE_TAC[INTEGER_CLOSED];
      EXISTS_TAC `\n. if n = SUC m then &1 else &0` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[INTEGER_CLOSED];
        REPEAT STRIP_TAC THEN
        REWRITE_TAC[MESON[]
         `Cx(if p then &1 else &0) = if p then Cx(&1) else Cx(&0)`] THEN
        REWRITE_TAC[QSERIES_NOME_POW]]]) in
  ABBREV_TAC
   `c = \n. higher_complex_derivative n euler_function (Cx(&0)) /
            Cx(&(FACT n))` THEN
  SUBGOAL_THEN
   `!q. norm q < &1
        ==> ((\n. c n * q pow n) sums euler_function q) (from 0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`euler_function`; `Cx(&0)`; `q:complex`; `&1`]
      HOLOMORPHIC_POWER_SERIES) THEN
    ASM_REWRITE_TAC[HOLOMORPHIC_ON_EULER_FUNCTION; COMPLEX_IN_BALL_0;
                    COMPLEX_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ?x. integer x /\ (c:num->complex) n = Cx x` MP_TAC THENL
   [X_GEN_TAC `m:num` THEN
    X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC (SPEC `m:num` lemma) THEN
    EXISTS_TAC `(a:num->real) m` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`&1`;
      `\z. euler_function(nome (&1) z) -
           cproduct (1..m) (\k. Cx(&1) - nome (&1) z pow k)`;
      `\n. (c:num->complex) n - Cx(a n)`; `&0`; `m + 1`]
     QSERIES_BOUNDED_DIV_NOME_POW) THEN
    REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN MATCH_MP_TAC SERIES_SUB THEN
        ASM_SIMP_TAC[NORM_NOME_LT_1; REAL_LT_01];
        EXISTS_TAC `&2 * exp(&1)` THEN
        MP_TAC(BETA_RULE(ISPECL
         [`&1`;
          `\q. norm((euler_function q -
                     cproduct (1..m) (\k. Cx(&1) - q pow k)) /
                    q pow (m + 1)) <= &2 * exp(&1)`]
         EVENTUALLY_AT_IM_POSINFINITY_NOME)) THEN
        REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `&1 / &2` THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN X_GEN_TAC `q:complex` THEN
        REWRITE_TAC[dist; COMPLEX_SUB_RZERO] THEN STRIP_TAC THEN
        REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW] THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_POW_LT] THEN
        REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
        MATCH_MP_TAC EULER_FUNCTION_PARTIAL_PRODUCT_BOUND THEN
        ASM_REAL_ARITH_TAC];
      DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
      REWRITE_TAC[ARITH_RULE `m < m + 1`; COMPLEX_SUB_0]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:num->real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM CX_INJ] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o SPEC `0`) THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[higher_complex_derivative; FACT; COMPLEX_DIV_1;
                EULER_FUNCTION_0];
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The eta function: the derivative, the expansion in powers of the nome     *)
(* and the behaviour at +i oo.                                               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_ETA_NOME = prove
 (`!z. &0 < Im z
       ==> modular_eta z = nome (&24) z * euler_function(nome (&1) z)`,
  SIMP_TAC[MODULAR_ETA_EULER_FUNCTION] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[nome] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

let COMPLEX_DIFFERENTIABLE_AT_MODULAR_ETA_LOG = prove
 (`!z. &0 < Im z ==> modular_eta_log complex_differentiable at z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_eta_log =
    \z. Cx pi * ii * z / Cx(&12) +
        ((\q. infsum (from 1) (\n. clog(Cx(&1) - q pow n))) o nome (&1)) z`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; modular_eta_log; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. Cx pi * ii * z / Cx(&12)`;
    `(\q. infsum (from 1) (\n. clog(Cx(&1) - q pow n))) o nome (&1)`;
    `at(z:complex)`] COMPLEX_DIFFERENTIABLE_ADD) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [COMPLEX_DIFFERENTIABLE_TAC;
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_COMPOSE_AT THEN
    REWRITE_TAC[COMPLEX_DIFFERENTIABLE_AT_NOME; complex_differentiable] THEN
    MP_TAC(SPEC `nome (&1) z` EULER_FUNCTION_LOG_SERIES) THEN
    ASM_SIMP_TAC[NORM_NOME_LT_1; REAL_LT_01] THEN MESON_TAC[]]);;

let COMPLEX_DIFFERENTIABLE_AT_MODULAR_ETA = prove
 (`!z. &0 < Im z ==> modular_eta complex_differentiable at z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `modular_eta = cexp o modular_eta_log` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; modular_eta; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_COMPOSE_AT THEN
  ASM_SIMP_TAC[COMPLEX_DIFFERENTIABLE_AT_MODULAR_ETA_LOG;
               COMPLEX_DIFFERENTIABLE_AT_CEXP]);;

let HAS_COMPLEX_DERIVATIVE_MODULAR_ETA = prove
 (`!z. &0 < Im z
       ==> (modular_eta has_complex_derivative
            Cx pi * ii / Cx(&12) * eisenstein_e 2 z * modular_eta z) (at z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_DIFFERENTIABLE_AT_MODULAR_ETA) THEN
  REWRITE_TAC[complex_differentiable] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:complex`) THEN
  SUBGOAL_THEN
   `d = Cx pi * ii / Cx(&12) * eisenstein_e 2 z * modular_eta z`
   (fun th -> ASM_REWRITE_TAC[SYM th]) THEN
  MP_TAC(ISPECL [`modular_eta`; `d:complex`; `z:complex`; `24`]
    HAS_COMPLEX_DERIVATIVE_POW_AT) THEN
  ASM_REWRITE_TAC[MODULAR_ETA_POW_24; ETA_AX] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP HAS_COMPLEX_DERIVATIVE_MODULAR_DISCRIMINANT) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  REWRITE_TAC[GSYM MODULAR_ETA_POW_24] THEN
  MP_TAC(SPEC `z:complex` MODULAR_ETA_NONZERO) THEN
  SUBST1_TAC(SYM(NUM_REDUCE_CONV `SUC 23`)) THEN
  REWRITE_TAC[complex_pow] THEN
  MP_TAC(ISPECL [`modular_eta z`; `23`] COMPLEX_POW_EQ_0) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_FIELD);;

let HOLOMORPHIC_ON_MODULAR_ETA = prove
 (`modular_eta holomorphic_on upper_halfplane`,
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UPPER_HALFPLANE; IN_UPPER_HALFPLANE] THEN
  MESON_TAC[HAS_COMPLEX_DERIVATIVE_MODULAR_ETA]);;

let MODULAR_ETA_QSERIES = prove
 (`?a. (!n. integer(a n)) /\ a 0 = &1 /\
       !z. &0 < Im z
           ==> ((\n. Cx(a n) * nome (&24) z pow (24 * n + 1)) sums
                modular_eta z) (from 0)`,
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC
    EULER_FUNCTION_INTEGER_SERIES THEN
  EXISTS_TAC `a:num->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MODULAR_ETA_NOME; COMPLEX_POW_ADD; COMPLEX_POW_1;
               GSYM COMPLEX_POW_POW] THEN
  SIMP_TAC[NOME_POW_NUM; ARITH_EQ] THEN
  ONCE_REWRITE_TAC[COMPLEX_RING `a * x * q:complex = q * a * x`] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[NORM_NOME_LT_1; REAL_LT_01]);;

let LIM_MODULAR_ETA_DIV_NOME = prove
 (`((\z. modular_eta z / nome (&24) z) --> Cx(&1)) at_im_posinfinity`,
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\z. euler_function(nome (&1) z)` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY_LT] THEN EXISTS_TAC `&0` THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MODULAR_ETA_NOME] THEN
    MP_TAC(SPECL [`&24`; `z:complex`] NOME_NZ) THEN CONV_TAC COMPLEX_FIELD;
    MP_TAC(ISPECL [`&1`; `euler_function`; `Cx(&1)`]
      LIM_AT_IM_POSINFINITY_NOME) THEN
    REWRITE_TAC[REAL_LT_01; LIM_EULER_FUNCTION_AT_ZERO]]);;

let LIM_MODULAR_ETA = prove
 (`(modular_eta --> Cx(&0)) at_im_posinfinity`,
  MP_TAC(ISPECL
   [`at_im_posinfinity`; `nome (&24)`; `\z. modular_eta z / nome (&24) z`;
    `Cx(&0)`; `Cx(&1)`] LIM_COMPLEX_MUL) THEN
  SIMP_TAC[LIM_MODULAR_ETA_DIV_NOME; LIM_NOME_AT_IM_POSINFINITY;
           REAL_OF_NUM_LT; ARITH; COMPLEX_MUL_LZERO] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
  MP_TAC(SPECL [`&24`; `z:complex`] NOME_NZ) THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* A holomorphic logarithm of the eta function on the upper half-plane.      *)
(* ------------------------------------------------------------------------- *)

let CEXP_MODULAR_ETA_LOG = prove
 (`!z. cexp(modular_eta_log z) = modular_eta z`,
  REWRITE_TAC[modular_eta]);;

let HAS_COMPLEX_DERIVATIVE_MODULAR_ETA_LOG = prove
 (`!z. &0 < Im z
       ==> (modular_eta_log has_complex_derivative
            Cx pi * ii / Cx(&12) * eisenstein_e 2 z) (at z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP COMPLEX_DIFFERENTIABLE_AT_MODULAR_ETA_LOG) THEN
  REWRITE_TAC[complex_differentiable] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:complex`) THEN
  SUBGOAL_THEN `d = Cx pi * ii / Cx(&12) * eisenstein_e 2 z`
   (fun th -> ASM_REWRITE_TAC[SYM th]) THEN
  MP_TAC(ISPECL
   [`modular_eta_log`; `cexp`; `d:complex`; `cexp(modular_eta_log z)`;
    `z:complex`] COMPLEX_DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CEXP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`cexp o modular_eta_log`; `modular_eta`; `cexp(modular_eta_log z) * d`;
    `upper_halfplane`; `z:complex`]
   HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; IN_UPPER_HALFPLANE; o_THM] THEN
    SIMP_TAC[CEXP_MODULAR_ETA_LOG];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_MODULAR_ETA) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  ASM_SIMP_TAC[CEXP_MODULAR_ETA_LOG] THEN
  MP_TAC(SPEC `z:complex` MODULAR_ETA_NONZERO) THEN
  CONV_TAC COMPLEX_FIELD);;

let HOLOMORPHIC_ON_MODULAR_ETA_LOG = prove
 (`modular_eta_log holomorphic_on upper_halfplane`,
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UPPER_HALFPLANE; IN_UPPER_HALFPLANE] THEN
  MESON_TAC[HAS_COMPLEX_DERIVATIVE_MODULAR_ETA_LOG]);;

(* ------------------------------------------------------------------------- *)
(* Translations by integers.                                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_ETA_LOG_ADD_INT = prove
 (`!z n. modular_eta_log(z + Cx(real_of_int n)) =
         modular_eta_log z + Cx pi * ii / Cx(&12) * Cx(real_of_int n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_eta_log] THEN
  MP_TAC(SPECL [`&1`; `z:complex`; `real_of_int n`]
    NOME_ADD_INTEGER_PERIOD) THEN
  REWRITE_TAC[REAL_MUL_RID; INTEGER_REAL_OF_INT; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_FIELD);;

let MODULAR_ETA_ADD_INT = prove
 (`!z n. modular_eta(z + Cx(real_of_int n)) =
         cexp(Cx pi * ii / Cx(&12) * Cx(real_of_int n)) * modular_eta z`,
  REWRITE_TAC[modular_eta; MODULAR_ETA_LOG_ADD_INT; CEXP_ADD;
              COMPLEX_MUL_AC]);;

let MODULAR_ETA_LOG_ADD_1 = prove
 (`!z. modular_eta_log(z + Cx(&1)) =
       modular_eta_log z + Cx pi * ii / Cx(&12)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`z:complex`; `&1:int`] MODULAR_ETA_LOG_ADD_INT) THEN
  REWRITE_TAC[int_of_num_th; COMPLEX_MUL_RID]);;

let MODULAR_ETA_ADD_1 = prove
 (`!z. modular_eta(z + Cx(&1)) =
       cexp(Cx pi * ii / Cx(&12)) * modular_eta z`,
  GEN_TAC THEN MP_TAC(SPECL [`z:complex`; `&1:int`] MODULAR_ETA_ADD_INT) THEN
  REWRITE_TAC[int_of_num_th; COMPLEX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The inversion z |-> -1/z. The difference of the two sides of the          *)
(* logarithmic law has the derivative 0 by the law of E_2, and it is 0 at    *)
(* z = i.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_ETA_LOG_INVERSION = prove
 (`!z. &0 < Im z
       ==> modular_eta_log(--inv z) =
           modular_eta_log z + clog(--ii * z) / Cx(&2)`,
  SUBGOAL_THEN
   `?c. !z. z IN upper_halfplane
            ==> modular_eta_log(--inv z) -
                (modular_eta_log z + clog(--ii * z) / Cx(&2)) = c`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_CONSTANT THEN
    REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE;
                IN_UPPER_HALFPLANE] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(z = Cx(&0)) /\ &0 < Im(--inv z)` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IM_NEG; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0] THEN
      DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
      REWRITE_TAC[IM_CX; REAL_LT_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\z. modular_eta_log(--inv z)`;
      `(Cx pi * ii / Cx(&12) * eisenstein_e 2 (--inv z)) * inv(z pow 2)`;
      `\z. modular_eta_log z + clog(--ii * z) / Cx(&2)`;
      `Cx pi * ii / Cx(&12) * eisenstein_e 2 z + inv(Cx(&2) * z)`;
      `at(z:complex)`] HAS_COMPLEX_DERIVATIVE_SUB) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`\z:complex. --inv z`; `modular_eta_log`; `inv(z pow 2):complex`;
          `Cx pi * ii / Cx(&12) * eisenstein_e 2 (--inv z)`; `z:complex`]
         COMPLEX_DIFF_CHAIN_AT) THEN
        ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_MODULAR_ETA_LOG; o_DEF] THEN
        DISCH_THEN MATCH_MP_TAC THEN COMPLEX_DIFF_TAC THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(z = Cx(&0))` THEN
        CONV_TAC COMPLEX_FIELD;
        MP_TAC(ISPECL
         [`modular_eta_log`; `Cx pi * ii / Cx(&12) * eisenstein_e 2 z`;
          `\z. clog(--ii * z) / Cx(&2)`; `inv(Cx(&2) * z)`; `at(z:complex)`]
         HAS_COMPLEX_DERIVATIVE_ADD) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_MODULAR_ETA_LOG] THEN
        COMPLEX_DIFF_TAC THEN
        REWRITE_TAC[COMPLEX_MUL_LNEG; RE_NEG; RE_MUL_II; REAL_NEG_NEG] THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(z = Cx(&0))` THEN
        MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `d = d' ==> (f has_complex_derivative d) net
                 ==> (f has_complex_derivative d') net`) THEN
    ASM_SIMP_TAC[EISENSTEIN_E_2_INVERSION] THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN
    MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
  SUBGOAL_THEN `c = Cx(&0)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ii`) THEN
    REWRITE_TAC[IM_II; REAL_LT_01; COMPLEX_INV_II; COMPLEX_NEG_NEG] THEN
    REWRITE_TAC[COMPLEX_RING `--ii * ii = --(ii pow 2)`; COMPLEX_POW_II_2;
                COMPLEX_NEG_NEG; CLOG_1] THEN
    CONV_TAC COMPLEX_FIELD;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING]);;

let MODULAR_ETA_INVERSION = prove
 (`!z. &0 < Im z
       ==> modular_eta(--inv z) = csqrt(--ii * z) * modular_eta z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Im(--inv z)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IM_NEG; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(--ii * z = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[COMPLEX_MUL_LNEG; RE_NEG; RE_MUL_II; RE_CX; REAL_NEG_NEG] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `--inv z` CEXP_MODULAR_ETA_LOG) THEN
  MP_TAC(SPEC `z:complex` CEXP_MODULAR_ETA_LOG) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[MODULAR_ETA_LOG_INVERSION; CSQRT_CEXP_CLOG; CEXP_ADD] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Dedekind's functional equation in logarithmic form, for the matrices of   *)
(* the modular group with a positive lower left entry c: by induction on c   *)
(* with Rademacher's step formula (RADEMACHER_PHI_INDUCT), since the matrix  *)
(* with the rows (a,b), (c,d), d = q c - r, is the product of the matrix     *)
(* with the rows (q a - b,a), (r,c) and z |-> -1 / (z + q). The principal    *)
(* logarithms of the automorphy factors are added up by the first of two     *)
(* lemmas: if u, v and w have positive real parts and u v = -i w (or         *)
(* u v = i w), then clog u + clog v = clog w - pi i / 2 (or + pi i / 2).     *)
(* ------------------------------------------------------------------------- *)

let CLOG_ADD_RE_POS_NEG_II = prove
 (`!u v w. &0 < Re u /\ &0 < Re v /\ &0 < Re w /\ u * v = --ii * w
           ==> clog u + clog v = clog w - Cx pi * ii / Cx(&2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(u = Cx(&0)) /\ ~(v = Cx(&0)) /\ ~(w = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RE_CX]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(Im(clog u)) < pi / &2 /\ abs(Im(clog v)) < pi / &2 /\
    abs(Im(clog w)) < pi / &2`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RE_CLOG_POS_LT_IMP]; ALL_TAC] THEN
  ASSUME_TAC PI_POS THEN
  SUBGOAL_THEN `clog u + clog v = clog(u * v)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CLOG_MUL_SIMPLE THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `clog(--ii * w) = clog(--ii) + clog w` SUBST1_TAC THENL
   [MATCH_MP_TAC CLOG_MUL_SIMPLE THEN
    ASM_REWRITE_TAC[CLOG_NEG_II; COMPLEX_MUL_LNEG; IM_NEG; IM_MUL_II; RE_CX;
                    COMPLEX_NEG_EQ_0; II_NZ] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[CLOG_NEG_II; CX_DIV] THEN CONV_TAC COMPLEX_FIELD]);;

let CLOG_ADD_RE_POS_II = prove
 (`!u v w. &0 < Re u /\ &0 < Re v /\ &0 < Re w /\ u * v = ii * w
           ==> clog u + clog v = clog w + Cx pi * ii / Cx(&2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(u = Cx(&0)) /\ ~(v = Cx(&0)) /\ ~(w = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RE_CX]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(Im(clog u)) < pi / &2 /\ abs(Im(clog v)) < pi / &2 /\
    abs(Im(clog w)) < pi / &2`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RE_CLOG_POS_LT_IMP]; ALL_TAC] THEN
  ASSUME_TAC PI_POS THEN
  SUBGOAL_THEN `clog u + clog v = clog(u * v)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CLOG_MUL_SIMPLE THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `clog(ii * w) = clog ii + clog w` SUBST1_TAC THENL
   [MATCH_MP_TAC CLOG_MUL_SIMPLE THEN
    ASM_REWRITE_TAC[CLOG_II; IM_MUL_II; RE_CX; II_NZ] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[CLOG_II; CX_DIV] THEN CONV_TAC COMPLEX_FIELD]);;

let MODULAR_ETA_LOG_FRACTIONAL_LINEAR = prove
 (`!g z. g IN group_carrier modular_group /\ &0 < g$2$1 /\
         z IN upper_halfplane
         ==> modular_eta_log(fractional_linear g z) =
             modular_eta_log z +
             clog(--ii * automorphy_factor g z) / Cx(&2) +
             Cx pi * ii / Cx(&12) *
             Cx(real_of_int(g$1$1 + g$2$2) / real_of_int(g$2$1) -
                &12 * dedekind_sum (g$2$2) (num_of_int(g$2$1)))`,
  let lemma = prove
   (`!c a b d:int.
        0 < c /\ a * d - b * &c = &1
        ==> !z. &0 < Im z
                ==> modular_eta_log
                     ((Cx(real_of_int a) * z + Cx(real_of_int b)) /
                      (Cx(&c) * z + Cx(real_of_int d))) =
                    modular_eta_log z +
                    clog(--ii * (Cx(&c) * z + Cx(real_of_int d))) / Cx(&2) +
                    Cx pi * ii / Cx(&12) *
                    Cx(real_of_int(a + d) / &c - &12 * dedekind_sum d c)`,
    MATCH_MP_TAC RADEMACHER_PHI_INDUCT THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      REWRITE_TAC[RADEMACHER_PHI_BASE; COMPLEX_MUL_LID] THEN
      SUBGOAL_THEN `&0 < Im(z + Cx(real_of_int d))` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(Cx(real_of_int a) * z + Cx(real_of_int b)) /
        (z + Cx(real_of_int d)) =
        --inv(z + Cx(real_of_int d)) + Cx(real_of_int a)`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (INT_ARITH
         `a * d - b * &1:int = &1 ==> b = a * d - &1`)) THEN
        REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; CX_SUB; CX_MUL] THEN
        SUBGOAL_THEN `~(z + Cx(real_of_int d) = Cx(&0))` MP_TAC THENL
         [DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN REWRITE_TAC[IM_CX] THEN
          ASM_REAL_ARITH_TAC;
          CONV_TAC COMPLEX_FIELD];
        ALL_TAC] THEN
      REWRITE_TAC[MODULAR_ETA_LOG_ADD_INT] THEN
      ASM_SIMP_TAC[MODULAR_ETA_LOG_INVERSION] THEN
      REWRITE_TAC[MODULAR_ETA_LOG_ADD_INT; CX_ADD] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ABBREV_TAC `y = z + Cx(real_of_int q)` THEN
    SUBGOAL_THEN `&0 < Im y` ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN ASM_REWRITE_TAC[IM_ADD; IM_CX; REAL_ADD_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < Im(--inv y)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IM_NEG; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(y = Cx(&0))` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN REWRITE_TAC[IM_CX] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `0 < c` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o MATCH_MP (INT_ARITH
     `r:int = q * c - d ==> d = q * c - r`)) THEN
    SUBGOAL_THEN
     `&0 < Im(Cx(&c) * z + Cx(real_of_int(q * &c - &r))) /\
      &0 < Im(Cx(&r) * --inv y + Cx(&c))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_CX; REAL_ADD_RID] THEN
      CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(Cx(&c) * z + Cx(real_of_int(q * &c - &r)) = Cx(&0)) /\
      ~(Cx(&r) * --inv y + Cx(&c) = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Im`) THEN
      REWRITE_TAC[IM_CX] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `--inv y`) THEN
    ASM_REWRITE_TAC[int_of_num_th] THEN
    SUBGOAL_THEN
     `(Cx(real_of_int a) * z + Cx(real_of_int b)) /
      (Cx(&c) * z + Cx(real_of_int(q * &c - &r))) =
      (Cx(real_of_int(q * a - b)) * --inv y + Cx(real_of_int a)) /
      (Cx(&r) * --inv y + Cx(&c))`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`~(Cx(&c) * z + Cx(real_of_int(q * &c - &r)) = Cx(&0))`;
        `~(Cx(&r) * --inv y + Cx(&c) = Cx(&0))`; `~(y = Cx(&0))`] THEN
      EXPAND_TAC "y" THEN
      REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; CX_SUB; CX_MUL] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[MODULAR_ETA_LOG_INVERSION] THEN
    SUBGOAL_THEN
     `modular_eta_log y =
      modular_eta_log z + Cx pi * ii / Cx(&12) * Cx(real_of_int q)`
    SUBST1_TAC THENL
     [EXPAND_TAC "y" THEN REWRITE_TAC[MODULAR_ETA_LOG_ADD_INT]; ALL_TAC] THEN
    MP_TAC(SPECL
     [`c:num`; `r:num`; `a:int`; `b:int`; `q * &c - &r:int`; `q:int`]
     RADEMACHER_PHI_STEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL
     [`--ii * (Cx(&r) * --inv y + Cx(&c))`; `--ii * y`;
      `--ii * (Cx(&c) * z + Cx(real_of_int(q * &c - &r)))`]
     CLOG_ADD_RE_POS_NEG_II) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[COMPLEX_MUL_LNEG; RE_NEG; RE_MUL_II; REAL_NEG_NEG] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC COMPLEX_POW_II_2 THEN UNDISCH_TAC `~(y = Cx(&0))` THEN
      EXPAND_TAC "y" THEN
      REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; CX_SUB; CX_MUL] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[CX_ADD; CX_SUB] THEN CONV_TAC COMPLEX_FIELD) in
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT;
              FRACTIONAL_LINEAR_MAT2; AUTOMORPHY_FACTOR_MAT2;
              IN_UPPER_HALFPLANE] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?n. c:int = &n` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; int_of_num_th] THEN
  MP_TAC(SPECL [`n:num`; `a:int`; `b:int`; `d:int`] lemma) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Dedekind's functional equation, and the other matrices of the modular     *)
(* group: those with c = 0 act by translations, and for c < 0 the matrix -g  *)
(* acts in the same way as g.                                                *)
(* ------------------------------------------------------------------------- *)

let MODULAR_ETA_FRACTIONAL_LINEAR = prove
 (`!g z. g IN group_carrier modular_group /\ &0 < g$2$1 /\
         z IN upper_halfplane
         ==> modular_eta(fractional_linear g z) =
             cexp(Cx pi * ii / Cx(&12) *
                  Cx(real_of_int(g$1$1 + g$2$2) / real_of_int(g$2$1) -
                     &12 * dedekind_sum (g$2$2) (num_of_int(g$2$1)))) *
             csqrt(--ii * automorphy_factor g z) * modular_eta z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < Im z /\ &0 < Im(fractional_linear g z) /\
    ~(--ii * automorphy_factor g z = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE; COMPLEX_ENTIRE; COMPLEX_NEG_EQ_0;
                II_NZ] THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE;
                 AUTOMORPHY_FACTOR_NONZERO_MODULAR];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:int^2^2`; `z:complex`]
    MODULAR_ETA_LOG_FRACTIONAL_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `cexp`) THEN
  ASM_SIMP_TAC[CEXP_ADD; CEXP_MODULAR_ETA_LOG; GSYM CSQRT_CEXP_CLOG] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING);;

let FRACTIONAL_LINEAR_MODULAR_UPPER_TRIANGULAR = prove
 (`!g z. g IN group_carrier modular_group /\ g$2$1 = &0
         ==> fractional_linear g z = z + Cx(real_of_int(g$1$2 * g$2$2))`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
              RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST_ALL_TAC) THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_SUB_RZERO; INT_MUL_EQ_1] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_mul_th; int_neg_th;
                  int_of_num_th; CX_MUL; CX_NEG] THEN
  CONV_TAC COMPLEX_FIELD);;

let MODULAR_ETA_LOG_FRACTIONAL_LINEAR_ZERO = prove
 (`!g z. g IN group_carrier modular_group /\ g$2$1 = &0
         ==> modular_eta_log(fractional_linear g z) =
             modular_eta_log z +
             Cx pi * ii / Cx(&12) * Cx(real_of_int(g$1$2 * g$2$2))`,
  SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_UPPER_TRIANGULAR;
           MODULAR_ETA_LOG_ADD_INT]);;

let MODULAR_ETA_FRACTIONAL_LINEAR_ZERO = prove
 (`!g z. g IN group_carrier modular_group /\ g$2$1 = &0
         ==> modular_eta(fractional_linear g z) =
             cexp(Cx pi * ii / Cx(&12) * Cx(real_of_int(g$1$2 * g$2$2))) *
             modular_eta z`,
  SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_UPPER_TRIANGULAR;
           MODULAR_ETA_ADD_INT]);;

let MODULAR_ETA_LOG_FRACTIONAL_LINEAR_NEG = prove
 (`!g z. g IN group_carrier modular_group /\ g$2$1 < &0 /\
         z IN upper_halfplane
         ==> modular_eta_log(fractional_linear g z) =
             modular_eta_log z +
             clog(ii * automorphy_factor g z) / Cx(&2) +
             Cx pi * ii / Cx(&12) *
             Cx(real_of_int(g$1$1 + g$2$2) / real_of_int(g$2$1) +
                &12 * dedekind_sum (g$2$2) (num_of_int(--(g$2$1))))`,
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`ring_mat2 (--a) (--b) (--c) (--d):int^2^2`; `z:complex`]
    MODULAR_ETA_LOG_FRACTIONAL_LINEAR) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_NEG; RING_MAT2_COMPONENT;
                  FRACTIONAL_LINEAR_NEG; AUTOMORPHY_FACTOR_NEG] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[DEDEKIND_SUM_NEG; COMPLEX_RING `--ii * --w = ii * w`] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[int_add_th; int_neg_th; real_div; REAL_INV_NEG] THEN
  CONV_TAC REAL_RING);;

let MODULAR_ETA_FRACTIONAL_LINEAR_NEG = prove
 (`!g z. g IN group_carrier modular_group /\ g$2$1 < &0 /\
         z IN upper_halfplane
         ==> modular_eta(fractional_linear g z) =
             cexp(Cx pi * ii / Cx(&12) *
                  Cx(real_of_int(g$1$1 + g$2$2) / real_of_int(g$2$1) +
                     &12 * dedekind_sum (g$2$2) (num_of_int(--(g$2$1))))) *
             csqrt(ii * automorphy_factor g z) * modular_eta z`,
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`ring_mat2 (--a) (--b) (--c) (--d):int^2^2`; `z:complex`]
    MODULAR_ETA_FRACTIONAL_LINEAR) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_NEG; RING_MAT2_COMPONENT;
                  FRACTIONAL_LINEAR_NEG; AUTOMORPHY_FACTOR_NEG] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[DEDEKIND_SUM_NEG; COMPLEX_RING `--ii * --w = ii * w`] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_add_th; int_neg_th; real_div; REAL_INV_NEG] THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* The multiplier: Rademacher's function is an integer, so the factor in     *)
(* Dedekind's functional equation is a 24th root of unity.                   *)
(* ------------------------------------------------------------------------- *)

let INTEGER_RADEMACHER_PHI = prove
 (`!g. g IN group_carrier modular_group /\ &0 < g$2$1
       ==> integer(real_of_int(g$1$1 + g$2$2) / real_of_int(g$2$1) -
                   &12 * dedekind_sum (g$2$2) (num_of_int(g$2$1)))`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
              RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?n. c:int = &n` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; int_of_num_th] THEN
  MP_TAC(SPECL [`n:num`; `a:int`; `b:int`; `d:int`]
    RADEMACHER_PHI_INTEGER) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` SUBST1_TAC) THEN
  REWRITE_TAC[INTEGER_REAL_OF_INT]);;

let MODULAR_ETA_MULTIPLIER_POW_24 = prove
 (`!g. g IN group_carrier modular_group /\ &0 < g$2$1
       ==> cexp(Cx pi * ii / Cx(&12) *
                Cx(real_of_int(g$1$1 + g$2$2) / real_of_int(g$2$1) -
                   &12 * dedekind_sum (g$2$2) (num_of_int(g$2$1)))) pow 24 =
           Cx(&1)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP INTEGER_RADEMACHER_PHI) THEN
  SPEC_TAC(`real_of_int((g:int^2^2)$1$1 + g$2$2) / real_of_int(g$2$1) -
            &12 * dedekind_sum (g$2$2) (num_of_int(g$2$1))`,`x:real`) THEN
  GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP CEXP_INTEGER_2PI) THEN
  REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The composition law of Rademacher's function: if the lower left entries   *)
(* of g and h are positive, then Phi(g h) = Phi(g) + Phi(h) - 3 if the lower *)
(* left entry of g h is positive, and Phi(-(g h)) = Phi(g) + Phi(h) + 3 if   *)
(* it is negative. Both follow from the logarithmic law, applied to g h, g   *)
(* and h at the point i.                                                     *)
(* ------------------------------------------------------------------------- *)

let IM_AUTOMORPHY_FACTOR = prove
 (`!g z. Im(automorphy_factor g z) = real_of_int(g$2$1) * Im z`,
  REWRITE_TAC[automorphy_factor; IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID]);;

let RADEMACHER_PHI_MUL = prove
 (`!g h k.
        g IN group_carrier modular_group /\
        h IN group_carrier modular_group /\
        group_mul modular_group g h = k /\
        &0 < g$2$1 /\ &0 < h$2$1 /\ &0 < k$2$1
        ==> real_of_int(k$1$1 + k$2$2) / real_of_int(k$2$1) -
            &12 * dedekind_sum (k$2$2) (num_of_int(k$2$1)) =
            (real_of_int(g$1$1 + g$2$2) / real_of_int(g$2$1) -
             &12 * dedekind_sum (g$2$2) (num_of_int(g$2$1))) +
            (real_of_int(h$1$1 + h$2$2) / real_of_int(h$2$1) -
             &12 * dedekind_sum (h$2$2) (num_of_int(h$2$1))) - &3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `k IN group_carrier modular_group` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `w = fractional_linear h ii` THEN
  SUBGOAL_THEN `w IN upper_halfplane` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[II_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fractional_linear k ii = fractional_linear g w /\
    automorphy_factor k ii =
    automorphy_factor g w * automorphy_factor h ii`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "j")) THENL
   [EXPAND_TAC "k" THEN EXPAND_TAC "w" THEN REWRITE_TAC[MODULAR_GROUP_MUL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS;
      MATCH_MP_TAC AUTOMORPHY_FACTOR_MUL_POS] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP]) THEN
    ASM_REWRITE_TAC[II_IN_UPPER_HALFPLANE] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`--ii * automorphy_factor g w`; `--ii * automorphy_factor h ii`;
    `--ii * automorphy_factor k ii`] CLOG_ADD_RE_POS_NEG_II) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_LNEG; RE_NEG; RE_MUL_II; REAL_NEG_NEG;
                IM_AUTOMORPHY_FACTOR] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[int_lt; int_of_num_th]) THEN
    REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LT_MUL) THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE; II_IN_UPPER_HALFPLANE] THEN
    USE_THEN "j" SUBST1_TAC THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:int^2^2`; `ii`] MODULAR_ETA_LOG_FRACTIONAL_LINEAR) THEN
  MP_TAC(SPECL [`g:int^2^2`; `w:complex`]
    MODULAR_ETA_LOG_FRACTIONAL_LINEAR) THEN
  MP_TAC(SPECL [`h:int^2^2`; `ii`] MODULAR_ETA_LOG_FRACTIONAL_LINEAR) THEN
  ASM_REWRITE_TAC[II_IN_UPPER_HALFPLANE] THEN
  REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_SUB] THEN
  MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN MP_TAC II_NZ THEN
  CONV_TAC COMPLEX_FIELD);;

let RADEMACHER_PHI_MUL_NEG = prove
 (`!g h k.
        g IN group_carrier modular_group /\
        h IN group_carrier modular_group /\
        group_mul modular_group g h = k /\
        &0 < g$2$1 /\ &0 < h$2$1 /\ k$2$1 < &0
        ==> real_of_int(k$1$1 + k$2$2) / real_of_int(k$2$1) +
            &12 * dedekind_sum (k$2$2) (num_of_int(--(k$2$1))) =
            (real_of_int(g$1$1 + g$2$2) / real_of_int(g$2$1) -
             &12 * dedekind_sum (g$2$2) (num_of_int(g$2$1))) +
            (real_of_int(h$1$1 + h$2$2) / real_of_int(h$2$1) -
             &12 * dedekind_sum (h$2$2) (num_of_int(h$2$1))) + &3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `k IN group_carrier modular_group` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `w = fractional_linear h ii` THEN
  SUBGOAL_THEN `w IN upper_halfplane` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[II_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fractional_linear k ii = fractional_linear g w /\
    automorphy_factor k ii =
    automorphy_factor g w * automorphy_factor h ii`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "j")) THENL
   [EXPAND_TAC "k" THEN EXPAND_TAC "w" THEN REWRITE_TAC[MODULAR_GROUP_MUL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS;
      MATCH_MP_TAC AUTOMORPHY_FACTOR_MUL_POS] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP]) THEN
    ASM_REWRITE_TAC[II_IN_UPPER_HALFPLANE] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`--ii * automorphy_factor g w`; `--ii * automorphy_factor h ii`;
    `ii * automorphy_factor k ii`] CLOG_ADD_RE_POS_II) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_LNEG; RE_NEG; RE_MUL_II; REAL_NEG_NEG;
                IM_AUTOMORPHY_FACTOR] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[int_lt; int_of_num_th]) THEN
    REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LT_MUL) THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE; II_IN_UPPER_HALFPLANE] THENL
     [REWRITE_TAC[IM_II; REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC;
      USE_THEN "j" SUBST1_TAC THEN MP_TAC COMPLEX_POW_II_2 THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:int^2^2`; `ii`] MODULAR_ETA_LOG_FRACTIONAL_LINEAR_NEG) THEN
  MP_TAC(SPECL [`g:int^2^2`; `w:complex`]
    MODULAR_ETA_LOG_FRACTIONAL_LINEAR) THEN
  MP_TAC(SPECL [`h:int^2^2`; `ii`] MODULAR_ETA_LOG_FRACTIONAL_LINEAR) THEN
  ASM_REWRITE_TAC[II_IN_UPPER_HALFPLANE] THEN
  REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_SUB] THEN
  MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN MP_TAC II_NZ THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Powers of the eta function under the whole modular group. The square      *)
(* transforms with weight 1 and a 12th root of unity; hence the 24th power   *)
(* transforms with weight 12 and no multiplier, which is the law of the      *)
(* discriminant again. The 8th power transforms with weight 4 and the cube   *)
(* root of unity given by the congruence of Rademacher's function modulo 3.  *)
(* For the third power the multiplier is an 8th root of unity.               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_ETA_POW_2_FRACTIONAL_LINEAR = prove
 (`!g. g IN group_carrier modular_group
       ==> ?e. e pow 12 = Cx(&1) /\
               !z. z IN upper_halfplane
                   ==> modular_eta(fractional_linear g z) pow 2 =
                       e * automorphy_factor g z * modular_eta z pow 2`,
  let lemma = prove
   (`!g. g IN group_carrier modular_group /\ &0 < g$2$1
         ==> ?e. e pow 12 = Cx(&1) /\
                 !z. z IN upper_halfplane
                     ==> modular_eta(fractional_linear g z) pow 2 =
                         e * automorphy_factor g z * modular_eta z pow 2`,
    REPEAT STRIP_TAC THEN
    EXISTS_TAC
     `--ii *
      cexp(Cx pi * ii / Cx(&12) *
           Cx(real_of_int((g:int^2^2)$1$1 + g$2$2) / real_of_int(g$2$1) -
              &12 * dedekind_sum (g$2$2) (num_of_int(g$2$1)))) pow 2` THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `g:int^2^2` MODULAR_ETA_MULTIPLIER_POW_24) THEN
      ASM_REWRITE_TAC[] THEN MP_TAC COMPLEX_POW_II_2 THEN
      CONV_TAC COMPLEX_RING;
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[MODULAR_ETA_FRACTIONAL_LINEAR; COMPLEX_POW_MUL; CSQRT] THEN
      CONV_TAC COMPLEX_RING]) in
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN DISCH_TAC THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
   (INT_ARITH `&0 < c \/ c = &0 \/ &0 < --c:int`)
  THENL
   [MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    EXISTS_TAC
     `cexp(Cx pi * ii / Cx(&12) * Cx(real_of_int(b * d))) pow 2 *
      Cx(real_of_int d)` THEN
    SUBGOAL_THEN `Cx(real_of_int d) pow 2 = Cx(&1)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_MODULAR_GROUP_MAT2]) THEN
      REWRITE_TAC[INT_MUL_RZERO; INT_SUB_RZERO; INT_MUL_EQ_1] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `real_of_int(b * d)` CEXP_INTEGER_2PI) THEN
      REWRITE_TAC[INTEGER_REAL_OF_INT] THEN
      SUBGOAL_THEN
       `Cx(&2 * real_of_int(b * d) * pi) * ii =
        Cx(&24) * Cx pi * ii / Cx(&12) * Cx(real_of_int(b * d))`
      SUBST1_TAC THENL
       [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
      REWRITE_TAC[CEXP_N] THEN POP_ASSUM MP_TAC THEN
      CONV_TAC COMPLEX_RING;
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`ring_mat2 a b (&0) d:int^2^2`; `z:complex`]
        MODULAR_ETA_FRACTIONAL_LINEAR_ZERO) THEN
      ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; int_of_num_th; COMPLEX_MUL_LZERO;
                  COMPLEX_ADD_LID] THEN
      POP_ASSUM(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
      CONV_TAC COMPLEX_RING];
    MP_TAC(SPEC `ring_mat2 (--a) (--b) (--c) (--d):int^2^2` lemma) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_NEG; RING_MAT2_COMPONENT;
                    FRACTIONAL_LINEAR_NEG; AUTOMORPHY_FACTOR_NEG] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `--e:complex` THEN
    ASM_SIMP_TAC[COMPLEX_POW_NEG; ARITH] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING]);;

let MODULAR_ETA_FRACTIONAL_LINEAR_POW_24 = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> modular_eta(fractional_linear g z) pow 24 =
             automorphy_factor g z pow 12 * modular_eta z pow 24`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:complex` STRIP_ASSUME_TAC o
    MATCH_MP MODULAR_ETA_POW_2_FRACTIONAL_LINEAR) THEN
  SUBST1_TAC(ARITH_RULE `24 = 2 * 12`) THEN
  REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
  ASM_SIMP_TAC[COMPLEX_POW_MUL] THEN REWRITE_TAC[COMPLEX_MUL_LID]);;

let MODULAR_ETA_POW_8_FRACTIONAL_LINEAR = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> modular_eta(fractional_linear g z) pow 8 =
             cexp(Cx(&2) * Cx pi * ii / Cx(&3) *
                  Cx(real_of_int((g$1$1 + g$2$2) * g$2$1 -
                                 g$1$2 * g$2$2 * (g$2$1 pow 2 - &1)))) *
             automorphy_factor g z pow 4 * modular_eta z pow 8`,
  let lemma1 = prove
   (`!g. g IN group_carrier modular_group /\ &0 < g$2$1
         ==> cexp(Cx pi * ii / Cx(&12) *
                  Cx(real_of_int(g$1$1 + g$2$2) / real_of_int(g$2$1) -
                     &12 * dedekind_sum (g$2$2) (num_of_int(g$2$1)))) pow 8 =
             cexp(Cx(&2) * Cx pi * ii / Cx(&3) *
                  Cx(real_of_int((g$1$1 + g$2$2) * g$2$1 -
                                 g$1$2 * g$2$2 * (g$2$1 pow 2 - &1))))`,
    REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
                RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `?n. c:int = &n` (CHOOSE_THEN SUBST_ALL_TAC) THENL
     [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NUM_OF_INT_OF_NUM; int_of_num_th] THEN
    MP_TAC(SPECL [`n:num`; `a:int`; `b:int`; `d:int`]
      RADEMACHER_PHI_CONG_3) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:int` SUBST1_TAC) THEN
    SPEC_TAC(`(a + d) * &n - b * d * (&n pow 2 - &1):int`,`x:int`) THEN
    GEN_TAC THEN REWRITE_TAC[GSYM CEXP_N] THEN
    SUBGOAL_THEN
     `Cx(&8) * Cx pi * ii / Cx(&12) * Cx(real_of_int(x + &3 * m)) =
      Cx(&2) * Cx pi * ii / Cx(&3) * Cx(real_of_int x) +
      Cx(&2 * real_of_int m * pi) * ii`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; CX_ADD; CX_MUL] THEN
      CONV_TAC COMPLEX_FIELD;
      SIMP_TAC[CEXP_ADD; CEXP_INTEGER_2PI; INTEGER_REAL_OF_INT;
               COMPLEX_MUL_RID]]) in
  let lemma2 = prove
   (`!g z. g IN group_carrier modular_group /\ &0 < g$2$1 /\
           z IN upper_halfplane
           ==> modular_eta(fractional_linear g z) pow 8 =
               cexp(Cx(&2) * Cx pi * ii / Cx(&3) *
                    Cx(real_of_int((g$1$1 + g$2$2) * g$2$1 -
                                   g$1$2 * g$2$2 * (g$2$1 pow 2 - &1)))) *
               automorphy_factor g z pow 4 * modular_eta z pow 8`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MODULAR_ETA_FRACTIONAL_LINEAR; COMPLEX_POW_MUL; lemma1] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBST1_TAC(ARITH_RULE `8 = 2 * 4`) THEN
    REWRITE_TAC[GSYM COMPLEX_POW_POW; CSQRT] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING) in
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`] THEN
  STRIP_TAC THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
   (INT_ARITH `&0 < c \/ c = &0 \/ &0 < --c:int`)
  THENL
   [MATCH_MP_TAC lemma2 THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`ring_mat2 a b (&0) d:int^2^2`; `z:complex`]
      MODULAR_ETA_FRACTIONAL_LINEAR_ZERO) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_POW_MUL; GSYM CEXP_N; AUTOMORPHY_FACTOR_MAT2;
                int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
    SUBGOAL_THEN `Cx(real_of_int d) pow 4 = Cx(&1)` SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_MODULAR_GROUP_MAT2]) THEN
      REWRITE_TAC[INT_MUL_RZERO; INT_SUB_RZERO; INT_MUL_EQ_1] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN
     `(a + d) * &0 - b * d * (&0 pow 2 - &1):int = b * d`
    SUBST1_TAC THENL [CONV_TAC INT_RING; CONV_TAC COMPLEX_FIELD];
    MP_TAC(SPECL [`ring_mat2 (--a) (--b) (--c) (--d):int^2^2`; `z:complex`]
      lemma2) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_NEG; RING_MAT2_COMPONENT;
                    FRACTIONAL_LINEAR_NEG; AUTOMORPHY_FACTOR_NEG] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `(--a + --d) * --c - --b * --d * (--c pow 2 - &1):int =
      (a + d) * c - b * d * (c pow 2 - &1)`
    SUBST1_TAC THENL
     [CONV_TAC INT_RING; REWRITE_TAC[COMPLEX_POW_NEG; ARITH]]]);;

let MODULAR_ETA_POW_3_FRACTIONAL_LINEAR = prove
 (`!g z. g IN group_carrier modular_group /\ &0 < g$2$1 /\
         z IN upper_halfplane
         ==> modular_eta(fractional_linear g z) pow 3 =
             cexp(Cx pi * ii / Cx(&4) *
                  Cx(real_of_int(g$1$1 + g$2$2) / real_of_int(g$2$1) -
                     &12 * dedekind_sum (g$2$2) (num_of_int(g$2$1)))) *
             csqrt(--ii * automorphy_factor g z) pow 3 *
             modular_eta z pow 3`,
  SIMP_TAC[MODULAR_ETA_FRACTIONAL_LINEAR; COMPLEX_POW_MUL; GSYM CEXP_N] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

let MODULAR_ETA_POW_3_MULTIPLIER_POW_8 = prove
 (`!g. g IN group_carrier modular_group /\ &0 < g$2$1
       ==> cexp(Cx pi * ii / Cx(&4) *
                Cx(real_of_int(g$1$1 + g$2$2) / real_of_int(g$2$1) -
                   &12 * dedekind_sum (g$2$2) (num_of_int(g$2$1)))) pow 8 =
           Cx(&1)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP INTEGER_RADEMACHER_PHI) THEN
  SPEC_TAC(`real_of_int((g:int^2^2)$1$1 + g$2$2) / real_of_int(g$2$1) -
            &12 * dedekind_sum (g$2$2) (num_of_int(g$2$1))`,`x:real`) THEN
  GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP CEXP_INTEGER_2PI) THEN
  REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Petersson's formula for the multiplier: if the lower left entry c of g is *)
(* positive and odd, the factor in eta(g z) = v(g) (c z + d)^(1/2) eta(z),   *)
(* with the principal square root, is the Jacobi symbol of d modulo c times  *)
(* exp(pi i ((a + d) c - b d (c^2 - 1) - 3 c) / 12). It follows from the     *)
(* congruences of Rademacher's function modulo 3 and modulo 8.               *)
(* ------------------------------------------------------------------------- *)

let CSQRT_NEG_II_MUL = prove
 (`!w. &0 < Im w
       ==> csqrt(--ii * w) = cexp(--(Cx pi * ii / Cx(&4))) * csqrt w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(w = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[IM_CX; REAL_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `clog(--ii * w) = clog(--ii) + clog w` ASSUME_TAC THENL
   [MATCH_MP_TAC CLOG_MUL_SIMPLE THEN
    ASM_REWRITE_TAC[COMPLEX_NEG_EQ_0; II_NZ; CLOG_NEG_II; COMPLEX_MUL_LNEG;
                    IM_NEG; IM_MUL_II; RE_CX] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP IM_CLOG_POS_LT_IMP) THEN
    MP_TAC PI_POS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[CSQRT_CEXP_CLOG; COMPLEX_ENTIRE; COMPLEX_NEG_EQ_0; II_NZ] THEN
  REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[CLOG_NEG_II; CX_DIV] THEN CONV_TAC COMPLEX_FIELD);;

let MODULAR_ETA_FRACTIONAL_LINEAR_JACOBI = prove
 (`!g z. g IN group_carrier modular_group /\ &0 < g$2$1 /\
         ODD(num_of_int(g$2$1)) /\ z IN upper_halfplane
         ==> modular_eta(fractional_linear g z) =
             Cx(real_of_int(int_jacobi(g$2$2,g$2$1))) *
             cexp(Cx pi * ii / Cx(&12) *
                  Cx(real_of_int((g$1$1 + g$2$2) * g$2$1 -
                                 g$1$2 * g$2$2 * (g$2$1 pow 2 - &1) -
                                 &3 * g$2$1))) *
             csqrt(automorphy_factor g z) * modular_eta z`,
  let lemma = prove
   (`!g. g IN group_carrier modular_group /\ &0 < g$2$1 /\
         ODD(num_of_int(g$2$1))
         ==> cexp(Cx pi * ii / Cx(&12) *
                  Cx(real_of_int(g$1$1 + g$2$2) / real_of_int(g$2$1) -
                     &12 * dedekind_sum (g$2$2) (num_of_int(g$2$1)))) *
             cexp(--(Cx pi * ii / Cx(&4))) =
             Cx(real_of_int(int_jacobi(g$2$2,g$2$1))) *
             cexp(Cx pi * ii / Cx(&12) *
                  Cx(real_of_int((g$1$1 + g$2$2) * g$2$1 -
                                 g$1$2 * g$2$2 * (g$2$1 pow 2 - &1) -
                                 &3 * g$2$1)))`,
    REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
                RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `?n. c:int = &n` (CHOOSE_THEN SUBST_ALL_TAC) THENL
     [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NUM_OF_INT_OF_NUM; INT_OF_NUM_LT]) THEN
    REWRITE_TAC[NUM_OF_INT_OF_NUM; int_of_num_th] THEN
    SUBGOAL_THEN
     `int_jacobi(d,&n) = &1 \/ int_jacobi(d,&n) = -- &1`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`d:int`; `&n:int`] INT_JACOBI_CASES) THEN
      MATCH_MP_TAC(TAUT
       `~q ==> p \/ q \/ r ==> r \/ p`) THEN
      REWRITE_TAC[INT_JACOBI_EQ_0; NOT_IMP; INT_OF_NUM_EQ] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
      UNDISCH_TAC `a * d - b * &n:int = &1` THEN
      SPEC_TAC(`&n:int`,`c:int`) THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `a:int`; `b:int`; `d:int`]
      RADEMACHER_PHI_CONG_8) THEN
    MP_TAC(SPECL [`n:num`; `a:int`; `b:int`; `d:int`]
      RADEMACHER_PHI_CONG_3) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m3:int` SUBST1_TAC) THEN
    REWRITE_TAC[GSYM int_eq] THEN
    SPEC_TAC(`(a + d) * &n - b * d * (&n pow 2 - &1):int`,`x:int`) THEN
    GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `m8:int` MP_TAC) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    DISCH_THEN(MP_TAC o AP_TERM `Cx o real_of_int`) THEN
    REWRITE_TAC[o_THM; int_add_th; int_sub_th; int_mul_th; int_neg_th;
                int_of_num_th; CX_ADD; CX_SUB; CX_MUL; CX_NEG] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM CEXP_ADD; COMPLEX_MUL_LID] THENL
     [SUBGOAL_THEN
       `Cx pi * ii / Cx(&12) *
        (Cx(real_of_int x) + Cx(&3) * Cx(real_of_int m3)) +
        --(Cx pi * ii / Cx(&4)) =
        Cx pi * ii / Cx(&12) * (Cx(real_of_int x) - Cx(&3) * Cx(&n)) +
        Cx(&2 * real_of_int(&3 * m8 - m3 + &1 - &n) * pi) * ii`
      SUBST1_TAC THENL
       [POP_ASSUM MP_TAC THEN
        REWRITE_TAC[int_add_th; int_sub_th; int_mul_th; int_of_num_th;
                    CX_ADD; CX_SUB; CX_MUL] THEN
        CONV_TAC COMPLEX_FIELD;
        SIMP_TAC[CEXP_ADD; CEXP_INTEGER_2PI; INTEGER_REAL_OF_INT;
                 COMPLEX_MUL_RID]];
      REWRITE_TAC[GSYM CEXP_II_PI; GSYM CEXP_ADD] THEN
      SUBGOAL_THEN
       `Cx pi * ii / Cx(&12) *
        (Cx(real_of_int x) + Cx(&3) * Cx(real_of_int m3)) +
        --(Cx pi * ii / Cx(&4)) =
        (ii * Cx pi +
         Cx pi * ii / Cx(&12) * (Cx(real_of_int x) - Cx(&3) * Cx(&n))) +
        Cx(&2 * real_of_int(&3 * m8 - m3 - &n + &2) * pi) * ii`
      SUBST1_TAC THENL
       [POP_ASSUM MP_TAC THEN
        REWRITE_TAC[int_add_th; int_sub_th; int_mul_th; int_of_num_th;
                    CX_ADD; CX_SUB; CX_MUL] THEN
        CONV_TAC COMPLEX_FIELD;
        SIMP_TAC[CEXP_ADD; CEXP_INTEGER_2PI; INTEGER_REAL_OF_INT;
                 COMPLEX_MUL_RID]]]) in
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODULAR_ETA_FRACTIONAL_LINEAR] THEN
  SUBGOAL_THEN `&0 < Im(automorphy_factor g z)` ASSUME_TAC THENL
   [REWRITE_TAC[IM_AUTOMORPHY_FACTOR] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
    UNDISCH_TAC `&0 < (g:int^2^2)$2$1` THEN
    REWRITE_TAC[int_lt; int_of_num_th];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CSQRT_NEG_II_MUL] THEN
  MP_TAC(SPEC `g:int^2^2` lemma) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;
