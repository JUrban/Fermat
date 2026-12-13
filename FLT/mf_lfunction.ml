(* ========================================================================= *)
(* Hecke's functional equation and the analytic continuation of the          *)
(* L-function of a cusp form of level one.                                   *)
(*                                                                           *)
(* For a cusp form f of weight k the completed L-function is defined for     *)
(* every s by an integral over [1,inf) (hlambda),                            *)
(*   Lambda(s) = int_1^inf f(it) (t^(s-1) + i^k t^(k-s-1)) dt,               *)
(* which converges since f(it) = O(e^(-2 pi t)) (CUSP_FORM_IMAG_DECAY). For  *)
(* even k it satisfies Lambda(k-s) = i^k Lambda(s)                           *)
(* (LAMBDA_FUNCTIONAL_EQUATION).                                             *)
(*                                                                           *)
(* For Re s > k/2 + 1 it is the Mellin transform (LAMBDA_MELLIN),            *)
(*   Lambda(s) = (2 pi)^(-s) Gamma(s) L(f,s).                                *)
(* The q-series is integrated term by term over [0,inf)                      *)
(* (SERIES_INTEGRAL_NORM), using int_0^inf                                   *)
(* e^(-ct) t^(s-1) dt = Gamma(s) c^(-s) (MELLIN_EXP), and the part over      *)
(* (0,1] is mapped to [1,inf) by t |-> 1/t (INVERSION_CHANGE_OF_VARIABLES)   *)
(* together with f(i/t) = (it)^k f(it) (MODULAR_FORM_IMAG_INVERSION).        *)
(*                                                                           *)
(* Expanding t^(s-1) = exp((s-1) log t) as a power series and integrating    *)
(* under a dominating function (SERIES_INTEGRAL_DOMINATED) gives Lambda(s)   *)
(* as a power series in s - 1 converging everywhere (LAMBDA_POWER_SERIES),   *)
(* so Lambda is entire (LAMBDA_HOLOMORPHIC). Hence                           *)
(* lfunction k f s = (2 pi)^s Lambda(s) / Gamma(s) is entire                 *)
(* (LFUNCTION_HOLOMORPHIC) and equals L(f,s) for Re s > k/2 + 1              *)
(* (LFUNCTION_LSERIES). For Delta, L(Delta,s) = sum tau(n) n^(-s) extends to *)
(* an entire function with Lambda(12 - s) = Lambda(s) (DELTA_LFUNCTION).     *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 43 theorems of this file are kept.  *)

needs "FLT/mf_lseries.ml";;
let mf_lfunction_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Integrability on half-lines.                                              *)
(* ------------------------------------------------------------------------- *)

let CLOSED_HALFLINE_DROP = prove
 (`!a. closed {t:real^1 | a <= drop t}`,
  REWRITE_TAC[drop; GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE]);;

(* ------------------------------------------------------------------------- *)
(* Termwise integration of a series with summable integrals of norms.        *)
(* ------------------------------------------------------------------------- *)

let SERIES_INTEGRAL_NORM = prove
 (`!u:num->real^M->complex g s ns b.
        (!n. n IN ns ==> u n absolutely_integrable_on s) /\
        (!n. n IN ns ==> integral s (\x. lift(norm(u n x))) = lift(b n)) /\
        real_summable ns b /\
        (!x. x IN s ==> real_summable ns (\n. norm(u n x))) /\
        (!x. x IN s ==> ((\n. u n x) sums g x) ns)
        ==> g absolutely_integrable_on s /\
            ((\n. integral s (u n)) sums integral s g) ns`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ai") (CONJUNCTS_THEN2 (LABEL_TAC "ib")
    (CONJUNCTS_THEN2 (LABEL_TAC "sb") (CONJUNCTS_THEN2 (LABEL_TAC "sx")
     (LABEL_TAC "gx"))))) THEN
  SUBGOAL_THEN `!n. n IN ns ==> &0 <= (b:num->real) n` (LABEL_TAC "bpos") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REMOVE_THEN "ib" (MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `drop`) THEN REWRITE_TAC[LIFT_DROP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    REWRITE_TAC[LIFT_DROP; NORM_POS_LE] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. (\x. lift(sum (ns INTER (0..N))
                      (\n. norm((u:num->real^M->complex) n x))))
        integrable_on s /\
        integral s (\x. lift(sum (ns INTER (0..N))
                                 (\n. norm((u:num->real^M->complex) n x)))) =
        lift(sum (ns INTER (0..N)) b)`
  (LABEL_TAC "pN") THENL
   [GEN_TAC THEN REWRITE_TAC[LIFT_SUM; o_DEF] THEN
    SUBGOAL_THEN
     `!n. n IN ns INTER (0..N)
          ==> (\x. lift(norm((u:num->real^M->complex) n x))) integrable_on s`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_INTER] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN ASM_SIMP_TAC[ETA_AX];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\n x. lift(norm((u:num->real^M->complex) n x))`;
                   `s:real^M->bool`; `ns INTER (0..N)`] INTEGRAL_VSUM) THEN
    MP_TAC(ISPECL [`\n x. lift(norm((u:num->real^M->complex) n x))`;
                   `s:real^M->bool`; `ns INTER (0..N)`] INTEGRABLE_VSUM) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[FINITE_INTER_NUMSEG] THEN
    DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[IN_INTER];
    ALL_TAC] THEN
  ABBREV_TAC
   `h = \x. lift(real_infsum ns (\n. norm((u:num->real^M->complex) n x)))` THEN
  MP_TAC(ISPECL
   [`\N x. lift(sum (ns INTER (0..N))
                    (\n. norm((u:num->real^M->complex) n x)))`;
    `h:real^M->real^1`; `s:real^M->bool`] MONOTONE_CONVERGENCE_INCREASING) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      REWRITE_TAC[FINITE_INTER_NUMSEG; NORM_POS_LE] THEN
      SIMP_TAC[SUBSET; IN_INTER; IN_NUMSEG; ARITH_RULE `x <= k ==>
        x <= SUC k`];
      X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN EXPAND_TAC "h" THEN
      REMOVE_THEN "sx" (MP_TAC o SPEC `x:real^M`) THEN
      ASM_REWRITE_TAC[GSYM REAL_SUMS_INFSUM; real_sums; TENDSTO_REAL] THEN
      REWRITE_TAC[o_DEF];
      ASM_REWRITE_TAC[BOUNDED_POS; FORALL_IN_GSPEC; IN_UNIV; NORM_LIFT] THEN
      EXISTS_TAC `abs(real_infsum ns (b:num->real)) + &1` THEN CONJ_TAC THENL
       [REAL_ARITH_TAC;
        GEN_TAC THEN
        MATCH_MP_TAC(REAL_ARITH
         `&0 <= x /\ x <= y ==> abs x <= abs y + &1`) THEN
        ASM_SIMP_TAC[SUM_POS_LE; FINITE_INTER_NUMSEG; IN_INTER] THEN
        MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM THEN ASM_SIMP_TAC[]]];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `!N x. x IN s
          ==> norm(vsum (ns INTER (0..N)) (\n. (u:num->real^M->complex) n x))
              <= drop(h x)`
  (LABEL_TAC "dom") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum (ns INTER (0..N)) (\n. norm((u:num->real^M->complex) n x))`
    THEN SIMP_TAC[VSUM_NORM; FINITE_INTER_NUMSEG] THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[LIFT_DROP] THEN
    MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM THEN ASM_SIMP_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\N x. vsum (ns INTER (0..N)) (\n. (u:num->real^M->complex) n x)`;
    `g:real^M->complex`; `h:real^M->real^1`; `s:real^M->bool`]
   DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `N:num` THEN
      MP_TAC(ISPECL [`u:num->real^M->complex`; `s:real^M->bool`;
                     `ns INTER (0..N)`] INTEGRABLE_VSUM) THEN
      REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_INTER_NUMSEG; IN_INTER;
                   ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
      X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
      REMOVE_THEN "gx" (MP_TAC o SPEC `x:real^M`) THEN
      ASM_REWRITE_TAC[sums]];
    STRIP_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_INTEGRABLE_BOUND THEN
    EXISTS_TAC `h:real^M->real^1` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
    EXISTS_TAC `\N. vsum (ns INTER (0..N)) (\n. (u:num->real^M->complex) n x)`
    THEN REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [REMOVE_THEN "gx" (MP_TAC o SPEC `x:real^M`) THEN
      ASM_REWRITE_TAC[sums];
      MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[sums] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      LIM_TRANSFORM_EVENTUALLY)) THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `N:num` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`u:num->real^M->complex`; `s:real^M->bool`;
                   `ns INTER (0..N)`] INTEGRAL_VSUM) THEN
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_INTER_NUMSEG; IN_INTER;
                 ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]]);;

(* ------------------------------------------------------------------------- *)
(* The Gamma integral with a scale: int_0^inf e^(-c t) t^(s-1) dt.           *)
(* ------------------------------------------------------------------------- *)

let CPOW_CX_POS = prove
 (`!t w. &0 < t ==> Cx t cpow w = cexp(w * Cx(log t))`,
  SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG]);;

let MELLIN_EXP = prove
 (`!c s. &0 < c /\ &0 < Re s
         ==> ((\t. cexp(--(Cx c * Cx(drop t))) * Cx(drop t) cpow (s - Cx(&1)))
              has_integral (cgamma s / Cx c cpow s)) {t | &0 <= drop t}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `s:complex` EULER_HAS_INTEGRAL_CGAMMA) THEN
    ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:real`; `vec 0:real^1`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_AFFINITY)) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ; DIMINDEX_1; REAL_POW_1; VECTOR_ADD_RID;
               VECTOR_MUL_RZERO; VECTOR_NEG_0; DROP_CMUL] THEN
  SUBGOAL_THEN `IMAGE (\x. inv c % x) {t | &0 <= drop t} = {t | &0 <= drop t}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^1` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[DROP_CMUL] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      DISCH_TAC THEN EXISTS_TAC `c % y:real^1` THEN
      ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ;
                   VECTOR_MUL_LID; DROP_CMUL; REAL_LE_MUL; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(Cx c cpow (s - Cx(&1)))` o
    MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  SUBGOAL_THEN `~(Cx c = Cx(&0)) /\ ~(Cx c cpow (s - Cx(&1)) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CPOW_EQ_0; CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(Cx c cpow (s - Cx(&1))) * inv(abs c) % cgamma s =
    cgamma s / Cx c cpow s`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `Cx c cpow s = Cx c cpow (s - Cx(&1)) * Cx c` SUBST1_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [COMPLEX_RING `s = (s - Cx(&1)) + Cx(&1)`] THEN
      ASM_REWRITE_TAC[CPOW_ADD; CPOW_N; COMPLEX_POW_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_CMUL; REAL_ARITH `&0 < c ==> abs c = c`; CX_INV] THEN
    UNDISCH_TAC `~(Cx c cpow (s - Cx(&1)) = Cx(&0))` THEN
    UNDISCH_TAC `~(Cx c = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_EQ) THEN
  X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CX_MUL; CPOW_MUL_REAL; REAL_CX; RE_CX; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[CEXP_NEG] THEN
  MP_TAC(SPEC `Cx c * Cx(drop t)` CEXP_NZ) THEN
  UNDISCH_TAC `~(Cx c cpow (s - Cx(&1)) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Real-valued integrands, and the inversion t |-> 1/t of [1,inf) onto (0,1].*)
(* ------------------------------------------------------------------------- *)

let HAS_INTEGRAL_NORM_REAL = prove
 (`!f:real^M->complex s z.
        (!x. x IN s ==> real(f x)) /\ (!x. x IN s ==> &0 <= Re(f x)) /\
        (f has_integral z) s
        ==> ((\x. lift(norm(f x))) has_integral lift(Re z)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^M->complex`; `z:complex`; `s:real^M->bool`;
                 `\w:complex. lift(Re w)`] HAS_INTEGRAL_LINEAR) THEN
  ASM_REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
   [REWRITE_TAC[RE_DEF; LINEAR_LIFT_COMPONENT]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_EQ) THEN
  ASM_SIMP_TAC[REAL_NORM_POS]);;

let INVERSION_CHANGE_OF_VARIABLES = prove
 (`!f:real^1->complex.
        f absolutely_integrable_on {t | &0 < drop t /\ drop t <= &1}
        ==> (\t. Cx(inv(drop t pow 2)) * f(lift(inv(drop t))))
            absolutely_integrable_on {t | &1 <= drop t} /\
            integral {t | &1 <= drop t}
              (\t. Cx(inv(drop t pow 2)) * f(lift(inv(drop t)))) =
            integral {t | &0 < drop t /\ drop t <= &1} f`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:real^1->complex`; `\x:real^1. lift(inv(drop x))`;
                 `\x:real. --inv(x pow 2)`; `{t:real^1 | &1 <= drop t}`;
                 `integral {t | &0 < drop t /\ drop t <= &1}
                           (f:real^1->complex)`]
    HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[LEBESGUE_MEASURABLE_CLOSED; CLOSED_HALFLINE_DROP] THEN
    CONJ_TAC THENL
     [SIMP_TAC[LIFT_EQ; REAL_EQ_INV2; DROP_EQ]; ALL_TAC] THEN
    X_GEN_TAC `x:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    MP_TAC(SPEC `drop x` HAS_REAL_DERIVATIVE_INV_BASIC) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; LIFT_DROP] THEN
    REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x. lift(inv(drop x))) {t | &1 <= drop t} =
    {t | &0 < drop t /\ drop t <= &1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^1` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:real^1` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[LIFT_DROP] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[]];
      STRIP_TAC THEN EXISTS_TAC `lift(inv(drop y))` THEN
      ASM_SIMP_TAC[LIFT_DROP; REAL_INV_INV; REAL_INV_1_LE]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_INV; REAL_ABS_POW; REAL_POW2_ABS;
                  COMPLEX_CMUL] THEN
  DISCH_THEN ACCEPT_TAC);;

let CPOW_INVERSION = prove
 (`!k s y. &0 < y
           ==> Cx(inv(y pow 2)) * Cx y pow k * Cx(inv y) cpow (s - Cx(&1)) =
               Cx y cpow (Cx(&k) - s - Cx(&1))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CPOW_CX_POS; REAL_LT_INV; LOG_INV] THEN
  SUBGOAL_THEN
   `Cx(inv(y pow 2)) = cexp(--(Cx(&2) * Cx(log y))) /\
    Cx y pow k = cexp(Cx(&k) * Cx(log y))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[CEXP_NEG; CEXP_N; GSYM CX_EXP; EXP_LOG; CX_INV; CX_POW];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN REWRITE_TAC[CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Hecke's completed L-function as an integral over [1,inf), and the         *)
(* functional equation Lambda(k - s) = i^k Lambda(s).                        *)
(* ------------------------------------------------------------------------- *)

let hlambda = new_definition
 `hlambda k f s =
    integral {t | &1 <= drop t}
     (\t. f(ii * Cx(drop t)) *
          (Cx(drop t) cpow (s - Cx(&1)) +
           ii pow k * Cx(drop t) cpow (Cx(&k) - s - Cx(&1))))`;;

(* ------------------------------------------------------------------------- *)
(* The q-series on the imaginary axis and the Mellin transform of its terms. *)
(* ------------------------------------------------------------------------- *)

let MELLIN_KERNEL_REAL = prove
 (`!c x t. &0 <= t
           ==> real(cexp(--(Cx c * Cx t)) * Cx t cpow Cx x) /\
               &0 <= Re(cexp(--(Cx c * Cx t)) * Cx t cpow Cx x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_EXP] THEN
  ASM_CASES_TAC `t = &0` THEN
  ASM_REWRITE_TAC[cpow; COMPLEX_MUL_RZERO; REAL_CX; RE_CX; REAL_LE_REFL] THEN
  ASM_SIMP_TAC[CX_INJ; GSYM CX_LOG;
               REAL_ARITH `&0 <= t /\ ~(t = &0) ==> &0 < t`;
               GSYM CX_MUL; GSYM CX_EXP; REAL_CX; RE_CX; REAL_LE_MUL;
               REAL_EXP_POS_LE]);;

let MELLIN_EXP_TERM = prove
 (`!a c s. &0 < c /\ &0 < Re s
           ==> ((\t. a * (cexp(--(Cx c * Cx(drop t))) *
                          Cx(drop t) cpow (s - Cx(&1))))
                has_integral (a * (cgamma s / Cx c cpow s)))
               {t | &0 <= drop t} /\
               ((\t. lift(norm(a * (cexp(--(Cx c * Cx(drop t))) *
                                    Cx(drop t) cpow (s - Cx(&1))))))
                has_integral
                lift(norm a * Re(cgamma(Cx(Re s)) / Cx c cpow Cx(Re s))))
               {t | &0 <= drop t}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN ASM_SIMP_TAC[MELLIN_EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\t. lift(norm(cexp(--(Cx c * Cx(drop t))) *
                    Cx(drop t) cpow (Cx(Re s) - Cx(&1)))))
     has_integral lift(Re(cgamma(Cx(Re s)) / Cx c cpow Cx(Re s))))
    {t | &0 <= drop t}`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_NORM_REAL THEN
    ASM_SIMP_TAC[MELLIN_EXP; RE_CX; IN_ELIM_THM; GSYM CX_SUB;
                 MELLIN_KERNEL_REAL];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `norm(a:complex)` o MATCH_MP HAS_INTEGRAL_CMUL) THEN
  REWRITE_TAC[GSYM LIFT_CMUL] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_INTEGRAL_EQ) THEN
  X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_CASES_TAC `drop t = &0` THEN ASM_REWRITE_TAC[cpow] THEN
  SUBGOAL_THEN `&0 < drop t` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM cpow; NORM_CPOW_REAL; REAL_CX; RE_CX; RE_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Hecke: Lambda(s) = (2 pi)^(-s) Gamma(s) L(f,s) for Re s > k/2 + 1.        *)
(* ------------------------------------------------------------------------- *)

let LEBESGUE_MEASURABLE_UNIT_HALFOPEN = prove
 (`lebesgue_measurable {t:real^1 | &0 < drop t /\ drop t <= &1}`,
  SUBGOAL_THEN
   `{t:real^1 | &0 < drop t /\ drop t <= &1} =
    {t | t$1 > &0} INTER {t | t$1 <= &1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; drop; real_gt]; ALL_TAC] THEN
  MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN
  SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; LEBESGUE_MEASURABLE_CLOSED;
           OPEN_HALFSPACE_COMPONENT_GT; CLOSED_HALFSPACE_COMPONENT_LE]);;

(* ------------------------------------------------------------------------- *)
(* Termwise integration under a dominating function.                         *)
(* ------------------------------------------------------------------------- *)

let SERIES_INTEGRAL_DOMINATED = prove
 (`!u:num->real^M->complex g h s ns.
        (!n. n IN ns ==> u n integrable_on s) /\
        h integrable_on s /\
        (!x N. x IN s
               ==> sum (ns INTER (0..N)) (\n. norm(u n x)) <= drop(h x)) /\
        (!x. x IN s ==> ((\n. u n x) sums g x) ns)
        ==> g integrable_on s /\
            ((\n. integral s (u n)) sums integral s g) ns`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\N x. vsum (ns INTER (0..N)) (\n. (u:num->real^M->complex) n x)`;
    `g:real^M->complex`; `h:real^M->real^1`; `s:real^M->bool`]
   DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `N:num` THEN
      MP_TAC(ISPECL [`u:num->real^M->complex`; `s:real^M->bool`;
                     `ns INTER (0..N)`] INTEGRABLE_VSUM) THEN
      REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_INTER_NUMSEG; IN_INTER];
      MAP_EVERY X_GEN_TAC [`N:num`; `x:real^M`] THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum (ns INTER (0..N)) (\n. norm((u:num->real^M->complex) n x))` THEN
      ASM_SIMP_TAC[VSUM_NORM; FINITE_INTER_NUMSEG];
      X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[sums]];
    STRIP_TAC THEN ASM_REWRITE_TAC[sums] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      LIM_TRANSFORM_EVENTUALLY)) THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `N:num` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`u:num->real^M->complex`; `s:real^M->bool`;
                   `ns INTER (0..N)`] INTEGRAL_VSUM) THEN
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_INTER_NUMSEG; IN_INTER]]);;

let EXP_PARTIAL_SUM_LE = prove
 (`!x N. &0 <= x ==> sum(0..N) (\m. x pow m / &(FACT m)) <= exp x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\m. x pow m / &(FACT m)) real_sums exp x) (from 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_SUMS_COMPLEX; o_DEF; CX_DIV; CX_POW; CX_EXP;
                CEXP_CONVERGES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\m. x pow m / &(FACT m)`; `from 0`; `N:num`]
    REAL_PARTIAL_SUMS_LE_INFSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
      ASM_MESON_TAC[real_summable]];
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN
    REWRITE_TAC[FROM_0; INTER_UNIV]]);;

(* ------------------------------------------------------------------------- *)
(* Lambda(s) as a power series in s - 1: the terms, their continuity,        *)
(* domination and integrability.                                             *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_ON_CLOG_DROP = prove
 (`(\t. clog(Cx(drop t))) continuous_on {t | &1 <= drop t}`,
  SUBGOAL_THEN `(\t. clog(Cx(drop t))) = clog o (\t. Cx(drop t))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_CLOG THEN
    REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE; IN_ELIM_THM; RE_CX] THEN
    REAL_ARITH_TAC]);;

let CONTINUOUS_ON_IMAG_AXIS = prove
 (`!f:complex->complex.
        f continuous_on upper_halfplane
        ==> (\t. f(ii * Cx(drop t))) continuous_on {t | &1 <= drop t}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\t. f(ii * Cx(drop t))) = (f:complex->complex) o (\t. ii * Cx(drop t))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
    MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_UPPER_HALFPLANE;
                    IM_MUL_II; RE_CX] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The analytic continuation of L(f,s), and the case of Delta.               *)
(* ------------------------------------------------------------------------- *)

let lfunction = new_definition
 `lfunction k f s = Cx(&2 * pi) cpow s * inv(cgamma s) * hlambda k f s`;;
the_interface := mf_lfunction_saved_interface;;
