(* ========================================================================= *)
(* Continuity of parametric integrals (Lebesgue integral over a set s of     *)
(* real^N with a parameter t in real^M): if every slice f t is measurable    *)
(* on s, all slices are dominated by one integrable g, and t |-> f t x is    *)
(* continuous for each x in s, then t |-> integral s (f t) is continuous,    *)
(* both within a set at a point and on a set (dominated convergence).        *)
(* Generic lemmas.                                                           *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;

let PARAMETRIC_INTEGRAL_CONTINUOUS_WITHIN = prove
 (`!(f:real^M->real^N->real^P) (g:real^N->real^1) (s:real^N->bool)
    (u:real^M->bool) (t0:real^M).
     t0 IN u /\
     (!t. t IN u ==> (f t) measurable_on s) /\ g integrable_on s /\
     (!t x. t IN u /\ x IN s ==> norm(f t x) <= drop(g x)) /\
     (!x. x IN s ==> (\t. f t x) continuous (at t0 within u))
     ==> (\t. integral s (f t)) continuous (at t0 within u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTINUOUS_WITHIN_SEQUENTIALLY] THEN
  X_GEN_TAC `tt:num->real^M` THEN STRIP_TAC THEN REWRITE_TAC[o_DEF] THEN
  MP_TAC(ISPECL [`\n:num. (f:real^M->real^N->real^P) (tt n)`;
                 `(f:real^M->real^N->real^P) t0`; `g:real^N->real^1`;
                 `s:real^N->bool`] DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `k:num` THEN
      MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
      EXISTS_TAC `g:real^N->real^1` THEN ASM_SIMP_TAC[];
      X_GEN_TAC `x:real^N` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real^N`) THEN
      ASM_REWRITE_TAC[CONTINUOUS_WITHIN_SEQUENTIALLY] THEN
      DISCH_THEN(MP_TAC o SPEC `tt:num->real^M`) THEN
      ASM_REWRITE_TAC[o_DEF]];
    SIMP_TAC[]]);;

let PARAMETRIC_INTEGRAL_CONTINUOUS_ON = prove
 (`!(f:real^M->real^N->real^P) (g:real^N->real^1) (s:real^N->bool)
    (u:real^M->bool).
     (!t. t IN u ==> (f t) measurable_on s) /\ g integrable_on s /\
     (!t x. t IN u /\ x IN s ==> norm(f t x) <= drop(g x)) /\
     (!x. x IN s ==> (\t. f t x) continuous_on u)
     ==> (\t. integral s (f t)) continuous_on u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
  X_GEN_TAC `t0:real^M` THEN DISCH_TAC THEN
  MATCH_MP_TAC PARAMETRIC_INTEGRAL_CONTINUOUS_WITHIN THEN
  EXISTS_TAC `g:real^N->real^1` THEN
  ASM_SMT_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN]);;
