(* ========================================================================= *)
(* Integrals on measure spaces.                                              *)
(*                                                                           *)
(* For m:A measure_space (FLT/measurespace.ml): the integral of positive     *)
(* functions by increasing step functions, the monotone convergence theorem, *)
(* additivity and linearity of measure_real_integral, the vector integral    *)
(* measure_integral (componentwise), integrals of functions equal almost     *)
(* everywhere, and the bridge from lebesgue_measure to the Multivariate      *)
(* integral (real_integral, integral, has_integral).                         *)
(* ========================================================================= *)

needs "FLT/measurespace.ml";;

(* ------------------------------------------------------------------------- *)
(* Real integrals of decreasing positive functions (Markov-type bounds) used *)
(* by the positive integral.                                                 *)
(* ------------------------------------------------------------------------- *)

let HAS_REAL_INTEGRAL_TRANSLATION = prove
 (`!f:real->real i s a.
        ((\x. f(a + x)) has_real_integral i) s <=>
        (f has_real_integral i) (IMAGE (\x. a + x) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_real_integral] THEN
  SUBGOAL_THEN
   `IMAGE lift (IMAGE (\x. a + x) s) =
    IMAGE (\y. lift a + y) (IMAGE lift s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF; LIFT_ADD]; ALL_TAC] THEN
  REWRITE_TAC[GSYM HAS_INTEGRAL_TRANSLATION] THEN
  REWRITE_TAC[o_DEF; DROP_ADD; LIFT_DROP]);;

let REAL_LEBESGUE_MEASURABLE_POS = prove
 (`real_lebesgue_measurable {t:real | &0 < t}`,
  MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_OPEN THEN
  REWRITE_TAC[GSYM real_gt; REAL_OPEN_HALFSPACE_GT]);;

let REAL_MEASURABLE_ON_DECREASING_POS = prove
 (`!h:real->real.
        (!x y. &0 < x /\ x <= y ==> h y <= h x)
        ==> h real_measurable_on {t | &0 < t}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_MEASURABLE_ON_LIMIT THEN
  MAP_EVERY EXISTS_TAC
   [`\n t. (h:real->real)(max t (inv(&n + &1)))`; `{}:real->bool`] THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_EMPTY; DIFF_EMPTY; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC REAL_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    EXISTS_TAC `(:real)` THEN
    REWRITE_TAC[SUBSET_UNIV; REAL_LEBESGUE_MEASURABLE_POS] THEN
    MATCH_MP_TAC REAL_MEASURABLE_ON_DECREASING_UNIV THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(SPEC `&n + &1:real` REAL_LT_INV) THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC REALLIM_EVENTUALLY THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    MP_TAC(SPEC `x:real` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `inv(&n + &1) <= inv(&N:real)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; REAL_OF_NUM_ADD;
                   REAL_OF_NUM_LE] THEN
      ASM_ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

let REAL_INTEGRABLE_DECREASING_POS_BOUND = prove
 (`!h g:real->real.
        (!x y. &0 < x /\ x <= y ==> h y <= h x) /\
        (!x. &0 < x ==> &0 <= h x /\ h x <= g x) /\
        g real_integrable_on {t | &0 < t}
        ==> h real_integrable_on {t | &0 < t}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
  EXISTS_TAC `g:real->real` THEN
  ASM_SIMP_TAC[REAL_MEASURABLE_ON_DECREASING_POS; IN_ELIM_THM] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= (a:real) /\ a <= b ==> abs a <= b`) THEN
  ASM_SIMP_TAC[]);;

let HAS_REAL_INTEGRAL_STEP_POS = prove
 (`!b c. &0 <= b
         ==> ((\t. if t <= b then c else &0) has_real_integral (c * b))
             {t | &0 < t}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\t. if t IN {t | t <= b} then c else &0) has_real_integral (c * b))
    {t | &0 < t}`
  MP_TAC THENL
   [REWRITE_TAC[HAS_REAL_INTEGRAL_RESTRICT_INTER];
    REWRITE_TAC[IN_ELIM_THM]] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE_SET THEN
  EXISTS_TAC `real_interval[&0,b]` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{&0:real}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_DIFF; IN_UNION;
                IN_ELIM_THM; IN_INTER; IN_REAL_INTERVAL; IN_SING] THEN
    REAL_ARITH_TAC;
    SUBGOAL_THEN `(c:real) * b = c * (b - &0)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC HAS_REAL_INTEGRAL_CONST] THEN
    ASM_REWRITE_TAC[]]);;

let REAL_INTEGRAL_DECREASING_POS_MARKOV = prove
 (`!h:real->real t.
        (!x y. &0 < x /\ x <= y ==> h y <= h x) /\
        (!x. &0 < x ==> &0 <= h x) /\
        h real_integrable_on {s | &0 < s} /\ &0 < t
        ==> t * h t <= real_integral {s | &0 < s} h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:real`; `(h:real->real) t`] HAS_REAL_INTEGRAL_STEP_POS) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `real_integral {s | &0 < s} (\s. if s <= t then (h:real->real) t else &0)`
  THEN CONJ_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[real_integrable_on];
      X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[]]]);;

let HAS_REAL_INTEGRAL_SHIFT_POS = prove
 (`!G:real->real c M.
        &0 < c /\ (!s. s < &0 ==> G s = M) /\
        G real_integrable_on {t | &0 < t}
        ==> ((\t. G(t - c)) has_real_integral
             (c * M + real_integral {t | &0 < t} G)) {t | &0 < t}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\t. (G:real->real)(t - c)) = (\t. G(--c + t))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[HAS_REAL_INTEGRAL_TRANSLATION]] THEN
  SUBGOAL_THEN
   `IMAGE (\x. --(c:real) + x) {t | &0 < t} =
    {s | --c < s /\ s <= &0} UNION {t | &0 < t}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNION; IN_ELIM_THM] THEN
    X_GEN_TAC `s:real` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REAL_ARITH_TAC;
      DISCH_TAC THEN EXISTS_TAC `c + s:real` THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_UNION THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE_FINITE THEN
    MAP_EVERY EXISTS_TAC [`\x:real. M:real`; `{&0:real}`] THEN
    REWRITE_TAC[FINITE_SING; IN_DIFF; IN_ELIM_THM; IN_SING] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE_SET THEN
    EXISTS_TAC `real_interval[--c,&0]` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{--c:real}` THEN
      REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_DIFF; IN_UNION;
                  IN_ELIM_THM; IN_REAL_INTERVAL; IN_SING] THEN
      REAL_ARITH_TAC;
      SUBGOAL_THEN `(c:real) * M = M * (&0 - --c)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC HAS_REAL_INTEGRAL_CONST] THEN
      ASM_REAL_ARITH_TAC];
    ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL];
    MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{}:real->bool` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_EMPTY; SUBSET; IN_INTER; IN_ELIM_THM;
                NOT_IN_EMPTY] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The positive integral: integrability and value from the level sets.       *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE = prove
 (`!m (f:A->real).
        measure_real_integrable m f ==> measure_measurable m (lift o f)`,
  SIMP_TAC[measure_real_integrable]);;

let MEASURE_REAL_INTEGRABLE_POS = prove
 (`!m (f:A->real).
        (!x. x IN measure_carrier m ==> &0 <= f x)
        ==> (measure_real_integrable m f <=>
             measure_measurable m (lift o f) /\
             (!t. &0 < t ==> {x | x IN measure_carrier m /\ t < f x} IN
               measure_finite m) /\
             (\t. measure_value m {x | x IN measure_carrier m /\ t < f x})
               real_integrable_on {t | &0 < t})`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_real_integrable] THEN
  SUBGOAL_THEN
   `!t. {x | x IN measure_carrier m /\ t < abs((f:A->real) x)} = {x | x IN
     measure_carrier m /\ t < (f:A->real) x}`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `(x:A) IN measure_carrier m` THEN
  ASM_SIMP_TAC[REAL_ARITH `!y:real. &0 <= y ==> abs y = y`]);;

let MEASURE_REAL_INTEGRAL_POS = prove
 (`!m (f:A->real).
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        measure_real_integrable m f
        ==> measure_real_integral m f =
            real_integral {t | &0 < t} (\t. measure_value m {x | x IN
              measure_carrier m /\ t < f x})`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[measure_real_integral] THEN
  MATCH_MP_TAC(REAL_ARITH `!a b. b = &0 ==> a - b = a:real`) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `real_integral {t | &0 < t} (\t. &0)` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]] THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `t:real` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `{x | x IN measure_carrier m /\ t < --((f:A->real) x)} = {}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[REAL_ARITH `!a t. &0 <= (a:real) /\ &0 < t ==> ~(t < --a)`];
    REWRITE_TAC[MEASURE_VALUE_EMPTY]]);;

let MEASURE_LEVEL_DECREASING = prove
 (`!m (f:A->real).
        (!t. &0 < t ==> {x | x IN measure_carrier m /\ t < f x} IN
          measure_finite m)
        ==> !s t. &0 < s /\ s <= t
                  ==> measure_value m {x | x IN measure_carrier m /\ t < f x}
                    <= measure_value m {x | x IN measure_carrier m /\ s < f x}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_VALUE_MONO THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_IMP_SETS THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[REAL_LET_TRANS]]);;

let MEASURE_REAL_INTEGRABLE_POS_MONO = prove
 (`!m (f:A->real) g.
        measure_measurable m (lift o f) /\ measure_real_integrable m g /\
        (!x. x IN measure_carrier m ==> &0 <= f x /\ f x <= g x)
        ==> measure_real_integrable m f /\
            measure_real_integral m f <= measure_real_integral m g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN measure_carrier m ==> &0 <= (g:A->real) x`
  ASSUME_TAC THENL [ASM_MESON_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
    MEASURE_REAL_INTEGRABLE_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`] MEASURE_MEASURABLE_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!t. &0 < t
        ==> {x | x IN measure_carrier m /\ t < (f:A->real) x} IN measure_finite
          m /\
            measure_value m {x | x IN measure_carrier m /\ t < (f:A->real) x}
              <= measure_value m {x | x IN measure_carrier m /\ t < (g:A->real)
                x}`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `{x | x IN measure_carrier m /\ t < (f:A->real) x} SUBSET {x |
      x IN measure_carrier m /\ t < (g:A->real) x}` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[REAL_LTE_TRANS];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC `{x | x IN measure_carrier m /\ t < (g:A->real) x}` THEN
        ASM_SIMP_TAC[];
      MATCH_MP_TAC MEASURE_VALUE_MONO THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. measure_value m {x | x IN measure_carrier m /\ t < (f:A->real) x})
     real_integrable_on {t | &0 < t}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_DECREASING_POS_BOUND THEN
    EXISTS_TAC `\t. measure_value m {x | x IN measure_carrier m /\ t <
      (g:A->real) x}` THEN
    ASM_REWRITE_TAC[MEASURE_VALUE_POS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_LEVEL_DECREASING THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`]
    MEASURE_REAL_INTEGRABLE_POS) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN
  MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

let MEASURE_REAL_INTEGRAL_POS_STEP = prove
 (`!m (f:A->real) e c.
        measure_real_integrable m f /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        e IN measure_finite m /\ &0 < c
        ==> measure_real_integrable m
              (\x. f x + (if x IN e then c else &0)) /\
            measure_real_integral m (\x. f x + (if x IN e then c else &0)) =
            measure_real_integral m f + c * measure_value m e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:A->bool) SUBSET measure_carrier m /\ e IN measure_sets m`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_FINITE_SUBSET_CARRIER; MEASURE_FINITE_IMP_SETS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`]
    MEASURE_REAL_INTEGRABLE_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`] MEASURE_MEASURABLE_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!t. &0 < t
        ==> measure_value m {x | x IN measure_carrier m /\ t < (f:A->real) x} =
            measure_value m ({x | x IN measure_carrier m /\ t < (f:A->real) x}
              DIFF e) +
            measure_value m ({x | x IN measure_carrier m /\ t < (f:A->real) x}
              INTER e)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `{x | x IN measure_carrier m /\ t <
      (f:A->real) x} DIFF e`; `{x | x IN measure_carrier m /\ t < (f:A->real)
        x} INTER e`]
      MEASURE_VALUE_DISJOINT_UNION) THEN
    ASM_SIMP_TAC[MEASURE_FINITE_DIFF; MEASURE_FINITE_INTER] THEN
    ANTS_TAC THENL [SET_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 < t
        ==> {x | x IN measure_carrier m /\ t < (f:A->real) x + (if x IN e then
          c else &0)} IN measure_finite m /\
            measure_value m {x | x IN measure_carrier m /\ t < (f:A->real) x +
              (if x IN e then c else &0)} =
            measure_value m ({x | x IN measure_carrier m /\ t < (f:A->real) x}
              DIFF e) +
            measure_value m ({x | x IN measure_carrier m /\ t - c < (f:A->real)
              x} INTER e)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `{x | x IN measure_carrier m /\ t < (f:A->real) x + (if x IN e
      then c else &0)} = ({x | x IN measure_carrier m /\ t < (f:A->real) x}
        DIFF e) UNION ({x | x IN measure_carrier m /\ t - c < (f:A->real) x}
          INTER e)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION; IN_DIFF; IN_INTER] THEN
      X_GEN_TAC `x:A` THEN
      MAP_EVERY ASM_CASES_TAC [`(x:A) IN e`; `(x:A) IN measure_carrier m`] THEN
      ASM_REWRITE_TAC[REAL_ADD_RID] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN measure_carrier m /\ t < (f:A->real) x} DIFF e IN
       measure_finite m /\
      {x | x IN measure_carrier m /\ t - c < (f:A->real) x} INTER e IN
        measure_finite m`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_FINITE_DIFF THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN EXISTS_TAC `e:A->bool` THEN
        ASM_SIMP_TAC[INTER_SUBSET; MEASURE_SETS_INTER]];
      ASM_SIMP_TAC[MEASURE_FINITE_UNION] THEN
      MATCH_MP_TAC MEASURE_VALUE_DISJOINT_UNION THEN ASM_REWRITE_TAC[] THEN
      SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. measure_value m ({x | x IN measure_carrier m /\ t < (f:A->real) x}
     DIFF e)) real_integrable_on {t | &0 < t}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_DECREASING_POS_BOUND THEN
    EXISTS_TAC `\t. measure_value m {x | x IN measure_carrier m /\ t <
      (f:A->real) x}` THEN
    ASM_REWRITE_TAC[MEASURE_VALUE_POS] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`s:real`; `t:real`] THEN STRIP_TAC THEN
      MATCH_MP_TAC MEASURE_VALUE_MONO THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_SETS_DIFF THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC MEASURE_FINITE_DIFF THEN ASM_SIMP_TAC[];
        REWRITE_TAC[SUBSET; IN_DIFF; IN_ELIM_THM] THEN
        ASM_SMT_TAC[REAL_LET_TRANS]];
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[REAL_LE_ADDR; MEASURE_VALUE_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\s. measure_value m ({x | x IN measure_carrier m /\ s < (f:A->real) x}
     INTER e)) real_integrable_on {t | &0 < t}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_DECREASING_POS_BOUND THEN
    EXISTS_TAC `\t. measure_value m {x | x IN measure_carrier m /\ t <
      (f:A->real) x}` THEN
    ASM_REWRITE_TAC[MEASURE_VALUE_POS] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`s:real`; `t:real`] THEN STRIP_TAC THEN
      MATCH_MP_TAC MEASURE_VALUE_MONO THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[MEASURE_FINITE_INTER];
        REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
        ASM_SMT_TAC[REAL_LET_TRANS]];
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[REAL_LE_ADDL; MEASURE_VALUE_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s < &0 ==> measure_value m ({x | x IN measure_carrier m /\ s <
     (f:A->real) x} INTER e) = measure_value m e`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    ASM_SMT_TAC[SUBSET; REAL_LTE_TRANS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. measure_value m ({x | x IN measure_carrier m /\ s <
    (f:A->real) x} INTER e)`; `c:real`;
                 `measure_value m (e:A->bool)`] HAS_REAL_INTEGRAL_SHIFT_POS)
                   THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `((\t. measure_value m {x | x IN measure_carrier m /\ t < (f:A->real) x +
     (if x IN e then c else &0)}) has_real_integral
     (real_integral {t | &0 < t} (\t. measure_value m ({x | x IN
       measure_carrier m /\ t < (f:A->real) x} DIFF e)) +
      (c * measure_value m e +
       real_integral {t | &0 < t} (\s. measure_value m ({x | x IN
         measure_carrier m /\ s < (f:A->real) x} INTER e)))))
    {t | &0 < t}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC `\t. measure_value m ({x | x IN measure_carrier m /\ t <
      (f:A->real) x} DIFF e) +
                    measure_value m ({x | x IN measure_carrier m /\ t - c <
                      (f:A->real) x} INTER e)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN
      ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN measure_carrier m ==> &0 <= (f:A->real) x + (if x IN e then c else
     &0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_ADD THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m (\x. (f:A->real) x + (if x IN e then c else &0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `\x. (f:A->real) x + (if x IN e then c
     else &0)`]
      MEASURE_REAL_INTEGRABLE_POS) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_ADD THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_INDICATOR];
      ASM_SIMP_TAC[];
      ASM_SMT_TAC[real_integrable_on]];
    ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN
   `real_integral {t | &0 < t} (\t. measure_value m {x | x IN measure_carrier m
     /\ t < (f:A->real) x}) =
    real_integral {t | &0 < t} (\t. measure_value m ({x | x IN measure_carrier
      m /\ t < (f:A->real) x} DIFF e)) +
    real_integral {t | &0 < t} (\s. measure_value m ({x | x IN measure_carrier
      m /\ s < (f:A->real) x} INTER e))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `real_integral {t | &0 < t}
                 (\t. measure_value m ({x | x IN measure_carrier m /\ t <
                   (f:A->real) x} DIFF e) +
                      measure_value m ({x | x IN measure_carrier m /\ t <
                        (f:A->real) x} INTER e))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_INTEGRAL_ADD THEN ASM_REWRITE_TAC[]];
    MATCH_ACCEPT_TAC(REAL_ARITH `!a g d:real. a + (d + g) = (a + g) + d`)]);;

(* ------------------------------------------------------------------------- *)
(* Monotone convergence and positive step functions.                         *)
(* ------------------------------------------------------------------------- *)

let REALLIM_INCREASING_LE = prove
 (`!(s:num->real) l n.
        (!k. s k <= s (SUC k)) /\ (s ---> l) sequentially ==> s n <= l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND) THEN
  EXISTS_TAC `s:num->real` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
  EXISTS_TAC `n:num` THEN
  MP_TAC(ISPEC `\i j. (s:num->real) i <= s j` TRANSITIVE_STEPWISE_LE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_REFL] THEN MESON_TAC[REAL_LE_TRANS];
    MESON_TAC[]]);;

let LEVEL_SET_INCREASING_LIMIT = prove
 (`!(s:A->bool) (f:num->A->real) g t.
        (!n x. x IN s ==> f n x <= f (SUC n) x) /\
        (!x. x IN s ==> ((\n. f n x) ---> g x) sequentially)
        ==> {x | x IN s /\ t < g x} =
            UNIONS {{x | x IN s /\ t < f n x} | n IN (:num)}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
  X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN s` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
    DISCH_THEN(MP_TAC o SPEC `(g:A->real) x - t`) THEN
    ASM_REWRITE_TAC[REAL_SUB_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num` (MP_TAC o SPEC `N:num`)) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN EXISTS_TAC `N:num` THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `(f:num->A->real) n x` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\k. (f:num->A->real) k x`; `(g:A->real) x`; `n:num`]
      REALLIM_INCREASING_LE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

let MEASURE_REAL_INTEGRAL_POS_MONOTONE = prove
 (`!m (f:num->A->real) g b.
        (!n. measure_real_integrable m (f n)) /\
        (!n x. x IN measure_carrier m
               ==> &0 <= f n x /\ f n x <= f (SUC n) x) /\
        (!x. x IN measure_carrier m
             ==> ((\n. f n x) ---> g x) sequentially) /\
        (!n. measure_real_integral m (f n) <= b)
        ==> measure_real_integrable m g /\
            ((\n. measure_real_integral m (f n)) --->
             measure_real_integral m g) sequentially`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd")))) THEN
  SUBGOAL_THEN
   `!n x. x IN measure_carrier m ==> (f:num->A->real) n x <= g x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\k. (f:num->A->real) k x`; `(g:A->real) x`; `n:num`]
      REALLIM_INCREASING_LE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN measure_carrier m ==> &0 <= (g:A->real) x`
  ASSUME_TAC THENL [ASM_MESON_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. measure_measurable m (lift o (f:num->A->real) n)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_measurable m (lift o (g:A->real))` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_INCREASING_LIMIT THEN
    EXISTS_TAC `f:num->A->real` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (!x. x IN measure_carrier m ==> &0 <= (f:num->A->real) n x) /\
        (!t. &0 < t
             ==> {x | x IN measure_carrier m /\ t < f n x} IN
                 measure_finite m) /\
        (\t. measure_value m {x | x IN measure_carrier m /\ t < f n x})
        real_integrable_on {t | &0 < t} /\
        measure_real_integral m (f n) =
        real_integral {t | &0 < t}
         (\t. measure_value m {x | x IN measure_carrier m /\ t < f n x})`
  (LABEL_TAC "lev") THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `!x. x IN measure_carrier m ==> &0 <= (f:num->A->real) n x`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(f:num->A->real) n`]
      MEASURE_REAL_INTEGRABLE_POS) THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n t. &0 < t
          ==> t * measure_value m
                   {x | x IN measure_carrier m /\ t < (f:num->A->real) n x}
              <= b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "lev" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `measure_real_integral m ((f:num->A->real) n)` THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "bd" (ACCEPT_TAC o SPEC `n:num`)] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\t. measure_value m
            {x | x IN measure_carrier m /\ t < (f:num->A->real) n x}`;
      `t:real`] REAL_INTEGRAL_DECREASING_POS_MARKOV) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[MEASURE_VALUE_POS] THEN
    MATCH_MP_TAC MEASURE_LEVEL_DECREASING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 < t
        ==> {x | x IN measure_carrier m /\ t < (g:A->real) x} IN
            measure_finite m /\
            ((\n. measure_value m
                   {x | x IN measure_carrier m /\ t < (f:num->A->real) n x})
             ---> measure_value m {x | x IN measure_carrier m /\ t < g x})
            sequentially`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`measure_carrier m:A->bool`; `f:num->A->real`;
                   `g:A->real`; `t:real`] LEVEL_SET_INCREASING_LIMIT) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `\n. {x | x IN measure_carrier m /\ t < (f:num->A->real) n x}`]
     MEASURE_INCREASING_UNIONS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC MEASURE_FINITE_IMP_SETS THEN
        USE_THEN "lev" (MP_TAC o SPEC `n:num`) THEN ASM_SIMP_TAC[];
        GEN_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        ASM_SMT_TAC[REAL_LTE_TRANS]];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p ==> (u <=> p) /\ (u ==> q) ==> u /\ q`) THEN
    CONJ_TAC THENL
     [GEN_TAC THEN USE_THEN "lev" (MP_TAC o SPEC `n:num`) THEN ASM_SIMP_TAC[];
      EXISTS_TAC `(b:real) / t` THEN GEN_TAC THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n t. measure_value m
            {x | x IN measure_carrier m /\ t < (f:num->A->real) n x}`;
    `\t. measure_value m {x | x IN measure_carrier m /\ t < (g:A->real) x}`;
    `{t:real | &0 < t}`] REAL_MONOTONE_CONVERGENCE_INCREASING) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN USE_THEN "lev" (MP_TAC o SPEC `k:num`) THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`k:num`; `t:real`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC MEASURE_VALUE_MONO THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_FINITE_IMP_SETS THEN
        USE_THEN "lev" (MP_TAC o SPEC `k:num`) THEN ASM_SIMP_TAC[];
        USE_THEN "lev" (MP_TAC o SPEC `SUC k`) THEN ASM_SIMP_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        ASM_SMT_TAC[REAL_LTE_TRANS]];
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[real_bounded; FORALL_IN_GSPEC; IN_UNIV] THEN
      EXISTS_TAC `b:real` THEN X_GEN_TAC `k:num` THEN
      USE_THEN "lev" (STRIP_ASSUME_TAC o SPEC `k:num`) THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ x <= b ==> abs x <= b`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRAL_POS THEN
        ASM_REWRITE_TAC[MEASURE_VALUE_POS];
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        USE_THEN "bd" (ACCEPT_TAC o SPEC `k:num`)]];
    STRIP_TAC] THEN
  SUBGOAL_THEN `measure_real_integrable m (g:A->real)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
      MEASURE_REAL_INTEGRABLE_POS) THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN
  SUBGOAL_THEN
   `!n. measure_real_integral m ((f:num->A->real) n) =
        real_integral {t | &0 < t}
         (\t. measure_value m {x | x IN measure_carrier m /\ t < f n x})`
  (fun th -> REWRITE_TAC[th]) THENL
   [USE_THEN "lev" (fun th -> REWRITE_TAC[th]); ASM_REWRITE_TAC[]]);;

let MEASURE_REAL_INTEGRAL_ZERO = prove
 (`!m:A measure_space.
        measure_real_integrable m (\x. &0) /\
        measure_real_integral m (\x. &0) = &0`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!t:real. &0 < t ==> {x:A | x IN measure_carrier m /\ t < &0} = {}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[REAL_LT_ANTISYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_real_integrable m (\x:A. &0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `\x:A. &0:real`]
      MEASURE_REAL_INTEGRABLE_POS) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CONST; MEASURE_FINITE_EMPTY] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN EXISTS_TAC `\t:real. &0:real` THEN
    ASM_SIMP_TAC[IN_ELIM_THM; MEASURE_VALUE_EMPTY; REAL_INTEGRABLE_0];
    ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS; REAL_LE_REFL] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `real_integral {t | &0 < t} (\t. &0)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
    ASM_SIMP_TAC[IN_ELIM_THM; MEASURE_VALUE_EMPTY];
    REWRITE_TAC[REAL_INTEGRAL_0]]);;

let MEASURE_REAL_INTEGRAL_POS_STEPS = prove
 (`!m (f:A->real) (e:I->A->bool) c k.
        FINITE k /\
        (!i. i IN k ==> e i IN measure_finite m /\ &0 < c i) /\
        measure_real_integrable m f /\
        (!x. x IN measure_carrier m ==> &0 <= f x)
        ==> measure_real_integrable m
              (\x. f x + sum k (\i. if x IN e i then c i else &0)) /\
            measure_real_integral m
              (\x. f x + sum k (\i. if x IN e i then c i else &0)) =
            measure_real_integral m f +
            sum k (\i. c i * measure_value m (e i))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[SUM_CLAUSES; REAL_ADD_RID; ETA_AX] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `k:I->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  DISCH_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[SUM_CLAUSES] THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x. (f:A->real) x +
         sum k (\i. if x IN (e:I->A->bool) i then (c:I->real) i else &0)`;
    `(e:I->A->bool) a`; `(c:I->real) a`] MEASURE_REAL_INTEGRAL_POS_STEP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_ADD THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_LE_REFL; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. (f:A->real) x + (if x IN (e:I->A->bool) a then (c:I->real) a
                          else &0) +
         sum k (\i. if x IN e i then c i else &0)) =
    (\x. (f x + sum k (\i. if x IN e i then c i else &0)) +
         (if x IN e a then c a else &0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Additivity of the positive integral (dyadic approximation).               *)
(* ------------------------------------------------------------------------- *)

let SUM_INDICATOR_FLOOR = prove
 (`!M z. &0 <= z
         ==> sum(1..M) (\k. if &k <= z then &1 else &0) = min (&M) (floor z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `p:num` o MATCH_MP FLOOR_POS) THEN
  SUBGOAL_THEN `!k. &k <= (z:real) <=> k <= p` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`z:real`; `&k:real`] REAL_LE_FLOOR) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ASM_REWRITE_TAC[]] THEN
  SPEC_TAC(`M:num`,`M:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `~(1 = 0)`;
              ARITH_RULE `1 <= SUC n`] THENL
   [MP_TAC(SPEC `p:num` REAL_POS) THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN COND_CASES_TAC THENL
     [SUBGOAL_THEN `&M + &1 <= (&p:real)` MP_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
        REAL_ARITH_TAC];
      SUBGOAL_THEN `(&p:real) <= &M` MP_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; REAL_ARITH_TAC]]]);;

let REAL_MIN_LMUL_POS = prove
 (`!d u v. &0 <= (d:real) ==> d * min u v = min (d * u) (d * v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_min] THEN
  SUBGOAL_THEN `!a b:real. a <= b ==> d * a <= d * b` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LMUL]; ALL_TAC] THEN
  ASM_CASES_TAC `u <= v:real` THEN ASM_SIMP_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[REAL_LE_ANTISYM; REAL_NOT_LE; REAL_LT_IMP_LE]);;

let DYADIC_SUM_FLOOR = prove
 (`!n y. &0 <= y
         ==> sum(1..n * 2 EXP n)
               (\k. if &k * inv(&2 pow n) <= y then inv(&2 pow n) else &0) =
             min (&(n)) (floor(&2 pow n * y) * inv(&2 pow n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (&2:real) pow n` ASSUME_TAC THENL
   [SIMP_TAC[REAL_POW_LT; REAL_OF_NUM_LT; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. &k * inv(&2 pow n) <= y <=> &k <= &2 pow n * y`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\k. if &k <= &2 pow n * (y:real) then inv(&2 pow n) else &0) =
    (\k. inv(&2 pow n) * (if &k <= &2 pow n * y then &1 else &0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  ASM_SIMP_TAC[SUM_INDICATOR_FLOOR; REAL_LE_MUL; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  ASM_SIMP_TAC[REAL_MIN_LMUL_POS; REAL_LE_INV_EQ; REAL_LT_IMP_LE;
               REAL_FIELD `&0 < a:real ==> inv a * (n * a) = n`] THEN
  REWRITE_TAC[REAL_MUL_SYM]);;

let DYADIC_FLOOR_MONO = prove
 (`!n y. &0 <= y ==> min (&(n)) (floor(&2 pow n * y) * inv(&2 pow n)) <= min
   (&(SUC n)) (floor(&2 pow SUC n * y) * inv(&2 pow SUC n))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `a <= a' /\ b <= b' ==> min a b <= min a' b':real`)
  THEN CONJ_TAC THENL [REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!z. &2 * floor z <= floor(&2 * z)` ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `integer(&2 * floor z)` ASSUME_TAC THENL
     [MESON_TAC[INTEGER_CLOSED; FLOOR]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_FLOOR] THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(SPEC `z:real` FLOOR))) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv(&2 pow n)` ASSUME_TAC THENL
   [SIMP_TAC[REAL_LT_INV_EQ; REAL_POW_LT; REAL_OF_NUM_LT; ARITH]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `&2 pow n * (y:real)`) THEN
  REWRITE_TAC[real_pow; REAL_INV_MUL; REAL_MUL_ASSOC] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  ASM_REAL_ARITH_TAC);;

let DYADIC_FLOOR_BOUNDS = prove
 (`!n y. &0 <= y ==> &0 <= min (&(n)) (floor(&2 pow n * y) * inv(&2 pow n)) /\
   min (&(n)) (floor(&2 pow n * y) * inv(&2 pow n)) <= y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (&2:real) pow n` ASSUME_TAC THENL
   [SIMP_TAC[REAL_POW_LT; REAL_OF_NUM_LT; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= floor(&2 pow n * y) /\
                floor(&2 pow n * y) <= &2 pow n * y` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_FLOOR; INTEGER_CLOSED; REAL_LE_MUL; REAL_LT_IMP_LE;
                 FLOOR];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 <= b ==> &0 <= min a b:real`) THEN
    REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    MATCH_MP_TAC(REAL_ARITH `b <= y ==> min a b <= y:real`) THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

let DYADIC_FLOOR_LIMIT = prove
 (`!y. &0 <= y ==> ((\n. min (&(n)) (floor(&2 pow n * y) * inv(&2 pow n))) --->
   y) sequentially`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `y:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  MP_TAC(SPECL [`inv(&2)`; `e:real`] REAL_ARCH_POW_INV) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN EXISTS_TAC `N1 + N2:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (&2:real) pow n` ASSUME_TAC THENL
   [SIMP_TAC[REAL_POW_LT; REAL_OF_NUM_LT; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `inv(&2 pow n) < e` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `inv(&2) pow N2` THEN
    ASM_REWRITE_TAC[GSYM REAL_POW_INV] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `floor(&2 pow n * y) <= &2 pow n * y /\
    &2 pow n * y < floor(&2 pow n * y) + &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FLOOR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `floor(&2 pow n * y) * inv(&2 pow n) <= y /\
    y - inv(&2 pow n) < floor(&2 pow n * y) * inv(&2 pow n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_LT_RDIV_EQ] THEN
    REWRITE_TAC[REAL_SUB_RDISTRIB] THEN
    ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:real) <= &n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N1:real` THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let MEASURE_REAL_INTEGRAL_POS_ADD = prove
 (`!m (f:A->real) g.
        measure_real_integrable m f /\ measure_real_integrable m g /\
        (!x. x IN measure_carrier m ==> &0 <= f x /\ &0 <= g x)
        ==> measure_real_integrable m (\x. f x + g x) /\
            measure_real_integral m (\x. f x + g x) =
            measure_real_integral m f + measure_real_integral m g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!x. x IN measure_carrier m ==> &0 <= (f:A->real) x) /\
                (!x. x IN measure_carrier m ==> &0 <= (g:A->real) x)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
    MEASURE_REAL_INTEGRABLE_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`] MEASURE_MEASURABLE_REAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o MATCH_MP MEASURE_SETS_LE_FROM_GT) THEN
  SUBGOAL_THEN `!n k. 1 <= k ==> {x | x IN measure_carrier m /\ &k * inv(&2 pow
    n) <= (g:A->real) x} IN measure_finite m` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < &k * inv(&2 pow n)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN
      REWRITE_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_LT] THEN
      SIMP_TAC[REAL_POW_LT; REAL_OF_NUM_LT; ARITH] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `{x | x IN measure_carrier m /\
                     (&k * inv(&2 pow n)) / &2 < (g:A->real) x}` THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> &0 < t / &2`] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. x IN measure_carrier m ==> sum(1..n * 2 EXP n) (\k. if x IN {x | x IN
     measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x} then inv(&2 pow
       n) else &0) = min (&(n)) (floor(&2 pow n * (g:A->real) x) * inv(&2 pow
         n))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC DYADIC_SUM_FLOOR THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. x IN measure_carrier m
          ==> &0 <= sum(1..n * 2 EXP n) (\k. if x IN {x | x IN measure_carrier
            m /\ &k * inv(&2 pow n) <= (g:A->real) x} then inv(&2 pow n) else
              &0) /\ sum(1..n * 2 EXP n) (\k. if x IN {x | x IN measure_carrier
                m /\ &k * inv(&2 pow n) <= (g:A->real) x} then inv(&2 pow n)
                  else &0) <= (g:A->real) x /\
              sum(1..n * 2 EXP n) (\k. if x IN {x | x IN measure_carrier m /\
                &k * inv(&2 pow n) <= (g:A->real) x} then inv(&2 pow n) else
                  &0) <= sum(1..SUC n * 2 EXP SUC n) (\k. if x IN {x | x IN
                    measure_carrier m /\ &k * inv(&2 pow SUC n) <= (g:A->real)
                      x} then inv(&2 pow SUC n) else &0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[DYADIC_FLOOR_BOUNDS] THEN
    MATCH_MP_TAC DYADIC_FLOOR_MONO THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN measure_carrier m
        ==> ((\n. sum(1..n * 2 EXP n) (\k. if x IN {x | x IN measure_carrier m
          /\ &k * inv(&2 pow n) <= (g:A->real) x} then inv(&2 pow n) else &0))
            ---> (g:A->real) x) sequentially`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC DYADIC_FLOOR_LIMIT THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (h:A->real).
        measure_real_integrable m h /\
        (!x. x IN measure_carrier m ==> &0 <= h x)
        ==> measure_real_integrable m (\x. h x + sum(1..n * 2 EXP n) (\k. if x
          IN {x | x IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real)
            x} then inv(&2 pow n) else &0)) /\
            measure_real_integral m (\x. h x + sum(1..n * 2 EXP n) (\k. if x IN
              {x | x IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real)
                x} then inv(&2 pow n) else &0)) =
            measure_real_integral m h + sum(1..n * 2 EXP n) (\k. inv(&2 pow n)
              * measure_value m {x | x IN measure_carrier m /\ &k * inv(&2 pow
                n) <= (g:A->real) x})`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`; `\k. {x | x IN
      measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x}`;
                   `\k:num. inv(&2 pow n)`; `1..n * 2 EXP n`]
      MEASURE_REAL_INTEGRAL_POS_STEPS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; REAL_LT_INV_EQ; REAL_POW_LT;
                 REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. measure_real_integrable m (\x. sum(1..n * 2 EXP n) (\k. if x IN {x | x
     IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x} then inv(&2
       pow n) else &0)) /\
        measure_real_integral m (\x. sum(1..n * 2 EXP n) (\k. if x IN {x | x IN
          measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x} then inv(&2
            pow n) else &0)) = sum(1..n * 2 EXP n) (\k. inv(&2 pow n) *
              measure_value m {x | x IN measure_carrier m /\ &k * inv(&2 pow n)
                <= (g:A->real) x})`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `\x:A. &0:real`]) THEN
    REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO; REAL_ADD_LID; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure_value m {x
    | x IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x}) <=
      measure_real_integral m (g:A->real)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x. sum(1..n * 2 EXP n) (\k. if x IN
      {x | x IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x} then
        inv(&2 pow n) else &0)`; `g:A->real`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\n x. sum(1..n * 2 EXP n) (\k. if x IN
    {x | x IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x} then
      inv(&2 pow n) else &0)`; `g:A->real`;
                 `measure_real_integral m (g:A->real)`]
    MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\n x. (f:A->real) x + sum(1..n * 2 EXP
    n) (\k. if x IN {x | x IN measure_carrier m /\ &k * inv(&2 pow n) <=
      (g:A->real) x} then inv(&2 pow n) else &0)`;
                 `\x. (f:A->real) x + g x`;
                 `measure_real_integral m (f:A->real) +
                  measure_real_integral m (g:A->real)`]
    MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_ADD; REAL_LE_LADD; REALLIM_ADD; REALLIM_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC `\n. measure_real_integral m (f:A->real) + sum(1..n * 2 EXP n)
    (\k. inv(&2 pow n) * measure_value m {x | x IN measure_carrier m /\ &k *
      inv(&2 pow n) <= (g:A->real) x})` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  MATCH_MP_TAC REALLIM_ADD THEN ASM_REWRITE_TAC[REALLIM_CONST]);;

(* ------------------------------------------------------------------------- *)
(* Linearity of measure_real_integral.                                       *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_DYADIC_STEPS = prove
 (`!m (g:A->real).
        measure_real_integrable m g /\
        (!x. x IN measure_carrier m ==> &0 <= g x)
        ==> (!n k. 1 <= k ==> {x | x IN measure_carrier m /\ &k * inv(&2 pow n)
          <= (g:A->real) x} IN measure_finite m) /\
            (!n x. x IN measure_carrier m
                   ==> &0 <= sum(1..n * 2 EXP n) (\k. if x IN {x | x IN
                     measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x}
                       then inv(&2 pow n) else &0) /\ sum(1..n * 2 EXP n) (\k.
                         if x IN {x | x IN measure_carrier m /\ &k * inv(&2 pow
                           n) <= (g:A->real) x} then inv(&2 pow n) else &0) <=
                             g x /\
                       sum(1..n * 2 EXP n) (\k. if x IN {x | x IN
                         measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real)
                           x} then inv(&2 pow n) else &0) <= sum(1..SUC n * 2
                             EXP SUC n) (\k. if x IN {x | x IN measure_carrier
                               m /\ &k * inv(&2 pow SUC n) <= (g:A->real) x}
                                 then inv(&2 pow SUC n) else &0)) /\
            (!x. x IN measure_carrier m
                 ==> ((\n. sum(1..n * 2 EXP n) (\k. if x IN {x | x IN
                   measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x}
                     then inv(&2 pow n) else &0)) ---> g x) sequentially) /\
            (!n (h:A->real).
                measure_real_integrable m h /\
                (!x. x IN measure_carrier m ==> &0 <= h x)
                ==> measure_real_integrable m (\x. h x + sum(1..n * 2 EXP n)
                  (\k. if x IN {x | x IN measure_carrier m /\ &k * inv(&2 pow
                    n) <= (g:A->real) x} then inv(&2 pow n) else &0)) /\
                    measure_real_integral m (\x. h x + sum(1..n * 2 EXP n) (\k.
                      if x IN {x | x IN measure_carrier m /\ &k * inv(&2 pow n)
                        <= (g:A->real) x} then inv(&2 pow n) else &0)) =
                    measure_real_integral m h + sum(1..n * 2 EXP n) (\k. inv(&2
                      pow n) * measure_value m {x | x IN measure_carrier m /\
                        &k * inv(&2 pow n) <= (g:A->real) x})) /\
            (!n. measure_real_integrable m (\x. sum(1..n * 2 EXP n) (\k. if x
              IN {x | x IN measure_carrier m /\ &k * inv(&2 pow n) <=
                (g:A->real) x} then inv(&2 pow n) else &0)) /\
                 measure_real_integral m (\x. sum(1..n * 2 EXP n) (\k. if x IN
                   {x | x IN measure_carrier m /\ &k * inv(&2 pow n) <=
                     (g:A->real) x} then inv(&2 pow n) else &0)) = sum(1..n * 2
                       EXP n) (\k. inv(&2 pow n) * measure_value m {x | x IN
                         measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real)
                           x})) /\
            (!n. sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure_value m {x |
              x IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x})
                <= measure_real_integral m g) /\
            ((\n. sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure_value m {x |
              x IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x}))
                ---> measure_real_integral m g) sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
    MEASURE_REAL_INTEGRABLE_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`] MEASURE_MEASURABLE_REAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o MATCH_MP MEASURE_SETS_LE_FROM_GT) THEN
  SUBGOAL_THEN `!n k. 1 <= k ==> {x | x IN measure_carrier m /\ &k * inv(&2 pow
    n) <= (g:A->real) x} IN measure_finite m` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < &k * inv(&2 pow n)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN
      REWRITE_TAC[REAL_LT_INV_EQ; REAL_OF_NUM_LT] THEN
      SIMP_TAC[REAL_POW_LT; REAL_OF_NUM_LT; ARITH] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `{x | x IN measure_carrier m /\
                     (&k * inv(&2 pow n)) / &2 < (g:A->real) x}` THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> &0 < t / &2`] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. x IN measure_carrier m ==> sum(1..n * 2 EXP n) (\k. if x IN {x | x IN
     measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x} then inv(&2 pow
       n) else &0) = min (&(n)) (floor(&2 pow n * (g:A->real) x) * inv(&2 pow
         n))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC DYADIC_SUM_FLOOR THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. x IN measure_carrier m
          ==> &0 <= sum(1..n * 2 EXP n) (\k. if x IN {x | x IN measure_carrier
            m /\ &k * inv(&2 pow n) <= (g:A->real) x} then inv(&2 pow n) else
              &0) /\ sum(1..n * 2 EXP n) (\k. if x IN {x | x IN measure_carrier
                m /\ &k * inv(&2 pow n) <= (g:A->real) x} then inv(&2 pow n)
                  else &0) <= (g:A->real) x /\
              sum(1..n * 2 EXP n) (\k. if x IN {x | x IN measure_carrier m /\
                &k * inv(&2 pow n) <= (g:A->real) x} then inv(&2 pow n) else
                  &0) <= sum(1..SUC n * 2 EXP SUC n) (\k. if x IN {x | x IN
                    measure_carrier m /\ &k * inv(&2 pow SUC n) <= (g:A->real)
                      x} then inv(&2 pow SUC n) else &0)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[DYADIC_FLOOR_BOUNDS] THEN
    MATCH_MP_TAC DYADIC_FLOOR_MONO THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN measure_carrier m
        ==> ((\n. sum(1..n * 2 EXP n) (\k. if x IN {x | x IN measure_carrier m
          /\ &k * inv(&2 pow n) <= (g:A->real) x} then inv(&2 pow n) else &0))
            ---> (g:A->real) x) sequentially`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC DYADIC_FLOOR_LIMIT THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (h:A->real).
        measure_real_integrable m h /\
        (!x. x IN measure_carrier m ==> &0 <= h x)
        ==> measure_real_integrable m (\x. h x + sum(1..n * 2 EXP n) (\k. if x
          IN {x | x IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real)
            x} then inv(&2 pow n) else &0)) /\
            measure_real_integral m (\x. h x + sum(1..n * 2 EXP n) (\k. if x IN
              {x | x IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real)
                x} then inv(&2 pow n) else &0)) =
            measure_real_integral m h + sum(1..n * 2 EXP n) (\k. inv(&2 pow n)
              * measure_value m {x | x IN measure_carrier m /\ &k * inv(&2 pow
                n) <= (g:A->real) x})`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`; `\k. {x | x IN
      measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x}`;
                   `\k:num. inv(&2 pow n)`; `1..n * 2 EXP n`]
      MEASURE_REAL_INTEGRAL_POS_STEPS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; REAL_LT_INV_EQ; REAL_POW_LT;
                 REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. measure_real_integrable m (\x. sum(1..n * 2 EXP n) (\k. if x IN {x | x
     IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x} then inv(&2
       pow n) else &0)) /\
        measure_real_integral m (\x. sum(1..n * 2 EXP n) (\k. if x IN {x | x IN
          measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x} then inv(&2
            pow n) else &0)) = sum(1..n * 2 EXP n) (\k. inv(&2 pow n) *
              measure_value m {x | x IN measure_carrier m /\ &k * inv(&2 pow n)
                <= (g:A->real) x})`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `\x:A. &0:real`]) THEN
    REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO; REAL_ADD_LID; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure_value m {x
    | x IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x}) <=
      measure_real_integral m (g:A->real)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x. sum(1..n * 2 EXP n) (\k. if x IN
      {x | x IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x} then
        inv(&2 pow n) else &0)`; `g:A->real`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\n x. sum(1..n * 2 EXP n) (\k. if x IN
    {x | x IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x} then
      inv(&2 pow n) else &0)`; `g:A->real`;
                 `measure_real_integral m (g:A->real)`]
    MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[]);;

let MEASURE_REAL_INTEGRAL_POS_CMUL = prove
 (`!m (g:A->real) c.
        measure_real_integrable m g /\
        (!x. x IN measure_carrier m ==> &0 <= g x) /\ &0 < c
        ==> measure_real_integrable m (\x. c * g x) /\
            measure_real_integral m (\x. c * g x) =
            c * measure_real_integral m g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
    MEASURE_REAL_DYADIC_STEPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. measure_real_integrable m (\x. c * sum(1..n * 2 EXP n) (\k. if x IN {x
     | x IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x} then
       inv(&2 pow n) else &0)) /\
        measure_real_integral m (\x. c * sum(1..n * 2 EXP n) (\k. if x IN {x |
          x IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x} then
            inv(&2 pow n) else &0)) = c * sum(1..n * 2 EXP n) (\k. inv(&2 pow
              n) * measure_value m {x | x IN measure_carrier m /\ &k * inv(&2
                pow n) <= (g:A->real) x})`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. &0:real`; `\k. {x | x IN
      measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x}`;
                   `\k:num. c * inv(&2 pow n)`; `1..n * 2 EXP n`]
      MEASURE_REAL_INTEGRAL_POS_STEPS) THEN
    REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO; REAL_ADD_LID; REAL_LE_REFL;
                GSYM SUM_LMUL; COND_RAND; REAL_MUL_RZERO; REAL_MUL_ASSOC] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; REAL_LT_MUL; REAL_LT_INV_EQ;
                 REAL_POW_LT; REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\n x. c * sum(1..n * 2 EXP n) (\k. if x
    IN {x | x IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x} then
      inv(&2 pow n) else &0)`;
                 `\x. c * (g:A->real) x`;
                 `c * measure_real_integral m (g:A->real)`]
    MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_LMUL_EQ; REAL_LT_IMP_LE; REALLIM_LMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC `\n. c * sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure_value m
    {x | x IN measure_carrier m /\ &k * inv(&2 pow n) <= (g:A->real) x})` THEN
  ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; REALLIM_LMUL]);;

let MEASURE_REAL_INTEGRAL_EQ_ON = prove
 (`!m (f:A->real) g.
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> (measure_real_integrable m f <=> measure_real_integrable m g) /\
            measure_real_integral m f = measure_real_integral m g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!t. {x | x IN measure_carrier m /\ t < (f:A->real) x} =
         {x | x IN measure_carrier m /\ t < g x}) /\
    (!t. {x | x IN measure_carrier m /\ t < abs(f x)} =
         {x | x IN measure_carrier m /\ t < abs(g x)}) /\
    (!t. {x | x IN measure_carrier m /\ t < --(f x)} =
         {x | x IN measure_carrier m /\ t < --(g x)})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_real_integral; measure_real_integrable;
                  MEASURE_MEASURABLE_REAL]);;

let MEASURE_REAL_INTEGRABLE_ABS_EQ = prove
 (`!m (f:A->real).
        measure_real_integrable m f <=>
        measure_measurable m (lift o f) /\
        measure_real_integrable m (\x. abs(f x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_real_integrable; REAL_ABS_ABS] THEN
  EQ_TAC THEN SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS]);;

let MEASURE_REAL_INTEGRAL_POSNEG = prove
 (`!m (f:A->real).
        measure_real_integrable m f
        ==> measure_real_integrable m (\x. max (f x) (&0)) /\
            measure_real_integrable m (\x. max (--(f x)) (&0)) /\
            measure_real_integral m f =
            measure_real_integral m (\x. max (f x) (&0)) -
            measure_real_integral m (\x. max (--(f x)) (&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MEASURE_REAL_INTEGRABLE_ABS_EQ]) THEN
  SUBGOAL_THEN
   `!h:A->real.
        measure_measurable m (lift o h) /\
        (!x. x IN measure_carrier m ==> &0 <= h x /\ h x <= abs(f x))
        ==> measure_real_integrable m h`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `h:A->real`;
                   `\x. abs((f:A->real) x)`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m (\x. max ((f:A->real) x) (&0)) /\
    measure_real_integrable m (\x. max (--(f x)) (&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_MAX THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CONST; ETA_AX];
      REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
      MATCH_MP_TAC MEASURE_MEASURABLE_REAL_MAX THEN
      ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CONST; MEASURE_MEASURABLE_REAL_NEG;
                   ETA_AX];
      REPEAT STRIP_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS;
               REAL_ARITH `!a:real. &0 <= max a (&0)`]
  THEN ASM_REWRITE_TAC[measure_real_integral] THEN BINOP_TAC THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `t:real` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
  MATCH_MP_TAC(TAUT `(q <=> r) ==> (p /\ q <=> p /\ r)`) THEN
  ASM_REAL_ARITH_TAC);;

let MEASURE_REAL_INTEGRAL_DIFF_POS = prove
 (`!m (f:A->real) u v.
        measure_measurable m (lift o f) /\
        measure_real_integrable m u /\ measure_real_integrable m v /\
        (!x. x IN measure_carrier m
             ==> &0 <= u x /\ &0 <= v x /\ f x = u x - v x)
        ==> measure_real_integrable m f /\
            measure_real_integral m f =
            measure_real_integral m u - measure_real_integral m v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "H")))) THEN
  SUBGOAL_THEN
   `(!x. x IN measure_carrier m ==> &0 <= (u:A->real) x) /\
    (!x. x IN measure_carrier m ==> &0 <= (v:A->real) x)`
  STRIP_ASSUME_TAC THENL [USE_THEN "H" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `u:A->real`; `v:A->real`]
    MEASURE_REAL_INTEGRAL_POS_ADD) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_real_integrable m (f:A->real)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x. abs((f:A->real) x)`;
                   `\x. (u:A->real) x + v x`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS] THEN
      REPEAT STRIP_TAC THEN USE_THEN "H" (MP_TAC o SPEC `x:A`) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);
      SIMP_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`]
    MEASURE_REAL_INTEGRAL_POSNEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x. max ((f:A->real) x) (&0)`;
                 `v:A->real`] MEASURE_REAL_INTEGRAL_POS_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `!a:real. &0 <= max a (&0)`]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `u:A->real`;
                 `\x. max (--((f:A->real) x)) (&0)`]
    MEASURE_REAL_INTEGRAL_POS_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `!a:real. &0 <= max a (&0)`]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x. max ((f:A->real) x) (&0) + v x`;
                 `\x. (u:A->real) x + max (--((f:A->real) x)) (&0)`]
    MEASURE_REAL_INTEGRAL_EQ_ON) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "H" (MP_TAC o SPEC `x:A`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);
    STRIP_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let MEASURE_REAL_INTEGRAL_ADD = prove
 (`!m (f:A->real) g.
        measure_real_integrable m f /\ measure_real_integrable m g
        ==> measure_real_integrable m (\x. f x + g x) /\
            measure_real_integral m (\x. f x + g x) =
            measure_real_integral m f + measure_real_integral m g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`]
    MEASURE_REAL_INTEGRAL_POSNEG) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
    MEASURE_REAL_INTEGRAL_POSNEG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x. max ((f:A->real) x) (&0)`;
                 `\x. max ((g:A->real) x) (&0)`]
    MEASURE_REAL_INTEGRAL_POS_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `!a:real. &0 <= max a (&0)`]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x. max (--((f:A->real) x)) (&0)`;
                 `\x. max (--((g:A->real) x)) (&0)`]
    MEASURE_REAL_INTEGRAL_POS_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_ARITH `!a:real. &0 <= max a (&0)`]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`; `\x. (f:A->real) x + g x`;
    `\x. max ((f:A->real) x) (&0) + max ((g:A->real) x) (&0)`;
    `\x. max (--((f:A->real) x)) (&0) + max (--((g:A->real) x)) (&0)`]
    MEASURE_REAL_INTEGRAL_DIFF_POS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ADD;
                 MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE] THEN
    REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let MEASURE_REAL_INTEGRAL_NEG = prove
 (`!m (f:A->real).
        measure_real_integrable m f
        ==> measure_real_integrable m (\x. --(f x)) /\
            measure_real_integral m (\x. --(f x)) =
            --(measure_real_integral m f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`]
    MEASURE_REAL_INTEGRAL_POSNEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x. --((f:A->real) x)`;
                 `\x. max (--((f:A->real) x)) (&0)`;
                 `\x. max ((f:A->real) x) (&0)`]
    MEASURE_REAL_INTEGRAL_DIFF_POS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_NEG;
                 MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE] THEN
    REPEAT STRIP_TAC THEN REAL_ARITH_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let MEASURE_REAL_INTEGRAL_SUB = prove
 (`!m (f:A->real) g.
        measure_real_integrable m f /\ measure_real_integrable m g
        ==> measure_real_integrable m (\x. f x - g x) /\
            measure_real_integral m (\x. f x - g x) =
            measure_real_integral m f - measure_real_integral m g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
    MEASURE_REAL_INTEGRAL_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`; `\x. --((g:A->real) x)`]
    MEASURE_REAL_INTEGRAL_ADD) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[GSYM real_sub]);;

let MEASURE_REAL_INTEGRAL_LMUL = prove
 (`!m (f:A->real) c.
        measure_real_integrable m f
        ==> measure_real_integrable m (\x. c * f x) /\
            measure_real_integral m (\x. c * f x) =
            c * measure_real_integral m f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`]
    MEASURE_REAL_INTEGRAL_POSNEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(c:real) = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; MEASURE_REAL_INTEGRAL_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x. max ((f:A->real) x) (&0)`]
    MEASURE_REAL_INTEGRAL_POS_CMUL) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x. max (--((f:A->real) x)) (&0)`]
    MEASURE_REAL_INTEGRAL_POS_CMUL) THEN
  ASM_SIMP_TAC[REAL_ARITH `!a:real. &0 <= max a (&0)`] THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP
   (REAL_ARITH `~((c:real) = &0) ==> &0 < c \/ &0 < --c`)) THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `\x. c * (f:A->real) x`;
                   `\x. c * max ((f:A->real) x) (&0)`;
                   `\x. c * max (--((f:A->real) x)) (&0)`]
      MEASURE_REAL_INTEGRAL_DIFF_POS);
    MP_TAC(ISPECL [`m:A measure_space`; `\x. c * (f:A->real) x`;
                   `\x. --c * max (--((f:A->real) x)) (&0)`;
                   `\x. --c * max ((f:A->real) x) (&0)`]
      MEASURE_REAL_INTEGRAL_DIFF_POS)] THEN
  REWRITE_TAC[] THEN ANTS_TAC THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CMUL;
               MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE] THEN
  TRY(REPEAT STRIP_TAC THEN
      TRY(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC) THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [REAL_ARITH `y:real = max y (&0) - max (--y) (&0)`] THEN
      REAL_ARITH_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let MEASURE_INTEGRAL_CX = prove
 (`!(m:A measure_space) (r:A->real).
     measure_integral m (\x. Cx(r x)) = Cx(measure_real_integral m r)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `measure_real_integrable (m:A measure_space) (r:A->real)` THENL
   [SUBGOAL_THEN `measure_real_integrable m (\x:A. &0) /\
                  measure_real_integral m (\x:A. &0) = &0` STRIP_ASSUME_TAC
    THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `r:A->real`; `&0:real`]
        MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_integrable m (\x:A. Cx((r:A->real) x))` ASSUME_TAC
    THENL
     [ASM_REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
                      GSYM IM_DEF; RE_CX; IM_CX; ETA_AX];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_integral; COMPLEX_EQ; RE_CX; IM_CX] THEN
    REWRITE_TAC[RE_DEF; IM_DEF] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]
    THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX; ETA_AX] THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `~measure_integrable (m:A measure_space)
                    (\x:A. Cx((r:A->real) x))` ASSUME_TAC
    THENL
     [REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
                  GSYM IM_DEF; RE_CX; IM_CX; ETA_AX] THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[measure_integral; measure_real_integral;
                      COMPLEX_VEC_0]]]);;

let MEASURE_REAL_INTEGRAL_ZERO_ON = prove
 (`!m (f:A->real).
        (!x. x IN measure_carrier m ==> f x = &0)
        ==> measure_real_integrable m f /\ measure_real_integral m f = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`; `\x:A. &0:real`]
    MEASURE_REAL_INTEGRAL_EQ_ON) THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_ZERO]);;

let MEASURE_REAL_INTEGRAL_CONST = prove
 (`!m c. measure_carrier m IN measure_finite m
         ==> measure_real_integrable m (\x:A. c) /\
             measure_real_integral m (\x:A. c) =
             c * measure_value m (measure_carrier m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_real_integrable m (\x:A. &1) /\
    measure_real_integral m (\x:A. &1) =
    measure_value m (measure_carrier m)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`;
                   `\x:A. if x IN measure_carrier m then &1 else &0:real`;
                   `\x:A. &1:real`] MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [SIMP_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. &0:real`;
                   `measure_carrier m:A->bool`; `&1:real`]
      MEASURE_REAL_INTEGRAL_POS_STEP) THEN
    REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO; REAL_LE_REFL; REAL_LT_01;
                REAL_ADD_LID; REAL_MUL_LID] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. &1:real`; `c:real`]
    MEASURE_REAL_INTEGRAL_LMUL) THEN
  ASM_REWRITE_TAC[REAL_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The vector integral measure_integral, componentwise.                      *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_COMPONENT = prove
 (`!m (f:A->real^N) i.
        measure_integrable m f /\ 1 <= i /\ i <= dimindex(:N)
        ==> measure_real_integrable m (\x. f x$i) /\
            measure_integral m f$i = measure_real_integral m (\x. f x$i)`,
  REWRITE_TAC[measure_integrable; measure_integral] THEN
  SIMP_TAC[LAMBDA_BETA]);;

let MEASURE_INTEGRAL_EQ_COMPONENTS = prove
 (`!m (f:A->real^N) (y:real^N).
        measure_integrable m f
        ==> (measure_integral m f = y <=>
             !i. 1 <= i /\ i <= dimindex(:N)
                 ==> measure_real_integral m (\x. f x$i) = y$i)`,
  SIMP_TAC[CART_EQ; MEASURE_INTEGRAL_COMPONENT]);;

let MEASURE_INTEGRAL_ADD = prove
 (`!m (f:A->real^N) g.
        measure_integrable m f /\ measure_integrable m g
        ==> measure_integrable m (\x. f x + g x) /\
            measure_integral m (\x. f x + g x) =
            measure_integral m f + measure_integral m g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_integrable m (\x. (f:A->real^N) x + g x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable; VECTOR_ADD_COMPONENT] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_ADD; MEASURE_INTEGRAL_COMPONENT];
    ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS; VECTOR_ADD_COMPONENT;
                 MEASURE_INTEGRAL_COMPONENT; MEASURE_REAL_INTEGRAL_ADD]]);;

let MEASURE_INTEGRAL_CMUL = prove
 (`!m (f:A->real^N) c.
        measure_integrable m f
        ==> measure_integrable m (\x. c % f x) /\
            measure_integral m (\x. c % f x) = c % measure_integral m f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `measure_integrable m (\x. c % (f:A->real^N) x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable; VECTOR_MUL_COMPONENT] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; MEASURE_INTEGRAL_COMPONENT];
    ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS; VECTOR_MUL_COMPONENT;
                 MEASURE_INTEGRAL_COMPONENT; MEASURE_REAL_INTEGRAL_LMUL]]);;

let MEASURE_INTEGRAL_NEG = prove
 (`!m (f:A->real^N).
        measure_integrable m f
        ==> measure_integrable m (\x. --(f x)) /\
            measure_integral m (\x. --(f x)) = --(measure_integral m f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `measure_integrable m (\x. --((f:A->real^N) x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable; VECTOR_NEG_COMPONENT] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_NEG; MEASURE_INTEGRAL_COMPONENT];
    ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS; VECTOR_NEG_COMPONENT;
                 MEASURE_INTEGRAL_COMPONENT; MEASURE_REAL_INTEGRAL_NEG]]);;

let MEASURE_INTEGRAL_SUB = prove
 (`!m (f:A->real^N) g.
        measure_integrable m f /\ measure_integrable m g
        ==> measure_integrable m (\x. f x - g x) /\
            measure_integral m (\x. f x - g x) =
            measure_integral m f - measure_integral m g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_integrable m (\x. (f:A->real^N) x - g x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable; VECTOR_SUB_COMPONENT] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_SUB; MEASURE_INTEGRAL_COMPONENT];
    ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS; VECTOR_SUB_COMPONENT;
                 MEASURE_INTEGRAL_COMPONENT; MEASURE_REAL_INTEGRAL_SUB]]);;

let MEASURE_INTEGRAL_0 = prove
 (`!m:A measure_space.
        measure_integrable m (\x. vec 0:real^N) /\
        measure_integral m (\x. vec 0:real^N) = vec 0`,
  GEN_TAC THEN
  SUBGOAL_THEN `measure_integrable m (\x:A. vec 0:real^N)` ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable; VEC_COMPONENT; MEASURE_REAL_INTEGRAL_ZERO];
    ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS; VEC_COMPONENT;
                 MEASURE_REAL_INTEGRAL_ZERO]]);;

let MEASURE_INTEGRAL_VSUM = prove
 (`!m (f:I->A->real^N) k.
        FINITE k /\ (!i. i IN k ==> measure_integrable m (f i))
        ==> measure_integrable m (\x. vsum k (\i. f i x)) /\
            measure_integral m (\x. vsum k (\i. f i x)) =
            vsum k (\i. measure_integral m (f i))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; MEASURE_INTEGRAL_0; FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `k:I->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `(f:I->A->real^N) a`;
                 `\y:A. vsum k (\i. (f:I->A->real^N) i y)`]
    MEASURE_INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[]);;

let MEASURE_INTEGRAL_CONST = prove
 (`!m (c:real^N).
        measure_carrier m IN measure_finite m
        ==> measure_integrable m (\x:A. c) /\
            measure_integral m (\x:A. c) =
            measure_value m (measure_carrier m) % c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `measure_integrable m (\x:A. c:real^N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[measure_integrable; MEASURE_REAL_INTEGRAL_CONST];
    ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS; VECTOR_MUL_COMPONENT;
                 MEASURE_REAL_INTEGRAL_CONST; REAL_MUL_SYM]]);;

let MEASURE_INTEGRAL_ZERO_ON = prove
 (`!m (f:A->real^N).
        (!x. x IN measure_carrier m ==> f x = vec 0)
        ==> measure_integrable m f /\ measure_integral m f = vec 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N)
        ==> measure_real_integrable m (\x. (f:A->real^N) x$i) /\
            measure_real_integral m (\x. f x$i) = &0`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_ZERO_ON THEN
    ASM_SIMP_TAC[VEC_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_integrable m (f:A->real^N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[measure_integrable];
    ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS; VEC_COMPONENT]]);;

let MEASURE_INTEGRAL_COMPLEX_LMUL = prove
 (`!m (f:A->complex) a.
        measure_integrable m f
        ==> measure_integrable m (\x. a * f x) /\
            measure_integral m (\x. a * f x) = a * measure_integral m f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z:complex. (a * z)$1 = Re a * z$1 - Im a * z$2 /\
                (a * z)$2 = Re a * z$2 + Im a * z$1`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; complex_mul; RE; IM] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m (\x. (f:A->complex) x$1) /\
    measure_real_integrable m (\x. f x$2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT; DIMINDEX_2; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_integrable m (\x. a * (f:A->complex) x)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_SUB; MEASURE_REAL_INTEGRAL_ADD;
                 MEASURE_REAL_INTEGRAL_LMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS; DIMINDEX_2; FORALL_2] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT; DIMINDEX_2; ARITH;
               MEASURE_REAL_INTEGRAL_SUB; MEASURE_REAL_INTEGRAL_ADD;
               MEASURE_REAL_INTEGRAL_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* Integrals of functions equal almost everywhere.                           *)
(* ------------------------------------------------------------------------- *)

let MEASURE_NULL_DIFF_EQ = prove
 (`!m a b n:A->bool.
        a IN measure_sets m /\ measure_null m n /\ a DIFF n = b DIFF n /\
        b SUBSET measure_carrier m
        ==> b IN measure_sets m /\
            (b IN measure_finite m <=> a IN measure_finite m) /\
            measure_value m b = measure_value m a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  SUBGOAL_THEN `!s:A->bool. s SUBSET n ==> measure_null m s` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_NULL_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A->bool) DIFF n IN measure_sets m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_NULL_IMP_SETS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A->bool.
        c DIFF n = a DIFF n
        ==> c IN measure_sets m /\
            (c IN measure_finite m <=> (a DIFF n) IN measure_finite m) /\
            measure_value m c = measure_value m (a DIFF n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `c = (a DIFF n) UNION (c INTER n:A->bool)` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_null m (c INTER n:A->bool)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[measure_null] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `(a:A->bool) DIFF n`;
                   `c INTER n:A->bool`] MEASURE_SPACE_DISJOINT_UNION) THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS; REAL_ADD_RID] THEN
    ANTS_TAC THENL [SET_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[MEASURE_SETS_UNION; MEASURE_FINITE_IMP_SETS] THEN
    ASM_CASES_TAC `(a:A->bool) DIFF n IN measure_finite m` THEN
    ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `b:A->bool` th) THEN
                          MP_TAC(SPEC `a:A->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

let MEASURE_REAL_INTEGRAL_AE_EQ = prove
 (`!m (f:A->real) g.
        measure_real_integrable m f /\ measure_ae m (\x. f x = g x)
        ==> measure_real_integrable m g /\
            measure_real_integral m g = measure_real_integral m f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!q:real->real.
      (!t. {x | x IN measure_carrier m /\ t < q((f:A->real) x)} IN
           measure_sets m)
      ==> !t. {x | x IN measure_carrier m /\ t < q(g x)} IN measure_sets m /\
              ({x | x IN measure_carrier m /\ t < q(g x)} IN measure_finite m
               <=> {x | x IN measure_carrier m /\ t < q(f x)} IN
                   measure_finite m) /\
              measure_value m {x | x IN measure_carrier m /\ t < q(g x)} =
              measure_value m {x | x IN measure_carrier m /\ t < q(f x)}`
  (LABEL_TAC "Q") THENL
   [GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC MEASURE_NULL_DIFF_EQ THEN
    EXISTS_TAC `n:A->bool` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; SUBSET; IN_DIFF; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [measure_real_integrable]) THEN
  SUBGOAL_THEN
   `measure_measurable m (lift o (\x. --((f:A->real) x))) /\
    measure_measurable m (lift o (\x. abs((f:A->real) x)))`
  MP_TAC THENL
   [ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_NEG; MEASURE_MEASURABLE_REAL_ABS];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MEASURE_MEASURABLE_REAL]) THEN
  REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "Q" (fun th -> MP_TAC(SPEC `\y:real. y` th) THEN
    MP_TAC(SPEC `\y:real. abs y` th) THEN MP_TAC(SPEC `\y:real. --y` th)) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM])) THEN
  ASM_REWRITE_TAC[measure_real_integrable; measure_real_integral;
                  MEASURE_MEASURABLE_REAL]);;

let MEASURE_INTEGRAL_AE_EQ = prove
 (`!m (f:A->real^N) g.
        measure_integrable m f /\ measure_ae m (\x. f x = g x)
        ==> measure_integrable m g /\
            measure_integral m g = measure_integral m f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N)
        ==> measure_real_integrable m (\x. (g:A->real^N) x$i) /\
            measure_real_integral m (\x. g x$i) =
            measure_real_integral m (\x. (f:A->real^N) x$i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_AE_EQ THEN
    ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      MEASURE_AE_MONO)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_integrable m (g:A->real^N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[measure_integrable];
    ASM_SIMP_TAC[MEASURE_INTEGRAL_EQ_COMPONENTS; MEASURE_INTEGRAL_COMPONENT]]);;

(* ------------------------------------------------------------------------- *)
(* The Lebesgue bridge: lebesgue_measure and the Multivariate integral.      *)
(* ------------------------------------------------------------------------- *)

let LEBESGUE_MEASURE_CARRIER = prove
 (`measure_carrier(lebesgue_measure:(real^N)measure_space) = (:real^N)`,
  REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS]);;

let LEBESGUE_MEASURE_SETS = prove
 (`!s:real^N->bool.
        s IN measure_sets lebesgue_measure <=> lebesgue_measurable s`,
  REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM]);;

let LEBESGUE_MEASURE_FINITE = prove
 (`!s:real^N->bool. s IN measure_finite lebesgue_measure <=> measurable s`,
  REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM]);;

let LEBESGUE_MEASURE_VALUE = prove
 (`!s:real^N->bool.
        measurable s ==> measure_value lebesgue_measure s = measure s`,
  SIMP_TAC[LEBESGUE_MEASURE_COMPONENTS]);;

let LEBESGUE_MEASURE_NULL = prove
 (`!s:real^N->bool. measure_null lebesgue_measure s <=> negligible s`,
  REWRITE_TAC[measure_null; LEBESGUE_MEASURE_FINITE] THEN
  MESON_TAC[LEBESGUE_MEASURE_VALUE; NEGLIGIBLE_EQ_MEASURE_0]);;

let MEASURE_MEASURABLE_LEBESGUE = prove
 (`!f:real^M->real^N.
        measure_measurable lebesgue_measure f <=> f measurable_on (:real^M)`,
  GEN_TAC THEN
  REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; LEBESGUE_MEASURE_CARRIER;
              LEBESGUE_MEASURE_SETS; IN_UNIV;
              MEASURABLE_ON_PREIMAGE_HALFSPACE_COMPONENT_GT; real_gt] THEN
  MESON_TAC[]);;

let LEBESGUE_STEP_HAS_INTEGRAL = prove
 (`!(e:I->real^N->bool) c k.
        FINITE k /\ (!i. i IN k ==> measurable (e i))
        ==> ((\x. lift(sum k (\i. if x IN e i then c i else &0))) has_integral
             lift(sum k (\i. c i * measure(e i)))) (:real^N)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUM; o_DEF] THEN
  MATCH_MP_TAC HAS_INTEGRAL_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  REWRITE_TAC[COND_RAND; LIFT_NUM; HAS_INTEGRAL_RESTRICT_UNIV] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[LIFT_CMUL] THEN
  MATCH_MP_TAC HAS_INTEGRAL_CONST_GEN THEN ASM_SIMP_TAC[]);;

let LEBESGUE_LEVEL_MEASURABLE = prove
 (`!(f:real^N->real) c.
        (lift o f) integrable_on (:real^N) /\ (!x. &0 <= f x) /\ &0 < c
        ==> measurable {x | c <= f x}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MEASURABLE_INTEGRABLE] THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
  EXISTS_TAC `\x. inv(c:real) % (lift o (f:real^N->real)) x` THEN
  ASM_SIMP_TAC[INTEGRABLE_CMUL; ETA_AX] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM indicator; MEASURABLE_ON_INDICATOR; INTER_UNIV] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP INTEGRABLE_IMP_MEASURABLE) THEN
    REWRITE_TAC[MEASURABLE_ON_PREIMAGE_HALFSPACE_COMPONENT_GE] THEN
    DISCH_THEN(MP_TAC o SPECL [`c:real`; `1`]) THEN
    REWRITE_TAC[DIMINDEX_1; LE_REFL; GSYM drop; o_THM; LIFT_DROP; real_ge] THEN
    DISCH_THEN ACCEPT_TAC;
    X_GEN_TAC `x:real^N` THEN
    REWRITE_TAC[IN_UNIV; IN_ELIM_THM; o_THM; DROP_CMUL; LIFT_DROP] THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[NORM_0; GSYM LIFT_NUM; NORM_LIFT; REAL_ABS_NUM] THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(c:real) * c` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_LE_REFL];
        MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]];
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]]]);;

let LEBESGUE_DYADIC_CORE = prove
 (`!f:real^N->real.
        (!x. &0 <= f x) /\
        (!n k. 1 <= k ==> measurable {x | &k * inv(&2 pow n) <=
          (f:real^N->real) x})
        ==> (!n x. &0 <= sum(1..n * 2 EXP n) (\k. if &k * inv(&2 pow n) <=
          (f:real^N->real) x then inv(&2 pow n) else &0) /\ sum(1..n * 2 EXP n)
            (\k. if &k * inv(&2 pow n) <= (f:real^N->real) x then inv(&2 pow n)
              else &0) <= f x /\
                   sum(1..n * 2 EXP n) (\k. if &k * inv(&2 pow n) <=
                     (f:real^N->real) x then inv(&2 pow n) else &0) <=
                       sum(1..SUC n * 2 EXP SUC n) (\k. if &k * inv(&2 pow SUC
                         n) <= (f:real^N->real) x then inv(&2 pow SUC n) else
                           &0)) /\
            (!x. ((\n. sum(1..n * 2 EXP n) (\k. if &k * inv(&2 pow n) <=
              (f:real^N->real) x then inv(&2 pow n) else &0)) ---> f x)
                sequentially) /\
            (!x. ((\n. lift(sum(1..n * 2 EXP n) (\k. if &k * inv(&2 pow n) <=
              (f:real^N->real) x then inv(&2 pow n) else &0))) --> lift(f x))
                sequentially) /\
            (!n. measure_real_integrable lebesgue_measure (\x. sum(1..n * 2 EXP
              n) (\k. if &k * inv(&2 pow n) <= (f:real^N->real) x then inv(&2
                pow n) else &0)) /\
                 measure_real_integral lebesgue_measure (\x. sum(1..n * 2 EXP
                   n) (\k. if &k * inv(&2 pow n) <= (f:real^N->real) x then
                     inv(&2 pow n) else &0)) =
                 sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure {x | &k *
                   inv(&2 pow n) <= (f:real^N->real) x})) /\
            (!n. ((\x. lift(sum(1..n * 2 EXP n) (\k. if &k * inv(&2 pow n) <=
              (f:real^N->real) x then inv(&2 pow n) else &0))) has_integral
                lift(sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure {x | &k *
                  inv(&2 pow n) <= (f:real^N->real) x}))) (:real^N)) /\
            (!n. &0 <= sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure {x | &k
              * inv(&2 pow n) <= (f:real^N->real) x}))`,
  GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (b ==> c) /\ d /\ e /\ f
                     ==> a /\ b /\ c /\ d /\ e /\ f`) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    ASM_SIMP_TAC[DYADIC_SUM_FLOOR; DYADIC_FLOOR_BOUNDS; DYADIC_FLOOR_MONO];
    GEN_TAC THEN ASM_SIMP_TAC[DYADIC_SUM_FLOOR; DYADIC_FLOOR_LIMIT];
    REWRITE_TAC[TENDSTO_REAL; o_DEF] THEN DISCH_THEN ACCEPT_TAC;
    X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`lebesgue_measure:(real^N)measure_space`;
                   `\x:real^N. &0:real`;
                   `\k. {x | &k * inv(&2 pow n) <= (f:real^N->real) x}`;
                     `\k:num. inv(&2 pow n)`; `1..n * 2 EXP n`]
      MEASURE_REAL_INTEGRAL_POS_STEPS) THEN
    REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO; REAL_ADD_LID; FINITE_NUMSEG;
                REAL_LE_REFL; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LEBESGUE_MEASURE_FINITE; IN_NUMSEG; REAL_LT_INV_EQ;
                   REAL_LT_POW2];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
      X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[LEBESGUE_MEASURE_VALUE]];
    X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`\k. {x | &k * inv(&2 pow n) <= (f:real^N->real) x}`;
      `\k:num. inv(&2 pow n)`; `1..n * 2 EXP n`]
      LEBESGUE_STEP_HAS_INTEGRAL) THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; IN_ELIM_THM] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
    GEN_TAC THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS; MEASURE_POS_LE]]);;

let LEBESGUE_REAL_INTEGRAL_POS = prove
 (`!f:real^N->real.
        (!x. &0 <= f x)
        ==> (measure_real_integrable lebesgue_measure f <=>
             (lift o f) integrable_on (:real^N)) /\
            (measure_real_integrable lebesgue_measure f
             ==> measure_real_integral lebesgue_measure f =
                 drop(integral (:real^N) (lift o f)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_real_integrable lebesgue_measure (f:real^N->real)
    ==> (lift o f) integrable_on (:real^N) /\
        measure_real_integral lebesgue_measure f =
        drop(integral (:real^N) (lift o f))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`lebesgue_measure:(real^N)measure_space`; `f:real^N->real`]
      MEASURE_REAL_DYADIC_STEPS) THEN
    REWRITE_TAC[LEBESGUE_MEASURE_CARRIER; LEBESGUE_MEASURE_FINITE; IN_UNIV;
                IN_ELIM_THM] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPEC `f:real^N->real` LEBESGUE_DYADIC_CORE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(!n. sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure {x | &k * inv(&2
       pow n) <= (f:real^N->real) x}) <= measure_real_integral lebesgue_measure
         (f:real^N->real)) /\
      ((\n. sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure {x | &k * inv(&2
        pow n) <= (f:real^N->real) x})) ---> measure_real_integral
          lebesgue_measure f) sequentially`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `!n. sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure {x |
       &k * inv(&2 pow n) <= (f:real^N->real) x}) = sum(1..n * 2 EXP n) (\k.
         inv(&2 pow n) * measure_value lebesgue_measure {x | &k * inv(&2 pow n)
           <= (f:real^N->real) x})` (fun th -> REWRITE_TAC[th]) THENL
       [X_GEN_TAC `n:num` THEN
        MP_TAC(SPEC `n:num` (ASSUME
         `!n. measure_real_integrable lebesgue_measure (\x. sum(1..n * 2 EXP n)
           (\k. if &k * inv(&2 pow n) <= (f:real^N->real) x then inv(&2 pow n)
             else &0)) /\
              measure_real_integral lebesgue_measure (\x. sum(1..n * 2 EXP n)
                (\k. if &k * inv(&2 pow n) <= (f:real^N->real) x then inv(&2
                  pow n) else &0)) =
              sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure {x | &k * inv(&2
                pow n) <= (f:real^N->real) x})`)) THEN
        MP_TAC(SPEC `n:num` (ASSUME
         `!n. measure_real_integrable lebesgue_measure (\x. sum(1..n * 2 EXP n)
           (\k. if &k * inv(&2 pow n) <= (f:real^N->real) x then inv(&2 pow n)
             else &0)) /\
              measure_real_integral lebesgue_measure (\x. sum(1..n * 2 EXP n)
                (\k. if &k * inv(&2 pow n) <= (f:real^N->real) x then inv(&2
                  pow n) else &0)) =
              sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure_value
                lebesgue_measure {x | &k * inv(&2 pow n) <= (f:real^N->real)
                  x})`)) THEN
        DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
        DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT2);
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. integral (:real^N) (\x. lift(sum(1..n * 2 EXP n) (\k. if &k * inv(&2
       pow n) <= (f:real^N->real) x then inv(&2 pow n) else &0))) =
         lift(sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure {x | &k * inv(&2
           pow n) <= (f:real^N->real) x}))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\n x. lift(sum(1..n * 2 EXP n) (\k. if &k * inv(&2 pow n)
      <= (f:real^N->real) x then inv(&2 pow n) else &0))`; `lift o
        (f:real^N->real)`;
                   `(:real^N)`] MONOTONE_CONVERGENCE_INCREASING) THEN
    REWRITE_TAC[IN_UNIV; o_THM; LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `n:num` THEN REWRITE_TAC[integrable_on] THEN
        EXISTS_TAC `lift(sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure {x |
          &k * inv(&2 pow n) <= (f:real^N->real) x}))` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[BOUNDED_POS; FORALL_IN_GSPEC; IN_UNIV; NORM_LIFT] THEN
        EXISTS_TAC
         `abs(measure_real_integral lebesgue_measure (f:real^N->real)) + &1`
           THEN
        REWRITE_TAC[REAL_ARITH `!x:real. &0 < abs x + &1`] THEN
        X_GEN_TAC `n:num` THEN
        MATCH_MP_TAC(REAL_ARITH
          `&0 <= (x:real) /\ x <= y ==> abs x <= abs y + &1`)
          THEN
        ASM_REWRITE_TAC[]];
      STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC(MESON[LIFT_DROP] `lift a = b ==> a = drop b`) THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
    EXISTS_TAC `\n. lift(sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure {x |
      &k * inv(&2 pow n) <= (f:real^N->real) x}))` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    UNDISCH_TAC
     `((\n. sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure {x | &k * inv(&2
       pow n) <= (f:real^N->real) x})) ---> measure_real_integral
         lebesgue_measure
                          (f:real^N->real)) sequentially` THEN
    REWRITE_TAC[TENDSTO_REAL; o_DEF] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) /\ (p ==> q /\ r) ==> (p <=> q) /\ (p ==> r)`)
    THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n k. 1 <= k ==> measurable {x | &k * inv(&2 pow n) <=
    (f:real^N->real) x}` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LEBESGUE_LEVEL_MEASURABLE THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; REAL_LT_INV_EQ; REAL_LT_POW2;
                 ARITH_RULE `1 <= k ==> 0 < k`];
    ALL_TAC] THEN
  MP_TAC(SPEC `f:real^N->real` LEBESGUE_DYADIC_CORE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`lebesgue_measure:(real^N)measure_space`; `\n x. sum(1..n * 2
    EXP n) (\k. if &k * inv(&2 pow n) <= (f:real^N->real) x then inv(&2 pow n)
      else &0)`;
                 `f:real^N->real`;
                 `drop(integral (:real^N) (lift o (f:real^N->real)))`]
    MEASURE_REAL_INTEGRAL_POS_MONOTONE) THEN
  REWRITE_TAC[LEBESGUE_MEASURE_CARRIER; IN_UNIV] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `sum(1..n * 2 EXP n) (\k. inv(&2 pow n) * measure {x | &k * inv(&2 pow n)
       <= (f:real^N->real) x}) = drop(integral (:real^N) (\x. lift(sum(1..n * 2
         EXP n) (\k. if &k * inv(&2 pow n) <= (f:real^N->real) x then inv(&2
           pow n) else &0))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(MESON[LIFT_DROP] `b = lift a ==> a = drop b`) THEN
      MATCH_MP_TAC INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_DROP_LE THEN
    ASM_REWRITE_TAC[o_THM; LIFT_DROP; IN_UNIV] THEN
    REWRITE_TAC[integrable_on] THEN EXISTS_TAC `lift(sum(1..n * 2 EXP n) (\k.
      inv(&2 pow n) * measure {x | &k * inv(&2 pow n) <= (f:real^N->real) x}))`
        THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

let MEASURE_REAL_INTEGRABLE_LEBESGUE = prove
 (`!f:real^N->real.
        measure_real_integrable lebesgue_measure f <=>
        (lift o f) absolutely_integrable_on (:real^N)`,
  GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
  GEN_REWRITE_TAC RAND_CONV [ABSOLUTELY_INTEGRABLE_MEASURABLE] THEN
  REWRITE_TAC[MEASURE_MEASURABLE_LEBESGUE] THEN
  MP_TAC(ISPEC `\x. abs((f:real^N->real) x)` LEBESGUE_REAL_INTEGRAL_POS) THEN
  REWRITE_TAC[REAL_ABS_POS] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  REWRITE_TAC[o_DEF; NORM_LIFT]);;

let MEASURE_REAL_INTEGRAL_LEBESGUE = prove
 (`!f:real^N->real.
        measure_real_integrable lebesgue_measure f
        ==> measure_real_integral lebesgue_measure f =
            drop(integral (:real^N) (lift o f))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MEASURE_REAL_INTEGRAL_POSNEG) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `\x. max ((f:real^N->real) x) (&0)`
    LEBESGUE_REAL_INTEGRAL_POS) THEN
  MP_TAC(ISPEC `\x. max (--((f:real^N->real) x)) (&0)`
    LEBESGUE_REAL_INTEGRAL_POS) THEN
  REWRITE_TAC[REAL_ARITH `!x:real. &0 <= max x (&0)`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[GSYM DROP_SUB] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM INTEGRAL_SUB] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; GSYM LIFT_SUB] THEN
  GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let MEASURE_INTEGRABLE_LEBESGUE = prove
 (`!f:real^M->real^N.
        measure_integrable lebesgue_measure f <=>
        f absolutely_integrable_on (:real^M)`,
  GEN_TAC THEN
  REWRITE_TAC[measure_integrable; MEASURE_REAL_INTEGRABLE_LEBESGUE] THEN
  GEN_REWRITE_TAC RAND_CONV [ABSOLUTELY_INTEGRABLE_COMPONENTWISE] THEN
  REWRITE_TAC[o_DEF]);;

let MEASURE_INTEGRAL_LEBESGUE = prove
 (`!f:real^M->real^N.
        measure_integrable lebesgue_measure f
        ==> measure_integral lebesgue_measure f = integral (:real^M) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE o
              REWRITE_RULE[MEASURE_INTEGRABLE_LEBESGUE]) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP MEASURE_INTEGRAL_EQ_COMPONENTS th]) THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_COMPONENT] THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] MEASURE_REAL_INTEGRAL_LEBESGUE) THEN
  UNDISCH_TAC `measure_integrable lebesgue_measure (f:real^M->real^N)` THEN
  REWRITE_TAC[measure_integrable] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

