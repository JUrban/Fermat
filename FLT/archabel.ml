(* ========================================================================= *)
(* Abel inversion on the real line: an Abel inverse abi on smooth compactly  *)
(* supported functions real^1 -> complex that is linear, takes smooth        *)
(* compactly supported G on real^1 x real^N to jointly smooth slices, keeps  *)
(* the vanishing for R <= drop xi, and inverts the Abel transform: for       *)
(* every eta0 the singular integral over {xi | eta0 < xi} of abi(G) /        *)
(* sqrt(xi - eta0) is absolutely integrable and equals G at eta0.            *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/transcendentals.ml";;
needs "FLT/cinfinity.ml";;
needs "FLT/archcasimir.ml";;
needs "FLT/mf_newform_level.ml";;

let EXISTS_ABELINVERSE_LINEAR_CONTDIFF_EQ_ZERO_OF_LE_INTEGRAL_DIV_SQRT_SUB_EQ =
  let SMOOTH_ON_LOCAL = prove
   (`!s (f:real^M->real^N).
        open s /\ (!x. x IN s ==> ?u. open u /\ x IN u /\ smooth_on u f)
        ==> smooth_on s f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[smooth_on] THEN
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT;
                 CONTINUOUS_ON_EQ_CONTINUOUS_AT] THEN
    CONJ_TAC THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[smooth_on] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:real^M->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_ON_EQ_DIFFERENTIABLE_AT;
                 CONTINUOUS_ON_EQ_CONTINUOUS_AT] THEN
    ASM_MESON_TAC[]) in
  let AB_SQ_CHANGE = prove
   (`!f:real^1->real^N c b.
        ((\u. (&2 * drop u) % f(lift(c + drop u pow 2)))
           absolutely_integrable_on {u | &0 <= drop u} /\
         integral {u | &0 <= drop u}
           (\u. (&2 * drop u) % f(lift(c + drop u pow 2))) = b) <=>
        (f absolutely_integrable_on {x | c <= drop x} /\
         integral {x | c <= drop x} f = b)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`f:real^1->real^N`; `\u:real^1. lift(c + drop u pow 2)`;
                   `\x:real. &2 * x`; `{u:real^1 | &0 <= drop u}`; `b:real^N`]
                  HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
        REWRITE_TAC[drop; GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE];
        REWRITE_TAC[IN_ELIM_THM; GSYM DROP_EQ; LIFT_DROP] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_EQ THEN
        EXISTS_TAC `2` THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
        X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
        MP_TAC(INST [`\x:real. c + x pow 2`,`f:real->real`;
                     `&2 * drop u`,`f':real`; `drop u`,`x:real`]
                    HAS_REAL_VECTOR_DERIVATIVE_AT) THEN
        REWRITE_TAC[o_DEF; LIFT_DROP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (\u:real^1. lift(c + drop u pow 2)) {u | &0 <= drop u} =
                  {x | c <= drop x}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `x:real^1`
       THEN
      EQ_TAC THENL
       [STRIP_TAC THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
        REWRITE_TAC[REAL_LE_ADDR; REAL_LE_POW_2];
        DISCH_TAC THEN EXISTS_TAC `lift(sqrt(drop x - c))` THEN
        ASM_SIMP_TAC[LIFT_DROP; SQRT_POS_LE; REAL_SUB_LE; SQRT_POW_2] THEN
        REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `!u:real^1. u IN {u | &0 <= drop u}
       ==> (\u. abs(&2 * drop u) % (f:real^1->real^N)(lift(c + drop u pow 2))) u
         =
           (\u. (&2 * drop u) % f(lift(c + drop u pow 2))) u` ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= (x:real) ==> abs(&2 * x) = &2 * x`];
      ALL_TAC] THEN
    EQ_TAC THEN STRIP_TAC THEN
    ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_EQ; INTEGRAL_EQ]) in
  let AB_HALFLINE_AI = prove
   (`!G:real^1->real^N c R.
        G continuous_on (:real^1) /\ (!x. R <= drop x ==> G x = vec 0)
        ==> G absolutely_integrable_on {x | c <= drop x}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\x. if x IN interval[lift c,lift(max c R)]
                       then (G:real^1->real^N) x
                       else vec 0) absolutely_integrable_on (:real^1)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      ALL_TAC] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
    EXISTS_TAC `\x. if x IN interval[lift c,lift(max c R)] then
      (G:real^1->real^N) x
                    else vec 0` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP] THEN
      X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      EXISTS_TAC `(:real^1)` THEN ASM_REWRITE_TAC[SUBSET_UNIV] THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
      REWRITE_TAC[drop; GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE]]) in
  let AB_RADIAL_AI = prove
   (`!q:real^1->real^N R.
        q continuous_on (:real^1) /\ (!t. R <= drop t ==> q t = vec 0)
        ==> (\z:complex. q(lift(norm z pow 2))) continuous_on (:complex) /\
            (\z:complex. q(lift(norm z pow 2))) absolutely_integrable_on
            (:complex)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\z:complex. (q:real^1->real^N)(lift(norm z pow 2)))
                  continuous_on (:complex)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\z:complex. lift(norm z pow 2)`; `q:real^1->real^N`;
                     `(:complex)`] CONTINUOUS_ON_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
        MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
        REWRITE_TAC[CONTINUOUS_ON_ID];
        ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `(\z. if z IN cball(vec 0:complex,sqrt(abs R))
                       then (q:real^1->real^N)(lift(norm z pow 2))
                       else vec 0) absolutely_integrable_on (:complex)`
    MP_TAC THENL
     [REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
      MP_TAC(ISPEC `cball(vec 0:complex,sqrt(abs R))`
                   BOUNDED_SUBSET_CLOSED_INTERVAL_SYMMETRIC) THEN
      REWRITE_TAC[BOUNDED_CBALL] THEN DISCH_THEN(X_CHOOSE_TAC `a:complex`) THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      EXISTS_TAC `interval[--a:complex,a]` THEN
      ASM_SIMP_TAC[LEBESGUE_MEASURABLE_CLOSED; CLOSED_CBALL] THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:complex)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ABSOLUTELY_INTEGRABLE_EQ) THEN
    X_GEN_TAC `z:complex` THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[IN_CBALL_0] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[LIFT_DROP] THEN
    MATCH_MP_TAC(REAL_ARITH `abs(R:real) <= x ==> R <= x`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sqrt(abs R) pow 2` THEN
    CONJ_TAC THENL [SIMP_TAC[SQRT_POW_2; REAL_ABS_POS; REAL_LE_REFL]; ALL_TAC]
      THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN SIMP_TAC[SQRT_POS_LE; REAL_ABS_POS] THEN
    ASM_REAL_ARITH_TAC) in
  let AB_POLAR_STRIP = prove
   (`!g:real^1->real^N.
        (\z. if z IN {z | &0 <= Re z /\ &0 <= Im z /\ Im z <= &2 * pi}
             then Re z % g(lift(Re z)) else vec 0)
        absolutely_integrable_on (:complex)
        ==> integral {z | &0 <= Re z /\ &0 <= Im z /\ Im z <= &2 * pi}
                     (\z. Re z % g(lift(Re z))) =
            (&2 * pi) % integral {x | &0 <= drop x} (\x. drop x % g x)`,
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_FUBINI) THEN
    REWRITE_TAC[INTEGRAL_RESTRICT_UNIV; IN_ELIM_THM; RE; IM; LIFT_DROP] THEN
    DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
    SUBGOAL_THEN
     `!y:real^1. integral (:real^1)
         (\x. if &0 <= drop x /\ &0 <= drop y /\ drop y <= &2 * pi
              then drop x % (g:real^1->real^N) x else vec 0) =
         (if &0 <= drop y /\ drop y <= &2 * pi
          then integral {x | &0 <= drop x} (\x. drop x % g x) else vec 0)`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `y:real^1` THEN
      ASM_CASES_TAC `&0 <= drop(y:real^1) /\ drop y <= &2 * pi` THEN
      ASM_REWRITE_TAC[INTEGRAL_0] THEN
      ONCE_REWRITE_TAC[GSYM INTEGRAL_RESTRICT_UNIV] THEN
      REWRITE_TAC[IN_UNIV; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\y:real^1. if &0 <= drop y /\ drop y <= &2 * pi
                  then integral {x | &0 <= drop x} (\x. drop x %
                    (g:real^1->real^N) x)
                  else vec 0) =
      (\y. if y IN interval[vec 0,lift(&2 * pi)]
           then (\y. integral {x | &0 <= drop x} (\x. drop x % g x)) y
           else vec 0)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; IN_INTERVAL_1; DROP_VEC; LIFT_DROP]; ALL_TAC] THEN
    REWRITE_TAC[INTEGRAL_RESTRICT_UNIV; INTEGRAL_CONST] THEN
    SIMP_TAC[CONTENT_1; LIFT_DROP; DROP_VEC; PI_POS; REAL_LT_IMP_LE;
             REAL_ARITH `&0 < pi ==> &0 <= &2 * pi`; REAL_SUB_RZERO]) in
  let AB_RADIAL = prove
   (`!q:real^1->real^N R.
        q continuous_on (:real^1) /\ (!t. R <= drop t ==> q t = vec 0)
        ==> integral (:complex) (\z. q(lift(norm z pow 2))) =
            pi % integral {t | &0 <= drop t} q`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`q:real^1->real^N`; `R:real`] AB_RADIAL_AI) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\z:complex. (q:real^1->real^N)(lift(norm z pow 2))`;
                   `integral (:complex) (\z:complex. (q:real^1->real^N)
                      (lift(norm z pow 2)))`]
                  HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_POLAR) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; NORM_CEXP_II;
                    REAL_MUL_RID; REAL_POW2_ABS] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPEC `\x:real^1. (q:real^1->real^N)(lift(drop x pow 2))`
                 AB_POLAR_STRIP) THEN
    REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`q:real^1->real^N`; `&0:real`; `R:real`] AB_HALFLINE_AI) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`q:real^1->real^N`; `&0:real`;
                   `integral {t | &0 <= drop t} (q:real^1->real^N)`]
                  AB_SQ_CHANGE) THEN
    ASM_REWRITE_TAC[REAL_ADD_LID] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN `(\u:real^1. drop u % (q:real^1->real^N)(lift(drop u pow 2)))
                  integrable_on {u | &0 <= drop u}` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(\u:real^1. drop u % (q:real^1->real^N)(lift(drop u pow 2))) =
        (\u. (&1 / &2) % (\u. (&2 * drop u) % q(lift(drop u pow 2))) u)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; VECTOR_MUL_ASSOC] THEN GEN_TAC THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
        MATCH_MP_TAC INTEGRABLE_CMUL THEN
        ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM VECTOR_MUL_ASSOC] THEN ASM_SIMP_TAC[INTEGRAL_CMUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[VECTOR_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC) in
  let AB_KEY = prove
   (`!g:real^1->real^N c R.
        g continuous_on (:real^1) /\ (!t. R <= drop t ==> g t = vec 0)
        ==> integral (:real^1)
              (\v. integral (:real^1)
                     (\u. g(lift(c + drop u pow 2 + drop v pow 2)))) =
            pi % integral {t | &0 <= drop t} (\t. g(lift(c + drop t)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\t:real^1. (g:real^1->real^N)(lift(c + drop t))) continuous_on (:real^1)
       /\
      (!t. R - c <= drop t
           ==> (\t:real^1. (g:real^1->real^N)(lift(c + drop t))) t = vec 0)`
    ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`\t:real^1. lift c + t`; `g:real^1->real^N`;
                       `(:real^1)`] CONTINUOUS_ON_COMPOSE) THEN
        REWRITE_TAC[o_DEF; LIFT_ADD; LIFT_DROP] THEN
        DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
          ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
        REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        REWRITE_TAC[LIFT_DROP] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP AB_RADIAL) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP AB_RADIAL_AI) THEN
    REWRITE_TAC[LIFT_DROP] THEN STRIP_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_FUBINI) THEN
    REWRITE_TAC[COMPLEX_SQNORM; RE; IM] THEN
    DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN REWRITE_TAC[]) in
  let AB_HALFLINE_INTERVAL = prove
   (`!h:real^1->real^N B.
        (!t. B < drop t ==> h t = vec 0)
        ==> integral {t | &0 <= drop t} h = integral (interval[vec 0,lift B])
          h`,
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM INTEGRAL_RESTRICT_UNIV] THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM; IN_INTERVAL_1; DROP_VEC; LIFT_DROP]
      THEN
    X_GEN_TAC `t:real^1` THEN ASM_CASES_TAC `B < drop(t:real^1)` THENL
     [ASM_SIMP_TAC[COND_ID];
      ASM_SIMP_TAC[REAL_ARITH `~((B:real) < x) ==> x <= B`]]) in
  let AB_FTC_HALF = prove
   (`!f:real^1->real^N f' c R.
        (!x. (f has_vector_derivative f' x) (at x)) /\
        (!x. R <= drop x ==> f x = vec 0)
        ==> integral {t | &0 <= drop t} (\t. f'(lift(c + drop t))) =
            --(f(lift c))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!x. R < drop x ==> (f':real^1->real^N) x = vec 0`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
      MAP_EVERY EXISTS_TAC [`f:real^1->real^N`; `x:real^1`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT
        THEN
      MAP_EVERY EXISTS_TAC [`\x:real^1. vec 0:real^N`; `drop x - R`] THEN
      REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `y:real^1` THEN REWRITE_TAC[DIST_REAL; GSYM drop] THEN
      DISCH_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\t:real^1. (f':real^1->real^N)(lift(c + drop t))`;
                   `max (&0) ((R:real) - c)`] AB_HALFLINE_INTERVAL) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[LIFT_DROP] THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`\t:real^1. (f:real^1->real^N)(lift(c + drop t))`;
                   `\t:real^1. (f':real^1->real^N)(lift(c + drop t))`;
                   `vec 0:real^1`; `lift(max (&0) (R - c))`]
                  FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[DROP_VEC; LIFT_DROP] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
      MP_TAC(ISPECL [`\t:real^1. lift c + t`; `f:real^1->real^N`;
                     `vec 1:real^1`; `(f':real^1->real^N)(lift c + t)`;
                     `t:real^1`] VECTOR_DIFF_CHAIN_AT) THEN
      REWRITE_TAC[o_DEF; DROP_VEC; VECTOR_MUL_LID; LIFT_ADD; LIFT_DROP] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `vec 1:real^1 = vec 0 + vec 1` SUBST1_TAC THENL
       [REWRITE_TAC[VECTOR_ADD_LID]; ALL_TAC] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN
      REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST; HAS_VECTOR_DERIVATIVE_ID];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
    REWRITE_TAC[LIFT_DROP; DROP_VEC; REAL_ADD_RID] THEN
    SUBGOAL_THEN `(f:real^1->real^N)(lift(c + max (&0) (R - c))) = vec 0`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[LIFT_DROP; REAL_ARITH `(R:real) <= c + max (&0) (R - c)`];
      REWRITE_TAC[VECTOR_SUB_LZERO]]) in
  let AB_KEY_AI = prove
   (`!g:real^1->real^N c R.
        g continuous_on (:real^1) /\ (!t. R <= drop t ==> g t = vec 0)
        ==> (\v. integral (:real^1)
                   (\u. g(lift(c + drop u pow 2 + drop v pow 2))))
            absolutely_integrable_on (:real^1)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\t:real^1. (g:real^1->real^N)(lift(c + drop t))) continuous_on (:real^1)
       /\
      (!t. R - c <= drop t
           ==> (\t:real^1. (g:real^1->real^N)(lift(c + drop t))) t = vec 0)`
    ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`\t:real^1. lift c + t`; `g:real^1->real^N`;
                       `(:real^1)`] CONTINUOUS_ON_COMPOSE) THEN
        REWRITE_TAC[o_DEF; LIFT_ADD; LIFT_DROP] THEN
        DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
          ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
        REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        REWRITE_TAC[LIFT_DROP] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP AB_RADIAL_AI) THEN
    REWRITE_TAC[LIFT_DROP] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_FUBINI) THEN
    REWRITE_TAC[COMPLEX_SQNORM; RE; IM] THEN SIMP_TAC[]) in
  let AB_DERIV_VANISH = prove
   (`!f:real^1->real^N f' R.
        (!x. (f has_vector_derivative f' x) (at x)) /\
        (!x. R <= drop x ==> f x = vec 0)
        ==> !x. R < drop x ==> f' x = vec 0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
    MAP_EVERY EXISTS_TAC [`f:real^1->real^N`; `x:real^1`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC [`\x:real^1. vec 0:real^N`; `drop x - R`] THEN
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:real^1` THEN REWRITE_TAC[DIST_REAL; GSYM drop] THEN
    DISCH_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC) in
  let AB_ABEL_ABEL = prove
   (`!f:real^1->real^N f' c R.
        (!x. (f has_vector_derivative f' x) (at x)) /\
        f' continuous_on (:real^1) /\
        (!x. R <= drop x ==> f x = vec 0)
        ==> integral (:real^1)
              (\v. --(inv pi) % integral (:real^1)
                     (\u. f'(lift((c + drop v pow 2) + drop u pow 2)))) =
            f(lift c)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!t. R + &1 <= drop t ==> (f':real^1->real^N) t = vec 0`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:real^1->real^N`; `f':real^1->real^N`; `R:real`]
                    AB_DERIV_VANISH) THEN
      ASM_REWRITE_TAC[] THEN
      MESON_TAC[REAL_ARITH `(R:real) + &1 <= x ==> R < x`];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `((c:real) + x) + y = c + y + x`] THEN
    MP_TAC(ISPECL [`f':real^1->real^N`; `c:real`; `(R:real) + &1`] AB_KEY_AI)
      THEN
    MP_TAC(ISPECL [`f':real^1->real^N`; `c:real`; `(R:real) + &1`] AB_KEY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
    ASM_SIMP_TAC[INTEGRAL_CMUL] THEN
    MP_TAC(ISPECL [`f:real^1->real^N`; `f':real^1->real^N`; `c:real`;
                   `R:real`] AB_FTC_HALF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[VECTOR_MUL_ASSOC; VECTOR_MUL_RNEG; VECTOR_MUL_LNEG;
                VECTOR_NEG_NEG] THEN
    SIMP_TAC[REAL_MUL_LINV; PI_NZ; VECTOR_MUL_LID]) in
  let AB_EVEN_HALF = prove
   (`!g:real^1->real^N.
        (!u. g(--u) = g u) /\ g absolutely_integrable_on (:real^1)
        ==> integral (:real^1) g = &2 % integral {u | &0 <= drop u} g`,
    (* Multivariate/measure.ml *)
    ACCEPT_TAC INTEGRAL_EVEN_HALFLINE) in
  let AB_SQ_EVEN_AI = prove
   (`!h:real^1->real^N c R.
        h continuous_on (:real^1) /\ (!t. R <= drop t ==> h t = vec 0)
        ==> (\u. h(lift(c + drop u pow 2))) continuous_on (:real^1) /\
            (\u. h(lift(c + drop u pow 2))) absolutely_integrable_on (:real^1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\u:real^1. (h:real^1->real^N)(lift(c + drop u pow 2)))
                  continuous_on (:real^1)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\u:real^1. lift(c + drop u pow 2)`; `h:real^1->real^N`;
                     `(:real^1)`] CONTINUOUS_ON_COMPOSE) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[LIFT_ADD] THEN MATCH_MP_TAC CONTINUOUS_ON_ADD THEN
        REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
        MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
        REWRITE_TAC[LIFT_DROP; CONTINUOUS_ON_ID];
        ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!u:real^1. ~(u IN interval[--lift(abs(R - c) + &1),lift(abs(R - c) + &1)])
                 ==> (h:real^1->real^N)(lift(c + drop u pow 2)) = vec 0`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_INTERVAL_1; DROP_NEG; LIFT_DROP] THEN
      X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
      SUBGOAL_THEN `abs(R - c) + &1 <= abs(drop(u:real^1))` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= (abs(drop(u:real^1)) - &1) * abs(drop u)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
    EXISTS_TAC `\u:real^1. if u IN interval[--lift(abs(R - c) + &1),
                                            lift(abs(R - c) + &1)]
                           then (h:real^1->real^N)(lift(c + drop u pow 2))
                           else vec 0` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SMT_TAC[];
      REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]]) in
  let AB_SINGULAR = prove
   (`!h:real^1->complex c R.
        h continuous_on (:real^1) /\ (!t. R <= drop t ==> h t = Cx(&0))
        ==> (\x. h x / Cx(sqrt(drop x - c))) absolutely_integrable_on
            {x | c < drop x} /\
            integral {x | c < drop x} (\x. h x / Cx(sqrt(drop x - c))) =
            integral (:real^1) (\u. h(lift(c + drop u pow 2)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real^1->complex`; `c:real`; `R:real`] AB_SQ_EVEN_AI) THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\u:real^1. (h:real^1->complex)(lift(c + drop u pow 2)))
                  absolutely_integrable_on {u:real^1 | &0 <= drop u}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      EXISTS_TAC `(:real^1)` THEN ASM_REWRITE_TAC[SUBSET_UNIV] THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
      REWRITE_TAC[drop; GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u:real^1. u IN {u | &0 <= drop u} DIFF {vec 0}
       ==> (&2 * drop u) %
           ((h:real^1->complex)(lift(c + drop u pow 2)) /
            Cx(sqrt(drop(lift(c + drop u pow 2)) - c))) =
           &2 % h(lift(c + drop u pow 2))`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_DIFF; IN_ELIM_THM; IN_SING; GSYM DROP_EQ; DROP_VEC;
                  LIFT_DROP] THEN
      X_GEN_TAC `u:real^1` THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 < drop(u:real^1)` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `((c:real) + x) - c = x`] THEN
      ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE] THEN
      REWRITE_TAC[COMPLEX_CMUL; CX_MUL] THEN
      SUBGOAL_THEN `~(Cx(drop(u:real^1)) = Cx(&0))` MP_TAC THENL
       [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\x:real^1. (h:real^1->complex) x / Cx(sqrt(drop x - c))`;
                   `c:real`;
                   `&2 % integral {u:real^1 | &0 <= drop u}
                           (\u. (h:real^1->complex)(lift(c + drop u pow 2)))`]
           AB_SQ_CHANGE) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] ABSOLUTELY_INTEGRABLE_SPIKE) THEN
        EXISTS_TAC `\u:real^1. &2 % (h:real^1->complex)(lift(c + drop u pow 2))`
        THEN EXISTS_TAC `{vec 0:real^1}` THEN
        ASM_SIMP_TAC[NEGLIGIBLE_SING; ABSOLUTELY_INTEGRABLE_CMUL];
        TRANS_TAC EQ_TRANS
         `integral {u:real^1 | &0 <= drop u}
            (\u. &2 % (h:real^1->complex)(lift(c + drop u pow 2)))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC INTEGRAL_SPIKE THEN EXISTS_TAC `{vec 0:real^1}` THEN
          REWRITE_TAC[NEGLIGIBLE_SING] THEN
          X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
          MATCH_MP_TAC INTEGRAL_CMUL THEN
          ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]]];
      ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `negligible({x:real^1 | c <= drop x} DIFF {x | c < drop x} UNION
                 {x | c < drop x} DIFF {x | c <= drop x})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{lift c}` THEN
      REWRITE_TAC[NEGLIGIBLE_SING; SUBSET; IN_UNION; IN_DIFF; IN_ELIM_THM;
                  IN_SING] THEN
      GEN_TAC THEN REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_SPIKE_SET]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `integral {x:real^1 | c <= drop x}
        (\x. (h:real^1->complex) x / Cx(sqrt(drop x - c)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_SPIKE_SET THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC AB_EVEN_HALF THEN ASM_REWRITE_TAC[DROP_NEG] THEN
    REWRITE_TAC[REAL_POW_NEG; ARITH]) in
  let AB_BUMP1 = prove
   (`!A. &0 < A
         ==> ?bmp:real^1->real.
               smooth_on (:real^1) (\a. lift(bmp a)) /\
               (lift o bmp) continuous_on (:real^1) /\
               (!a. norm a <= A ==> bmp a = &1) /\
               (!a. &2 * A <= norm a ==> bmp a = &0)`,
    GEN_TAC THEN DISCH_TAC THEN
    X_CHOOSE_THEN `g0:real^1->complex` STRIP_ASSUME_TAC
     (INST_TYPE [`:1`,`:N`]
        EXISTS_HAS_COMPACT_SUPPORT_RE_NONNEG_APPLY_EQ_ONE_OF_NORM_LE_ONE) THEN
    EXISTS_TAC `\a:real^1. Re(g0(inv A % a))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `smooth_on (:real^1) (\a:real^1. lift(Re(g0(inv A % a))))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\a:real^1. (g0:real^1->complex)(inv A % a)`;
                     `\w:complex. lift(Re w)`]
             SMOOTH_ON_LINEAR_COMPOSE_LEFT_UNIV) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`g0:real^1->complex`; `\a:real^1. inv A % a`;
                       `vec 0:real^1`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
        ASM_REWRITE_TAC[VECTOR_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[linear] THEN CONJ_TAC THEN VECTOR_ARITH_TAC;
        REWRITE_TAC[linear; RE_ADD; RE_CMUL; LIFT_ADD; LIFT_CMUL]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list` o REWRITE_RULE[smooth_on]) THEN
      REWRITE_TAC[ALL; higher_partial; o_DEF] THEN SIMP_TAC[];
      X_GEN_TAC `a:real^1` THEN DISCH_TAC THEN
      SUBGOAL_THEN `norm(inv A % a:real^1) <= &1`
       (fun th -> ASM_SIMP_TAC[th; RE_CX]) THEN
      REWRITE_TAC[NORM_MUL; REAL_ABS_INV] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < (A:real) ==> abs A = A`] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID];
      X_GEN_TAC `a:real^1` THEN DISCH_TAC THEN
      SUBGOAL_THEN `&2 <= norm(inv A % a:real^1)`
       (fun th -> ASM_SIMP_TAC[th; RE_CX]) THEN
      REWRITE_TAC[NORM_MUL; REAL_ABS_INV] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < (A:real) ==> abs A = A`] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ]]) in
  let AB_SLICE_F = prove
   (`!(H:real^(1,N)finite_sum->real^E) (bmp:real^1->real) A B.
        smooth_on (:real^(1,N)finite_sum) H /\
        (!z. ~(H z = vec 0) ==> norm z <= B) /\
        smooth_on (:real^1) (\a. lift(bmp a)) /\
        (!a. &2 * A <= norm a ==> bmp a = &0)
        ==> smooth_on (:real^(1,(1,N)finite_sum)finite_sum)
             (\z. bmp(fstcart z) %
                  H(pastecart (fstcart z + fstcart(sndcart z))
                              (sndcart(sndcart z)))) /\
            compact(closure{z:real^(1,(1,N)finite_sum)finite_sum |
               ~(bmp(fstcart z) %
                 H(pastecart (fstcart z + fstcart(sndcart z))
                             (sndcart(sndcart z))) = vec 0)})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\z:real^(1,(1,N)finite_sum)finite_sum. lift(bmp(fstcart z))`;
        `\z:real^(1,(1,N)finite_sum)finite_sum.
           (H:real^(1,N)finite_sum->real^E)
             (pastecart (fstcart z + fstcart(sndcart z)) (sndcart(sndcart z)))`]
       SMOOTH_ON_DROP_MUL_UNIV) THEN
      REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`\a:real^1. lift(bmp a)`;
                       `fstcart:real^(1,(1,N)finite_sum)finite_sum->real^1`;
                       `vec 0:real^1`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
        ASM_REWRITE_TAC[VECTOR_ADD_LID; LINEAR_FSTCART];
        MP_TAC(ISPECL
         [`H:real^(1,N)finite_sum->real^E`;
          `\z:real^(1,(1,N)finite_sum)finite_sum.
             pastecart (fstcart z + fstcart(sndcart z)) (sndcart(sndcart z))`;
          `vec 0:real^(1,N)finite_sum`] SMOOTH_ON_COMPOSE_AFFINE_UNIV) THEN
        ASM_REWRITE_TAC[VECTOR_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[linear; FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL;
                    SNDCART_CMUL; PASTECART_ADD; GSYM PASTECART_CMUL;
                    PASTECART_INJ] THEN
        CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN
          VECTOR_ARITH_TAC];
      REWRITE_TAC[COMPACT_CLOSURE; BOUNDED_POS] THEN
      EXISTS_TAC `&4 * abs (A:real) + &2 * abs B + &1` THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `z:real^(1,(1,N)finite_sum)finite_sum` THEN
      REWRITE_TAC[IN_ELIM_THM; VECTOR_MUL_EQ_0; DE_MORGAN_THM] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `norm(fstcart(z:real^(1,(1,N)finite_sum)finite_sum)) < &2 *
        A`
      ASSUME_TAC THENL [ASM_MESON_TAC[REAL_NOT_LT]; ALL_TAC] THEN
      SUBGOAL_THEN
       `norm(pastecart (fstcart z + fstcart(sndcart z))
          (sndcart(sndcart(z:real^(1,(1,N)finite_sum)finite_sum)))) <= B`
      MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPEC `pastecart (fstcart z + fstcart(sndcart z))
          (sndcart(sndcart(z:real^(1,(1,N)finite_sum)finite_sum)))`
          NORM_FSTCART) THEN
      MP_TAC(ISPEC `pastecart (fstcart z + fstcart(sndcart z))
          (sndcart(sndcart(z:real^(1,(1,N)finite_sum)finite_sum)))`
          NORM_SNDCART) THEN
      MP_TAC(ISPECL [`fstcart(z:real^(1,(1,N)finite_sum)finite_sum)`;
                     `sndcart(z:real^(1,(1,N)finite_sum)finite_sum)`]
             NORM_PASTECART_LE) THEN
      MP_TAC(ISPECL [`fstcart(sndcart(z:real^(1,(1,N)finite_sum)finite_sum))`;
                     `sndcart(sndcart(z:real^(1,(1,N)finite_sum)finite_sum))`]
             NORM_PASTECART_LE) THEN
      MP_TAC(NORM_ARITH
       `norm(fstcart(sndcart(z:real^(1,(1,N)finite_sum)finite_sum))) <=
        norm(fstcart z + fstcart(sndcart z)) + norm(fstcart z)`) THEN
      REWRITE_TAC[PASTECART_FST_SND; FSTCART_PASTECART; SNDCART_PASTECART] THEN
      ASM_REAL_ARITH_TAC]) in
  let AB_SLICE_SMOOTH_LOCAL = prove
   (`!(H:real^(1,N)finite_sum->real^E) M.
        smooth_on (:real^(1,N)finite_sum) H /\
        compact(closure{z | ~(H z = vec 0)})
        ==> smooth_on {q:real^(1,N)finite_sum | --M < drop(fstcart q)}
             (\q. integral (:real^1)
                    (\u. H(pastecart (lift(drop(fstcart q) + drop u pow 2))
                                     (sndcart q))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS] THEN
    DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!z. ~((H:real^(1,N)finite_sum->real^E) z = vec 0)
                      ==> norm z <= B` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(SPEC `abs (M:real) + B + &1` AB_BUMP1) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `bmp:real^1->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "one") (LABEL_TAC "zero"))))) THEN
    MP_TAC(ISPECL [`H:real^(1,N)finite_sum->real^E`; `bmp:real^1->real`;
                   `abs (M:real) + B + &1`; `B:real`] AB_SLICE_F) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\u:real^1. lift(drop u pow 2)) continuous_on (:real^1)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
      REWRITE_TAC[LIFT_DROP; CONTINUOUS_ON_ID];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\u:real^1. (bmp:real^1->real)(lift(drop u pow 2))`;
      `\u:real^1. lift(drop u pow 2)`;
      `\z:real^(1,(1,N)finite_sum)finite_sum. bmp(fstcart z) %
         (H:real^(1,N)finite_sum->real^E)
           (pastecart (fstcart z + fstcart(sndcart z)) (sndcart(sndcart z)))`]
     CONT_DIFF_INTEGRAL_SMUL_COMP_LEBESGUE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `lift o (\u:real^1. (bmp:real^1->real)(lift(drop u pow 2)))
         =
                      (lift o bmp) o (\u:real^1. lift(drop u pow 2))`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
        ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
        ALL_TAC] THEN
      REWRITE_TAC[COMPACT_CLOSURE; BOUNDED_POS; IN_ELIM_THM] THEN
      EXISTS_TAC `&2 * (abs (M:real) + B + &1) + &1` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `x:real^1` THEN REWRITE_TAC[NORM_1] THEN
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[REAL_NOT_LE] THEN
      DISCH_TAC THEN USE_THEN "zero" MATCH_MP_TAC THEN
      REWRITE_TAC[NORM_LIFT; REAL_ABS_POW] THEN
      SUBGOAL_THEN `&0 <= (abs(drop(x:real^1)) - &1) * abs(drop x)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN DISCH_TAC THEN
    MATCH_MP_TAC SMOOTH_ON_TRANSFORM THEN
    FIRST_X_ASSUM(fun th -> EXISTS_TAC (rand(concl th)) THEN ASSUME_TAC th) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`fstcart:real^(1,N)finite_sum->real^1`;
                     `{x:real^1 | --M < drop x}`]
             CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART];
        REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]];
      X_GEN_TAC `q:real^(1,N)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `u:real^1` THEN REWRITE_TAC[LIFT_ADD; LIFT_DROP] THEN
      SUBGOAL_THEN `fstcart q + lift(drop u pow 2) =
                    lift(drop u pow 2) + fstcart(q:real^(1,N)finite_sum)`
      SUBST1_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
      ASM_CASES_TAC
       `(H:real^(1,N)finite_sum->real^E)
          (pastecart (lift(drop u pow 2) + fstcart q) (sndcart q)) = vec 0` THEN
      ASM_REWRITE_TAC[VECTOR_MUL_RZERO] THEN
      SUBGOAL_THEN `(bmp:real^1->real)(lift(drop u pow 2)) = &1`
       (fun th -> REWRITE_TAC[th; VECTOR_MUL_LID]) THEN
      USE_THEN "one" MATCH_MP_TAC THEN
      SUBGOAL_THEN
       `norm(pastecart (lift(drop u pow 2) + fstcart q)
                       (sndcart(q:real^(1,N)finite_sum))) <= B`
      MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPEC `pastecart (lift(drop u pow 2) + fstcart q)
                      (sndcart(q:real^(1,N)finite_sum))` NORM_FSTCART) THEN
      REWRITE_TAC[FSTCART_PASTECART; NORM_1; DROP_ADD; LIFT_DROP; NORM_LIFT]
        THEN
      MP_TAC(SPEC `drop(u:real^1)` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[SMOOTH_ON_SUBSET; SUBSET_UNIV]]) in
  let AB_SLICE_SMOOTH = prove
   (`!H:real^(1,N)finite_sum->real^E.
        smooth_on (:real^(1,N)finite_sum) H /\
        compact(closure{z | ~(H z = vec 0)})
        ==> smooth_on (:real^(1,N)finite_sum)
             (\q. integral (:real^1)
                    (\u. H(pastecart (lift(drop(fstcart q) + drop u pow 2))
                                     (sndcart q))))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_LOCAL THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
    X_GEN_TAC `q0:real^(1,N)finite_sum` THEN
    EXISTS_TAC `{q:real^(1,N)finite_sum |
                   --(abs(drop(fstcart(q0:real^(1,N)finite_sum))) + &1) <
                   drop(fstcart q)}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`fstcart:real^(1,N)finite_sum->real^1`;
                     `{x:real^1 | --(abs(drop(fstcart(q0:real^(1,N)finite_sum)))
                       +
                                     &1) < drop x}`]
             CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART];
        REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]];
      REAL_ARITH_TAC;
      ASM_SIMP_TAC[AB_SLICE_SMOOTH_LOCAL]]) in
  let AB_HP1_VD = prove
   (`!f:real^1->real^E x.
        f differentiable (at x)
        ==> (f has_vector_derivative higher_partial [1] f x) (at x)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[FRECHET_DERIVATIVE_WORKS; higher_partial; has_vector_derivative]
      THEN
    ABBREV_TAC `D = frechet_derivative (f:real^1->real^E) (at x)` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(\u:real^1. drop u % (D:real^1->real^E)(basis 1)) = D`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:real^1` THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[has_derivative]) THEN
    DISCH_THEN(MP_TAC o SPECL [`drop(u:real^1)`; `basis 1:real^1`] o
               MATCH_MP LINEAR_CMUL) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_1; FORALL_1; VECTOR_MUL_COMPONENT; drop] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_1; LE_REFL; REAL_MUL_RID]) in
  let AB_SMOOTH1_VD = prove
   (`!f:real^1->real^E.
        smooth_on (:real^1) f
        ==> (!x. (f has_vector_derivative higher_partial [1] f x) (at x)) /\
            (!x. vector_derivative f (at x) = higher_partial [1] f x) /\
            (higher_partial [1] f) continuous_on (:real^1)`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x. ((f:real^1->real^E) has_vector_derivative
                       higher_partial [1] f x) (at x)` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC AB_HP1_VD THEN
      MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^1)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `[1]:num list` o REWRITE_RULE[smooth_on]) THEN
      REWRITE_TAC[ALL; DIMINDEX_1; LE_REFL] THEN SIMP_TAC[]]) in
  let AB_VD_LMUL = prove
   (`!f:real^1->complex f' a x.
        (f has_vector_derivative f') (at x)
        ==> ((\x. a * f x) has_vector_derivative (a * f')) (at x)`,
    (* Multivariate/canal.ml *)
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL]) in
  let AB_KSUPP = prove
   (`!f:real^M->complex.
        (?k. compact k /\ !x. ~(x IN k) ==> f x = Cx(&0))
        ==> compact(closure{x | ~(f x = vec 0)}) /\
            ?B. !x. B <= norm x ==> f x = vec 0`,
    GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `k:real^M->bool` STRIP_ASSUME_TAC)
      THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN CONJ_TAC THENL
     [REWRITE_TAC[COMPACT_CLOSURE] THEN MATCH_MP_TAC BOUNDED_SUBSET THEN
      EXISTS_TAC `k:real^M->bool` THEN ASM_SIMP_TAC[COMPACT_IMP_BOUNDED] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; COMPLEX_VEC_0] THEN ASM_MESON_TAC[];
      EXISTS_TAC `(b:real) + &1` THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
      ASM_MESON_TAC[REAL_ARITH `(b:real) + &1 <= n ==> ~(n <= b)`]]) in
  let AB_SMOOTH1_INT = prove
   (`!f:real^1->complex.
        smooth_on (:real^1) f /\
        (?k. compact k /\ !x. ~(x IN k) ==> f x = Cx(&0))
        ==> ?R. (!x. R <= drop x ==> f x = vec 0) /\
                (!x. R <= drop x ==> higher_partial [1] f x = vec 0) /\
                !c. (\u. higher_partial [1] f (lift(c + drop u pow 2)))
                    absolutely_integrable_on (:real^1)`,
    GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> MP_TAC(CONJUNCT2(MATCH_MP AB_KSUPP th)))) THEN
    DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
    MP_TAC(ISPEC `f:real^1->complex` AB_SMOOTH1_VD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x:real^1. abs B <= drop x ==> (f:real^1->complex) x = vec 0`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[NORM_1] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:real^1->complex`; `higher_partial [1]
      (f:real^1->complex)`;
                   `abs (B:real)`] AB_DERIV_VANISH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `abs (B:real) + &1` THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[REAL_ARITH `abs(B:real) + &1 <= x ==> abs B <= x`];
      ASM_MESON_TAC[REAL_ARITH `abs(B:real) + &1 <= x ==> abs B < x`];
      GEN_TAC THEN
      MP_TAC(ISPECL [`higher_partial [1] (f:real^1->complex)`; `c:real`;
                     `abs (B:real) + &1`] AB_SQ_EVEN_AI) THEN
      ANTS_TAC THENL
       [ASM_MESON_TAC[REAL_ARITH `abs(B:real) + &1 <= x ==> abs B < x`];
         SIMP_TAC[]]]) in
  let AB_T_LINEAR = prove
   (`!f g:real^1->complex a b xi.
        smooth_on (:real^1) f /\
        (?k. compact k /\ !x. ~(x IN k) ==> f x = Cx(&0)) /\
        smooth_on (:real^1) g /\
        (?k. compact k /\ !x. ~(x IN k) ==> g x = Cx(&0))
        ==> --(inv pi) % integral (:real^1)
              (\u. vector_derivative (\t. a * f t + b * g t)
                     (at (lift(drop xi + drop u pow 2)))) =
            a * (--(inv pi) % integral (:real^1)
                   (\u. vector_derivative f (at (lift(drop xi + drop u pow
                     2))))) +
            b * (--(inv pi) % integral (:real^1)
                   (\u. vector_derivative g (at (lift(drop xi + drop u pow
                     2)))))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    MP_TAC(ISPEC `f:real^1->complex` AB_SMOOTH1_VD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `g:real^1->complex` AB_SMOOTH1_VD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `f:real^1->complex` AB_SMOOTH1_INT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Rf:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `g:real^1->complex` AB_SMOOTH1_INT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Rg:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!x. vector_derivative (\t. a * (f:real^1->complex) t +
                                 b * (g:real^1->complex) t) (at x) =
          a * higher_partial [1] f x + b * higher_partial [1] g x`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
      MP_TAC(ISPECL [`\x:real^1. a * (f:real^1->complex) x`;
                     `a * higher_partial [1] (f:real^1->complex) x`;
                     `\x:real^1. b * (g:real^1->complex) x`;
                     `b * higher_partial [1] (g:real^1->complex) x`;
                     `at (x:real^1)`] HAS_VECTOR_DERIVATIVE_ADD) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THEN MATCH_MP_TAC AB_VD_LMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\u. higher_partial [1] (f:real^1->complex) (lift(drop xi + drop u pow
       2)))
      integrable_on (:real^1) /\
      (\u. higher_partial [1] (g:real^1->complex) (lift(drop xi + drop u pow
        2)))
      integrable_on (:real^1)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRABLE_COMPLEX_LMUL; INTEGRAL_COMPLEX_LMUL]
      THEN
    REWRITE_TAC[COMPLEX_CMUL] THEN CONV_TAC COMPLEX_RING) in
  let AB_T_SLICE = prove
   (`!G:real^(1,N)finite_sum->real^E p x.
        smooth_on (:real^(1,N)finite_sum) G
        ==> ((\t. G(pastecart t p)) has_vector_derivative
             higher_partial [1] G (pastecart x p)) (at x) /\
            vector_derivative (\t. G(pastecart t p)) (at x) =
            higher_partial [1] G (pastecart x p)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `((\t. (G:real^(1,N)finite_sum->real^E)(pastecart t p))
                   has_vector_derivative
                   higher_partial [1] G (pastecart x p)) (at x)` ASSUME_TAC
                     THENL
     [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_PASTECART_HIGHER_PARTIAL_1 THEN
      MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:real^(1,N)finite_sum)` THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
      ASM_REWRITE_TAC[]]) in
  let AB_T_VANISH = prove
   (`!G:real^(1,N)finite_sum->complex R p xi.
        smooth_on (:real^(1,N)finite_sum) G /\
        (!p xi. R <= drop xi ==> G(pastecart xi p) = Cx(&0)) /\
        R <= drop xi
        ==> integral (:real^1)
              (\u. higher_partial [1] G
                     (pastecart (lift(drop xi + drop u pow 2)) p)) = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\t:real^1. (G:real^(1,N)finite_sum->complex)(pastecart t p)`;
      `\x:real^1. higher_partial [1] (G:real^(1,N)finite_sum->complex)
                    (pastecart x p)`; `R:real`] AB_DERIV_VANISH) THEN
    ASM_SIMP_TAC[AB_T_SLICE; COMPLEX_VEC_0] THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `integral (:real^1) (\u:real^1. Cx(&0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_SPIKE THEN EXISTS_TAC `{vec 0:real^1}` THEN
      REWRITE_TAC[NEGLIGIBLE_SING; IN_DIFF; IN_UNIV; IN_SING] THEN
      X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
      SUBGOAL_THEN `&0 < drop(u:real^1) pow 2` MP_TAC THENL
       [REWRITE_TAC[REAL_LT_POW_2] THEN UNDISCH_TAC `~(u:real^1 = vec 0)` THEN
        REWRITE_TAC[GSYM DROP_EQ; DROP_VEC];
        ASM_REAL_ARITH_TAC];
      REWRITE_TAC[GSYM COMPLEX_VEC_0; INTEGRAL_0]]) in
  let AB_T_IDENT = prove
   (`!G:real^(1,N)finite_sum->complex eta0 p.
        smooth_on (:real^(1,N)finite_sum) G /\
        (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
        ==> (\xi. (--(inv pi) % integral (:real^1)
                     (\u. higher_partial [1] G
                            (pastecart (lift(drop xi + drop u pow 2)) p))) /
                  Cx(sqrt(drop xi - drop eta0)))
            absolutely_integrable_on {xi | drop eta0 < drop xi} /\
            integral {xi | drop eta0 < drop xi}
             (\xi. (--(inv pi) % integral (:real^1)
                     (\u. higher_partial [1] G
                            (pastecart (lift(drop xi + drop u pow 2)) p))) /
                  Cx(sqrt(drop xi - drop eta0))) = G(pastecart eta0 p)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> MP_TAC(MATCH_MP AB_KSUPP
      th))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `B:real`)) THEN
    SUBGOAL_THEN `!p xi. abs B <= drop xi
                         ==> (G:real^(1,N)finite_sum->complex)(pastecart xi p) =
                             Cx(&0)` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPEC `pastecart (xi:real^1) (p:real^N)` NORM_FSTCART) THEN
      REWRITE_TAC[FSTCART_PASTECART; NORM_1] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `smooth_on (:real^(1,N)finite_sum)
        (higher_partial [1] (G:real^(1,N)finite_sum->complex)) /\
      compact(closure{z | ~(higher_partial [1] (G:real^(1,N)finite_sum->complex)
        z =
                            vec 0)})` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[COMPACT_SUPPORT_HIGHER_PARTIAL] THEN
      MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
      ASM_REWRITE_TAC[ALL; DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPEC `higher_partial [1] (G:real^(1,N)finite_sum->complex)`
           AB_SLICE_SMOOTH) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `[]:num list` o REWRITE_RULE[smooth_on]) THEN
    REWRITE_TAC[ALL; CONJUNCT1 higher_partial] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(\xi:real^1. --(inv pi) % integral (:real^1)
         (\u. higher_partial [1] (G:real^(1,N)finite_sum->complex)
                (pastecart (lift(drop xi + drop u pow 2)) p)))
      continuous_on (:real^1)` ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
      MP_TAC(ISPECL
       [`\xi:real^1. pastecart xi (p:real^N)`;
        `\q:real^(1,N)finite_sum. integral (:real^1)
           (\u. higher_partial [1] (G:real^(1,N)finite_sum->complex)
                  (pastecart (lift(drop(fstcart q) + drop u pow 2)) (sndcart
                    q)))`;
        `(:real^1)`] CONTINUOUS_ON_COMPOSE) THEN
      REWRITE_TAC[o_DEF; FSTCART_PASTECART; SNDCART_PASTECART] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
        REWRITE_TAC[CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST];
        ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. abs B <= drop t
          ==> --(inv pi) % integral (:real^1)
                (\u. higher_partial [1] (G:real^(1,N)finite_sum->complex)
                       (pastecart (lift(drop t + drop u pow 2)) p)) = Cx(&0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`G:real^(1,N)finite_sum->complex`; `abs (B:real)`;
        `p:real^N`;
                     `t:real^1`] AB_T_VANISH) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VECTOR_MUL_RZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\xi:real^1. --(inv pi) % integral (:real^1)
         (\u. higher_partial [1] (G:real^(1,N)finite_sum->complex)
                (pastecart (lift(drop xi + drop u pow 2)) p))`;
      `drop(eta0:real^1)`; `abs (B:real)`] AB_SINGULAR) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
    MP_TAC(ISPECL
     [`\t:real^1. (G:real^(1,N)finite_sum->complex)(pastecart t p)`;
      `\x:real^1. higher_partial [1] (G:real^(1,N)finite_sum->complex)
                    (pastecart x p)`;
      `drop(eta0:real^1)`; `abs (B:real)`] AB_ABEL_ABEL) THEN
    REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[AB_T_SLICE];
        MP_TAC(ISPECL [`\x:real^1. pastecart x (p:real^N)`;
                       `higher_partial [1] (G:real^(1,N)finite_sum->complex)`;
                       `(:real^1)`] CONTINUOUS_ON_COMPOSE) THEN
        REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
          REWRITE_TAC[CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST];
          MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
          EXISTS_TAC `(:real^(1,N)finite_sum)` THEN REWRITE_TAC[SUBSET_UNIV]
            THEN
          UNDISCH_TAC `smooth_on (:real^(1,N)finite_sum)
                        (higher_partial [1] (G:real^(1,N)finite_sum->complex))`
                          THEN
          DISCH_THEN(MP_TAC o SPEC `[]:num list` o REWRITE_RULE[smooth_on]) THEN
          REWRITE_TAC[ALL; CONJUNCT1 higher_partial] THEN SIMP_TAC[]];
        ASM_SIMP_TAC[COMPLEX_VEC_0]];
      SIMP_TAC[]]) in
   prove
   (`?abi:(real^1->complex)->real^1->complex.
       (!f g. smooth_on (:real^1) f /\
              (?k. compact k /\ !x. ~(x IN k) ==> f x = Cx(&0)) /\
              smooth_on (:real^1) g /\
              (?k. compact k /\ !x. ~(x IN k) ==> g x = Cx(&0))
              ==> !a b. abi (\xi. a * f xi + b * g xi) =
                        (\xi. a * abi f xi + b * abi g xi)) /\
       (!G:real^(1,N)finite_sum->complex.
          smooth_on (:real^(1,N)finite_sum) G /\
          (?k. compact k /\ !z. ~(z IN k) ==> G z = Cx(&0))
          ==> smooth_on (:real^(1,N)finite_sum)
                (\q. abi (\xi. G(pastecart xi (sndcart q))) (fstcart q)) /\
              (!R. (!p xi. R <= drop xi ==> G(pastecart xi p) = Cx(&0))
                   ==> !p xi. R <= drop xi
                              ==> abi (\xi'. G(pastecart xi' p)) xi = Cx(&0)) /\
              (!eta0 p.
                 (\xi. abi (\xi'. G(pastecart xi' p)) xi /
                       Cx(sqrt(drop xi - drop eta0)))
                 absolutely_integrable_on {xi | drop eta0 < drop xi} /\
                 integral {xi | drop eta0 < drop xi}
                   (\xi. abi (\xi'. G(pastecart xi' p)) xi /
                         Cx(sqrt(drop xi - drop eta0))) =
                 G(pastecart eta0 p)))`,
    EXISTS_TAC `\f:real^1->complex. \xi:real^1.
                  --(inv pi) % integral (:real^1)
                    (\u. vector_derivative f (at (lift(drop xi + drop u pow
                      2))))` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `xi:real^1` THEN
      MP_TAC(ISPECL [`f:real^1->complex`; `g:real^1->complex`; `a:complex`;
                     `b:complex`; `xi:real^1`] AB_T_LINEAR) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!p x. vector_derivative
              (\xi. (G:real^(1,N)finite_sum->complex)(pastecart xi p)) (at x) =
            higher_partial [1] G (pastecart x p)`
     (fun th -> REWRITE_TAC[th]) THENL [ASM_SIMP_TAC[AB_T_SLICE]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_ON_CMUL_UNIV THEN MATCH_MP_TAC AB_SLICE_SMOOTH THEN
      REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
        ASM_REWRITE_TAC[ALL; DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN ARITH_TAC;
        MATCH_MP_TAC COMPACT_SUPPORT_HIGHER_PARTIAL THEN
          ASM_SMT_TAC[AB_KSUPP]];
      GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:real^(1,N)finite_sum->complex`; `R:real`; `p:real^N`;
                     `xi:real^1`] AB_T_VANISH) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VECTOR_MUL_RZERO];
      ASM_SIMP_TAC[AB_T_IDENT]]);;
