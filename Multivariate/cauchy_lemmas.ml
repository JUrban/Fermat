(* ========================================================================= *)
(* Lemmas on holomorphic functions on a ball: a derivative that vanishes off *)
(* the centre, and eigenfunctions of a rotation that the proofs of this      *)
(* repository use beside Multivariate/cauchy.ml.                             *)
(* ========================================================================= *)

needs "Multivariate/cauchy.ml";;

let HAS_COMPLEX_DERIVATIVE_ZERO_PUNCTURED_BALL_CONSTANT = prove
 (`!(L:complex->complex) L' t0 e.
        (!t. t IN ball(t0,e) ==> (L has_complex_derivative L' t) (at t)) /\
        (!t. t IN ball(t0,e) /\ ~(t = t0) ==> L' t = Cx(&0))
        ==> !t. t IN ball(t0,e) ==> L t = L t0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `&0 < (e:real)` THENL
   [ALL_TAC; ASM_SIMP_TAC[BALL_EMPTY; GSYM REAL_NOT_LT; NOT_IN_EMPTY]] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_ZERO_UNIQUE_STRONG_CONNECTED THEN
  EXISTS_TAC `{t0:complex}` THEN EXISTS_TAC `t0:complex` THEN
  ASM_REWRITE_TAC[CONNECTED_BALL; OPEN_BALL; COUNTABLE_SING;
                  CENTRE_IN_BALL] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
    REWRITE_TAC[holomorphic_on] THEN
    ASM_MESON_TAC[HAS_COMPLEX_DERIVATIVE_AT_WITHIN];
    X_GEN_TAC `x:complex` THEN REWRITE_TAC[IN_DIFF; IN_SING] THEN
    STRIP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
    SUBGOAL_THEN `((L:complex->complex) has_complex_derivative Cx(&0)) (at x)`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[has_complex_derivative; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]]);;

let HOLOMORPHIC_ROTATION_EIGENFUNCTION_EQ_0 = prove
 (`!f rho mu.
        f holomorphic_on ball(Cx(&0),&1) /\ norm rho <= &1 /\
        (!j. ~(rho pow j = mu)) /\
        (!w. w IN ball(Cx(&0),&1) ==> f(rho * w) = mu * f w)
        ==> !w. w IN ball(Cx(&0),&1) ==> f w = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:complex->complex)(Cx(&0)) = Cx(&0)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `!w. w IN ball(Cx(&0),&1) ==> (f:complex->complex)(rho * w) = mu * f w`
    THEN DISCH_THEN(MP_TAC o SPEC `Cx(&0)`) THEN
    REWRITE_TAC[CENTRE_IN_BALL; REAL_LT_01; COMPLEX_MUL_RZERO] THEN
    UNDISCH_TAC `!j. ~((rho:complex) pow j = mu)` THEN
    DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[complex_pow] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  X_GEN_TAC `t0:complex` THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `?c. !w. w IN ball(Cx(&0),&1) ==> (f:complex->complex) w = c` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `c:complex`) THEN
    MP_TAC(SPEC `Cx(&0)` (ASSUME
     `!w. w IN ball(Cx(&0),&1) ==> (f:complex->complex) w = c`)) THEN
    REWRITE_TAC[CENTRE_IN_BALL; REAL_LT_01] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `ball(Cx(&0),&1)`; `Cx(&0)`]
    HOLOMORPHIC_FACTOR_ZERO_NONCONSTANT) THEN
  ASM_REWRITE_TAC[OPEN_BALL; CONNECTED_BALL; CENTRE_IN_BALL; REAL_LT_01;
                  COMPLEX_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:complex->complex` (X_CHOOSE_THEN `r:real`
    (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!w. w IN ball(Cx(&0),r) /\ ~(w = Cx(&0))
        ==> rho pow n * (K:complex->complex)(rho * w) = mu * K w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `rho * w IN ball(Cx(&0),r)` ASSUME_TAC THENL
     [UNDISCH_TAC `w IN ball(Cx(&0),r)` THEN
      REWRITE_TAC[COMPLEX_IN_BALL_0; COMPLEX_NORM_MUL] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> b < r ==> a < (r:real)`) THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `w IN ball(Cx(&0),&1) /\ rho * w IN ball(Cx(&0),&1)`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `!w. w IN ball(Cx(&0),&1) ==> (f:complex->complex)(rho * w) = mu * f w`
    THEN DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[COMPLEX_POW_MUL] THEN
    SUBGOAL_THEN `~(w pow n = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; DE_MORGAN_THM]; ALL_TAC] THEN
    SPEC_TAC(`(w:complex) pow n`,`x:complex`) THEN
    SPEC_TAC(`(K:complex->complex) w`,`kw:complex`) THEN
    SPEC_TAC(`(K:complex->complex)(rho * w)`,`kr:complex`) THEN
    SPEC_TAC(`(rho:complex) pow n`,`y:complex`) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(K:complex->complex) continuous at (Cx(&0))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:complex->complex`; `ball(Cx(&0),r)`]
      CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
    ASM_SIMP_TAC[OPEN_BALL; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rho pow n * (K:complex->complex)(Cx(&0)) = mu * K(Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `at (Cx(&0))` LIM_UNIQUE) THEN
    EXISTS_TAC `\w. mu * (K:complex->complex) w` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_TRANSFORM_AT THEN
      EXISTS_TAC `\w. rho pow n * (K:complex->complex)(rho * w)` THEN
      EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `w:complex` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[COMPLEX_IN_BALL_0; DIST_NZ] THEN
        UNDISCH_TAC `dist(w,Cx(&0)) < r` THEN
        REWRITE_TAC[dist; COMPLEX_SUB_RZERO];
        SUBGOAL_THEN
         `rho pow n * (K:complex->complex)(Cx(&0)) =
          (\w. rho pow n * K(rho * w)) (Cx(&0))`
        SUBST1_TAC THENL
         [REWRITE_TAC[COMPLEX_MUL_RZERO]; ALL_TAC] THEN
        REWRITE_TAC[GSYM CONTINUOUS_AT] THEN
        MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN
        REWRITE_TAC[CONTINUOUS_CONST] THEN
        SUBGOAL_THEN
         `(\w. (K:complex->complex)(rho * w)) = K o (\w. rho * w)`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
        MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN
        REWRITE_TAC[CONTINUOUS_CONST; CONTINUOUS_AT_ID]];
      MATCH_MP_TAC LIM_COMPLEX_LMUL THEN
      ASM_REWRITE_TAC[GSYM CONTINUOUS_AT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((K:complex->complex)(Cx(&0)) = Cx(&0))` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  UNDISCH_TAC `!j. ~((rho:complex) pow j = mu)` THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  MAP_EVERY UNDISCH_TAC
   [`rho pow n * (K:complex->complex)(Cx(&0)) = mu * K(Cx(&0))`;
    `~((K:complex->complex)(Cx(&0)) = Cx(&0))`] THEN
  SPEC_TAC(`(K:complex->complex)(Cx(&0))`,`k0:complex`) THEN
  SPEC_TAC(`(rho:complex) pow n`,`y:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;
