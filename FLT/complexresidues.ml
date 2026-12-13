(* ========================================================================= *)
(* Residues, primitives and local trivializations in the complex plane:      *)
(* primitives on star-convex open sets, integrals over circles of functions  *)
(* with simple poles, integrals weighted by the orders of the zeros of an    *)
(* analytic function, the derivative of such an integral with respect to the *)
(* value, trivializations of w |-> b + w pow e off a ray, and the bound      *)
(* norm(coeff n f) <= c * d pow n for a power series f algebraic over the    *)
(* polynomials. There are seven main theorems, the seventh                   *)
(* COMPLEX_POWSER_ALGEBRAIC_COEFF_BOUND; the other 23 theorems are their     *)
(* helpers.                                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 30 theorems of this file are kept.  *)

needs "FLT/complexorders.ml";;
needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "Multivariate/complex_ring.ml";;

(* ========================================================================= *)
(* Integrals over circles: simple poles and residue sums.                    *)
(* ========================================================================= *)

let PATH_INTEGRAL_CIRCLEPATH_SIMPLE_POLES = prove
 (`!(h:complex->complex) (c:complex->complex) (s:complex->bool)
   (z0:complex) (r:real).
        &0 < r /\ FINITE s /\ s SUBSET ball(z0,r) /\
        h analytic_on (cball(z0,r) DIFF s) /\
        (!a. a IN s
             ==> ?(k:complex->complex).
                   k analytic_on {a} /\
                   eventually (\w. h w = c a / (w - a) + k w) (at a))
        ==> path_integral (circlepath(z0,r)) h =
            Cx(&2) * Cx pi * ii * vsum s c`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `k:complex->complex->complex` (LABEL_TAC "K"))))))) THEN
  (ABBREV_TAC
   `G = \w:complex.
          if w IN s
          then (k:complex->complex->complex) w w -
               vsum (s DELETE w) (\b. (c:complex->complex) b / (w - b))
          else (h:complex->complex) w - vsum s (\b. c b / (w - b))` THEN
  SUBGOAL_THEN
   `!w:complex. ~(w IN s)
        ==> (G:complex->complex) w =
            (h:complex->complex) w -
            vsum s (\b. (c:complex->complex) b / (w - b))`
  ASSUME_TAC THENL [EXPAND_TAC "G" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:complex. w IN s
        ==> (G:complex->complex) w =
            (k:complex->complex->complex) w w -
            vsum (s DELETE w) (\b. (c:complex->complex) b / (w - b))`
  ASSUME_TAC THENL [EXPAND_TAC "G" THEN SIMP_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x:complex. x IN cball(z0,r)
        ==> (G:complex->complex) continuous at x /\
            (~(x IN s) ==> G complex_differentiable at x)`
  (LABEL_TAC "C")) THENL
   [(X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(x:complex) IN s` THEN ASM_REWRITE_TAC[]) THENL
     [(USE_THEN "K" (MP_TAC o C MP (ASSUME `(x:complex) IN s`) o
                         SPEC `x:complex`) THEN
      REWRITE_TAC[ANALYTIC_AT; EVENTUALLY_AT] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (X_CHOOSE_THEN `t:complex->bool` STRIP_ASSUME_TAC)
        (X_CHOOSE_THEN `d1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E"))))
          THEN
      SUBGOAL_THEN `open(t DIFF (s DELETE (x:complex))) /\ x IN t DIFF (s DELETE
        x)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[OPEN_DIFF; FINITE_IMP_CLOSED; FINITE_DELETE; IN_DIFF;
                     IN_DELETE];
        ALL_TAC] THEN
      MP_TAC(ISPEC `t DIFF (s DELETE (x:complex))` OPEN_CONTAINS_BALL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:complex`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d2:real`
        STRIP_ASSUME_TAC)) THEN
      (MATCH_MP_TAC CONTINUOUS_TRANSFORM_AT THEN
      MAP_EVERY EXISTS_TAC
       [`\w:complex. (k:complex->complex->complex) x w -
                     vsum (s DELETE x) (\b. (c:complex->complex) b / (w - b))`;
        `min d1 d2:real`] THEN
      ASM_REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC) THENL
       [(X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
        ASM_CASES_TAC `w:complex = x` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `~((w:complex) IN s)` ASSUME_TAC THENL
         [UNDISCH_TAC `ball(x:complex,d2) SUBSET t DIFF (s DELETE x)` THEN
          REWRITE_TAC[SUBSET; IN_BALL; IN_DIFF; IN_DELETE] THEN
          DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN
          ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[DIST_POS_LT; VSUM_DELETE] THEN
        MATCH_ACCEPT_TAC(COMPLEX_RING `!k v q:complex. k - (v - q) = (q + k) -
          v`));
        (MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `t DIFF (s DELETE (x:complex))` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `t:complex->bool`
           THEN
          ASM_REWRITE_TAC[SUBSET_DIFF; ETA_AX];
          ALL_TAC] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN ASM_REWRITE_TAC[FINITE_DELETE]
          THEN
        X_GEN_TAC `b:complex` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
        BETA_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
        SIMP_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID]
          THEN
        REWRITE_TAC[IN_DIFF; IN_DELETE; COMPLEX_SUB_0] THEN
        UNDISCH_TAC `(b:complex) IN s` THEN UNDISCH_TAC `~(b:complex = x)` THEN
        MESON_TAC[])];
      (FIRST_ASSUM(MP_TAC o SPEC `x:complex` o
                         GEN_REWRITE_RULE I [analytic_on]) THEN
      ASM_REWRITE_TAC[IN_DIFF] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN
      REWRITE_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `ball(x:complex,e) DIFF s` THEN
      ASM_SIMP_TAC[OPEN_DIFF; OPEN_BALL; FINITE_IMP_CLOSED; IN_DIFF;
                   CENTRE_IN_BALL] THEN
      MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
      EXISTS_TAC `\w:complex. (h:complex->complex) w -
                              vsum s (\b. (c:complex->complex) b / (w - b))`
                                THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[IN_DIFF]; ALL_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
        EXISTS_TAC `ball(x:complex,e)` THEN ASM_REWRITE_TAC[SUBSET_DIFF;
          ETA_AX];
        ALL_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `b:complex` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      SIMP_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID] THEN
      REWRITE_TAC[IN_DIFF; COMPLEX_SUB_0] THEN
      UNDISCH_TAC `(b:complex) IN s` THEN MESON_TAC[])];
    ALL_TAC] THEN
  (SUBGOAL_THEN
   `((G:complex->complex) has_path_integral Cx(&0)) (circlepath(z0,r))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CAUCHY_THEOREM_DISC THEN
    MAP_EVERY EXISTS_TAC [`s:complex->bool`; `z0:complex`; `r:real`] THEN
    ASM_SIMP_TAC[VALID_PATH_CIRCLEPATH; PATHSTART_CIRCLEPATH;
                 PATHFINISH_CIRCLEPATH; PATH_IMAGE_CIRCLEPATH;
                 REAL_LT_IMP_LE; SPHERE_SUBSET_CBALL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
      USE_THEN "C" (MP_TAC o SPEC `y:complex`) THEN
      REWRITE_TAC[ASSUME `(y:complex) IN cball(z0,r)`] THEN SIMP_TAC[];
      REWRITE_TAC[IN_DIFF] THEN X_GEN_TAC `y:complex` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(y:complex) IN cball(z0,r)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`z0:complex`; `r:real`] BALL_SUBSET_CBALL) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "C" (MP_TAC o SPEC `y:complex`) THEN
      REWRITE_TAC[ASSUME `(y:complex) IN cball(z0,r)`;
                  ASSUME `~((y:complex) IN s)`] THEN SIMP_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!b:complex. b IN s
        ==> ((\w. (c:complex->complex) b / (w - b)) has_path_integral
             (c b * Cx(&2) * Cx pi * ii)) (circlepath(z0,r))`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:complex) IN ball(z0,r)` ASSUME_TAC THENL
     [UNDISCH_TAC `s SUBSET ball(z0:complex,r)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`circlepath(z0,r)`; `b:complex`; `1`]
      HAS_RESIDUE_INTEGRAL) THEN
    ASM_SIMP_TAC[VALID_PATH_CIRCLEPATH; PATHSTART_CIRCLEPATH;
                 PATHFINISH_CIRCLEPATH; PATH_IMAGE_CIRCLEPATH;
                 REAL_LT_IMP_LE] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(b:complex) IN ball(z0,r)` THEN
      REWRITE_TAC[IN_BALL; IN_SPHERE] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `winding_number(circlepath(z0,r),b) = Cx(&1)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC WINDING_NUMBER_CIRCLEPATH THEN
      ONCE_REWRITE_TAC[NORM_SUB] THEN
      ASM_REWRITE_TAC[GSYM dist; GSYM IN_BALL];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(c:complex->complex) b` o
               MATCH_MP HAS_PATH_INTEGRAL_COMPLEX_LMUL) THEN
    REWRITE_TAC[COMPLEX_POW_1; COMPLEX_MUL_RID; GSYM complex_div];
    ALL_TAC]) THEN
  (MATCH_MP_TAC PATH_INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_EQ THEN
  EXISTS_TAC `\w. (G:complex->complex) w +
                  vsum s (\b. (c:complex->complex) b / (w - b))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[PATH_IMAGE_CIRCLEPATH; REAL_LT_IMP_LE] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((w:complex) IN s)` ASSUME_TAC THENL
     [UNDISCH_TAC `(w:complex) IN sphere(z0,r)` THEN
      UNDISCH_TAC `s SUBSET ball(z0:complex,r)` THEN
      REWRITE_TAC[SUBSET; IN_BALL; IN_SPHERE] THEN
      MESON_TAC[REAL_LT_REFL];
      ASM_SIMP_TAC[] THEN
      MATCH_ACCEPT_TAC(COMPLEX_RING `!h v:complex. (h - v) + v = h`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii * vsum s (c:complex->complex) =
    Cx(&0) + vsum s (\b. c b * Cx(&2) * Cx pi * ii)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; ETA_AX] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HAS_PATH_INTEGRAL_VSUM THEN ASM_REWRITE_TAC[]));;

let PATH_INTEGRAL_CIRCLEPATH_DIV_SUB_SIMPLE_ZEROS = prove
 (`!(f:complex->complex) (p:complex->complex) (c:complex) (t:complex)
   (r:real) (s:complex->bool).
        &0 < r /\ f analytic_on cball(c,r) /\ p analytic_on cball(c,r) /\
        (!w. w IN sphere(c,r) ==> ~(f w = t)) /\
        FINITE s /\ (!a. a IN s <=> a IN ball(c,r) /\ f a = t) /\
        (!a. a IN s ==> ~(complex_derivative f a = Cx(&0)))
        ==> path_integral (circlepath(c,r)) (\w. p w / (f w - t)) =
            Cx(&2) * Cx pi * ii *
            vsum s (\a. p a / complex_derivative f a)`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "L") ASSUME_TAC))))))) THEN
  (SUBGOAL_THEN
   `!a:complex. a IN s ==> a IN ball(c,r) /\ (f:complex->complex) a = t`
  (LABEL_TAC "S") THENL
   [USE_THEN "L" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:complex. w IN cball(c,r) /\ ~(w IN s)
                ==> ~((f:complex->complex) w = t)`
  ASSUME_TAC THENL
   [USE_THEN "L" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_CBALL; IN_BALL; REAL_LE_LT] THEN
    STRIP_TAC THEN ASM_SMT_TAC[IN_SPHERE];
    ALL_TAC] THEN
  REMOVE_THEN "L" (K ALL_TAC)) THEN
  (MATCH_MP_TAC PATH_INTEGRAL_CIRCLEPATH_SIMPLE_POLES THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC) THENL
   [(REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
    USE_THEN "S" (MP_TAC o SPEC `y:complex`) THEN
    REWRITE_TAC[ASSUME `(y:complex) IN s`] THEN SIMP_TAC[]);
    (MATCH_MP_TAC ANALYTIC_ON_DIV THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `cball(c:complex,r)` THEN
      ASM_REWRITE_TAC[SUBSET_DIFF; ETA_AX];
      MATCH_MP_TAC ANALYTIC_ON_SUB THEN REWRITE_TAC[ANALYTIC_ON_CONST] THEN
      MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `cball(c:complex,r)` THEN
      ASM_REWRITE_TAC[SUBSET_DIFF; ETA_AX];
      REWRITE_TAC[IN_DIFF; COMPLEX_SUB_0] THEN ASM_REWRITE_TAC[]]);
    (X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
    USE_THEN "S" (MP_TAC o C MP (ASSUME `(a:complex) IN s`) o
                  SPEC `a:complex`) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:complex->complex) analytic_on {a} /\
      (p:complex->complex) analytic_on {a}`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
      EXISTS_TAC `cball(c:complex,r)` THEN ASM_REWRITE_TAC[SING_SUBSET] THEN
      MP_TAC(ISPECL [`c:complex`; `r:real`] BALL_SUBSET_CBALL) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ANALYTIC_AT_TWO] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:complex->bool` STRIP_ASSUME_TAC)]) THEN
    (ABBREV_TAC
     `q = \z:complex. if z = a then complex_derivative (f:complex->complex) a
                      else (f z - f a) / (z - a)` THEN
    SUBGOAL_THEN `(q:complex->complex) holomorphic_on u` ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN MATCH_MP_TAC POLE_LEMMA_OPEN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(q:complex->complex) a = complex_derivative f a /\
      (!w. ~(w = a) ==> q w = ((f:complex->complex) w - t) / (w - a))`
    STRIP_ASSUME_TAC THENL [EXPAND_TAC "q" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`q:complex->complex`; `a:complex`; `Cx(&0)`]
      CONTINUOUS_AT_AVOID) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `u:complex->bool` THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `d:real`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Q")))]) THEN
    (ABBREV_TAC
     `m = \z:complex. (p:complex->complex) z / (q:complex->complex) z` THEN
    SUBGOAL_THEN `(m:complex->complex) holomorphic_on (u INTER ball(a,d))`
    ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `u:complex->bool`
         THEN
        ASM_REWRITE_TAC[INTER_SUBSET; ETA_AX];
        MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `u:complex->bool`
          THEN
        ASM_REWRITE_TAC[INTER_SUBSET; ETA_AX];
        REWRITE_TAC[IN_INTER; IN_BALL] THEN X_GEN_TAC `y:complex` THEN
        STRIP_TAC THEN USE_THEN "Q" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ABBREV_TAC
     `k0 = \z:complex. if z = a then complex_derivative (m:complex->complex) a
                       else (m z - m a) / (z - a)` THEN
    SUBGOAL_THEN `(k0:complex->complex) holomorphic_on (u INTER ball(a,d))`
    ASSUME_TAC THENL
     [EXPAND_TAC "k0" THEN MATCH_MP_TAC POLE_LEMMA_OPEN THEN
      ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL];
      ALL_TAC] THEN
    EXISTS_TAC `k0:complex->complex` THEN CONJ_TAC THENL
     [REWRITE_TAC[ANALYTIC_AT] THEN EXISTS_TAC `u INTER ball(a:complex,d)` THEN
      ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL; IN_INTER; CENTRE_IN_BALL];
      ALL_TAC]) THEN
    (REWRITE_TAC[EVENTUALLY_AT] THEN
    MP_TAC(ISPEC `u INTER ball(a:complex,d)` OPEN_CONTAINS_BALL) THEN
    ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL] THEN
    DISCH_THEN(MP_TAC o SPEC `a:complex`) THEN
    ASM_SIMP_TAC[IN_INTER; CENTRE_IN_BALL] THEN
    DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `d2:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:complex` THEN STRIP_TAC) THEN
    (SUBGOAL_THEN `~(w:complex = a)` ASSUME_TAC THENL
     [UNDISCH_TAC `&0 < dist(w:complex,a)` THEN REWRITE_TAC[GSYM DIST_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:complex) IN u INTER ball(a,d)` ASSUME_TAC THENL
     [UNDISCH_TAC `ball(a:complex,d2) SUBSET u INTER ball(a,d)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[IN_BALL] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((q:complex->complex) w = Cx(&0))` ASSUME_TAC THENL
     [USE_THEN "Q" MATCH_MP_TAC THEN
      UNDISCH_TAC `(w:complex) IN u INTER ball(a,d)` THEN
      SIMP_TAC[IN_INTER; IN_BALL];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((f:complex->complex) w = t)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((q:complex->complex) w = Cx(&0))` THEN
      ASM_SIMP_TAC[COMPLEX_SUB_REFL; complex_div; COMPLEX_MUL_LZERO];
      ALL_TAC]) THEN
    (EXPAND_TAC "k0" THEN EXPAND_TAC "m" THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `!P A D y z:complex.
        ~(y = Cx(&0)) /\ ~(z = Cx(&0)) /\ ~(D = Cx(&0))
        ==> P / y = (A / D) / z + (P / (y / z) - A / D) / z`) THEN
    ASM_SIMP_TAC[COMPLEX_SUB_0])]);;

(* ========================================================================= *)
(* Zeros in a closed disc; integrals weighted by the orders of the zeros.    *)
(* ========================================================================= *)

let CBALL_ANALYTIC_ZEROS_NOT_LIMPT = prove
 (`!(f:complex->complex) (z0:complex) (r:real) (t:complex) (a:complex).
        &0 < r /\ f analytic_on cball(z0,r) /\
        (!w. w IN sphere(z0,r) ==> ~(f w = t)) /\ a IN ball(z0,r)
        ==> ~(a limit_point_of {w | w IN ball(z0,r) /\ f w = t})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. (f:complex->complex) w - t) holomorphic_on ball(z0,r)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN
    MATCH_MP_TAC ANALYTIC_IMP_HOLOMORPHIC THEN
    MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
    EXISTS_TAC `cball(z0:complex,r)` THEN
    ASM_REWRITE_TAC[BALL_SUBSET_CBALL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\w. (f:complex->complex) w - t`; `ball(z0:complex,r)`;
                 `{w | w IN ball(z0:complex,r) /\ (f:complex->complex) w = t}`;
                 `a:complex`] ANALYTIC_CONTINUATION) THEN
  ASM_REWRITE_TAC[OPEN_BALL; CONNECTED_BALL; IN_ELIM_THM; COMPLEX_SUB_0;
                  SUBSET] THEN
  SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `z0 + Cx r IN sphere(z0:complex,r)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_SPHERE; dist; NORM_NEG; COMPLEX_NORM_CX;
                COMPLEX_RING `z0 - (z0 + x) = --x:complex`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `closure(ball(z0:complex,r)) SUBSET
    {w | w IN cball(z0,r) /\ (f:complex->complex) w = t}`
  MP_TAC THENL
   [MATCH_MP_TAC CLOSURE_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:complex` THEN
      DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`z0:complex`; `r:real`] BALL_SUBSET_CBALL) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_CONSTANT THEN
      REWRITE_TAC[CLOSED_CBALL] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      MATCH_MP_TAC ANALYTIC_IMP_HOLOMORPHIC THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[CLOSURE_BALL]] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `z0 + Cx r`) THEN
  ASM_SIMP_TAC[REWRITE_RULE[SUBSET] SPHERE_SUBSET_CBALL]);;

let CBALL_ANALYTIC_FINITE_ZEROS = prove
 (`!(f:complex->complex) (z0:complex) (r:real) (t:complex).
        &0 < r /\ f analytic_on cball(z0,r) /\
        (!w. w IN sphere(z0,r) ==> ~(f w = t))
        ==> FINITE {w | w IN ball(z0,r) /\ f w = t}`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `FINITE {w | w IN ball(z0:complex,r) /\ (f:complex->complex) w = t}` THEN
  ASM_REWRITE_TAC[] THEN
  POP_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM INFINITE]) THEN
  MP_TAC(ISPEC `cball(z0:complex,r)` COMPACT_EQ_BOLZANO_WEIERSTRASS) THEN
  REWRITE_TAC[COMPACT_CBALL] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{w | w IN ball(z0:complex,r) /\ (f:complex->complex) w = t}`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[SUBSET; BALL_SUBSET_CBALL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(b:complex) IN {w | w IN cball(z0,r) /\ (f:complex->complex) w = t}`
  MP_TAC THENL
   [SUBGOAL_THEN
     `closed {w | w IN cball(z0,r) /\ (f:complex->complex) w = t}`
    MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_CONSTANT THEN
      REWRITE_TAC[CLOSED_CBALL] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      MATCH_MP_TAC ANALYTIC_IMP_HOLOMORPHIC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[CLOSED_LIMPT] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC LIMPT_SUBSET THEN
      EXISTS_TAC
       `{w | w IN ball(z0:complex,r) /\ (f:complex->complex) w = t}` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[SUBSET; BALL_SUBSET_CBALL]];
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `(b:complex) IN ball(z0,r)` ASSUME_TAC THENL
   [UNDISCH_TAC `(b:complex) IN cball(z0,r)` THEN
    REWRITE_TAC[IN_CBALL; IN_BALL; REAL_LE_LT] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `!w:complex. w IN sphere(z0,r) ==> ~((f:complex->complex) w = t)` THEN
    DISCH_THEN(MP_TAC o SPEC `b:complex`) THEN ASM_REWRITE_TAC[IN_SPHERE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `z0:complex`; `r:real`; `t:complex`;
                 `b:complex`] CBALL_ANALYTIC_ZEROS_NOT_LIMPT) THEN
  ASM_REWRITE_TAC[]);;

let HAS_COMPLEX_DERIVATIVE_ADD_SUB_POW_MUL = prove
 (`!(q:complex->complex) (q':complex) (a:complex) (t:complex) (m:num)
    (w:complex).
        (q has_complex_derivative q') (at w)
        ==> ((\x. t + (x - a) pow (SUC m) * q x) has_complex_derivative
             (Cx(&(SUC m)) * (w - a) pow m * q w + (w - a) pow (SUC m) * q'))
            (at w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\z. (z - a) pow (SUC m)) has_complex_derivative
     (Cx(&(SUC m)) * (w - a) pow m)) (at w)`
  ASSUME_TAC THENL
   [COMPLEX_DIFF_TAC THEN REWRITE_TAC[SUC_SUB1] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(MATCH_MP HAS_COMPLEX_DERIVATIVE_ADD (CONJ
    (ISPECL [`t:complex`; `at(w:complex)`] HAS_COMPLEX_DERIVATIVE_CONST)
    (MATCH_MP HAS_COMPLEX_DERIVATIVE_MUL_AT (CONJ
      (ASSUME `((\z. (z - a) pow (SUC m)) has_complex_derivative
                (Cx(&(SUC m)) * (w - a) pow m)) (at w)`)
      (ASSUME `((q:complex->complex) has_complex_derivative q') (at w)`)))))
        THEN
  BETA_TAC THEN
  MATCH_MP_TAC(MESON[]
   `!(F:complex->complex) net (f1:complex) f2.
      f1 = f2
      ==> (F has_complex_derivative f1) net
      ==> (F has_complex_derivative f2) net`) THEN
  CONV_TAC COMPLEX_RING);;

let PATH_INTEGRAL_CIRCLEPATH_MUL_DERIV_DIV_SUB = prove
 (`!(f:complex->complex) (p:complex->complex) (z0:complex) (t:complex)
   (r:real).
        &0 < r /\ f analytic_on cball(z0,r) /\ p analytic_on cball(z0,r) /\
        (!w. w IN sphere(z0,r) ==> ~(f w = t))
        ==> ?(s:complex->bool).
              FINITE s /\ (!a. a IN s <=> a IN ball(z0,r) /\ f a = t) /\
              path_integral (circlepath(z0,r))
                (\w. (p w * complex_derivative f w) / (f w - t)) =
              Cx(&2) * Cx pi * ii *
              vsum s (\a. Cx(&(analytic_order (\w. f w - t) a)) * p a)`,
  (REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {w | w IN ball(z0:complex,r) /\ (f:complex->complex) w = t}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBALL_ANALYTIC_FINITE_ZEROS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `{w | w IN ball(z0:complex,r) /\ (f:complex->complex) w = t}` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC PATH_INTEGRAL_CIRCLEPATH_SIMPLE_POLES THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC) THENL
   [(REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);
    (MATCH_MP_TAC ANALYTIC_ON_DIV THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `cball(z0:complex,r)` THEN
      ASM_SIMP_TAC[SUBSET_DIFF; ETA_AX; ANALYTIC_COMPLEX_DERIVATIVE];
      MATCH_MP_TAC ANALYTIC_ON_SUB THEN REWRITE_TAC[ANALYTIC_ON_CONST] THEN
      MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `cball(z0:complex,r)` THEN
      ASM_REWRITE_TAC[SUBSET_DIFF; ETA_AX];
      REWRITE_TAC[IN_DIFF; IN_ELIM_THM; COMPLEX_SUB_0; IN_CBALL; IN_BALL;
                  REAL_LE_LT] THEN
      X_GEN_TAC `w:complex` THEN STRIP_TAC THEN ASM_SMT_TAC[IN_SPHERE]]);
    (X_GEN_TAC `a:complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:complex) IN cball(z0,r)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`z0:complex`; `r:real`] BALL_SUBSET_CBALL) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\w. (f:complex->complex) w - t) analytic_on {a} /\
      (p:complex->complex) analytic_on {a}`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
      EXISTS_TAC `cball(z0:complex,r)` THEN
      ASM_SIMP_TAC[SING_SUBSET; ANALYTIC_ON_SUB; ANALYTIC_ON_CONST; ETA_AX];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
     `~(eventually (\w. (f:complex->complex) w - t = Cx(&0)) (at a))`
    ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_SUB_0; EVENTUALLY_AT] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `(a:complex) limit_point_of
        {w | w IN ball(z0,r) /\ (f:complex->complex) w = t}`
      MP_TAC THENL
       [MATCH_MP_TAC LIMPT_SUBSET THEN
        EXISTS_TAC `ball(a:complex,min d (r - dist(z0,a))) DELETE a` THEN
        REWRITE_TAC[LIMPT_DELETE; LIMPT_BALL; CENTRE_IN_CBALL] THEN
        UNDISCH_TAC `(a:complex) IN ball(z0,r)` THEN REWRITE_TAC[IN_BALL] THEN
        DISCH_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[SUBSET; IN_DELETE; IN_BALL; IN_ELIM_THM; REAL_LT_MIN] THEN
        X_GEN_TAC `w:complex` THEN STRIP_TAC THEN CONJ_TAC THENL
         [UNDISCH_TAC `dist(a:complex,w) < r - dist(z0,a)` THEN
          UNDISCH_TAC `dist(z0:complex,a) < r` THEN CONV_TAC NORM_ARITH;
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSYM DIST_NZ] THEN
          ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[]];
        DISCH_TAC THEN
        MP_TAC(ISPECL [`f:complex->complex`; `z0:complex`; `r:real`;
                       `t:complex`; `a:complex`]
          CBALL_ANALYTIC_ZEROS_NOT_LIMPT) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC]) THEN
    (MP_TAC(ISPECL [`\w. (f:complex->complex) w - t`; `a:complex`]
      ANALYTIC_ORDER_FACTOR) THEN
    MP_TAC(ISPECL [`\w. (f:complex->complex) w - t`; `a:complex`]
      ANALYTIC_ORDER_POS) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL] THEN
    ABBREV_TAC `n = analytic_order (\w. (f:complex->complex) w - t) a` THEN
    DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `q:complex->complex` (X_CHOOSE_THEN `e:real`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "F")))))) THEN
    SUBGOAL_THEN `?m. n = SUC m` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `n - 1` THEN UNDISCH_TAC `0 < n` THEN ARITH_TAC; ALL_TAC]) THEN
    (SUBGOAL_THEN
     `!w. w IN ball(a:complex,e)
          ==> complex_derivative (f:complex->complex) w =
              Cx(&(SUC m)) * (w - a) pow m * q w +
              (w - a) pow (SUC m) * complex_derivative q w`
    (LABEL_TAC "D") THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      MAP_EVERY EXISTS_TAC
       [`\x. t + (x - a) pow (SUC m) * (q:complex->complex) x`;
        `ball(a:complex,e)`] THEN
      ASM_REWRITE_TAC[OPEN_BALL] THEN CONJ_TAC THENL
       [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
        USE_THEN "F" (MP_TAC o C MP (ASSUME `(y:complex) IN ball(a,e)`) o
                      SPEC `y:complex`) THEN
        CONV_TAC COMPLEX_RING;
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD_SUB_POW_MUL THEN
        REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `ball(a:complex,e)` THEN ASM_REWRITE_TAC[OPEN_BALL]];
      ALL_TAC]) THEN
    (UNDISCH_TAC `(p:complex->complex) analytic_on {a}` THEN
    REWRITE_TAC[ANALYTIC_AT_BALL] THEN
    DISCH_THEN(X_CHOOSE_THEN `ep:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?e1. &0 < (e1:real) /\ e1 <= e /\ e1 <= ep` STRIP_ASSUME_TAC
      THENL
     [EXISTS_TAC `min (e:real) ep` THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC
     `k0 = \z:complex. Cx(&(SUC m)) *
                       (if z = a then complex_derivative (p:complex->complex) a
                        else (p z - p a) / (z - a)) +
                       p z * complex_derivative (q:complex->complex) z / q z`
                         THEN
    SUBGOAL_THEN `(k0:complex->complex) holomorphic_on ball(a,e1)`
    ASSUME_TAC THENL
     [EXPAND_TAC "k0" THEN MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST]
         THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
        EXISTS_TAC `ball(a:complex,ep)` THEN
        ASM_SIMP_TAC[POLE_LEMMA_OPEN; OPEN_BALL; SUBSET_BALL];
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
          EXISTS_TAC `ball(a:complex,ep)` THEN
          ASM_SIMP_TAC[ETA_AX; SUBSET_BALL];
          MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
            EXISTS_TAC `ball(a:complex,e)` THEN
            ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_BALL; ETA_AX;
                         SUBSET_BALL];
            MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
            EXISTS_TAC `ball(a:complex,e)` THEN
            ASM_SIMP_TAC[ETA_AX; SUBSET_BALL];
            X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
            SUBGOAL_THEN `(y:complex) IN ball(a,e)` (fun th -> ASM_SIMP_TAC[th])
            THEN UNDISCH_TAC `(y:complex) IN ball(a,e1)` THEN
            REWRITE_TAC[IN_BALL] THEN ASM_REAL_ARITH_TAC]]];
      ALL_TAC]) THEN
    (EXISTS_TAC `k0:complex->complex` THEN CONJ_TAC THENL
     [EXISTS_TAC `e1:real` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `e1:real` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(w:complex = a)` ASSUME_TAC THENL
     [UNDISCH_TAC `&0 < dist(w:complex,a)` THEN REWRITE_TAC[GSYM DIST_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:complex) IN ball(a,e)` ASSUME_TAC THENL
     [REWRITE_TAC[IN_BALL] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC]) THEN
    (EXPAND_TAC "k0" THEN ASM_SIMP_TAC[complex_pow] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `!P A N x X Q Q':complex.
        ~(x = Cx(&0)) /\ ~(X = Cx(&0)) /\ ~(Q = Cx(&0))
        ==> (P * (N * X * Q + (x * X) * Q')) / ((x * X) * Q) =
            (N * A) / x + (N * ((P - A) / x) + P * Q' / Q)`) THEN
    ASM_SIMP_TAC[COMPLEX_SUB_0; COMPLEX_POW_EQ_0])]);;

(* ========================================================================= *)
(* Derivative of the weighted integral with respect to the value.            *)
(* ========================================================================= *)

let DIV_SUB_DIFFERENCE_QUOTIENT_BOUND = prove
 (`!(q:complex) (y:complex) (t:complex) (t0:complex) (m:real) (d:real).
        ~(t = t0) /\ norm q <= m /\ &0 < d /\ d <= norm(y - t0) /\
        d / &2 <= norm(y - t)
        ==> norm((q / (y - t) - q / (y - t0)) / (t - t0) -
                 q / (y - t0) pow 2)
            <= (m * inv(d / &2) * inv d pow 2) * norm(t - t0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (d:real) / &2 /\ &0 < norm(y - t:complex) /\
                &0 < norm(y - t0:complex)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(t - t0:complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_NZ; COMPLEX_SUB_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((q:complex) / (y - t) - q / (y - t0)) / (t - t0) - q / (y - t0) pow 2 =
    (q * inv(y - t) * inv(y - t0) pow 2) * (t - t0)`
   SUBST1_TAC THENL
   [MATCH_MP_TAC(COMPLEX_FIELD
     `!q y t t0:complex.
        ~(y - t = Cx(&0)) /\ ~(y - t0 = Cx(&0)) /\ ~(t - t0 = Cx(&0))
        ==> (q / (y - t) - q / (y - t0)) / (t - t0) - q / (y - t0) pow 2 =
            (q * inv(y - t) * inv(y - t0) pow 2) * (t - t0)`) THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_NORM_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_POW] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_MUL; REAL_LE_INV_EQ; REAL_POW_LE] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_INV_EQ; REAL_POW_LE; REAL_LE_INV2] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_INV_EQ; REAL_LE_INV2]);;

let HAS_COMPLEX_DERIVATIVE_PATH_INTEGRAL_CIRCLEPATH_DIV_SUB = prove
 (`!(f:complex->complex) (p:complex->complex) (z0:complex) (t0:complex)
   (r:real).
        &0 < r /\ f analytic_on sphere(z0,r) /\ p analytic_on sphere(z0,r) /\
        (!w. w IN sphere(z0,r) ==> ~(f w = t0))
        ==> ((\t. path_integral (circlepath(z0,r))
                    (\w. (p w * complex_derivative f w) / (f w - t)))
             has_complex_derivative
             path_integral (circlepath(z0,r))
               (\w. complex_derivative p w / (f w - t0))) (at t0)`,
  (REPEAT STRIP_TAC THEN
   SUBGOAL_THEN `path_image(circlepath(z0,r)) = sphere(z0:complex,r)`
    ASSUME_TAC THENL
    [MATCH_MP_TAC PATH_IMAGE_CIRCLEPATH THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN
    `(f:complex->complex) continuous_on sphere(z0,r) /\
     (p:complex->complex) continuous_on sphere(z0,r) /\
     complex_derivative f continuous_on sphere(z0,r) /\
     complex_derivative p continuous_on sphere(z0,r)`
    STRIP_ASSUME_TAC THENL
    [REPEAT CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
     MATCH_MP_TAC ANALYTIC_IMP_HOLOMORPHIC THEN
     ASM_SIMP_TAC[ANALYTIC_COMPLEX_DERIVATIVE];
     ALL_TAC]) THEN
  (SUBGOAL_THEN
    `!t:complex. (!w. w IN sphere(z0,r) ==> ~((f:complex->complex) w = t))
         ==> (\w. ((p:complex->complex) w * complex_derivative f w) /
                  (f w - t)) path_integrable_on circlepath(z0,r) /\
             (\w. (p w * complex_derivative f w) / (f w - t) pow 2)
               path_integrable_on circlepath(z0,r) /\
             (\w. complex_derivative p w / (f w - t))
               path_integrable_on circlepath(z0,r)`
    (LABEL_TAC "I") THENL
    [GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
     MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_CIRCLEPATH THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN
     ASM_SIMP_TAC[CONTINUOUS_ON_COMPLEX_MUL; CONTINUOUS_ON_SUB; ETA_AX;
                  CONTINUOUS_ON_CONST; CONTINUOUS_ON_COMPLEX_POW;
                  COMPLEX_SUB_0; COMPLEX_POW_EQ_0; ARITH];
     ALL_TAC] THEN
   USE_THEN "I" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `t0:complex` th)
     (ASSUME `!w. w IN sphere(z0,r) ==> ~((f:complex->complex) w = t0)`)))) THEN
  (SUBGOAL_THEN
    `path_integral (circlepath(z0,r))
       (\w. complex_derivative p w / ((f:complex->complex) w - t0)) =
     path_integral (circlepath(z0,r))
       (\w. ((p:complex->complex) w * complex_derivative f w) /
            (f w - t0) pow 2)`
    SUBST1_TAC THENL
    [ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
     MATCH_MP_TAC HAS_PATH_INTEGRAL_UNIQUE THEN
     EXISTS_TAC
      `\w. complex_derivative p w / ((f:complex->complex) w - t0) -
           ((p:complex->complex) w * complex_derivative f w) /
           (f w - t0) pow 2` THEN
     EXISTS_TAC `circlepath(z0:complex,r)` THEN CONJ_TAC THENL
      [MATCH_MP_TAC HAS_PATH_INTEGRAL_SUB THEN CONJ_TAC THEN
       MATCH_MP_TAC HAS_PATH_INTEGRAL_INTEGRAL THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     MATCH_MP_TAC HAS_PATH_INTEGRAL_EQ THEN
     EXISTS_TAC
      `\x. (complex_derivative p x * ((f:complex->complex) x - t0) -
            (p:complex->complex) x * (complex_derivative f x - Cx(&0))) /
           (f x - t0) pow 2` THEN
     CONJ_TAC THENL
      [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
       REWRITE_TAC[] THEN
       MATCH_MP_TAC(COMPLEX_FIELD
        `!a b c d:complex. ~(c = Cx(&0))
           ==> (a * c - b * (d - Cx(&0))) / c pow 2 =
               a / c - (b * d) / c pow 2`) THEN
       ASM_SIMP_TAC[COMPLEX_SUB_0];
       ALL_TAC] THEN
     MATCH_MP_TAC CAUCHY_THEOREM_PRIMITIVE THEN
     EXISTS_TAC `\w. (p:complex->complex) w / ((f:complex->complex) w - t0)`
       THEN
     EXISTS_TAC `sphere(z0:complex,r)` THEN
     ASM_REWRITE_TAC[VALID_PATH_CIRCLEPATH; PATHSTART_CIRCLEPATH;
                     PATHFINISH_CIRCLEPATH; SUBSET_REFL] THEN
     X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
     MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
     MP_TAC(ISPECL [`p:complex->complex`; `complex_derivative p (x:complex)`;
                    `\w:complex. (f:complex->complex) w - t0`;
                    `complex_derivative f (x:complex) - Cx(&0)`; `x:complex`]
            HAS_COMPLEX_DERIVATIVE_DIV_AT) THEN
     REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
     ASM_SIMP_TAC[COMPLEX_SUB_0] THEN
     SUBGOAL_THEN `(p:complex->complex) complex_differentiable at x /\
                   (f:complex->complex) complex_differentiable at x`
       MP_TAC THENL
      [CONJ_TAC THEN MATCH_MP_TAC ANALYTIC_ON_IMP_DIFFERENTIABLE_AT THEN
       EXISTS_TAC `sphere(z0:complex,r)` THEN ASM_REWRITE_TAC[];
       REWRITE_TAC[GSYM HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
       STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
       MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
       ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST; ETA_AX]];
     ALL_TAC]) THEN
  (MP_TAC(ISPECL [`IMAGE (f:complex->complex) (sphere(z0,r))`;
                        `t0:complex`] SEPARATE_POINT_CLOSED) THEN
   ANTS_TAC THENL
    [CONJ_TAC THENL
      [MATCH_MP_TAC COMPACT_IMP_CLOSED THEN
       MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
       ASM_REWRITE_TAC[COMPACT_SPHERE];
       REWRITE_TAC[IN_IMAGE] THEN
       UNDISCH_TAC
        `!w. w IN sphere(z0,r) ==> ~((f:complex->complex) w = t0)` THEN
       MESON_TAC[]];
     REWRITE_TAC[FORALL_IN_IMAGE] THEN
     DISCH_THEN(X_CHOOSE_THEN `dl:real` STRIP_ASSUME_TAC)] THEN
   MP_TAC(ISPEC `IMAGE (\w. (p:complex->complex) w * complex_derivative f w)
                       (sphere(z0,r))` COMPACT_IMP_BOUNDED) THEN
   ANTS_TAC THENL
    [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
     ASM_SIMP_TAC[COMPACT_SPHERE; CONTINUOUS_ON_COMPLEX_MUL; ETA_AX];
     REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
     DISCH_THEN(X_CHOOSE_THEN `mb:real` STRIP_ASSUME_TAC)]) THEN
  (REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_AT; LIM_AT] THEN
   X_GEN_TAC `e:real` THEN DISCH_TAC THEN
   ABBREV_TAC
    `kk = ((mb:real) * inv((dl:real) / &2) * inv dl pow 2) * &2 * pi * r` THEN
   SUBGOAL_THEN `&0 <= (kk:real)` ASSUME_TAC THENL
    [EXPAND_TAC "kk" THEN
     REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
     ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE; PI_POS_LE;
                  REAL_LE_DIV; REAL_POS];
     ALL_TAC] THEN
   SUBGOAL_THEN `&0 < (kk:real) + &1` ASSUME_TAC THENL
    [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
   EXISTS_TAC `min ((dl:real) / &2) (e / (kk + &1))` THEN CONJ_TAC THENL
    [REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THEN
     MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
     ALL_TAC] THEN
   X_GEN_TAC `t:complex` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
   SUBGOAL_THEN `~(t:complex = t0)` ASSUME_TAC THENL
    [UNDISCH_TAC `&0 < dist(t:complex,t0)` THEN REWRITE_TAC[GSYM DIST_NZ];
     ALL_TAC] THEN
   SUBGOAL_THEN
    `!w. w IN sphere(z0,r)
         ==> ~((f:complex->complex) w - t = Cx(&0)) /\
             (dl:real) / &2 <= norm(f w - t) /\ dl <= norm(f w - t0)`
    (LABEL_TAC "W") THENL
    [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
     SUBGOAL_THEN `(dl:real) <= dist(t0:complex,f(w:complex))` MP_TAC THENL
      [ASM_SIMP_TAC[]; ALL_TAC] THEN
     UNDISCH_TAC `dist(t:complex,t0) < dl / &2` THEN
     UNDISCH_TAC `&0 < (dl:real)` THEN
     REWRITE_TAC[dist; GSYM COMPLEX_NORM_NZ] THEN CONV_TAC NORM_ARITH;
     ALL_TAC] THEN
   SUBGOAL_THEN `!w. w IN sphere(z0,r) ==> ~((f:complex->complex) w = t)`
    ASSUME_TAC THENL
    [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
     USE_THEN "W" (fun th -> MP_TAC(CONJUNCT1(MP (SPEC `w:complex` th)
        (ASSUME `(w:complex) IN sphere(z0,r)`)))) THEN
     REWRITE_TAC[COMPLEX_SUB_0];
     ALL_TAC] THEN
   USE_THEN "I" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `t:complex` th)
     (ASSUME `!w. w IN sphere(z0,r) ==> ~((f:complex->complex) w = t)`))) THEN
   REWRITE_TAC[dist] THEN MATCH_MP_TAC REAL_LET_TRANS THEN
   EXISTS_TAC `kk * norm(t - t0:complex)` THEN CONJ_TAC) THENL
  [(SUBGOAL_THEN
     `kk * norm(t - t0:complex) =
      (((mb:real) * inv((dl:real) / &2) * inv dl pow 2) * norm(t - t0)) *
      &2 * pi * r`
     SUBST1_TAC THENL
     [EXPAND_TAC "kk" THEN REWRITE_TAC[REAL_MUL_AC]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_PATH_INTEGRAL_BOUND_CIRCLEPATH THEN
    EXISTS_TAC
     `\w. (((p:complex->complex) w * complex_derivative f w) /
           ((f:complex->complex) w - t) -
           (p w * complex_derivative f w) / (f w - t0)) / (t - t0) -
          (p w * complex_derivative f w) / (f w - t0) pow 2` THEN
    EXISTS_TAC `z0:complex` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC) THENL
   [(MATCH_MP_TAC HAS_PATH_INTEGRAL_SUB THEN CONJ_TAC THENL
      [MATCH_MP_TAC HAS_PATH_INTEGRAL_COMPLEX_DIV THEN
       MATCH_MP_TAC HAS_PATH_INTEGRAL_SUB THEN CONJ_TAC;
       ALL_TAC] THEN
     MATCH_MP_TAC HAS_PATH_INTEGRAL_INTEGRAL THEN ASM_REWRITE_TAC[]);
    (REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
     ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE; NORM_POS_LE;
                  REAL_LE_DIV; REAL_POS]);
    (X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
     SUBGOAL_THEN `(x:complex) IN sphere(z0,r)` ASSUME_TAC THENL
      [REWRITE_TAC[IN_SPHERE; dist] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     USE_THEN "W" (fun th -> MP_TAC(MP (SPEC `x:complex` th)
       (ASSUME `(x:complex) IN sphere(z0,r)`))) THEN
     STRIP_TAC THEN MATCH_MP_TAC DIV_SUB_DIFFERENCE_QUOTIENT_BOUND THEN
     ASM_SIMP_TAC[])];
   (UNDISCH_TAC `dist(t:complex,t0) < e / (kk + &1)` THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REWRITE_TAC[dist] THEN
    MP_TAC(ISPEC `t - t0:complex` NORM_POS_LE) THEN
    UNDISCH_TAC `&0 <= (kk:real)` THEN REAL_ARITH_TAC)]);;

(* ========================================================================= *)
(* Coefficient bounds for power series algebraic over the polynomials.       *)
(* ========================================================================= *)

let COMPLEX_POWSER_RING_CARRIER = prove
 (`!(f:(1->num)->complex).
        ring_powerseries complex_ring f /\
        f IN ring_carrier(powser_ring complex_ring (:1))`,
  GEN_TAC THEN
  SUBGOAL_THEN `ring_powerseries complex_ring (f:(1->num)->complex)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_powerseries; COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE] THEN
    X_GEN_TAC `m:1->num` THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `(:1)` THEN
    REWRITE_TAC[FINITE_1; SUBSET_UNIV];
    ASM_REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV]]);;

let COMPLEX_POWSER_NORMSUM_POS = prove
 (`!(f:(1->num)->complex) (x:real) (N:num).
        &0 <= x ==> &0 <= sum(0..N) (\k. norm(coeff k f) * x pow k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[NORM_POS_LE; REAL_POW_LE]);;

let COMPLEX_POWSER_NORMSUM_COEFF_LE = prove
 (`!(f:(1->num)->complex) (x:real) (n:num).
        &0 <= x
        ==> norm(coeff n f) * x pow n <=
            sum(0..n) (\k. norm(coeff k f) * x pow k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{n:num}`; `0..n`;
                 `\k. norm(coeff k (f:(1->num)->complex)) * (x:real) pow k`]
         SUM_SUBSET_SIMPLE) THEN
  REWRITE_TAC[SUM_SING; FINITE_NUMSEG; SING_SUBSET; IN_NUMSEG; LE_0; LE_REFL;
              IN_DIFF; IN_SING] THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_POW_LE]);;

let COMPLEX_POWSER_NORMSUM_ADD_LE = prove
 (`!(f:(1->num)->complex) (u:(1->num)->complex) (x:real) (N:num).
        &0 <= x
        ==> sum(0..N) (\k. norm(coeff k (poly_add complex_ring f u)) *
                           x pow k) <=
            sum(0..N) (\k. norm(coeff k f) * x pow k) +
            sum(0..N) (\k. norm(coeff k u) * x pow k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  BETA_TAC THEN REWRITE_TAC[COEFF_POLY_ADD; COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[GSYM REAL_ADD_RDISTRIB] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_POW_LE; NORM_TRIANGLE]);;

let COMPLEX_POWSER_NORMSUM_SUM_LE = prove
 (`!(fs:A->(1->num)->complex) (s:A->bool) (x:real) (N:num).
        FINITE s /\ &0 <= x
        ==> sum(0..N)
             (\k. norm(coeff k
                   (ring_sum (powser_ring complex_ring (:1)) s fs)) *
                  x pow k) <=
            sum s (\j. sum(0..N) (\k. norm(coeff k (fs j)) * x pow k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\j k. norm(coeff k ((fs:A->(1->num)->complex) j)) * (x:real) pow k`;
    `s:A->bool`; `0..N`] SUM_SWAP) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN BETA_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  BETA_TAC THEN
  ASM_SIMP_TAC[COEFF_POWSER_SUM; COMPLEX_POWSER_RING_CARRIER;
               COMPLEX_RING_SUM; SUM_RMUL] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
  REWRITE_TAC[REAL_LE_REFL]);;

let COMPLEX_POWSER_NORMSUM_MUL_LE = prove
 (`!(f:(1->num)->complex) (u:(1->num)->complex) (x:real) (N:num).
        &0 <= x
        ==> sum(0..N) (\k. norm(coeff k (poly_mul complex_ring f u)) *
                           x pow k) <=
            sum(0..N) (\k. norm(coeff k f) * x pow k) *
            sum(0..N) (\k. norm(coeff k u) * x pow k)`,
  let trisum = prove
   (`!(u1:num->real) (u2:num->real) (N:num).
        sum(0..N) (\d. sum(0..d) (\a. u1 a * u2(d - a))) =
        sum(0..N) (\a. u1 a * sum(0..N - a) u2)`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC[SUM_SING_NUMSEG; SUB_REFL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; SUB_REFL] THEN
    REWRITE_TAC[REAL_ADD_ASSOC; REAL_EQ_ADD_RCANCEL] THEN
    REWRITE_TAC[GSYM SUM_ADD_NUMSEG] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `SUC N - i = SUC(N - i)` SUBST1_TAC THENL
     [ASM_ARITH_TAC;
      REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; REAL_ADD_LDISTRIB]]) in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum(0..N) (\d. sum(0..d)
      (\a. (norm(coeff a (f:(1->num)->complex)) * (x:real) pow a) *
           (norm(coeff (d - a) (u:(1->num)->complex)) * x pow (d - a))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    BETA_TAC THEN REWRITE_TAC[COEFF_POLY_MUL; COMPLEX_RING_CLAUSES] THEN
    SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum(0..d) (\a. norm(coeff a (f:(1->num)->complex)) *
                     norm(coeff (d - a) (u:(1->num)->complex))) *
      (x:real) pow d` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
      MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
      BETA_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL; REAL_LE_REFL];
      REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
      BETA_TAC THEN
      SUBGOAL_THEN `(x:real) pow d = x pow a * x pow (d - a)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        REWRITE_TAC[REAL_MUL_AC]]];
    MP_TAC(ISPECL
     [`\a. norm(coeff a (f:(1->num)->complex)) * (x:real) pow a`;
      `\b. norm(coeff b (u:(1->num)->complex)) * (x:real) pow b`;
      `N:num`] trisum) THEN
    BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM SUM_RMUL] THEN
    MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE; REAL_POW_LE] THEN
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    REWRITE_TAC[FINITE_NUMSEG; SUBSET_NUMSEG; IN_DIFF; IN_NUMSEG] THEN
    ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE; REAL_POW_LE] THEN ARITH_TAC]);;

let COMPLEX_POWSER_NORMSUM_POW_LE = prove
 (`!(f:(1->num)->complex) (x:real) (N:num) (j:num).
        &0 <= x
        ==> sum(0..N) (\k. norm(coeff k (poly_pow complex_ring f j)) *
                           x pow k) <=
            sum(0..N) (\k. norm(coeff k f) * x pow k) pow j`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    REWRITE_TAC[poly_pow; ring_pow; POWSER_RING; real_pow;
                COEFF_POLY_1; COMPLEX_RING_CLAUSES] THEN
    TRANS_TAC EQ_TRANS `sum(0..N) (\k. if (k:num) = 0 then (&1:real) else &0)`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      BETA_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; real_pow;
                      REAL_MUL_LZERO; REAL_MUL_LID];
      REWRITE_TAC[SUM_DELTA; IN_NUMSEG; LE_0; LE_REFL]];
    SUBGOAL_THEN
     `poly_pow complex_ring (f:(1->num)->complex) (SUC j) =
      poly_mul complex_ring f (poly_pow complex_ring f j)`
    SUBST1_TAC THENL
     [REWRITE_TAC[poly_pow; ring_pow; POWSER_RING]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum(0..N) (\k. norm(coeff k (f:(1->num)->complex)) * (x:real) pow k) *
      sum(0..N) (\k. norm(coeff k (poly_pow complex_ring f j)) * x pow k)`
    THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_POWSER_NORMSUM_MUL_LE];
      REWRITE_TAC[real_pow] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[COMPLEX_POWSER_NORMSUM_POS]]]);;

let COMPLEX_POWSER_NORMSUM_VAR_MUL = prove
 (`!(f:(1->num)->complex) (x:real) (N:num).
        sum(0..SUC N)
         (\k. norm(coeff k (poly_mul complex_ring (poly_var complex_ring one)
                                     f)) * x pow k) =
        x * sum(0..N) (\k. norm(coeff k f) * x pow k)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`\k. norm(coeff k (poly_mul complex_ring (poly_var complex_ring one)
                         (f:(1->num)->complex))) * (x:real) pow k`;
    `0`; `SUC N`] SUM_CLAUSES_LEFT) THEN
  REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
  SIMP_TAC[COEFF_POLY_VAR_MUL; COMPLEX_POWSER_RING_CARRIER] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_NORM_CX; REAL_ABS_NUM;
              REAL_MUL_LZERO; REAL_ADD_LID; ADD1] THEN
  REWRITE_TAC[SUM_OFFSET] THEN
  REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN REWRITE_TAC[REAL_MUL_AC]);;

let COMPLEX_POLY_NORMSUM_LE = prove
 (`!(c:(1->num)->complex) (x:real) (N:num).
        c IN ring_carrier(poly_ring complex_ring (:1)) /\
        &0 <= x /\ x <= &1
        ==> sum(0..N) (\k. norm(coeff k c) * x pow k) <=
            norm(coeff 0 c) +
            x * sum(0..poly_deg complex_ring c) (\k. norm(coeff k c))`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING_CLAUSES; IN_ELIM_THM]) THEN
  MP_TAC(ISPECL [`\k. norm(coeff k (c:(1->num)->complex)) * (x:real) pow k`;
                 `0`; `N:num`] SUM_CLAUSES_LEFT) THEN
  REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
  REWRITE_TAC[real_pow; REAL_MUL_RID] THEN
  MATCH_MP_TAC(REAL_ARITH `(s:real) <= t ==> a + s <= a + t`) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum(0 + 1..N) (\k. (x:real) * norm(coeff k (c:(1->num)->complex)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    BETA_TAC THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    SUBGOAL_THEN `(x:real) pow k = x * x pow (k - 1)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN
      ASM_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_1_LE]];
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUM_SUBSET THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_DIFF; IN_NUMSEG; NORM_POS_LE] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `c:(1->num)->complex`; `k:num`]
                  COEFF_ABOVE_DEG) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL]]]);;

let COMPLEX_POWSER_MAJORANT = prove
 (`!(psi:(1->num)->complex) (c0:(1->num)->complex)
   (h:(1->num)->((1->num)->complex)).
     c0 IN ring_carrier(poly_ring complex_ring (:1)) /\
     h IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
     psi =
     poly_add complex_ring c0
      (poly_mul complex_ring (poly_var complex_ring one)
        (poly_extend
          (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
          (\v. psi) h))
     ==> ?(c1:real) (r1:real). !n. norm(coeff n psi) <= c1 * r1 pow n`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  (MP_TAC(ISPECL
   [`poly_ring complex_ring (:1)`; `powser_ring complex_ring (:1)`;
    `I:((1->num)->complex)->((1->num)->complex)`;
    `\v:1. (psi:(1->num)->complex)`;
    `h:(1->num)->((1->num)->complex)`] POLY_EXTEND_UNIVARIATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POWSER_RING_CARRIER] THEN
    REWRITE_TAC[I_DEF; POLY_RING_AS_SUBRING; RING_HOMOMORPHISM_INCLUSION];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[I_THM; POWSER_RING_CLAUSES]) THEN
  (ABBREV_TAC
   `hp = ring_sum (powser_ring complex_ring (:1))
          (0..poly_deg (poly_ring complex_ring (:1)) h)
          (\i. poly_mul complex_ring (coeff i h)
                 (poly_pow complex_ring (psi:(1->num)->complex) i))` THEN
  DISCH_THEN(LABEL_TAC "eq" o GSYM)) THEN
  (SUBGOAL_THEN
   `!i. coeff i (h:(1->num)->((1->num)->complex)) IN
        ring_carrier(poly_ring complex_ring (:1))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN
    MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
    UNDISCH_TAC
     `(h:(1->num)->((1->num)->complex)) IN
      ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC]) THEN
  (ABBREV_TAC
   `b0 = sum(0..poly_deg complex_ring c0)
            (\k. norm(coeff k (c0:(1->num)->complex)))` THEN
  ABBREV_TAC
   `eb = \i. norm(coeff 0 (coeff i (h:(1->num)->((1->num)->complex)))) +
             sum(0..poly_deg complex_ring (coeff i h))
                (\k. norm(coeff k (coeff i h)))` THEN
  ABBREV_TAC `rho = norm(coeff 0 (c0:(1->num)->complex)) + &1` THEN
  ABBREV_TAC
   `kk = b0 + sum(0..poly_deg (poly_ring complex_ring (:1))
                         (h:(1->num)->((1->num)->complex)))
                 (\i. (eb:num->real) i * rho pow i)` THEN
  ABBREV_TAC `x = inv((kk:real) + &1)`) THEN
  (SUBGOAL_THEN `&0 <= (b0:real)` ASSUME_TAC THENL
   [EXPAND_TAC "b0" THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
    REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. &0 <= (eb:num->real) i` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "eb" THEN BETA_TAC THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (rho:real)` ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= (a:real) ==> &0 <= a + &1`) THEN
    REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (kk:real)` ASSUME_TAC THENL
   [EXPAND_TAC "kk" THEN MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (kk:real) + &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `&0 <= (x:real)` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:real) * ((kk:real) + &1) = &1` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN MATCH_MP_TAC REAL_MUL_LINV THEN
    UNDISCH_TAC `&0 < (kk:real) + &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:real) <= &1 /\ x * (kk:real) <= &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real) * ((kk:real) + &1) = &1` THEN
    UNDISCH_TAC `&0 <= (kk:real)` THEN UNDISCH_TAC `&0 <= (x:real)` THEN
    MP_TAC(SPECL [`x:real`; `kk:real`] REAL_LE_MUL) THEN REAL_ARITH_TAC;
    ALL_TAC]) THEN
  SUBGOAL_THEN
   `!N. sum(0..N) (\k. norm(coeff k (psi:(1->num)->complex)) * x pow k) <=
        rho`
  ASSUME_TAC THENL
  [((INDUCT_TAC THENL
   [REWRITE_TAC[SUM_SING_NUMSEG; real_pow; REAL_MUL_RID] THEN
    USE_THEN "eq" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM th]) THEN
    SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_VAR_MUL;
             COMPLEX_POWSER_RING_CARRIER] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_ADD_RID] THEN
    EXPAND_TAC "rho" THEN REAL_ARITH_TAC;
    ALL_TAC]) THEN
   (USE_THEN "eq" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM th]) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum(0..SUC N) (\k. norm(coeff k (c0:(1->num)->complex)) * x pow k) +
      x * sum(0..N) (\k. norm(coeff k (hp:(1->num)->complex)) * x pow k)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`c0:(1->num)->complex`;
        `poly_mul complex_ring (poly_var complex_ring one)
                  (hp:(1->num)->complex)`;
        `x:real`; `SUC N`] COMPLEX_POWSER_NORMSUM_ADD_LE) THEN
      ASM_REWRITE_TAC[COMPLEX_POWSER_NORMSUM_VAR_MUL];
      ALL_TAC]) THEN
   (MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `(norm(coeff 0 (c0:(1->num)->complex)) + x * b0) +
      x * sum(0..poly_deg (poly_ring complex_ring (:1))
                    (h:(1->num)->((1->num)->complex)))
             (\i. (eb:num->real) i * rho pow i)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "rho" THEN
      MATCH_MP_TAC(REAL_ARITH
       `!n0 x b0 s1. (x:real) * (b0 + s1) <= &1
                     ==> (n0 + x * b0) + x * s1 <= n0 + &1`) THEN
      ASM_REWRITE_TAC[]]) THEN
   (MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`c0:(1->num)->complex`; `x:real`; `SUC N`]
                COMPLEX_POLY_NORMSUM_LE) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "hp"]) THEN
   (MP_TAC(ISPECL
         [`\i. poly_mul complex_ring
                (coeff i (h:(1->num)->((1->num)->complex)))
                (poly_pow complex_ring (psi:(1->num)->complex) i)`;
          `0..poly_deg (poly_ring complex_ring (:1))
                (h:(1->num)->((1->num)->complex))`; `x:real`; `N:num`]
         COMPLEX_POWSER_NORMSUM_SUM_LE) THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG] THEN BETA_TAC THEN
        MATCH_MP_TAC(REAL_ARITH `(b:real) <= c ==> a <= b ==> a <= c`) THEN
        MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        BETA_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         `sum(0..N) (\k. norm(coeff k
             (coeff i (h:(1->num)->((1->num)->complex)))) * x pow k) *
          sum(0..N) (\k. norm(coeff k
             (poly_pow complex_ring (psi:(1->num)->complex) i)) * x pow k)`
        THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[COMPLEX_POWSER_NORMSUM_MUL_LE]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_SIMP_TAC[COMPLEX_POWSER_NORMSUM_POS] THEN CONJ_TAC) THENL
   [(EXPAND_TAC "eb" THEN BETA_TAC THEN
          MP_TAC(ISPECL [`coeff i (h:(1->num)->((1->num)->complex))`;
                         `x:real`; `N:num`] COMPLEX_POLY_NORMSUM_LE) THEN
          ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC(REAL_ARITH
           `(y:real) <= z ==> a <= n + y ==> a <= n + z`) THEN
          GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[NORM_POS_LE]);
    (MATCH_MP_TAC REAL_LE_TRANS THEN
          EXISTS_TAC
           `sum(0..N) (\k. norm(coeff k (psi:(1->num)->complex)) * x pow k)
            pow i` THEN
          ASM_SIMP_TAC[COMPLEX_POWSER_NORMSUM_POW_LE] THEN
          MATCH_MP_TAC REAL_POW_LE2 THEN
          ASM_SIMP_TAC[COMPLEX_POWSER_NORMSUM_POS])]);
   ALL_TAC] THEN
  (EXISTS_TAC `rho:real` THEN EXISTS_TAC `(kk:real) + &1` THEN
  X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN `norm(coeff n (psi:(1->num)->complex)) * x pow n <= rho`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum(0..n) (\k. norm(coeff k (psi:(1->num)->complex)) * x pow k)` THEN
    ASM_SIMP_TAC[COMPLEX_POWSER_NORMSUM_COEFF_LE];
    ALL_TAC] THEN
  EXPAND_TAC "x" THEN REWRITE_TAC[REAL_POW_INV; GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_POW_LT]));;

let COMPLEX_POWSER_SEPARABLE_ANNIHILATOR = prove
 (`!(f:(1->num)->complex).
     algebraic_over
      (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I f
     ==> ?(q:(1->num)->((1->num)->complex)).
           q IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
           poly_extend
            (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
            (\v. f) q = poly_0 complex_ring /\
           ~(poly_extend
              (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
              (\v. f) (poly_deriv (poly_ring complex_ring (:1)) q) =
             poly_0 complex_ring)`,
  (GEN_TAC THEN REWRITE_TAC[algebraic_over] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING);
              CONJUNCT1(CONJUNCT2 POWSER_RING)] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring complex_ring (:1),powser_ring complex_ring (:1))
     (I:((1->num)->complex)->((1->num)->complex))` ASSUME_TAC THENL
   [REWRITE_TAC[I_DEF; POLY_RING_AS_SUBRING; RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(poly_ring complex_ring (:1)) /\
                ring_char(poly_ring complex_ring (:1)) = 0`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INTEGRAL_DOMAIN_POLY_RING; INTEGRAL_DOMAIN_COMPLEX_RING;
                RING_CHAR_POLY_RING; RING_CHAR_COMPLEX_RING];
    ALL_TAC]) THEN
  (DISCH_THEN(X_CHOOSE_THEN `p0:(1->num)->((1->num)->complex)`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?(n:num) (p:(1->num)->((1->num)->complex)).
     p IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
     ~(p = poly_0 (poly_ring complex_ring (:1))) /\
     poly_extend
      (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
      (\v. (f:(1->num)->complex)) p = poly_0 complex_ring /\
     poly_deg (poly_ring complex_ring (:1)) p = n`
  MP_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`poly_deg (poly_ring complex_ring (:1))
         (p0:(1->num)->((1->num)->complex))`;
      `p0:(1->num)->((1->num)->complex)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `q:(1->num)->((1->num)->complex)` STRIP_ASSUME_TAC)
    (LABEL_TAC "min"))) THEN
  EXISTS_TAC `q:(1->num)->((1->num)->complex)` THEN ASM_REWRITE_TAC[]) THEN
  (SUBGOAL_THEN `ring_polynomial (poly_ring complex_ring (:1))
          (q:(1->num)->((1->num)->complex))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!m. (q:(1->num)->((1->num)->complex)) m IN
                    ring_carrier(poly_ring complex_ring (:1))`
   ASSUME_TAC THENL
   [UNDISCH_TAC `ring_polynomial (poly_ring complex_ring (:1))
          (q:(1->num)->((1->num)->complex))` THEN
    REWRITE_TAC[ring_polynomial; ring_powerseries] THEN MESON_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`poly_ring complex_ring (:1)`;
         `q:(1->num)->((1->num)->complex)`] POLY_DEG_EQ_0_ALT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun qc ->
      SUBGOAL_THEN `(q:(1->num)->((1->num)->complex)) monomial_1 =
                    poly_0 complex_ring` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`poly_ring complex_ring (:1)`;
          `powser_ring complex_ring (:1)`;
          `I:((1->num)->complex)->((1->num)->complex)`;
          `\v:1. (f:(1->num)->complex)`;
          `(q:(1->num)->((1->num)->complex)) monomial_1`]
          POLY_EXTEND_CONST) THEN
        ASM_REWRITE_TAC[I_THM; GSYM qc] THEN MESON_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `~(q:(1->num)->((1->num)->complex) =
                     poly_0 (poly_ring complex_ring (:1)))` THEN
      REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [qc] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `poly_0 complex_ring:(1->num)->complex =
                    ring_0(poly_ring complex_ring (:1))` SUBST1_TAC THENL
       [REWRITE_TAC[POLY_RING]; REWRITE_TAC[POLY_CONST_0]]);
    ALL_TAC]) THEN
  (DISCH_TAC THEN
  USE_THEN "min" (MP_TAC o SPEC `(n:num) - 1`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  EXISTS_TAC `poly_deriv (poly_ring complex_ring (:1))
                (q:(1->num)->((1->num)->complex))` THEN
  ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC POLY_DERIV_NONZERO_CHAR0 THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC;
    ASM_SIMP_TAC[POLY_DEG_DERIV]]));;

let COMPLEX_POLY_EXTEND_IN_POLY_RING = prove
 (`!(q:(1->num)->((1->num)->complex)) (p:(1->num)->complex).
     q IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
     p IN ring_carrier(poly_ring complex_ring (:1))
     ==> poly_extend
          (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
          (\v. p) q IN ring_carrier(poly_ring complex_ring (:1))`,
  (REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring complex_ring (:1)`;
    `powser_ring complex_ring (:1)`;
    `{g:(1->num)->complex | ring_polynomial complex_ring g /\
                            poly_vars complex_ring g SUBSET (:1)}`;
    `I:((1->num)->complex)->((1->num)->complex)`; `(:1)`;
    `\v:1. (p:(1->num)->complex)`;
    `q:(1->num)->((1->num)->complex)`] POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
  REWRITE_TAC[GSYM POLY_RING_AS_SUBRING] THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; IN_UNIV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[POLY_EXTEND]));;

let COMPLEX_POWSER_POLY_TAYLOR = prove
 (`!(q:(1->num)->((1->num)->complex)) (p:(1->num)->complex)
   (t:(1->num)->complex).
   q IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
   p IN ring_carrier(poly_ring complex_ring (:1)) /\
   t IN ring_carrier(poly_ring complex_ring (:1))
   ==> ?(w:(1->num)->((1->num)->complex)).
        w IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
        !(y:(1->num)->complex).
         poly_extend
          (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
          (\v. poly_add complex_ring p (poly_mul complex_ring t y)) q =
         poly_add complex_ring
          (poly_add complex_ring
            (poly_extend
              (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
              (\v. p) q)
            (poly_mul complex_ring
              (poly_extend
                (poly_ring complex_ring (:1),powser_ring complex_ring (:1))
                I (\v. p) (poly_deriv (poly_ring complex_ring (:1)) q))
              (poly_mul complex_ring t y)))
          (poly_mul complex_ring
            (poly_mul complex_ring (poly_mul complex_ring t y)
                                   (poly_mul complex_ring t y))
            (poly_extend
              (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
              (\v. y) w))`,
  (REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring complex_ring (:1),powser_ring complex_ring (:1))
     (I:((1->num)->complex)->((1->num)->complex))` ASSUME_TAC THENL
   [REWRITE_TAC[I_DEF; POLY_RING_AS_SUBRING; RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:(1->num)->complex.
      ring_homomorphism
       (poly_ring (poly_ring complex_ring (:1)) (:1),
        powser_ring complex_ring (:1))
       (poly_extend
         (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
         (\v:1. y))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[COMPLEX_POWSER_RING_CARRIER];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL
   [`poly_ring (poly_ring complex_ring (:1)) (:1)`;
    `(poly_const (poly_ring complex_ring (:1)):
       ((1->num)->complex)->((1->num)->((1->num)->complex))) o
     (q:(1->num)->((1->num)->complex))`;
    `poly_const (poly_ring complex_ring (:1)) (p:(1->num)->complex):
       (1->num)->((1->num)->complex)`;
    `poly_mul (poly_ring complex_ring (:1))
      (poly_const (poly_ring complex_ring (:1)) (t:(1->num)->complex))
      (poly_var (poly_ring complex_ring (:1)) one)`] POLY_EVALUATE_TAYLOR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `poly_ring complex_ring (:1)` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring complex_ring (:1)` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
      REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
      MATCH_MP_TAC RING_POLYNOMIAL_MUL THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR]];
    DISCH_THEN(X_CHOOSE_THEN `w:(1->num)->((1->num)->complex)`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tay")))]) THEN
  (EXISTS_TAC `w:(1->num)->((1->num)->complex)` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:(1->num)->complex` THEN
  USE_THEN "tay" (MP_TAC o AP_TERM
   `poly_extend (poly_ring complex_ring (:1),powser_ring complex_ring (:1))
      I (\v:1. (y:(1->num)->complex))`)) THEN
  (REMOVE_THEN "tay" (K ALL_TAC) THEN
  ABBREV_TAC `qf = (poly_const (poly_ring complex_ring (:1)):
       ((1->num)->complex)->((1->num)->((1->num)->complex))) o
     (q:(1->num)->((1->num)->complex))` THEN
  ABBREV_TAC `ka = poly_const (poly_ring complex_ring (:1))
       (p:(1->num)->complex):(1->num)->((1->num)->complex)` THEN
  ABBREV_TAC `kh = poly_mul (poly_ring complex_ring (:1))
      (poly_const (poly_ring complex_ring (:1)) (t:(1->num)->complex))
      (poly_var (poly_ring complex_ring (:1)) one)` THEN
  SUBGOAL_THEN
   `(ka:(1->num)->((1->num)->complex)) IN
      ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
    (kh:(1->num)->((1->num)->complex)) IN
      ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ka"; "kh"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring complex_ring (:1)` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
      REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
      MATCH_MP_TAC RING_POLYNOMIAL_MUL THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR]];
    ALL_TAC]) THEN
  (FIRST_X_ASSUM(ASSUME_TAC o SPEC `y:(1->num)->complex`) THEN
  SUBGOAL_THEN
   `ring_add (poly_ring (poly_ring complex_ring (:1)) (:1))
     (poly_evaluate (poly_ring (poly_ring complex_ring (:1)) (:1))
       (qf:(1->num)->((1->num)->((1->num)->complex))) (\v:1. ka))
     (ring_mul (poly_ring (poly_ring complex_ring (:1)) (:1))
       (poly_evaluate (poly_ring (poly_ring complex_ring (:1)) (:1))
         (poly_deriv (poly_ring (poly_ring complex_ring (:1)) (:1)) qf)
         (\v:1. ka)) kh)
    IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
    ring_mul (poly_ring (poly_ring complex_ring (:1)) (:1))
     (ring_mul (poly_ring (poly_ring complex_ring (:1)) (:1)) kh kh)
     (w:(1->num)->((1->num)->complex))
    IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL ORELSE
           CONJ_TAC) THEN
    ASM_REWRITE_TAC[POLY_EVALUATE];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring (poly_ring complex_ring (:1)) (:1),
      powser_ring complex_ring (:1))
     (poly_extend
       (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
       (\v:1. (y:(1->num)->complex)))`
   (fun th -> LABEL_TAC "ha" (MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
              LABEL_TAC "hm" (MATCH_MP RING_HOMOMORPHISM_MUL th)) THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `poly_extend
     (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
     (\v:1. (y:(1->num)->complex)) ka = p`
   (LABEL_TAC "e1") THENL
   [EXPAND_TAC "ka" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_CONST o lhand o snd) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `poly_extend
     (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
     (\v:1. (y:(1->num)->complex)) kh = poly_mul complex_ring t y`
   (LABEL_TAC "e2") THENL
   [EXPAND_TAC "kh" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_MUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR;
                      COMPLEX_POWSER_RING_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR; I_THM;
                 COMPLEX_POWSER_RING_CARRIER] THEN
    REWRITE_TAC[POWSER_RING];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `poly_extend
     (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
     (\v:1. (y:(1->num)->complex))
     (ring_add (poly_ring (poly_ring complex_ring (:1)) (:1)) ka kh) =
    poly_add complex_ring p (poly_mul complex_ring t y)`
   (LABEL_TAC "e3") THENL
   [ASM_SIMP_TAC[] THEN REWRITE_TAC[POWSER_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(r:(1->num)->((1->num)->complex)) (c:(1->num)->((1->num)->complex)).
      r IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
      c IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1))
      ==> poly_extend
           (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
           (\v:1. (y:(1->num)->complex))
           (poly_evaluate (poly_ring (poly_ring complex_ring (:1)) (:1))
             ((poly_const (poly_ring complex_ring (:1)):
                ((1->num)->complex)->((1->num)->((1->num)->complex))) o r)
             (\v:1. c)) =
          poly_extend
           (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
           (\v:1. poly_extend
                   (poly_ring complex_ring (:1),powser_ring complex_ring (:1))
                   I (\v:1. y) c) r`
   (LABEL_TAC "comp") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[poly_evaluate] THEN
    MP_TAC(ISPECL
     [`poly_ring (poly_ring complex_ring (:1)) (:1)`;
      `poly_ring (poly_ring complex_ring (:1)) (:1)`;
      `powser_ring complex_ring (:1)`;
      `I:((1->num)->((1->num)->complex))->((1->num)->((1->num)->complex))`;
      `(:1)`; `\v:1. (c:(1->num)->((1->num)->complex))`;
      `poly_extend
        (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
        (\v:1. (y:(1->num)->complex))`;
      `(poly_const (poly_ring complex_ring (:1)):
         ((1->num)->complex)->((1->num)->((1->num)->complex))) o
       (r:(1->num)->((1->num)->complex))`]
     POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; SUBSET; FORALL_IN_IMAGE;
                      IN_UNIV] THEN
      MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `poly_ring complex_ring (:1)` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[I_O_ID] THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `poly_extend
       (poly_ring complex_ring (:1),powser_ring complex_ring (:1))
       (poly_extend
         (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
         (\v:1. (y:(1->num)->complex)) o
        (poly_const (poly_ring complex_ring (:1)):
          ((1->num)->complex)->((1->num)->((1->num)->complex))))
       (poly_extend
         (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
         (\v:1. y) o (\v:1. (c:(1->num)->((1->num)->complex))))
       (r:(1->num)->((1->num)->complex))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC POLY_EXTEND_COMPOSE_COEFFS THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
      MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:1)` THEN
      ASM_SIMP_TAC[o_THM; I_THM; POLY_EXTEND_CONST;
                   COMPLEX_POWSER_RING_CARRIER]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `poly_deriv (poly_ring (poly_ring complex_ring (:1)) (:1))
     (qf:(1->num)->((1->num)->((1->num)->complex))) =
    (poly_const (poly_ring complex_ring (:1)):
       ((1->num)->complex)->((1->num)->((1->num)->complex))) o
    poly_deriv (poly_ring complex_ring (:1))
     (q:(1->num)->((1->num)->complex))`
   (LABEL_TAC "dv") THENL
   [EXPAND_TAC "qf" THEN MATCH_MP_TAC POLY_DERIV_HOMOMORPHIC_IMAGE THEN
    REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST] THEN
    UNDISCH_TAC
     `(q:(1->num)->((1->num)->complex)) IN
      ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1))` THEN
    REWRITE_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deriv (poly_ring complex_ring (:1))
     (q:(1->num)->((1->num)->complex)) IN
    ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1))`
   (LABEL_TAC "din") THENL
   [MATCH_MP_TAC POLY_DERIV_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `poly_extend
     (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
     (\v:1. (y:(1->num)->complex))
     (poly_evaluate (poly_ring (poly_ring complex_ring (:1)) (:1))
       (qf:(1->num)->((1->num)->((1->num)->complex)))
       (\v:1. ring_add (poly_ring (poly_ring complex_ring (:1)) (:1))
                ka kh)) =
    poly_extend
     (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
     (\v:1. poly_add complex_ring p (poly_mul complex_ring t y)) q`
   (LABEL_TAC "c1") THENL
   [EXPAND_TAC "qf" THEN
    USE_THEN "comp" (fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "e3" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend
     (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
     (\v:1. (y:(1->num)->complex))
     (poly_evaluate (poly_ring (poly_ring complex_ring (:1)) (:1))
       (qf:(1->num)->((1->num)->((1->num)->complex))) (\v:1. ka)) =
    poly_extend
     (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
     (\v:1. (p:(1->num)->complex)) q`
   (LABEL_TAC "c2") THENL
   [EXPAND_TAC "qf" THEN
    USE_THEN "comp" (fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "e1" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend
     (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
     (\v:1. (y:(1->num)->complex))
     (poly_evaluate (poly_ring (poly_ring complex_ring (:1)) (:1))
       (poly_deriv (poly_ring (poly_ring complex_ring (:1)) (:1))
         (qf:(1->num)->((1->num)->((1->num)->complex)))) (\v:1. ka)) =
    poly_extend
     (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
     (\v:1. (p:(1->num)->complex))
     (poly_deriv (poly_ring complex_ring (:1)) q)`
   (LABEL_TAC "c3") THENL
   [USE_THEN "dv" SUBST1_TAC THEN
    USE_THEN "comp" (fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "e1" (fun th -> REWRITE_TAC[th]);
    ALL_TAC]) THEN
  (ASM_SIMP_TAC[RING_MUL; RING_ADD; POLY_EVALUATE] THEN
  REWRITE_TAC[POWSER_RING]));;

let COMPLEX_POWSER_TRUNC_TAIL = prove
 (`!(f:(1->num)->complex) (k:num).
     (\m:1->num. if m one < k then f m else Cx(&0))
     IN ring_carrier(poly_ring complex_ring (:1)) /\
     f = poly_add complex_ring
          (\m:1->num. if m one < k then f m else Cx(&0))
          (poly_mul complex_ring
            (poly_pow complex_ring (poly_var complex_ring one) k)
            (\m:1->num. f (\v:1. m v + k)))`,
  (REPEAT GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV; ring_polynomial] THEN
    REWRITE_TAC[COMPLEX_POWSER_RING_CARRIER] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (\i:num. (\v:1. i)) {i:num | i < k}` THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `mm:1->num` THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_TAC THEN
    EXISTS_TAC `(mm:1->num) one` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM];
    ALL_TAC]) THEN
  (GEN_REWRITE_TAC I [GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[COEFF_POLY_ADD] THEN
  MP_TAC(ISPECL [`complex_ring`;
    `\m:1->num. (f:(1->num)->complex) (\v:1. m v + k)`;
    `one`; `k:num`; `d:num`] COEFF_POLY_VARPOW_MUL) THEN
  REWRITE_TAC[COMPLEX_POWSER_RING_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[coeff; COMPLEX_RING_CLAUSES] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_ADD_RID] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  UNDISCH_TAC `~((d:num) < k)` THEN ARITH_TAC));;

let COMPLEX_POLY_TAIL_IN_POLY_RING = prove
 (`!(f:(1->num)->complex) (k:num).
     f IN ring_carrier(poly_ring complex_ring (:1))
     ==> (\m:1->num. f (\v:1. m v + k))
         IN ring_carrier(poly_ring complex_ring (:1))`,
  (REPEAT GEN_TAC THEN
  REWRITE_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV; ring_polynomial] THEN
  REWRITE_TAC[COMPLEX_POWSER_RING_CARRIER] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\m:1->num. (\v:1. m v + k)`;
     `{m:1->num | ~((f:(1->num)->complex) m = ring_0 complex_ring)}`]
     FINITE_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; EQ_ADD_RCANCEL] THEN MESON_TAC[];
    DISCH_THEN ACCEPT_TAC]));;

let COMPLEX_POWSER_PREPARED_TAIL = prove
 (`!(f:(1->num)->complex) (q:(1->num)->((1->num)->complex)).
     q IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
     poly_extend
      (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
      (\v. f) q = poly_0 complex_ring /\
     ~(poly_extend
        (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
        (\v. f) (poly_deriv (poly_ring complex_ring (:1)) q) =
       poly_0 complex_ring)
     ==> ?(m:num) (psi:(1->num)->complex) (c0:(1->num)->complex)
          (h:(1->num)->((1->num)->complex)).
           (!n. coeff (n + m) f = coeff n psi) /\
           c0 IN ring_carrier(poly_ring complex_ring (:1)) /\
           h IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
           psi =
           poly_add complex_ring c0
            (poly_mul complex_ring (poly_var complex_ring one)
              (poly_extend
                (poly_ring complex_ring (:1),powser_ring complex_ring (:1))
                I (\v. psi) h))`,
  let an7_r1 = prove
   (`!(b:(1->num)->complex) (b2:(1->num)->complex) (x:(1->num)->complex)
      (s:(1->num)->complex) (w2:(1->num)->complex).
       poly_add complex_ring
        (poly_add complex_ring b
          (poly_mul complex_ring b2 (poly_mul complex_ring x s)))
        (poly_mul complex_ring
          (poly_mul complex_ring (poly_mul complex_ring x s)
                                 (poly_mul complex_ring x s)) w2) =
       poly_add complex_ring b
        (poly_mul complex_ring x
          (poly_add complex_ring (poly_mul complex_ring b2 s)
            (poly_mul complex_ring
              (poly_mul complex_ring s (poly_mul complex_ring x s)) w2)))`,
    MP_TAC(ISPEC `powser_ring complex_ring (:1)` (RING_RULE
     `!(r:A ring) b b2 x s w2.
        ring_add r (ring_add r b (ring_mul r b2 (ring_mul r x s)))
         (ring_mul r (ring_mul r (ring_mul r x s) (ring_mul r x s)) w2) =
        ring_add r b (ring_mul r x (ring_add r (ring_mul r b2 s)
         (ring_mul r (ring_mul r s (ring_mul r x s)) w2)))`)) THEN
    REWRITE_TAC[COMPLEX_POWSER_RING_CARRIER] THEN REWRITE_TAC[POWSER_RING]) in
  let an7_r3 = prove
   (`!(qa:(1->num)->complex) (bt:(1->num)->complex) (s:(1->num)->complex)
      (x:(1->num)->complex) (y:(1->num)->complex) (wq:(1->num)->complex).
       poly_add complex_ring
        (poly_add complex_ring qa
          (poly_mul complex_ring (poly_mul complex_ring x bt)
            (poly_mul complex_ring (poly_mul complex_ring x y) s)))
        (poly_mul complex_ring
          (poly_mul complex_ring
            (poly_mul complex_ring (poly_mul complex_ring x y) s)
            (poly_mul complex_ring (poly_mul complex_ring x y) s)) wq) =
       poly_0 complex_ring
       ==> qa = poly_mul complex_ring
                 (poly_mul complex_ring x (poly_mul complex_ring x y))
                 (poly_neg complex_ring
                   (poly_add complex_ring (poly_mul complex_ring bt s)
                     (poly_mul complex_ring y
                       (poly_mul complex_ring (poly_mul complex_ring s s)
                         wq))))`,
    MP_TAC(ISPEC `powser_ring complex_ring (:1)` (RING_RULE
     `!(r:A ring) qa bt s x y wq.
        ring_add r
         (ring_add r qa (ring_mul r (ring_mul r x bt)
                                    (ring_mul r (ring_mul r x y) s)))
         (ring_mul r (ring_mul r (ring_mul r (ring_mul r x y) s)
                                 (ring_mul r (ring_mul r x y) s)) wq) =
        ring_0 r
        ==> qa = ring_mul r (ring_mul r x (ring_mul r x y))
                  (ring_neg r (ring_add r (ring_mul r bt s)
                    (ring_mul r y (ring_mul r (ring_mul r s s) wq))))`)) THEN
    REWRITE_TAC[COMPLEX_POWSER_RING_CARRIER] THEN REWRITE_TAC[POWSER_RING]) in
  let an7_r5 = prove
   (`!(ivc:(1->num)->complex) (b0c:(1->num)->complex) (bt:(1->num)->complex)
      (bt1:(1->num)->complex) (s:(1->num)->complex) (y:(1->num)->complex)
      (wq:(1->num)->complex).
       poly_mul complex_ring ivc b0c = poly_1 complex_ring /\
       bt = poly_add complex_ring b0c (poly_mul complex_ring y bt1)
       ==> s = poly_add complex_ring
                (poly_mul complex_ring (poly_neg complex_ring ivc)
                  (poly_neg complex_ring
                    (poly_add complex_ring (poly_mul complex_ring bt s)
                      (poly_mul complex_ring y
                        (poly_mul complex_ring (poly_mul complex_ring s s)
                          wq)))))
                (poly_mul complex_ring y
                  (poly_mul complex_ring (poly_neg complex_ring ivc)
                    (poly_add complex_ring (poly_mul complex_ring bt1 s)
                      (poly_mul complex_ring (poly_mul complex_ring s s)
                        wq))))`,
    MP_TAC(ISPEC `powser_ring complex_ring (:1)` (RING_RULE
     `!(r:A ring) ivc b0c bt bt1 s y wq.
        ring_mul r ivc b0c = ring_1 r /\
        bt = ring_add r b0c (ring_mul r y bt1)
        ==> s = ring_add r
                 (ring_mul r (ring_neg r ivc)
                   (ring_neg r (ring_add r (ring_mul r bt s)
                     (ring_mul r y (ring_mul r (ring_mul r s s) wq)))))
                 (ring_mul r y (ring_mul r (ring_neg r ivc)
                   (ring_add r (ring_mul r bt1 s)
                     (ring_mul r (ring_mul r s s) wq))))`)) THEN
    REWRITE_TAC[COMPLEX_POWSER_RING_CARRIER] THEN REWRITE_TAC[POWSER_RING]) in
  let an7_r6 = prove
   (`!z. ~(z = Cx(&0))
         ==> (poly_mul complex_ring (poly_const complex_ring (inv z))
               (poly_const complex_ring z):(1->num)->complex) =
             poly_1 complex_ring`,
    REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [GSYM FUN_EQ_COEFF] THEN
    X_GEN_TAC `d:num` THEN
    SIMP_TAC[COEFF_POLY_LMUL; COEFF_POLY_CONST; COEFF_POLY_1;
             COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_POWSER_RING_CARRIER] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_LINV; COMPLEX_MUL_RZERO]) in
  (REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. poly_pow complex_ring (poly_var complex_ring one) k IN
        ring_carrier(poly_ring complex_ring (:1))` (LABEL_TAC "xin") THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
    MATCH_MP_TAC RING_POLYNOMIAL_POW THEN REWRITE_TAC[RING_POLYNOMIAL_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deriv (poly_ring complex_ring (:1))
     (q:(1->num)->((1->num)->complex)) IN
    ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1))`
   (LABEL_TAC "din") THENL
   [MATCH_MP_TAC POLY_DERIV_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `?a. ~(coeff a (poly_extend
          (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
          (\v:1. (f:(1->num)->complex))
          (poly_deriv (poly_ring complex_ring (:1))
            (q:(1->num)->((1->num)->complex)))) = Cx(&0)) /\
        !n. (n:num) < a ==>
            coeff n (poly_extend
             (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
             (\v:1. f) (poly_deriv (poly_ring complex_ring (:1)) q)) =
            Cx(&0)`
   STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_POLY_0; COMPLEX_RING_CLAUSES;
                NOT_FORALL_THM] THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN MESON_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`f:(1->num)->complex`; `(a:num) + 1`]
    COMPLEX_POWSER_TRUNC_TAIL) THEN
  ABBREV_TAC `p = (\m:1->num. if m one < (a:num) + 1
                              then (f:(1->num)->complex) m else Cx(&0))` THEN
  ABBREV_TAC `psi = (\m:1->num. (f:(1->num)->complex)
                                  (\v:1. m v + (a:num) + 1))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun ff ->
    MP_TAC(ISPECL [`q:(1->num)->((1->num)->complex)`; `p:(1->num)->complex`;
      `poly_pow complex_ring (poly_var complex_ring one) ((a:num) + 1)`]
      COMPLEX_POWSER_POLY_TAYLOR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:(1->num)->((1->num)->complex)`
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `psi:(1->num)->complex`))) THEN
    MP_TAC(ISPECL [`poly_deriv (poly_ring complex_ring (:1))
                     (q:(1->num)->((1->num)->complex))`;
      `p:(1->num)->complex`;
      `poly_pow complex_ring (poly_var complex_ring one) ((a:num) + 1)`]
      COMPLEX_POWSER_POLY_TAYLOR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w2:(1->num)->((1->num)->complex)`
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `psi:(1->num)->complex`))) THEN
    REWRITE_TAC[GSYM ff])) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `qa = poly_extend
    (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
    (\v:1. (p:(1->num)->complex)) (q:(1->num)->((1->num)->complex))` THEN
  ABBREV_TAC `qb2 = poly_extend
    (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
    (\v:1. (p:(1->num)->complex))
    (poly_deriv (poly_ring complex_ring (:1))
      (poly_deriv (poly_ring complex_ring (:1))
        (q:(1->num)->((1->num)->complex))))` THEN
  ABBREV_TAC `qb = poly_extend
    (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
    (\v:1. (p:(1->num)->complex))
    (poly_deriv (poly_ring complex_ring (:1))
      (q:(1->num)->((1->num)->complex)))` THEN
  ABBREV_TAC `wq = poly_extend
    (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
    (\v:1. (psi:(1->num)->complex)) (w:(1->num)->((1->num)->complex))` THEN
  ABBREV_TAC `wq2 = poly_extend
    (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
    (\v:1. (psi:(1->num)->complex)) (w2:(1->num)->((1->num)->complex))` THEN
  DISCH_THEN(LABEL_TAC "tb") THEN DISCH_THEN(LABEL_TAC "ta" o SYM)) THEN
  (SUBGOAL_THEN
   `!n. (n:num) < a + 1
        ==> coeff n (poly_extend
              (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
              (\v:1. (f:(1->num)->complex))
              (poly_deriv (poly_ring complex_ring (:1))
                (q:(1->num)->((1->num)->complex)))) =
            coeff n (qb:(1->num)->complex)`
   (LABEL_TAC "db") THENL
   [USE_THEN "tb" SUBST1_TAC THEN REWRITE_TAC[an7_r1] THEN
    SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_VARPOW_MUL;
             COMPLEX_POWSER_RING_CARRIER] THEN
    SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. (n:num) < a ==> coeff n (qb:(1->num)->complex) = Cx(&0)) /\
    ~(coeff a (qb:(1->num)->complex) = Cx(&0))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      USE_THEN "db" (MP_TAC o SPEC `n:num`) THEN
      ANTS_TAC THENL [UNDISCH_TAC `(n:num) < a` THEN ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `(n:num) < a` THEN SPEC_TAC(`n:num`,`n:num`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "db" (MP_TAC o SPEC `a:num`) THEN
      REWRITE_TAC[ARITH_RULE `(a:num) < a + 1`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(qb:(1->num)->complex) IN ring_carrier(poly_ring complex_ring (:1))`
   ASSUME_TAC THENL
   [EXPAND_TAC "qb" THEN MATCH_MP_TAC COMPLEX_POLY_EXTEND_IN_POLY_RING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `bta = (\m:1->num. (qb:(1->num)->complex) (\v:1. m v + a))` THEN
  SUBGOAL_THEN `!n. coeff n (bta:(1->num)->complex) = coeff (n + a) qb`
   (LABEL_TAC "cv") THENL
   [EXPAND_TAC "bta" THEN REWRITE_TAC[coeff]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(bta:(1->num)->complex) IN ring_carrier(poly_ring complex_ring (:1))`
   ASSUME_TAC THENL
   [EXPAND_TAC "bta" THEN MATCH_MP_TAC COMPLEX_POLY_TAIL_IN_POLY_RING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(coeff 0 (bta:(1->num)->complex) = Cx(&0))` ASSUME_TAC THENL
   [USE_THEN "cv" (fun th -> REWRITE_TAC[th; ADD_CLAUSES]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qb = poly_mul complex_ring
          (poly_pow complex_ring (poly_var complex_ring one) a)
          (bta:(1->num)->complex)` (LABEL_TAC "bv") THENL
   [GEN_REWRITE_TAC I [GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `d:num` THEN
    SIMP_TAC[COEFF_POLY_VARPOW_MUL; COMPLEX_POWSER_RING_CARRIER] THEN
    COND_CASES_TAC THENL
     [REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
      UNDISCH_TAC `(d:num) < a` THEN SPEC_TAC(`d:num`,`n:num`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cv" (fun th -> REWRITE_TAC[th]) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `~((d:num) < a)` THEN ARITH_TAC];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(qa:(1->num)->complex) IN ring_carrier(poly_ring complex_ring (:1))`
   ASSUME_TAC THENL
   [EXPAND_TAC "qa" THEN MATCH_MP_TAC COMPLEX_POLY_EXTEND_IN_POLY_RING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_pow complex_ring (poly_var complex_ring one) ((a:num) + 1) =
    poly_mul complex_ring
     (poly_pow complex_ring (poly_var complex_ring one) a)
     (poly_var complex_ring one)` (LABEL_TAC "xp1") THENL
   [REWRITE_TAC[poly_pow] THEN
    SIMP_TAC[RING_POW_ADD; RING_POW_1; COMPLEX_POWSER_RING_CARRIER] THEN
    REWRITE_TAC[POWSER_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul complex_ring
     (poly_pow complex_ring (poly_var complex_ring one) a)
     (poly_mul complex_ring
       (poly_pow complex_ring (poly_var complex_ring one) a)
       (poly_var complex_ring one)) =
    poly_pow complex_ring (poly_var complex_ring one) ((a:num) + a + 1)`
   (LABEL_TAC "xpn") THENL
   [REWRITE_TAC[poly_pow] THEN
    SIMP_TAC[RING_POW_ADD; RING_POW_1; COMPLEX_POWSER_RING_CARRIER] THEN
    REWRITE_TAC[POWSER_RING];
    ALL_TAC] THEN
  ABBREV_TAC
   `gq = poly_neg complex_ring
          (poly_add complex_ring
            (poly_mul complex_ring (bta:(1->num)->complex)
              (psi:(1->num)->complex))
            (poly_mul complex_ring (poly_var complex_ring one)
              (poly_mul complex_ring (poly_mul complex_ring psi psi)
                (wq:(1->num)->complex))))` THEN
  SUBGOAL_THEN
   `qa = poly_mul complex_ring
          (poly_pow complex_ring (poly_var complex_ring one) ((a:num) + a + 1))
          (gq:(1->num)->complex)` (LABEL_TAC "qg") THENL
   [EXPAND_TAC "gq" THEN USE_THEN "xpn" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC an7_r3 THEN USE_THEN "ta" MP_TAC THEN
    USE_THEN "bv" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "xp1" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(gq:(1->num)->complex) IN ring_carrier(poly_ring complex_ring (:1))`
   ASSUME_TAC THENL
   [SUBGOAL_THEN
     `gq = (\m:1->num. (qa:(1->num)->complex) (\v:1. m v + a + a + 1))`
     SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `d:num` THEN
      SUBGOAL_THEN
       `coeff d (\m:1->num. (qa:(1->num)->complex) (\v:1. m v + a + a + 1)) =
        coeff (d + a + a + 1) qa` SUBST1_TAC THENL
       [REWRITE_TAC[coeff]; ALL_TAC] THEN
      USE_THEN "qg" SUBST1_TAC THEN
      SIMP_TAC[COEFF_POLY_VARPOW_MUL; COMPLEX_POWSER_RING_CARRIER;
               ARITH_RULE `~((d:num) + a + a + 1 < a + a + 1)`; ADD_SUB];
      MATCH_MP_TAC COMPLEX_POLY_TAIL_IN_POLY_RING THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC]) THEN
  (ABBREV_TAC
   `bt1 = (\m:1->num. (bta:(1->num)->complex) (\v:1. m v + 1))` THEN
  SUBGOAL_THEN
   `(bt1:(1->num)->complex) IN ring_carrier(poly_ring complex_ring (:1))`
   ASSUME_TAC THENL
   [EXPAND_TAC "bt1" THEN MATCH_MP_TAC COMPLEX_POLY_TAIL_IN_POLY_RING THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_add complex_ring
     (poly_const complex_ring (coeff 0 (bta:(1->num)->complex)))
     (poly_mul complex_ring (poly_var complex_ring one) bt1) = bta`
   (LABEL_TAC "bt") THENL
   [GEN_REWRITE_TAC I [GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `d:num` THEN
    SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_CONST; COEFF_POLY_VAR_MUL;
             COMPLEX_POWSER_RING_CARRIER] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_ADD_RID];
      REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_ADD_LID] THEN
      EXPAND_TAC "bt1" THEN REWRITE_TAC[coeff] THEN
      AP_TERM_TAC THEN ABS_TAC THEN
      UNDISCH_TAC `~((d:num) = 0)` THEN ARITH_TAC];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `poly_neg complex_ring
     (poly_const complex_ring (inv(coeff 0 (bta:(1->num)->complex))))
    IN ring_carrier(poly_ring complex_ring (:1))` (LABEL_TAC "niv") THENL
   [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN MATCH_MP_TAC RING_POLYNOMIAL_NEG THEN
    REWRITE_TAC[RING_POLYNOMIAL_CONST; COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:(1->num)->complex. c IN ring_carrier(poly_ring complex_ring (:1))
      ==> poly_const (poly_ring complex_ring (:1)) c IN
          ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1))`
   (LABEL_TAC "kc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring complex_ring (:1)` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_var (poly_ring complex_ring (:1)) one IN
    ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1))`
   (LABEL_TAC "yin") THENL
   [REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring complex_ring (:1),powser_ring complex_ring (:1))
     (I:((1->num)->complex)->((1->num)->complex))` (LABEL_TAC "ih") THENL
   [REWRITE_TAC[I_DEF; POLY_RING_AS_SUBRING; RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring (poly_ring complex_ring (:1)) (:1),
      powser_ring complex_ring (:1))
     (poly_extend
       (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I
       (\v:1. (psi:(1->num)->complex)))`
   (fun th -> LABEL_TAC "ha" (MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
              LABEL_TAC "hm" (MATCH_MP RING_HOMOMORPHISM_MUL th)) THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    USE_THEN "ih" (fun th -> REWRITE_TAC[th; COMPLEX_POWSER_RING_CARRIER]);
    ALL_TAC]) THEN
  (EXISTS_TAC `(a:num) + 1` THEN EXISTS_TAC `psi:(1->num)->complex` THEN
  EXISTS_TAC
   `poly_mul complex_ring
     (poly_neg complex_ring
       (poly_const complex_ring (inv(coeff 0 (bta:(1->num)->complex)))))
     (gq:(1->num)->complex)` THEN
  EXISTS_TAC
   `ring_mul (poly_ring (poly_ring complex_ring (:1)) (:1))
     (poly_const (poly_ring complex_ring (:1))
       (poly_neg complex_ring
         (poly_const complex_ring (inv(coeff 0 (bta:(1->num)->complex))))))
     (ring_add (poly_ring (poly_ring complex_ring (:1)) (:1))
       (ring_mul (poly_ring (poly_ring complex_ring (:1)) (:1))
         (poly_const (poly_ring complex_ring (:1)) (bt1:(1->num)->complex))
         (poly_var (poly_ring complex_ring (:1)) one))
       (ring_mul (poly_ring (poly_ring complex_ring (:1)) (:1))
         (ring_mul (poly_ring (poly_ring complex_ring (:1)) (:1))
           (poly_var (poly_ring complex_ring (:1)) one)
           (poly_var (poly_ring complex_ring (:1)) one))
         (w:(1->num)->((1->num)->complex))))` THEN
  REPEAT CONJ_TAC) THENL
  [(EXPAND_TAC "psi" THEN REWRITE_TAC[coeff]);
   (REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
  MATCH_MP_TAC RING_POLYNOMIAL_MUL THEN
  REWRITE_TAC[RING_POLYNOMIAL] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
   (REPEAT(MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL ORELSE
         CONJ_TAC) THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN USE_THEN "kc" MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);
   (SUBGOAL_THEN
   `ring_homomorphism
     (poly_ring complex_ring (:1),powser_ring complex_ring (:1))
     (I:((1->num)->complex)->((1->num)->complex)) /\
    poly_neg complex_ring
     (poly_const complex_ring (inv(coeff 0 (bta:(1->num)->complex))))
    IN ring_carrier(poly_ring complex_ring (:1)) /\
    (bt1:(1->num)->complex) IN ring_carrier(poly_ring complex_ring (:1)) /\
    poly_var (poly_ring complex_ring (:1)) one
    IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
    (w:(1->num)->((1->num)->complex))
    IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
    poly_const (poly_ring complex_ring (:1)) bt1
    IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
    poly_const (poly_ring complex_ring (:1))
     (poly_neg complex_ring
       (poly_const complex_ring (inv(coeff 0 (bta:(1->num)->complex)))))
    IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
    ring_mul (poly_ring (poly_ring complex_ring (:1)) (:1))
     (poly_const (poly_ring complex_ring (:1)) bt1)
     (poly_var (poly_ring complex_ring (:1)) one)
    IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
    ring_mul (poly_ring (poly_ring complex_ring (:1)) (:1))
     (poly_var (poly_ring complex_ring (:1)) one)
     (poly_var (poly_ring complex_ring (:1)) one)
    IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
    ring_mul (poly_ring (poly_ring complex_ring (:1)) (:1))
     (ring_mul (poly_ring (poly_ring complex_ring (:1)) (:1))
       (poly_var (poly_ring complex_ring (:1)) one)
       (poly_var (poly_ring complex_ring (:1)) one)) w
    IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1)) /\
    ring_add (poly_ring (poly_ring complex_ring (:1)) (:1))
     (ring_mul (poly_ring (poly_ring complex_ring (:1)) (:1))
       (poly_const (poly_ring complex_ring (:1)) bt1)
       (poly_var (poly_ring complex_ring (:1)) one))
     (ring_mul (poly_ring (poly_ring complex_ring (:1)) (:1))
       (ring_mul (poly_ring (poly_ring complex_ring (:1)) (:1))
         (poly_var (poly_ring complex_ring (:1)) one)
         (poly_var (poly_ring complex_ring (:1)) one)) w)
    IN ring_carrier(poly_ring (poly_ring complex_ring (:1)) (:1))`
   MP_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL) THEN
           CONJ_TAC) THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "kc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[IMP_CONJ]] THEN
  USE_THEN "ha" (fun ha -> USE_THEN "hm" (fun hm ->
    SIMP_TAC[ha; hm; POLY_EXTEND_CONST; POLY_EXTEND_VAR; I_THM;
             COMPLEX_POWSER_RING_CARRIER])) THEN
  REPEAT DISCH_TAC THEN REWRITE_TAC[POWSER_RING] THEN
  EXPAND_TAC "gq" THEN EXPAND_TAC "wq") THEN
   (MATCH_MP_TAC an7_r5 THEN
  EXISTS_TAC `poly_const complex_ring (coeff 0 (bta:(1->num)->complex)):
                (1->num)->complex` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC an7_r6 THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "bt" (ACCEPT_TAC o SYM)])]);;

let COMPLEX_POWSER_COEFF_BOUND_SHIFT = prove
 (`!(f:(1->num)->complex) (psi:(1->num)->complex) (m:num)
   (c1:real) (r1:real).
     (!n. coeff (n + m) f = coeff n psi) /\
     (!n. norm(coeff n psi) <= c1 * r1 pow n)
     ==> ?(c:real) (d:real). !n. norm(coeff n f) <= c * d pow n`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sh") (LABEL_TAC "bd")) THEN
  EXISTS_TAC
   `sum(0..m) (\i. norm(coeff i (f:(1->num)->complex))) + abs(c1:real)` THEN
  EXISTS_TAC `max (abs(r1:real)) (&1)` THEN X_GEN_TAC `n:num` THEN
  ABBREV_TAC `ssum = sum(0..m) (\i. norm(coeff i (f:(1->num)->complex)))` THEN
  ABBREV_TAC `dmax = max (abs(r1:real)) (&1)`) THEN
  (SUBGOAL_THEN `&0 <= (ssum:real)` ASSUME_TAC THENL
   [EXPAND_TAC "ssum" THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
    REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs(r1:real) /\ abs r1 <= dmax /\ &1 <= dmax`
   STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dmax" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= (dmax:real) pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (ASM_CASES_TAC `(n:num) <= m` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `ssum:real` THEN CONJ_TAC THENL
     [EXPAND_TAC "ssum" THEN
      MP_TAC(ISPECL [`\i. norm(coeff i (f:(1->num)->complex))`;
                     `sum(0..m) (\i. norm(coeff i (f:(1->num)->complex)))`;
                     `0..m`] SUM_POS_BOUND) THEN
      REWRITE_TAC[FINITE_NUMSEG; NORM_POS_LE; REAL_LE_REFL] THEN
      DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[IN_NUMSEG; LE_0];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `((ssum:real) + abs(c1:real)) * &1` THEN CONJ_TAC THENL
       [UNDISCH_TAC `&0 <= (ssum:real)` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `&0 <= (ssum:real)` THEN REAL_ARITH_TAC]];
    ALL_TAC]) THEN
  (USE_THEN "sh" (MP_TAC o SPEC `(n:num) - m`) THEN
  SUBGOAL_THEN `((n:num) - m) + m = n` SUBST1_TAC THENL
   [UNDISCH_TAC `~((n:num) <= m)` THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "bd" (MP_TAC o SPEC `(n:num) - m`) THEN
  MATCH_MP_TAC(REAL_ARITH `(b:real) <= c ==> a <= b ==> a <= c`)) THEN
  (MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs(c1:real) * (dmax:real) pow ((n:num) - m)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs((c1:real) * (r1:real) pow ((n:num) - m))` THEN
    CONJ_TAC THENL [REWRITE_TAC[REAL_ABS_LE]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs(c1:real) * (dmax:real) pow n` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN
    UNDISCH_TAC `&0 <= (ssum:real)` THEN
    UNDISCH_TAC `&1 <= (dmax:real) pow n` THEN REAL_ARITH_TAC]));;

let COMPLEX_POWSER_ALGEBRAIC_COEFF_BOUND = prove
 (`!(f:(1->num)->complex).
        algebraic_over
         (poly_ring complex_ring (:1),powser_ring complex_ring (:1)) I f
        ==> ?(c:real) (d:real). !n. norm(coeff n f) <= c * d pow n`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_POWSER_SEPARABLE_ANNIHILATOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->((1->num)->complex)`
    (MP_TAC o MATCH_MP COMPLEX_POWSER_PREPARED_TAIL)) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `psi:(1->num)->complex`
   (X_CHOOSE_THEN `c0:(1->num)->complex`
    (X_CHOOSE_THEN `h:(1->num)->((1->num)->complex)`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (MP_TAC o MATCH_MP COMPLEX_POWSER_MAJORANT)))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `r1:real` ASSUME_TAC)) THEN
  MATCH_MP_TAC COMPLEX_POWSER_COEFF_BOUND_SHIFT THEN
  MAP_EVERY EXISTS_TAC
   [`psi:(1->num)->complex`; `m:num`; `c1:real`; `r1:real`] THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
