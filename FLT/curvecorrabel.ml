(* ========================================================================= *)
(* For a correspondence (phi,psi) from the function field l of a curve over  *)
(* the complex numbers to the function field l' of another curve and a place *)
(* p of l, there is a ball around cmap p p on which the Abel-Jacobi map of   *)
(* the divisor correspondence of the point u, minus its value at p, is       *)
(* congruent modulo the period lattice to the integral Psi of the            *)
(* differential correspondence (trace along phi of the pullback along psi)   *)
(* from cmap p p to u (CURVE_ABEL_JACOBI_DIV_CORRESPONDENCE_LOCAL). Divisor  *)
(* correspondence = pushforward along psi of the pullback along phi. Helpers *)
(* are local lets.                                                           *)
(* For the n x n matrix S of the differential correspondence on regular      *)
(* differentials b, u |-> \j. vsum {i | i < n} (\i. u i * S i j) preserves   *)
(* the period lattice, and for a degree-0 divisor D the Abel-Jacobi map of   *)
(* the divisor correspondence of D minus the image under it of the           *)
(* Abel-Jacobi map of D lies in the lattice                                  *)
(* (CURVE_ABEL_JACOBI_DIV_CORRESPONDENCE_MATRIX).                            *)
(* ========================================================================= *)

needs "Multivariate/complex_field.ml";;
needs "FLT/curveperiods.ml";;
needs "FLT/curvebcreduction.ml";;
needs "FLT/curveconstdiff.ml";;
needs "FLT/curvecorrdiff.ml";;
needs "Multivariate/metric_lemmas.ml";;

let CURVE_ABEL_JACOBI_DIV_CORRESPONDENCE_LOCAL =
  let an192_order1 = prove
   (`!(f:complex->complex) z.
          f analytic_on {z} /\ ~(complex_derivative f z = Cx(&0))
          ==> analytic_order (\u. f u - f z) z = 1`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `((\u. (f:complex->complex) u - f z) has_complex_derivative
                   (complex_derivative f z - Cx(&0))) (at z)` MP_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST;
        HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      ASM_MESON_TAC[ANALYTIC_ON_IMP_DIFFERENTIABLE_AT; IN_SING]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
    SUBGOAL_THEN `higher_complex_derivative 0 (\u. (f:complex->complex) u - f
      z) z = Cx(&0) /\
                  higher_complex_derivative 1 (\u. f u - f z) z =
                    complex_derivative f z`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[num_CONV `1`; higher_complex_derivative;
       COMPLEX_SUB_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `(\u. (f:complex->complex) u - f z) analytic_on {z}`
      ASSUME_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_SUB THEN ASM_REWRITE_TAC[ANALYTIC_ON_CONST];
       ALL_TAC] THEN
    SUBGOAL_THEN `?n. ~(higher_complex_derivative n (\u. (f:complex->complex) u
      - f z) z =
                        Cx(&0))` ASSUME_TAC THENL
     [EXISTS_TAC `1` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[analytic_order] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MINIMAL]) THEN
    ABBREV_TAC `k = minimal n. ~(higher_complex_derivative n (\u.
      (f:complex->complex) u - f z) z =
                                 Cx(&0))` THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `k = 0` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `1 < k` THENL [ASM_MESON_TAC[]; ASM_ARITH_TAC]) in
  let an209_offc = prove
   (`!(c0:complex) r1 (R:complex->complex) (cW:complex) rW (RW:complex->complex)
      zeta a.
       &0 < r1 /\
       (!x y. x IN ball(c0,r1) /\ y IN ball(c0,r1) /\ R x = R y ==> x = y) /\
       R c0 = Cx(&0) /\ RW holomorphic_on ball(cW,rW) /\ RW cW = Cx(&0) /\
       (!u. u IN ball(cW,rW) /\ ~(u = cW)
            ==> ~(complex_derivative RW u = Cx(&0))) /\
       zeta IN ball(c0,r1) /\ ~(zeta = c0) /\ a IN ball(cW,rW) /\ RW a = R zeta
       ==> ~(a = cW) /\ ~(complex_derivative RW a = Cx(&0)) /\
           analytic_order (\z. RW z - R zeta) a = 1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(a:complex = cW)` ASSUME_TAC THENL
     [ASM_MESON_TAC[CENTRE_IN_BALL]; ALL_TAC] THEN
    SUBGOAL_THEN `~(complex_derivative (RW:complex->complex) a = Cx(&0))`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\z. (RW:complex->complex) z - R(zeta:complex)) =
                  (\z. RW z - RW a)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC an192_order1 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `ball(cW:complex,rW)` THEN
    ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_BALL; SING_SUBSET]) in
  let an202_gsimp = prove
   (`!(Zp:D->bool) (Zf:D->complex->bool) (c:D->complex) (r:D->real)
      (RR:D->complex->complex) (P:D->num->complex->complex) R' t (i:num).
       FINITE Zp /\
       (!W. W IN Zp
            ==> &0 < r W /\ RR W analytic_on cball(c W,r W) /\
                P W i analytic_on cball(c W,r W) /\
                (!w. w IN sphere(c W,r W) ==> ~(RR W w = t)) /\
                FINITE (Zf W) /\
                (!a. a IN Zf W <=> a IN ball(c W,r W) /\ RR W a = t) /\
                (!a. a IN Zf W ==> ~(complex_derivative (RR W) a = Cx(&0))))
       ==> vsum Zp (\W. (path_integral (circlepath(c W,r W))
                          (\w. complex_derivative (P W i) w / (RR W w - t)) *
                         R') / (Cx(&2) * Cx(pi) * ii)) =
           vsum Zp (\W. vsum (Zf W)
                     (\a. complex_derivative (P W i) a /
                          complex_derivative (RR W) a)) * R'`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `W:D` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `W:D`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`(RR:D->complex->complex) W`;
      `complex_derivative ((P:D->num->complex->complex) W i)`;
      `(c:D->complex) W`; `t:complex`; `(r:D->real) W`;
      `(Zf:D->complex->bool) W`] PATH_INTEGRAL_CIRCLEPATH_DIV_SUB_SIMPLE_ZEROS)
        THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ANALYTIC_COMPLEX_DERIVATIVE]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC CX_2PII_NZ THEN CONV_TAC COMPLEX_FIELD) in
  let an204_ratio = prove
   (`!(Psi:complex->complex) (RR:complex->complex) (e:complex) (R':complex)
     (a:complex) (k:complex).
       (Psi has_complex_derivative (e * R')) (at a) /\
       (RR has_complex_derivative R') (at a) /\ ~(R' = Cx(&0))
       ==> complex_derivative (\z. Psi z - k) a / complex_derivative RR a = e`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `((\z. (Psi:complex->complex) z - k) has_complex_derivative
                   (e * R' - Cx(&0))) (at a)` MP_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
      ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST; ETA_AX];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_SUB_RZERO] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
    ASM_SIMP_TAC[COMPLEX_FIELD `~(r = Cx(&0)) ==> (e * r) / r = e`]) in
  let an204_lder = prove
   (`!(Zp:D->bool) (Zf:D->complex->bool) (c:D->complex) (r:D->real)
      (RR:D->complex->complex) (P:D->num->complex->complex)
      (Q:D->complex->complex) (k:D->complex) (e:D->complex->complex) R' t
        (i:num).
       FINITE Zp /\
       (!W. W IN Zp
            ==> &0 < r W /\ RR W analytic_on cball(c W,r W) /\
                P W i analytic_on cball(c W,r W) /\
                (!w. w IN sphere(c W,r W) ==> ~(RR W w = t)) /\
                FINITE (Zf W) /\
                (!a. a IN Zf W <=> a IN ball(c W,r W) /\ RR W a = t) /\
                (!a. a IN Zf W ==> ~(complex_derivative (RR W) a = Cx(&0))) /\
                (!z. P W i z = Q W z - k W) /\
                (!a. a IN Zf W
                     ==> (Q W has_complex_derivative
                          (e W a * complex_derivative (RR W) a)) (at a)))
       ==> vsum Zp (\W. (path_integral (circlepath(c W,r W))
                          (\w. complex_derivative (P W i) w / (RR W w - t)) *
                         R') / (Cx(&2) * Cx(pi) * ii)) =
           vsum Zp (\W. vsum (Zf W) (e W)) * R'`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Zp:D->bool`; `Zf:D->complex->bool`; `c:D->complex`;
                   `r:D->real`; `RR:D->complex->complex`;
                   `P:D->num->complex->complex`; `R':complex`; `t:complex`;
                   `i:num`] an202_gsimp) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `W:D` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `W:D`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
      THEN
    SUBGOAL_THEN `P (W:D) (i:num) = (\z. (Q:D->complex->complex) W z - k W)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    MATCH_MP_TAC an204_ratio THEN
    EXISTS_TAC `complex_derivative ((RR:D->complex->complex) W) a` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[ETA_AX];
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC ANALYTIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `cball((c:D->complex) W,r W)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] BALL_SUBSET_CBALL) THEN
      ASM_MESON_TAC[];
      ASM_SIMP_TAC[]]) in
  let an202_gder = prove
   (`!(Zp:D->bool) (c:D->complex) (r:D->real) (RR:D->complex->complex)
      (P:D->num->complex->complex) (R:complex->complex) R' z0 (i:num).
       FINITE Zp /\ (R has_complex_derivative R') (at z0) /\
       (!W. W IN Zp
            ==> &0 < r W /\ RR W analytic_on sphere(c W,r W) /\
                P W i analytic_on sphere(c W,r W) /\
                (!w. w IN sphere(c W,r W) ==> ~(RR W w = R z0)))
       ==> ((\z. vsum Zp (\W. path_integral (circlepath(c W,r W))
                               (\w. (P W i w * complex_derivative (RR W) w) /
                                    (RR W w - R z)) /
                              (Cx(&2) * Cx(pi) * ii)))
            has_complex_derivative
            vsum Zp (\W. (path_integral (circlepath(c W,r W))
                           (\w. complex_derivative (P W i) w / (RR W w - R z0))
                             *
                          R') / (Cx(&2) * Cx(pi) * ii))) (at z0)`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `W:D` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `W:D`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CDIV_AT THEN
    MP_TAC(ISPECL [`R:complex->complex`;
      `\t. path_integral (circlepath((c:D->complex) W,(r:D->real) W))
            (\w. ((P:D->num->complex->complex) W i w *
                  complex_derivative ((RR:D->complex->complex) W) w) /
                 (RR W w - t))`;
      `R':complex`;
      `path_integral (circlepath((c:D->complex) W,(r:D->real) W))
         (\w. complex_derivative ((P:D->num->complex->complex) W i) w /
              ((RR:D->complex->complex) W w - R(z0:complex)))`;
      `z0:complex`] COMPLEX_DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_PATH_INTEGRAL_CIRCLEPATH_DIV_SUB THEN
    ASM_REWRITE_TAC[]) in
  let an205_gtder = prove
   (`!(Zp:D->bool) (Zf:D->complex->bool) (c:D->complex) (r:D->real)
      (RR:D->complex->complex) (P:D->num->complex->complex)
      (Q:D->complex->complex) (k:D->complex) (e:D->complex->complex)
      (R:complex->complex) R' zeta X (i:num).
       FINITE Zp /\ (R has_complex_derivative R') (at zeta) /\
       (!W. W IN Zp
            ==> &0 < r W /\ RR W analytic_on cball(c W,r W) /\
                P W i analytic_on cball(c W,r W) /\
                (!w. w IN sphere(c W,r W) ==> ~(RR W w = R zeta)) /\
                FINITE (Zf W) /\
                (!a. a IN Zf W <=> a IN ball(c W,r W) /\ RR W a = R zeta) /\
                (!a. a IN Zf W ==> ~(complex_derivative (RR W) a = Cx(&0))) /\
                (!z. P W i z = Q W z - k W) /\
                (!a. a IN Zf W
                     ==> (Q W has_complex_derivative
                          (e W a * complex_derivative (RR W) a)) (at a))) /\
       vsum Zp (\W. vsum (Zf W) (e W)) * R' = X
       ==> ((\z. vsum Zp (\W. path_integral (circlepath(c W,r W))
                               (\w. (P W i w * complex_derivative (RR W) w) /
                                    (RR W w - R z)) /
                              (Cx(&2) * Cx(pi) * ii)))
            has_complex_derivative X) (at zeta)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> SUBST1_TAC(SYM th)) THEN
    MP_TAC(ISPECL [`Zp:D->bool`; `Zf:D->complex->bool`; `c:D->complex`;
                   `r:D->real`; `RR:D->complex->complex`;
                   `P:D->num->complex->complex`; `Q:D->complex->complex`;
                   `k:D->complex`; `e:D->complex->complex`; `R':complex`;
                   `(R:complex->complex) zeta`; `i:num`] an204_lder) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC an202_gder THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `W:D` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `W:D`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
    EXISTS_TAC `cball((c:D->complex) W,r W)` THEN
    ASM_REWRITE_TAC[SPHERE_SUBSET_CBALL]) in
  let an210_gtz = prove
   (`!(Z:D->bool) (Zf:D->complex->bool) (c:D->complex) (rho:D->real)
      (RR:D->complex->complex) (P:D->num->complex->complex)
      (Q:D->complex->complex) (k:D->complex) (e:D->complex->complex)
      (R:complex->complex) c0 r1 eps zeta X (i:num).
       FINITE Z /\ &0 < r1 /\ R analytic_on ball(c0,r1) /\ R c0 = Cx(&0) /\
       (!x y. x IN ball(c0,r1) /\ y IN ball(c0,r1) /\ R x = R y ==> x = y) /\
       zeta IN ball(c0,r1) /\ ~(zeta = c0) /\ norm(R zeta) < eps /\
       (!W u. W IN Z /\ u IN sphere(c W,rho W / &2) ==> eps <= norm(RR W u)) /\
       (!W. W IN Z
            ==> &0 < rho W /\ RR W holomorphic_on ball(c W,rho W) /\
                RR W (c W) = Cx(&0) /\
                (!u. u IN ball(c W,rho W) /\ ~(u = c W)
                     ==> ~(complex_derivative (RR W) u = Cx(&0))) /\
                P W i holomorphic_on ball(c W,rho W) /\
                (!z. P W i z = Q W z - k W) /\
                (!u. u IN ball(c W,rho W) /\ ~(u = c W)
                     ==> (Q W has_complex_derivative
                          (e W u * complex_derivative (RR W) u)) (at u)) /\
                FINITE (Zf W) /\
                Zf W = {a | a IN ball(c W,rho W / &2) /\ RR W a = R zeta}) /\
       vsum Z (\W. vsum (Zf W) (e W)) * complex_derivative R zeta = X
       ==> ((\z. vsum Z (\W. path_integral (circlepath(c W,rho W / &2))
                              (\w. (P W i w * complex_derivative (RR W) w) /
                                   (RR W w - R z)) /
                             (Cx(&2) * Cx(pi) * ii)))
            has_complex_derivative X) (at zeta)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Z:D->bool`; `Zf:D->complex->bool`; `c:D->complex`;
                   `\W:D. rho W / &2`; `RR:D->complex->complex`;
                   `P:D->num->complex->complex`; `Q:D->complex->complex`;
                   `k:D->complex`; `e:D->complex->complex`;
                     `R:complex->complex`;
                   `complex_derivative R zeta`; `zeta:complex`; `X:complex`;
                   `i:num`] an205_gtder) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      ASM_MESON_TAC[ANALYTIC_ON_IMP_DIFFERENTIABLE_AT];
      ALL_TAC] THEN
    X_GEN_TAC `W:D` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `W:D`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
      THEN
    SUBGOAL_THEN
     `!a. a IN (Zf:D->complex->bool) W
          ==> a IN ball((c:D->complex) W,rho W) /\ ~(a = c W) /\
              ~(complex_derivative ((RR:D->complex->complex) W) a = Cx(&0))`
    ASSUME_TAC THENL
     [X_GEN_TAC `a:complex` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC
       THEN
      SUBGOAL_THEN `a IN ball((c:D->complex) W,rho W)` ASSUME_TAC THENL
       [UNDISCH_TAC `a IN ball((c:D->complex) W,rho(W:D) / &2)` THEN
        REWRITE_TAC[IN_BALL] THEN UNDISCH_TAC `&0 < rho(W:D)` THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`c0:complex`; `r1:real`; `R:complex->complex`;
                     `(c:D->complex) W`; `rho(W:D):real`;
                     `(RR:D->complex->complex) W`; `zeta:complex`; `a:complex`]
             an209_offc) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `cball((c:D->complex) W,rho(W:D) / &2) SUBSET ball(c W,rho W)`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_CBALL; IN_BALL] THEN GEN_TAC THEN
      UNDISCH_TAC `&0 < rho(W:D)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `&0 < rho(W:D)` THEN REAL_ARITH_TAC;
      REWRITE_TAC[ANALYTIC_ON_HOLOMORPHIC] THEN
      EXISTS_TAC `ball((c:D->complex) W,rho(W:D))` THEN
      ASM_REWRITE_TAC[OPEN_BALL];
      REWRITE_TAC[ANALYTIC_ON_HOLOMORPHIC] THEN
      EXISTS_TAC `ball((c:D->complex) W,rho(W:D))` THEN
      ASM_REWRITE_TAC[OPEN_BALL];
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      UNDISCH_TAC `!W u. W IN Z /\ u IN sphere((c:D->complex) W,rho W / &2)
                         ==> eps <= norm((RR:D->complex->complex) W u)` THEN
      DISCH_THEN(MP_TAC o SPECL [`W:D`; `w:complex`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `eps <= norm((RR:D->complex->complex) W w)` THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_ELIM_THM];
      X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
      UNDISCH_TAC `!a. a IN (Zf:D->complex->bool) W
          ==> a IN ball((c:D->complex) W,rho W) /\ ~(a = c W) /\
              ~(complex_derivative ((RR:D->complex->complex) W) a = Cx(&0))`
                THEN
      DISCH_THEN(MP_TAC o SPEC `a:complex`) THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
      UNDISCH_TAC `!a. a IN (Zf:D->complex->bool) W
          ==> a IN ball((c:D->complex) W,rho W) /\ ~(a = c W) /\
              ~(complex_derivative ((RR:D->complex->complex) W) a = Cx(&0))`
                THEN
      DISCH_THEN(MP_TAC o SPEC `a:complex`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      UNDISCH_TAC `!u. u IN ball((c:D->complex) W,rho W) /\ ~(u = c W)
                       ==> ((Q:D->complex->complex) W has_complex_derivative
                            ((e:D->complex->complex) W u *
                             complex_derivative ((RR:D->complex->complex) W) u))
                           (at u)` THEN
      DISCH_THEN(MP_TAC o SPEC `a:complex`) THEN ASM_REWRITE_TAC[]]) in
  let an209_dfin = prove
   (`!(l:B ring) (h:complex->B) (l':C ring) (f:B->C) (v:B->bool)
      (Z:(C->bool)->bool) (D:(C->bool)->complex->bool)
      (cinv':(C->bool)->complex->(C->bool)).
       field_extension (complex_ring,l) h /\ finite_extension (l,l') f /\
       curve_place (complex_ring,l) h v /\
       {w | curve_place (complex_ring,l') (f o h) w /\
            (!y. y IN ring_carrier l ==> (f y IN w <=> y IN v))} =
       UNIONS {IMAGE (cinv' W) (D W) | W IN Z} /\
       (!W1 W2 a1 a2. W1 IN Z /\ W2 IN Z /\ a1 IN D W1 /\ a2 IN D W2 /\
                      cinv' W1 a1 = cinv' W2 a2
                      ==> W1 = W2 /\ a1 = a2)
       ==> !W. W IN Z ==> FINITE (D W)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `W:C->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE (IMAGE ((cinv':(C->bool)->complex->(C->bool)) W)
                                ((D:(C->bool)->complex->bool) W))` MP_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{w | curve_place (complex_ring,l') ((f:B->C) o
        (h:complex->B)) w /\
                       (!y. y IN ring_carrier l ==> (f y IN w <=> y IN v))}`
                         THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_PLACE_RESTRICT_FIBER_FINITE THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(SET_RULE `(x:A->bool) IN s ==> x SUBSET UNIONS s`) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]];
      MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC FINITE_IMAGE_INJ_EQ THEN
      ASM_MESON_TAC[]]) in
  let an192_ordsig = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv p r1 zeta.
       field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\ complex_manifold (tp,src,
         cmap,cinv) /\
       hausdorff_space tp /\ curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
       curve_place (complex_ring,l) h p /\
       ball(cmap p p,r1) SUBSET IMAGE (cmap p) (src p) /\
       (!z. z IN ball(cmap p p,r1) ==> curve_uniformizer l p IN cinv p z) /\
       (\z. curve_eval (complex_ring,l) h (cinv p z) (curve_uniformizer l p))
         analytic_on ball(cmap p p,r1) /\
       curve_eval (complex_ring,l) h (cinv p (cmap p p)) (curve_uniformizer l
         p) = Cx(&0) /\
       (!z. z IN ball(cmap p p,r1)
            ==> ~(complex_derivative
                   (\z. curve_eval (complex_ring,l) h (cinv p z)
                     (curve_uniformizer l p)) z =
                  Cx(&0))) /\
       zeta IN ball(cmap p p,r1)
       ==> cinv p zeta IN src p /\ cmap p (cinv p zeta) = zeta /\
           curve_place (complex_ring,l) h (cinv p zeta) /\
           curve_ord l (cinv p zeta)
            (ring_sub l (curve_uniformizer l p)
              (h (curve_eval (complex_ring,l) h (cinv p zeta)
                (curve_uniformizer l p)))) = &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `p:B->bool`]
      CURVE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(curve_uniformizer l (p:B->bool) = ring_0 l)` ASSUME_TAC
      THENL
     [DISCH_TAC THEN UNDISCH_TAC `curve_ord l (p:B->bool) (curve_uniformizer l
       p) = &1` THEN
      ASM_REWRITE_TAC[curve_ord; INT_OF_NUM_EQ; ARITH_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `!a. (h:complex->B) a IN ring_carrier l` ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP
       FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
        COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:complex->B) (Cx(&0)) = ring_0 l` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
       RING_HOMOMORPHISM_0) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; COMPLEX_RING_CLAUSES];
        ALL_TAC] THEN
    SUBGOAL_THEN `(p:B->bool) IN topspace tp` ASSUME_TAC THENL
     [UNDISCH_TAC `curve_complex_charts l (h:complex->B) (tp,src,cmap,cinv)`
       THEN
      ASM_SIMP_TAC[curve_complex_charts; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `(p:B->bool) IN src p` ASSUME_TAC THENL
     [UNDISCH_TAC `curve_complex_charts l (h:complex->B) (tp,src,cmap,cinv)`
       THEN
      REWRITE_TAC[curve_complex_charts; complex_charted_space] THEN
        ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `partial_homeomorphism (tp:(B->bool)topology,euclidean:complex
      topology)
                           (src (p:B->bool),cmap p,cinv p)` MP_TAC THENL
     [UNDISCH_TAC `curve_complex_charts l (h:complex->B) (tp,src,cmap,cinv)`
       THEN
      REWRITE_TAC[curve_complex_charts; complex_charted_space] THEN
        ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[partial_homeomorphism; homeomorphic_maps; TOPSPACE_SUBTOPOLOGY;
      IN_INTER] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `cinv (p:B->bool) (cmap p p:complex) = p` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?w:B->bool. w IN src (p:B->bool) /\ (zeta:complex) = cmap p w`
      (X_CHOOSE_THEN `w:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
        THENL
     [ASM_MESON_TAC[SUBSET; IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `(w:B->bool) IN topspace tp` ASSUME_TAC THENL
     [ASM_MESON_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `cinv (p:B->bool) (cmap p (w:B->bool):complex) = w` ASSUME_TAC
      THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_place (complex_ring,l) (h:complex->B) w` ASSUME_TAC
      THENL
     [UNDISCH_TAC `(w:B->bool) IN topspace tp` THEN
      UNDISCH_TAC `curve_complex_charts l (h:complex->B) (tp,src,cmap,cinv)`
        THEN
      SIMP_TAC[curve_complex_charts; IN_ELIM_THM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `curve_uniformizer l (p:B->bool) IN w` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_sub l (curve_uniformizer l (p:B->bool))
                    ((h:complex->B) (curve_eval (complex_ring,l) h w
                      (curve_uniformizer l p))) =
                    ring_0 l)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
      MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `p:B->bool`;
        `curve_eval (complex_ring,l) (h:complex->B) w (curve_uniformizer l p)`]
          CURVE_EVAL_CONST) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `w:B->bool`;
      `curve_uniformizer l (p:B->bool)`;
      `curve_eval (complex_ring,l) (h:complex->B) w (curve_uniformizer l p)`]
      CURVE_COMPLEX_CHARTS_ORD_ANALYTIC_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[INT_OF_NUM_EQ] THEN
    MP_TAC(ISPECL [`\z:complex. curve_eval (complex_ring,l) (h:complex->B)
                         ((cinv:(B->bool)->complex->(B->bool)) p z)
                           (curve_uniformizer l p)`;
                   `(cmap:(B->bool)->(B->bool)->complex) p w`] an192_order1)
                     THEN
    ASM_SIMP_TAC[] THEN
    TRY(DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[ANALYTIC_ON_SUBSET;
      SING_SUBSET])) in
  let an203_trfib = prove
   (`!(l:B ring) (h:complex->B) (l':C ring) (f:B->C) (v:B->bool)
      (Z:(C->bool)->bool) (D:(C->bool)->complex->bool)
      (cinv':(C->bool)->complex->(C->bool)) (g:C).
       field_extension (complex_ring,l) h /\ finite_extension (l,l') f /\
       separable_extension (l,l') f /\
       curve_has_principal_divisors (complex_ring,l') (f o h) /\
       curve_place (complex_ring,l) h v /\
       curve_place_degree (complex_ring,l) h v = 1 /\
       (!w. curve_place (complex_ring,l') (f o h) w /\
            (!y. y IN ring_carrier l ==> (f y IN w <=> y IN v))
            ==> curve_place_degree (complex_ring,l') (f o h) w = 1) /\
       g IN ring_carrier l' /\ ~(g = ring_0 l') /\
       FINITE Z /\ (!W. W IN Z ==> FINITE (D W)) /\
       {w | curve_place (complex_ring,l') (f o h) w /\
            (!y. y IN ring_carrier l ==> (f y IN w <=> y IN v))} =
       UNIONS {IMAGE (cinv' W) (D W) | W IN Z} /\
       (!W1 W2 a1 a2. W1 IN Z /\ W2 IN Z /\ a1 IN D W1 /\ a2 IN D W2 /\
                      cinv' W1 a1 = cinv' W2 a2
                      ==> W1 = W2 /\ a1 = a2) /\
       (!W a. W IN Z /\ a IN D W
              ==> curve_ord l' (cinv' W a) g = &0 /\
                  ramification_index (subring_generated l v,
                                      subring_generated l' (cinv' W a)) f
                   {y | y IN cinv' W a /\
                        (y = ring_0 l' \/ ~(ring_inv l' y IN cinv' W a))} = 1)
       ==> curve_eval (complex_ring,l) h v (algebra_trace (l,l') f g) =
           vsum Z (\W. vsum (D W)
                        (\a. curve_eval (complex_ring,l') (f o h) (cinv' W a)
                          g))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!w. curve_place (complex_ring,l') ((f:B->C) o (h:complex->B)) w /\
          (!y. y IN ring_carrier l ==> (f y IN w <=> y IN v))
          ==> ?W a. W IN Z /\ a IN (D:(C->bool)->complex->bool) W /\
                    w = (cinv':(C->bool)->complex->(C->bool)) W a`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(w:C->bool) IN UNIONS {IMAGE ((cinv':(C->bool)->complex->(C->bool)) W)
                                     ((D:(C->bool)->complex->bool) W) | W IN Z}`
      MP_TAC THENL
       [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        REWRITE_TAC[IN_UNIONS; IN_ELIM_THM; LEFT_AND_EXISTS_THM;
                    LEFT_IMP_EXISTS_THM] THEN
        MAP_EVERY X_GEN_TAC [`t:(C->bool)->bool`; `W:C->bool`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
        ASM_REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `l':C ring`; `h:complex->B`;
                   `f:B->C`; `v:B->bool`; `g:C`] CURVE_EVAL_TRACE_FIBRE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:C->bool`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `{w | curve_place (complex_ring,l') ((f:B->C) o (h:complex->B)) w /\
           (!y. y IN ring_carrier l ==> (f y IN w <=> y IN v))} =
      IMAGE (\p. (cinv':(C->bool)->complex->(C->bool)) (FST p) (SND p))
            {W,a | W IN Z /\ a IN (D:(C->bool)->complex->bool) W}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM; FST; SND] THEN
      X_GEN_TAC `w:C->bool` THEN EQ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `w:C->bool`) THEN ASM_REWRITE_TAC[] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`W:C->bool`; `a:complex`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(fun th ->
        let c = concl th and w0 = `w:C->bool` in
        if is_eq c && lhand c = w0 then SUBST_ALL_TAC th
        else if is_eq c && rand c = w0 then SUBST_ALL_TAC(SYM th)
        else failwith "weq") THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
      EXISTS_TAC `IMAGE ((cinv':(C->bool)->complex->(C->bool)) W)
                        ((D:(C->bool)->complex->bool) W)` THEN
      REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
       [EXISTS_TAC `W:C->bool` THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `a:complex` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {W,a | W IN Z /\ a IN (D:(C->bool)->complex->bool) W}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
    ASM_SIMP_TAC[COMPLEX_RING_SUM; FINITE_IMAGE] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; FST; SND; PAIR_EQ] THEN
      ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`Z:(C->bool)->bool`; `D:(C->bool)->complex->bool`;
                   `\W a. curve_eval (complex_ring,l') ((f:B->C) o
                     (h:complex->B))
                            ((cinv':(C->bool)->complex->(C->bool)) W a) (g:C)`]
                  VSUM_VSUM_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o BETA_RULE) THEN
    MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; o_THM; FST; SND] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    MAP_EVERY X_GEN_TAC [`W:C->bool`; `a:complex`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_OF_NUM_1; COMPLEX_RING_CLAUSES; COMPLEX_MUL_LID]) in
  let an204_eval0 = prove
   (`!(l:B ring) (h:complex->B) (p:B->bool).
       field_extension (complex_ring,l) h /\ curve_place (complex_ring,l) h p
       ==> curve_eval (complex_ring,l) h p (ring_0 l) = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_0 l = (h:complex->B) (Cx(&0))` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
        RING_HOMOMORPHISM_0) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
        DISCH_THEN(ACCEPT_TAC o SYM)];
      MATCH_MP_TAC CURVE_EVAL_CONST THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]]) in
  let an204_trfib0 = prove
   (`!(l:B ring) (h:complex->B) (l':C ring) (f:B->C) (v:B->bool)
      (Z:(C->bool)->bool) (D:(C->bool)->complex->bool)
      (cinv':(C->bool)->complex->(C->bool)) (g:C).
       field_extension (complex_ring,l) h /\
       field_extension (complex_ring,l') (f o h) /\
       finite_extension (l,l') f /\ separable_extension (l,l') f /\
       curve_has_principal_divisors (complex_ring,l') (f o h) /\
       curve_place (complex_ring,l) h v /\
       curve_place_degree (complex_ring,l) h v = 1 /\
       (!w. curve_place (complex_ring,l') (f o h) w /\
            (!y. y IN ring_carrier l ==> (f y IN w <=> y IN v))
            ==> curve_place_degree (complex_ring,l') (f o h) w = 1) /\
       g IN ring_carrier l' /\ FINITE Z /\ (!W. W IN Z ==> FINITE (D W)) /\
       {w | curve_place (complex_ring,l') (f o h) w /\
            (!y. y IN ring_carrier l ==> (f y IN w <=> y IN v))} =
       UNIONS {IMAGE (cinv' W) (D W) | W IN Z} /\
       (!W1 W2 a1 a2. W1 IN Z /\ W2 IN Z /\ a1 IN D W1 /\ a2 IN D W2 /\
                      cinv' W1 a1 = cinv' W2 a2
                      ==> W1 = W2 /\ a1 = a2) /\
       (!W a. W IN Z /\ a IN D W
              ==> (~(g = ring_0 l') ==> curve_ord l' (cinv' W a) g = &0) /\
                  ramification_index
                   (subring_generated l v,subring_generated l' (cinv' W a)) f
                   {y | y IN cinv' W a /\
                        (y = ring_0 l' \/ ~(ring_inv l' y IN cinv' W a))} = 1)
       ==> curve_eval (complex_ring,l) h v (algebra_trace (l,l') f g) =
           vsum Z (\W. vsum (D W)
                    (\a. curve_eval (complex_ring,l') (f o h) (cinv' W a) g))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `g = ring_0 (l':C ring)` THENL
     [ALL_TAC;
      MATCH_MP_TAC an203_trfib THEN ASM_SIMP_TAC[] THEN FIRST_ASSUM ACCEPT_TAC]
        THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) f` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    ASM_SIMP_TAC[ALGEBRA_TRACE_0; FIELD_EXTENSION_IMP_HOMOMORPHISM;
      an204_eval0] THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `W:C->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `a:complex` THEN
    DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    MATCH_MP_TAC an204_eval0 THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(cinv':(C->bool)->complex->(C->bool)) W a IN
      UNIONS {IMAGE (cinv' W) (D W) | W IN Z}` MP_TAC THENL
     [REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
      EXISTS_TAC `IMAGE ((cinv':(C->bool)->complex->(C->bool)) W) (D W)` THEN
      CONJ_TAC THENL
       [EXISTS_TAC `W:C->bool` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th])
      THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]) in
  let an210_cinv = prove
   (`!(l':C ring) (k:complex->C) (tp':(C->bool)topology)
      (src':(C->bool)->(C->bool)->bool) (cmap':(C->bool)->(C->bool)->complex)
      (cinv':(C->bool)->complex->(C->bool)) (W:C->bool) (x:C->bool).
       curve_complex_charts l' k (tp',src',cmap',cinv') /\
       curve_place (complex_ring,l') k W /\ x IN src' W
       ==> cinv' W (cmap' W x) = x`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
                   `cmap':(C->bool)->(C->bool)->complex`;
                   `cinv':(C->bool)->complex->(C->bool)`; `W:C->bool`]
           COMPLEX_CHARTED_SPACE_CHART) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `curve_complex_charts (l':C ring) (k:complex->C)
                    (tp':(C->bool)topology,src':(C->bool)->(C->bool)->bool,
                     cmap':(C->bool)->(C->bool)->complex,
                     cinv':(C->bool)->complex->(C->bool))` THEN
      REWRITE_TAC[curve_complex_charts] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]]) in
  let an196_hordw = prove
   (`!(l:B ring) (h:complex->B) (l':C ring) (f:B->C)
      (tp':(C->bool)topology) (src':(C->bool)->(C->bool)->bool)
      (cmap':(C->bool)->(C->bool)->complex)
        (cinv':(C->bool)->complex->(C->bool))
      (v:B->bool) (W:C->bool) (w:C->bool) (s:B) (t:complex).
       field_extension (complex_ring,l) h /\ field_extension (l,l') f /\
       field_extension (complex_ring,l') (f o h) /\ curve_over (complex_ring,
         l') (f o h) /\
       curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
       complex_manifold (tp',src',cmap',cinv') /\ hausdorff_space tp' /\
       curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
       curve_place (complex_ring,l) h v /\
       curve_place (complex_ring,l') (f o h) W /\ curve_place (complex_ring,l')
         (f o h) w /\
       w IN src' W /\ (!y. y IN ring_carrier l ==> (f y IN w <=> y IN v)) /\
       s IN ring_carrier l /\ s IN v /\
       curve_ord l v (ring_sub l s (h t)) = &1
       ==> ~((\z. curve_eval (complex_ring,l') (f o h) (cinv' W z) (f s) - t)
         analytic_on
              {cmap' W w} /\
             eventually (\z. curve_eval (complex_ring,l') (f o h) (cinv' W z)
               (f s) - t = Cx(&0))
              (at (cmap' W w))) /\
           ramification_index (subring_generated l v,subring_generated l' w) f
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} =
           analytic_order (\z. curve_eval (complex_ring,l') (f o h) (cinv' W z)
             (f s) - t)
             (cmap' W w)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!a. (h:complex->B) a IN ring_carrier l` ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP
       FIELD_EXTENSION_IMP_HOMOMORPHISM o
        check (fun th -> concl th = `field_extension (complex_ring,l)
          (h:complex->B)`)) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
        COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_sub l (s:B) ((h:complex->B) t) = ring_0 l)` ASSUME_TAC
      THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `curve_ord l (v:B->bool) (ring_sub l (s:B) ((h:complex->B)
        t)) = &1` THEN
      ASM_REWRITE_TAC[curve_ord; INT_OF_NUM_EQ; ARITH_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_monomorphism (l,l') (f:B->C)` MP_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_extension] o
        check (fun th -> concl th = `field_extension (l,l') (f:B->C)`)) THEN
      SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:B->C) (ring_sub l s ((h:complex->B) t)) = ring_sub l' (f
      s) ((f o h) t)`
      ASSUME_TAC THENL
     [REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_SUB]; ALL_TAC]
       THEN
    SUBGOAL_THEN `~(ring_sub l' ((f:B->C) s) ((f o (h:complex->B)) t) = ring_0
      l')` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `f:B->C`] RING_HOMOMORPHISM_0)
       THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[RING_SUB; RING_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:B->C) s IN w` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]
      THEN
    SUBGOAL_THEN
     `curve_ord l' (w:C->bool) (ring_sub l' ((f:B->C) s) ((f o (h:complex->B))
       t)) =
      &(ramification_index (subring_generated l v,subring_generated l' w) f
          {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))})`
      ASSUME_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `l':C ring`; `h:complex->B`;
       `f:B->C`;
                     `v:B->bool`; `w:C->bool`; `ring_sub l (s:B)
                       ((h:complex->B) t)`]
        CURVE_ORD_RESTRICT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      ASM_REWRITE_TAC[INT_MUL_RID]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l':C ring`; `(f:B->C) o (h:complex->B)`;
      `tp':(C->bool)topology`;
                   `src':(C->bool)->(C->bool)->bool`;
                     `cmap':(C->bool)->(C->bool)->complex`;
                   `cinv':(C->bool)->complex->(C->bool)`; `W:C->bool`;
                     `w:C->bool`;
                   `(f:B->C) s`; `t:complex`]
                     CURVE_COMPLEX_CHARTS_ORD_ANALYTIC_ORDER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th] THEN MP_TAC(CONJUNCT2 th))
      THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ]) in
  let an196_hfiba = prove
   (`!(l:B ring) (h:complex->B) (l':C ring) (f:B->C)
      (tp':(C->bool)topology) (src':(C->bool)->(C->bool)->bool)
      (cmap':(C->bool)->(C->bool)->complex)
        (cinv':(C->bool)->complex->(C->bool))
      (v:B->bool) (W:C->bool) (w:C->bool) (s:B) (t:complex).
       field_extension (complex_ring,l) h /\ field_extension (l,l') f /\
       field_extension (complex_ring,l') (f o h) /\ curve_over (complex_ring,
         l') (f o h) /\
       curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
       complex_manifold (tp',src',cmap',cinv') /\ hausdorff_space tp' /\
       curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
       curve_place (complex_ring,l) h v /\
       curve_place (complex_ring,l') (f o h) W /\ curve_place (complex_ring,l')
         (f o h) w /\
       w IN src' W /\ (!y. y IN ring_carrier l ==> (f y IN w <=> y IN v)) /\
       s IN ring_carrier l /\ s IN v /\
       curve_ord l v (ring_sub l s (h t)) = &1
       ==> curve_eval (complex_ring,l') (f o h) (cinv' W (cmap' W w)) (f s) = t
         /\
           ramification_index (subring_generated l v,subring_generated l' w) f
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} =
           analytic_order (\z. curve_eval (complex_ring,l') (f o h) (cinv' W z)
             (f s) - t)
             (cmap' W w)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!(g:complex->complex) a. 0 < analytic_order g a ==> g a =
      Cx(&0)` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[analytic_order] THEN
      COND_CASES_TAC THEN REWRITE_TAC[LT_REFL] THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2) THEN GEN_REWRITE_TAC LAND_CONV
        [MINIMAL] THEN
      DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT2) THEN
      REWRITE_TAC[higher_complex_derivative] THEN MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `l':C ring`; `f:B->C`;
      `tp':(C->bool)topology`;
                   `src':(C->bool)->(C->bool)->bool`;
                     `cmap':(C->bool)->(C->bool)->complex`;
                   `cinv':(C->bool)->complex->(C->bool)`; `v:B->bool`;
                     `W:C->bool`; `w:C->bool`;
                   `s:B`; `t:complex`] an196_hordw) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `l':C ring`; `h:complex->B`;
      `f:B->C`;
                   `v:B->bool`; `w:C->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`\z. curve_eval (complex_ring,l') ((f:B->C) o (h:complex->B))
            ((cinv':(C->bool)->complex->(C->bool)) W z) (f s) - t`;
      `(cmap':(C->bool)->(C->bool)->complex) W w`]) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[COMPLEX_SUB_0]) in
  let an197_hfibaex = prove
   (`!(l:B ring) (h:complex->B) (l':C ring) (f:B->C)
      (tp':(C->bool)topology) (src':(C->bool)->(C->bool)->bool)
      (cmap':(C->bool)->(C->bool)->complex)
        (cinv':(C->bool)->complex->(C->bool))
      (Z:(C->bool)->bool) (rho:(C->bool)->real) (v:B->bool) (w:C->bool) (s:B)
        (t:complex).
       field_extension (complex_ring,l) h /\ field_extension (l,l') f /\
       field_extension (complex_ring,l') (f o h) /\ curve_over (complex_ring,
         l') (f o h) /\
       curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
       complex_manifold (tp',src',cmap',cinv') /\ hausdorff_space tp' /\
       curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
       (!W. W IN Z ==> curve_place (complex_ring,l') (f o h) W) /\
       curve_place (complex_ring,l) h v /\ curve_place (complex_ring,l') (f o
         h) w /\
       (!y. y IN ring_carrier l ==> (f y IN w <=> y IN v)) /\
       s IN ring_carrier l /\ s IN v /\ curve_ord l v (ring_sub l s (h t)) = &1
         /\
       w IN UNIONS {{x | x IN src' W /\ cmap' W x IN ball(cmap' W W,rho W /
         &2)} | W IN Z}
       ==> ?W. W IN Z /\ w IN src' W /\ cmap' W w IN ball(cmap' W W,rho W / &2)
         /\
               curve_eval (complex_ring,l') (f o h) (cinv' W (cmap' W w)) (f s)
                 = t /\
               ramification_index (subring_generated l v,subring_generated l'
                 w) f
                 {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} =
               analytic_order (\z. curve_eval (complex_ring,l') (f o h) (cinv'
                 W z) (f s) - t)
                 (cmap' W w)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `W:C->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `W:C->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `l':C ring`; `f:B->C`;
                   `tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
                   `cmap':(C->bool)->(C->bool)->complex`;
                   `cinv':(C->bool)->complex->(C->bool)`; `v:B->bool`;
                   `W:C->bool`; `w:C->bool`; `s:B`; `t:complex`] an196_hfiba)
                     THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; SIMP_TAC[]]) in
  let an198_ctx2 =
    [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
     `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
     `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `r1:real`; `l':C ring`;
       `f:B->C`;
     `tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
     `cmap':(C->bool)->(C->bool)->complex`;
       `cinv':(C->bool)->complex->(C->bool)`;
     `W:C->bool`; `(rho:(C->bool)->real) W`; `s:B`; `a:complex`;
       `zeta:complex`] in
  let an198_ctx3 =
    [`l:B ring`; `h:complex->B`; `l':C ring`; `f:B->C`; `tp':(C->bool)topology`;
     `src':(C->bool)->(C->bool)->bool`; `cmap':(C->bool)->(C->bool)->complex`;
     `cinv':(C->bool)->complex->(C->bool)`; `Z:(C->bool)->bool`;
       `rho:(C->bool)->real`;
     `(cinv:(B->bool)->complex->(B->bool)) p zeta`; `w:C->bool`; `s:B`;
     `curve_eval (complex_ring,(l:B ring)) (h:complex->B)
       ((cinv:(B->bool)->complex->(B->bool)) p zeta) (s:B)`] in
  let an197_hfibb = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv (p:B->bool) (r1:real)
      (l':C ring) (f:B->C) tp' src' cmap' cinv' (W:C->bool) (rho:real)
      (s:B) (a:complex) (zeta:complex).
       field_extension (complex_ring,l) h /\ field_extension (l,l') f /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l) h /\ curve_over (complex_ring,l') (f o h) /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\
       curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
       curve_place (complex_ring,l) h p /\
       curve_place (complex_ring,l') (f o h) W /\
       ball(cmap' W W,rho) SUBSET IMAGE (cmap' W) (src' W) /\
       (!u. u IN ball(cmap' W W,rho)
            ==> f s IN cinv' W u /\
                {y | y IN ring_carrier l /\ f y IN cinv' W u} IN src p /\
                cmap p {y | y IN ring_carrier l /\ f y IN cinv' W u} IN
                ball(cmap p p,r1)) /\
       (!x y. x IN ball(cmap p p,r1) /\ y IN ball(cmap p p,r1) /\
              curve_eval (complex_ring,l) h (cinv p x) s =
              curve_eval (complex_ring,l) h (cinv p y) s
              ==> x = y) /\
       s IN ring_carrier l /\ zeta IN ball(cmap p p,r1) /\
       a IN ball(cmap' W W,rho) /\
       curve_eval (complex_ring,l') (f o h) (cinv' W a) (f s) =
       curve_eval (complex_ring,l) h (cinv p zeta) s
       ==> cinv' W a IN src' W /\ cmap' W (cinv' W a) = a /\
           {y | y IN ring_carrier l /\ f y IN cinv' W a} = cinv p zeta`,
    REPEAT GEN_TAC THEN REWRITE_TAC[curve_complex_charts] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
                   `cmap':(C->bool)->(C->bool)->complex`;
                   `cinv':(C->bool)->complex->(C->bool)`; `W:C->bool`]
      COMPLEX_CHARTED_SPACE_CHART) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                   `cmap:(B->bool)->(B->bool)->complex`;
                   `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`]
      COMPLEX_CHARTED_SPACE_CHART) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:complex) IN IMAGE ((cmap':(C->bool)->(C->bool)->complex)
      W) (src' W)` ASSUME_TAC
    THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(cinv':(C->bool)->complex->(C->bool)) W a IN src' (W:C->bool)
      /\
                  cmap' W (cinv' W a) = a` STRIP_ASSUME_TAC
    THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `(f:B->C) s IN cinv' (W:C->bool) (a:complex) /\
      {y | y IN ring_carrier l /\ f y IN cinv' W a} IN src (p:B->bool) /\
      (cmap:(B->bool)->(B->bool)->complex) p {y | y IN ring_carrier l /\ f y IN
        cinv' W a} IN
      ball(cmap p p,r1)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `q = {y | y IN ring_carrier l /\ (f:B->C) y IN cinv' (W:C->bool)
      (a:complex)}` THEN
    SUBGOAL_THEN `curve_place (complex_ring,l) (h:complex->B) q` ASSUME_TAC
      THENL
     [SUBGOAL_THEN `(q:B->bool) IN topspace tp` MP_TAC THENL
       [ASM_MESON_TAC[OPEN_IN_SUBSET; SUBSET]; ASM_REWRITE_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_place (complex_ring,l') ((f:B->C) o (h:complex->B))
                   (cinv' (W:C->bool) (a:complex))` ASSUME_TAC THENL
     [SUBGOAL_THEN `cinv' (W:C->bool) (a:complex) IN topspace
       (tp':(C->bool)topology)` MP_TAC THENL
       [ASM_MESON_TAC[OPEN_IN_SUBSET; SUBSET]; ASM_REWRITE_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `l':C ring`; `h:complex->B`;
                   `f:B->C`; `q:B->bool`; `cinv' (W:C->bool)
                     (a:complex):C->bool`;
                   `s:B`] CURVE_EVAL_RESTRICT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX] THEN EXPAND_TAC "q" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      DISCH_TAC] THEN
    SUBGOAL_THEN `cinv (p:B->bool) ((cmap:(B->bool)->(B->bool)->complex) p q) =
      (q:B->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(cmap:(B->bool)->(B->bool)->complex) p q = zeta` ASSUME_TAC
      THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        let vs,bod = strip_forall(concl th) in
        length vs = 2 && is_imp bod && is_eq(snd(dest_imp bod)))) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]]) in
  let an197_hmem = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv (p:B->bool) (r1:real)
      (l':C ring) (f:B->C) tp' src' cmap' cinv' (W:C->bool) (rho:real)
      (s:B) (a:complex) (zeta:complex).
       field_extension (complex_ring,l) h /\ field_extension (l,l') f /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l) h /\ curve_over (complex_ring,l') (f o h) /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\
       curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
       curve_place (complex_ring,l) h p /\
       curve_place (complex_ring,l') (f o h) W /\
       ball(cmap' W W,rho) SUBSET IMAGE (cmap' W) (src' W) /\
       (!u. u IN ball(cmap' W W,rho)
            ==> f s IN cinv' W u /\
                {y | y IN ring_carrier l /\ f y IN cinv' W u} IN src p /\
                cmap p {y | y IN ring_carrier l /\ f y IN cinv' W u} IN
                ball(cmap p p,r1)) /\
       (!x y. x IN ball(cmap p p,r1) /\ y IN ball(cmap p p,r1) /\
              curve_eval (complex_ring,l) h (cinv p x) s =
              curve_eval (complex_ring,l) h (cinv p y) s
              ==> x = y) /\
       s IN ring_carrier l /\ zeta IN ball(cmap p p,r1) /\
       a IN ball(cmap' W W,rho) /\
       curve_eval (complex_ring,l') (f o h) (cinv' W a) (f s) =
       curve_eval (complex_ring,l) h (cinv p zeta) s
       ==> cinv' W a IN src' W /\ cmap' W (cinv' W a) = a /\
           curve_place (complex_ring,l') (f o h) (cinv' W a) /\
           (!y. y IN ring_carrier l ==> (f y IN cinv' W a <=> y IN cinv p
             zeta))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP an197_hfibb) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[curve_complex_charts]) THEN
      MP_TAC(ISPECL [`tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
                     `cmap':(C->bool)->(C->bool)->complex`;
                     `cinv':(C->bool)->complex->(C->bool)`; `W:C->bool`]
        COMPLEX_CHARTED_SPACE_CHART) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `cinv' (W:C->bool) (a:complex) IN topspace
        (tp':(C->bool)topology)`
      MP_TAC THENL
       [ASM_MESON_TAC[OPEN_IN_SUBSET; SUBSET]; ASM_REWRITE_TAC[IN_ELIM_THM]];
      UNDISCH_TAC `{y | y IN ring_carrier l /\ (f:B->C) y IN cinv' (W:C->bool)
        (a:complex)} =
                   cinv (p:B->bool) (zeta:complex)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
        MESON_TAC[]]) in
  let an197_hfibbm = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv (p:B->bool) (r1:real)
      (l':C ring) (f:B->C) tp' src' cmap' cinv' (W:C->bool) (rho:real)
      (s:B) (a:complex) (zeta:complex).
       field_extension (complex_ring,l) h /\ field_extension (l,l') f /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l) h /\ curve_over (complex_ring,l') (f o h) /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\
       curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
       curve_place (complex_ring,l) h p /\
       curve_place (complex_ring,l') (f o h) W /\
       ball(cmap' W W,rho) SUBSET IMAGE (cmap' W) (src' W) /\
       (!u. u IN ball(cmap' W W,rho)
            ==> f s IN cinv' W u /\
                {y | y IN ring_carrier l /\ f y IN cinv' W u} IN src p /\
                cmap p {y | y IN ring_carrier l /\ f y IN cinv' W u} IN
                ball(cmap p p,r1)) /\
       (!x y. x IN ball(cmap p p,r1) /\ y IN ball(cmap p p,r1) /\
              curve_eval (complex_ring,l) h (cinv p x) s =
              curve_eval (complex_ring,l) h (cinv p y) s
              ==> x = y) /\
       s IN ring_carrier l /\ zeta IN ball(cmap p p,r1) /\
       a IN ball(cmap' W W,rho) /\
       curve_eval (complex_ring,l') (f o h) (cinv' W a) (f s) =
       curve_eval (complex_ring,l) h (cinv p zeta) s /\
       complex_manifold (tp',src',cmap',cinv') /\ hausdorff_space tp' /\
       curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
       curve_place (complex_ring,l) h (cinv p zeta) /\ s IN cinv p zeta /\
       curve_ord l (cinv p zeta)
        (ring_sub l s (h (curve_eval (complex_ring,l) h (cinv p zeta) s))) = &1
       ==> 0 < analytic_order (\z. curve_eval (complex_ring,l') (f o h) (cinv'
         W z) (f s) -
                              curve_eval (complex_ring,l) h (cinv p zeta) s) a
                                /\
           ramification_index (subring_generated l (cinv p zeta),
             subring_generated l' (cinv' W a)) f
             {y | y IN cinv' W a /\ (y = ring_0 l' \/ ~(ring_inv l' y IN cinv'
               W a))} =
           analytic_order (\z. curve_eval (complex_ring,l') (f o h) (cinv' W z)
             (f s) -
                              curve_eval (complex_ring,l) h (cinv p zeta) s) a`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL an197_hmem) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `l':C ring`; `f:B->C`;
                   `tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
                   `cmap':(C->bool)->(C->bool)->complex`;
                   `cinv':(C->bool)->complex->(C->bool)`;
                   `cinv (p:B->bool) (zeta:complex):B->bool`; `W:C->bool`;
                   `cinv' (W:C->bool) (a:complex):C->bool`; `s:B`;
                   `curve_eval (complex_ring,l) (h:complex->B) (cinv
                     (p:B->bool) (zeta:complex)) (s:B)`]
      an196_hfiba) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `l':C ring`; `h:complex->B`;
      `f:B->C`;
                   `cinv (p:B->bool) (zeta:complex):B->bool`;
                   `cinv' (W:C->bool) (a:complex):C->bool`]
      CURVE_RAMIFICATION_INDEX_POS) THEN
    ASM_REWRITE_TAC[]) in
  let an198_ctx =
    [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
     `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
     `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `r1:real`; `l':C ring`;
       `f:B->C`;
     `tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
     `cmap':(C->bool)->(C->bool)->complex`;
       `cinv':(C->bool)->complex->(C->bool)`;
     `W:C->bool`; `rho:real`; `s:B`; `a:complex`; `zeta:complex`] in
  let an198_dmem = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv (p:B->bool) (r1:real)
      (l':C ring) (f:B->C) tp' src' cmap' cinv' (W:C->bool) (rho:real)
      (s:B) (a:complex) (zeta:complex).
       field_extension (complex_ring,l) h /\ field_extension (l,l') f /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l) h /\ curve_over (complex_ring,l') (f o h) /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\
       curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
       curve_place (complex_ring,l) h p /\
       curve_place (complex_ring,l') (f o h) W /\
       ball(cmap' W W,rho) SUBSET IMAGE (cmap' W) (src' W) /\
       (!u. u IN ball(cmap' W W,rho)
            ==> f s IN cinv' W u /\
                {y | y IN ring_carrier l /\ f y IN cinv' W u} IN src p /\
                cmap p {y | y IN ring_carrier l /\ f y IN cinv' W u} IN
                ball(cmap p p,r1)) /\
       (!x y. x IN ball(cmap p p,r1) /\ y IN ball(cmap p p,r1) /\
              curve_eval (complex_ring,l) h (cinv p x) s =
              curve_eval (complex_ring,l) h (cinv p y) s
              ==> x = y) /\
       s IN ring_carrier l /\ zeta IN ball(cmap p p,r1) /\
       &0 < rho /\ a IN ball(cmap' W W,rho / &2) /\
       curve_eval (complex_ring,l') (f o h) (cinv' W a) (f s) =
       curve_eval (complex_ring,l) h (cinv p zeta) s /\
       complex_manifold (tp',src',cmap',cinv') /\ hausdorff_space tp' /\
       curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
       curve_place (complex_ring,l) h (cinv p zeta) /\ s IN cinv p zeta /\
       curve_ord l (cinv p zeta)
        (ring_sub l s (h (curve_eval (complex_ring,l) h (cinv p zeta) s))) = &1
       ==> a IN ball(cmap' W W,rho) /\
           cinv' W a IN src' W /\ cmap' W (cinv' W a) = a /\
           curve_place (complex_ring,l') (f o h) (cinv' W a) /\
           (!y. y IN ring_carrier l ==> (f y IN cinv' W a <=> y IN cinv p
             zeta)) /\
           0 < analytic_order (\z. curve_eval (complex_ring,l') (f o h) (cinv'
             W z) (f s) -
                              curve_eval (complex_ring,l) h (cinv p zeta) s) a
                                /\
           ramification_index (subring_generated l (cinv p zeta),
             subring_generated l' (cinv' W a)) f
             {y | y IN cinv' W a /\ (y = ring_0 l' \/ ~(ring_inv l' y IN cinv'
               W a))} =
           analytic_order (\z. curve_eval (complex_ring,l') (f o h) (cinv' W z)
             (f s) -
                              curve_eval (complex_ring,l) h (cinv p zeta) s) a`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:complex) IN ball((cmap':(C->bool)->(C->bool)->complex) W
      W,rho)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(a:complex) IN ball((cmap':(C->bool)->(C->bool)->complex) W
       W,rho / &2)` THEN
      UNDISCH_TAC `&0 < (rho:real)` THEN REWRITE_TAC[IN_BALL] THEN
        REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL an198_ctx an197_hmem) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL an198_ctx an197_hfibbm) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[]) in
  let an195_hinj = prove
   (`!(Z:A->bool) (O:A->B->bool) (D:A->complex->bool) (ci:A->complex->B)
     (cm:A->B->complex).
       (!W1 W2. W1 IN Z /\ W2 IN Z /\ ~(W1 = W2) ==> DISJOINT (O W1) (O W2)) /\
       (!W a. W IN Z /\ a IN D W ==> ci W a IN O W /\ cm W (ci W a) = a)
       ==> !W1 W2 a1 a2. W1 IN Z /\ W2 IN Z /\ a1 IN D W1 /\ a2 IN D W2 /\
                         ci W1 a1 = ci W2 a2
                         ==> W1 = W2 /\ a1 = a2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(W1:A) = W2` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[IN_DISJOINT]; ASM_MESON_TAC[]]) in
  let an198_hinj = prove
   (`!(Z:(C->bool)->bool) (og:(C->bool)->(C->bool)->bool)
      (nbd0:(C->bool)->(C->bool)->bool)
      (cinv':(C->bool)->complex->(C->bool))
        (cmap':(C->bool)->(C->bool)->complex)
      (rho:(C->bool)->real) (D:(C->bool)->complex->bool).
       (!W1 W2. W1 IN Z /\ W2 IN Z /\ ~(W1 = W2) ==> DISJOINT (og W1) (og W2))
         /\
       (!W u. W IN Z /\ u IN ball(cmap' W W,rho W)
              ==> cinv' W u IN og W INTER nbd0 W) /\
       (!W a. W IN Z /\ a IN D W
              ==> a IN ball(cmap' W W,rho W) /\ cmap' W (cinv' W a) = a)
       ==> !W1 W2 a1 a2. W1 IN Z /\ W2 IN Z /\ a1 IN D W1 /\ a2 IN D W2 /\
                         cinv' W1 a1 = cinv' W2 a2
                         ==> W1 = W2 /\ a1 = a2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`Z:(C->bool)->bool`; `og:(C->bool)->(C->bool)->bool`;
                   `D:(C->bool)->complex->bool`;
                   `cinv':(C->bool)->complex->(C->bool)`;
                   `cmap':(C->bool)->(C->bool)->complex`] an195_hinj) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[IN_INTER]; MESON_TAC[]]) in
  let an195_fib = prove
   (`!(Z:A->bool) (D:A->complex->bool) (ci:A->complex->B) (F:B->bool)
     (P:A->complex->bool).
       (!w. w IN F ==> ?W a. W IN Z /\ a IN D W /\ w = ci W a) /\
       (!W a. W IN Z /\ a IN D W ==> (ci W a IN F <=> P W a))
       ==> F = UNIONS {IMAGE (ci W) {a | a IN D W /\ P W a} | W IN Z}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[EXTENSION; IN_UNIONS; IN_ELIM_THM] THEN X_GEN_TAC `w:B` THEN
    EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `?(W:A) (a:complex). W IN Z /\ a IN D W /\ (w:B) = ci W a`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `IMAGE ((ci:A->complex->B) W) {a | a IN D W /\ P W a}` THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[IN_IMAGE; IN_ELIM_THM]] THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM; IMP_CONJ] THEN REPEAT GEN_TAC THEN
      REPEAT DISCH_TAC THEN UNDISCH_TAC `(w:B) IN t` THEN
      ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]]) in
  let an197_hsurj = prove
   (`!(Z:(C->bool)->bool) (src':(C->bool)->(C->bool)->bool)
      (cmap':(C->bool)->(C->bool)->complex)
        (cinv':(C->bool)->complex->(C->bool))
      (D:(C->bool)->complex->bool) (F:(C->bool)->bool).
       (!w. w IN F ==> ?W. W IN Z /\ w IN src' W /\ cmap' W w IN D W) /\
       (!W x. W IN Z /\ x IN src' W ==> cinv' W (cmap' W x) = x)
       ==> !w. w IN F ==> ?W a. W IN Z /\ a IN D W /\ w = cinv' W a`,
    MESON_TAC[]) in
  let an198_fibre = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv (p:B->bool) (r1:real)
      (l':C ring) (f:B->C) (tp':(C->bool)topology)
        (src':(C->bool)->(C->bool)->bool)
      (cmap':(C->bool)->(C->bool)->complex)
        (cinv':(C->bool)->complex->(C->bool))
      (Z:(C->bool)->bool) (rho:(C->bool)->real) (og:(C->bool)->(C->bool)->bool)
      (nbd0:(C->bool)->(C->bool)->bool) (D:(C->bool)->complex->bool) (s:B)
        (zeta:complex).
       field_extension (complex_ring,l) h /\ field_extension (l,l') f /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l) h /\ curve_over (complex_ring,l') (f o h) /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\
       curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
       complex_manifold (tp',src',cmap',cinv') /\ hausdorff_space tp' /\
       curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
       curve_place (complex_ring,l) h p /\
       (!W. W IN Z
            ==> curve_place (complex_ring,l') (f o h) W /\ &0 < rho W /\
                ball(cmap' W W,rho W) SUBSET IMAGE (cmap' W) (src' W) /\
                (!u. u IN ball(cmap' W W,rho W)
                     ==> f s IN cinv' W u /\
                         {y | y IN ring_carrier l /\ f y IN cinv' W u} IN src p
                           /\
                         cmap p {y | y IN ring_carrier l /\ f y IN cinv' W u} IN
                         ball(cmap p p,r1))) /\
       (!W u. W IN Z /\ u IN ball(cmap' W W,rho W) ==> cinv' W u IN og W INTER
         nbd0 W) /\
       (!W1 W2. W1 IN Z /\ W2 IN Z /\ ~(W1 = W2) ==> DISJOINT (og W1) (og W2))
         /\
       (!x y. x IN ball(cmap p p,r1) /\ y IN ball(cmap p p,r1) /\
              curve_eval (complex_ring,l) h (cinv p x) s =
              curve_eval (complex_ring,l) h (cinv p y) s
              ==> x = y) /\
       s IN ring_carrier l /\ zeta IN ball(cmap p p,r1) /\
       curve_place (complex_ring,l) h (cinv p zeta) /\ s IN cinv p zeta /\
       curve_ord l (cinv p zeta)
        (ring_sub l s (h (curve_eval (complex_ring,l) h (cinv p zeta) s))) = &1
          /\
       (!w. curve_place (complex_ring,l') (f o h) w /\
            (!y. y IN ring_carrier l ==> (f y IN w <=> y IN cinv p zeta))
            ==> w IN UNIONS {{x | x IN src' W /\ cmap' W x IN ball(cmap' W W,
              rho W / &2)} |
                             W IN Z}) /\
       (!W. D W = {a | a IN ball(cmap' W W,rho W / &2) /\
                       curve_eval (complex_ring,l') (f o h) (cinv' W a) (f s) =
                       curve_eval (complex_ring,l) h (cinv p zeta) s})
       ==> {w | curve_place (complex_ring,l') (f o h) w /\
                (!y. y IN ring_carrier l ==> (f y IN w <=> y IN cinv p zeta))} =
           UNIONS {IMAGE (cinv' W) (D W) | W IN Z} /\
           (!W1 W2 a1 a2. W1 IN Z /\ W2 IN Z /\ a1 IN D W1 /\ a2 IN D W2 /\
                          cinv' W1 a1 = cinv' W2 a2
                          ==> W1 = W2 /\ a1 = a2) /\
           (!W a. W IN Z /\ a IN D W
                  ==> 0 < analytic_order (\z. curve_eval (complex_ring,l') (f o
                    h) (cinv' W z) (f s) -
                                              curve_eval (complex_ring,l) h
                                                (cinv p zeta) s) a /\
                      ramification_index (subring_generated l (cinv p zeta),
                                          subring_generated l' (cinv' W a)) f
                        {y | y IN cinv' W a /\ (y = ring_0 l' \/ ~(ring_inv l'
                          y IN cinv' W a))} =
                      analytic_order (\z. curve_eval (complex_ring,l') (f o h)
                        (cinv' W z) (f s) -
                                          curve_eval (complex_ring,l) h (cinv p
                                            zeta) s) a)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!W a. W IN (Z:(C->bool)->bool) /\ a IN (D:(C->bool)->complex->bool) W
            ==> a IN ball((cmap':(C->bool)->(C->bool)->complex) W W,
              (rho:(C->bool)->real) W) /\
                (cinv':(C->bool)->complex->(C->bool)) W a IN
                  (src':(C->bool)->(C->bool)->bool) W /\
                cmap' W (cinv' W a) = a /\
                curve_place (complex_ring,(l':C ring)) ((f:B->C) o
                  (h:complex->B)) (cinv' W a) /\
                (!y. y IN ring_carrier (l:B ring)
                     ==> (f y IN cinv' W a <=>
                          y IN (cinv:(B->bool)->complex->(B->bool)) p zeta)) /\
                0 < analytic_order (\z. curve_eval (complex_ring,l') (f o h)
                  (cinv' W z) (f (s:B)) -
                                        curve_eval (complex_ring,l) h (cinv p
                                          zeta) s) a /\
                ramification_index (subring_generated l (cinv p zeta),
                                    subring_generated l' (cinv' W a)) f
                  {y | y IN cinv' W a /\ (y = ring_0 l' \/ ~(ring_inv l' y IN
                    cinv' W a))} =
                analytic_order (\z. curve_eval (complex_ring,l') (f o h) (cinv'
                  W z) (f s) -
                                    curve_eval (complex_ring,l) h (cinv p zeta)
                                      s) a`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(W:C->bool) IN (Z:(C->bool)->bool)`)) THEN
      UNDISCH_TAC `(a:complex) IN (D:(C->bool)->complex->bool) W` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL an198_ctx2 an198_dmem) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`Z:(C->bool)->bool`; `D:(C->bool)->complex->bool`;
                     `cinv':(C->bool)->complex->(C->bool)`;
                     `{w | curve_place (complex_ring,(l':C ring)) ((f:B->C) o
                       (h:complex->B)) w /\
                           (!y. y IN ring_carrier (l:B ring)
                                ==> (f y IN w <=>
                                     y IN (cinv:(B->bool)->complex->(B->bool))
                                       p zeta))}`;
                     `\(W:C->bool) (a:complex). T`] an195_fib) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(ISPECL [`Z:(C->bool)->bool`; `src':(C->bool)->(C->bool)->bool`;
                         `cmap':(C->bool)->(C->bool)->complex`;
                         `cinv':(C->bool)->complex->(C->bool)`;
                         `D:(C->bool)->complex->bool`;
                         `{w | curve_place (complex_ring,(l':C ring)) ((f:B->C)
                           o (h:complex->B)) w /\
                               (!y. y IN ring_carrier (l:B ring)
                                    ==> (f y IN w <=>
                                         y IN
                                           (cinv:(B->bool)->complex->(B->bool))
                                             p zeta))}`]
                  an197_hsurj) THEN
          ANTS_TAC THENL
           [CONJ_TAC THENL
             [X_GEN_TAC `w:C->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
               STRIP_TAC THEN
              MP_TAC(ISPECL an198_ctx3 an197_hfibaex) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC]
                THEN
              STRIP_TAC THEN EXISTS_TAC `W:C->bool` THEN
                ASM_REWRITE_TAC[IN_ELIM_THM];
              REPEAT STRIP_TAC THEN
              MP_TAC(ISPECL [`tp':(C->bool)topology`;
                `src':(C->bool)->(C->bool)->bool`;
                             `cmap':(C->bool)->(C->bool)->complex`;
                             `cinv':(C->bool)->complex->(C->bool)`; `W:C->bool`]
                     COMPLEX_CHARTED_SPACE_CHART) THEN
              ANTS_TAC THENL
               [UNDISCH_TAC `curve_complex_charts (l':C ring) ((f:B->C) o
                 (h:complex->B))
                              (tp':(C->bool)topology,
                                src':(C->bool)->(C->bool)->bool,
                               cmap':(C->bool)->(C->bool)->complex,
                               cinv':(C->bool)->complex->(C->bool))` THEN
                REWRITE_TAC[curve_complex_charts] THEN STRIP_TAC THEN
                ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
                ASM_MESON_TAC[]]];
            MESON_TAC[]];
          REPEAT STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
            ASM_MESON_TAC[]];
        BETA_TAC THEN
        REWRITE_TAC[SET_RULE `!s:complex->bool. {x | x IN s /\ T} = s`;
                    SET_RULE `!s:complex->bool. {x | x IN s} = s`]];
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`Z:(C->bool)->bool`; `og:(C->bool)->(C->bool)->bool`;
                       `nbd0:(C->bool)->(C->bool)->bool`;
                       `cinv':(C->bool)->complex->(C->bool)`;
                       `cmap':(C->bool)->(C->bool)->complex`;
                       `rho:(C->bool)->real`; `D:(C->bool)->complex->bool`]
                         an198_hinj) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
           ASM_MESON_TAC[]];
          MESON_TAC[]];
        REPEAT GEN_TAC THEN
        DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o C MATCH_MP th)) THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[]]]) in
  let an210_trx = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv (p:B->bool) (r1:real)
      (l':C ring) (f:B->C) (tp':(C->bool)topology)
      (src':(C->bool)->(C->bool)->bool) (cmap':(C->bool)->(C->bool)->complex)
      (cinv':(C->bool)->complex->(C->bool)) (Z:(C->bool)->bool)
      (rho:(C->bool)->real) (og:(C->bool)->(C->bool)->bool)
      (nbd0:(C->bool)->(C->bool)->bool) (D:(C->bool)->complex->bool) (g:C)
      (zeta:complex).
       field_extension (complex_ring,l) h /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l) h /\ curve_over (complex_ring,l') (f o h) /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\
       complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
       curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
       curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
       complex_manifold (tp',src',cmap',cinv') /\ hausdorff_space tp' /\
       curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
       finite_extension (l,l') f /\ separable_extension (l,l') f /\
       curve_has_principal_divisors (complex_ring,l') (f o h) /\
       (!v. curve_place (complex_ring,l) h v
            ==> curve_place_degree (complex_ring,l) h v = 1) /\
       (!w. curve_place (complex_ring,l') (f o h) w
            ==> curve_place_degree (complex_ring,l') (f o h) w = 1) /\
       curve_place (complex_ring,l) h p /\
       &0 < r1 /\ ball(cmap p p,r1) SUBSET IMAGE (cmap p) (src p) /\
       (!z. z IN ball(cmap p p,r1) ==> curve_uniformizer l p IN cinv p z) /\
       (\z. curve_eval (complex_ring,l) h (cinv p z) (curve_uniformizer l p))
        analytic_on ball(cmap p p,r1) /\
       curve_eval (complex_ring,l) h (cinv p (cmap p p))
        (curve_uniformizer l p) = Cx(&0) /\
       (!z. z IN ball(cmap p p,r1)
            ==> ~(complex_derivative (\z. curve_eval (complex_ring,l) h
                   (cinv p z) (curve_uniformizer l p)) z = Cx(&0))) /\
       (!x y. x IN ball(cmap p p,r1) /\ y IN ball(cmap p p,r1) /\
              curve_eval (complex_ring,l) h (cinv p x) (curve_uniformizer l p) =
              curve_eval (complex_ring,l) h (cinv p y) (curve_uniformizer l p)
              ==> x = y) /\
       FINITE Z /\
       (!W. W IN Z
            ==> curve_place (complex_ring,l') (f o h) W /\ &0 < rho W /\
                ball(cmap' W W,rho W) SUBSET IMAGE (cmap' W) (src' W) /\
                (!u. u IN ball(cmap' W W,rho W)
                     ==> cinv' W u IN og W INTER nbd0 W /\
                         f (curve_uniformizer l p) IN cinv' W u /\
                         {y | y IN ring_carrier l /\ f y IN cinv' W u} IN src p
                           /\
                         cmap p {y | y IN ring_carrier l /\ f y IN cinv' W u} IN
                         ball(cmap p p,r1)) /\
                (\z. curve_eval (complex_ring,l') (f o h) (cinv' W z)
                      (f (curve_uniformizer l p))) holomorphic_on
                 ball(cmap' W W,rho W) /\
                curve_eval (complex_ring,l') (f o h) (cinv' W (cmap' W W))
                 (f (curve_uniformizer l p)) = Cx(&0) /\
                (!u. u IN ball(cmap' W W,rho W) /\ ~(u = cmap' W W)
                     ==> ~(complex_derivative (\z. curve_eval (complex_ring,l')
                            (f o h) (cinv' W z) (f (curve_uniformizer l p))) u =
                           Cx(&0))) /\
                (!v. v IN nbd0 W /\ ~(v = W) ==> curve_ord l' v g = &0)) /\
       (!W1 W2. W1 IN Z /\ W2 IN Z /\ ~(W1 = W2) ==> DISJOINT (og W1) (og W2))
         /\
       g IN ring_carrier l' /\ zeta IN ball(cmap p p,r1) /\ ~(zeta = cmap p p)
         /\
       (!w. curve_place (complex_ring,l') (f o h) w /\
            (!y. y IN ring_carrier l ==> (f y IN w <=> y IN cinv p zeta))
            ==> w IN UNIONS {{x | x IN src' W /\
                                  cmap' W x IN ball(cmap' W W,rho W / &2)} |
                             W IN Z}) /\
       (!W. D W = {a | a IN ball(cmap' W W,rho W / &2) /\
                       curve_eval (complex_ring,l') (f o h) (cinv' W a)
                        (f (curve_uniformizer l p)) =
                       curve_eval (complex_ring,l) h (cinv p zeta)
                        (curve_uniformizer l p)})
       ==> curve_eval (complex_ring,l) h (cinv p zeta) (algebra_trace (l,l') f
         g) =
           vsum Z (\W. vsum (D W)
                    (\a. curve_eval (complex_ring,l') (f o h) (cinv' W a) g))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) (f:B->C)` ASSUME_TAC
    THENL [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_uniformizer l (p:B->bool) IN ring_carrier l` ASSUME_TAC
    THENL [ASM_MESON_TAC[CURVE_UNIFORMIZER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                   `src:(B->bool)->(B->bool)->bool`;
                   `cmap:(B->bool)->(B->bool)->complex`;
                   `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `r1:real`;
                   `zeta:complex`] an192_ordsig) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                   `src:(B->bool)->(B->bool)->bool`;
                   `cmap:(B->bool)->(B->bool)->complex`;
                   `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `r1:real`;
                   `l':C ring`; `f:B->C`; `tp':(C->bool)topology`;
                   `src':(C->bool)->(C->bool)->bool`;
                   `cmap':(C->bool)->(C->bool)->complex`;
                   `cinv':(C->bool)->complex->(C->bool)`; `Z:(C->bool)->bool`;
                   `rho:(C->bool)->real`; `og:(C->bool)->(C->bool)->bool`;
                   `nbd0:(C->bool)->(C->bool)->bool`;
                   `D:(C->bool)->complex->bool`; `curve_uniformizer l
                     (p:B->bool)`;
                   `zeta:complex`] an198_fibre) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN `!W:C->bool. W IN Z ==> FINITE ((D:(C->bool)->complex->bool)
      W)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `l':C ring`; `f:B->C`;
                     `(cinv:(B->bool)->complex->(B->bool)) p zeta`;
                     `Z:(C->bool)->bool`; `D:(C->bool)->complex->bool`;
                     `cinv':(C->bool)->complex->(C->bool)`] an209_dfin) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!W a. W IN Z /\ a IN (D:(C->bool)->complex->bool) W
            ==> (~(g = ring_0 l')
                 ==> curve_ord l' ((cinv':(C->bool)->complex->(C->bool)) W a) g
                   =
                     &0) /\
                ramification_index
                 (subring_generated l
                   ((cinv:(B->bool)->complex->(B->bool)) p zeta),
                  subring_generated l' (cinv' W a)) (f:B->C)
                 {y | y IN cinv' W a /\
                      (y = ring_0 l' \/ ~(ring_inv l' y IN cinv' W a))} = 1`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`W:C->bool`; `a:complex`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 < rho(W:C->bool) /\
                    ball((cmap':(C->bool)->(C->bool)->complex) W W,rho W) SUBSET
                    IMAGE (cmap' W) ((src':(C->bool)->(C->bool)->bool) W)`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `a IN ball((cmap':(C->bool)->(C->bool)->complex) W W,rho(W:C->bool) /
         &2) /\
        curve_eval (complex_ring,l') ((f:B->C) o (h:complex->B))
         ((cinv':(C->bool)->complex->(C->bool)) W a)
         (f (curve_uniformizer l (p:B->bool))) =
        curve_eval (complex_ring,l) h ((cinv:(B->bool)->complex->(B->bool)) p
          zeta)
         (curve_uniformizer l p)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `a IN (D:(C->bool)->complex->bool) W` THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN `a IN ball((cmap':(C->bool)->(C->bool)->complex) W W,rho W)`
      ASSUME_TAC THENL
       [UNDISCH_TAC `a IN ball((cmap':(C->bool)->(C->bool)->complex) W W,
                               rho(W:C->bool) / &2)` THEN
        REWRITE_TAC[IN_BALL] THEN UNDISCH_TAC `&0 < rho(W:C->bool)` THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`(cmap:(B->bool)->(B->bool)->complex) p p`; `r1:real`;
        `\z. curve_eval (complex_ring,l) (h:complex->B)
              ((cinv:(B->bool)->complex->(B->bool)) p z) (curve_uniformizer l
                p)`;
        `(cmap':(C->bool)->(C->bool)->complex) W W`; `rho(W:C->bool):real`;
        `\z. curve_eval (complex_ring,l') ((f:B->C) o (h:complex->B))
              ((cinv':(C->bool)->complex->(C->bool)) W z)
              (f (curve_uniformizer l (p:B->bool)))`;
        `zeta:complex`; `a:complex`] an209_offc)) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
        STRIP_TAC] THEN
      SUBGOAL_THEN `(cinv':(C->bool)->complex->(C->bool)) W a IN
                    (og:(C->bool)->(C->bool)->bool) W INTER
                    (nbd0:(C->bool)->(C->bool)->bool) W` MP_TAC THENL
       [ASM_MESON_TAC[]; REWRITE_TAC[IN_INTER] THEN STRIP_TAC] THEN
      CONJ_TAC THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN `~((cinv':(C->bool)->complex->(C->bool)) W a = W)`
        ASSUME_TAC THENL
         [SUBGOAL_THEN `a IN IMAGE ((cmap':(C->bool)->(C->bool)->complex) W)
                                 ((src':(C->bool)->(C->bool)->bool) W)`
          MP_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
          REWRITE_TAC[IN_IMAGE] THEN
          DISCH_THEN(X_CHOOSE_THEN `y:C->bool` STRIP_ASSUME_TAC) THEN
          MP_TAC(ISPECL [`l':C ring`; `(f:B->C) o (h:complex->B)`;
                         `tp':(C->bool)topology`;
                         `src':(C->bool)->(C->bool)->bool`;
                         `cmap':(C->bool)->(C->bool)->complex`;
                         `cinv':(C->bool)->complex->(C->bool)`; `W:C->bool`;
                         `y:C->bool`] an210_cinv) THEN
          ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
          ASM_MESON_TAC[];
          ALL_TAC] THEN
        ASM_MESON_TAC[];
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `l':C ring`; `f:B->C`;
                   `(cinv:(B->bool)->complex->(B->bool)) p zeta`;
                   `Z:(C->bool)->bool`; `D:(C->bool)->complex->bool`;
                   `cinv':(C->bool)->complex->(C->bool)`; `g:C`] an204_trfib0)
                     THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[]) in
  let an211_gtx = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv (p:B->bool) (r1:real)
      (l':C ring) (f:B->C) (tp':(C->bool)topology)
      (src':(C->bool)->(C->bool)->bool) (cmap':(C->bool)->(C->bool)->complex)
      (cinv':(C->bool)->complex->(C->bool)) (Z:(C->bool)->bool)
      (rho:(C->bool)->real) (og:(C->bool)->(C->bool)->bool)
      (nbd0:(C->bool)->(C->bool)->bool) (D:(C->bool)->complex->bool) (g:C)
      (zeta:complex)
      (P:(C->bool)->num->complex->complex)
      (Psi:(C->bool)->num->complex->complex) (k:(C->bool)->complex) (i:num)
      (eps:real).
       field_extension (complex_ring,l) h /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l) h /\ curve_over (complex_ring,l') (f o h) /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\
       complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
       curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
       curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
       complex_manifold (tp',src',cmap',cinv') /\ hausdorff_space tp' /\
       curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
       finite_extension (l,l') f /\ separable_extension (l,l') f /\
       curve_has_principal_divisors (complex_ring,l') (f o h) /\
       (!v. curve_place (complex_ring,l) h v
            ==> curve_place_degree (complex_ring,l) h v = 1) /\
       (!w. curve_place (complex_ring,l') (f o h) w
            ==> curve_place_degree (complex_ring,l') (f o h) w = 1) /\
       curve_place (complex_ring,l) h p /\
       &0 < r1 /\ ball(cmap p p,r1) SUBSET IMAGE (cmap p) (src p) /\
       (!z. z IN ball(cmap p p,r1) ==> curve_uniformizer l p IN cinv p z) /\
       (\z. curve_eval (complex_ring,l) h (cinv p z) (curve_uniformizer l p))
        analytic_on ball(cmap p p,r1) /\
       curve_eval (complex_ring,l) h (cinv p (cmap p p))
        (curve_uniformizer l p) = Cx(&0) /\
       (!z. z IN ball(cmap p p,r1)
            ==> ~(complex_derivative (\z. curve_eval (complex_ring,l) h
                   (cinv p z) (curve_uniformizer l p)) z = Cx(&0))) /\
       (!x y. x IN ball(cmap p p,r1) /\ y IN ball(cmap p p,r1) /\
              curve_eval (complex_ring,l) h (cinv p x) (curve_uniformizer l p) =
              curve_eval (complex_ring,l) h (cinv p y) (curve_uniformizer l p)
              ==> x = y) /\
       FINITE Z /\
       (!W. W IN Z
            ==> curve_place (complex_ring,l') (f o h) W /\ &0 < rho W /\
                ball(cmap' W W,rho W) SUBSET IMAGE (cmap' W) (src' W) /\
                (!u. u IN ball(cmap' W W,rho W)
                     ==> cinv' W u IN og W INTER nbd0 W /\
                         f (curve_uniformizer l p) IN cinv' W u /\
                         {y | y IN ring_carrier l /\ f y IN cinv' W u} IN src p
                           /\
                         cmap p {y | y IN ring_carrier l /\ f y IN cinv' W u} IN
                         ball(cmap p p,r1)) /\
                (\z. curve_eval (complex_ring,l') (f o h) (cinv' W z)
                      (f (curve_uniformizer l p))) holomorphic_on
                 ball(cmap' W W,rho W) /\
                curve_eval (complex_ring,l') (f o h) (cinv' W (cmap' W W))
                 (f (curve_uniformizer l p)) = Cx(&0) /\
                (!u. u IN ball(cmap' W W,rho W) /\ ~(u = cmap' W W)
                     ==> ~(complex_derivative (\z. curve_eval (complex_ring,l')
                            (f o h) (cinv' W z) (f (curve_uniformizer l p))) u =
                           Cx(&0))) /\
                (!v. v IN nbd0 W /\ ~(v = W) ==> curve_ord l' v g = &0)) /\
       (!W1 W2. W1 IN Z /\ W2 IN Z /\ ~(W1 = W2) ==> DISJOINT (og W1) (og W2))
         /\
       g IN ring_carrier l' /\ zeta IN ball(cmap p p,r1) /\ ~(zeta = cmap p p)
         /\
       (!w. curve_place (complex_ring,l') (f o h) w /\
            (!y. y IN ring_carrier l ==> (f y IN w <=> y IN cinv p zeta))
            ==> w IN UNIONS {{x | x IN src' W /\
                                  cmap' W x IN ball(cmap' W W,rho W / &2)} |
                             W IN Z}) /\
       (!W. D W = {a | a IN ball(cmap' W W,rho W / &2) /\
                       curve_eval (complex_ring,l') (f o h) (cinv' W a)
                        (f (curve_uniformizer l p)) =
                       curve_eval (complex_ring,l) h (cinv p zeta)
                        (curve_uniformizer l p)}) /\
       norm(curve_eval (complex_ring,l) h (cinv p zeta) (curve_uniformizer l p))
       < eps /\
       (!W u. W IN Z /\ u IN sphere(cmap' W W,rho W / &2)
              ==> eps <= norm(curve_eval (complex_ring,l') (f o h) (cinv' W u)
                               (f (curve_uniformizer l p)))) /\
       (!W. W IN Z
            ==> P W i holomorphic_on ball(cmap' W W,rho W) /\
                (!z. P W i z = Psi W i z - k W) /\
                (!u. u IN ball(cmap' W W,rho W) /\ ~(u = cmap' W W)
                     ==> (Psi W i has_complex_derivative
                          (curve_eval (complex_ring,l') (f o h) (cinv' W u) g *
                           complex_derivative (\z. curve_eval (complex_ring,l')
                            (f o h) (cinv' W z) (f (curve_uniformizer l p))) u))
                         (at u)))
       ==> ((\z. vsum Z (\W. path_integral (circlepath(cmap' W W,rho W / &2))
                       (\w. (P W i w *
                             complex_derivative (\z. curve_eval (complex_ring,
                               l')
                              (f o h) (cinv' W z) (f (curve_uniformizer l p)))
                                w) /
                            (curve_eval (complex_ring,l') (f o h) (cinv' W w)
                              (f (curve_uniformizer l p)) -
                             curve_eval (complex_ring,l) h (cinv p z)
                              (curve_uniformizer l p))) /
                      (Cx(&2) * Cx(pi) * ii)))
            has_complex_derivative
            (curve_eval (complex_ring,l) h (cinv p zeta) (algebra_trace (l,l')
              f g) *
             complex_derivative (\z. curve_eval (complex_ring,l) h (cinv p z)
                                      (curve_uniformizer l p)) zeta)) (at
                                        zeta)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) (f:B->C)` ASSUME_TAC
    THENL [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_uniformizer l (p:B->bool) IN ring_carrier l` ASSUME_TAC
    THENL [ASM_MESON_TAC[CURVE_UNIFORMIZER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                   `src:(B->bool)->(B->bool)->bool`;
                   `cmap:(B->bool)->(B->bool)->complex`;
                   `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `r1:real`;
                   `zeta:complex`] an192_ordsig) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                   `src:(B->bool)->(B->bool)->bool`;
                   `cmap:(B->bool)->(B->bool)->complex`;
                   `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `r1:real`;
                   `l':C ring`; `f:B->C`; `tp':(C->bool)topology`;
                   `src':(C->bool)->(C->bool)->bool`;
                   `cmap':(C->bool)->(C->bool)->complex`;
                   `cinv':(C->bool)->complex->(C->bool)`; `Z:(C->bool)->bool`;
                   `rho:(C->bool)->real`; `og:(C->bool)->(C->bool)->bool`;
                   `nbd0:(C->bool)->(C->bool)->bool`;
                   `D:(C->bool)->complex->bool`; `curve_uniformizer l
                     (p:B->bool)`;
                   `zeta:complex`] an198_fibre) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN `!W:C->bool. W IN Z ==> FINITE ((D:(C->bool)->complex->bool)
      W)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `l':C ring`; `f:B->C`;
                     `(cinv:(B->bool)->complex->(B->bool)) p zeta`;
                     `Z:(C->bool)->bool`; `D:(C->bool)->complex->bool`;
                     `cinv':(C->bool)->complex->(C->bool)`] an209_dfin) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                   `src:(B->bool)->(B->bool)->bool`;
                   `cmap:(B->bool)->(B->bool)->complex`;
                   `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `r1:real`;
                   `l':C ring`; `f:B->C`; `tp':(C->bool)topology`;
                   `src':(C->bool)->(C->bool)->bool`;
                   `cmap':(C->bool)->(C->bool)->complex`;
                   `cinv':(C->bool)->complex->(C->bool)`; `Z:(C->bool)->bool`;
                   `rho:(C->bool)->real`; `og:(C->bool)->(C->bool)->bool`;
                   `nbd0:(C->bool)->(C->bool)->bool`;
                   `D:(C->bool)->complex->bool`; `g:C`; `zeta:complex`]
                  an210_trx) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "trx")] THEN
    MP_TAC(ISPECL
     [`Z:(C->bool)->bool`; `D:(C->bool)->complex->bool`;
      `\W:C->bool. (cmap':(C->bool)->(C->bool)->complex) W W`;
      `rho:(C->bool)->real`;
      `\(W:C->bool) (z:complex). curve_eval (complex_ring,l') ((f:B->C) o h)
         ((cinv':(C->bool)->complex->(C->bool)) W z) (f (curve_uniformizer l
           p))`;
      `P:(C->bool)->num->complex->complex`;
      `\W:C->bool. (Psi:(C->bool)->num->complex->complex) W i`;
      `k:(C->bool)->complex`;
      `\(W:C->bool) (a:complex). curve_eval (complex_ring,l') ((f:B->C) o h)
         ((cinv':(C->bool)->complex->(C->bool)) W a) (g:C)`;
      `\z. curve_eval (complex_ring,l) (h:complex->B)
            ((cinv:(B->bool)->complex->(B->bool)) p z) (curve_uniformizer l p)`;
      `(cmap:(B->bool)->(B->bool)->complex) p p`; `r1:real`; `eps:real`;
      `zeta:complex`;
      `curve_eval (complex_ring,l) (h:complex->B)
        ((cinv:(B->bool)->complex->(B->bool)) p zeta)
        (algebra_trace (l,l') (f:B->C) g) *
       complex_derivative (\z. curve_eval (complex_ring,l) h (cinv p z)
                                (curve_uniformizer l p)) zeta`;
      `i:num`] an210_gtz) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(X_GEN_TAC `W:C->bool` THEN DISCH_TAC THEN
        RULE_ASSUM_TAC(fun th -> try MP (ISPEC `W:C->bool` th)
                                         (ASSUME `(W:C->bool) IN Z`)
                                 with Failure _ -> th) THEN
        REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    REMOVE_THEN "trx" (fun th -> REWRITE_TAC[th])) in
  let an204_trread = prove
   (`!(l:B ring) (h:complex->B) (x:B) (tp:(B->bool)topology)
      (src:(B->bool)->(B->bool)->bool) (cmap:(B->bool)->(B->bool)->complex)
      (cinv:(B->bool)->complex->(B->bool)) (l':C ring) (f:B->C) (gg:C) p.
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),l)
          I /\
       curve_over (complex_ring,l) h /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
       curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
       field_extension (complex_ring,l') (f o h) /\
       finite_extension (l,l') f /\ separable_extension (l,l') f /\
       curve_place (complex_ring,l) h p /\ gg IN ring_carrier l'
       ==> eventually
            (\z. curve_read_differential l h (tp,src,cmap,cinv) p
                  (curve_differential_trace (complex_ring,l,l') h f
                    (SND(kahler_module (complex_ring,l') (f o h)) gg
                      (kahler_d (complex_ring,l') (f o h)
                        (f (curve_uniformizer l p))))) z =
                 curve_eval (complex_ring,l) h (cinv p z)
                  (algebra_trace (l,l') f gg) *
                 complex_derivative
                  (\u. curve_eval (complex_ring,l) h (cinv p u)
                        (curve_uniformizer l p)) z)
            (at (cmap p p))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) (f:B->C)` ASSUME_TAC
    THENL [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_uniformizer l (p:B->bool) IN p /\
                  curve_uniformizer l p IN ring_carrier l` STRIP_ASSUME_TAC
    THENL [ASM_MESON_TAC[CURVE_UNIFORMIZER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `kahler_d (complex_ring,l') ((f:B->C) o (h:complex->B))
       (f (curve_uniformizer l p)) =
      kahler_lift (complex_ring,l) h
       (FST(kahler_module (complex_ring,l') (f o h)),
        \a y. SND(kahler_module (complex_ring,l') (f o h)) (f a) y)
       (\z. kahler_d (complex_ring,l') (f o h) (f z))
       (kahler_d (complex_ring,l) h (curve_uniformizer l p))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `complex_ring`; `l':C ring`;
                     `h:complex->B`; `(f:B->C) o (h:complex->B)`;
                     `I:complex->complex`; `f:B->C`]
        KAHLER_BASE_CHANGE_DERIVATION) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_I;
                   o_THM; I_THM] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
         `(FST(kahler_module (complex_ring,l') ((f:B->C) o (h:complex->B))),
           \a y. SND(kahler_module (complex_ring,l') (f o h)) (f a) y)`;
         `\z. kahler_d (complex_ring,l') ((f:B->C) o (h:complex->B)) (f z)`]
        KAHLER_LIFT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC]
        THEN
      DISCH_THEN(MP_TAC o SPEC `curve_uniformizer l (p:B->bool)` o CONJUNCT2)
        THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `l':C ring`; `h:complex->B`;
                   `f:B->C`; `gg:C`;
                   `kahler_d (complex_ring,l) (h:complex->B) (curve_uniformizer
                     l p)`]
      CURVE_DIFFERENTIAL_TRACE_SMUL_PULLBACK) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; KAHLER_D_IN_CARRIER] THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CURVE_TOWER_SEPARABLE_CHAR_0 THEN
      ASM_REWRITE_TAC[RING_CHAR_COMPLEX_RING];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`;
                   `tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                   `cmap:(B->bool)->(B->bool)->complex`;
                   `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`;
                   `curve_uniformizer l (p:B->bool)`;
                   `algebra_trace (l,l') (f:B->C) gg`]
      CURVE_READ_DIFFERENTIAL_SMUL_KAHLER_D) THEN
    ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1)) in
  let an195_vo = prove
   (`!(tp':A topology) (tp:B topology) (rm:A->B) (Uo:A->bool) (q:B).
       compact_space tp' /\ hausdorff_space tp /\ continuous_map (tp',tp) rm /\
       open_in tp' Uo /\ q IN topspace tp /\
       (!w. w IN topspace tp' /\ rm w = q ==> w IN Uo)
       ==> ?Vo. open_in tp Vo /\ q IN Vo /\
                (!w. w IN topspace tp' /\ rm w IN Vo ==> w IN Uo)`,
    REPEAT STRIP_TAC THEN
    EXISTS_TAC `topspace tp DIFF IMAGE (rm:A->B) (topspace tp' DIFF Uo)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_DIFF THEN REWRITE_TAC[OPEN_IN_TOPSPACE] THEN
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `tp':A topology` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_IN_COMPACT_SPACE THEN
      ASM_SIMP_TAC[CLOSED_IN_DIFF; CLOSED_IN_TOPSPACE];
      REWRITE_TAC[IN_DIFF; IN_IMAGE] THEN ASM_MESON_TAC[];
      REWRITE_TAC[IN_DIFF; IN_IMAGE] THEN ASM_MESON_TAC[]]) in
  let an207_plsub = prove
   (`!(l:B ring) (h:complex->B) w. curve_place (complex_ring,l) h w ==> w
     SUBSET ring_carrier l`,
    REWRITE_TAC[curve_place; valuation_subring] THEN MESON_TAC[subring_of;
      SUBSET]) in
  let an195_r0 = prove
   (`!(c:complex) (r1:real) (eps:real) (R:complex->complex) (s:complex->bool).
       &0 < r1 /\ &0 < eps /\ R continuous (at c) /\ R c = Cx(&0) /\ open s /\
         c IN s
       ==> ?r0. &0 < r0 /\ r0 <= r1 /\ ball(c,r0) SUBSET ball(c,r1) /\
                ball(c,r0) SUBSET s /\ (!z. z IN ball(c,r0) ==> norm(R z) <
                  eps)`,
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `open(s:complex->bool)` THEN REWRITE_TAC[OPEN_CONTAINS_BALL]
      THEN
    DISCH_THEN(MP_TAC o SPEC `c:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `(R:complex->complex) continuous (at c)` THEN
    REWRITE_TAC[continuous_at] THEN DISCH_THEN(MP_TAC o SPEC `eps:real`) THEN
    ASM_REWRITE_TAC[dist; COMPLEX_SUB_RZERO] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; IN_BALL; dist]) THEN
    EXISTS_TAC `min r1 (min d e)` THEN
    ASM_REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL; SUBSET; IN_BALL;
      dist] THEN
    ASM_MESON_TAC[NORM_SUB]) in
  let an208_cov = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv (l':C ring) (f:B->C)
      (tp':(C->bool)topology) (src':(C->bool)->(C->bool)->bool)
      (cmap':(C->bool)->(C->bool)->complex)
        (cinv':(C->bool)->complex->(C->bool))
      (p:B->bool) (r1:real) (eps:real) (R:complex->complex)
      (Z:(C->bool)->bool) (rho:(C->bool)->real).
       field_extension (complex_ring,l) h /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l) h /\ curve_over (complex_ring,l') (f o h) /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\
       compact_space tp /\ hausdorff_space tp /\
       curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
       curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
       compact_space tp' /\ hausdorff_space tp' /\
       curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
       algebraic_extension (l,l') f /\ curve_place (complex_ring,l) h p /\
       &0 < r1 /\ R analytic_on ball(cmap p p,r1) /\ R(cmap p p) = Cx(&0) /\
       &0 < eps /\
       (!w. w IN Z <=> curve_place (complex_ring,l') (f o h) w /\
                       !y. y IN ring_carrier l ==> (f y IN w <=> y IN p)) /\
       (!W. W IN Z ==> &0 < rho W)
       ==> ?r0. &0 < r0 /\ r0 <= r1 /\ ball(cmap p p,r0) SUBSET ball(cmap p p,
         r1) /\
                (!z. z IN ball(cmap p p,r0) ==> norm(R z) < eps) /\
                (!zeta w. zeta IN ball(cmap p p,r0) /\
                          curve_place (complex_ring,l') (f o h) w /\
                          (!y. y IN ring_carrier l ==> (f y IN w <=> y IN cinv
                            p zeta))
                          ==> w IN UNIONS {{x | x IN src' W /\
                                                cmap' W x IN ball(cmap' W W,rho
                                                  W / &2)} |
                                           W IN Z})`,
    REPEAT GEN_TAC THEN REWRITE_TAC[curve_complex_charts] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `h:complex->B`; `f:B->C`;
     `tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
     `cmap:(B->bool)->(B->bool)->complex`; `cinv:(B->bool)->complex->(B->bool)`;
     `tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
     `cmap':(C->bool)->(C->bool)->complex`;
       `cinv':(C->bool)->complex->(C->bool)`]
     CURVE_COMPLEX_CHARTS_RESTRICT_CONTINUOUS) THEN
    ASM_REWRITE_TAC[curve_complex_charts] THEN DISCH_TAC THEN
    ABBREV_TAC `Uo = UNIONS {{x | x IN (src':(C->bool)->(C->bool)->bool) W /\
       (cmap':(C->bool)->(C->bool)->complex) W x IN
       ball(cmap' W W,(rho:(C->bool)->real) W / &2)} | W IN
         (Z:(C->bool)->bool)}` THEN
    SUBGOAL_THEN `!W. W IN Z ==> curve_place (complex_ring,l') ((f:B->C) o
      (h:complex->B)) W`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `open_in (tp':(C->bool)topology) Uo` ASSUME_TAC THENL
     [EXPAND_TAC "Uo" THEN MATCH_MP_TAC OPEN_IN_UNIONS THEN
      REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `W:C->bool` THEN DISCH_TAC
        THEN
      MATCH_MP_TAC COMPLEX_CHARTED_SPACE_OPEN_PREIMAGE THEN
      ASM_REWRITE_TAC[OPEN_BALL; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`tp':(C->bool)topology`; `tp:(B->bool)topology`;
                   `\w:C->bool. {y | y IN ring_carrier l /\ (f:B->C) y IN w}`;
                   `Uo:(C->bool)->bool`; `p:B->bool`] an195_vo) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `w:C->bool` THEN STRIP_TAC
       THEN
      EXPAND_TAC "Uo" THEN REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN
      EXISTS_TAC `w:C->bool` THEN
      SUBGOAL_THEN `(w:C->bool) IN Z` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        UNDISCH_TAC `{y | y IN ring_carrier l /\ (f:B->C) y IN w} =
          (p:B->bool)` THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o SPEC
          `y:B`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < (rho:(C->bool)->real) w / &2` ASSUME_TAC THENL
       [SUBGOAL_THEN `&0 < (rho:(C->bool)->real) w` MP_TAC THENL
         [ASM_MESON_TAC[]; REAL_ARITH_TAC];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
                     `cmap':(C->bool)->(C->bool)->complex`;
                     `cinv':(C->bool)->complex->(C->bool)`; `w:C->bool`]
             COMPLEX_CHARTED_SPACE_CHART) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; STRIP_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[CENTRE_IN_BALL]];
      DISCH_THEN(X_CHOOSE_THEN `Vo:(B->bool)->bool` (STRIP_ASSUME_TAC o
        BETA_RULE))] THEN
    MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                   `cmap:(B->bool)->(B->bool)->complex`;
                   `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`]
           COMPLEX_CHARTED_SPACE_CHART) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`(cmap:(B->bool)->(B->bool)->complex) p p`; `r1:real`;
      `eps:real`;
                   `R:complex->complex`;
                   `ball((cmap:(B->bool)->(B->bool)->complex) p p,r1) INTER
                    IMAGE (cmap p) ((src:(B->bool)->(B->bool)->bool) p INTER
                      Vo)`]
           an195_r0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
        MATCH_MP_TAC ANALYTIC_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) p p,r1)` THEN
        ASM_REWRITE_TAC[CENTRE_IN_BALL];
        MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_BALL] THEN
        MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                       `cmap:(B->bool)->(B->bool)->complex`;
                       `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`;
                       `(src:(B->bool)->(B->bool)->bool) p INTER Vo`]
               COMPLEX_CHARTED_SPACE_OPEN_IMAGE) THEN
        ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        ASM_SIMP_TAC[IN_ELIM_THM; OPEN_IN_INTER; INTER_SUBSET];
        REWRITE_TAC[IN_INTER; CENTRE_IN_BALL; IN_IMAGE] THEN ASM_REWRITE_TAC[]
          THEN
        EXISTS_TAC `p:B->bool` THEN ASM_REWRITE_TAC[IN_INTER]];
      DISCH_THEN(X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `r0:real` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`zeta:complex`; `w:C->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(cinv:(B->bool)->complex->(B->bool)) p zeta IN Vo /\
                  cinv p zeta IN (src:(B->bool)->(B->bool)->bool) p`
                    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `(zeta:complex) IN IMAGE
       ((cmap:(B->bool)->(B->bool)->complex) p)
                     ((src:(B->bool)->(B->bool)->bool) p INTER Vo)` MP_TAC THENL
       [UNDISCH_TAC `ball((cmap:(B->bool)->(B->bool)->complex) p p,r0) SUBSET
                     ball(cmap p p,r1) INTER
                     IMAGE (cmap p) ((src:(B->bool)->(B->bool)->bool) p INTER
                       Vo)` THEN
        UNDISCH_TAC `(zeta:complex) IN
          ball((cmap:(B->bool)->(B->bool)->complex) p p,r0)` THEN
        SET_TAC[];
        REWRITE_TAC[IN_IMAGE; IN_INTER] THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:C->bool` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `Uo:(C->bool)->bool`)) (concl th)))
                         THEN
    EXPAND_TAC "Uo" THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
                  rhs(concl th) = `Uo:(C->bool)->bool`)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `{y | y IN ring_carrier l /\ (f:B->C) y IN w} =
                  (cinv:(B->bool)->complex->(B->bool)) p zeta`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
    ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`;
                   `(cinv:(B->bool)->complex->(B->bool)) p zeta`] an207_plsub)
                     THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN `(cinv:(B->bool)->complex->(B->bool)) p zeta IN topspace tp`
       MP_TAC THENL
       [ASM_MESON_TAC[OPEN_IN_SUBSET; SUBSET]; ASM_REWRITE_TAC[IN_ELIM_THM]];
      UNDISCH_TAC `~((y:B) IN ring_carrier l)` THEN SET_TAC[]]) in
  let an195_eps = prove
   (`!(Z:A->bool) (c:A->complex) (r:A->real) (R:A->complex->complex).
       FINITE Z /\
       (!W. W IN Z ==> (R W) continuous_on sphere(c W,r W) /\
                       (!u. u IN sphere(c W,r W) ==> ~(R W u = Cx(&0))))
       ==> ?eps. &0 < eps /\
                 !W u. W IN Z /\ u IN sphere(c W,r W) ==> eps <= norm(R W u)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`UNIONS (IMAGE (\W:A. IMAGE ((R:A->complex->complex) W) (sphere(c W,r
       W))) Z)`;
      `vec 0:complex`] SEPARATE_POINT_CLOSED) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC COMPACT_IMP_CLOSED THEN MATCH_MP_TAC COMPACT_UNIONS THEN
        ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
        ASM_MESON_TAC[COMPACT_SPHERE];
        REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_IMAGE; COMPLEX_VEC_0] THEN
        ASM_MESON_TAC[]];
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(R:A->complex->complex) W u`) THEN
      REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_IMAGE; DIST_0] THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[]]]) in
  let an195_sph = prove
   (`!(c:complex) (rho:real) (R:complex->complex).
       &0 < rho /\ (!u. u IN ball(c,rho) /\ ~(u = c) ==> ~(R u = Cx(&0)))
       ==> &0 < rho / &2 /\ cball(c,rho / &2) SUBSET ball(c,rho) /\
           sphere(c,rho / &2) SUBSET ball(c,rho) /\
           (!u. u IN sphere(c,rho / &2) ==> ~(u = c) /\ ~(R u = Cx(&0)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!u:complex. u IN sphere(c,rho / &2) ==> u IN ball(c,rho) /\
      ~(u = c)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_SPHERE; IN_BALL] THEN REPEAT STRIP_TAC THENL
       [ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `dist(c:complex,u) = rho / &2` THEN
        ASM_REWRITE_TAC[DIST_REFL] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REWRITE_TAC[SUBSET; IN_CBALL; IN_BALL] THEN REPEAT STRIP_TAC THEN
        ASM_REAL_ARITH_TAC;
      ASM_MESON_TAC[SUBSET];
      ASM_MESON_TAC[]]) in
  let an209_eps = prove
   (`!(Z:A->bool) (c:A->complex) (rho:A->real) (RR:A->complex->complex).
       FINITE Z /\
       (!W. W IN Z ==> &0 < rho W /\ RR W holomorphic_on ball(c W,rho W) /\
                       (!u. u IN ball(c W,rho W) /\ ~(u = c W) ==> ~(RR W u =
                         Cx(&0))))
       ==> ?eps. &0 < eps /\
                 !W u. W IN Z /\ u IN sphere(c W,rho W / &2) ==> eps <= norm(RR
                   W u)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Z:A->bool`; `c:A->complex`; `\W:A. (rho:A->real) W / &2`;
                   `RR:A->complex->complex`] an195_eps) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `W:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `W:A`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
        THEN
      MP_TAC(ISPECL [`(c:A->complex) W`; `(rho:A->real) W`;
                     `(RR:A->complex->complex) W`] an195_sph) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `ball((c:A->complex) W,(rho:A->real) W)` THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON];
        ASM_MESON_TAC[]];
      MESON_TAC[]]) in
  let an185_finphi = prove
   (`!(l:B ring) (h:complex->B) (x:B) (l':C ring) (f:B->C) (g:B->C).
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       field_extension (complex_ring,l') (f o h) /\
       algebraic_extension (l,l') f /\
       (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
       finite_extension (l,l') g
       ==> finite_extension (l,l') f`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(g:B->C) o (h:complex->B) = f o h` ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
      ASM_MESON_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
    SUBGOAL_THEN `finitely_generated_extension (complex_ring,l) (h:complex->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN EXISTS_TAC `x:B` THEN
      ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
    SUBGOAL_THEN
     `finitely_generated_extension (complex_ring,l') ((g:B->C) o
       (h:complex->B))`
    MP_TAC THENL
     [MATCH_MP_TAC FINITELY_GENERATED_EXTENSION_TRANS THEN
      EXISTS_TAC `l:B ring` THEN
      ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_EXTENSION];
      ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) f` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `field (l:B ring) /\ field (l':C ring)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:B->C`; `l:B ring`; `l':C ring`]
      RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `field_extension (l:B ring,
       subfield_generated l' (IMAGE (f:B->C) (ring_carrier l))) f /\
       field_extension
        (subfield_generated l' (IMAGE (f:B->C) (ring_carrier l)),l') I`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `algebraic_extension
        (subfield_generated l' (IMAGE (f:B->C) (ring_carrier l)),l') I`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:B->C`; `I:C->C`; `l:B ring`;
        `subfield_generated l' (IMAGE (f:B->C) (ring_carrier l))`;
        `l':C ring`] ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
      ASM_REWRITE_TAC[I_O_ID] THEN MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l':C ring`; `(f:B->C) o (h:complex->B)`;
      `IMAGE (f:B->C) (ring_carrier l)`]
      FINITELY_GENERATED_EXTENSION_ALGEBRAIC_FINITE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IMAGE_o] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
      ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; ring_homomorphism];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`f:B->C`; `I:C->C`; `l:B ring`;
        `subfield_generated l' (IMAGE (f:B->C) (ring_carrier l))`;
        `l':C ring`] FINITE_EXTENSION_EQ_IMAGE) THEN
    ASM_SIMP_TAC[IMAGE_I; CARRIER_SUBFIELD_GENERATED_SUBFIELD]) in
  let an209_fld = prove
   (`!(l:B ring) (h:complex->B) (x:B) (l':C ring) (f:B->C) (g:B->C).
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       curve_over (complex_ring,l) h /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l') (f o h) /\
       algebraic_extension (l,l') f /\
       (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
       finite_extension (l,l') g
       ==> finite_extension (l,l') f /\ separable_extension (l,l') f /\
           curve_has_principal_divisors (complex_ring,l') (f o h) /\
           (!w. curve_place (complex_ring,l) h w
                ==> curve_place_degree (complex_ring,l) h w = 1) /\
           (!w. curve_place (complex_ring,l') (f o h) w
                ==> curve_place_degree (complex_ring,l') (f o h) w = 1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `finite_extension (l,l') (f:B->C)` ASSUME_TAC THENL
     [MATCH_MP_TAC an185_finphi THEN
      MAP_EVERY EXISTS_TAC [`h:complex->B`; `x:B`; `g:B->C`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_char(l:B ring) = 0` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
        RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[RING_CHAR_COMPLEX_RING; FIELD_COMPLEX_RING] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[field_extension]) THEN
      ASM_MESON_TAC[ring_monomorphism; FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN `separable_extension (l,l') (f:B->C)` ASSUME_TAC THENL
     [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_HAS_PRINCIPAL_DIVISORS_SEPARABLE THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CURVE_HAS_PRINCIPAL_DIVISORS_TRANSCENDENTAL THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[RING_CHAR_COMPLEX_RING];
      ASM_MESON_TAC[CURVE_PLACE_DEGREE_COMPLEX]]) in
  let an194_gg = prove
   (`!k l (h:A->B) u t om.
          field_extension (k,l) h /\ u IN ring_carrier l /\ t IN ring_carrier l
            /\
          module_span l (kahler_module (k,l) h) {kahler_d (k,l) h u} =
          group_carrier(FST(kahler_module (k,l) h)) /\
          ~(kahler_d (k,l) h t = group_id(FST(kahler_module (k,l) h))) /\
          om IN group_carrier(FST(kahler_module (k,l) h))
          ==> ?g. g IN ring_carrier l /\
                  om = SND(kahler_module (k,l) h) g (kahler_d (k,l) h t)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
                   `SND(kahler_module (k,l) (h:A->B))`;
                   `kahler_d (k,l) (h:A->B) u`] MODULE_SPAN_SING) THEN
    REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `kahler_d (k,l) (h:A->B) t IN group_carrier(FST(kahler_module (k,l) h))`
    MP_TAC THENL [ASM_SIMP_TAC[KAHLER_D_IN_CARRIER]; ALL_TAC] THEN
    UNDISCH_TAC `om IN group_carrier(FST(kahler_module (k,l) (h:A->B)))` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(a:B = ring_0 l)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `~(kahler_d (k,l) (h:A->B) t = group_id(FST(kahler_module (k,l) h)))`
         THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
                     `SND(kahler_module (k,l) (h:A->B))`] MODULE_0_SMUL) THEN
      REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[KAHLER_D_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l (ring_mul l c (ring_inv l a)) a = c:B` ASSUME_TAC
      THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_RID];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul l c (ring_inv l (a:B))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM KAHLER_MODULE_MUL_SMUL; RING_MUL; RING_INV;
                 KAHLER_D_IN_CARRIER]) in
  let an194_gg2 = prove
   (`!k l (h:A->B) x w t om.
          perfect_field k /\ ring_char k = 0 /\
          finitely_generated_extension (k,l) h /\ curve_over (k,l) h /\
          curve_place (k,l) h w /\ x IN ring_carrier l /\
          algebraic_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          t IN ring_carrier l /\ ~(curve_ord l w t = &0) /\
          om IN group_carrier(FST(kahler_module (k,l) h))
          ==> ?g. g IN ring_carrier l /\
                  om = SND(kahler_module (k,l) h) g (kahler_d (k,l) h t)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION)
      THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `~(kahler_d (k,l) (h:A->B) t = group_id(FST(kahler_module (k,l) h)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_KAHLER_D_NONZERO_CHAR0 THEN
      MAP_EVERY EXISTS_TAC [`x:B`; `w:B->bool`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC an194_gg THEN EXISTS_TAC `curve_uniformizer l (w:B->bool)` THEN
    ASM_SIMP_TAC[CURVE_DCOORD_GENERATES]) in
  let an194_xp = prove
   (`!(l:B ring) (h:complex->B) (x:B) (l':C ring) (f:B->C) (g:B->C).
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l') (f o h) /\
       algebraic_extension (l,l') f /\
       (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
       finite_extension (l,l') g
       ==> f x IN ring_carrier l' /\
           transcendental_over (complex_ring,l') (f o h) (f x) /\
           finite_extension
            (subfield_generated l'
              (f x INSERT IMAGE (f o h) (ring_carrier complex_ring)),l') I /\
           finitely_generated_extension (complex_ring,l') (f o h)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `l':C ring`;
      `f:B->C`; `g:B->C`] an185_finphi) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) f` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `l':C ring`; `h:complex->B`;
      `f:B->C`; `x:B`] TRANSCENDENTAL_OVER_FIELD_EXTENSION_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `finitely_generated_extension (complex_ring,l) (h:complex->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN EXISTS_TAC `x:B` THEN
      ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
    SUBGOAL_THEN
     `finitely_generated_extension (complex_ring,l') ((f:B->C) o
       (h:complex->B))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITELY_GENERATED_EXTENSION_TRANS THEN
      EXISTS_TAC `l:B ring` THEN
      ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_EXTENSION]; ALL_TAC] THEN
    ASM_SIMP_TAC[CURVE_OVER_FINITE_TRANSCENDENTAL]) in
  let an187_ordpos = prove
   (`!(l:B ring) (h:complex->B) (l':C ring) (f:B->C) p w.
       field_extension (complex_ring,l) h /\ algebraic_extension (l,l') f /\
       curve_place (complex_ring,l) h p /\
       curve_place (complex_ring,l') (f o h) w /\
       {y | y IN ring_carrier l /\ f y IN w} = p
       ==> &0 < curve_ord l' w (f (curve_uniformizer l p))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) f` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `!y. y IN ring_carrier l ==> ((f:B->C) y IN w <=> y IN p)`
    ASSUME_TAC THENL
     [EXPAND_TAC "p" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `p:B->bool`]
      CURVE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `l':C ring`; `h:complex->B`;
      `f:B->C`; `p:B->bool`; `w:C->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `l':C ring`; `h:complex->B`;
      `f:B->C`; `p:B->bool`; `w:C->bool`; `curve_uniformizer l (p:B->bool)`]
      CURVE_ORD_RESTRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_LT]) in
  let an188_zero = prove
   (`!(l:B ring) (h:complex->B) (l':C ring) tp' src' cmap' cinv' (f:B->C) p
      (w:C->bool) (nbd:(C->bool)->bool).
       field_extension (complex_ring,l) h /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l') (f o h) /\
       curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
       complex_manifold (tp',src',cmap',cinv') /\ hausdorff_space tp' /\
       curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
       algebraic_extension (l,l') f /\ curve_place (complex_ring,l) h p /\
       curve_place (complex_ring,l') (f o h) w /\
       {y | y IN ring_carrier l /\ f y IN w} = p /\
       open_in tp' nbd /\ w IN nbd
       ==> ?rho. &0 < rho /\
                 ball(cmap' w w,rho) SUBSET IMAGE (cmap' w) (src' w) /\
                 (!z. z IN ball(cmap' w w,rho)
                      ==> cinv' w z IN nbd /\
                          f (curve_uniformizer l p) IN cinv' w z) /\
                 (\z. curve_eval (complex_ring,l') (f o h) (cinv' w z)
                       (f (curve_uniformizer l p))) analytic_on
                 ball(cmap' w w,rho) /\
                 curve_eval (complex_ring,l') (f o h) (cinv' w (cmap' w w))
                  (f (curve_uniformizer l p)) = Cx(&0) /\
                 (!z. z IN ball(cmap' w w,rho) /\ ~(z = cmap' w w)
                      ==> ~(curve_eval (complex_ring,l') (f o h) (cinv' w z)
                             (f (curve_uniformizer l p)) = Cx(&0)) /\
                          ~(complex_derivative
                             (\z. curve_eval (complex_ring,l') (f o h)
                                   (cinv' w z) (f (curve_uniformizer l p))) z =
                            Cx(&0)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < curve_ord l' w ((f:B->C) (curve_uniformizer l p))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC an187_ordpos THEN EXISTS_TAC `h:complex->B` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) f` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `p:B->bool`]
      CURVE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:B->C) (curve_uniformizer l p) IN ring_carrier l'`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_homomorphism (l:B ring,l':C ring) f` MP_TAC THENL
       [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((f:B->C) (curve_uniformizer l p) = ring_0 l')`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `&0 < curve_ord l' w ((f:B->C) (curve_uniformizer l p))` THEN
      ASM_REWRITE_TAC[curve_ord; INT_LT_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `((f:B->C) o (h:complex->B)) (Cx(&0)) = ring_0 l'` ASSUME_TAC
      THENL
     [MP_TAC(ISPECL [`complex_ring`; `l':C ring`; `(f:B->C) o (h:complex->B)`]
        RING_HOMOMORPHISM_0) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l':C ring`; `(f:B->C) o (h:complex->B)`;
      `tp':(C->bool)topology`;
      `src':(C->bool)->(C->bool)->bool`; `cmap':(C->bool)->(C->bool)->complex`;
      `cinv':(C->bool)->complex->(C->bool)`; `w:C->bool`;
      `(f:B->C) (curve_uniformizer l p)`; `Cx(&0)`; `nbd:(C->bool)->bool`]
      CURVE_COMPLEX_CHARTS_ZERO_LOCAL_DATA) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO]) in
  let an188_readd = prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (v:B->bool) (t:B)
      (n:num) (gg:num->B).
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       curve_over (complex_ring,l) h /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
       curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
       curve_place (complex_ring,l) h v /\ t IN v /\
       (!i. i < n ==> gg i IN ring_carrier l)
       ==> ?e. &0 < e /\
               !i z. i < n /\ &0 < dist(z,cmap v v) /\ dist(z,cmap v v) < e
                     ==> curve_read_differential (l:B ring) (h:complex->B)
          (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
           cmap:(B->bool)->(B->bool)->complex,
           cinv:(B->bool)->complex->(B->bool)) (v:B->bool)
          (SND(kahler_module (complex_ring,l) h) ((gg:num->B) i)
            (kahler_d (complex_ring,l) h (t:B))) z =
         curve_eval (complex_ring,l) h (cinv v z) (gg i) *
         complex_derivative (\u. curve_eval (complex_ring,l) h (cinv v u) t) z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `n = 0` THENL
     [EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[LT; REAL_LT_01]; ALL_TAC] THEN
    SUBGOAL_THEN `~({i:num | i < n} = {})` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `0` THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> eventually (\z. curve_read_differential (l:B ring) (h:complex->B)
          (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
           cmap:(B->bool)->(B->bool)->complex,
           cinv:(B->bool)->complex->(B->bool)) (v:B->bool)
          (SND(kahler_module (complex_ring,l) h) ((gg:num->B) i)
            (kahler_d (complex_ring,l) h (t:B))) z =
         curve_eval (complex_ring,l) h (cinv v z) (gg i) *
         complex_derivative (\u. curve_eval (complex_ring,l) h (cinv v u) t) z)
               (at ((cmap:(B->bool)->(B->bool)->complex) v v))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`;
        `tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
        `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `v:B->bool`; `t:B`;
        `(gg:num->B) i`] CURVE_READ_DIFFERENTIAL_SMUL_KAHLER_D) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`at ((cmap:(B->bool)->(B->bool)->complex) v v)`;
      `\i z. curve_read_differential (l:B ring) (h:complex->B)
          (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
           cmap:(B->bool)->(B->bool)->complex,
           cinv:(B->bool)->complex->(B->bool)) (v:B->bool)
          (SND(kahler_module (complex_ring,l) h) ((gg:num->B) i)
            (kahler_d (complex_ring,l) h (t:B))) z =
         curve_eval (complex_ring,l) h (cinv v z) (gg i) *
         complex_derivative (\u. curve_eval (complex_ring,l) h (cinv v u) t)
           z`; `{i:num | i < n}`] EVENTUALLY_FORALL) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    REWRITE_TAC[EVENTUALLY_AT] THEN MATCH_MP_TAC MONO_EXISTS THEN
    MESON_TAC[]) in
  let an188_transl = prove
   (`!(l:B ring) (h:complex->B) (x:B) (l':C ring) (f:B->C) (g:B->C).
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l') (f o h) /\
       algebraic_extension (l,l') f /\
       (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
       finite_extension (l,l') g
       ==> transcendental_over (complex_ring,l') (f o h) (f x) /\
           finite_extension
            (subfield_generated l'
              (f x INSERT IMAGE (f o h) (ring_carrier complex_ring)),l') I`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `l':C ring`;
      `f:B->C`; `g:B->C`] an185_finphi) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) f` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `field (l:B ring) /\ field (l':C ring)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[transcendental_over] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `ring_homomorphism (l:B ring,l':C ring) f` MP_TAC THENL
         [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`h:complex->B`; `f:B->C`; `complex_ring`; `l:B ring`;
        `l':C ring`; `x:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                   FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
      ASM_MESON_TAC[transcendental_over];
      ALL_TAC] THEN
    ABBREV_TAC
     `s = (x:B) INSERT IMAGE (h:complex->B) (ring_carrier complex_ring)` THEN
    SUBGOAL_THEN
     `(f:B->C) x INSERT IMAGE (f o h) (ring_carrier complex_ring) =
      IMAGE f (s:B->bool)`
    SUBST1_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[IMAGE_CLAUSES; IMAGE_o]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN ASM_REWRITE_TAC[INSERT_SUBSET] THEN
      SUBGOAL_THEN `ring_homomorphism (complex_ring,l:B ring) h` MP_TAC THENL
       [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
        SIMP_TAC[ring_homomorphism]];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (subfield_generated l (s:B->bool),l) I`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `field (subfield_generated l (s:B->bool))` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `f:B->C`; `s:B->bool`]
      SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:B->B`; `f:B->C`; `subfield_generated l (s:B->bool)`;
      `l:B ring`; `l':C ring`] FIELD_EXTENSION_TRANS) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:B->B`; `f:B->C`; `subfield_generated l (s:B->bool)`;
      `l:B ring`; `l':C ring`] FINITE_EXTENSION_TRANS_EQ) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:B->C`; `I:C->C`; `subfield_generated l (s:B->bool)`;
      `subfield_generated l' (IMAGE (f:B->C) s)`; `l':C ring`]
      FINITE_EXTENSION_EQ_IMAGE) THEN
    ASM_REWRITE_TAC[IMAGE_I; FIELD_EXTENSION_SUBFIELD_GENERATED]) in
  let an188_nbd = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv (l':C ring) tp' src' cmap'
      cinv' (f:B->C) p (r1:real) (w:C->bool) (ov:(C->bool)->bool).
       field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\
       compact_space tp /\ hausdorff_space tp /\
       curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l') (f o h) /\
       curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
       hausdorff_space tp' /\
       curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
       algebraic_extension (l,l') f /\
       curve_place (complex_ring,l) h p /\ &0 < r1 /\
       curve_place (complex_ring,l') (f o h) w /\
       {y | y IN ring_carrier l /\ f y IN w} = p /\
       open_in tp' ov /\ w IN ov
       ==> ?nbd. open_in tp' nbd /\ w IN nbd /\ nbd SUBSET ov /\
                 !v. v IN nbd
                     ==> {y | y IN ring_carrier l /\ f y IN v} IN src p /\
                         cmap p {y | y IN ring_carrier l /\ f y IN v} IN
                         ball(cmap p p,r1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `complex_charted_space (tp,src,cmap,cinv) /\ (p:B->bool) IN topspace tp /\
      (w:C->bool) IN topspace tp'`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[curve_complex_charts]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:B->bool) IN src p` ASSUME_TAC THENL
     [ASM_MESON_TAC[complex_charted_space]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `h:complex->B`; `f:B->C`;
      `tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `tp':(C->bool)topology`;
      `src':(C->bool)->(C->bool)->bool`; `cmap':(C->bool)->(C->bool)->complex`;
      `cinv':(C->bool)->complex->(C->bool)`]
      CURVE_COMPLEX_CHARTS_RESTRICT_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC
     `ov INTER {v | v IN topspace tp' /\
                    {y | y IN ring_carrier l /\ (f:B->C) y IN v} IN
                    {y | y IN src p /\ (cmap:(B->bool)->(B->bool)->complex) p y
                      IN
                     ball(cmap (p:B->bool) p,r1)}}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `tp:(B->bool)topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC COMPLEX_CHARTED_SPACE_OPEN_PREIMAGE THEN
      EXISTS_TAC `cinv:(B->bool)->complex->(B->bool)` THEN
      ASM_REWRITE_TAC[OPEN_BALL];
      ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; CENTRE_IN_BALL];
      REWRITE_TAC[INTER_SUBSET];
      REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN MESON_TAC[]]) in
  let an189_locdata = prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (l':C ring) tp' src'
     cmap'
     cinv' (f:B->C) (g:B->C) (n:num) (b:num->(B->B)->bool) p0 p (r1:real)
     (w:C->bool) (ov:(C->bool)->bool) (gg:num->C).
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          curve_over (complex_ring,l) h /\
          curve_complex_charts l h (tp,src,cmap,cinv) /\
          complex_manifold (tp,src,cmap,cinv) /\
          compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
          curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
          field_extension (complex_ring,l') (f o h) /\
          curve_over (complex_ring,l') (f o h) /\
          curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
          complex_manifold (tp',src',cmap',cinv') /\
          compact_space tp' /\ hausdorff_space tp' /\ connected_space tp' /\
          curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
          algebraic_extension (l,l') f /\ algebraic_extension (l,l') g /\
          (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
          finite_extension (l,l') g /\
          (!i. i < n
               ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h))
                 /\
                   !v. curve_place (complex_ring,l) h v
                       ==> ?q. q IN v /\
                               b i = SND(kahler_module (complex_ring,l) h) q
                                      (kahler_d (complex_ring,l) h
                                        (curve_uniformizer l v))) /\
          curve_place (complex_ring,l) h p0 /\ curve_place (complex_ring,l) h p
            /\
          (!i. i < n
               ==> gg i IN ring_carrier l' /\
                   kahler_lift (complex_ring,l) h
                    (FST(kahler_module (complex_ring,l') (f o h)),
                     \a y. SND(kahler_module (complex_ring,l') (f o h)) (g a) y)
                    (\q. kahler_d (complex_ring,l') (f o h) (g q)) (b i) =
                   SND(kahler_module (complex_ring,l') (f o h)) (gg i)
                    (kahler_d (complex_ring,l') (f o h)
                      (f (curve_uniformizer l p)))) /\
          &0 < r1 /\ curve_place (complex_ring,l') (f o h) w /\
          {y | y IN ring_carrier l /\ f y IN w} = p /\
          open_in tp' ov /\ w IN ov
          ==> ?rho Psi.
                &0 < rho /\
                ball(cmap' w w,rho) SUBSET IMAGE (cmap' w) (src' w) /\
                (!u. u IN ball(cmap' w w,rho)
                     ==> cinv' w u IN ov /\
                         f (curve_uniformizer l p) IN cinv' w u /\
                         {y | y IN ring_carrier l /\ f y IN cinv' w u} IN src p
                           /\
                         cmap p {y | y IN ring_carrier l /\ f y IN cinv' w u} IN
                         ball(cmap p p,r1)) /\
                (\z. curve_eval (complex_ring,l') (f o h) (cinv' w z)
                      (f (curve_uniformizer l p))) holomorphic_on
                ball(cmap' w w,rho) /\
                curve_eval (complex_ring,l') (f o h) (cinv' w (cmap' w w))
                 (f (curve_uniformizer l p)) = Cx(&0) /\
                (!i. i < n ==> (Psi i) holomorphic_on ball(cmap' w w,rho)) /\
                (!u. u IN ball(cmap' w w,rho)
                     ==> RESTRICTION {i | i < n}
                          (\i. curve_abel_jacobi_vec l h (tp,src,cmap,cinv) n b
                            p0
                                {y | y IN ring_carrier l /\ g y IN cinv' w u} i
                                  -
                               curve_abel_jacobi_vec l h (tp,src,cmap,cinv) n b
                                 p0
                                {y | y IN ring_carrier l /\ g y IN w} i -
                               (Psi i u - Psi i (cmap' w w))) IN
                         curve_period_lattice l h (tp,src,cmap,cinv) n b) /\
                (!u. u IN ball(cmap' w w,rho) /\ ~(u = cmap' w w)
                     ==> ~(curve_eval (complex_ring,l') (f o h) (cinv' w u)
                            (f (curve_uniformizer l p)) = Cx(&0)) /\
                         ~(complex_derivative
                            (\z. curve_eval (complex_ring,l') (f o h) (cinv' w
                              z)
                                  (f (curve_uniformizer l p))) u = Cx(&0)) /\
                         (!i. i < n
                              ==> (Psi i has_complex_derivative
                                   (curve_eval (complex_ring,l') (f o h)
                                     (cinv' w u) (gg i) *
                                    complex_derivative
                                     (\z. curve_eval (complex_ring,l') (f o h)
                                           (cinv' w z)
                                           (f (curve_uniformizer l p))) u))
                                  (at u)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `l':C ring`; `f:B->C`;
      `g:B->C`] an188_transl) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `p:B->bool`]
      CURVE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:B->C) (curve_uniformizer l p) IN w` ASSUME_TAC THENL
     [UNDISCH_TAC `curve_uniformizer (l:B ring) p IN p` THEN
      EXPAND_TAC "p" THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`;
      `tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
      `cmap':(C->bool)->(C->bool)->complex`;
      `cinv':(C->bool)->complex->(C->bool)`; `f:B->C`; `p:B->bool`;
      `r1:real`; `w:C->bool`; `ov:(C->bool)->bool`] an188_nbd) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `nbd:(C->bool)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `l':C ring`;
      `tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
      `cmap':(C->bool)->(C->bool)->complex`;
      `cinv':(C->bool)->complex->(C->bool)`; `f:B->C`; `p:B->bool`;
      `w:C->bool`; `nbd:(C->bool)->bool`] an188_zero) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `rho1:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`;
      `(f:B->C) o (h:complex->B)`; `(f:B->C) x`;
      `tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
      `cmap':(C->bool)->(C->bool)->complex`;
      `cinv':(C->bool)->complex->(C->bool)`; `g:B->C`; `n:num`;
      `b:num->(B->B)->bool`; `p0:B->bool`; `w:C->bool`]
      CURVE_ABEL_JACOBI_VEC_LOCAL_RESTRICT) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `r2:real` MP_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `Psi:num->complex->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`l':C ring`; `(f:B->C) o (h:complex->B)`; `(f:B->C) x`;
      `tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
      `cmap':(C->bool)->(C->bool)->complex`;
      `cinv':(C->bool)->complex->(C->bool)`; `w:C->bool`;
      `(f:B->C) (curve_uniformizer l p)`; `n:num`; `gg:num->C`]
      an188_readd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!u. u IN ball((cmap':(C->bool)->(C->bool)->complex) w w,
                    min rho1 (min r2 e))
          ==> u IN ball(cmap' w w,rho1) /\ u IN ball(cmap' w w,r2) /\
              dist(u,cmap' w w) < e`
    ASSUME_TAC THENL
     [X_GEN_TAC `u:complex` THEN REWRITE_TAC[IN_BALL] THEN
      MP_TAC(ISPECL [`u:complex`;
        `(cmap':(C->bool)->(C->bool)->complex) w w`] DIST_SYM) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `min rho1 (min r2 e)` THEN
    EXISTS_TAC `Psi:num->complex->complex` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_MIN];
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `u IN ball((cmap':(C->bool)->(C->bool)->complex) w w,rho1)`
        ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `ball((cmap':(C->bool)->(C->bool)->complex) w w,rho1) SUBSET
        IMAGE (cmap' w) (src' w)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `u IN ball((cmap':(C->bool)->(C->bool)->complex) w w,rho1)`
        ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(cinv':(C->bool)->complex->(C->bool)) w u IN nbd /\
                    (f:B->C) (curve_uniformizer l p) IN cinv' w u`
                      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `(nbd:(C->bool)->bool) SUBSET ov` THEN REWRITE_TAC[SUBSET]
         THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `ball((cmap':(C->bool)->(C->bool)->complex) w w,rho1)` THEN
      ASM_SIMP_TAC[ANALYTIC_IMP_HOLOMORPHIC] THEN REWRITE_TAC[SUBSET] THEN
        ASM_SIMP_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN SIMP_TAC[HOLOMORPHIC_ON_OPEN;
        OPEN_BALL] THEN
      X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `u IN ball((cmap':(C->bool)->(C->bool)->complex) w w,r2)`
        ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> if free_in `Psi:num->complex->complex` (concl th)
        then MP_TAC(SPECL [`i:num`; `u:complex`] th) else NO_TAC) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
      X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `u IN ball((cmap':(C->bool)->(C->bool)->complex) w w,r2)`
        ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> if free_in `Psi:num->complex->complex` (concl th)
        then MATCH_MP_TAC th else NO_TAC) THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `u:complex` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `u IN ball((cmap':(C->bool)->(C->bool)->complex) w w,rho1) /\
        u IN ball(cmap' w w,r2) /\ dist(u,cmap' w w) < e`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < dist(u,(cmap':(C->bool)->(C->bool)->complex) w w)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[DIST_POS_LT]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> if free_in `e:real` (concl th)
        then MP_TAC(SPECL [`i:num`; `u:complex`] th) else NO_TAC) THEN
      FIRST_X_ASSUM(fun th -> if free_in `Psi:num->complex->complex` (concl th)
        then MP_TAC(SPECL [`i:num`; `u:complex`] th) else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
      DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]]) in
  let an190_finclosed = prove
   (`!top:A topology. hausdorff_space top
           ==> !s. FINITE s ==> s SUBSET topspace top ==> closed_in top s`,
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[CLOSED_IN_EMPTY; INSERT_SUBSET] THEN REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[SET_RULE `(x:A) INSERT s = {x} UNION s`] THEN
    MATCH_MP_TAC CLOSED_IN_UNION THEN ASM_SIMP_TAC[CLOSED_IN_HAUSDORFF_SING]) in
  let an190_ordnbd = prove
   (`!(l':C ring) (k:complex->C) (x':C) (tp':(C->bool)topology) src' cmap' cinv'
      (w:C->bool) (n:num) (gg:num->C).
          field_extension (complex_ring,l') k /\
          transcendental_over (complex_ring,l') k x' /\
          finite_extension
           (subfield_generated l' (x' INSERT IMAGE k (ring_carrier
             complex_ring)),l') I /\
          curve_complex_charts l' k (tp',src',cmap',cinv') /\ hausdorff_space
            tp' /\
          curve_place (complex_ring,l') k w /\ (!i. i < n ==> gg i IN
            ring_carrier l')
          ==> ?nbd0. open_in tp' nbd0 /\ w IN nbd0 /\
                     !v i. v IN nbd0 /\ ~(v = w) /\ i < n ==> curve_ord l' v
                       (gg i) = &0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `S = UNIONS {{v | curve_place (complex_ring,l') (k:complex->C) v
      /\
                                 ~(curve_ord l' v ((gg:num->C) i) = &0)} | i <
                                   n}` THEN
    SUBGOAL_THEN `!v. v IN (S:(C->bool)->bool) <=>
                      curve_place (complex_ring,l') (k:complex->C) v /\
                      ?i. i < n /\ ~(curve_ord l' v ((gg:num->C) i) = &0)`
                        ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN
       MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE (S:(C->bool)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
      REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN X_GEN_TAC `i:num` THEN
        DISCH_TAC THEN
      MATCH_MP_TAC CURVE_ORD_SUPPORT_FINITE_TRANSCENDENTAL THEN EXISTS_TAC
        `x':C` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `topspace tp' = {v | curve_place (complex_ring,l')
      (k:complex->C) v}` ASSUME_TAC THENL
     [UNDISCH_TAC `curve_complex_charts l' (k:complex->C) (tp',src',cmap',
       cinv')` THEN
      SIMP_TAC[curve_complex_charts];
      ALL_TAC] THEN
    EXISTS_TAC `topspace tp' DIFF ((S:(C->bool)->bool) DELETE w)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_DIFF THEN REWRITE_TAC[OPEN_IN_TOPSPACE] THEN
      MP_TAC(ISPEC `tp':(C->bool)topology` an190_finclosed) THEN
        ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
        ASM_REWRITE_TAC[FINITE_DELETE] THEN
      ASM_REWRITE_TAC[SUBSET; IN_DELETE; IN_ELIM_THM] THEN MESON_TAC[];
      ASM_REWRITE_TAC[IN_DIFF; IN_DELETE; IN_ELIM_THM];
      ASM_REWRITE_TAC[IN_DIFF; IN_DELETE; IN_ELIM_THM] THEN MESON_TAC[]]) in
  let an194_hloc = prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (l':C ring) tp' src'
     cmap'
     cinv' (f:B->C) (g:B->C) (n:num) (b:num->(B->B)->bool) p0 p (r1:real)
     (w:C->bool) (ov:(C->bool)->bool).
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          curve_over (complex_ring,l) h /\
          curve_complex_charts l h (tp,src,cmap,cinv) /\
          complex_manifold (tp,src,cmap,cinv) /\
          compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
          curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
          field_extension (complex_ring,l') (f o h) /\
          curve_over (complex_ring,l') (f o h) /\
          curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
          complex_manifold (tp',src',cmap',cinv') /\
          compact_space tp' /\ hausdorff_space tp' /\ connected_space tp' /\
          curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
          algebraic_extension (l,l') f /\ algebraic_extension (l,l') g /\
          (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
          finite_extension (l,l') g /\
          (!i. i < n
               ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h))
                 /\
                   !v. curve_place (complex_ring,l) h v
                       ==> ?q. q IN v /\
                               b i = SND(kahler_module (complex_ring,l) h) q
                                      (kahler_d (complex_ring,l) h
                                        (curve_uniformizer l v))) /\
          curve_place (complex_ring,l) h p0 /\ curve_place (complex_ring,l) h p
            /\
          &0 < r1 /\ curve_place (complex_ring,l') (f o h) w /\
          {y | y IN ring_carrier l /\ f y IN w} = p /\
          open_in tp' ov /\ w IN ov
          ==> ?(gg:num->C) (nbd0:(C->bool)->bool).
                 (!i. i < n
                     ==> gg i IN ring_carrier l' /\
                         kahler_lift (complex_ring,l) h
                          (FST(kahler_module (complex_ring,l') (f o h)),
                           \a y. SND(kahler_module (complex_ring,l') (f o h))
                             (g a) y)
                          (\q. kahler_d (complex_ring,l') (f o h) (g q)) (b i) =
                         SND(kahler_module (complex_ring,l') (f o h)) (gg i)
                          (kahler_d (complex_ring,l') (f o h)
                            (f (curve_uniformizer l p)))) /\
                open_in tp' nbd0 /\ w IN nbd0 /\
                (!v i. v IN nbd0 /\ ~(v = w) /\ i < n ==> curve_ord l' v (gg i)
                  = &0) /\
                ?rho Psi.
                &0 < rho /\
                ball(cmap' w w,rho) SUBSET IMAGE (cmap' w) (src' w) /\
                (!u. u IN ball(cmap' w w,rho)
                     ==> cinv' w u IN ov INTER nbd0 /\
                         f (curve_uniformizer l p) IN cinv' w u /\
                         {y | y IN ring_carrier l /\ f y IN cinv' w u} IN src p
                           /\
                         cmap p {y | y IN ring_carrier l /\ f y IN cinv' w u} IN
                         ball(cmap p p,r1)) /\
                (\z. curve_eval (complex_ring,l') (f o h) (cinv' w z)
                      (f (curve_uniformizer l p))) holomorphic_on
                ball(cmap' w w,rho) /\
                curve_eval (complex_ring,l') (f o h) (cinv' w (cmap' w w))
                 (f (curve_uniformizer l p)) = Cx(&0) /\
                (!i. i < n ==> (Psi i) holomorphic_on ball(cmap' w w,rho)) /\
                (!u. u IN ball(cmap' w w,rho)
                     ==> RESTRICTION {i | i < n}
                          (\i. curve_abel_jacobi_vec l h (tp,src,cmap,cinv) n b
                            p0
                                {y | y IN ring_carrier l /\ g y IN cinv' w u} i
                                  -
                               curve_abel_jacobi_vec l h (tp,src,cmap,cinv) n b
                                 p0
                                {y | y IN ring_carrier l /\ g y IN w} i -
                               (Psi i u - Psi i (cmap' w w))) IN
                         curve_period_lattice l h (tp,src,cmap,cinv) n b) /\
                (!u. u IN ball(cmap' w w,rho) /\ ~(u = cmap' w w)
                     ==> ~(curve_eval (complex_ring,l') (f o h) (cinv' w u)
                            (f (curve_uniformizer l p)) = Cx(&0)) /\
                         ~(complex_derivative
                            (\z. curve_eval (complex_ring,l') (f o h) (cinv' w
                              z)
                                  (f (curve_uniformizer l p))) u = Cx(&0)) /\
                         (!i. i < n
                              ==> (Psi i has_complex_derivative
                                   (curve_eval (complex_ring,l') (f o h)
                                     (cinv' w u) (gg i) *
                                    complex_derivative
                                     (\z. curve_eval (complex_ring,l') (f o h)
                                           (cinv' w z)
                                           (f (curve_uniformizer l p))) u))
                                  (at u)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `l':C ring`;
      `f:B->C`; `g:B->C`] an194_xp) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) f /\
                  field_extension (l:B ring,l':C ring) g` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
       FINITE_IMP_ALGEBRAIC_EXTENSION];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (complex_ring,complex_ring)
      (I:complex->complex)`
    ASSUME_TAC THENL
     [REWRITE_TAC[field_extension; FIELD_COMPLEX_RING; RING_MONOMORPHISM_I];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `p:B->bool`]
      CURVE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:B->C) (curve_uniformizer l p) IN ring_carrier l'`
    ASSUME_TAC THENL
     [UNDISCH_TAC `field_extension (l:B ring,l':C ring) f` THEN
      REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism] THEN
      STRIP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(curve_ord l' w ((f:B->C) (curve_uniformizer l p)) = &0)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `l':C ring`; `f:B->C`;
                     `p:B->bool`; `w:C->bool`] an187_ordpos) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?gg:num->C. (!i. i < n
               ==> gg i IN ring_carrier (l':C ring) /\
                   kahler_lift (complex_ring,(l:B ring)) (h:complex->B)
                    (FST(kahler_module (complex_ring,l') ((f:B->C) o h)),
                     \a y. SND(kahler_module (complex_ring,l') (f o h))
                       ((g:B->C) a) y)
                    (\q. kahler_d (complex_ring,l') (f o h) (g q))
                      ((b:num->(B->B)->bool) i) =
                   SND(kahler_module (complex_ring,l') (f o h)) (gg i)
                    (kahler_d (complex_ring,l') (f o h)
                      (f (curve_uniformizer l (p:B->bool)))))`
    STRIP_ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [GSYM SKOLEM_THM] THEN X_GEN_TAC `i:num` THEN
      GEN_REWRITE_TAC I [RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(b:num->(B->B)->bool) i IN
        group_carrier(FST(kahler_module (complex_ring,l) h))`
      ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `kahler_lift (complex_ring,(l:B ring)) (h:complex->B)
                    (FST(kahler_module (complex_ring,l') ((f:B->C) o h)),
                     \a y. SND(kahler_module (complex_ring,l') (f o h))
                       ((g:B->C) a) y)
                    (\q. kahler_d (complex_ring,l') (f o h) (g q))
                      ((b:num->(B->B)->bool) i) IN
        group_carrier(FST(kahler_module (complex_ring,l') (f o h)))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC KAHLER_BASE_CHANGE_LIFT_IN_CARRIER THEN EXISTS_TAC
         `I:complex->complex` THEN
        ASM_REWRITE_TAC[I_THM; o_THM];
        ALL_TAC] THEN
      MATCH_MP_TAC an194_gg2 THEN
      MAP_EVERY EXISTS_TAC [`(f:B->C) x`; `w:C->bool`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0; RING_CHAR_COMPLEX_RING;
                   FIELD_COMPLEX_RING; FINITE_IMP_ALGEBRAIC_EXTENSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l':C ring`; `(f:B->C) o (h:complex->B)`; `(f:B->C) x`;
      `tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
      `cmap':(C->bool)->(C->bool)->complex`;
      `cinv':(C->bool)->complex->(C->bool)`; `w:C->bool`; `n:num`;
      `gg:num->C`] an190_ordnbd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `nbd0:(C->bool)->bool` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`gg:num->C`; `nbd0:(C->bool)->bool`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC an189_locdata THEN
    MAP_EVERY EXISTS_TAC [`x:B`; `tp':(C->bool)topology`] THEN
    ASM_REWRITE_TAC[IN_INTER] THEN ASM_SIMP_TAC[OPEN_IN_INTER]) in
  let an187_chartsl = prove
   (`!(l:B ring) (h:complex->B) (x:B) (l':C ring) (f:B->C) (g:B->C).
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l') (f o h) /\
       algebraic_extension (l,l') f /\
       (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
       finite_extension (l,l') g
       ==> ?tp src cmap cinv.
             curve_complex_charts l' (f o h) (tp,src,cmap,cinv) /\
             complex_manifold (tp,src,cmap,cinv) /\
             compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
             curve_charts_meromorphic l' (f o h) (tp,src,cmap,cinv)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `l':C ring`;
      `f:B->C`; `g:B->C`] an185_finphi) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) f` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `field (l:B ring) /\ field (l':C ring)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
    MATCH_MP_TAC CURVE_COMPLEX_CHARTS_EXIST THEN
    EXISTS_TAC `(f:B->C) x` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[transcendental_over] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `ring_homomorphism (l:B ring,l':C ring) f` MP_TAC THENL
         [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`h:complex->B`; `f:B->C`; `complex_ring`; `l:B ring`;
        `l':C ring`; `x:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                   FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
      ASM_MESON_TAC[transcendental_over];
      ALL_TAC] THEN
    ABBREV_TAC
     `s = (x:B) INSERT IMAGE (h:complex->B) (ring_carrier complex_ring)` THEN
    SUBGOAL_THEN
     `(f:B->C) x INSERT IMAGE (f o h) (ring_carrier complex_ring) =
      IMAGE f (s:B->bool)`
    SUBST1_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[IMAGE_CLAUSES; IMAGE_o]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [EXPAND_TAC "s" THEN ASM_REWRITE_TAC[INSERT_SUBSET] THEN
      SUBGOAL_THEN `ring_homomorphism (complex_ring,l:B ring) h` MP_TAC THENL
       [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
        SIMP_TAC[ring_homomorphism]];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (subfield_generated l (s:B->bool),l) I`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `field (subfield_generated l (s:B->bool))` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `f:B->C`; `s:B->bool`]
      SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:B->B`; `f:B->C`; `subfield_generated l (s:B->bool)`;
      `l:B ring`; `l':C ring`] FIELD_EXTENSION_TRANS) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:B->B`; `f:B->C`; `subfield_generated l (s:B->bool)`;
      `l:B ring`; `l':C ring`] FINITE_EXTENSION_TRANS_EQ) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:B->C`; `I:C->C`; `subfield_generated l (s:B->bool)`;
      `subfield_generated l' (IMAGE (f:B->C) s)`; `l':C ring`]
      FINITE_EXTENSION_EQ_IMAGE) THEN
    ASM_REWRITE_TAC[IMAGE_I; FIELD_EXTENSION_SUBFIELD_GENERATED]) in
  let an192_ord1inj = prove
   (`!(f:complex->complex) c r.
          &0 < r /\ f analytic_on ball(c,r) /\ analytic_order f c = 1
          ==> ~(complex_derivative f c = Cx(&0)) /\
              ?r1. &0 < r1 /\ r1 <= r /\
                   (!x y. x IN ball(c,r1) /\ y IN ball(c,r1) /\ f x = f y
                          ==> x = y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(complex_derivative (f:complex->complex) c = Cx(&0))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `analytic_order (f:complex->complex) c = 1` THEN
      REWRITE_TAC[analytic_order] THEN
      COND_CASES_TAC THEN REWRITE_TAC[ARITH_EQ] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MINIMAL] o CONJUNCT2) THEN
      ASM_REWRITE_TAC[num_CONV `1`; higher_complex_derivative] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:complex->complex`; `ball(c:complex,r)`; `c:complex`]
      HAS_COMPLEX_DERIVATIVE_LOCALLY_INJECTIVE) THEN
    ASM_SIMP_TAC[OPEN_BALL; CENTRE_IN_BALL; ANALYTIC_IMP_HOLOMORPHIC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:complex->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o SPEC `c:complex` o
      GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min e r` THEN
    ASM_REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL] THEN
    REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
    ASM_MESON_TAC[SUBSET; IN_BALL]) in
  let an192_chart1 = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv p (nbd:(B->bool)->bool).
       field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\ complex_manifold (tp,src,
         cmap,cinv) /\
       hausdorff_space tp /\ curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
       curve_place (complex_ring,l) h p /\ open_in tp nbd /\ p IN nbd
       ==> ?r1. &0 < r1 /\ ball(cmap p p,r1) SUBSET IMAGE (cmap p) (src p) /\
                (!z. z IN ball(cmap p p,r1)
                     ==> cinv p z IN nbd /\ curve_uniformizer l p IN cinv p z)
                       /\
                (\z. curve_eval (complex_ring,l) h (cinv p z)
                  (curve_uniformizer l p))
                  analytic_on ball(cmap p p,r1) /\
                curve_eval (complex_ring,l) h (cinv p (cmap p p))
                  (curve_uniformizer l p) = Cx(&0) /\
                (!z. z IN ball(cmap p p,r1)
                     ==> ~(complex_derivative
                            (\z. curve_eval (complex_ring,l) h (cinv p z)
                              (curve_uniformizer l p)) z =
                           Cx(&0))) /\
                (!x y. x IN ball(cmap p p,r1) /\ y IN ball(cmap p p,r1) /\
                       curve_eval (complex_ring,l) h (cinv p x)
                         (curve_uniformizer l p) =
                       curve_eval (complex_ring,l) h (cinv p y)
                         (curve_uniformizer l p)
                       ==> x = y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `p:B->bool`]
      CURVE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(curve_uniformizer l (p:B->bool) = ring_0 l)` ASSUME_TAC
      THENL
     [DISCH_TAC THEN UNDISCH_TAC `curve_ord l (p:B->bool) (curve_uniformizer l
       p) = &1` THEN
      ASM_REWRITE_TAC[curve_ord; INT_OF_NUM_EQ; ARITH_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:complex->B) (Cx(&0)) = ring_0 l` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
       RING_HOMOMORPHISM_0) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; COMPLEX_RING_CLAUSES];
        ALL_TAC] THEN
    SUBGOAL_THEN `(p:B->bool) IN topspace tp` ASSUME_TAC THENL
     [UNDISCH_TAC `curve_complex_charts l (h:complex->B) (tp,src,cmap,cinv)`
       THEN
      ASM_SIMP_TAC[curve_complex_charts; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `(p:B->bool) IN src p` ASSUME_TAC THENL
     [UNDISCH_TAC `curve_complex_charts l (h:complex->B) (tp,src,cmap,cinv)`
       THEN
      REWRITE_TAC[curve_complex_charts; complex_charted_space] THEN
        ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `p:B->bool`;
      `curve_uniformizer l (p:B->bool)`; `Cx(&0)`]
        CURVE_COMPLEX_CHARTS_ORD_ANALYTIC_ORDER) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; COMPLEX_SUB_RZERO] THEN
      REWRITE_TAC[INT_OF_NUM_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`;
      `curve_uniformizer l (p:B->bool)`; `Cx(&0)`; `nbd:(B->bool)->bool`]
      CURVE_COMPLEX_CHARTS_ZERO_LOCAL_DATA) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; INT_LT_01] THEN
    DISCH_THEN(X_CHOOSE_THEN `rho:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`\z:complex. curve_eval (complex_ring,l) (h:complex->B)
                         ((cinv:(B->bool)->complex->(B->bool)) p z)
                         (curve_uniformizer l p)`; `cmap (p:B->bool)
                           p:complex`; `rho:real`]
      an192_ord1inj) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `r2:real`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `r2:real` THEN
    SUBGOAL_THEN `ball(cmap (p:B->bool) p:complex,r2) SUBSET ball(cmap p p,
      rho)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUBSET_BALL]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_MESON_TAC[SUBSET_TRANS];
      ASM_MESON_TAC[SUBSET];
      ASM_MESON_TAC[ANALYTIC_ON_SUBSET];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_CASES_TAC `z = cmap (p:B->bool) p:complex` THENL
       [ASM_REWRITE_TAC[]; ASM_MESON_TAC[SUBSET]];
      FIRST_ASSUM ACCEPT_TAC ORELSE ASM_MESON_TAC[]]) in
  let an206_hloc1 = prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (l':C ring) tp' src'
     cmap'
     cinv' (f:B->C) (g:B->C) (n:num) (b:num->(B->B)->bool) p0 p (r1:real)
     (w:C->bool) (ov:(C->bool)->bool) (gg:num->C).
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          curve_over (complex_ring,l) h /\
          curve_complex_charts l h (tp,src,cmap,cinv) /\
          complex_manifold (tp,src,cmap,cinv) /\
          compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
          curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
          field_extension (complex_ring,l') (f o h) /\
          curve_over (complex_ring,l') (f o h) /\
          curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
          complex_manifold (tp',src',cmap',cinv') /\
          compact_space tp' /\ hausdorff_space tp' /\ connected_space tp' /\
          curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
          algebraic_extension (l,l') f /\ algebraic_extension (l,l') g /\
          (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
          finite_extension (l,l') g /\
          (!i. i < n
               ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h))
                 /\
                   !v. curve_place (complex_ring,l) h v
                       ==> ?q. q IN v /\
                               b i = SND(kahler_module (complex_ring,l) h) q
                                      (kahler_d (complex_ring,l) h
                                        (curve_uniformizer l v))) /\
          curve_place (complex_ring,l) h p0 /\ curve_place (complex_ring,l) h p
            /\
          &0 < r1 /\ curve_place (complex_ring,l') (f o h) w /\
          {y | y IN ring_carrier l /\ f y IN w} = p /\
          open_in tp' ov /\ w IN ov /\
                 (!i. i < n
                     ==> gg i IN ring_carrier l' /\
                         kahler_lift (complex_ring,l) h
                          (FST(kahler_module (complex_ring,l') (f o h)),
                           \a y. SND(kahler_module (complex_ring,l') (f o h))
                             (g a) y)
                          (\q. kahler_d (complex_ring,l') (f o h) (g q)) (b i) =
                         SND(kahler_module (complex_ring,l') (f o h)) (gg i)
                          (kahler_d (complex_ring,l') (f o h)
                            (f (curve_uniformizer l p))))
          ==> ?(nbd0:(C->bool)->bool).
                open_in tp' nbd0 /\ w IN nbd0 /\
                (!v i. v IN nbd0 /\ ~(v = w) /\ i < n ==> curve_ord l' v (gg i)
                  = &0) /\
                ?rho Psi.
                &0 < rho /\
                ball(cmap' w w,rho) SUBSET IMAGE (cmap' w) (src' w) /\
                (!u. u IN ball(cmap' w w,rho)
                     ==> cinv' w u IN ov INTER nbd0 /\
                         f (curve_uniformizer l p) IN cinv' w u /\
                         {y | y IN ring_carrier l /\ f y IN cinv' w u} IN src p
                           /\
                         cmap p {y | y IN ring_carrier l /\ f y IN cinv' w u} IN
                         ball(cmap p p,r1)) /\
                (\z. curve_eval (complex_ring,l') (f o h) (cinv' w z)
                      (f (curve_uniformizer l p))) holomorphic_on
                ball(cmap' w w,rho) /\
                curve_eval (complex_ring,l') (f o h) (cinv' w (cmap' w w))
                 (f (curve_uniformizer l p)) = Cx(&0) /\
                (!i. i < n ==> (Psi i) holomorphic_on ball(cmap' w w,rho)) /\
                (!u. u IN ball(cmap' w w,rho)
                     ==> RESTRICTION {i | i < n}
                          (\i. curve_abel_jacobi_vec l h (tp,src,cmap,cinv) n b
                            p0
                                {y | y IN ring_carrier l /\ g y IN cinv' w u} i
                                  -
                               curve_abel_jacobi_vec l h (tp,src,cmap,cinv) n b
                                 p0
                                {y | y IN ring_carrier l /\ g y IN w} i -
                               (Psi i u - Psi i (cmap' w w))) IN
                         curve_period_lattice l h (tp,src,cmap,cinv) n b) /\
                (!u. u IN ball(cmap' w w,rho) /\ ~(u = cmap' w w)
                     ==> ~(curve_eval (complex_ring,l') (f o h) (cinv' w u)
                            (f (curve_uniformizer l p)) = Cx(&0)) /\
                         ~(complex_derivative
                            (\z. curve_eval (complex_ring,l') (f o h) (cinv' w
                              z)
                                  (f (curve_uniformizer l p))) u = Cx(&0)) /\
                         (!i. i < n
                              ==> (Psi i has_complex_derivative
                                   (curve_eval (complex_ring,l') (f o h)
                                     (cinv' w u) (gg i) *
                                    complex_derivative
                                     (\z. curve_eval (complex_ring,l') (f o h)
                                           (cinv' w z)
                                           (f (curve_uniformizer l p))) u))
                                  (at u)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `l':C ring`;
      `f:B->C`; `g:B->C`] an194_xp) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) f /\
                  field_extension (l:B ring,l':C ring) g` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
       FINITE_IMP_ALGEBRAIC_EXTENSION];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (complex_ring,complex_ring)
      (I:complex->complex)`
    ASSUME_TAC THENL
     [REWRITE_TAC[field_extension; FIELD_COMPLEX_RING; RING_MONOMORPHISM_I];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `p:B->bool`]
      CURVE_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:B->C) (curve_uniformizer l p) IN ring_carrier l'`
    ASSUME_TAC THENL
     [UNDISCH_TAC `field_extension (l:B ring,l':C ring) f` THEN
      REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism] THEN
      STRIP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(curve_ord l' w ((f:B->C) (curve_uniformizer l p)) = &0)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `l':C ring`; `f:B->C`;
                     `p:B->bool`; `w:C->bool`] an187_ordpos) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l':C ring`; `(f:B->C) o (h:complex->B)`; `(f:B->C) x`;
      `tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
      `cmap':(C->bool)->(C->bool)->complex`;
      `cinv':(C->bool)->complex->(C->bool)`; `w:C->bool`; `n:num`;
      `gg:num->C`] an190_ordnbd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `nbd0:(C->bool)->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `nbd0:(C->bool)->bool` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC an189_locdata THEN
    MAP_EVERY EXISTS_TAC [`x:B`; `tp':(C->bool)topology`] THEN
    ASM_REWRITE_TAC[IN_INTER] THEN ASM_SIMP_TAC[OPEN_IN_INTER]) in
  let an206_hlocsk =
    REWRITE_RULE[RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
     (GEN `w:C->bool`
       (INST [`(og:(C->bool)->(C->bool)->bool) w`,`ov:(C->bool)->bool`]
         (SPEC_ALL an206_hloc1))) in
  let an193_t2sep = prove
   (`!top (s:A->bool).
          hausdorff_space top /\ FINITE s /\ s SUBSET topspace top
          ==> ?og. (!x. x IN s ==> open_in top (og x) /\ x IN og x) /\
                   (!x y. x IN s /\ y IN s /\ ~(x = y)
                          ==> DISJOINT (og x) (og y))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!x y:A. ?U V. x IN s /\ y IN s /\ ~(x = y)
                    ==> open_in top U /\ open_in top V /\
                        x IN U /\ y IN V /\ DISJOINT U V`
    MP_TAC THENL
     [REPEAT GEN_TAC THEN
      ASM_CASES_TAC `x IN s /\ y IN s /\ ~(x:A = y)` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [hausdorff_space]) THEN
      DISCH_THEN(MP_TAC o SPECL [`x:A`; `y:A`]) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; MESON_TAC[]];
      REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`U:A->A->A->bool`; `V:A->A->A->bool`] THEN
      DISCH_TAC THEN
      EXISTS_TAC
       `\x:A. INTERS (topspace top INSERT
                      IMAGE (\y:A. (U:A->A->A->bool) x y INTER
                                   (V:A->A->A->bool) y x) (s DELETE x))` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC OPEN_IN_INTERS THEN
          ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_DELETE;
                       NOT_INSERT_EMPTY; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                       OPEN_IN_TOPSPACE; IN_DELETE; OPEN_IN_INTER] THEN
          ASM_MESON_TAC[];
          REWRITE_TAC[IN_INTERS; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                      IN_DELETE; IN_INTER] THEN
          ASM_MESON_TAC[SUBSET]];
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC(SET_RULE
         `!a b c d:A->bool. a SUBSET c /\ b SUBSET d /\ DISJOINT c d
                            ==> DISJOINT a b`) THEN
        MAP_EVERY EXISTS_TAC
         [`(U:A->A->A->bool) x y`; `(V:A->A->A->bool) x y`] THEN
        REWRITE_TAC[SUBSET; IN_INTERS; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                    IN_DELETE; IN_INTER] THEN
        ASM_MESON_TAC[]]]) in
  let an193_zphi = prove
   (`!(l:B ring) (h:complex->B) (x:B) (l':C ring) (f:B->C) (g:B->C)
      tp' src' cmap' cinv' p.
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       field_extension (complex_ring,l') (f o h) /\
       algebraic_extension (l,l') f /\
       (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
       finite_extension (l,l') g /\
       curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
       hausdorff_space tp' /\
       curve_place (complex_ring,l) h p
       ==> FINITE {w | curve_place (complex_ring,l') (f o h) w /\
                       !y. y IN ring_carrier l ==> (f y IN w <=> y IN p)} /\
           {w | curve_place (complex_ring,l') (f o h) w /\
                !y. y IN ring_carrier l ==> (f y IN w <=> y IN p)}
           SUBSET topspace tp' /\
           ?og. (!w. w IN {w | curve_place (complex_ring,l') (f o h) w /\
                               !y. y IN ring_carrier l
                                   ==> (f y IN w <=> y IN p)}
                     ==> open_in tp' (og w) /\ w IN og w) /\
                (!w w'. w IN {w | curve_place (complex_ring,l') (f o h) w /\
                                  !y. y IN ring_carrier l
                                      ==> (f y IN w <=> y IN p)} /\
                        w' IN {w | curve_place (complex_ring,l') (f o h) w /\
                                   !y. y IN ring_carrier l
                                       ==> (f y IN w <=> y IN p)} /\
                        ~(w = w')
                        ==> DISJOINT (og w) (og w'))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `finite_extension (l,l') (f:B->C)` ASSUME_TAC THENL
     [MATCH_MP_TAC an185_finphi THEN
      MAP_EVERY EXISTS_TAC [`h:complex->B`; `x:B`; `g:B->C`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE {w | curve_place (complex_ring,l') ((f:B->C) o h) w /\
                  !y. y IN ring_carrier l ==> (f y IN w <=> y IN p)}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESTRICT_FIBER_FINITE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{w | curve_place (complex_ring,l') ((f:B->C) o h) w /\
           !y. y IN ring_carrier l ==> (f y IN w <=> y IN p)}
      SUBSET topspace tp'`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [curve_complex_charts]) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC an193_t2sep THEN ASM_REWRITE_TAC[]) in
  let an207_data = prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (l':C ring)
     (f:B->C) (g:B->C) (n:num) (b:num->(B->B)->bool) p0 p.
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          curve_over (complex_ring,l) h /\
          curve_complex_charts l h (tp,src,cmap,cinv) /\
          complex_manifold (tp,src,cmap,cinv) /\
          compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
          curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
          field_extension (complex_ring,l') (f o h) /\
          curve_over (complex_ring,l') (f o h) /\
          algebraic_extension (l,l') f /\ algebraic_extension (l,l') g /\
          (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
          finite_extension (l,l') g /\
          (!i. i < n
               ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h))
                 /\
                   !w. curve_place (complex_ring,l) h w
                       ==> ?f. f IN w /\
                               b i = SND(kahler_module (complex_ring,l) h) f
                                      (kahler_d (complex_ring,l) h
                                        (curve_uniformizer l w))) /\
          curve_place (complex_ring,l) h p0 /\ curve_place (complex_ring,l) h p
          ==> ?tp' src' cmap' cinv' r1 (Z:(C->bool)->bool) og (gg:num->C) nbd0
            rho Psi.
               curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
               complex_manifold (tp',src',cmap',cinv') /\
               compact_space tp' /\ hausdorff_space tp' /\ connected_space tp'
                 /\
               curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
               &0 < r1 /\ ball(cmap p p,r1) SUBSET IMAGE (cmap p) (src p) /\
               (!z. z IN ball(cmap p p,r1) ==> curve_uniformizer l p IN cinv p
                 z) /\
               (\z. curve_eval (complex_ring,l) h (cinv p z) (curve_uniformizer
                 l p))
                analytic_on ball(cmap p p,r1) /\
               curve_eval (complex_ring,l) h (cinv p (cmap p p))
                (curve_uniformizer l p) = Cx(&0) /\
               (!z. z IN ball(cmap p p,r1)
                    ==> ~(complex_derivative (\z. curve_eval (complex_ring,l) h
                           (cinv p z) (curve_uniformizer l p)) z = Cx(&0))) /\
               (!x y. x IN ball(cmap p p,r1) /\ y IN ball(cmap p p,r1) /\
                      curve_eval (complex_ring,l) h (cinv p x)
                        (curve_uniformizer l p) =
                      curve_eval (complex_ring,l) h (cinv p y)
                        (curve_uniformizer l p)
                      ==> x = y) /\
               FINITE Z /\
               (!w. w IN Z <=> curve_place (complex_ring,l') (f o h) w /\
                               !y. y IN ring_carrier l ==> (f y IN w <=> y IN
                                 p)) /\
               (!w. w IN Z ==> open_in tp' (og w) /\ w IN og w) /\
               (!w w'. w IN Z /\ w' IN Z /\ ~(w = w') ==> DISJOINT (og w) (og
                 w')) /\
               (~(Z = {})
                ==> !i. i < n
                        ==> gg i IN ring_carrier l' /\
                            kahler_lift (complex_ring,l) h
                             (FST(kahler_module (complex_ring,l') (f o h)),
                              \a y. SND(kahler_module (complex_ring,l') (f o
                                h)) (g a) y)
                             (\q. kahler_d (complex_ring,l') (f o h) (g q)) (b
                               i) =
                            SND(kahler_module (complex_ring,l') (f o h)) (gg i)
                             (kahler_d (complex_ring,l') (f o h)
                               (f (curve_uniformizer l p)))) /\
               !w. w IN Z
                   ==> open_in tp' (nbd0 w) /\ w IN nbd0 w /\
                       (!v i. v IN nbd0 w /\ ~(v = w) /\ i < n
                              ==> curve_ord l' v (gg i) = &0) /\
                       &0 < rho w /\
                       ball(cmap' w w,rho w) SUBSET IMAGE (cmap' w) (src' w) /\
                       (!u. u IN ball(cmap' w w,rho w)
                            ==> cinv' w u IN og w INTER nbd0 w /\
                                f (curve_uniformizer l p) IN cinv' w u /\
                                {y | y IN ring_carrier l /\ f y IN cinv' w u}
                                  IN src p /\
                                cmap p {y | y IN ring_carrier l /\ f y IN cinv'
                                  w u} IN
                                ball(cmap p p,r1)) /\
                       (\z. curve_eval (complex_ring,l') (f o h) (cinv' w z)
                             (f (curve_uniformizer l p))) holomorphic_on
                        ball(cmap' w w,rho w) /\
                       curve_eval (complex_ring,l') (f o h) (cinv' w (cmap' w
                         w))
                        (f (curve_uniformizer l p)) = Cx(&0) /\
                       (!i. i < n ==> (Psi w i) holomorphic_on ball(cmap' w w,
                         rho w)) /\
                       (!u. u IN ball(cmap' w w,rho w)
                            ==> RESTRICTION {i | i < n}
                                 (\i. curve_abel_jacobi_vec l h (tp,src,cmap,
                                   cinv) n b p0
                                       {y | y IN ring_carrier l /\ g y IN cinv'
                                         w u} i -
                                      curve_abel_jacobi_vec l h (tp,src,cmap,
                                        cinv) n b p0
                                       {y | y IN ring_carrier l /\ g y IN w} i -
                                      (Psi w i u - Psi w i (cmap' w w))) IN
                                curve_period_lattice l h (tp,src,cmap,cinv) n
                                  b) /\
                       (!u. u IN ball(cmap' w w,rho w) /\ ~(u = cmap' w w)
                            ==> ~(curve_eval (complex_ring,l') (f o h) (cinv' w
                              u)
                                   (f (curve_uniformizer l p)) = Cx(&0)) /\
                                ~(complex_derivative (\z. curve_eval
                                  (complex_ring,l')
                                    (f o h) (cinv' w z) (f (curve_uniformizer l
                                      p))) u =
                                  Cx(&0)) /\
                                (!i. i < n
                                     ==> (Psi w i has_complex_derivative
                                          (curve_eval (complex_ring,l') (f o h)
                                            (cinv' w u)
                                            (gg i) *
                                           complex_derivative (\z. curve_eval
                                            (complex_ring,l') (f o h) (cinv' w
                                              z)
                                            (f (curve_uniformizer l p))) u))
                                              (at u)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`;`h:complex->B`;`x:B`;`l':C ring`;`f:B->C`;
      `g:B->C`]
      an187_chartsl) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `tp':(C->bool)topology`
     (X_CHOOSE_THEN `src':(C->bool)->(C->bool)->bool`
     (X_CHOOSE_THEN `cmap':(C->bool)->(C->bool)->complex`
     (X_CHOOSE_THEN `cinv':(C->bool)->complex->(C->bool)` STRIP_ASSUME_TAC))))
       THEN
    MP_TAC(ISPECL [`l:B ring`;`h:complex->B`;`tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`;`cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`;`p:B->bool`;
        `topspace(tp:(B->bool)topology)`]
      an192_chart1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[OPEN_IN_TOPSPACE] THEN
      UNDISCH_TAC `curve_complex_charts (l:B ring) (h:complex->B) (tp,src,cmap,
        cinv)` THEN
      SIMP_TAC[curve_complex_charts; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r1:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`l:B ring`;`h:complex->B`;`x:B`;`l':C ring`;`f:B->C`;
      `g:B->C`;
      `tp':(C->bool)topology`;`src':(C->bool)->(C->bool)->bool`;
      `cmap':(C->bool)->(C->bool)->complex`;
        `cinv':(C->bool)->complex->(C->bool)`;
      `p:B->bool`] an193_zphi) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `Z = {w | curve_place (complex_ring,l') (f o h) w /\
                         !y. y IN ring_carrier l ==> ((f:B->C) y IN w <=> y IN
                           p)}` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `og:(C->bool)->(C->bool)->bool` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `!w. w IN Z ==> curve_place (complex_ring,l') (f o h) w /\
                       {y | y IN ring_carrier l /\ (f:B->C) y IN w} = p`
     ASSUME_TAC THENL
     [X_GEN_TAC `w:C->bool` THEN EXPAND_TAC "Z" THEN REWRITE_TAC[IN_ELIM_THM]
       THEN
      STRIP_TAC THEN
      ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`l:B ring`;`h:complex->B`;`p:B->bool`] an207_plsub) THEN
      ASM_REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?gg:num->C. ~(Z:(C->bool)->bool = {})
        ==> !i. i < n
                ==> gg i IN ring_carrier (l':C ring) /\
                    kahler_lift (complex_ring,l:B ring) (h:complex->B)
                     (FST(kahler_module (complex_ring,l') (f o h)),
                      \a y. SND(kahler_module (complex_ring,l') (f o h))
                        ((g:B->C) a) y)
                     (\q. kahler_d (complex_ring,l') (f o h) (g q))
                       ((b:num->(B->B)->bool) i) =
                    SND(kahler_module (complex_ring,l') (f o h)) (gg i)
                     (kahler_d (complex_ring,l') (f o h) ((f:B->C)
                       (curve_uniformizer l (p:B->bool))))`
     (X_CHOOSE_TAC `gg:num->C`) THENL
     [ASM_CASES_TAC `Z:(C->bool)->bool = {}` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
      DISCH_THEN(X_CHOOSE_TAC `w0:C->bool`) THEN
      MP_TAC(ISPECL [`l:B ring`;`h:complex->B`;`x:B`;`tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`;`cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`;`l':C ring`;
          `tp':(C->bool)topology`;
        `src':(C->bool)->(C->bool)->bool`;`cmap':(C->bool)->(C->bool)->complex`;
        `cinv':(C->bool)->complex->(C->bool)`;`f:B->C`;`g:B->C`;`n:num`;
        `b:num->(B->B)->bool`;`p0:B->bool`;`p:B->bool`;`r1:real`;`w0:C->bool`;
        `(og:(C->bool)->(C->bool)->bool) w0`] an194_hloc) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC an206_hlocsk THEN
    DISCH_THEN(X_CHOOSE_THEN `nbd0:(C->bool)->(C->bool)->bool`
     (X_CHOOSE_THEN `rho:(C->bool)->real`
     (X_CHOOSE_THEN `Psi:(C->bool)->num->complex->complex` (LABEL_TAC "hl"))))
       THEN
    MAP_EVERY EXISTS_TAC [`tp':(C->bool)topology`;
      `src':(C->bool)->(C->bool)->bool`;
      `cmap':(C->bool)->(C->bool)->complex`;
        `cinv':(C->bool)->complex->(C->bool)`;
      `r1:real`;`Z:(C->bool)->bool`;`og:(C->bool)->(C->bool)->bool`;`gg:num->C`;
      `nbd0:(C->bool)->(C->bool)->bool`;`rho:(C->bool)->real`;
      `Psi:(C->bool)->num->complex->complex`] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [EXPAND_TAC "Z" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "hl" (MP_TAC o SPEC `w:C->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `!i. i < (n:num)
              ==> (b:num->(B->B)->bool) i IN
                  group_carrier(FST(kahler_module (complex_ring,(l:B ring))
                                                  (h:complex->B))) /\
                  !w. curve_place (complex_ring,l) h w
                      ==> ?f. f IN w /\
                              b i = SND(kahler_module (complex_ring,l) h) f
                                     (kahler_d (complex_ring,l) h
                                       (curve_uniformizer l w))` THEN
        MESON_TAC[];
        ASM_MESON_TAC[MEMBER_NOT_EMPTY]];
      DISCH_THEN(fun th -> REWRITE_TAC[th])]) in
  let an200_ap1 = prove
   (`!(g:complex->complex) (P:complex->complex) c r R (m:complex->num).
          &0 < r /\ r < R /\
          g holomorphic_on ball(c,R) /\ P holomorphic_on ball(c,R) /\
          (!w. w IN ball(c,R) ==> ~(g w = Cx(&0)))
          ==> !Z. FINITE Z
                  ==> Z SUBSET ball(c,r)
                      ==> !f. (!w. w IN ball(c,R)
                                   ==> f w = cproduct Z (\b. (w - b) pow m b) *
                                             g w)
                              ==> ((\u. P u * complex_derivative f u / f u)
                                   has_path_integral
                                   (Cx(&2) * Cx(pi) * ii *
                                    vsum Z (\b. Cx(&(m b)) * P b)))
                                  (circlepath(c,r))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `cball(c:complex,r) SUBSET ball(c,R)` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_CBALL; IN_BALL] THEN
      ASM_MESON_TAC[REAL_LET_TRANS]; ALL_TAC] THEN
    SUBGOAL_THEN `path_image(circlepath(c:complex,r)) SUBSET ball(c,R)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[PATH_IMAGE_CIRCLEPATH; REAL_LT_IMP_LE] THEN
      ASM_MESON_TAC[SPHERE_SUBSET_CBALL; SUBSET_TRANS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!f h w. h holomorphic_on ball(c:complex,R) /\
              (!x. x IN ball(c,R) ==> f x = h x) /\ w IN ball(c,R)
              ==> complex_derivative f w = complex_derivative h w`
    (LABEL_TAC "cd") THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      EXISTS_TAC `ball(c:complex,R)` THEN ASM_REWRITE_TAC[OPEN_BALL] THEN
      MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
      EXISTS_TAC `h:complex->complex` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[CPRODUCT_CLAUSES; VSUM_CLAUSES; COMPLEX_MUL_LID;
                  EMPTY_SUBSET] THEN
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_PATH_INTEGRAL_EQ THEN
      EXISTS_TAC `\u. P u * complex_derivative g u / (g:complex->complex) u`
        THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
        SUBGOAL_THEN `x IN ball(c:complex,R)` ASSUME_TAC THENL
         [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
        BETA_TAC THEN
        USE_THEN "cd" (MP_TAC o SPECL
         [`f:complex->complex`; `g:complex->complex`; `x:complex`]) THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC CAUCHY_THEOREM_CONVEX_SIMPLE THEN
        EXISTS_TAC `ball(c:complex,R)` THEN
        ASM_REWRITE_TAC[CONVEX_BALL; VALID_PATH_CIRCLEPATH;
                        PATHSTART_CIRCLEPATH; PATHFINISH_CIRCLEPATH] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
        ASM_SIMP_TAC[ETA_AX; HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_BALL]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:complex`; `Z:complex->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    ABBREV_TAC `f1 = \w. cproduct Z (\b. (w - b) pow (m:complex->num) b) *
                         (g:complex->complex) w` THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `f1:complex->complex` o C MP
      (ASSUME `Z SUBSET ball(c:complex,r)`)) THEN
    ANTS_TAC THENL [EXPAND_TAC "f1" THEN BETA_TAC THEN REWRITE_TAC[];
                    DISCH_TAC] THEN
    SUBGOAL_THEN `f1 holomorphic_on ball(c:complex,R)` ASSUME_TAC THENL
     [EXPAND_TAC "f1" THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:complex` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
      REWRITE_TAC[HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN ball(c:complex,R) ==> f w = (w - a) pow m a * f1 w`
    (LABEL_TAC "feq") THENL
     [EXPAND_TAC "f1" THEN ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN BETA_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC]; ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(&2) * Cx(pi) * ii * vsum (a INSERT Z) (\b. Cx(&(m b)) * P b) =
      Cx(&(m(a:complex))) * (Cx(&2) * Cx(pi) * ii * P a) +
      Cx(&2) * Cx(pi) * ii * vsum Z (\b. Cx(&(m b)) * P b)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[VSUM_CLAUSES] THEN BETA_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_PATH_INTEGRAL_EQ THEN
    EXISTS_TAC `\u. Cx(&(m(a:complex))) * P u / (u - a) +
                    P u * complex_derivative f1 u / f1 u` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC HAS_PATH_INTEGRAL_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_PATH_INTEGRAL_COMPLEX_LMUL THEN
      MATCH_MP_TAC CAUCHY_INTEGRAL_CIRCLEPATH THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
        ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET];
        ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; BALL_SUBSET_CBALL;
                      SUBSET_TRANS]]] THEN
    X_GEN_TAC `u:complex` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `u IN ball(c:complex,R)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `u IN sphere(c:complex,r)` ASSUME_TAC THENL
     [UNDISCH_TAC `u IN path_image(circlepath(c:complex,r))` THEN
      ASM_SIMP_TAC[PATH_IMAGE_CIRCLEPATH; REAL_LT_IMP_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `~(u IN Z) /\ ~(u:complex = a)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `Z SUBSET ball(c:complex,r)` THEN
      UNDISCH_TAC `a IN ball(c:complex,r)` THEN
      UNDISCH_TAC `u IN sphere(c:complex,r)` THEN
      REWRITE_TAC[SUBSET; IN_BALL; IN_SPHERE] THEN MESON_TAC[REAL_LT_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(f1(u:complex) = Cx(&0))` ASSUME_TAC THENL
     [EXPAND_TAC "f1" THEN BETA_TAC THEN
      ASM_SIMP_TAC[COMPLEX_ENTIRE; CPRODUCT_EQ_0; COMPLEX_POW_EQ_0;
                   COMPLEX_SUB_0] THEN
      ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `((\w. (w - a) pow (m:complex->num) a * f1 w) has_complex_derivative
       ((u - a) pow m a * complex_derivative f1 u +
        (Cx(&(m a)) * (u - a) pow (m a - 1) * Cx(&1)) * f1 u)) (at u)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\w:complex. (w - a) pow (m:complex->num) a`;
                     `Cx(&(m(a:complex))) * (u - a) pow (m a - 1) * Cx(&1)`;
                     `f1:complex->complex`; `complex_derivative f1 u`;
                     `u:complex`] HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`\w:complex. w - a`; `Cx(&1)`; `u:complex`;
                       `m(a:complex):num`] HAS_COMPLEX_DERIVATIVE_POW_AT) THEN
        BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
        SUBST1_TAC(COMPLEX_RING `Cx(&1) = Cx(&1) - Cx(&0)`) THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
        REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_ID; HAS_COMPLEX_DERIVATIVE_CONST];
        REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
        ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_BALL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `complex_derivative f u =
      (u - a) pow (m:complex->num) a * complex_derivative f1 u +
      (Cx(&(m a)) * (u - a) pow (m a - 1) * Cx(&1)) * f1 u`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `complex_derivative (\w. (w - a) pow (m:complex->num) a * f1 w) u` THEN
      CONJ_TAC THENL
       [USE_THEN "cd" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
          MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
          MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
          REWRITE_TAC[HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST];
          BETA_TAC THEN ASM_MESON_TAC[];
          ASM_REWRITE_TAC[]];
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "feq" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `u IN ball(c:complex,R)`)]) THEN
    SUBGOAL_THEN `~(u - a = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_SUB_0]; ALL_TAC] THEN
    SPEC_TAC(`m(a:complex):num`,`n:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[complex_pow; SUC_SUB1; ARITH_RULE `0 - 1 = 0`] THENL
     [UNDISCH_TAC `~(f1(u:complex) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      SUBGOAL_THEN `~((u - a) pow n = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
      UNDISCH_TAC `~(f1(u:complex) = Cx(&0))` THEN
      UNDISCH_TAC `~(u - a = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]) in
  let an201_fac0 = prove
   (`!s (m:complex->num).
       open s
       ==> !Z. FINITE Z
               ==> !f:complex->complex.
                     f holomorphic_on s /\ Z SUBSET s /\
                     (!w. w IN s /\ f w = Cx(&0) ==> w IN Z) /\
                     (!b. b IN Z
                          ==> ?g r. &0 < r /\ g holomorphic_on ball(b,r) /\
                                    (!w. w IN ball(b,r) ==> ~(g w = Cx(&0))) /\
                                    (!w. w IN ball(b,r)
                                         ==> f w = (w - b) pow (m b) * g w))
                     ==> ?g. g holomorphic_on s /\
                             (!w. w IN s ==> ~(g w = Cx(&0))) /\
                             (!w. w IN s
                                  ==> f w = cproduct Z (\b. (w - b) pow (m b)) *
                                            g w)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY; CPRODUCT_CLAUSES; COMPLEX_MUL_LID;
                  EMPTY_SUBSET] THEN
      REPEAT STRIP_TAC THEN EXISTS_TAC `f:complex->complex` THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:complex`; `Z:complex->bool`] THEN STRIP_TAC THEN
    X_GEN_TAC `f:complex->complex` THEN
    REWRITE_TAC[INSERT_SUBSET; FORALL_IN_INSERT] THEN
    REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `\w. if w = a then (g:complex->complex) a
          else (f:complex->complex) w / (w - a) pow (m(a:complex))`) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN] THEN
        REWRITE_TAC[GSYM complex_differentiable] THEN
        X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
        ASM_CASES_TAC `x:complex = a` THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN
          MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_TRANSFORM_AT THEN
          MAP_EVERY EXISTS_TAC [`g:complex->complex`; `r:real`] THEN
          ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN BETA_TAC THEN
            COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN
             `(f:complex->complex) y = (y - a) pow (m(a:complex)) * g y`
            SUBST1_TAC THENL
             [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_BALL] THEN
              ASM_MESON_TAC[DIST_SYM];
              MP_TAC(COMPLEX_FIELD
               `!p q. ~(p = Cx(&0)) ==> q = (p * q) / p`) THEN
              DISCH_THEN MATCH_MP_TAC THEN
              ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_SUB_0]];
            MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
            EXISTS_TAC `ball(a:complex,r)` THEN
            ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL]];
          MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_TRANSFORM_AT THEN
          MAP_EVERY EXISTS_TAC
           [`\w. (f:complex->complex) w / (w - a) pow (m(a:complex))`;
            `dist(x:complex,a)`] THEN
          ASM_REWRITE_TAC[GSYM DIST_NZ] THEN CONJ_TAC THENL
           [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN BETA_TAC THEN
            COND_CASES_TAC THEN REWRITE_TAC[] THEN
            ASM_MESON_TAC[DIST_SYM; REAL_LT_REFL];
            MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_DIV_AT THEN
            REPEAT CONJ_TAC THENL
             [ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT];
              MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_POW_AT THEN
              MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_SUB THEN
              REWRITE_TAC[COMPLEX_DIFFERENTIABLE_ID;
                          COMPLEX_DIFFERENTIABLE_CONST];
              BETA_TAC THEN
              ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_SUB_0]]]];
        ASM_REWRITE_TAC[];
        X_GEN_TAC `w:complex` THEN COND_CASES_TAC THENL
         [ASM_MESON_TAC[CENTRE_IN_BALL];
          REWRITE_TAC[COMPLEX_DIV_EQ_0; COMPLEX_POW_EQ_0; COMPLEX_SUB_0] THEN
          ASM_MESON_TAC[]];
        X_GEN_TAC `b:complex` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(b:complex) IN Z`)) THEN
        DISCH_THEN(X_CHOOSE_THEN `h:complex->complex`
          (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)) THEN
        SUBGOAL_THEN `~(a:complex = b)` ASSUME_TAC THENL
         [ASM_MESON_TAC[]; ALL_TAC] THEN
        EXISTS_TAC `\w. (h:complex->complex) w / (w - a) pow (m(a:complex))`
          THEN
        EXISTS_TAC `min e (dist(a:complex,b))` THEN BETA_TAC THEN
        ASM_REWRITE_TAC[REAL_LT_MIN; GSYM DIST_NZ] THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
            EXISTS_TAC `ball(b:complex,e)` THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC SUBSET_BALL THEN REAL_ARITH_TAC;
            SIMP_TAC[HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID;
                     HOLOMORPHIC_ON_CONST];
            BETA_TAC THEN
            REWRITE_TAC[IN_BALL; REAL_LT_MIN; COMPLEX_POW_EQ_0; COMPLEX_SUB_0]
              THEN
            ASM_MESON_TAC[DIST_SYM; REAL_LT_REFL]];
          REWRITE_TAC[IN_BALL; REAL_LT_MIN; COMPLEX_DIV_EQ_0; COMPLEX_POW_EQ_0;
                      COMPLEX_SUB_0] THEN
          ASM_MESON_TAC[IN_BALL; DIST_SYM; REAL_LT_REFL];
          X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
          STRIP_TAC THEN
          SUBGOAL_THEN `~(w:complex = a)` (fun th -> REWRITE_TAC[th]) THENL
           [ASM_MESON_TAC[DIST_SYM; REAL_LT_REFL]; ALL_TAC] THEN
          SUBGOAL_THEN
           `(f:complex->complex) w = (w - b) pow (m(b:complex)) * h w`
          SUBST1_TAC THENL
           [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_BALL]; ALL_TAC]
             THEN
          REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC]]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "kf")))) THEN
    EXISTS_TAC `k:complex->complex` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "kf" (MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL];
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(COMPLEX_FIELD `!p q. ~(p = Cx(&0)) ==> q = p * q / p`) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_SUB_0]]) in
  let an201_ap2 = prove
   (`!f:complex->complex s Z.
       open s /\ f holomorphic_on s /\ FINITE Z /\ Z SUBSET s /\
       (!w. w IN s /\ f w = Cx(&0) ==> w IN Z) /\
       (!a. a IN Z ==> ~(eventually (\w. f w = Cx(&0)) (at a)))
       ==> ?g. g holomorphic_on s /\ (!w. w IN s ==> ~(g w = Cx(&0))) /\
               (!w. w IN s
                    ==> f w = cproduct Z (\b. (w - b) pow (analytic_order f b))
                      *
                              g w)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`s:complex->bool`; `analytic_order (f:complex->complex)`]
      an201_fac0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Z:complex->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC ANALYTIC_ORDER_FACTOR THEN CONJ_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN EXISTS_TAC `s:complex->bool` THEN
      ASM_SIMP_TAC[ANALYTIC_ON_OPEN] THEN ASM SET_TAC[];
      ASM_SIMP_TAC[]]) in
  let an201_ap3 = prove
   (`!f:complex->complex P c r R Z.
       &0 < r /\ r < R /\ f holomorphic_on ball(c,R) /\
       P holomorphic_on ball(c,R) /\ FINITE Z /\ Z SUBSET ball(c,r) /\
       (!w. w IN ball(c,R) /\ f w = Cx(&0) ==> w IN Z) /\
       (!a. a IN Z ==> ~(eventually (\w. f w = Cx(&0)) (at a)))
       ==> ((\u. P u * complex_derivative f u / f u) has_path_integral
            (Cx(&2) * Cx(pi) * ii *
             vsum Z (\b. Cx(&(analytic_order f b)) * P b))) (circlepath(c,r))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:complex->complex`; `ball(c:complex,R)`;
                   `Z:complex->bool`] an201_ap2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[OPEN_BALL] THEN
      ASM_MESON_TAC[SUBSET_BALL; SUBSET_TRANS; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`g:complex->complex`; `P:complex->complex`; `c:complex`;
                   `r:real`; `R:real`; `analytic_order (f:complex->complex)`]
      an200_ap1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Z:complex->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  let an201_latsum = prove
   (`!(k:num->bool) (X:(num->complex)->bool) (s:A->bool) (m:A->num)
      (u:A->num->complex) (yv:num->complex).
       FINITE s /\
       (!j. j IN s
            ==> RESTRICTION k (u j) IN
                group_carrier(subgroup_generated
                  (product_group k (\i. ring_additive_group complex_ring)) X))
                    /\
       (!i. i IN k ==> yv i = vsum s (\j. Cx(&(m j)) * u j i))
       ==> RESTRICTION k yv IN
           group_carrier(subgroup_generated
             (product_group k (\i. ring_additive_group complex_ring)) X)`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `G = subgroup_generated (product_group (k:num->bool)
      (\i. ring_additive_group complex_ring)) (X:(num->complex)->bool)` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION k (yv:num->complex) =
      RESTRICTION k (\i. vsum s (\j. Cx(&((m:A->num) j)) *
                                     (u:A->num->complex) j i))`
    SUBST1_TAC THENL
    [REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x y:num->complex. RESTRICTION k x IN group_carrier G /\
      RESTRICTION k y IN group_carrier G
      ==> RESTRICTION k (\i. x i + y i) IN group_carrier G`
    (LABEL_TAC "add") THENL
    [REPEAT STRIP_TAC THEN
     SUBGOAL_THEN `RESTRICTION k (\i. (x:num->complex) i + y i) =
       group_mul G (RESTRICTION k x) (RESTRICTION k y)` SUBST1_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[SUBGROUP_GENERATED; PRODUCT_GROUP;
        RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION];
      MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]];
     ALL_TAC] THEN
    SUBGOAL_THEN `RESTRICTION k (\i:num. Cx(&0)) IN group_carrier G`
    (LABEL_TAC "zero") THENL
    [SUBGOAL_THEN `RESTRICTION k (\i:num. Cx(&0)) = group_id G` SUBST1_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[SUBGROUP_GENERATED; PRODUCT_GROUP;
        RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES];
      REWRITE_TAC[GROUP_ID]];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `!N (y:num->complex). RESTRICTION k y IN group_carrier G
                           ==> RESTRICTION k (\i. Cx(&N) * y i) IN
                               group_carrier G`
    (LABEL_TAC "mul") THENL
    [INDUCT_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_LZERO];
      REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD;
        COMPLEX_ADD_RDISTRIB; COMPLEX_MUL_LID] THEN
      USE_THEN "add" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
     ALL_TAC] THEN
    UNDISCH_TAC
     `!j:A. j IN s ==> RESTRICTION k ((u:A->num->complex) j) IN
                       group_carrier G` THEN
    UNDISCH_TAC `FINITE(s:A->bool)` THEN
    SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
    [REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0] THEN ASM_REWRITE_TAC[];
     MAP_EVERY X_GEN_TAC [`a0:A`; `s1:A->bool`] THEN STRIP_TAC THEN
     REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
     SIMP_TAC[VSUM_CLAUSES; ASSUME `FINITE(s1:A->bool)`;
              ASSUME `~((a0:A) IN s1)`] THEN
     USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]) in
  let an201_latper = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv n b (s:A->bool) (m:A->num)
      (u:A->num->complex) (yv:num->complex).
       FINITE s /\
       (!j. j IN s
            ==> RESTRICTION {i | i < n} (u j) IN
                curve_period_lattice l h (tp,src,cmap,cinv) n b) /\
       (!i. i < n ==> yv i = vsum s (\j. Cx(&(m j)) * u j i))
       ==> RESTRICTION {i | i < n} yv IN
           curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    REWRITE_TAC[curve_period_lattice] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC an201_latsum THEN
    MAP_EVERY EXISTS_TAC [`s:A->bool`; `m:A->num`; `u:A->num->complex`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]) in
  let an201_latdbl = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv n b (Zp:D->bool)
      (Zf:D->A->bool) (m:D->A->num) (A:D->A->num->complex)
      (P:D->A->num->complex).
       FINITE Zp /\ (!W. W IN Zp ==> FINITE(Zf W)) /\
       (!W a. W IN Zp /\ a IN Zf W
              ==> RESTRICTION {i | i < n} (\i. A W a i - P W a i) IN
                  curve_period_lattice l h (tp,src,cmap,cinv) n b)
       ==> RESTRICTION {i | i < n}
            (\i. vsum Zp (\W. vsum (Zf W) (\a. Cx(&(m W a)) * A W a i)) -
                 vsum Zp (\W. vsum (Zf W) (\a. Cx(&(m W a)) * P W a i))) IN
           curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:D`,`:A`] an201_latper) THEN
    MAP_EVERY EXISTS_TAC
     [`Zp:D->bool`; `\W:D. 1`;
      `\(W:D) (i:num). vsum ((Zf:D->A->bool) W)
         (\a. Cx(&((m:D->A->num) W a)) *
              ((A:D->A->num->complex) W a i - (P:D->A->num->complex) W a i))`]
                THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `W:D` THEN DISCH_TAC THEN MATCH_MP_TAC an201_latper THEN
      MAP_EVERY EXISTS_TAC
       [`(Zf:D->A->bool) W`; `(m:D->A->num) W`;
        `\(a:A) (i:num). (A:D->A->num->complex) W a i -
                         (P:D->A->num->complex) W a i`] THEN
      BETA_TAC THEN ASM_SIMP_TAC[ETA_AX];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID] THEN
      ASM_SIMP_TAC[GSYM VSUM_SUB] THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `W:D` THEN DISCH_TAC THEN BETA_TAC THEN
      ASM_SIMP_TAC[GSYM VSUM_SUB; COMPLEX_SUB_LDISTRIB]]) in
  let an202_hajl = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv n b
      (Zp:D->bool) (Zf:D->complex->bool) (m:D->complex->num)
      (c:D->complex) (r:D->real) (R0:D->real) (RR:D->complex->complex)
      (t:complex) (P:D->num->complex->complex) (A:D->complex->num->complex)
      (AJ:num->complex).
       FINITE Zp /\
       (!i. i < n
            ==> AJ i = vsum Zp (\W. vsum (Zf W) (\a. Cx(&(m W a)) * A W a i)))
              /\
       (!W. W IN Zp
            ==> &0 < r W /\ r W < R0 W /\ RR W holomorphic_on ball(c W,R0 W) /\
                FINITE (Zf W) /\ Zf W SUBSET ball(c W,r W) /\
                (!w. w IN ball(c W,R0 W) /\ RR W w - t = Cx(&0) ==> w IN Zf W)
                  /\
                (!a. a IN Zf W
                     ==> ~(eventually (\w. RR W w - t = Cx(&0)) (at a))) /\
                (!a. a IN Zf W ==> m W a = analytic_order (\u. RR W u - t) a) /\
                (!i. i < n ==> P W i holomorphic_on ball(c W,R0 W)) /\
                (!a. a IN Zf W
                     ==> RESTRICTION {i | i < n} (\i. A W a i - P W i a) IN
                         curve_period_lattice l h (tp,src,cmap,cinv) n b))
       ==> RESTRICTION {i | i < n}
            (\i. AJ i -
                 vsum Zp (\W. path_integral (circlepath(c W,r W))
                               (\w. (P W i w * complex_derivative (RR W) w) /
                                    (RR W w - t)) /
                              (Cx(&2) * Cx(pi) * ii))) IN
           curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!W i. W IN Zp /\ i < n
            ==> path_integral (circlepath((c:D->complex) W,(r:D->real) W))
                 (\w. ((P:D->num->complex->complex) W i w *
                       complex_derivative ((RR:D->complex->complex) W) w) /
                      (RR W w - t)) =
                Cx(&2) * Cx(pi) * ii *
                vsum ((Zf:D->complex->bool) W)
                     (\a. Cx(&((m:D->complex->num) W a)) * P W i a)`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`W:D`; `i:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `W:D`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC PATH_INTEGRAL_UNIQUE THEN
      SUBGOAL_THEN
       `vsum ((Zf:D->complex->bool) W) (\a. Cx(&((m:D->complex->num) W a)) *
                                           (P:D->num->complex->complex) W i a) =
        vsum (Zf W) (\a. Cx(&(analytic_order
                       (\u. (RR:D->complex->complex) W u - t) a)) * P W i a)`
      SUBST1_TAC THENL [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC HAS_PATH_INTEGRAL_EQ THEN
      EXISTS_TAC `\u. (P:D->num->complex->complex) W i u *
                      complex_derivative (\u. (RR:D->complex->complex) W u - t)
                        u /
                      (\u. RR W u - t) u` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[PATH_IMAGE_CIRCLEPATH; REAL_LT_IMP_LE] THEN
        X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(x:complex) IN ball((c:D->complex) W,(R0:D->real) W)`
        ASSUME_TAC THENL
         [UNDISCH_TAC `(x:complex) IN sphere((c:D->complex) W,(r:D->real) W)`
           THEN
          REWRITE_TAC[IN_SPHERE; IN_BALL] THEN ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN
         `complex_derivative (\u. (RR:D->complex->complex) W u - t) x =
          complex_derivative (RR W) x`
        SUBST1_TAC THENL
         [MP_TAC(ISPECL [`(RR:D->complex->complex) W`; `(\u:complex.
           t:complex)`;
                         `x:complex`] COMPLEX_DERIVATIVE_SUB) THEN
          REWRITE_TAC[COMPLEX_DERIVATIVE_CONST; COMPLEX_DIFFERENTIABLE_CONST;
                      COMPLEX_SUB_RZERO] THEN
          DISCH_THEN MATCH_MP_TAC THEN
          ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_BALL];
          REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC]];
        MATCH_MP_TAC an201_ap3 THEN EXISTS_TAC `(R0:D->real) W` THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST; ETA_AX]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
      `Zp:D->bool`; `Zf:D->complex->bool`; `m:D->complex->num`;
      `A:D->complex->num->complex`;
      `\W:D a:complex i:num. (P:D->num->complex->complex) W i a`] an201_latdbl)
        THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `(x:num->complex) = y ==> x IN s ==> y IN s`) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `W:D` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN MP_TAC CX_2PII_NZ THEN CONV_TAC COMPLEX_FIELD) in
  let an208_zeros = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv (p:B->bool) (r1:real)
      (l':C ring) (f:B->C) (tp':(C->bool)topology)
        (src':(C->bool)->(C->bool)->bool)
      (cmap':(C->bool)->(C->bool)->complex)
        (cinv':(C->bool)->complex->(C->bool))
      (Z:(C->bool)->bool) (rho:(C->bool)->real) (og:(C->bool)->(C->bool)->bool)
      (nbd0:(C->bool)->(C->bool)->bool) (s:B) (zeta:complex)
      (W:C->bool) (w:complex).
       field_extension (complex_ring,l) h /\ field_extension (l,l') f /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l) h /\ curve_over (complex_ring,l') (f o h) /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\
       curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
       complex_manifold (tp',src',cmap',cinv') /\ hausdorff_space tp' /\
       curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
       curve_place (complex_ring,l) h p /\
       (!W. W IN Z
            ==> curve_place (complex_ring,l') (f o h) W /\ &0 < rho W /\
                ball(cmap' W W,rho W) SUBSET IMAGE (cmap' W) (src' W) /\
                (!u. u IN ball(cmap' W W,rho W)
                     ==> f s IN cinv' W u /\
                         {y | y IN ring_carrier l /\ f y IN cinv' W u} IN src p
                           /\
                         cmap p {y | y IN ring_carrier l /\ f y IN cinv' W u} IN
                         ball(cmap p p,r1))) /\
       (!W u. W IN Z /\ u IN ball(cmap' W W,rho W) ==> cinv' W u IN og W INTER
         nbd0 W) /\
       (!W1 W2. W1 IN Z /\ W2 IN Z /\ ~(W1 = W2) ==> DISJOINT (og W1) (og W2))
         /\
       (!x y. x IN ball(cmap p p,r1) /\ y IN ball(cmap p p,r1) /\
              curve_eval (complex_ring,l) h (cinv p x) s =
              curve_eval (complex_ring,l) h (cinv p y) s
              ==> x = y) /\
       s IN ring_carrier l /\ zeta IN ball(cmap p p,r1) /\
       curve_place (complex_ring,l) h (cinv p zeta) /\ s IN cinv p zeta /\
       curve_ord l (cinv p zeta)
        (ring_sub l s (h (curve_eval (complex_ring,l) h (cinv p zeta) s))) = &1
          /\
       (!w. curve_place (complex_ring,l') (f o h) w /\
            (!y. y IN ring_carrier l ==> (f y IN w <=> y IN cinv p zeta))
            ==> w IN UNIONS {{x | x IN src' W /\ cmap' W x IN ball(cmap' W W,
              rho W / &2)} |
                             W IN Z}) /\
       W IN Z /\ w IN ball(cmap' W W,rho W) /\
       curve_eval (complex_ring,l') (f o h) (cinv' W w) (f s) =
       curve_eval (complex_ring,l) h (cinv p zeta) s
       ==> w IN ball(cmap' W W,rho W / &2)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
     `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
     `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `r1:real`; `l':C ring`;
       `f:B->C`;
     `tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
     `cmap':(C->bool)->(C->bool)->complex`;
       `cinv':(C->bool)->complex->(C->bool)`;
     `W:C->bool`; `(rho:(C->bool)->real) W`; `s:B`; `w:complex`; `zeta:complex`]
     an197_hmem) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(cinv':(C->bool)->complex->(C->bool)) W w` o
      check (fun th -> can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "UNIONS")) (concl th))) THEN
    DISCH_THEN(fun cov -> DISCH_THEN(fun th ->
      let a = CONJUNCTS th in
      ASSUME_TAC(el 0 a) THEN ASSUME_TAC(el 1 a) THEN
      MP_TAC(MP cov (CONJ (el 2 a) (el 3 a))))) THEN
    REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `W':C->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(W':C->bool) = W` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
                     `cmap':(C->bool)->(C->bool)->complex`;
                     `cinv':(C->bool)->complex->(C->bool)`; `W':C->bool`]
             COMPLEX_CHARTED_SPACE_CHART) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `curve_complex_charts (l':C ring) ((f:B->C) o
         (h:complex->B))
                      (tp':(C->bool)topology,src':(C->bool)->(C->bool)->bool,
                       cmap':(C->bool)->(C->bool)->complex,
                       cinv':(C->bool)->complex->(C->bool))` THEN
        REWRITE_TAC[curve_complex_charts] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
        STRIP_TAC] THEN
      SUBGOAL_THEN `&0 < (rho:(C->bool)->real) W'` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(cmap':(C->bool)->(C->bool)->complex) W'
                     ((cinv':(C->bool)->complex->(C->bool)) W w) IN
                    ball(cmap' W' W',(rho:(C->bool)->real) W')` ASSUME_TAC THENL
       [UNDISCH_TAC `(cmap':(C->bool)->(C->bool)->complex) W'
                      ((cinv':(C->bool)->complex->(C->bool)) W w) IN
                     ball(cmap' W' W',(rho:(C->bool)->real) W' / &2)` THEN
        UNDISCH_TAC `&0 < (rho:(C->bool)->real) W'` THEN
        REWRITE_TAC[IN_BALL] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(cinv':(C->bool)->complex->(C->bool)) W w IN og
        (W':C->bool) /\
                    cinv' W w IN og (W:C->bool)` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[IN_INTER]; ALL_TAC] THEN
      ASM_MESON_TAC[SET_RULE `!s t (x:C->bool). x IN s /\ x IN t ==> ~DISJOINT
        s t`];
      ASM_MESON_TAC[]]) in
  let an209_evr = prove
   (`!(P:complex->bool) a.
       eventually P (at a)
       ==> ?d. &0 < d /\ !z. z IN ball(a,d) /\ ~(z = a) ==> P z`,
    REPEAT GEN_TAC THEN REWRITE_TAC[EVENTUALLY_AT; IN_BALL] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[DIST_SYM; DIST_POS_LT]) in
  let an211_nev = prove
   (`!(RR:complex->complex) c rho t a.
       &0 < rho /\ RR holomorphic_on ball(c,rho) /\
       (!u. u IN ball(c,rho) /\ ~(u = c)
            ==> ~(complex_derivative RR u = Cx(&0))) /\
       a IN ball(c,rho)
       ==> ~(eventually (\w. RR w - t = Cx(&0)) (at a))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP an209_evr) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(REWRITE_RULE[OPEN_BALL; CONNECTED_BALL]
     (ISPECL [`\w:complex. (RR:complex->complex) w - t`;
              `ball(c:complex,rho)`;
              `(ball(a:complex,d) INTER ball(c,rho)) DELETE a`;
              `a:complex`] ANALYTIC_CONTINUATION)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST] THEN
      REPEAT CONJ_TAC THENL
       [SET_TAC[];
        MP_TAC(ISPECL [`ball(a:complex,d) INTER ball(c,rho)`; `a:complex`]
                      LIMPT_OF_OPEN) THEN
        ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL; IN_INTER; CENTRE_IN_BALL] THEN
        REWRITE_TAC[limit_point_of; IN_DELETE] THEN MESON_TAC[];
        REWRITE_TAC[IN_DELETE; IN_INTER] THEN ASM_MESON_TAC[]];
      DISCH_TAC] THEN
    SUBGOAL_THEN `(c + Cx(rho / &2)) IN ball(c:complex,rho) /\
                  ~(c + Cx(rho / &2) = c)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_BALL; dist; COMPLEX_EQ_ADD_LCANCEL_0; CX_INJ;
                  COMPLEX_RING `c - (c + x) = --x`; NORM_NEG; COMPLEX_NORM_CX]
                    THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `complex_derivative (RR:complex->complex) (c + Cx(rho / &2)) = Cx(&0)`
    MP_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      MAP_EVERY EXISTS_TAC [`\w:complex. t:complex`; `ball(c:complex,rho)`] THEN
      ASM_REWRITE_TAC[OPEN_BALL; HAS_COMPLEX_DERIVATIVE_CONST] THEN
      ASM_MESON_TAC[COMPLEX_SUB_0];
      ASM_MESON_TAC[]]) in
  let an199_ajt2 = prove
   (`!(Z:(C->bool)->bool) (D:(C->bool)->complex->bool)
      (cinv':(C->bool)->complex->(C->bool)) (G:(C->bool)->complex) S.
       FINITE S /\ FINITE Z /\
       S = UNIONS {IMAGE (cinv' W) (D W) | W IN Z} /\
       (!W1 W2 a1 a2. W1 IN Z /\ W2 IN Z /\ a1 IN D W1 /\ a2 IN D W2 /\
                      cinv' W1 a1 = cinv' W2 a2 ==> W1 = W2 /\ a1 = a2)
       ==> vsum S G = vsum Z (\W. vsum (D W) (\a. G (cinv' W a)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!W. W IN Z ==> FINITE ((D:(C->bool)->complex->bool) W)`
    ASSUME_TAC THENL
     [X_GEN_TAC `W:C->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`(cinv':(C->bool)->complex->(C->bool)) W`;
                     `(D:(C->bool)->complex->bool) W`] FINITE_IMAGE_INJ_EQ) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `S:(C->bool)->bool` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `S = IMAGE (\x. (cinv':(C->bool)->complex->(C->bool)) (FST x) (SND x))
            {W,a | W IN Z /\ a IN (D:(C->bool)->complex->bool) W}`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[UNIONS_GSPEC] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_PAIR_THM; IN_ELIM_THM; IN_IMAGE;
                  EXISTS_PAIR_THM; PAIR_EQ; FST; SND] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Z:(C->bool)->bool`; `D:(C->bool)->complex->bool`;
      `\W a. (G:(C->bool)->complex)
             ((cinv':(C->bool)->complex->(C->bool)) W a)`]
      VSUM_VSUM_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`\x. (cinv':(C->bool)->complex->(C->bool)) (FST x) (SND x)`;
      `G:(C->bool)->complex`;
      `{W,a | W IN Z /\ a IN (D:(C->bool)->complex->bool) W}`] VSUM_IMAGE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; PAIR_EQ; FST; SND] THEN
        REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; o_THM; FST; SND] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND]) in
  let an186_corrsingle = prove
   (`!(l:B ring) (h:complex->B) (l':C ring) (f:B->C) (g:B->C) (v:B->bool).
       field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
       field_extension (complex_ring,l') (f o h) /\
       finite_extension (l,l') f /\
       algebraic_extension (l,l') g /\ finite_extension (l,l') g /\
       (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
       curve_place (complex_ring,l) h v
       ==> curve_divisor_pushforward (l,l') g
            (curve_divisor_pullback (complex_ring,l,l') h f (frag_of v)) =
           iterate frag_add
            {w | curve_place (complex_ring,l') (f o h) w /\
                 !x. x IN ring_carrier l ==> (f x IN w <=> x IN v)}
            (\w. frag_cmul
                  (&(ramification_index
                      (subring_generated l v,subring_generated l' w) f
                      {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}))
                  (frag_of {y | y IN ring_carrier l /\ g y IN w}))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(g:B->C) o (h:complex->B) = f o h` ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
      ASM_MESON_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `l':C ring`; `h:complex->B`;
      `f:B->C`; `v:B->bool`; `&1:int`] CURVE_DIVISOR_PULLBACK_SINGLE) THEN
    ASM_REWRITE_TAC[INT_MUL_LID] THEN
    SUBGOAL_THEN `frag_cmul (&1) (frag_of (v:B->bool)) = frag_of v`
    SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `FINITE {w | curve_place (complex_ring,l') ((f:B->C) o (h:complex->B)) w /\
                  !x. x IN ring_carrier l ==> (f x IN w <=> x IN v)}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESTRICT_FIBER_FINITE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [curve_divisor_pushforward] THEN
    ASM_SIMP_TAC[FRAG_EXTEND_SUM] THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    X_GEN_TAC `w:C->bool` THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    STRIP_TAC THEN REWRITE_TAC[FRAG_EXTEND_CMUL] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `l':C ring`; `h:complex->B`;
      `g:B->C`; `w:C->bool`] CURVE_DIVISOR_PUSHFORWARD_SINGLE_ALGCLOSED) THEN
    ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                    curve_divisor_pushforward]) in
  let an199_ajt1 = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv n b p0 (l':C ring)
      (f:B->C) (g:B->C) (v:B->bool) i.
       field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
       field_extension (complex_ring,l') (f o h) /\
       finite_extension (l,l') f /\
       algebraic_extension (l,l') g /\ finite_extension (l,l') g /\
       (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
       curve_place (complex_ring,l) h v /\ i < n
       ==> curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
            (curve_divisor_pushforward (l,l') g
              (curve_divisor_pullback (complex_ring,l,l') h f (frag_of v))) i =
           vsum {w | curve_place (complex_ring,l') (f o h) w /\
                     !x. x IN ring_carrier l ==> (f x IN w <=> x IN v)}
            (\w. Cx(&(ramification_index
                       (subring_generated l v,subring_generated l' w) f
                       {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN
                         w))})) *
                 curve_abel_jacobi_vec l h (tp,src,cmap,cinv) n b p0
                  {y | y IN ring_carrier l /\ g y IN w} i)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL an186_corrsingle) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `FINITE {w | curve_place (complex_ring,l') ((f:B->C) o (h:complex->B)) w /\
                  !x. x IN ring_carrier l ==> (f x IN w <=> x IN (v:B->bool))}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESTRICT_FIBER_FINITE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\w. curve_abel_jacobi_vec (l:B ring) h (tp,src,cmap,cinv) n b p0 w i`;
      `\d. curve_abel_jacobi_div (l:B ring) h (tp,src,cmap,cinv) n b p0 d i`]
     CURVE_ABEL_JACOBI_DIV_LINEAR) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[curve_abel_jacobi_div; RESTRICTION; IN_ELIM_THM];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `!(F:(C->bool)->(B->bool)frag) s. FINITE s
        ==> curve_abel_jacobi_div (l:B ring) h (tp,src,cmap,cinv) n b p0
             (iterate frag_add s F) i =
            vsum s (\w. curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                         (F w) i)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD;
                     NEUTRAL_FRAG_ADD; VSUM_CLAUSES; COMPLEX_VEC_0];
        REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD;
                     VSUM_CLAUSES]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[int_of_num_th]) in
  let an199_ajt = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv n b p0 (l':C ring)
      (f:B->C) (g:B->C) (v:B->bool) i (Z:(C->bool)->bool)
      (D:(C->bool)->complex->bool) (cinv':(C->bool)->complex->(C->bool)).
       field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
       field_extension (complex_ring,l') (f o h) /\
       finite_extension (l,l') f /\
       algebraic_extension (l,l') g /\ finite_extension (l,l') g /\
       (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
       curve_place (complex_ring,l) h v /\ i < n /\ FINITE Z /\
       {w | curve_place (complex_ring,l') (f o h) w /\
            !x. x IN ring_carrier l ==> (f x IN w <=> x IN v)} =
       UNIONS {IMAGE (cinv' W) (D W) | W IN Z} /\
       (!W1 W2 a1 a2. W1 IN Z /\ W2 IN Z /\ a1 IN D W1 /\ a2 IN D W2 /\
                      cinv' W1 a1 = cinv' W2 a2 ==> W1 = W2 /\ a1 = a2)
       ==> curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
            (curve_divisor_pushforward (l,l') g
              (curve_divisor_pullback (complex_ring,l,l') h f (frag_of v))) i =
           vsum Z (\W. vsum (D W)
            (\a. Cx(&(ramification_index
                       (subring_generated l v,subring_generated l' (cinv' W a))
                         f
                       {y | y IN cinv' W a /\
                            (y = ring_0 l' \/ ~(ring_inv l' y IN cinv' W a))}))
                              *
                 curve_abel_jacobi_vec l h (tp,src,cmap,cinv) n b p0
                  {y | y IN ring_carrier l /\ g y IN cinv' W a} i))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `FINITE {w | curve_place (complex_ring,l') ((f:B->C) o (h:complex->B)) w /\
                  !x. x IN ring_carrier l ==> (f x IN w <=> x IN (v:B->bool))}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESTRICT_FIBER_FINITE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL an199_ajt1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    W(fun (asl,w) -> let t = lhand w in
      MP_TAC(ISPECL [`Z:(C->bool)->bool`; `D:(C->bool)->complex->bool`;
        `cinv':(C->bool)->complex->(C->bool)`; rand t; rand(rator t)]
        an199_ajt2)) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]) in
  let an212_blat = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv (p:B->bool) (r1:real)
      (l':C ring) (f:B->C) (g:B->C) (tp':(C->bool)topology)
      (src':(C->bool)->(C->bool)->bool) (cmap':(C->bool)->(C->bool)->complex)
      (cinv':(C->bool)->complex->(C->bool)) (Z:(C->bool)->bool)
      (rho:(C->bool)->real) (og:(C->bool)->(C->bool)->bool)
      (nbd0:(C->bool)->(C->bool)->bool) (D:(C->bool)->complex->bool)
      (zeta:complex) (n:num) (b:num->(B->B)->bool) (p0:B->bool)
      (Psi:(C->bool)->num->complex->complex).
       field_extension (complex_ring,l) h /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l) h /\ curve_over (complex_ring,l') (f o h) /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\
       complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
       curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
       curve_complex_charts l' (f o h) (tp',src',cmap',cinv') /\
       complex_manifold (tp',src',cmap',cinv') /\ hausdorff_space tp' /\
       curve_charts_meromorphic l' (f o h) (tp',src',cmap',cinv') /\
       finite_extension (l,l') f /\
       algebraic_extension (l,l') g /\ finite_extension (l,l') g /\
       (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
       curve_place (complex_ring,l) h p /\
       &0 < r1 /\ ball(cmap p p,r1) SUBSET IMAGE (cmap p) (src p) /\
       (!z. z IN ball(cmap p p,r1) ==> curve_uniformizer l p IN cinv p z) /\
       (\z. curve_eval (complex_ring,l) h (cinv p z) (curve_uniformizer l p))
        analytic_on ball(cmap p p,r1) /\
       curve_eval (complex_ring,l) h (cinv p (cmap p p))
        (curve_uniformizer l p) = Cx(&0) /\
       (!z. z IN ball(cmap p p,r1)
            ==> ~(complex_derivative (\z. curve_eval (complex_ring,l) h
                   (cinv p z) (curve_uniformizer l p)) z = Cx(&0))) /\
       (!x y. x IN ball(cmap p p,r1) /\ y IN ball(cmap p p,r1) /\
              curve_eval (complex_ring,l) h (cinv p x) (curve_uniformizer l p) =
              curve_eval (complex_ring,l) h (cinv p y) (curve_uniformizer l p)
              ==> x = y) /\
       FINITE Z /\
       (!W. W IN Z
            ==> curve_place (complex_ring,l') (f o h) W /\ &0 < rho W /\
                ball(cmap' W W,rho W) SUBSET IMAGE (cmap' W) (src' W) /\
                (!u. u IN ball(cmap' W W,rho W)
                     ==> cinv' W u IN og W INTER nbd0 W /\
                         f (curve_uniformizer l p) IN cinv' W u /\
                         {y | y IN ring_carrier l /\ f y IN cinv' W u} IN src p
                           /\
                         cmap p {y | y IN ring_carrier l /\ f y IN cinv' W u} IN
                         ball(cmap p p,r1)) /\
                (\z. curve_eval (complex_ring,l') (f o h) (cinv' W z)
                      (f (curve_uniformizer l p))) holomorphic_on
                 ball(cmap' W W,rho W) /\
                curve_eval (complex_ring,l') (f o h) (cinv' W (cmap' W W))
                 (f (curve_uniformizer l p)) = Cx(&0) /\
                (!u. u IN ball(cmap' W W,rho W) /\ ~(u = cmap' W W)
                     ==> ~(complex_derivative (\z. curve_eval (complex_ring,l')
                            (f o h) (cinv' W z) (f (curve_uniformizer l p))) u =
                           Cx(&0))) /\
                (!i. i < n ==> Psi W i holomorphic_on ball(cmap' W W,rho W)) /\
                (!u. u IN ball(cmap' W W,rho W)
                     ==> RESTRICTION {i | i < n}
                          (\i. curve_abel_jacobi_vec l h (tp,src,cmap,cinv) n b
                            p0
                                {y | y IN ring_carrier l /\ g y IN cinv' W u} i
                                  -
                               curve_abel_jacobi_vec l h (tp,src,cmap,cinv) n b
                                 p0
                                {y | y IN ring_carrier l /\ g y IN W} i -
                               (Psi W i u - Psi W i (cmap' W W))) IN
                         curve_period_lattice l h (tp,src,cmap,cinv) n b)) /\
       (!W1 W2. W1 IN Z /\ W2 IN Z /\ ~(W1 = W2) ==> DISJOINT (og W1) (og W2))
         /\
       zeta IN ball(cmap p p,r1) /\
       (!w. curve_place (complex_ring,l') (f o h) w /\
            (!y. y IN ring_carrier l ==> (f y IN w <=> y IN cinv p zeta))
            ==> w IN UNIONS {{x | x IN src' W /\
                                  cmap' W x IN ball(cmap' W W,rho W / &2)} |
                             W IN Z}) /\
       (!W. D W = {a | a IN ball(cmap' W W,rho W / &2) /\
                       curve_eval (complex_ring,l') (f o h) (cinv' W a)
                        (f (curve_uniformizer l p)) =
                       curve_eval (complex_ring,l) h (cinv p zeta)
                        (curve_uniformizer l p)})
       ==> RESTRICTION {i | i < n}
            (\i. curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                  (curve_divisor_pushforward (l,l') g
                    (curve_divisor_pullback (complex_ring,l,l') h f
                      (frag_of (cinv p zeta)))) i -
                 vsum Z (\W. path_integral (circlepath(cmap' W W,rho W / &2))
                       (\w. ((Psi W i w -
                              (Psi W i (cmap' W W) -
                               curve_abel_jacobi_vec l h (tp,src,cmap,cinv) n b
                                 p0
                                {y | y IN ring_carrier l /\ g y IN W} i)) *
                             complex_derivative (\z. curve_eval (complex_ring,
                               l')
                              (f o h) (cinv' W z) (f (curve_uniformizer l p)))
                                w)
                                /
                            (curve_eval (complex_ring,l') (f o h) (cinv' W w)
                              (f (curve_uniformizer l p)) -
                             curve_eval (complex_ring,l) h (cinv p zeta)
                              (curve_uniformizer l p))) /
                      (Cx(&2) * Cx(pi) * ii))) IN
           curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!W a. W IN Z /\
            a IN ball((cmap':(C->bool)->(C->bool)->complex) W W,rho W)
            ==> RESTRICTION {i | i < n}
                 (\i. curve_abel_jacobi_vec (l:B ring) h (tp,src,cmap,cinv) n b
                   p0
                       {y | y IN ring_carrier l /\
                            (g:B->C) y IN (cinv':(C->bool)->complex->(C->bool))
                              W
                              a} i -
                      ((Psi:(C->bool)->num->complex->complex) W i a -
                       (Psi W i (cmap' W W) -
                        curve_abel_jacobi_vec l h (tp,src,cmap,cinv) n b p0
                         {y | y IN ring_carrier l /\ g y IN W} i))) IN
                curve_period_lattice l h (tp,src,cmap,cinv) n b`
    (LABEL_TAC "lat") THENL
     [REPEAT STRIP_TAC THEN
      ONCE_REWRITE_TAC[COMPLEX_RING
       `(x:complex) - (z - (w - y)) = x - y - (z - w)`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) (f:B->C)` ASSUME_TAC
    THENL [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_uniformizer l (p:B->bool) IN ring_carrier l` ASSUME_TAC
    THENL [ASM_MESON_TAC[CURVE_UNIFORMIZER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                   `src:(B->bool)->(B->bool)->bool`;
                   `cmap:(B->bool)->(B->bool)->complex`;
                   `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `r1:real`;
                   `zeta:complex`] an192_ordsig) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                   `src:(B->bool)->(B->bool)->bool`;
                   `cmap:(B->bool)->(B->bool)->complex`;
                   `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `r1:real`;
                   `l':C ring`; `f:B->C`; `tp':(C->bool)topology`;
                   `src':(C->bool)->(C->bool)->bool`;
                   `cmap':(C->bool)->(C->bool)->complex`;
                   `cinv':(C->bool)->complex->(C->bool)`; `Z:(C->bool)->bool`;
                   `rho:(C->bool)->real`; `og:(C->bool)->(C->bool)->bool`;
                   `nbd0:(C->bool)->(C->bool)->bool`;
                   `D:(C->bool)->complex->bool`; `curve_uniformizer l
                     (p:B->bool)`;
                   `zeta:complex`] an198_fibre) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN `!W:C->bool. W IN Z ==> FINITE ((D:(C->bool)->complex->bool)
      W)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `l':C ring`; `f:B->C`;
                     `(cinv:(B->bool)->complex->(B->bool)) p zeta`;
                     `Z:(C->bool)->bool`; `D:(C->bool)->complex->bool`;
                     `cinv':(C->bool)->complex->(C->bool)`] an209_dfin) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!W w. W IN Z /\
            w IN ball((cmap':(C->bool)->(C->bool)->complex) W W,rho W) /\
            curve_eval (complex_ring,l') ((f:B->C) o (h:complex->B))
             ((cinv':(C->bool)->complex->(C->bool)) W w)
             (f (curve_uniformizer l (p:B->bool))) =
            curve_eval (complex_ring,l) h
             ((cinv:(B->bool)->complex->(B->bool)) p zeta) (curve_uniformizer l
               p)
            ==> w IN ball(cmap' W W,rho W / &2)`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`W:C->bool`; `w:complex`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                     `src:(B->bool)->(B->bool)->bool`;
                     `cmap:(B->bool)->(B->bool)->complex`;
                     `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`;
                       `r1:real`;
                     `l':C ring`; `f:B->C`; `tp':(C->bool)topology`;
                     `src':(C->bool)->(C->bool)->bool`;
                     `cmap':(C->bool)->(C->bool)->complex`;
                     `cinv':(C->bool)->complex->(C->bool)`; `Z:(C->bool)->bool`;
                     `rho:(C->bool)->real`; `og:(C->bool)->(C->bool)->bool`;
                     `nbd0:(C->bool)->(C->bool)->bool`;
                     `curve_uniformizer l (p:B->bool)`; `zeta:complex`;
                     `W:C->bool`; `w:complex`] an208_zeros) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
        SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
      `Z:(C->bool)->bool`; `D:(C->bool)->complex->bool`;
      `\(W:C->bool) (a:complex).
         ramification_index
          (subring_generated (l:B ring)
            ((cinv:(B->bool)->complex->(B->bool)) p zeta),
           subring_generated (l':C ring)
            ((cinv':(C->bool)->complex->(C->bool)) W a)) (f:B->C)
          {y | y IN cinv' W a /\ (y = ring_0 l' \/ ~(ring_inv l' y IN cinv' W
            a))}`;
      `\W:C->bool. (cmap':(C->bool)->(C->bool)->complex) W W`;
      `\W:C->bool. (rho:(C->bool)->real) W / &2`; `rho:(C->bool)->real`;
      `\(W:C->bool) (z:complex). curve_eval (complex_ring,l') ((f:B->C) o h)
         ((cinv':(C->bool)->complex->(C->bool)) W z) (f (curve_uniformizer l
           p))`;
      `curve_eval (complex_ring,l) (h:complex->B)
        ((cinv:(B->bool)->complex->(B->bool)) p zeta) (curve_uniformizer l p)`;
      `\(W:C->bool) (i:num) (u:complex).
         (Psi:(C->bool)->num->complex->complex) W i u -
         (Psi W i ((cmap':(C->bool)->(C->bool)->complex) W W) -
          curve_abel_jacobi_vec (l:B ring) h (tp,src,cmap,cinv) n b p0
           {y | y IN ring_carrier l /\ (g:B->C) y IN W} i)`;
      `\(W:C->bool) (a:complex) (i:num).
         curve_abel_jacobi_vec (l:B ring) h (tp,src,cmap,cinv) n b p0
          {y | y IN ring_carrier l /\
               (g:B->C) y IN (cinv':(C->bool)->complex->(C->bool)) W a} i`;
      `\i. curve_abel_jacobi_div (l:B ring) h (tp,src,cmap,cinv) n b p0
            (curve_divisor_pushforward (l,l':C ring) (g:B->C)
              (curve_divisor_pullback (complex_ring,l,l') h (f:B->C)
                (frag_of ((cinv:(B->bool)->complex->(B->bool)) p zeta)))) i`]
     an202_hajl)) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC an199_ajt THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `W:C->bool` THEN DISCH_TAC THEN
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      try STRIP_ASSUME_TAC(MP (ISPEC `W:C->bool` th) (ASSUME `(W:C->bool) IN
        Z`))
      with Failure _ -> ALL_TAC) ths) THEN
    SUBGOAL_THEN
     `!a. a IN (D:(C->bool)->complex->bool) W
          ==> a IN ball((cmap':(C->bool)->(C->bool)->complex) W W,rho W)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM; IN_BALL] THEN
      UNDISCH_TAC `&0 < rho(W:C->bool)` THEN
      MESON_TAC[REAL_ARITH `&0 < r /\ x < r / &2 ==> x < r`];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `&0 < rho(W:C->bool)` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < rho(W:C->bool)` THEN REAL_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      X_GEN_TAC `w:complex` THEN REWRITE_TAC[COMPLEX_SUB_0] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
      MP_TAC(BETA_RULE(ISPECL
       [`\z. curve_eval (complex_ring,l') ((f:B->C) o (h:complex->B))
              ((cinv':(C->bool)->complex->(C->bool)) W z)
              (f (curve_uniformizer l (p:B->bool)))`;
        `(cmap':(C->bool)->(C->bool)->complex) W W`; `rho(W:C->bool):real`;
        `curve_eval (complex_ring,l) (h:complex->B)
          ((cinv:(B->bool)->complex->(B->bool)) p zeta) (curve_uniformizer l
            p)`;
        `a:complex`] an211_nev)) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
        SIMP_TAC[]];
      X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> MP_TAC(SPECL [`W:C->bool`; `a:complex`] th) THEN
        ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                        DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN ASM_SIMP_TAC[];
      X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
      USE_THEN "lat" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]) in
  let an204_dercont = prove
   (`!(ff:complex->complex) (gg:complex->complex) (c:complex) (r:real).
       &0 < r /\ ff holomorphic_on ball(c,r) /\ gg continuous (at c) /\
       (!z. z IN ball(c,r) /\ ~(z = c)
            ==> (ff has_complex_derivative gg z) (at z))
       ==> (ff has_complex_derivative gg c) (at c)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(ff has_complex_derivative complex_derivative ff c) (at c)`
    MP_TAC THENL
     [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `ball(c:complex,r)` THEN
      ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(ISPEC `at (c:complex)` LIM_UNIQUE) THEN
    EXISTS_TAC `gg:complex->complex` THEN REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LIM_TRANSFORM_AT THEN
      EXISTS_TAC `complex_derivative (ff:complex->complex)` THEN
      EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE
         THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_BALL] THEN
        ASM_MESON_TAC[DIST_SYM; DIST_NZ];
        REWRITE_TAC[GSYM CONTINUOUS_AT] THEN
        MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `ball(c:complex,r)` THEN
        ASM_SIMP_TAC[HOLOMORPHIC_COMPLEX_DERIVATIVE; OPEN_BALL;
          CENTRE_IN_BALL]];
      ASM_REWRITE_TAC[GSYM CONTINUOUS_AT]]) in
  let an205_readcont = prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv p om.
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       curve_over (complex_ring,l) h /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
       curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
       curve_place (complex_ring,l) h p /\
       om IN {z | z IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                  !v. curve_place (complex_ring,l) h v
                      ==> ?f. f IN v /\
                              z = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l v))}
       ==> (curve_read_differential l h (tp,src,cmap,cinv) p om) continuous
           (at (cmap p p))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
      THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `curve_place (complex_ring,l) (h:complex->B) p` THEN
      REWRITE_TAC[curve_place; valuation_subring; subring_of] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_uniformizer l (p:B->bool) IN p` ASSUME_TAC THENL
     [ASM_MESON_TAC[CURVE_UNIFORMIZER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                   `src:(B->bool)->(B->bool)->bool`;
                   `cmap:(B->bool)->(B->bool)->complex`;
                   `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `a:B`]
      CURVE_COMPLEX_CHARTS_READ_ANALYTIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
                   `src:(B->bool)->(B->bool)->bool`;
                   `cmap:(B->bool)->(B->bool)->complex`;
                   `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`;
                   `curve_uniformizer l (p:B->bool)`]
      CURVE_COMPLEX_CHARTS_READ_ANALYTIC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP ANALYTIC_COMPLEX_DERIVATIVE) THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`;
                   `tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
                   `cmap:(B->bool)->(B->bool)->complex`;
                   `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`;
                   `curve_uniformizer l (p:B->bool)`; `a:B`]
      CURVE_READ_DIFFERENTIAL_SMUL_KAHLER_D) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[EVENTUALLY_AT] THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)
      ASSUME_TAC) THEN
    MATCH_MP_TAC CONTINUOUS_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\z. curve_eval (complex_ring,l) h (cinv (p:B->bool) z) (a:B) *
           complex_derivative
            (\u. curve_eval (complex_ring,l) (h:complex->B) (cinv p u)
                  (curve_uniformizer l p)) z`; `d:real`] THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
      ASM_CASES_TAC `y = (cmap:(B->bool)->(B->bool)->complex) p p` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[DIST_POS_LT];
      MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN REWRITE_TAC[ETA_AX] THEN
      CONJ_TAC THEN MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
      MATCH_MP_TAC ANALYTIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `{(cmap:(B->bool)->(B->bool)->complex) p p}` THEN
      ASM_REWRITE_TAC[IN_SING]]) in
  let an205_gtall = prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv p om
      (G:complex->complex) r.
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       curve_over (complex_ring,l) h /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
       curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
       curve_place (complex_ring,l) h p /\
       om IN {z | z IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                  !v. curve_place (complex_ring,l) h v
                      ==> ?f. f IN v /\
                              z = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l v))} /\
       &0 < r /\ G holomorphic_on ball(cmap p p,r) /\
       (!z. z IN ball(cmap p p,r) /\ ~(z = cmap p p)
            ==> (G has_complex_derivative
                 curve_read_differential l h (tp,src,cmap,cinv) p om z) (at z))
       ==> !z. z IN ball(cmap p p,r)
               ==> (G has_complex_derivative
                    curve_read_differential l h (tp,src,cmap,cinv) p om z)
                   (at z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC `z = (cmap:(B->bool)->(B->bool)->complex) p p` THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN MATCH_MP_TAC an204_dercont THEN
      EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC an205_readcont THEN EXISTS_TAC `x:B` THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]]) in
  let an211_bder = prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv p
      (om:num->(B->B)->bool) (Gt:complex->num->complex)
      (Gd:complex->num->complex) (Tr:num->complex->complex)
      (R:complex->complex) (r0:real) (n:num).
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       curve_over (complex_ring,l) h /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
       curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
       curve_place (complex_ring,l) h p /\
       (!i. i < n
            ==> om i IN
                {z | z IN group_carrier(FST(kahler_module (complex_ring,l) h))
                  /\
                     !v. curve_place (complex_ring,l) h v
                         ==> ?f. f IN v /\
                                 z = SND(kahler_module (complex_ring,l) h) f
                                      (kahler_d (complex_ring,l) h
                                        (curve_uniformizer l v))}) /\
       &0 < r0 /\
       (!u i. u IN ball(cmap p p,r0) /\ i < n
              ==> ((\z. Gt z i) has_complex_derivative Gd u i) (at u)) /\
       (!u i. u IN ball(cmap p p,r0) /\ ~(u = cmap p p) /\ i < n
              ==> ((\z. Gt z i) has_complex_derivative
                   (Tr i u * complex_derivative R u)) (at u)) /\
       (!i. i < n
            ==> eventually
                 (\z. curve_read_differential l h (tp,src,cmap,cinv) p (om i) z
                   =
                      Tr i z * complex_derivative R z) (at (cmap p p)))
       ==> ?r. &0 < r /\ r <= r0 /\
               !u i. u IN ball(cmap p p,r) /\ i < n
                     ==> ((\z. Gt z i) has_complex_derivative
                          curve_read_differential l h (tp,src,cmap,cinv) p
                           (om i) u) (at u)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `n = 0` THENL
     [EXISTS_TAC `r0:real` THEN ASM_REWRITE_TAC[LT; REAL_LE_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `eventually (\z. !i. i < n
          ==> curve_read_differential l (h:complex->B) (tp,src,cmap,cinv) p
               ((om:num->(B->B)->bool) i) z =
              (Tr:num->complex->complex) i z *
              complex_derivative (R:complex->complex) z)
       (at ((cmap:(B->bool)->(B->bool)->complex) p p))`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`at ((cmap:(B->bool)->(B->bool)->complex) p p)`;
        `\i z. curve_read_differential l (h:complex->B) (tp,src,cmap,cinv) p
                ((om:num->(B->B)->bool) i) z =
               (Tr:num->complex->complex) i z *
               complex_derivative (R:complex->complex) z`;
        `{i:num | i < n}`] EVENTUALLY_FORALL) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      ANTS_TAC THENL [EXISTS_TAC `0` THEN ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP an209_evr) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min r0 d:real` THEN
    ASM_REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL] THEN
    X_GEN_TAC `u:complex` THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\z. (Gt:complex->num->complex) z i) holomorphic_on
                  ball((cmap:(B->bool)->(B->bool)->complex) p p,min r0 d)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) p p,r0)` THEN
      CONJ_TAC THENL
       [SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_BALL] THEN ASM_MESON_TAC[];
        MATCH_MP_TAC SUBSET_BALL THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN ball((cmap:(B->bool)->(B->bool)->complex) p p,min r0 d) /\
          ~(w = cmap p p)
          ==> ((\z. (Gt:complex->num->complex) z i) has_complex_derivative
               curve_read_differential l (h:complex->B) (tp,src,cmap,cinv) p
                ((om:num->(B->B)->bool) i) w) (at w)`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
      SUBGOAL_THEN `w IN ball((cmap:(B->bool)->(B->bool)->complex) p p,r0) /\
                    w IN ball(cmap p p,d)` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[IN_BALL; REAL_LT_MIN]; ALL_TAC] THEN
      SUBGOAL_THEN
       `curve_read_differential l (h:complex->B) (tp,src,cmap,cinv) p
         ((om:num->(B->B)->bool) i) w =
        (Tr:num->complex->complex) i w *
        complex_derivative (R:complex->complex) w`
      SUBST1_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
                   `src:(B->bool)->(B->bool)->bool`;
                   `cmap:(B->bool)->(B->bool)->complex`;
                   `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`;
                   `(om:num->(B->B)->bool) i`;
                   `\z. (Gt:complex->num->complex) z i`; `min r0 d:real`]
                  an205_gtall) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_SIMP_TAC[REAL_LT_MIN];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let an212_znon = prove
   (`!(l:B ring) (h:complex->B) (x:B) (l':C ring) (f:B->C) (g:B->C) (p:B->bool).
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l') (f o h) /\
       algebraic_extension (l,l') f /\
       (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
       finite_extension (l,l') g /\
       curve_place (complex_ring,l) h p
       ==> ?w. curve_place (complex_ring,l') (f o h) w /\
               !y. y IN ring_carrier l ==> (f y IN w <=> y IN p)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `l':C ring`;
      `f:B->C`; `g:B->C`] an185_finphi) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) f` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `field (l:B ring) /\ field (l':C ring)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
    SUBGOAL_THEN
     `finite_extension
       (subfield_generated l'
         ((f:B->C) x INSERT IMAGE (f o h) (ring_carrier complex_ring)),l') I`
    ASSUME_TAC THENL
     [ABBREV_TAC
       `s = (x:B) INSERT IMAGE (h:complex->B) (ring_carrier complex_ring)` THEN
      SUBGOAL_THEN
       `(f:B->C) x INSERT IMAGE (f o h) (ring_carrier complex_ring) =
        IMAGE f (s:B->bool)`
      SUBST1_TAC THENL
       [EXPAND_TAC "s" THEN REWRITE_TAC[IMAGE_CLAUSES; IMAGE_o]; ALL_TAC] THEN
      SUBGOAL_THEN `(s:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
       [EXPAND_TAC "s" THEN ASM_REWRITE_TAC[INSERT_SUBSET] THEN
        SUBGOAL_THEN `ring_homomorphism (complex_ring,l:B ring) h` MP_TAC THENL
         [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
          SIMP_TAC[ring_homomorphism]];
        ALL_TAC] THEN
      SUBGOAL_THEN `field_extension (subfield_generated l (s:B->bool),l) I`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
      SUBGOAL_THEN `field (subfield_generated l (s:B->bool))` ASSUME_TAC THENL
       [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `f:B->C`; `s:B->bool`]
        SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`I:B->B`; `f:B->C`; `subfield_generated l (s:B->bool)`;
        `l:B ring`; `l':C ring`] FIELD_EXTENSION_TRANS) THEN
      ASM_REWRITE_TAC[I_O_ID] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`I:B->B`; `f:B->C`; `subfield_generated l (s:B->bool)`;
        `l:B ring`; `l':C ring`] FINITE_EXTENSION_TRANS_EQ) THEN
      ASM_REWRITE_TAC[I_O_ID] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`f:B->C`; `I:C->C`; `subfield_generated l (s:B->bool)`;
        `subfield_generated l' (IMAGE (f:B->C) s)`; `l':C ring`]
        FINITE_EXTENSION_EQ_IMAGE) THEN
      ASM_REWRITE_TAC[IMAGE_I; FIELD_EXTENSION_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `l':C ring`; `h:complex->B`;
                   `f:B->C`; `(f:B->C) x`; `p:B->bool`]
      CURVE_PLACE_OVER_VALUATION_SUBRING) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[curve_place]) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_homomorphism (l:B ring,l':C ring) f` MP_TAC THENL
       [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:C->bool` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
      THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN DISCH_TAC THEN
    EXISTS_TAC `w:C->bool` THEN ASM_MESON_TAC[]) in
  let an209_gd = prove
   (`!(Z:D->bool) (c:D->complex) (rho:D->real) (RR:D->complex->complex)
      (P:D->num->complex->complex) (R:complex->complex) c0 r0 r1 eps (n:num).
       FINITE Z /\
       (!W. W IN Z ==> &0 < rho W /\ RR W holomorphic_on ball(c W,rho W) /\
                       (!i. i < n ==> P W i holomorphic_on ball(c W,rho W))) /\
       (!W u. W IN Z /\ u IN sphere(c W,rho W / &2) ==> eps <= norm(RR W u)) /\
       R holomorphic_on ball(c0,r1) /\ ball(c0,r0) SUBSET ball(c0,r1) /\
       (!z. z IN ball(c0,r0) ==> norm(R z) < eps)
       ==> !u i. u IN ball(c0,r0) /\ i < n
                 ==> ((\z. vsum Z (\W. path_integral (circlepath(c W,rho W /
                   &2))
                                   (\w. (P W i w * complex_derivative (RR W) w)
                                     /
                                        (RR W w - R z)) /
                                  (Cx(&2) * Cx(pi) * ii)))
                      has_complex_derivative
                      vsum Z (\W. (path_integral (circlepath(c W,rho W / &2))
                               (\w. complex_derivative (P W i) w / (RR W w - R
                                 u)) *
                              complex_derivative R u) / (Cx(&2) * Cx(pi) * ii)))
                     (at u)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Z:D->bool`; `c:D->complex`; `\W:D. (rho:D->real) W / &2`;
                   `RR:D->complex->complex`; `P:D->num->complex->complex`;
                   `R:complex->complex`; `complex_derivative
                     (R:complex->complex) u`;
                   `u:complex`; `i:num`] an202_gder) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC
      THENL
     [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `ball(c0:complex,r1)` THEN ASM_REWRITE_TAC[OPEN_BALL] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `W:D` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (rho:D->real) W /\
                  (RR:D->complex->complex) W holomorphic_on ball(c W,rho W) /\
                  (P:D->num->complex->complex) W i holomorphic_on ball(c W,rho
                    W)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `sphere((c:D->complex) W,rho W / &2) SUBSET ball(c W,rho W)`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; IN_SPHERE; IN_BALL] THEN GEN_TAC THEN
       ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
      EXISTS_TAC `ball((c:D->complex) W,(rho:D->real) W)` THEN
      ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_BALL];
      MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
      EXISTS_TAC `ball((c:D->complex) W,(rho:D->real) W)` THEN
      ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_BALL];
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `eps <= norm((RR:D->complex->complex) W w) /\
                    norm((R:complex->complex) u) < eps` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_REAL_ARITH_TAC]) in
  let an204_latsub = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv n b (x:num->complex)
     (y:num->complex).
       RESTRICTION {i | i < n} x IN
       curve_period_lattice l h (tp,src,cmap,cinv) n b /\
       RESTRICTION {i | i < n} y IN
       curve_period_lattice l h (tp,src,cmap,cinv) n b
       ==> RESTRICTION {i | i < n} (\i. x i - y i) IN
           curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    REPEAT GEN_TAC THEN REWRITE_TAC[curve_period_lattice] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP GROUP_MUL
      (CONJ (CONJUNCT1 th) (MATCH_MP GROUP_INV (CONJUNCT2 th))))) THEN
    REWRITE_TAC[el 2 (CONJUNCTS SUBGROUP_GENERATED);
                el 3 (CONJUNCTS SUBGROUP_GENERATED); PRODUCT_GROUP;
                RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN BETA_TAC THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    SIMP_TAC[RESTRICTION; IN_ELIM_THM; VECTOR_SUB]) in
  let an205_latdiff = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv n b
      (AJ1:num->complex) (AJ2:num->complex) (G1:num->complex)
      (G2:num->complex) (K:num->complex).
       RESTRICTION {i | i < n} (\i. AJ1 i - G1 i - K i) IN
       curve_period_lattice l h (tp,src,cmap,cinv) n b /\
       RESTRICTION {i | i < n} (\i. AJ2 i - G2 i - K i) IN
       curve_period_lattice l h (tp,src,cmap,cinv) n b
       ==> RESTRICTION {i | i < n} (\i. AJ1 i - AJ2 i - (G1 i - G2 i)) IN
           curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP an204_latsub) THEN
    MATCH_MP_TAC(MESON[] `(a:A) = b ==> a IN s ==> b IN s`) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN BETA_TAC THEN
    CONV_TAC COMPLEX_RING) in
  let an206_cardabs = prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
      (b:num->(B->B)->bool) p (om:num->(B->B)->bool)
      (Gt:complex->num->complex) (Gd:complex->num->complex)
      (AJ:complex->num->complex) (AJ0:num->complex) (r0:real).
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       curve_over (complex_ring,l) h /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
       curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
       curve_place (complex_ring,l) h p /\
       (!i. i < n
            ==> om i IN
                {z | z IN group_carrier(FST(kahler_module (complex_ring,l) h))
                  /\
                     !v. curve_place (complex_ring,l) h v
                         ==> ?f. f IN v /\
                                 z = SND(kahler_module (complex_ring,l) h) f
                                      (kahler_d (complex_ring,l) h
                                        (curve_uniformizer l v))}) /\
       &0 < r0 /\ ball(cmap p p,r0) SUBSET IMAGE (cmap p) (src p) /\
       (!u i. u IN ball(cmap p p,r0) /\ i < n
              ==> ((\z. Gt z i) has_complex_derivative Gd u i) (at u)) /\
       (!u i. u IN ball(cmap p p,r0) /\ ~(u = cmap p p) /\ i < n
              ==> Gd u i =
                  curve_read_differential l h (tp,src,cmap,cinv) p (om i) u) /\
       (!u. u IN ball(cmap p p,r0)
            ==> RESTRICTION {i | i < n} (\i. AJ u i - Gt u i) IN
                curve_period_lattice l h (tp,src,cmap,cinv) n b) /\
       RESTRICTION {i | i < n} (\i. AJ0 i - Gt (cmap p p) i) IN
       curve_period_lattice l h (tp,src,cmap,cinv) n b
       ==> ?r. &0 < r /\ ball(cmap p p,r) SUBSET IMAGE (cmap p) (src p) /\
               ?Psi. (!i u. i < n /\ u IN ball(cmap p p,r)
                            ==> (Psi i has_complex_derivative
                                 curve_read_differential l h
                                  (tp,src,cmap,cinv) p (om i) u) (at u)) /\
                     !u. u IN ball(cmap p p,r)
                         ==> RESTRICTION {i | i < n}
                              (\i. AJ u i - AJ0 i -
                                   (Psi i u - Psi i (cmap p p))) IN
                             curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    REPEAT STRIP_TAC THEN EXISTS_TAC `r0:real` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `\i:num z:complex. (Gt:complex->num->complex) z i` THEN
    BETA_TAC THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `u:complex`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`;
        `tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
        `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`;
        `(om:num->(B->B)->bool) i`;
        `\z:complex. (Gt:complex->num->complex) z i`; `r0:real`]
        an205_gtall) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
         [SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_BALL] THEN ASM_MESON_TAC[];
          X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
          SUBGOAL_THEN
           `curve_read_differential l h (tp,src,cmap,cinv) p
             ((om:num->(B->B)->bool) i) z =
            (Gd:complex->num->complex) z i`
          SUBST1_TAC THENL [ASM_MESON_TAC[]; ASM_SIMP_TAC[]]];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC an205_latdiff THEN EXISTS_TAC `\i:num. Cx(&0)` THEN
      BETA_TAC THEN ASM_SIMP_TAC[COMPLEX_SUB_RZERO]]) in
  prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (l':C ring)
     (phi:B->C) (psi:B->C) (n:num) (b:num->(B->B)->bool) p0 p.
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          curve_over (complex_ring,l) h /\
          curve_complex_charts l h (tp,src,cmap,cinv) /\
          complex_manifold (tp,src,cmap,cinv) /\
          compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
          curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
          field_extension (complex_ring,l') (phi o h) /\
          curve_over (complex_ring,l') (phi o h) /\
          algebraic_extension (l,l') phi /\ algebraic_extension (l,l') psi /\
          (!c. c IN ring_carrier complex_ring ==> psi(h c) = phi(h c)) /\
          finite_extension (l,l') psi /\
          (!i. i < n
               ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h))
                 /\
                   !w. curve_place (complex_ring,l) h w
                       ==> ?f. f IN w /\
                               b i = SND(kahler_module (complex_ring,l) h) f
                                      (kahler_d (complex_ring,l) h
                                        (curve_uniformizer l w))) /\
          curve_place (complex_ring,l) h p0 /\ curve_place (complex_ring,l) h p
          ==> ?r. &0 < r /\ ball(cmap p p,r) SUBSET IMAGE (cmap p) (src p) /\
                  ?Psi. (!i u. i < n /\ u IN ball(cmap p p,r)
                               ==> (Psi i has_complex_derivative
                                    curve_read_differential l h
                                     (tp,src,cmap,cinv) p
                                     (curve_differential_trace
                                       (complex_ring,l,l') h phi
                                       (kahler_lift (complex_ring,l) h
                                         (FST(kahler_module (complex_ring,l')
                                               (phi o h)),
                                          \a y. SND(kahler_module
                                                  (complex_ring,l') (phi o h))
                                                 (psi a) y)
                                         (\f. kahler_d (complex_ring,l')
                                               (phi o h) (psi f))
                                         (b i))) u) (at u)) /\
                        !u. u IN ball(cmap p p,r)
                            ==> RESTRICTION {i | i < n}
                                 (\i. curve_abel_jacobi_div l h
                                       (tp,src,cmap,cinv) n b p0
                                       (curve_divisor_pushforward (l,l') psi
                                         (curve_divisor_pullback
                                           (complex_ring,l,l') h phi
                                           (frag_of (cinv p u)))) i -
                                      curve_abel_jacobi_div l h
                                       (tp,src,cmap,cinv) n b p0
                                       (curve_divisor_pushforward (l,l') psi
                                         (curve_divisor_pullback
                                           (complex_ring,l,l') h phi
                                           (frag_of p))) i -
                                      (Psi i u - Psi i (cmap p p))) IN
                                curve_period_lattice l h (tp,src,cmap,cinv) n
                                  b`,
    MAP_EVERY X_GEN_TAC
     [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`; `f:B->C`; `g:B->C`;
      `n:num`; `b:num->(B->B)->bool`; `p0:B->bool`; `p:B->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `l':C ring`; `f:B->C`;
                   `g:B->C`] an209_fld) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
                   `src:(B->bool)->(B->bool)->bool`;
                   `cmap:(B->bool)->(B->bool)->complex`;
                   `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`; `f:B->C`;
                   `g:B->C`; `n:num`; `b:num->(B->B)->bool`; `p0:B->bool`;
                   `p:B->bool`] an207_data) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
       `cmap':(C->bool)->(C->bool)->complex`;
       `cinv':(C->bool)->complex->(C->bool)`; `r1:real`; `Z:(C->bool)->bool`;
      `og:(C->bool)->(C->bool)->bool`; `gg:num->C`;
      `nbd0:(C->bool)->(C->bool)->bool`; `rho:(C->bool)->real`;
      `Ps:(C->bool)->num->complex->complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(Z:(C->bool)->bool = {})` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `l':C ring`; `f:B->C`;
                     `g:B->C`; `p:B->bool`] an212_znon) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_TAC `w:C->bool`) THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `w:C->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `~(Z:(C->bool)->bool = {})`)) THEN
    DISCH_THEN(LABEL_TAC "gg") THEN
    SUBGOAL_THEN `!i. i < n ==> curve_differential_trace (complex_ring,l,l')
      (h:complex->B) (f:B->C)
          (kahler_lift (complex_ring,l) h
            (FST(kahler_module (complex_ring,l') (f o h)),
             \a y. SND(kahler_module (complex_ring,l') (f o h)) ((g:B->C) a) y)
            (\q. kahler_d (complex_ring,l') (f o h) (g q))
              ((b:num->(B->B)->bool)
              i)) IN
        {z | z IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
               !v. curve_place (complex_ring,l) h v
                   ==> ?f. f IN v /\
                           z = SND(kahler_module (complex_ring,l) h) f
                                (kahler_d (complex_ring,l) h (curve_uniformizer
                                  l
                                  v))}`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC CURVE_CORRESPONDENCE_DIFF_REGULAR THEN
      ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                      RING_CHAR_COMPLEX_RING; IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THEN
      TRY(EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`Z:(C->bool)->bool`; `\W:C->bool. (cmap':(C->bool)->(C->bool)->complex) W
       W`;
      `rho:(C->bool)->real`; `\(W:C->bool) (z:complex). curve_eval
        (complex_ring,l') ((f:B->C) o (h:complex->B))
         ((cinv':(C->bool)->complex->(C->bool)) W z) (f (curve_uniformizer l
           (p:B->bool)))`] an209_eps)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `W:C->bool` THEN DISCH_TAC THEN RULE_ASSUM_TAC(fun th -> try MP
        (ISPEC `W:C->bool` th)
                                     (ASSUME `(W:C->bool) IN Z`)
                             with Failure _ -> th) THEN
      ASM_MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `eps:real` STRIP_ASSUME_TAC)] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
       `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
       `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`; `f:B->C`;
       `tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
       `cmap':(C->bool)->(C->bool)->complex`;
       `cinv':(C->bool)->complex->(C->bool)`; `p:B->bool`; `r1:real`;
         `eps:real`;
      `\z. curve_eval (complex_ring,l) (h:complex->B)
            ((cinv:(B->bool)->complex->(B->bool)) p z) (curve_uniformizer l
              (p:B->bool))`; `Z:(C->bool)->bool`; `rho:(C->bool)->real`]
              an208_cov)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `!W. W IN (Z:(C->bool)->bool)
        ==> !i. i < n ==> (\v. (Ps:(C->bool)->num->complex->complex) W i v -
            (Ps W i ((cmap':(C->bool)->(C->bool)->complex) W W) -
            curve_abel_jacobi_vec (l:B ring) h (tp,src,cmap,cinv) n b p0
            {y | y IN ring_carrier l /\ (g:B->C) y IN W} i)) holomorphic_on
            ball(cmap' W W,(rho:(C->bool)->real) W)`
    ASSUME_TAC THENL
     [X_GEN_TAC `W:C->bool` THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN
      DISCH_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`Z:(C->bool)->bool`; `\W:C->bool. (cmap':(C->bool)->(C->bool)->complex) W
       W`;
      `rho:(C->bool)->real`; `\(W:C->bool) (z:complex). curve_eval
        (complex_ring,l') ((f:B->C) o (h:complex->B))
         ((cinv':(C->bool)->complex->(C->bool)) W z) (f (curve_uniformizer l
           (p:B->bool)))`; `\(W:C->bool) (i:num) (v:complex).
         (Ps:(C->bool)->num->complex->complex) W i v -
         (Ps W i ((cmap':(C->bool)->(C->bool)->complex) W W) -
          curve_abel_jacobi_vec (l:B ring) h (tp,src,cmap,cinv) n b p0
            {y | y IN ring_carrier l /\ (g:B->C) y IN W} i)`; `\z. curve_eval
              (complex_ring,l) (h:complex->B)
            ((cinv:(B->bool)->complex->(B->bool)) p z) (curve_uniformizer l
              (p:B->bool))`;
      `(cmap:(B->bool)->(B->bool)->complex) p p`; `r0:real`; `r1:real`;
      `eps:real`; `n:num`] an209_gd)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(MATCH_MP_TAC ANALYTIC_IMP_HOLOMORPHIC THEN FIRST_ASSUM ACCEPT_TAC)
        THEN
      X_GEN_TAC `W:C->bool` THEN DISCH_TAC THEN RULE_ASSUM_TAC(fun th -> try MP
        (ISPEC `W:C->bool` th)
                                     (ASSUME `(W:C->bool) IN Z`)
                             with Failure _ -> th) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `\i.
        curve_differential_trace (complex_ring,l,l') (h:complex->B) (f:B->C)
          (kahler_lift (complex_ring,l) h
            (FST(kahler_module (complex_ring,l') (f o h)),
             \a y. SND(kahler_module (complex_ring,l') (f o h)) ((g:B->C) a) y)
            (\q. kahler_d (complex_ring,l') (f o h) (g q))
              ((b:num->(B->B)->bool)
              i))`; `\(z:complex) (i:num). vsum (Z:(C->bool)->bool)
        (\W. path_integral (circlepath((cmap':(C->bool)->(C->bool)->complex) W
          W,
                                      (rho:(C->bool)->real) W / &2))
          (\w. (((Ps:(C->bool)->num->complex->complex) W i w -
                 (Ps W i (cmap' W W) -
                 curve_abel_jacobi_vec (l:B ring) h (tp,src,cmap,cinv) n b p0
            {y | y IN ring_carrier l /\ (g:B->C) y IN W} i)) *
                complex_derivative (\z. curve_eval (complex_ring,l') ((f:B->C) o
                  (h:complex->B))
              ((cinv':(C->bool)->complex->(C->bool)) W z) (f (curve_uniformizer
                l
                (p:B->bool)))) w) /
               (curve_eval (complex_ring,l') ((f:B->C) o (h:complex->B))
              ((cinv':(C->bool)->complex->(C->bool)) W w) (f (curve_uniformizer
                l
                (p:B->bool))) -
               curve_eval (complex_ring,l) h
                 ((cinv:(B->bool)->complex->(B->bool)) p z)
              (curve_uniformizer l p))) /
         (Cx(&2) * Cx(pi) * ii))`; `\(u:complex) (i:num). vsum
           (Z:(C->bool)->bool)
        (\W. (path_integral (circlepath((cmap':(C->bool)->(C->bool)->complex) W
          W,
                                       (rho:(C->bool)->real) W / &2))
           (\w. complex_derivative (\v. (Ps:(C->bool)->num->complex->complex) W
             i
             v -
            (Ps W i ((cmap':(C->bool)->(C->bool)->complex) W W) -
            curve_abel_jacobi_vec (l:B ring) h (tp,src,cmap,cinv) n b p0
            {y | y IN ring_carrier l /\ (g:B->C) y IN W} i)) w /
                (curve_eval (complex_ring,l') ((f:B->C) o (h:complex->B))
              ((cinv':(C->bool)->complex->(C->bool)) W w) (f (curve_uniformizer
                l
                (p:B->bool))) -
                curve_eval (complex_ring,l) h
                  ((cinv:(B->bool)->complex->(B->bool)) p u)
              (curve_uniformizer l p))) *
           complex_derivative (\z. curve_eval (complex_ring,l) h
             ((cinv:(B->bool)->complex->(B->bool)) p z)
              (curve_uniformizer l p)) u) /
          (Cx(&2) * Cx(pi) * ii))`;
      `\(i:num) (z:complex). curve_eval (complex_ring,l) (h:complex->B)
         ((cinv:(B->bool)->complex->(B->bool)) p z)
         (algebra_trace (l,l') (f:B->C) ((gg:num->C) i))`; `\z. curve_eval
           (complex_ring,l) (h:complex->B)
            ((cinv:(B->bool)->complex->(B->bool)) p z) (curve_uniformizer l
              (p:B->bool))`; `r0:real`; `n:num`] an211_bder)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MAP_EVERY X_GEN_TAC [`u:complex`; `i:num`] THEN STRIP_TAC THEN
        USE_THEN "gg" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `i:num` th)
                                                     (ASSUME `(i:num) < n`)))
                                                       THEN
        SUBGOAL_THEN `(u:complex) IN ball((cmap:(B->bool)->(B->bool)->complex) p
          p,r1)` ASSUME_TAC THENL
         [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
        SUBGOAL_THEN `!W. W IN (Z:(C->bool)->bool)
        ==> (\v. (Ps:(C->bool)->num->complex->complex) W i v -
            (Ps W i ((cmap':(C->bool)->(C->bool)->complex) W W) -
            curve_abel_jacobi_vec (l:B ring) h (tp,src,cmap,cinv) n b p0
            {y | y IN ring_carrier l /\ (g:B->C) y IN W} i)) holomorphic_on
            ball(cmap' W W,(rho:(C->bool)->real) W)`
        ASSUME_TAC THENL
         [X_GEN_TAC `W:C->bool` THEN DISCH_TAC THEN
          MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
          REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN ASM_MESON_TAC[];
          ALL_TAC] THEN
        MP_TAC(BETA_RULE(ISPECL
         [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
           `src:(B->bool)->(B->bool)->bool`;
           `cmap:(B->bool)->(B->bool)->complex`;
           `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `r1:real`; `l':C
           ring`; `f:B->C`; `tp':(C->bool)topology`;
           `src':(C->bool)->(C->bool)->bool`;
           `cmap':(C->bool)->(C->bool)->complex`;
           `cinv':(C->bool)->complex->(C->bool)`;
          `Z:(C->bool)->bool`; `rho:(C->bool)->real`;
          `og:(C->bool)->(C->bool)->bool`; `nbd0:(C->bool)->(C->bool)->bool`;
          `\W:C->bool. {a | a IN ball((cmap':(C->bool)->(C->bool)->complex) W W,
                                (rho:(C->bool)->real) W / &2) /\
                    curve_eval (complex_ring,l') ((f:B->C) o (h:complex->B))
                     ((cinv':(C->bool)->complex->(C->bool)) W a)
                     (f (curve_uniformizer l (p:B->bool))) =
                    curve_eval (complex_ring,l) h
                      ((cinv:(B->bool)->complex->(B->bool)) p u)
                     (curve_uniformizer l p)}`; `(gg:num->C) i`; `u:complex`;
                       `\(W:C->bool) (i:num) (v:complex).
         (Ps:(C->bool)->num->complex->complex) W i v -
         (Ps W i ((cmap':(C->bool)->(C->bool)->complex) W W) -
          curve_abel_jacobi_vec (l:B ring) h (tp,src,cmap,cinv) n b p0
            {y | y IN ring_carrier l /\ (g:B->C) y IN W} i)`;
          `Ps:(C->bool)->num->complex->complex`; `\W:C->bool.
            (Ps:(C->bool)->num->complex->complex) W i
          ((cmap':(C->bool)->(C->bool)->complex) W W) -
          curve_abel_jacobi_vec (l:B ring) h (tp,src,cmap,cinv) n b p0
            {y | y IN ring_carrier l /\ (g:B->C) y IN W} i`; `i:num`;
              `eps:real`]
         an211_gtx)) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
          TRY(REWRITE_TAC[] THEN NO_TAC) THENL
           [X_GEN_TAC `W:C->bool` THEN DISCH_TAC THEN RULE_ASSUM_TAC(fun th ->
             try MP (ISPEC `W:C->bool` th)
                                     (ASSUME `(W:C->bool) IN Z`)
                             with Failure _ -> th) THEN
            REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN
            TRY(UNDISCH_TAC `(W:C->bool) IN Z` THEN ASM_REWRITE_TAC[] THEN
                SIMP_TAC[] THEN NO_TAC) THEN
            REPEAT STRIP_TAC THEN ASM_MESON_TAC[];
            X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
            FIRST_ASSUM(fun th -> MATCH_MP_TAC(SPEC `u:complex` th)) THEN
            ASM_REWRITE_TAC[];
            FIRST_ASSUM(fun th -> MATCH_MP_TAC(SPEC `u:complex` th) THEN
              ASM_REWRITE_TAC[] THEN NO_TAC);
            X_GEN_TAC `W:C->bool` THEN DISCH_TAC THEN RULE_ASSUM_TAC(fun th ->
              try MP (ISPEC `W:C->bool` th)
                                     (ASSUME `(W:C->bool) IN Z`)
                             with Failure _ -> th) THEN
            REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
            ASM_MESON_TAC[]];
          DISCH_THEN ACCEPT_TAC];
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "gg" (fun th -> let th' = MP (SPEC `i:num` th) (ASSUME `(i:num)
          < n`) in
                                 ASSUME_TAC(CONJUNCT1 th') THEN
                                 REWRITE_TAC[CONJUNCT2 th']) THEN
        MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`;
          `tp:(B->bool)topology`;
                       `src:(B->bool)->(B->bool)->bool`;
                       `cmap:(B->bool)->(B->bool)->complex`;
                       `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`;
                       `f:B->C`; `(gg:num->C) i`; `p:B->bool`] an204_trread)
                         THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
      DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `(p:B->bool) IN topspace tp` ASSUME_TAC THENL
     [UNDISCH_TAC `curve_complex_charts l (h:complex->B) (tp,src,cmap,cinv)`
       THEN
      ASM_SIMP_TAC[curve_complex_charts; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `(p:B->bool) IN src p` ASSUME_TAC THENL
     [UNDISCH_TAC `curve_complex_charts l (h:complex->B) (tp,src,cmap,cinv)`
       THEN
      REWRITE_TAC[curve_complex_charts; complex_charted_space] THEN
        ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(cinv:(B->bool)->complex->(B->bool)) p (cmap p p) = p`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
       `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
       `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `p:B->bool`]
       an210_cinv) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
      `p:B->bool`; `\i. curve_differential_trace (complex_ring,l,l')
        (h:complex->B) (f:B->C)
          (kahler_lift (complex_ring,l) h
            (FST(kahler_module (complex_ring,l') (f o h)),
             \a y. SND(kahler_module (complex_ring,l') (f o h)) ((g:B->C) a) y)
            (\q. kahler_d (complex_ring,l') (f o h) (g q))
              ((b:num->(B->B)->bool)
              i))`; `\(z:complex) (i:num). vsum (Z:(C->bool)->bool)
        (\W. path_integral (circlepath((cmap':(C->bool)->(C->bool)->complex) W
          W,
                                      (rho:(C->bool)->real) W / &2))
          (\w. (((Ps:(C->bool)->num->complex->complex) W i w -
                 (Ps W i (cmap' W W) -
                 curve_abel_jacobi_vec (l:B ring) h (tp,src,cmap,cinv) n b p0
            {y | y IN ring_carrier l /\ (g:B->C) y IN W} i)) *
                complex_derivative (\z. curve_eval (complex_ring,l') ((f:B->C) o
                  (h:complex->B))
              ((cinv':(C->bool)->complex->(C->bool)) W z) (f (curve_uniformizer
                l
                (p:B->bool)))) w) /
               (curve_eval (complex_ring,l') ((f:B->C) o (h:complex->B))
              ((cinv':(C->bool)->complex->(C->bool)) W w) (f (curve_uniformizer
                l
                (p:B->bool))) -
               curve_eval (complex_ring,l) h
                 ((cinv:(B->bool)->complex->(B->bool)) p z)
              (curve_uniformizer l p))) /
         (Cx(&2) * Cx(pi) * ii))`; `\(u:complex) (i:num).
           curve_read_differential
           (l:B ring) h (tp,src,cmap,cinv) p
         (curve_differential_trace (complex_ring,l,l') (h:complex->B) (f:B->C)
          (kahler_lift (complex_ring,l) h
            (FST(kahler_module (complex_ring,l') (f o h)),
             \a y. SND(kahler_module (complex_ring,l') (f o h)) ((g:B->C) a) y)
            (\q. kahler_d (complex_ring,l') (f o h) (g q))
              ((b:num->(B->B)->bool)
              i))) u`; `\(u:complex) (i:num). curve_abel_jacobi_div (l:B ring) h
              (tp,src,cmap,cinv) n b p0
          (curve_divisor_pushforward (l,l') (g:B->C)
            (curve_divisor_pullback (complex_ring,l,l') h (f:B->C) (frag_of
              ((cinv:(B->bool)->complex->(B->bool)) p u)))) i`; `\i:num.
              curve_abel_jacobi_div (l:B ring) h (tp,src,cmap,cinv) n b p0
          (curve_divisor_pushforward (l,l') (g:B->C)
            (curve_divisor_pullback (complex_ring,l,l') h (f:B->C) (frag_of
              (p:B->bool)))) i`; `r:real`]
     an206_cardabs)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY(REWRITE_TAC[] THEN NO_TAC) THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) p p,r1)` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) p p,r0)` THEN
        ASM_SIMP_TAC[SUBSET_BALL];
        X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(u:complex) IN ball((cmap:(B->bool)->(B->bool)->complex) p
          p,r0)` ASSUME_TAC THENL
         [ASM_MESON_TAC[SUBSET; SUBSET_BALL]; ALL_TAC] THEN
        SUBGOAL_THEN `(u:complex) IN ball((cmap:(B->bool)->(B->bool)->complex) p
          p,r1)` ASSUME_TAC THENL
         [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
        MP_TAC(BETA_RULE(ISPECL
         [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
           `src:(B->bool)->(B->bool)->bool`;
           `cmap:(B->bool)->(B->bool)->complex`;
           `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `r1:real`; `l':C
           ring`; `f:B->C`; `g:B->C`;
          `tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
            `cmap':(C->bool)->(C->bool)->complex`;
            `cinv':(C->bool)->complex->(C->bool)`; `Z:(C->bool)->bool`;
            `rho:(C->bool)->real`;
          `og:(C->bool)->(C->bool)->bool`; `nbd0:(C->bool)->(C->bool)->bool`;
          `\W:C->bool. {a | a IN ball((cmap':(C->bool)->(C->bool)->complex) W W,
                                (rho:(C->bool)->real) W / &2) /\
                    curve_eval (complex_ring,l') ((f:B->C) o (h:complex->B))
                     ((cinv':(C->bool)->complex->(C->bool)) W a)
                     (f (curve_uniformizer l (p:B->bool))) =
                    curve_eval (complex_ring,l) h
                      ((cinv:(B->bool)->complex->(B->bool)) p u)
                     (curve_uniformizer l p)}`; `u:complex`; `n:num`;
                       `b:num->(B->B)->bool`; `p0:B->bool`;
          `Ps:(C->bool)->num->complex->complex`] an212_blat)) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
          TRY(REWRITE_TAC[] THEN NO_TAC) THENL
           [X_GEN_TAC `W:C->bool` THEN DISCH_TAC THEN RULE_ASSUM_TAC(fun th ->
             try MP (ISPEC `W:C->bool` th)
                                     (ASSUME `(W:C->bool) IN Z`)
                             with Failure _ -> th) THEN
            REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN
            TRY(UNDISCH_TAC `(W:C->bool) IN Z` THEN ASM_REWRITE_TAC[] THEN
                SIMP_TAC[] THEN NO_TAC) THEN
            REPEAT STRIP_TAC THEN ASM_MESON_TAC[];
            X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
            FIRST_ASSUM(fun th -> MATCH_MP_TAC(SPEC `u:complex` th)) THEN
            ASM_REWRITE_TAC[]];
          DISCH_THEN ACCEPT_TAC];
        MP_TAC(BETA_RULE(ISPECL
         [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
           `src:(B->bool)->(B->bool)->bool`;
           `cmap:(B->bool)->(B->bool)->complex`;
           `cinv:(B->bool)->complex->(B->bool)`; `p:B->bool`; `r1:real`; `l':C
           ring`; `f:B->C`; `g:B->C`;
          `tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
            `cmap':(C->bool)->(C->bool)->complex`;
            `cinv':(C->bool)->complex->(C->bool)`; `Z:(C->bool)->bool`;
            `rho:(C->bool)->real`;
          `og:(C->bool)->(C->bool)->bool`; `nbd0:(C->bool)->(C->bool)->bool`;
          `\W:C->bool. {a | a IN ball((cmap':(C->bool)->(C->bool)->complex) W W,
                                (rho:(C->bool)->real) W / &2) /\
                    curve_eval (complex_ring,l') ((f:B->C) o (h:complex->B))
                     ((cinv':(C->bool)->complex->(C->bool)) W a)
                     (f (curve_uniformizer l (p:B->bool))) =
                    curve_eval (complex_ring,l) h
                      ((cinv:(B->bool)->complex->(B->bool)) p (cmap p p))
                     (curve_uniformizer l p)}`;
                       `(cmap:(B->bool)->(B->bool)->complex) p p`; `n:num`;
          `b:num->(B->B)->bool`; `p0:B->bool`;
          `Ps:(C->bool)->num->complex->complex`] an212_blat)) THEN
        ANTS_TAC THENL
         [SUBGOAL_THEN `(cmap:(B->bool)->(B->bool)->complex) p p IN ball(cmap p
           p,r0)`
          ASSUME_TAC THENL [ASM_REWRITE_TAC[CENTRE_IN_BALL]; ALL_TAC] THEN
          SUBGOAL_THEN `(cmap:(B->bool)->(B->bool)->complex) p p IN ball(cmap p
            p,r1)`
          ASSUME_TAC THENL [ASM_REWRITE_TAC[CENTRE_IN_BALL]; ALL_TAC] THEN
          REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
          TRY(REWRITE_TAC[] THEN NO_TAC) THENL
           [X_GEN_TAC `W:C->bool` THEN DISCH_TAC THEN RULE_ASSUM_TAC(fun th ->
             try MP (ISPEC `W:C->bool` th)
                                     (ASSUME `(W:C->bool) IN Z`)
                             with Failure _ -> th) THEN
            REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[] THEN
            TRY(UNDISCH_TAC `(W:C->bool) IN Z` THEN ASM_REWRITE_TAC[] THEN
                SIMP_TAC[] THEN NO_TAC) THEN
            REPEAT STRIP_TAC THEN ASM_MESON_TAC[];
            X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
            FIRST_ASSUM(fun th -> MATCH_MP_TAC(SPEC
              `(cmap:(B->bool)->(B->bool)->complex) p p` th)) THEN
            ASM_REWRITE_TAC[]];
          ASM_REWRITE_TAC[]]];
      DISCH_THEN ACCEPT_TAC]);;

let CURVE_ABEL_JACOBI_DIV_CORRESPONDENCE_MATRIX =
  let an204_latsub = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv n b (x:num->complex)
     (y:num->complex).
       RESTRICTION {i | i < n} x IN
       curve_period_lattice l h (tp,src,cmap,cinv) n b /\
       RESTRICTION {i | i < n} y IN
       curve_period_lattice l h (tp,src,cmap,cinv) n b
       ==> RESTRICTION {i | i < n} (\i. x i - y i) IN
           curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    REPEAT GEN_TAC THEN REWRITE_TAC[curve_period_lattice] THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP GROUP_MUL
      (CONJ (CONJUNCT1 th) (MATCH_MP GROUP_INV (CONJUNCT2 th))))) THEN
    REWRITE_TAC[el 2 (CONJUNCTS SUBGROUP_GENERATED);
                el 3 (CONJUNCTS SUBGROUP_GENERATED); PRODUCT_GROUP;
                RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN BETA_TAC THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    SIMP_TAC[RESTRICTION; IN_ELIM_THM; VECTOR_SUB]) in
  let an214_lat0 = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv n b.
       RESTRICTION {i | i < n} (\i. Cx(&0)) IN
       curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    REPEAT GEN_TAC THEN REWRITE_TAC[curve_period_lattice] THEN
    MATCH_MP_TAC(MESON[GROUP_ID] `!G x:A. group_id G = x ==> x IN group_carrier
      G`) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED); PRODUCT_GROUP;
                RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES]) in
  let an214_conn = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv n b (top:A topology)
      (E:A->num->complex) a.
       connected_space top /\ a IN topspace top /\
       (!x. x IN topspace top
            ==> ?u. open_in top u /\ x IN u /\
                    !y. y IN u
                        ==> RESTRICTION {i | i < n} (\i. E y i - E x i) IN
                            curve_period_lattice l h (tp,src,cmap,cinv) n b)
       ==> !x. x IN topspace top
               ==> RESTRICTION {i | i < n} (\i. E x i - E a i) IN
                   curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "loc"))) THEN
    ABBREV_TAC `LL = curve_period_lattice (l:B ring) h (tp,src,cmap,cinv) n b`
      THEN
    SUBGOAL_THEN
     `!x y z:A. RESTRICTION {i | i < n} (\i. E x i - E y i) IN LL /\
                RESTRICTION {i | i < n} (\i. E z i - E y i) IN LL
                ==> RESTRICTION {i | i < n}
                     (\i. (E:A->num->complex) x i - E z i) IN LL`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `n:num`;
        `b:num->(B->B)->bool`; `\i. (E:A->num->complex) x i - E y i`;
        `\i. (E:A->num->complex) z i - E y i`] an204_latsub) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. RESTRICTION {i | i < n} (\i. (E:A->num->complex) x i - E x i) IN LL`
    ASSUME_TAC THENL
     [EXPAND_TAC "LL" THEN REWRITE_TAC[COMPLEX_SUB_REFL; an214_lat0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:A. RESTRICTION {i | i < n} (\i. E x i - E y i) IN LL
              ==> RESTRICTION {i | i < n}
                   (\i. (E:A->num->complex) y i - E x i) IN LL`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN topspace top /\
           RESTRICTION {i | i < n} (\i. (E:A->num->complex) x i - E a i) IN LL}
             =
      topspace top`
    MP_TAC THENL
     [ALL_TAC; REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(GEN_REWRITE_RULE I
     [CONNECTED_SPACE_CLOPEN_IN] th) THEN ASSUME_TAC th) THEN
    DISCH_THEN(MP_TAC o SPEC
     `{x | x IN topspace top /\
           RESTRICTION {i | i < n} (\i. (E:A->num->complex) x i - E a i) IN
             LL}`) THEN
    MATCH_MP_TAC(TAUT `p /\ ~q ==> (p ==> q \/ r) ==> r`) THEN
    REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      USE_THEN "loc" (fun th -> MP_TAC(MP (SPEC `x:A` th)
        (ASSUME `(x:A) IN topspace top`))) THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `u:A->bool` THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      CONJ_TAC THENL [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[closed_in] THEN CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN REWRITE_TAC[IN_DIFF; IN_ELIM_THM]
        THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      USE_THEN "loc" (fun th -> MP_TAC(MP (SPEC `x:A` th)
        (ASSUME `(x:A) IN topspace top`))) THEN
      DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `u:A->bool` THEN ASM_REWRITE_TAC[SUBSET; IN_DIFF; IN_ELIM_THM]
        THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      CONJ_TAC THENL [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]]) in
  let an210_cinv = prove
   (`!(l':C ring) (k:complex->C) (tp':(C->bool)topology)
      (src':(C->bool)->(C->bool)->bool) (cmap':(C->bool)->(C->bool)->complex)
      (cinv':(C->bool)->complex->(C->bool)) (W:C->bool) (x:C->bool).
       curve_complex_charts l' k (tp',src',cmap',cinv') /\
       curve_place (complex_ring,l') k W /\ x IN src' W
       ==> cinv' W (cmap' W x) = x`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`tp':(C->bool)topology`; `src':(C->bool)->(C->bool)->bool`;
                   `cmap':(C->bool)->(C->bool)->complex`;
                   `cinv':(C->bool)->complex->(C->bool)`; `W:C->bool`]
           COMPLEX_CHARTED_SPACE_CHART) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `curve_complex_charts (l':C ring) (k:complex->C)
                    (tp':(C->bool)topology,src':(C->bool)->(C->bool)->bool,
                     cmap':(C->bool)->(C->bool)->complex,
                     cinv':(C->bool)->complex->(C->bool))` THEN
      REWRITE_TAC[curve_complex_charts] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]]) in
  let an214_cst = prove
   (`!(Psi:complex->complex) prim (f':complex->complex) c r.
       &0 < r /\
       (!z. z IN ball(c,r) ==> (Psi has_complex_derivative f' z) (at z)) /\
       (!z. z IN ball(c,r) ==> (prim has_complex_derivative f' z) (at z))
       ==> !z. z IN ball(c,r) ==> Psi z - prim z = Psi c - prim c`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\z. (Psi:complex->complex) z - prim z`; `ball(c:complex,r)`]
      HAS_COMPLEX_DERIVATIVE_ZERO_CONSTANT) THEN
    REWRITE_TAC[CONVEX_BALL] THEN ANTS_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
      SUBST1_TAC(SYM(COMPLEX_RING `(f':complex->complex) z - f' z = Cx(&0)`))
        THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `k:complex` (ASSUME_TAC o REWRITE_RULE[])) THEN
      ASM_MESON_TAC[CENTRE_IN_BALL]]) in
  let an214_fmin = prove
   (`!(P:num->real->bool) n.
       (!j. j < n ==> ?d. &0 < d /\ P j d) /\
       (!j d d'. P j d /\ &0 < d' /\ d' <= d ==> P j d')
       ==> ?d. &0 < d /\ !j. j < n ==> P j d`,
    GEN_TAC THEN INDUCT_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `&1` THEN REWRITE_TAC[LT; REAL_LT_01];
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "mono")) THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL
       [ASM_MESON_TAC[ARITH_RULE `j < n ==> j < SUC n`]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
      USE_THEN "ex" (MP_TAC o SPEC `n:num`) THEN
      REWRITE_TAC[ARITH_RULE `n < SUC n`] THEN
      DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `min d1 d2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
      X_GEN_TAC `j:num` THEN REWRITE_TAC[LT] THEN STRIP_TAC THEN
      USE_THEN "mono" MATCH_MP_TAC THEN
      ASM_MESON_TAC[REAL_MIN_MIN; REAL_LT_MIN]]) in
  let an214_tloc = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv n b (om:num->(B->B)->bool)
      (AJT:(B->bool)->num->complex) (k:num->real->complex) gam t0.
       curve_complex_charts l h (tp,src,cmap,cinv) /\
       (!p. curve_place (complex_ring,l) h p
            ==> ?r. &0 < r /\ ball(cmap p p,r) SUBSET IMAGE (cmap p) (src p) /\
                    ?Psi. (!j u. j < n /\ u IN ball(cmap p p,r)
                                 ==> (Psi j has_complex_derivative
                                      curve_read_differential l h
                                       (tp,src,cmap,cinv) p (om j) u) (at u)) /\
                          !u. u IN ball(cmap p p,r)
                              ==> RESTRICTION {j | j < n}
                                   (\j. AJT (cinv p u) j - AJT p j -
                                        (Psi j u - Psi j (cmap p p))) IN
                                  curve_period_lattice l h (tp,src,cmap,cinv)
                                   n b) /\
       path_in tp gam /\
       (!j. j < n
            ==> curve_primitive_along l h (tp,src,cmap,cinv) (om j) gam (k j))
              /\
       t0 IN real_interval[&0,&1]
       ==> ?d. &0 < d /\
               !t. t IN real_interval[&0,&1] /\ abs(t - t0) < d
                   ==> RESTRICTION {j | j < n}
                        (\j. (AJT (gam t) j - k j t) - (AJT (gam t0) j - k j
                          t0)) IN
                       curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "loc") STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC `Q = (gam:real->B->bool) t0` THEN
    SUBGOAL_THEN `curve_place (complex_ring,l) (h:complex->B) Q` ASSUME_TAC
      THENL
     [EXPAND_TAC "Q" THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP PATH_IN_LOCALLY_IN_OPEN) THEN
      DISCH_THEN(MP_TAC o SPEC `t0:real`) THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [curve_complex_charts]) THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "loc" (fun th -> MP_TAC(MP (SPEC `Q:B->bool` th)
     (ASSUME `curve_place (complex_ring,l) (h:complex->B) Q`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `Psi:num->complex->complex` STRIP_ASSUME_TAC)))) THEN
    MP_TAC(ISPECL
     [`\j rho. ?prim. (!z. norm(z - (cmap:(B->bool)->(B->bool)->complex) Q Q) <
                          rho
                          ==> (prim has_complex_derivative
                               curve_read_differential l h (tp,src,cmap,cinv) Q
                                ((om:num->(B->B)->bool) j) z) (at z)) /\
                      (!t. t IN real_interval[&0,&1] /\ abs(t - t0) < rho
                           ==> (k:num->real->complex) j t =
                               prim(cmap Q ((gam:real->B->bool) t)))`;
      `n:num`] an214_fmin) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(j:num) < n`)) THEN
        REWRITE_TAC[curve_primitive_along] THEN
        DISCH_THEN(MP_TAC o SPEC `t0:real`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `prim:complex->complex` (X_CHOOSE_THEN `e:real`
          (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC))) THEN
        EXISTS_TAC `min e d` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
        EXISTS_TAC `prim:complex->complex` THEN ASM_SMT_TAC[REAL_LT_MIN];
        REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
          (X_CHOOSE_TAC `prim:complex->complex`) STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `prim:complex->complex` THEN ASM_SMT_TAC[REAL_LTE_TRANS]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `rho:real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV
      [RIGHT_IMP_EXISTS_THM]) THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `prim:num->complex->complex`) THEN
    SUBGOAL_THEN
     `!j z. j < n /\ z IN ball((cmap:(B->bool)->(B->bool)->complex) Q Q,min r
       rho)
            ==> (Psi:num->complex->complex) j z - prim j z =
                Psi j (cmap Q Q) - prim j (cmap Q Q)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`(Psi:num->complex->complex) j`; `(prim:num->complex->complex) j`;
        `curve_read_differential l h (tp,src,cmap,cinv) Q
          ((om:num->(B->B)->bool) j)`;
        `(cmap:(B->bool)->(B->bool)->complex) Q Q`; `min r rho`] an214_cst) THEN
      ASM_REWRITE_TAC[REAL_LT_MIN] THEN ANTS_TAC THENL
       [CONJ_TAC THEN X_GEN_TAC `w:complex` THEN
        REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN STRIP_TAC THEN
        (SUBGOAL_THEN `norm(w - (cmap:(B->bool)->(B->bool)->complex) Q Q) < rho`
         ASSUME_TAC THENL
          [ASM_SMT_TAC[dist; NORM_SUB]; ASM_SIMP_TAC[IN_BALL]]);
        DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `complex_charted_space
      ((tp:(B->bool)topology),(src:(B->bool)->(B->bool)->bool),
       (cmap:(B->bool)->(B->bool)->complex),
       (cinv:(B->bool)->complex->(B->bool)))` ASSUME_TAC THENL
     [ASM_SMT_TAC[curve_complex_charts]; ALL_TAC] THEN
    SUBGOAL_THEN `(Q:B->bool) IN topspace tp` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [curve_complex_charts]) THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(Q:B->bool) IN (src:(B->bool)->(B->bool)->bool) Q`
    ASSUME_TAC THENL [ASM_SMT_TAC[complex_charted_space]; ALL_TAC] THEN
    MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`;
      `Q:B->bool`; `ball((cmap:(B->bool)->(B->bool)->complex) Q Q,min r rho)`]
      COMPLEX_CHARTED_SPACE_OPEN_PREIMAGE) THEN
    ASM_REWRITE_TAC[OPEN_BALL] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`{y | y IN (src:(B->bool)->(B->bool)->bool) Q /\
            (cmap:(B->bool)->(B->bool)->complex) Q y IN ball(cmap Q Q,min r
              rho)}`;
      `t0:real`] o CONJUNCT2 o MATCH_MP PATH_IN_LOCALLY_IN_OPEN) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; CENTRE_IN_BALL; REAL_LT_MIN] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min d1 rho` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    X_GEN_TAC `t:real` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(cinv:(B->bool)->complex->(B->bool)) Q
       ((cmap:(B->bool)->(B->bool)->complex) Q ((gam:real->B->bool) t)) = gam t`
    ASSUME_TAC THENL
     [MATCH_MP_TAC an210_cinv THEN
      MAP_EVERY EXISTS_TAC [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `(cmap:(B->bool)->(B->bool)->complex) Q ((gam:real->B->bool) t)` o
     check (fun th -> can (find_term ((=) `AJT:(B->bool)->num->complex`))
       (concl th)
                      && is_forall (concl th))) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[IN_BALL; REAL_LT_MIN]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(k:num->real->complex) j t =
                  prim j ((cmap:(B->bool)->(B->bool)->complex) Q
                           ((gam:real->B->bool) t)) /\
                  k j t0 = prim j (cmap Q Q)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_SUB_REFL; REAL_ABS_0]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`j:num`; `(cmap:(B->bool)->(B->bool)->complex) Q ((gam:real->B->bool)
       t)`] o
     check (fun th -> can (find_term ((=) `Psi:num->complex->complex`))
                       (concl th) && is_forall (concl th) &&
                      not (can (find_term ((=) `curve_read_differential
                       (l:B ring) h (tp,src,cmap,cinv)`)) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING) in
  let an214_chain = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv n b (om:num->(B->B)->bool)
      (AJT:(B->bool)->num->complex) gam.
       curve_complex_charts l h (tp,src,cmap,cinv) /\
       (!p. curve_place (complex_ring,l) h p
            ==> ?r. &0 < r /\ ball(cmap p p,r) SUBSET IMAGE (cmap p) (src p) /\
                    ?Psi. (!j u. j < n /\ u IN ball(cmap p p,r)
                                 ==> (Psi j has_complex_derivative
                                      curve_read_differential l h
                                       (tp,src,cmap,cinv) p (om j) u) (at u)) /\
                          !u. u IN ball(cmap p p,r)
                              ==> RESTRICTION {j | j < n}
                                   (\j. AJT (cinv p u) j - AJT p j -
                                        (Psi j u - Psi j (cmap p p))) IN
                                  curve_period_lattice l h (tp,src,cmap,cinv)
                                   n b) /\
       path_in tp gam /\ gam(&1) = gam(&0) /\
       (!j. j < n
            ==> ?pr. curve_primitive_along l h (tp,src,cmap,cinv) (om j) gam pr)
       ==> RESTRICTION {j | j < n}
            (\j. curve_path_integral l h (tp,src,cmap,cinv) (om j) gam) IN
           curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `k = \j. @pr. curve_primitive_along l (h:complex->B)
      (tp,src,cmap,cinv) ((om:num->(B->B)->bool) j) (gam:real->B->bool) pr` THEN
    SUBGOAL_THEN
     `!j. j < n
          ==> curve_primitive_along l (h:complex->B) (tp,src,cmap,cinv)
               ((om:num->(B->B)->bool) j) (gam:real->B->bool)
               ((k:num->real->complex) j)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "k" THEN REWRITE_TAC[] THEN
      CONV_TAC SELECT_CONV THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j < n
          ==> curve_path_integral l (h:complex->B) (tp,src,cmap,cinv)
               ((om:num->(B->B)->bool) j) (gam:real->B->bool) =
              (k:num->real->complex) j (&1) - k j (&0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[curve_path_integral] THEN
      COND_CASES_TAC THENL [EXPAND_TAC "k" THEN REWRITE_TAC[]; ASM_SMT_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
      `subtopology euclideanreal (real_interval[&0,&1])`;
      `\t j. (AJT:(B->bool)->num->complex) ((gam:real->B->bool) t) j -
             (k:num->real->complex) j t`; `&0`] an214_conn) THEN
    REWRITE_TAC[TOPSPACE_EUCLIDEANREAL_SUBTOPOLOGY] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CONNECTED_SPACE_SUBTOPOLOGY THEN
        REWRITE_TAC[CONNECTED_IN_EUCLIDEANREAL_INTERVAL];
        REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC;
        X_GEN_TAC `t0:real` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
          `src:(B->bool)->(B->bool)->bool`;
            `cmap:(B->bool)->(B->bool)->complex`;
          `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
          `om:num->(B->B)->bool`; `AJT:(B->bool)->num->complex`;
          `k:num->real->complex`; `gam:real->B->bool`; `t0:real`]
          an214_tloc) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `real_interval[&0,&1] INTER real_interval(t0 - d,t0 + d)`
          THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC OPEN_IN_SUBTOPOLOGY_INTER_OPEN THEN
          REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_REAL_INTERVAL];
          REWRITE_TAC[IN_INTER] THEN ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
          X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
          ANTS_TAC THENL
           [RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN
             ASM_REAL_ARITH_TAC;
            REWRITE_TAC[]]]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `&1`) THEN
    REWRITE_TAC[IN_REAL_INTERVAL; REAL_POS; REAL_LE_REFL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
      `\i:num. Cx(&0)`;
      `\i. ((AJT:(B->bool)->num->complex) ((gam:real->B->bool)(&1)) i -
            (k:num->real->complex) i (&1)) - (AJT (gam(&0)) i - k i (&0))`]
      an204_latsub) THEN
    ASM_REWRITE_TAC[an214_lat0] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING) in
  let an214_psum = prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv n
      (b:num->(B->B)->bool) (c:num->complex) gp.
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       curve_over (complex_ring,l) h /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\
       complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
       curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
       (!i. i < n
            ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                !w. curve_place (complex_ring,l) h w
                    ==> ?f. f IN w /\
                            b i = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l w))) /\
       path_in tp gp
       ==> (?pr. curve_primitive_along l h (tp,src,cmap,cinv)
                  (group_sum (FST(kahler_module (complex_ring,l) h)) {i | i < n}
                    (\i. SND(kahler_module (complex_ring,l) h) (h(c i)) (b i)))
                  gp pr) /\
           curve_path_integral l h (tp,src,cmap,cinv)
            (group_sum (FST(kahler_module (complex_ring,l) h)) {i | i < n}
              (\i. SND(kahler_module (complex_ring,l) h) (h(c i)) (b i))) gp =
           vsum {i | i < n}
            (\i. c i * curve_path_integral l h (tp,src,cmap,cinv) (b i) gp)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `finitely_generated_extension (complex_ring,l) (h:complex->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN EXISTS_TAC `x:B` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i w. i < n /\ curve_place (complex_ring,l) h w
            ==> &0 <= curve_ord l w
                       (curve_kahler_coeff (complex_ring,l) h
                         (curve_uniformizer l w) ((b:num->(B->B)->bool) i))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`]
        CURVE_REGULAR_DIFFS_SET_EQ) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; PERFECT_FIELD_CHAR_0;
                     RING_CHAR_COMPLEX_RING; FIELD_COMPLEX_RING] THEN
        FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `(b:num->(B->B)->bool) i` o
        REWRITE_RULE[EXTENSION]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. t IN real_interval[&0,&1]
          ==> curve_place (complex_ring,l) (h:complex->B)
               ((gp:real->(B->bool)) t)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP PATH_IN_LOCALLY_IN_OPEN) THEN
      DISCH_THEN(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [curve_complex_charts]) THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> ?pr. curve_primitive_along l (h:complex->B)
                    ((tp:(B->bool)topology),(src:(B->bool)->(B->bool)->bool),
                     (cmap:(B->bool)->(B->bool)->complex),
                     (cinv:(B->bool)->complex->(B->bool)))
                    ((b:num->(B->B)->bool) i) (gp:real->(B->bool)) pr`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `(b:num->(B->B)->bool) i`;
        `gp:real->(B->bool)`] CURVE_PRIMITIVE_ALONG_REGULAR) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `{i:num | i < n}`; `c:num->complex`;
      `b:num->(B->B)->bool`; `gp:real->(B->bool)`]
        CURVE_PATH_INTEGRAL_GROUP_SUM) THEN
    REWRITE_TAC[IN_ELIM_THM; FINITE_NUMSEG_LT] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[]) in
  let an214_gen1 = prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (l':C ring)
     (phi:B->C) (psi:B->C) (n:num) (b:num->(B->B)->bool) p0
     (S:num->num->complex) gp.
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          curve_over (complex_ring,l) h /\
          curve_complex_charts l h (tp,src,cmap,cinv) /\
          complex_manifold (tp,src,cmap,cinv) /\
          compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
          curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
          field_extension (complex_ring,l') (phi o h) /\
          curve_over (complex_ring,l') (phi o h) /\
          algebraic_extension (l,l') phi /\ algebraic_extension (l,l') psi /\
          (!c. c IN ring_carrier complex_ring ==> psi(h c) = phi(h c)) /\
          finite_extension (l,l') psi /\
          (!i. i < n
               ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h))
                 /\
                   !w. curve_place (complex_ring,l) h w
                       ==> ?f. f IN w /\
                               b i = SND(kahler_module (complex_ring,l) h) f
                                      (kahler_d (complex_ring,l) h
                                        (curve_uniformizer l w))) /\
          (!j. j < n
               ==> curve_differential_trace (complex_ring,l,l') h phi
                    (kahler_lift (complex_ring,l) h
                      (FST(kahler_module (complex_ring,l') (phi o h)),
                       \a y. SND(kahler_module (complex_ring,l') (phi o h))
                              (psi a) y)
                      (\f. kahler_d (complex_ring,l') (phi o h) (psi f))
                      (b j)) =
                   group_sum (FST(kahler_module (complex_ring,l) h)) {k | k < n}
                    (\k. SND(kahler_module (complex_ring,l) h) (h(S k j))
                          (b k))) /\
          curve_place (complex_ring,l) h p0 /\
          path_in tp gp /\ gp(&1) = gp(&0)
          ==> RESTRICTION {j | j < n}
               (\j. vsum {i | i < n}
                     (\i. curve_path_integral l h (tp,src,cmap,cinv) (b i) gp *
                          S i j)) IN
              curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    MAP_EVERY X_GEN_TAC [`l:B ring`; `h:complex->B`; `x:B`;
      `tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`;
      `l':C ring`; `f:B->C`; `g:B->C`; `n:num`; `b:num->(B->B)->bool`;
      `p0:B->bool`; `S:num->num->complex`; `gp:real->(B->bool)`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
      `\j. curve_differential_trace (complex_ring,(l:B ring),(l':C ring))
        (h:complex->B) (f:B->C)
                    (kahler_lift (complex_ring,l) h
                      (FST(kahler_module (complex_ring,l') (f o h)),
                       \a y. SND(kahler_module (complex_ring,l') (f o h))
                              ((g:B->C) a) y)
                      (\z. kahler_d (complex_ring,l') (f o h) (g z))
                      ((b:num->(B->B)->bool) j))`;
      `\(Q:B->bool) j. curve_abel_jacobi_div l h
       ((tp:(B->bool)topology),(src:(B->bool)->(B->bool)->bool),
        (cmap:(B->bool)->(B->bool)->complex),
          (cinv:(B->bool)->complex->(B->bool)))
       n b (p0:B->bool)
                      (curve_divisor_pushforward ((l:B ring),(l':C ring))
                        (g:B->C)
                        (curve_divisor_pullback (complex_ring,(l:B ring),(l':C
                          ring)) (h:complex->B) (f:B->C)
                          (frag_of Q))) j`;
      `gp:real->(B->bool)`] an214_chain) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `p:B->bool` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`;
          `tp:(B->bool)topology`;
          `src:(B->bool)->(B->bool)->bool`;
            `cmap:(B->bool)->(B->bool)->complex`;
          `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`; `f:B->C`;
          `g:B->C`; `n:num`; `b:num->(B->B)->bool`; `p0:B->bool`;
          `p:B->bool`] CURVE_ABEL_JACOBI_DIV_CORRESPONDENCE_LOCAL) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`;
          `tp:(B->bool)topology`;
          `src:(B->bool)->(B->bool)->bool`;
            `cmap:(B->bool)->(B->bool)->complex`;
          `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
          `\k. (S:num->num->complex) k j`; `gp:real->(B->bool)`] an214_psum)
            THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
        `\k. (S:num->num->complex) k j`; `gp:real->(B->bool)`] an214_psum) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[COMPLEX_MUL_SYM]]) in
  let an214_vmind = prove
   (`!(l:B ring) (h:complex->B) tp src cmap cinv n b (S:num->num->complex).
       (!u. (?p gp. path_in tp gp /\ gp(&0) = p /\ gp(&1) = p /\
                    u = RESTRICTION {i | i < n}
                         (\i. curve_path_integral l h (tp,src,cmap,cinv)
                               (b i) gp))
            ==> RESTRICTION {j | j < n} (\j. vsum {i | i < n} (\i. u i * S i j))
                IN curve_period_lattice l h (tp,src,cmap,cinv) n b)
       ==> !u. u IN curve_period_lattice l h (tp,src,cmap,cinv) n b
               ==> RESTRICTION {j | j < n}
                    (\j. vsum {i | i < n} (\i. u i * S i j)) IN
                   curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ABBREV_TAC `LL = curve_period_lattice (l:B ring) h (tp,src,cmap,cinv) n b`
      THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV)
      [SYM th]) THEN
    GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV)
      [curve_period_lattice] THEN
    SUBGOAL_THEN
     `!x y:num->complex. RESTRICTION {i | i < n} x IN LL /\
                         RESTRICTION {i | i < n} y IN LL
                         ==> RESTRICTION {i | i < n} (\i. x i - y i) IN LL`
    (LABEL_TAC "sub") THENL
     [EXPAND_TAC "LL" THEN MESON_TAC[an204_latsub]; ALL_TAC] THEN
    SUBGOAL_THEN `RESTRICTION {i:num | i < n} (\i. Cx(&0)) IN LL` ASSUME_TAC
      THENL
     [EXPAND_TAC "LL" THEN REWRITE_TAC[an214_lat0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:num->complex. RESTRICTION {i | i < n} x IN LL /\
                         RESTRICTION {i | i < n} y IN LL
                         ==> RESTRICTION {i | i < n} (\i. x i + y i) IN LL`
    (LABEL_TAC "add") THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(\i. (x:num->complex) i + y i) =
                    (\i. x i - (\i. Cx(&0) - y i) i)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT THEN
    REWRITE_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      SUBGOAL_THEN
       `!j. vsum {i | i < n}
             (\i. RESTRICTION {i | i < n} (\i. Cx(&0)) i *
                  (S:num->num->complex) i j) = Cx(&0)`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
      MATCH_MP_TAC VSUM_EQ_0 THEN
      SIMP_TAC[RESTRICTION; IN_ELIM_THM; COMPLEX_VEC_0; COMPLEX_MUL_LZERO];
      X_GEN_TAC `x:num->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!j. vsum {i | i < n}
             (\i. RESTRICTION {i | i < n} (\i. --((x:num->complex) i)) i *
                  (S:num->num->complex) i j) =
            Cx(&0) - vsum {i | i < n} (\i. x i * S i j)`
       (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN REWRITE_TAC[COMPLEX_SUB_LZERO; GSYM VSUM_NEG] THEN
        MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
        USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:num->complex`; `y:num->complex`] THEN STRIP_TAC
        THEN
      SUBGOAL_THEN
       `!j. vsum {i | i < n}
             (\i. RESTRICTION {i | i < n} (\i. (x:num->complex) i + y i) i *
                  (S:num->num->complex) i j) =
            vsum {i | i < n} (\i. x i * S i j) +
            vsum {i | i < n} (\i. y i * S i j)`
       (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN SIMP_TAC[GSYM VSUM_ADD; FINITE_NUMSEG_LT] THEN
        MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
        USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]) in
  let an214_part1 = prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (l':C ring)
     (phi:B->C) (psi:B->C) (n:num) (b:num->(B->B)->bool) p0
     (S:num->num->complex).
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          curve_over (complex_ring,l) h /\
          curve_complex_charts l h (tp,src,cmap,cinv) /\
          complex_manifold (tp,src,cmap,cinv) /\
          compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
          curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
          field_extension (complex_ring,l') (phi o h) /\
          curve_over (complex_ring,l') (phi o h) /\
          algebraic_extension (l,l') phi /\ algebraic_extension (l,l') psi /\
          (!c. c IN ring_carrier complex_ring ==> psi(h c) = phi(h c)) /\
          finite_extension (l,l') psi /\
          (!i. i < n
               ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h))
                 /\
                   !w. curve_place (complex_ring,l) h w
                       ==> ?f. f IN w /\
                               b i = SND(kahler_module (complex_ring,l) h) f
                                      (kahler_d (complex_ring,l) h
                                        (curve_uniformizer l w))) /\
          (!j. j < n
               ==> curve_differential_trace (complex_ring,l,l') h phi
                    (kahler_lift (complex_ring,l) h
                      (FST(kahler_module (complex_ring,l') (phi o h)),
                       \a y. SND(kahler_module (complex_ring,l') (phi o h))
                              (psi a) y)
                      (\f. kahler_d (complex_ring,l') (phi o h) (psi f))
                      (b j)) =
                   group_sum (FST(kahler_module (complex_ring,l) h)) {k | k < n}
                    (\k. SND(kahler_module (complex_ring,l) h) (h(S k j))
                          (b k))) /\
          curve_place (complex_ring,l) h p0
          ==> !u. u IN curve_period_lattice l h (tp,src,cmap,cinv) n b
                  ==> RESTRICTION {j | j < n}
                       (\j. vsum {i | i < n} (\i. u i * S i j)) IN
                      curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    MAP_EVERY X_GEN_TAC [`l:B ring`; `h:complex->B`; `x:B`;
      `tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`;
      `l':C ring`; `f:B->C`; `g:B->C`; `n:num`; `b:num->(B->B)->bool`;
      `p0:B->bool`; `S:num->num->complex`] THEN
    STRIP_TAC THEN MATCH_MP_TAC an214_vmind THEN
    X_GEN_TAC `u:num->complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `p:B->bool` (X_CHOOSE_THEN `gp:real->(B->bool)`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`; `f:B->C`; `g:B->C`;
      `n:num`; `b:num->(B->B)->bool`; `p0:B->bool`; `S:num->num->complex`;
      `gp:real->(B->bool)`] an214_gen1) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[RESTRICTION; IN_ELIM_THM]) in
  let an185_finphi = prove
   (`!(l:B ring) (h:complex->B) (x:B) (l':C ring) (f:B->C) (g:B->C).
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       field_extension (complex_ring,l') (f o h) /\
       algebraic_extension (l,l') f /\
       (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
       finite_extension (l,l') g
       ==> finite_extension (l,l') f`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(g:B->C) o (h:complex->B) = f o h` ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
      ASM_MESON_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
    SUBGOAL_THEN `finitely_generated_extension (complex_ring,l) (h:complex->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN EXISTS_TAC `x:B` THEN
      ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
    SUBGOAL_THEN
     `finitely_generated_extension (complex_ring,l') ((g:B->C) o
       (h:complex->B))`
    MP_TAC THENL
     [MATCH_MP_TAC FINITELY_GENERATED_EXTENSION_TRANS THEN
      EXISTS_TAC `l:B ring` THEN
      ASM_SIMP_TAC[FINITE_IMP_FINITELY_GENERATED_EXTENSION];
      ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
    SUBGOAL_THEN `field_extension (l:B ring,l':C ring) f` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
    SUBGOAL_THEN `field (l:B ring) /\ field (l':C ring)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:B->C`; `l:B ring`; `l':C ring`]
      RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `field_extension (l:B ring,
       subfield_generated l' (IMAGE (f:B->C) (ring_carrier l))) f /\
       field_extension
        (subfield_generated l' (IMAGE (f:B->C) (ring_carrier l)),l') I`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `algebraic_extension
        (subfield_generated l' (IMAGE (f:B->C) (ring_carrier l)),l') I`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:B->C`; `I:C->C`; `l:B ring`;
        `subfield_generated l' (IMAGE (f:B->C) (ring_carrier l))`;
        `l':C ring`] ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
      ASM_REWRITE_TAC[I_O_ID] THEN MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l':C ring`; `(f:B->C) o (h:complex->B)`;
      `IMAGE (f:B->C) (ring_carrier l)`]
      FINITELY_GENERATED_EXTENSION_ALGEBRAIC_FINITE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IMAGE_o] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
      ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; ring_homomorphism];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`f:B->C`; `I:C->C`; `l:B ring`;
        `subfield_generated l' (IMAGE (f:B->C) (ring_carrier l))`;
        `l':C ring`] FINITE_EXTENSION_EQ_IMAGE) THEN
    ASM_SIMP_TAC[IMAGE_I; CARRIER_SUBFIELD_GENERATED_SUBFIELD]) in
  let an209_fld = prove
   (`!(l:B ring) (h:complex->B) (x:B) (l':C ring) (f:B->C) (g:B->C).
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       curve_over (complex_ring,l) h /\
       field_extension (complex_ring,l') (f o h) /\
       curve_over (complex_ring,l') (f o h) /\
       algebraic_extension (l,l') f /\
       (!c. c IN ring_carrier complex_ring ==> g(h c) = f(h c)) /\
       finite_extension (l,l') g
       ==> finite_extension (l,l') f /\ separable_extension (l,l') f /\
           curve_has_principal_divisors (complex_ring,l') (f o h) /\
           (!w. curve_place (complex_ring,l) h w
                ==> curve_place_degree (complex_ring,l) h w = 1) /\
           (!w. curve_place (complex_ring,l') (f o h) w
                ==> curve_place_degree (complex_ring,l') (f o h) w = 1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `finite_extension (l,l') (f:B->C)` ASSUME_TAC THENL
     [MATCH_MP_TAC an185_finphi THEN
      MAP_EVERY EXISTS_TAC [`h:complex->B`; `x:B`; `g:B->C`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_char(l:B ring) = 0` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
        RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[RING_CHAR_COMPLEX_RING; FIELD_COMPLEX_RING] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[field_extension]) THEN
      ASM_SMT_TAC[ring_monomorphism; FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN `separable_extension (l,l') (f:B->C)` ASSUME_TAC THENL
     [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_HAS_PRINCIPAL_DIVISORS_SEPARABLE THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CURVE_HAS_PRINCIPAL_DIVISORS_TRANSCENDENTAL THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[RING_CHAR_COMPLEX_RING];
      ASM_SMT_TAC[CURVE_PLACE_DEGREE_COMPLEX]]) in
  let an215_ajdlin = prove
   (`!(l:B ring) (h:complex->B) (tp:(B->bool)topology)
      (src:(B->bool)->(B->bool)->bool) (cmap:(B->bool)->(B->bool)->complex)
      (cinv:(B->bool)->complex->(B->bool)) (n:num) (b:num->(B->B)->bool)
      (p0:B->bool) (i:num).
       i < n
       ==> curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0 frag_0 i =
           Cx(&0) /\
           (!d1 d2. curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                     (frag_sub d1 d2) i =
                    curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0 d1 i -
                    curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0 d2 i)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\v. curve_abel_jacobi_vec (l:B ring) (h:complex->B)
            (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
             cmap:(B->bool)->(B->bool)->complex,
             cinv:(B->bool)->complex->(B->bool))
            (n:num) (b:num->(B->B)->bool) (p0:B->bool) v (i:num)`;
      `\d. curve_abel_jacobi_div (l:B ring) (h:complex->B)
            (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
             cmap:(B->bool)->(B->bool)->complex,
             cinv:(B->bool)->complex->(B->bool))
            (n:num) (b:num->(B->B)->bool) (p0:B->bool) d (i:num)`]
     CURVE_ABEL_JACOBI_DIV_LINEAR) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[curve_abel_jacobi_div; RESTRICTION; IN_ELIM_THM];
      SIMP_TAC[]]) in
  let an215_ajd1 = prove
   (`!(l:B ring) (h:complex->B) (tp:(B->bool)topology)
      (src:(B->bool)->(B->bool)->bool) (cmap:(B->bool)->(B->bool)->complex)
      (cinv:(B->bool)->complex->(B->bool)) (n:num) (b:num->(B->B)->bool)
      (p0:B->bool) (Q:B->bool) (i:num).
       i < n
       ==> curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0 (frag_of Q) i =
           curve_abel_jacobi_vec l h (tp,src,cmap,cinv) n b p0 Q i`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\v. curve_abel_jacobi_vec (l:B ring) (h:complex->B)
            (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
             cmap:(B->bool)->(B->bool)->complex,
             cinv:(B->bool)->complex->(B->bool))
            (n:num) (b:num->(B->B)->bool) (p0:B->bool) v (i:num)`;
      `\d. curve_abel_jacobi_div (l:B ring) (h:complex->B)
            (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
             cmap:(B->bool)->(B->bool)->complex,
             cinv:(B->bool)->complex->(B->bool))
            (n:num) (b:num->(B->B)->bool) (p0:B->bool) d (i:num)`]
     CURVE_ABEL_JACOBI_DIV_LINEAR) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[curve_abel_jacobi_div; RESTRICTION; IN_ELIM_THM];
      SIMP_TAC[]]) in
  let an215_comb = prove
   (`!(L:(num->complex)->bool) (n:num) (S:num->num->complex)
      (A1:num->complex) A0 V1 V0 F1 F0 G1 G0.
       (!u v. RESTRICTION {i | i < n} u IN L /\ RESTRICTION {i | i < n} v IN L
              ==> RESTRICTION {i | i < n} (\i. u i - v i) IN L) /\
       (!u. u IN L
            ==> RESTRICTION {j | j < n} (\j. vsum {i | i < n} (\i. u i * S i j))
                IN L) /\
       RESTRICTION {j | j < n} (\j. A1 j - A0 j - (G1 j - G0 j)) IN L /\
       RESTRICTION {i | i < n} (\i. V1 i - V0 i - (F1 i - F0 i)) IN L /\
       (!j. j < n
            ==> G1 j - G0 j = vsum {i | i < n} (\i. S i j * (F1 i - F0 i)))
       ==> RESTRICTION {j | j < n}
            (\j. (A1 j - vsum {i | i < n} (\i. V1 i * S i j)) -
                 (A0 j - vsum {i | i < n} (\i. V0 i * S i j))) IN L`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (MP_TAC o SPEC `RESTRICTION {i | i < n}
        (\i. (V1:num->complex) i - V0 i - (F1 i - F0 i))`)
     STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`\j:num. (A1:num->complex) j - A0 j - (G1 j - G0 j)`;
      `\j. vsum {i | i < n}
            (\i. RESTRICTION {i | i < n}
                  (\i. (V1:num->complex) i - V0 i - (F1 i - F0 i)) i *
                 (S:num->num->complex) i j)`]) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `!(f:num->complex) (c:num->complex).
        vsum {i | i < n} (\i. RESTRICTION {i | i < n} f i * c i) =
        vsum {i | i < n} (\i. f i * c i)`
     (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
      SIMP_TAC[RESTRICTION; IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC(COMPLEX_RING
     `(x:complex) + y = z1 - z0
      ==> (a1:complex) - a0 - x - y = (a1 - z1) - (a0 - z0)`) THEN
    SIMP_TAC[FINITE_NUMSEG_LT; GSYM VSUM_ADD; GSYM VSUM_SUB] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING) in
  let an215_ev = prove
   (`!(l:B ring) (h:complex->B) w s (c:C->complex) (g:C->B).
        field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
        curve_place (complex_ring,l) h w /\ FINITE s /\
        (!i. i IN s ==> g i IN w)
        ==> ring_sum l s (\i. ring_mul l (h(c i)) (g i)) IN w /\
            curve_eval (complex_ring,l) h w
              (ring_sum l s (\i. ring_mul l (h(c i)) (g i))) =
            vsum s (\i. c i * curve_eval (complex_ring,l) h w (g i))`,
    let rsv = prove
     (`!(f:C->complex) s. FINITE s ==> ring_sum complex_ring s f = vsum s f`,
      GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
      SIMP_TAC[RING_SUM_CLAUSES; VSUM_CLAUSES; COMPLEX_RING_CLAUSES;
               IN_UNIV; COMPLEX_VEC_0]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_place_degree (complex_ring,l) (h:complex->B) w = 1`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_DEGREE_COMPLEX THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    SUBGOAL_THEN
     `!i. i IN s ==> ring_mul l ((h:complex->B)(c i)) ((g:C->B) i) IN w`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:C` THEN DISCH_TAC THEN
      UNDISCH_TAC `(w:B->bool) subring_of l` THEN REWRITE_TAC[subring_of] THEN
      STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES;
         IN_UNIV];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
      `s:C->bool`; `\i. ring_mul l ((h:complex->B)(c i)) ((g:C->B) i)`]
      CURVE_EVAL_RING_SUM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    ASM_SIMP_TAC[rsv] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `i:C` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CURVE_EVAL_MUL; CURVE_EVAL_CONST; COMPLEX_RING_CLAUSES;
                 IN_UNIV]) in
  let an215_rn = prove
   (`!(l:B ring) (h:complex->B) x tp src cmap cinv P s (f:C->B).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l
           (x INSERT IMAGE h (ring_carrier complex_ring)),l) I /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
        curve_place (complex_ring,l) h P /\ FINITE s /\
        (!i. i IN s ==> f i IN ring_carrier l /\ f i IN P)
        ==> ?e. &0 < e /\
                !z. norm(z - cmap P P) < e
                    ==> curve_place (complex_ring,l) h (cinv P z) /\
                        !i. i IN s ==> f i IN cinv P z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [curve_complex_charts]) THEN
    SUBGOAL_THEN `(P:B->bool) IN topspace tp` ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [curve_complex_charts]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ABBREV_TAC `bad = {w | curve_place (complex_ring,l) (h:complex->B) w /\
                           ?i. i IN s /\ ~((f:C->B) i IN w)}` THEN
    SUBGOAL_THEN `open_in tp (topspace tp DIFF (bad:(B->bool)->bool))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC OPEN_IN_DIFF THEN REWRITE_TAC[OPEN_IN_TOPSPACE] THEN
      MATCH_MP_TAC CLOSED_IN_HAUSDORFF_FINITE THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "bad" THEN CONJ_TAC THENL
       [FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [curve_complex_charts]) THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `UNIONS (IMAGE (\i. {w | curve_place (complex_ring,l)
           (h:complex->B) w /\ ~((f:C->B) i IN w)}) s)` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
          X_GEN_TAC `i:C` THEN DISCH_TAC THEN
          MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
          EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[];
          REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
          X_GEN_TAC `w:B->bool` THEN
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `i:C`)) THEN
          EXISTS_TAC `i:C` THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `P:B->bool`]
      COMPLEX_CHARTED_SPACE_CHART) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `P:B->bool`;
      `(topspace tp DIFF (bad:(B->bool)->bool)) INTER
       (src:(B->bool)->(B->bool)->bool) P`]
      COMPLEX_CHARTED_SPACE_OPEN_IMAGE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[OPEN_IN_INTER; INTER_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
    DISCH_THEN(MP_TAC o SPEC `(cmap:(B->bool)->(B->bool)->complex) P P`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_INTER; IN_DIFF] THEN
      EXPAND_TAC "bad" THEN
      REWRITE_TAC[IN_ELIM_THM; DE_MORGAN_THM; NOT_EXISTS_THM;
                  TAUT `~(a /\ ~b) <=> a ==> b`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[IN_BALL; dist; IN_IMAGE; IN_INTER; IN_DIFF] THEN
    ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B->bool`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `~((w:B->bool) IN bad)` THEN
    UNDISCH_TAC `(w:B->bool) IN topspace tp` THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [curve_complex_charts]) THEN
    EXPAND_TAC "bad" THEN
    REWRITE_TAC[IN_ELIM_THM; DE_MORGAN_THM; NOT_EXISTS_THM;
                TAUT `~(a /\ ~b) <=> a ==> b`] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[]) in
  let an215_rd = prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (P:B->bool) (n:num)
       (b:num->(B->B)->bool) (c:num->complex).
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       curve_over (complex_ring,l) h /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\ hausdorff_space tp /\
       curve_place (complex_ring,l) h P /\
       (!i. i < n
            ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                !w. curve_place (complex_ring,l) h w
                    ==> ?f. f IN w /\
                            b i = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l w)))
       ==> ?e. &0 < e /\
               !z. norm(z - cmap P P) < e
                   ==> curve_read_differential l h (tp,src,cmap,cinv) P
                        (group_sum (FST(kahler_module (complex_ring,l) h))
                          {k | k < n}
                          (\k. SND(kahler_module (complex_ring,l) h) (h(c k))
                                (b k))) z =
                       vsum {k | k < n}
                        (\k. c k * curve_read_differential l h
                                    (tp,src,cmap,cinv) P (b k) z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_UNIFORMIZER) THEN
    SUBGOAL_THEN `!z. (h:complex->B) z IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `field_extension (complex_ring,l) (h:complex->B)` THEN
      REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism;
        SUBSET; FORALL_IN_IMAGE; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `finitely_generated_extension (complex_ring,l) (h:complex->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN EXISTS_TAC `x:B` THEN
      ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. k < n
          ==> curve_kahler_coeff (complex_ring,l) (h:complex->B)
               (curve_uniformizer l (P:B->bool)) ((b:num->(B->B)->bool) k)
              IN ring_carrier l /\
              curve_kahler_coeff (complex_ring,l) h
               (curve_uniformizer l P) (b k) IN P`
    ASSUME_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> MP_TAC(MP (SPEC `P:B->bool`
        (CONJUNCT2 (MP (SPEC `k:num` th) (ASSUME `(k:num) < n`))))
        (ASSUME `curve_place (complex_ring,l) (h:complex->B) P`))) THEN
      DISCH_THEN(X_CHOOSE_THEN `g:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
        THEN
      SUBGOAL_THEN `(g:B) IN ring_carrier l` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
        `curve_uniformizer l (P:B->bool)`; `g:B`]
        CURVE_KAHLER_COEFF_SMUL_D_GEN) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CURVE_KAHLER_D_UNIFORMIZER_NONZERO THEN
        MAP_EVERY EXISTS_TAC [`x:B`; `P:B->bool`] THEN
        ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0; RING_CHAR_COMPLEX_RING;
                     FIELD_COMPLEX_RING; FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
        ASM_SMT_TAC[transcendental_over];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `P:B->bool`; `{k:num | k < n}`;
      `\k. curve_kahler_coeff (complex_ring,l) (h:complex->B)
            (curve_uniformizer l (P:B->bool)) ((b:num->(B->B)->bool) k)`]
      an215_rn) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN REWRITE_TAC[curve_read_differential] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `P:B->bool`;
      `{k:num | k < n}`; `\k. (h:complex->B)((c:num->complex) k)`;
      `b:num->(B->B)->bool`] CURVE_KAHLER_COEFF_GROUP_SUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0; RING_CHAR_COMPLEX_RING;
                   FIELD_COMPLEX_RING; FINITE_NUMSEG_LT; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`;
      `(cinv:(B->bool)->complex->(B->bool)) P z`; `{k:num | k < n}`;
      `c:num->complex`;
      `\k. curve_kahler_coeff (complex_ring,l) (h:complex->B)
            (curve_uniformizer l (P:B->bool)) ((b:num->(B->B)->bool) k)`]
      an215_ev) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN ASM_MESON_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; GSYM VSUM_COMPLEX_RMUL] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC]) in
  let an215_philoc = prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (l':C ring)
     (phi:B->C) (psi:B->C) (n:num) (b:num->(B->B)->bool) p0
     (S:num->num->complex) (P:B->bool) (E:(B->bool)->num->complex).
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          curve_over (complex_ring,l) h /\
          curve_complex_charts l h (tp,src,cmap,cinv) /\
          complex_manifold (tp,src,cmap,cinv) /\
          compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
          curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
          field_extension (complex_ring,l') (phi o h) /\
          curve_over (complex_ring,l') (phi o h) /\
          algebraic_extension (l,l') phi /\ algebraic_extension (l,l') psi /\
          (!c. c IN ring_carrier complex_ring ==> psi(h c) = phi(h c)) /\
          finite_extension (l,l') psi /\
          (!i. i < n
               ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h))
                 /\
                   !w. curve_place (complex_ring,l) h w
                       ==> ?f. f IN w /\
                               b i = SND(kahler_module (complex_ring,l) h) f
                                      (kahler_d (complex_ring,l) h
                                        (curve_uniformizer l w))) /\
          (!j. j < n
               ==> curve_differential_trace (complex_ring,l,l') h phi
                    (kahler_lift (complex_ring,l) h
                      (FST(kahler_module (complex_ring,l') (phi o h)),
                       \a y. SND(kahler_module (complex_ring,l') (phi o h))
                              (psi a) y)
                      (\f. kahler_d (complex_ring,l') (phi o h) (psi f))
                      (b j)) =
                   group_sum (FST(kahler_module (complex_ring,l) h)) {k | k < n}
                    (\k. SND(kahler_module (complex_ring,l) h) (h(S k j))
                          (b k))) /\
          curve_place (complex_ring,l) h p0 /\
          curve_place (complex_ring,l) h P /\
          (!Q j. E Q j =
                 curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                  (curve_divisor_pushforward (l,l') psi
                    (curve_divisor_pullback (complex_ring,l,l') h phi
                      (frag_of Q))) j -
                 vsum {i | i < n}
                  (\i. curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                        (frag_of Q) i * S i j))
          ==> ?r. &0 < r /\ ball(cmap P P,r) SUBSET IMAGE (cmap P) (src P) /\
                  !u. u IN ball(cmap P P,r)
                      ==> RESTRICTION {i | i < n} (\i. E (cinv P u) i - E P i)
                        IN
                          curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    MAP_EVERY X_GEN_TAC
     [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`; `f:B->C`; `g:B->C`;
      `n:num`; `b:num->(B->B)->bool`; `p0:B->bool`; `S:num->num->complex`;
      `P:B->bool`; `E:(B->bool)->num->complex`] THEN
    DISCH_THEN(fun th -> LABEL_TAC "edef" (last (CONJUNCTS th)) THEN
                         LABEL_TAC "hs" (el 17 (CONJUNCTS th)) THEN
                         STRIP_ASSUME_TAC th) THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`; `f:B->C`; `g:B->C`;
      `n:num`; `b:num->(B->B)->bool`; `p0:B->bool`; `P:B->bool`]
      CURVE_ABEL_JACOBI_DIV_CORRESPONDENCE_LOCAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r1:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `Psi:num->complex->complex`
        (CONJUNCTS_THEN2 (LABEL_TAC "psid") (LABEL_TAC "psil")))))) THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
      `p0:B->bool`; `P:B->bool`] CURVE_ABEL_JACOBI_VEC_LOCAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r2:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `Phi:num->complex->complex`
        (CONJUNCTS_THEN2 (LABEL_TAC "phid") (LABEL_TAC "phil")))))) THEN
    SUBGOAL_THEN
     `?e. &0 < e /\
          !j z. j < n /\ norm(z - (cmap:(B->bool)->(B->bool)->complex) P P) < e
                ==> curve_read_differential (l:B ring) (h:complex->B)
                     (tp,src,cmap,cinv) P
                     (group_sum (FST(kahler_module (complex_ring,l) h))
                       {k | k < n}
                       (\k. SND(kahler_module (complex_ring,l) h)
                             (h((S:num->num->complex) k j))
                             ((b:num->(B->B)->bool) k))) z =
                    vsum {k | k < n}
                     (\k. S k j * curve_read_differential l h
                                   (tp,src,cmap,cinv) P (b k) z)`
    (X_CHOOSE_THEN `e:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rd")))
    THENL
     [MP_TAC(ISPECL
       [`\(j:num) (d:real).
           !z. norm(z - (cmap:(B->bool)->(B->bool)->complex) P P) < d
               ==> curve_read_differential (l:B ring) (h:complex->B)
                    (tp,src,cmap,cinv) P
                    (group_sum (FST(kahler_module (complex_ring,l) h))
                      {k | k < n}
                      (\k. SND(kahler_module (complex_ring,l) h)
                            (h((S:num->num->complex) k j))
                            ((b:num->(B->B)->bool) k))) z =
                   vsum {k | k < n}
                    (\k. S k j * curve_read_differential l h
                                  (tp,src,cmap,cinv) P (b k) z)`;
        `n:num`] an214_fmin) THEN
      BETA_TAC THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
          MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`;
            `tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`;
            `cmap:(B->bool)->(B->bool)->complex`;
            `cinv:(B->bool)->complex->(B->bool)`; `P:B->bool`; `n:num`;
            `b:num->(B->B)->bool`; `\k. (S:num->num->complex) k j`] an215_rd)
              THEN
          BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
          SMT_TAC[REAL_LTE_TRANS]];
        SMT_TAC[]];
      ALL_TAC] THEN
    ABBREV_TAC `r = min r1 (min r2 e)` THEN
    SUBGOAL_THEN
     `&0 < r /\
      !z. z IN ball((cmap:(B->bool)->(B->bool)->complex) P P,r)
          ==> z IN ball(cmap P P,r1) /\ z IN ball(cmap P P,r2) /\
              norm(z - cmap P P) < e`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN ASM_REWRITE_TAC[REAL_LT_MIN; IN_BALL] THEN
      MESON_TAC[DIST_SYM; dist];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j < n
          ==> !z. z IN ball((cmap:(B->bool)->(B->bool)->complex) P P,r)
                  ==> (Psi:num->complex->complex) j z -
                      vsum {i | i < n}
                       (\i. (S:num->num->complex) i j *
                            (Phi:num->complex->complex) i z) =
                      Psi j (cmap P P) -
                      vsum {i | i < n} (\i. S i j * Phi i (cmap P P))`
    (LABEL_TAC "cst") THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC an214_cst THEN
      EXISTS_TAC
       `\z. vsum {i | i < n}
             (\i. (S:num->num->complex) i j *
                  curve_read_differential (l:B ring) (h:complex->B)
                   (tp,src,cmap,cinv) P ((b:num->(B->B)->bool) i) z)` THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THENL
       [SUBGOAL_THEN
         `z IN ball((cmap:(B->bool)->(B->bool)->complex) P P,r1) /\
          norm(z - cmap P P) < e`
        STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        USE_THEN "psid" (fun th -> MP_TAC(MP (SPECL [`j:num`; `z:complex`] th)
          (CONJ (ASSUME `(j:num) < n`)
            (ASSUME `z IN ball((cmap:(B->bool)->(B->bool)->complex) P P,r1)`))))
        THEN
        USE_THEN "rd" (fun th -> MP_TAC(MP (SPECL [`j:num`; `z:complex`] th)
          (CONJ (ASSUME `(j:num) < n`)
            (ASSUME `norm(z - (cmap:(B->bool)->(B->bool)->complex) P P) < e`))))
        THEN
        USE_THEN "hs" (fun th -> SIMP_TAC[MP (SPEC `j:num` th)
          (ASSUME `(j:num) < n`); ETA_AX]);
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
        REWRITE_TAC[ETA_AX] THEN USE_THEN "phid" MATCH_MP_TAC THEN
          ASM_SMT_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `ball((cmap:(B->bool)->(B->bool)->complex) P P,r1)` THEN
      CONJ_TAC THENL [REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
                      ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `u IN ball((cmap:(B->bool)->(B->bool)->complex) P P,r1) /\
      u IN ball(cmap P P,r2)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "edef" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `!(Q:B->bool) (j:num).
        vsum {i | i < n}
         (\i. curve_abel_jacobi_div (l:B ring) (h:complex->B)
               (tp,src,cmap,cinv) n (b:num->(B->B)->bool) (p0:B->bool)
               (frag_of Q) i * (S:num->num->complex) i j) =
        vsum {i | i < n}
         (\i. curve_abel_jacobi_vec l h (tp,src,cmap,cinv) n b p0 Q i * S i j)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
      SIMP_TAC[IN_ELIM_THM; an215_ajd1];
      ALL_TAC] THEN
    MATCH_MP_TAC an215_comb THEN
    MAP_EVERY EXISTS_TAC
     [`\i. (Phi:num->complex->complex) i u`;
      `\i. (Phi:num->complex->complex) i
            ((cmap:(B->bool)->(B->bool)->complex) P P)`;
      `\j. (Psi:num->complex->complex) j u`;
      `\j. (Psi:num->complex->complex) j
            ((cmap:(B->bool)->(B->bool)->complex) P P)`] THEN
    BETA_TAC THEN REPEAT CONJ_TAC THENL
     [MESON_TAC[an204_latsub];
      MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`; `f:B->C`; `g:B->C`;
        `n:num`; `b:num->(B->B)->bool`; `p0:B->bool`; `S:num->num->complex`]
        an214_part1) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      USE_THEN "psil" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "phil" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "cst" (fun th -> MP_TAC(MP (SPEC `u:complex`
        (MP (SPEC `j:num` th) (ASSUME `(j:num) < n`)))
        (ASSUME `u IN ball((cmap:(B->bool)->(B->bool)->complex) P P,r)`))) THEN
      MATCH_MP_TAC(COMPLEX_RING
       `s = s1 - s0 ==> (a:complex) - s1 = b - s0 ==> a - b = s`) THEN
      SIMP_TAC[COMPLEX_SUB_LDISTRIB; VSUM_SUB; FINITE_NUMSEG_LT]]) in
  let an215_conn2 = prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (l':C ring)
     (phi:B->C) (psi:B->C) (n:num) (b:num->(B->B)->bool) p0
     (S:num->num->complex) (E:(B->bool)->num->complex).
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          curve_over (complex_ring,l) h /\
          curve_complex_charts l h (tp,src,cmap,cinv) /\
          complex_manifold (tp,src,cmap,cinv) /\
          compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
          curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
          field_extension (complex_ring,l') (phi o h) /\
          curve_over (complex_ring,l') (phi o h) /\
          algebraic_extension (l,l') phi /\ algebraic_extension (l,l') psi /\
          (!c. c IN ring_carrier complex_ring ==> psi(h c) = phi(h c)) /\
          finite_extension (l,l') psi /\
          (!i. i < n
               ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h))
                 /\
                   !w. curve_place (complex_ring,l) h w
                       ==> ?f. f IN w /\
                               b i = SND(kahler_module (complex_ring,l) h) f
                                      (kahler_d (complex_ring,l) h
                                        (curve_uniformizer l w))) /\
          (!j. j < n
               ==> curve_differential_trace (complex_ring,l,l') h phi
                    (kahler_lift (complex_ring,l) h
                      (FST(kahler_module (complex_ring,l') (phi o h)),
                       \a y. SND(kahler_module (complex_ring,l') (phi o h))
                              (psi a) y)
                      (\f. kahler_d (complex_ring,l') (phi o h) (psi f))
                      (b j)) =
                   group_sum (FST(kahler_module (complex_ring,l) h)) {k | k < n}
                    (\k. SND(kahler_module (complex_ring,l) h) (h(S k j))
                          (b k))) /\
          curve_place (complex_ring,l) h p0 /\
          (!Q j. E Q j =
                 curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                  (curve_divisor_pushforward (l,l') psi
                    (curve_divisor_pullback (complex_ring,l,l') h phi
                      (frag_of Q))) j -
                 vsum {i | i < n}
                  (\i. curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                        (frag_of Q) i * S i j))
          ==> !Q. curve_place (complex_ring,l) h Q
                  ==> RESTRICTION {i | i < n} (\i. E Q i - E p0 i) IN
                      curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    MAP_EVERY X_GEN_TAC
     [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`; `f:B->C`; `g:B->C`;
      `n:num`; `b:num->(B->B)->bool`; `p0:B->bool`; `S:num->num->complex`;
      `E:(B->bool)->num->complex`] THEN
    DISCH_THEN(fun th -> LABEL_TAC "all" th THEN
                         MAP_EVERY ASSUME_TAC (butlast (CONJUNCTS th))) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [curve_complex_charts]) THEN
    STRIP_TAC THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
      `tp:(B->bool)topology`; `E:(B->bool)->num->complex`; `p0:B->bool`]
      an214_conn) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`; `f:B->C`; `g:B->C`;
      `n:num`; `b:num->(B->B)->bool`; `p0:B->bool`; `S:num->num->complex`;
      `P:B->bool`; `E:(B->bool)->num->complex`] an215_philoc) THEN
    ANTS_TAC THENL
     [USE_THEN "all" (fun th -> REWRITE_TAC[last (CONJUNCTS th)]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `{y | y IN (src:(B->bool)->(B->bool)->bool) P /\
                     (cmap:(B->bool)->(B->bool)->complex) P y IN
                     ball(cmap P P,r)}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COMPLEX_CHARTED_SPACE_OPEN_PREIMAGE THEN
      EXISTS_TAC `cinv:(B->bool)->complex->(B->bool)` THEN
      ASM_REWRITE_TAC[OPEN_BALL; IN_ELIM_THM];
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[CENTRE_IN_BALL] THEN
      UNDISCH_TAC `curve_complex_charts (l:B ring) h (tp,src,cmap,cinv)` THEN
      REWRITE_TAC[curve_complex_charts; complex_charted_space;
                  partial_homeomorphism; GSYM OPEN_IN] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `P:B->bool`)) THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      X_GEN_TAC `y:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(cmap:(B->bool)->(B->bool)->complex) P y`)
        THEN
      MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `P:B->bool`; `y:B->bool`]
        an210_cinv) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]) in
  let an215_deg0 = prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (l':C ring)
     (phi:B->C) (psi:B->C) (n:num) (b:num->(B->B)->bool) p0
     (S:num->num->complex) (Phi:(B->bool)frag->num->complex).
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          curve_over (complex_ring,l) h /\
          curve_complex_charts l h (tp,src,cmap,cinv) /\
          complex_manifold (tp,src,cmap,cinv) /\
          compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
          curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
          field_extension (complex_ring,l') (phi o h) /\
          curve_over (complex_ring,l') (phi o h) /\
          algebraic_extension (l,l') phi /\ algebraic_extension (l,l') psi /\
          (!c. c IN ring_carrier complex_ring ==> psi(h c) = phi(h c)) /\
          finite_extension (l,l') psi /\
          (!i. i < n
               ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h))
                 /\
                   !w. curve_place (complex_ring,l) h w
                       ==> ?f. f IN w /\
                               b i = SND(kahler_module (complex_ring,l) h) f
                                      (kahler_d (complex_ring,l) h
                                        (curve_uniformizer l w))) /\
          (!j. j < n
               ==> curve_differential_trace (complex_ring,l,l') h phi
                    (kahler_lift (complex_ring,l) h
                      (FST(kahler_module (complex_ring,l') (phi o h)),
                       \a y. SND(kahler_module (complex_ring,l') (phi o h))
                              (psi a) y)
                      (\f. kahler_d (complex_ring,l') (phi o h) (psi f))
                      (b j)) =
                   group_sum (FST(kahler_module (complex_ring,l) h)) {k | k < n}
                    (\k. SND(kahler_module (complex_ring,l) h) (h(S k j))
                          (b k))) /\
          curve_place (complex_ring,l) h p0 /\
          (!D j. Phi D j =
                 curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                  (curve_divisor_pushforward (l,l') psi
                    (curve_divisor_pullback (complex_ring,l,l') h phi D)) j -
                 vsum {i | i < n}
                  (\i. curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                        D i * S i j))
          ==> !D. D IN group_carrier
                        (free_abelian_group
                          {w | curve_place (complex_ring,l) h w})
                  ==> RESTRICTION {j | j < n}
                       (\j. Phi D j -
                            Cx(real_of_int(curve_divisor_degree
                                            (complex_ring,l) h D)) *
                            Phi (frag_of p0) j) IN
                      curve_period_lattice l h (tp,src,cmap,cinv) n b`,
    MAP_EVERY X_GEN_TAC
     [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`; `f:B->C`; `g:B->C`;
      `n:num`; `b:num->(B->B)->bool`; `p0:B->bool`; `S:num->num->complex`;
      `Phi:(B->bool)frag->num->complex`] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast (CONJUNCTS th)) THEN
                         LABEL_TAC "pdef" (last (CONJUNCTS th))) THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `l':C ring`; `f:B->C`;
                   `g:B->C`] an209_fld) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `l':C ring`; `h:complex->B`;
                   `f:B->C`] CURVE_DIVISOR_PULLBACK_LINEAR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `!d1 d2 (j:num). j < n
          ==> (Phi:(B->bool)frag->num->complex) (frag_sub d1 d2) j =
              Phi d1 j - Phi d2 j`
    (LABEL_TAC "lsub") THENL
     [REPEAT STRIP_TAC THEN USE_THEN "pdef" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_LINEAR] THEN
      ASM_SIMP_TAC[an215_ajdlin] THEN
      MATCH_MP_TAC(COMPLEX_RING
       `v = v1 - v2 ==> ((a1:complex) - a2) - v = (a1 - v1) - (a2 - v2)`) THEN
      SIMP_TAC[FINITE_NUMSEG_LT; GSYM VSUM_SUB] THEN MATCH_MP_TAC VSUM_EQ THEN
      SIMP_TAC[IN_ELIM_THM; an215_ajdlin; COMPLEX_SUB_RDISTRIB];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!Q. curve_place (complex_ring,l) (h:complex->B) Q
          ==> RESTRICTION {i | i < n}
               (\i. (Phi:(B->bool)frag->num->complex) (frag_of Q) i -
                    Phi (frag_of p0) i) IN
              curve_period_lattice l h (tp,src,cmap,cinv) n b`
    (LABEL_TAC "c2") THENL
     [MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`; `f:B->C`; `g:B->C`;
        `n:num`; `b:num->(B->B)->bool`; `p0:B->bool`; `S:num->num->complex`;
        `\(Q:B->bool) (j:num). (Phi:(B->bool)frag->num->complex) (frag_of Q) j`]
        an215_conn2) THEN
      BETA_TAC THEN ANTS_TAC THENL
       [USE_THEN "pdef" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
        SIMP_TAC[]];
      ALL_TAC] THEN
    REMOVE_THEN "pdef" (K ALL_TAC) THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MATCH_MP_TAC FRAG_INDUCTION THEN BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[FRAG_MODULE
       `frag_0 = frag_sub (frag_of (p0:B->bool)) (frag_of p0)`] THEN
      MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`]
        an214_lat0) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_SUB; int_of_num_th; int_sub_th; CX_SUB]
        THEN
      CONV_TAC COMPLEX_RING;
      X_GEN_TAC `a:B->bool` THEN DISCH_TAC THEN
      USE_THEN "c2" (MP_TAC o SPEC `a:B->bool`) THEN
      ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_OF; int_of_num_th;
                   COMPLEX_MUL_LID];
      MAP_EVERY X_GEN_TAC [`c1:(B->bool)frag`; `c2:(B->bool)frag`] THEN
      DISCH_THEN(MP_TAC o MATCH_MP an204_latsub) THEN BETA_TAC THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_SUB; int_of_num_th; int_sub_th; CX_SUB]
        THEN
      CONV_TAC COMPLEX_RING]) in
  prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (l':C ring)
     (phi:B->C) (psi:B->C) (n:num) (b:num->(B->B)->bool) p0
     (S:num->num->complex).
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          curve_over (complex_ring,l) h /\
          curve_complex_charts l h (tp,src,cmap,cinv) /\
          complex_manifold (tp,src,cmap,cinv) /\
          compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
          curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
          field_extension (complex_ring,l') (phi o h) /\
          curve_over (complex_ring,l') (phi o h) /\
          algebraic_extension (l,l') phi /\ algebraic_extension (l,l') psi /\
          (!c. c IN ring_carrier complex_ring ==> psi(h c) = phi(h c)) /\
          finite_extension (l,l') psi /\
          (!i. i < n
               ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h))
                 /\
                   !w. curve_place (complex_ring,l) h w
                       ==> ?f. f IN w /\
                               b i = SND(kahler_module (complex_ring,l) h) f
                                      (kahler_d (complex_ring,l) h
                                        (curve_uniformizer l w))) /\
          (!j. j < n
               ==> curve_differential_trace (complex_ring,l,l') h phi
                    (kahler_lift (complex_ring,l) h
                      (FST(kahler_module (complex_ring,l') (phi o h)),
                       \a y. SND(kahler_module (complex_ring,l') (phi o h))
                              (psi a) y)
                      (\f. kahler_d (complex_ring,l') (phi o h) (psi f))
                      (b j)) =
                   group_sum (FST(kahler_module (complex_ring,l) h)) {k | k < n}
                    (\k. SND(kahler_module (complex_ring,l) h) (h(S k j))
                          (b k))) /\
          curve_place (complex_ring,l) h p0
          ==> (!u. u IN curve_period_lattice l h (tp,src,cmap,cinv) n b
                   ==> RESTRICTION {j | j < n}
                        (\j. vsum {i | i < n} (\i. u i * S i j)) IN
                       curve_period_lattice l h (tp,src,cmap,cinv) n b) /\
              (!D. D IN group_carrier
                         (free_abelian_group
                           {w | curve_place (complex_ring,l) h w}) /\
                   curve_divisor_degree (complex_ring,l) h D = &0
                   ==> RESTRICTION {j | j < n}
                        (\j. curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                              (curve_divisor_pushforward (l,l') psi
                                (curve_divisor_pullback
                                  (complex_ring,l,l') h phi D)) j -
                             vsum {i | i < n}
                              (\i. curve_abel_jacobi_div l h
                                    (tp,src,cmap,cinv) n b p0 D i * S i j)) IN
                       curve_period_lattice l h (tp,src,cmap,cinv) n b)`,
    MAP_EVERY X_GEN_TAC
      [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`; `f:B->C`; `g:B->C`;
        `n:num`; `b:num->(B->B)->bool`; `p0:B->bool`; `S:num->num->complex`]
          THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`; `f:B->C`; `g:B->C`;
        `n:num`; `b:num->(B->B)->bool`; `p0:B->bool`; `S:num->num->complex`]
       an214_part1) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `D:(B->bool)frag` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `l':C ring`; `f:B->C`; `g:B->C`;
        `n:num`; `b:num->(B->B)->bool`; `p0:B->bool`; `S:num->num->complex`;
        `\(D:(B->bool)frag) (j:num).
           curve_abel_jacobi_div (l:B ring) (h:complex->B)
            (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
             cmap:(B->bool)->(B->bool)->complex,
             cinv:(B->bool)->complex->(B->bool))
            (n:num) (b:num->(B->B)->bool) (p0:B->bool)
            (curve_divisor_pushforward (l,l':C ring) (g:B->C)
              (curve_divisor_pullback (complex_ring,l,l') h (f:B->C) D)) j -
           vsum {i | i < n}
            (\i. curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0 D i *
                 (S:num->num->complex) i j)`]
       an215_deg0) THEN
      BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `D:(B->bool)frag`) THEN
      ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO]]);;
