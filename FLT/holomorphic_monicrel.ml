(* ========================================================================= *)
(* Division by a holomorphic function along a monic relation: if U is an     *)
(* open connected set, f, g and c k (k < n) are holomorphic on U, g is not   *)
(* identically 0 on U, and f^n + sum (k < n) c k * g^(n - k) * f^k = 0 on    *)
(* U, then f = g * h on U for some h holomorphic on U (f / g is integral     *)
(* over the holomorphic functions, so it is locally bounded at the           *)
(* isolated zeros of g and extends over them)                                *)
(* (HOLOMORPHIC_DIV_OF_MONIC_REL).                                           *)
(*                                                                           *)
(* The helpers HDM_ are local lets of the main theorem:                      *)
(* a Cauchy root bound, isolated zeros, a limit lemma, the relation          *)
(* divided by g^n, and the local extension of f / g over a zero of g.        *)
(* ========================================================================= *)

needs "Multivariate/cauchy.ml";;

let HOLOMORPHIC_DIV_OF_MONIC_REL =
  let HDM_ROOT_BOUND = prove
   (`!n (b:num->complex) (w:complex).
       w pow n + vsum {k | k < n} (\k. b k * w pow k) = Cx(&0)
       ==> norm w <= max (&1) (sum {k | k < n} (\k. norm(b k)))`,
    (* Multivariate/complex_algebra.ml *)
    ACCEPT_TAC COMPLEX_MONIC_ROOT_BOUND) in
  let HDM_ISOLATED = prove
   (`!(g:complex->complex) U (a:complex).
       open U /\ connected U /\ g holomorphic_on U /\
       (?z. z IN U /\ ~(g z = Cx(&0))) /\ a IN U
       ==> ?r. &0 < r /\ ball(a,r) SUBSET U /\
               !w. w IN ball(a,r) /\ ~(w = a) ==> ~(g w = Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `a:complex` o
      GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)
      THEN
    ASM_CASES_TAC
     `(a:complex) limit_point_of {w | w IN U /\ (g:complex->complex) w =
       Cx(&0)}`
    THENL
     [MP_TAC(ISPECL [`g:complex->complex`; `U:complex->bool`;
                     `{w | w IN U /\ (g:complex->complex) w = Cx(&0)}`;
                     `a:complex`] ANALYTIC_CONTINUATION) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [SIMP_TAC[SUBSET; IN_ELIM_THM];
        DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [LIMPT_APPROACHABLE])
        THEN
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; IN_ELIM_THM; NOT_EXISTS_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `min e d:real` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ball(a:complex,e)` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_BALL THEN REAL_ARITH_TAC;
        X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN `(w:complex) IN U` ASSUME_TAC THENL
         [UNDISCH_TAC `ball(a:complex,e) SUBSET U` THEN
          REWRITE_TAC[SUBSET; IN_BALL] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN
        ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
          ASM_REWRITE_TAC[]]]) in
  let HDM_LIM_EQ = prove
   (`!(f:complex->complex) (g:complex->complex) s (z:complex).
       open s /\ z IN s /\ g continuous (at z) /\
       (!w. w IN s /\ ~(w = z) ==> f w = g w)
       ==> lim (at z) f = g z`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TENDSTO_LIM THEN
    REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN
    MATCH_MP_TAC LIM_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC [`g:complex->complex`; `s:complex->bool`] THEN
    ASM_SIMP_TAC[GSYM CONTINUOUS_AT]) in
  let HDM_DIVREL = prove
   (`!n (b:num->complex) (x:complex) (y:complex).
       ~(y = Cx(&0)) /\
       x pow n + vsum {k | k < n} (\k. b k * y pow (n - k) * x pow k) = Cx(&0)
       ==> (x / y) pow n + vsum {k | k < n} (\k. b k * (x / y) pow k) =
           Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!w. (y:complex) pow n *
          (w pow n + vsum {k | k < n} (\k. (b:num->complex) k * w pow k)) =
          (w * y) pow n +
          vsum {k | k < n} (\k. b k * y pow (n - k) * (w * y) pow k)`
    (MP_TAC o SPEC `x / y:complex`) THENL
     [GEN_TAC THEN REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN BINOP_TAC THENL
       [REWRITE_TAC[COMPLEX_POW_MUL] THEN CONV_TAC COMPLEX_RING;
        SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
        MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(n:num) = (n - k) + k`
         (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th])
        THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_MUL] THEN CONV_TAC
          COMPLEX_RING];
      ASM_SIMP_TAC[COMPLEX_DIV_RMUL; COMPLEX_ENTIRE; COMPLEX_POW_EQ_0]]) in
  let HDM_LOCAL = prove
   (`!U (f:complex->complex) (g:complex->complex) (c:num->complex->complex) n
      (a:complex) r.
       open U /\ f holomorphic_on U /\ g holomorphic_on U /\
       (!k. k < n ==> c k holomorphic_on U) /\
       (!z. z IN U
            ==> f z pow n +
                vsum {k | k < n} (\k. c k z * g z pow (n - k) * f z pow k) =
                Cx(&0)) /\
       a IN U /\ &0 < r /\ ball(a,r) SUBSET U /\
       (!w. w IN ball(a,r) /\ ~(w = a) ==> ~(g w = Cx(&0)))
       ==> ?h. h holomorphic_on ball(a,r) /\
               !w. w IN ball(a,r) DELETE a ==> h w = f w / g w`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "rel") STRIP_ASSUME_TAC))))) THEN
    MP_TAC(ISPECL [`\w. (f:complex->complex) w / g w`; `a:complex`;
                   `ball(a:complex,r)`] HOLOMORPHIC_ON_EXTEND_BOUNDED) THEN
    ANTS_TAC THENL
     [SIMP_TAC[INTERIOR_OPEN; OPEN_BALL; CENTRE_IN_BALL] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      SUBGOAL_THEN `ball(a:complex,r) DELETE a SUBSET U` ASSUME_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ball(a:complex,r)` THEN
        ASM_REWRITE_TAC[DELETE_SUBSET];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
        EXISTS_TAC `U:complex->bool` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
        EXISTS_TAC `U:complex->bool` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_DELETE] THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC] THEN
    ASM_CASES_TAC `(n:num) = 0` THENL
     [REMOVE_THEN "rel" (MP_TAC o SPEC `a:complex`) THEN
      ASM_REWRITE_TAC[complex_pow; LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0;
                      COMPLEX_ADD_RID; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
      ALL_TAC] THEN
    EXISTS_TAC
     `max (&1) (sum {k:num | k < n}
                    (\k. norm((c:num->complex->complex) k a) + &1))` THEN
    SUBGOAL_THEN
     `eventually (\z. !k. k IN {k | k < n}
                          ==> dist((c:num->complex->complex) k z,c k a) < &1)
                 (at a)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`at (a:complex)`;
                     `\k z. dist((c:num->complex->complex) k z,c k a) < &1`;
                     `{k:num | k < n}`] EVENTUALLY_FORALL) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN ANTS_TAC THENL
       [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
        EXISTS_TAC `0:num` THEN ASM_ARITH_TAC;
        DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `((c:num->complex->complex) k --> c k a) (at a)` MP_TAC THENL
       [REWRITE_TAC[GSYM CONTINUOUS_AT] THEN
        SUBGOAL_THEN `(c:num->complex->complex) k continuous_on U` MP_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN ASM_SIMP_TAC[];
          ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT]];
        REWRITE_TAC[tendsto] THEN DISCH_THEN(MP_TAC o SPEC `&1:real`) THEN
        REWRITE_TAC[REAL_LT_01]];
      ALL_TAC] THEN
    SUBGOAL_THEN `eventually (\z. z IN ball(a:complex,r) /\ ~(z = a)) (at a)`
    ASSUME_TAC THENL
     [REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `r:real` THEN
      ASM_REWRITE_TAC[IN_BALL] THEN REPEAT STRIP_TAC THENL
       [ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `&0 < dist(x:complex,a)` THEN
        ASM_REWRITE_TAC[DIST_REFL; REAL_LT_REFL]];
      ALL_TAC] THEN
    MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC `\z. (!k. k IN {k | k < n}
                         ==> dist((c:num->complex->complex) k z,c k a) < &1) /\
                    z IN ball(a:complex,r) /\ ~(z = a)` THEN
    CONJ_TAC THENL
     [ALL_TAC; ONCE_REWRITE_TAC[EVENTUALLY_AND] THEN ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `z:complex` THEN BETA_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:complex) IN U` ASSUME_TAC THENL
     [UNDISCH_TAC `ball(a:complex,r) SUBSET U` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((g:complex->complex) z = Cx(&0))` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`n:num`; `\k. (c:num->complex->complex) k z`;
       `(f:complex->complex) z`; `(g:complex->complex) z`] HDM_DIVREL)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "rel" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP HDM_ROOT_BOUND) THEN
    MATCH_MP_TAC(REAL_ARITH
     `(s1:real) <= s2 ==> x <= max (&1) s1 ==> x <= max (&1) s2`) THEN
    MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; dist] THEN
    MP_TAC(ISPECL [`(c:num->complex->complex) k z`;
                   `(c:num->complex->complex) k a`] NORM_TRIANGLE_SUB) THEN
    REAL_ARITH_TAC) in
  prove
   (`!U (f:complex->complex) (g:complex->complex) (c:num->complex->complex) n.
      open U /\ connected U /\ f holomorphic_on U /\ g holomorphic_on U /\
      (?z. z IN U /\ ~(g z = Cx(&0))) /\
      (!k. k < n ==> c k holomorphic_on U) /\
      (!z. z IN U
           ==> f z pow n +
               vsum {k | k < n} (\k. c k z * g z pow (n - k) * f z pow k) =
               Cx(&0))
      ==> ?h. h holomorphic_on U /\ !z. z IN U ==> f z = g z * h z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x. x IN U ==> (f:complex->complex) continuous (at x) /\
                     (g:complex->complex) continuous (at x)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:complex->complex`; `U:complex->bool`]
        CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
      MP_TAC(ISPECL [`g:complex->complex`; `U:complex->bool`]
        CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. a IN U
          ==> ?r (h:complex->complex).
                &0 < r /\ ball(a,r) SUBSET U /\ h holomorphic_on ball(a,r) /\
                (!w. w IN ball(a,r)
                     ==> lim (at w) (\x. (f:complex->complex) x / g x) = h w) /\
                f a = g a * h a`
    ASSUME_TAC THENL
     [X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`g:complex->complex`; `U:complex->bool`; `a:complex`]
        HDM_ISOLATED) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:complex` THEN ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)] THEN
      MP_TAC(ISPECL [`U:complex->bool`; `f:complex->complex`;
                     `g:complex->complex`; `c:num->complex->complex`; `n:num`;
                     `a:complex`; `r:real`] HDM_LOCAL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`r:real`; `h:complex->complex`] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `!w. w IN ball(a,r) ==> (h:complex->complex) continuous (at
        w)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`h:complex->complex`; `ball(a:complex,r)`]
          CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; OPEN_BALL];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN MATCH_MP_TAC HDM_LIM_EQ THEN
        ASM_SIMP_TAC[] THEN ASM_CASES_TAC `w:complex = a` THENL
         [EXISTS_TAC `ball(a:complex,r)` THEN ASM_REWRITE_TAC[OPEN_BALL] THEN
          X_GEN_TAC `x:complex` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_DELETE];
          EXISTS_TAC `ball(a:complex,r) DELETE a` THEN
          ASM_SIMP_TAC[OPEN_DELETE; OPEN_BALL; IN_DELETE] THEN
          X_GEN_TAC `x:complex` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_DELETE]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`f:complex->complex`; `\x. (g:complex->complex) x * h x`;
                     `ball(a:complex,r)`; `a:complex`] HDM_LIM_EQ) THEN
      MP_TAC(ISPECL [`f:complex->complex`; `f:complex->complex`;
                     `ball(a:complex,r)`; `a:complex`] HDM_LIM_EQ) THEN
      ASM_SIMP_TAC[OPEN_BALL; CENTRE_IN_BALL] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN ASM_SIMP_TAC[CENTRE_IN_BALL];
        X_GEN_TAC `x:complex` THEN STRIP_TAC THEN
        SUBGOAL_THEN `(h:complex->complex) x = f x / g x` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_DELETE];
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC COMPLEX_DIV_LMUL THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    EXISTS_TAC `\w. lim (at w) (\x. (f:complex->complex) x / g x)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN] THEN X_GEN_TAC `a:complex` THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `a:complex`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `h:complex->complex`
        STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL [`h:complex->complex`; `ball(a:complex,r)`]
        HOLOMORPHIC_ON_OPEN) THEN
      ASM_REWRITE_TAC[OPEN_BALL] THEN
      DISCH_THEN(MP_TAC o SPEC `a:complex`) THEN
      ASM_REWRITE_TAC[CENTRE_IN_BALL] THEN
      DISCH_THEN(X_CHOOSE_TAC `h':complex`) THEN EXISTS_TAC `h':complex` THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT THEN
      MAP_EVERY EXISTS_TAC [`h:complex->complex`; `r:real`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_BALL] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `a:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `a:complex`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `h:complex->complex`
        STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[CENTRE_IN_BALL]]);;
