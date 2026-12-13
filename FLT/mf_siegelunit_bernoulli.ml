(* ========================================================================= *)
(* Sums of the level-N Bernoulli weight along a residue progression and      *)
(* with the totient weights of a dilation.                                   *)
(*                                                                           *)
(* SIEGEL_UNIT_SUM_LEVEL_BERNOULLI_WEIGHT_ADD_MUL:                           *)
(* for N <> 0 and integers                                                   *)
(* p, r, with x(s) = (p + s r) rem N, the sum over s = 0..N-1 of             *)
(* 6 x(s)^2 - 6 N x(s) + N^2 is N (6 p0^2 - 6 g p0 + g^2), where             *)
(* g = gcd(r,N) and p0 = p rem g. Proof: with N = g m, r = g r' and          *)
(* p = q g + p0, x(s) = p0 + g ((q + s r') rem m); the summand has           *)
(* period m in s, and s -> (q + s r') rem m permutes 0..m-1 since r' is      *)
(* coprime to m; so the sum is g times the closed-form sum of the            *)
(* quadratic over p0 + g j, j = 0..m-1. Local helpers: isum_bt_aux,          *)
(* isum_periodic, rem_progression, isum_affine_unit.                         *)
(* SIEGEL_UNIT_SUM_TOTIENT_MUL_LEVEL_BERNOULLI_WEIGHT_DILATE_EQ_ZERO:        *)
(* for N <> 0 and s not divisible by N, the sum over                         *)
(* r = 0..N-1 of (N / g) phi(g) (6 x^2 - 6 N x + N^2) with g = gcd(r,N)      *)
(* and x = (s r) MOD N is 0. Proof: (N / g) phi(g) is the sum over a | N,    *)
(* a | r of mobius(a) (N / a); for a | N the sum over the multiples          *)
(* r = a j is a^2 (N / a) gcd(s,N/a)^2 by the first theorem with p = 0; and  *)
(* the sum over a | N of mobius(a) gcd(s,N/a)^2 is 0 by Moebius inversion    *)
(* (gcd(s,b)^2 is the sum over d | b, d | s of the Jordan totient J2(d)).    *)
(* Local helpers: divides_pair_mul, divides_pair_div, mobius_converse,       *)
(* divisorsum_gcd_sq, mobius_gcd_sq_zero, div_divisor_mul, mobius_phi_sum,   *)
(* weight_mobius_sum, bt_sum_mul_mod, bt_sum_divisor.                        *)
(* SIEGEL_UNIT_MEM_SPAN_LEVEL_BERNOULLI_WEIGHT_DILATE_IFF_EVEN:              *)
(* for N <> 0, a rational-valued f on 0..N-1 is a rational                   *)
(* combination of the functions r -> w((s r) MOD N), s < N, with             *)
(* w(t) = 6 t^2 - 6 N t + N^2, iff f((N - r) MOD N) = f(r) for r < N.        *)
(* Proof (elementary): the cosine transform of w is positive, so the even    *)
(* part of the system is injective; rationality by a homogeneous linear      *)
(* system with more unknowns than equations. Local helpers: sbw_cossum,      *)
(* sbw_int, sbw_inv, sbw_hatw, sbw_weven, sbw_cosmod, sbw_hwpos,             *)
(* sbw_hwfacts, sbw_wexp, sbw_e1, sbw_dom, sbw_inj3, sbw_inj, sbw_homog,     *)
(* sbw_negmod, sbw_tev.                                                      *)
(* The file needs Library/floor.ml, Multivariate/transcendentals.ml,         *)
(* Library/isum.ml and Library/multiplicative.ml.                            *)
(* ========================================================================= *)

needs "Library/floor.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Library/isum.ml";;
needs "Library/multiplicative.ml";;

let SIEGEL_UNIT_SUM_LEVEL_BERNOULLI_WEIGHT_ADD_MUL =
  let isum_bt_aux = prove
   (`!(N:int) (p0:int) (g:int) n.
       isum (0..n)
         (\j. &6 * (p0 + g * &j) pow 2 - &6 * N * (p0 + g * &j) + N pow 2) =
       &(n + 1) * (&6 * p0 pow 2 - &6 * N * p0 + N pow 2) +
       &6 * g * p0 * &n * &(n + 1) +
       g pow 2 * &n * &(n + 1) * (&2 * &n + &1) -
       &3 * N * g * &n * &(n + 1)`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_SUC] THEN
    CONV_TAC INT_RING) in
  let isum_periodic = prove
   (`!(f:num->int) m. ~(m = 0) /\ (!n. f (n + m) = f n)
       ==> !g. isum (0..g * m + (m - 1)) f = &(g + 1) * isum (0..m - 1) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!k i. (f:num->int) (i + k * m) = f i` ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
      ASM_REWRITE_TAC[ADD_ASSOC]; ALL_TAC] THEN
    INDUCT_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; INT_MUL_LID]; ALL_TAC] THEN
    SUBGOAL_THEN `SUC g * m + (m - 1) = (g * m + (m - 1)) + m` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:num->int`; `0`; `(g:num) * m + (m - 1)`; `m:num`]
      ISUM_ADD_SPLIT) THEN
    REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `isum ((g * m + (m - 1)) + 1..(g * m + (m - 1)) + m) f =
                  isum (0..m - 1) (f:num->int)` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`((g:num) + 1) * m`; `f:num->int`; `0`; `m - 1`]
        ISUM_OFFSET) THEN
      SUBGOAL_THEN `0 + ((g:num) + 1) * m = (g * m + (m - 1)) + 1 /\
                    (m - 1) + (g + 1) * m = (g * m + (m - 1)) + m`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    REWRITE_TAC[ADD1; GSYM INT_OF_NUM_ADD] THEN CONV_TAC INT_RING) in
  let rem_progression = prove
   (`!p0 g k (m:num). &0 <= p0 /\ p0 < g /\ ~(m = 0)
       ==> (p0 + g * k) rem (g * &m) = p0 + g * (k rem &m)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:int`; `&m:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN
    ABBREV_TAC `q = k div &m` THEN ABBREV_TAC `x = k rem &m` THEN
    STRIP_TAC THEN REWRITE_TAC[INT_REM_UNIQUE] THEN CONJ_TAC THENL
     [DISJ2_TAC THEN
      SUBGOAL_THEN `&0 <= (g:int) * (x:int) /\ &0 <= g * (&m - &1 - x)`
       MP_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `abs((g:int) * &m) = g * &m` SUBST1_TAC THENL
       [REWRITE_TAC[INT_ABS_MUL; INT_ABS_NUM] THEN AP_THM_TAC THEN
        AP_TERM_TAC THEN ASM_INT_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[INT_SUB_LDISTRIB; INT_MUL_RID] THEN ASM_INT_ARITH_TAC;
      UNDISCH_TAC `k:int = q * &m + x` THEN CONV_TAC INTEGER_RULE]) in
  let isum_affine_unit = prove
   (`!(ff:int->int) c u m. coprime(u,&m) /\ ~(m = 0)
       ==> isum (0..m - 1) (\n. ff ((c + &n * u) rem &m)) =
           isum (0..m - 1) (\n. ff (&n))`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `pp = \n:num. num_of_int((c + &n * u) rem &m)` THEN
    SUBGOAL_THEN `!n:num. &(pp n):int = (c + &n * u) rem &m` ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "pp" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `!n:num. (pp:num->num) n < (m:num)` ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`c + &n * u:int`; `&m:int`] INT_DIVISION) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!x y. x IN 0..m-1 /\ y IN 0..m-1 /\ (pp:num->num) x = pp y
                        ==> x = y` ASSUME_TAC THENL
     [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `int_of_num`) THEN
      ASM_REWRITE_TAC[INT_REM_EQ] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(&x:int == &y) (mod &m)` MP_TAC THENL
       [UNDISCH_TAC `(c + &x * u == c + &y * u) (mod (&m:int))` THEN
        UNDISCH_TAC `coprime(u:int,&m)` THEN CONV_TAC INTEGER_RULE;
        ALL_TAC] THEN
      DISCH_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&m:int` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(&x:int) < &m /\ (&y:int) < &m` MP_TAC THENL
       [REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `x:num` INT_POS) THEN MP_TAC(SPEC `y:num` INT_POS) THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`0..m-1`; `pp:num->num`] SURJECTIVE_IFF_INJECTIVE) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; SUBSET; FORALL_IN_IMAGE] THEN
    SUBGOAL_THEN `!n. n IN 0..m-1 ==> (pp:num->num) n IN 0..m-1`
     ASSUME_TAC THENL
     [REWRITE_TAC[IN_NUMSEG; LE_0] THEN
      ASM_MESON_TAC[ARITH_RULE `~((m:num) = 0) /\ p < m ==> p <= m - 1`];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\n:num. (ff:int->int) (&n)`; `pp:num->num`; `0..m-1`]
      ISUM_BIJECTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[o_DEF]) in
  prove
   (`!(N:num) (p:int) (r:int).
          ~(N = 0)
          ==> isum (0..N-1)
                (\s. &6 * ((p + &s * r) rem &N) pow 2 -
                     &6 * &N * ((p + &s * r) rem &N) + &N pow 2) =
              &N * (&6 * (p rem gcd(r,&N)) pow 2 -
                    &6 * gcd(r,&N) * (p rem gcd(r,&N)) + gcd(r,&N) pow 2)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `g = gcd(r:int,&N)` THEN
    SUBGOAL_THEN `&0 < (g:int)` ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN
      REWRITE_TAC[INT_LT_LE; INTEGER_RULE `!a b:int. &0 <= gcd(a,b)`] THEN
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ;
        INTEGER_RULE `!a b:int. gcd(a,b) = &0 <=> a = &0 /\ b = &0`];
      ALL_TAC] THEN
    SUBGOAL_THEN `?G:num. &G = (g:int)` STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `num_of_int g` THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
      ASM_INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `?r' m. r = (g:int) * r' /\ &N:int = g * &m`
     STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:int`; `&N:int`] (INTEGER_RULE
        `!a b:int. gcd(a,b) divides a /\ gcd(a,b) divides b`)) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[int_divides] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `r':int`)
        (X_CHOOSE_TAC `kk:int`)) THEN
      EXISTS_TAC `r':int` THEN EXISTS_TAC `num_of_int kk` THEN
      ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP (CONJUNCT1 INT_LE_MUL_EQ)) THEN
      DISCH_THEN(fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
      UNDISCH_TAC `&N:int = g * kk` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[INT_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN `coprime(r':int,&m)` ASSUME_TAC THENL
     [MATCH_MP_TAC(INTEGER_RULE
       `!r n g r' m:int. gcd(r,n) = g /\ ~(g = &0) /\ r = g * r' /\
                         n = g * m ==> coprime(r',m)`) THEN
      MAP_EVERY EXISTS_TAC [`r:int`; `&N:int`; `g:int`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~((m:num) = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `&N:int = g * &m` THEN
      ASM_REWRITE_TAC[INT_MUL_RZERO; INT_OF_NUM_EQ]; ALL_TAC] THEN
    MP_TAC(SPECL [`p:int`; `g:int`] INT_DIVISION) THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `abs(g:int) = g` SUBST1_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `q = p div g` THEN ABBREV_TAC `p0 = p rem g` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!s:num. (p + &s * r) rem (&N:int) = p0 + g * ((q + &s * r') rem &m)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(p0 + g * (q + &s * r')) rem (g * &m)` THEN CONJ_TAC THENL
       [UNDISCH_TAC `&N:int = g * &m` THEN DISCH_THEN SUBST1_TAC THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN
        MAP_EVERY UNDISCH_TAC [`p:int = q * g + p0`; `r:int = g * r'`] THEN
        CONV_TAC INT_RING;
        MATCH_MP_TAC rem_progression THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(N:num) = G * m` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?k. G = k + 1` (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `(G:num) - 1` THEN
      SUBGOAL_THEN `~((G:num) = 0)` MP_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `&0 < (g:int)` THEN
        UNDISCH_TAC `&G:int = g` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
        ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(N:num) - 1 = k * m + (m - 1)` SUBST1_TAC THENL
     [UNDISCH_TAC `(N:num) = (k + 1) * m` THEN UNDISCH_TAC `~((m:num) = 0)` THEN
      REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\s:num. &6 * (p0 + g * ((q + &s * r') rem &m)) pow 2 -
               &6 * &N * (p0 + g * ((q + &s * r') rem &m)) + &N pow 2`;
      `m:num`] isum_periodic) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(q + &(n + m) * r') rem &m = (q + &n * r') rem (&m:int)`
       (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[INT_REM_EQ; GSYM INT_OF_NUM_ADD] THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`\y:int. &6 * (p0 + g * y) pow 2 - &6 * &N * (p0 + g * y) + &N pow 2`;
      `q:int`; `r':int`; `m:num`] isum_affine_unit) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[isum_bt_aux] THEN
    SUBGOAL_THEN `(m:num) - 1 + 1 = m` SUBST1_TAC THENL
     [UNDISCH_TAC `~((m:num) = 0)` THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&(m - 1):int = &m - &1` SUBST1_TAC THENL
     [REWRITE_TAC[INT_ARITH `x:int = y - &1 <=> x + &1 = y`;
                  INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
      UNDISCH_TAC `~((m:num) = 0)` THEN ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&(k + 1):int = g` THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `&N:int = g * &m` THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC INT_RING);;

let SIEGEL_UNIT_SUM_TOTIENT_MUL_LEVEL_BERNOULLI_WEIGHT_DILATE_EQ_ZERO =
  let divides_pair_mul = prove
   (`!n a b. ~(n = 0) /\ a divides n /\ b divides n DIV a
             ==> (a * b) divides n /\ b divides (a * b) /\ (a * b) DIV b = a /\
                 ~(b = 0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(a = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[DIVIDES_ZERO]) THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `(a:num) divides n` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num` SUBST_ALL_TAC) THEN
    UNDISCH_TAC `b divides (a * c) DIV a` THEN ASM_SIMP_TAC[DIV_MULT] THEN
    REWRITE_TAC[divides] THEN
     DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `~(b = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(a * b * d = 0)` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `d:num` THEN ARITH_TAC;
      EXISTS_TAC `a:num` THEN ARITH_TAC;
      SUBGOAL_THEN `(a:num) * b = b * a` SUBST1_TAC THENL
       [ARITH_TAC; ASM_SIMP_TAC[DIV_MULT]]]) in
  let divides_pair_div = prove
   (`!n a b. ~(n = 0) /\ a divides n /\ b divides a
             ==> (a DIV b) divides n /\ b divides n DIV (a DIV b) /\
                 (a DIV b) * b = a`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `(b:num) divides a` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num` SUBST_ALL_TAC) THEN
    UNDISCH_TAC `((b:num) * c) divides n` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `~(b = 0) /\ ~(c = 0)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THEN UNDISCH_TAC `~((b * c) * m = 0)` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES];
      ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    SUBGOAL_THEN `((b:num) * c) * m = c * (b * m)` SUBST1_TAC THENL
     [ARITH_TAC; ASM_SIMP_TAC[DIV_MULT]] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `(b:num) * m` THEN ARITH_TAC;
      EXISTS_TAC `m:num` THEN ARITH_TAC;
      ARITH_TAC]) in
  let mobius_converse = prove
   (`!(f:num->real) (g:num->real).
       (!n. 1 <= n ==> f n = sum {d | d divides n} (\d. mobius d * g(n DIV d)))
       ==> !n. 1 <= n ==> sum {d | d divides n} f = g n`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `!d. d divides n ==> ~(d = 0) /\ ~(n DIV d = 0)`
     ASSUME_TAC THENL
     [GEN_TAC THEN ASM_CASES_TAC `d = 0` THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      ASM_SIMP_TAC[LE_1; NOT_LT; DIV_EQ_0];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
     `sum {d | d divides n} (\d. sum {e | e divides d}
            (\e. mobius e * (g:num->real)(d DIV e)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; LE_1]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
     `sum {k | k divides n} (\k. (g:num->real) k *
             sum {e | e divides (n DIV k)} (\e. mobius e))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_LMUL] THEN
      ASM_SIMP_TAC[SUM_SUM_PRODUCT; FINITE_DIVISORS; IN_ELIM_THM] THEN
      MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
      EXISTS_TAC `\(d:num,e:num). (d DIV e,e)` THEN
      EXISTS_TAC `\(k:num,e:num). (k * e,e)` THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
      ASM_SMT_TAC[divides_pair_mul; divides_pair_div; REAL_MUL_SYM];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
     `sum {k | k divides n}
         (\k. (g:num->real) k * (if n DIV k = 1 then &1 else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN
       ASM_SIMP_TAC[IN_ELIM_THM; DIVISORSUM_MOBIUS; LE_1];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
      `sum {n} (\k. (g:num->real) k * (if n DIV k = 1 then &1 else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUPERSET THEN
      SIMP_TAC[SUBSET; IN_SING; IN_ELIM_THM; DIVIDES_REFL] THEN
      X_GEN_TAC `d:num` THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES; REAL_MUL_RZERO];
      ASM_SIMP_TAC[SUM_SING; DIV_REFL; REAL_MUL_RID]]) in
  let divisorsum_gcd_sq = prove
   (`!(s:num) (b:num).
          1 <= b
          ==> sum {d | d divides b}
                (\d. if d divides s
                     then sum {e | e divides d}
                             (\e. mobius e * &((d DIV e) EXP 2))
                     else &0) = &(gcd(s,b) EXP 2)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\d. sum {e | e divides d} (\e. mobius e * &((d DIV e) EXP 2))`;
      `\n:num. &(n EXP 2):real`] mobius_converse) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `gcd(s:num,b)`) THEN ANTS_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; GCD_ZERO] THEN
       ASM_ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; DIVIDES_GCD] THEN MESON_TAC[]) in
  let mobius_gcd_sq_zero = prove
   (`!(N:num) (s:num).
          1 <= N /\ ~(N divides s)
          ==> sum {a | a divides N} (\a. mobius a * &(gcd(s,N DIV a) EXP 2)) =
              &0`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\d. if d divides (s:num)
           then sum {e | e divides d} (\e. mobius e * &((d DIV e) EXP 2))
           else &0`;
      `\b:num. &(gcd(s:num,b) EXP 2):real`] MOBIUS_INVERSION) THEN
    REWRITE_TAC[] THEN
     ANTS_TAC THENL [SIMP_TAC[divisorsum_gcd_sq]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `N:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)) in
  let div_divisor_mul = prove
   (`!N g a. ~(N = 0) /\ g divides N /\ a divides g
             ==> N DIV a = (N DIV g) * (g DIV a)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:num` SUBST_ALL_TAC)
                               (X_CHOOSE_THEN `v:num` SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN `~(a = 0) /\ ~(v = 0)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THEN UNDISCH_TAC `~((a * v) * u = 0)` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(a * v = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    SUBGOAL_THEN `((a:num) * v) * u = a * (v * u)` SUBST1_TAC THENL
     [ARITH_TAC; ASM_SIMP_TAC[DIV_MULT]] THEN
    ARITH_TAC) in
  let mobius_phi_sum = prove
   (`!n. 1 <= n
         ==> sum {d | d divides n} (\d. mobius d * &(n DIV d)) = &(phi n)`,
    MP_TAC(ISPECL [`\d:num. &(phi d):real`;
                   `\n:num. (&n:real)`] MOBIUS_INVERSION) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUM; FINITE_DIVISORS; LE_1; ETA_AX;
                   PHI_DIVISORSUM; REWRITE_RULE[ETA_AX] PHI_DIVISORSUM];
      MESON_TAC[]]) in
  let weight_mobius_sum = prove
   (`!(N:num) (r:num).
          1 <= N
          ==> &((N DIV gcd(r,N)) * phi(gcd(r,N))) =
              sum {a | a divides N}
                (\a. if a divides r then mobius a * &(N DIV a) else &0)`,
    REPEAT STRIP_TAC THEN ABBREV_TAC `g = gcd(r:num,N)` THEN
    SUBGOAL_THEN `~(g = 0) /\ g divides N` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN REWRITE_TAC[GCD_ZERO; GCD] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
    SUBGOAL_THEN
      `{x | x IN {a | a divides N} /\ x divides r} = {a | a divides (g:num)}`
    SUBST1_TAC THENL
     [EXPAND_TAC "g" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; DIVIDES_GCD] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_MUL; GSYM mobius_phi_sum; LE_1] THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `g:num`; `a:num`] div_divisor_mul) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    REAL_ARITH_TAC) in
  let bt_sum_mul_mod = prove
   (`!(L:num) (s:num).
          ~(L = 0)
          ==> sum (0..L-1)
                (\j. &6 * &((j * s) MOD L) pow 2 - &6 * &L * &((j * s) MOD L) +
                     &L pow 2) = &L * &(gcd(s,L) EXP 2)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`L:num`; `&0:int`; `&s:int`]
      SIEGEL_UNIT_SUM_LEVEL_BERNOULLI_WEIGHT_ADD_MUL) THEN
    ASM_REWRITE_TAC[INT_ADD_LID; INT_OF_NUM_MUL; GSYM NUM_GCD; INT_OF_NUM_REM;
                    MOD_0] THEN
    REWRITE_TAC[int_eq; int_isum; int_of_num_th; int_mul_th; int_sub_th;
                int_add_th; int_pow_th] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC) in
  let bt_sum_divisor = prove
   (`!(N:num) (a:num) (s:num).
          ~(N = 0) /\ a divides N
          ==> sum (0..N-1)
                (\r. if a divides r
                     then &6 * &((s * r) MOD N) pow 2 -
                          &6 * &N * &((s * r) MOD N) + &N pow 2
                     else &0) =
              &(a EXP 2) * &(N DIV a) * &(gcd(s,N DIV a) EXP 2)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `L:num` SUBST_ALL_TAC o REWRITE_RULE[divides])) THEN
    SUBGOAL_THEN `~(a = 0) /\ ~(L = 0)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~(a * L = 0)` THEN REWRITE_TAC[MULT_EQ_0] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
    SUBGOAL_THEN `{r | r IN 0..a * L - 1 /\ a divides r} =
                  IMAGE (\j. a * j) (0..L-1)` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; divides] THEN
      X_GEN_TAC `r:num` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC)) THEN
        EXISTS_TAC `j:num` THEN REWRITE_TAC[LE_0] THEN
        SUBGOAL_THEN `(a:num) * j < a * L` MP_TAC THENL
         [UNDISCH_TAC `~(a * L = 0)` THEN
           UNDISCH_TAC `0 <= a * j /\ a * j <= a * L - 1` THEN
          ARITH_TAC;
          ASM_REWRITE_TAC[LT_MULT_LCANCEL] THEN ARITH_TAC];
        DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[LE_0] THEN CONJ_TAC THENL
         [SUBGOAL_THEN `(a:num) * j < a * L` MP_TAC THENL
           [ASM_REWRITE_TAC[LT_MULT_LCANCEL] THEN ASM_ARITH_TAC; ARITH_TAC];
          EXISTS_TAC `j:num` THEN REWRITE_TAC[]]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_IMAGE; EQ_MULT_LCANCEL] THEN REWRITE_TAC[o_DEF] THEN
    SUBGOAL_THEN `!j. (s * a * j) MOD (a * L) = a * ((j * s) MOD L)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN SUBGOAL_THEN `(s:num) * a * j = a * (j * s)` SUBST1_TAC THENL
       [ARITH_TAC; ASM_SIMP_TAC[MOD_MULT2; MULT_EQ_0]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L:num`; `s:num`] bt_sum_mul_mod) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    REAL_ARITH_TAC) in
  prove
   (`!(N:num) (s:num).
          ~(N = 0) /\ ~(N divides s)
          ==> isum (0..N-1)
                (\r:num. &((N DIV gcd(r,N)) * phi(gcd(r,N))) *
                         (&6 * &((s * r) MOD N) pow 2 -
                          &6 * &N * &((s * r) MOD N) + &N pow 2)) = &0`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[int_eq; int_isum; int_of_num_th; int_mul_th; int_sub_th;
                int_add_th; int_pow_th] THEN
    ASM_SIMP_TAC[weight_mobius_sum; LE_1] THEN REWRITE_TAC[GSYM SUM_RMUL] THEN
    MP_TAC(ISPECL
     [`\r a. (if a divides r then mobius a * &(N DIV a) else &0) *
             (&6 * &((s * r) MOD N) pow 2 - &6 * &N * &((s * r) MOD N) +
              &N pow 2)`;
      `0..N-1`; `{a | a divides (N:num)}`] SUM_SWAP) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; FINITE_DIVISORS] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
     `sum {a | a divides N}
          (\a. &N pow 2 * mobius a * &(gcd(s,N DIV a) EXP 2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `a:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      REWRITE_TAC[prove
       (`!p x y. (if p then x else &0:real) * y = x * (if p then y else &0)`,
        REPEAT GEN_TAC THEN COND_CASES_TAC THEN REAL_ARITH_TAC)] THEN
      REWRITE_TAC[SUM_LMUL] THEN ASM_SIMP_TAC[bt_sum_divisor] THEN
      SUBGOAL_THEN `&N:real = &(N DIV a) * &a` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN
        ASM_MESON_TAC[DIVIDES_DIV_MULT];
        REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN REAL_ARITH_TAC];
      REWRITE_TAC[SUM_LMUL] THEN
      ASM_SIMP_TAC[mobius_gcd_sq_zero; LE_1; REAL_MUL_RZERO]]);;

(* For N <> 0, a rational-valued f on Z/N is in the Q-span                  *)
(*     of the functions r |-> 6 ((s r) mod N)^2 - 6 N ((s r) mod N) + N^2   *)
(*     (s in Z/N) iff f is even (f(-r) = f(r)).                              *)
(*     Proof (elementary): the cosine transform hat w of                     *)
(*     w(t) = 6 t^2 - 6 N t + N^2 has hat w(j) (2 - 2 cos(2 pi j / N)) =     *)
(*     12 N, so hat w > 0 and the even part of the system is injective       *)
(*     (dominance at the maximum of the transform); rationality by a         *)
(*     homogeneous system with more unknowns than equations.                 *)
let SIEGEL_UNIT_MEM_SPAN_LEVEL_BERNOULLI_WEIGHT_DILATE_IFF_EVEN =
  let sbw_cossum = prove
   (`!N a. ~(N = 0) /\ integer a
           ==> sum(0..N-1) (\j. cos(&2 * pi * &j * a / &N)) =
               if integer(a / &N) then &N else &0`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[REAL_ARITH `&2 * pi * &j * a / &N = &j * (&2 * pi * a / &N)`]
      THEN
    COND_CASES_TAC THENL
    [TRANS_TAC EQ_TRANS `sum(0..N-1) (\j. &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      REWRITE_TAC[REAL_ARITH `&j * (&2 * pi * a / &N) = (&2 * pi) * (&j * a /
        &N)`] THEN
      MATCH_MP_TAC COS_INTEGER_2PI THEN
      REWRITE_TAC[REAL_ARITH `&j * a / &N = &j * (a / &N)`] THEN
      ASM_SIMP_TAC[INTEGER_CLOSED];
      REWRITE_TAC[SUM_CONST_NUMSEG] THEN
      ASM_SIMP_TAC[ARITH_RULE `~(N = 0) ==> (N - 1 + 1) - 0 = N`] THEN
      REAL_ARITH_TAC];
     ALL_TAC] THEN
    ABBREV_TAC `x = &2 * pi * a / &N` THEN
    SUBGOAL_THEN `~(sin(x / &2) = &0)` ASSUME_TAC THENL
    [REWRITE_TAC[SIN_EQ_0] THEN DISCH_THEN(X_CHOOSE_THEN `n:real`
      STRIP_ASSUME_TAC) THEN
     UNDISCH_TAC `~integer(a / &N)` THEN REWRITE_TAC[] THEN
     SUBGOAL_THEN `a / &N = n` (fun th -> ASM_REWRITE_TAC[th]) THEN
     SUBGOAL_THEN `pi * (a / &N) = pi * n` MP_TAC THENL
     [UNDISCH_TAC `x / &2 = n * pi` THEN EXPAND_TAC "x" THEN REAL_ARITH_TAC;
      SIMP_TAC[REAL_EQ_MUL_LCANCEL; PI_NZ]];
     ALL_TAC] THEN
    MATCH_MP_TAC(REAL_FIELD `!s t:real. ~(s = &0) /\ &2 * s * t = &0 ==> t =
      &0`) THEN
    EXISTS_TAC `sin(x / &2)` THEN ASM_REWRITE_TAC[GSYM SUM_LMUL] THEN
    TRANS_TAC EQ_TRANS
     `sum(0..N-1) (\j. (\k. sin((&k - &1 / &2) * x)) (j + 1) -
                       (\k. sin((&k - &1 / &2) * x)) j)` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
     REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
     REWRITE_TAC[REAL_ARITH `((&j + &1) - &1 / &2) * x = &j * x + x / &2`;
                 REAL_ARITH `(&j - &1 / &2) * x = &j * x - x / &2`] THEN
     REWRITE_TAC[SIN_ADD; SIN_SUB] THEN REAL_ARITH_TAC;
     REWRITE_TAC[SUM_DIFFS_ALT] THEN
     ASM_SIMP_TAC[LE_0; ARITH_RULE `~(N = 0) ==> N - 1 + 1 = N`] THEN
     SUBGOAL_THEN `(&N - &1 / &2) * x = (&2 * pi) * a - x / &2` SUBST1_TAC THENL
     [EXPAND_TAC "x" THEN UNDISCH_TAC `~(N = 0)` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
     ASM_SIMP_TAC[SIN_SUB; SIN_INTEGER_2PI; COS_INTEGER_2PI] THEN
     REWRITE_TAC[REAL_ARITH `(&0 - &1 / &2) * x = --(x / &2)`; SIN_NEG] THEN
     REAL_ARITH_TAC]) in
  let sbw_int = prove
   (`!N u t. u < N /\ t < N
             ==> (integer((&u - &t) / &N) <=> u = t) /\
                 (integer((&u + &t) / &N) <=> u = (N - t) MOD N)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (&N:real)` ASSUME_TAC THENL
    [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&u < (&N:real) /\ &t < (&N:real)` STRIP_ASSUME_TAC THENL
    [ASM_REWRITE_TAC[REAL_OF_NUM_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `!y. integer y /\ abs y < &1 ==> y = &0` ASSUME_TAC THENL
    [MESON_TAC[REAL_ABS_INTEGER_LEMMA; REAL_NOT_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `u = (N - t) MOD N <=> u + t = 0 \/ u + t = N` SUBST1_TAC THENL
    [ASM_CASES_TAC `t = 0` THENL
     [ASM_SIMP_TAC[SUB_0; MOD_REFL] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[MOD_LT; ARITH_RULE `~(t = 0) /\ t < N ==> N - t < N`] THEN
      ASM_ARITH_TAC];
     ALL_TAC] THEN
    CONJ_TAC THEN EQ_TAC THENL
    [DISCH_TAC THEN
     SUBGOAL_THEN `(&u - &t) / &N = &0` MP_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NUM]
       THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
      MAP_EVERY UNDISCH_TAC [`&u < (&N:real)`; `&t < (&N:real)`] THEN
        REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_DIV_EQ_0; REAL_LT_IMP_NZ] THEN
      REWRITE_TAC[REAL_SUB_0; REAL_OF_NUM_EQ]];
     DISCH_THEN SUBST1_TAC THEN
     REWRITE_TAC[REAL_SUB_REFL; real_div; REAL_MUL_LZERO; INTEGER_CLOSED];
     DISCH_TAC THEN ASM_CASES_TAC `(&u + &t) / &N < &1` THENL
     [DISJ1_TAC THEN
      SUBGOAL_THEN `(&u + &t) / &N = &0` MP_TAC THENL
      [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_ABS_DIV;
        REAL_ABS_NUM] THEN
       ASM_SIMP_TAC[REAL_ARITH `abs(&u + &t) = &u + (&t:real)`];
       ASM_SIMP_TAC[REAL_DIV_EQ_0; REAL_LT_IMP_NZ] THEN
       REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_EQ]];
      DISJ2_TAC THEN
      SUBGOAL_THEN `(&u + &t) / &N - &1 = &0` MP_TAC THENL
      [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[INTEGER_CLOSED] THEN
       MATCH_MP_TAC(REAL_ARITH `~((y:real) < &1) /\ y < &2 ==> abs(y - &1) <
         &1`) THEN
       ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
       MAP_EVERY UNDISCH_TAC [`&u < (&N:real)`; `&t < (&N:real)`] THEN
         REAL_ARITH_TAC;
       ASM_SIMP_TAC[REAL_SUB_0; REAL_EQ_LDIV_EQ; REAL_MUL_LID] THEN
       REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_EQ]]];
     REWRITE_TAC[REAL_OF_NUM_ADD] THEN STRIP_TAC THEN
     ASM_SIMP_TAC[real_div; REAL_MUL_LZERO; REAL_MUL_RINV; REAL_OF_NUM_EQ;
                  INTEGER_CLOSED]]) in
  let sbw_inv = prove
   (`!N (h:num->real) t.
       ~(N = 0) /\ (!t. t < N ==> h((N - t) MOD N) = h t) /\ t < N
       ==> &N * h t =
           sum(0..N-1) (\j. sum(0..N-1) (\u. h u * cos(&2 * pi * &j * &u / &N))
             *
                            cos(&2 * pi * &j * &t / &N))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_RMUL] THEN
    GEN_REWRITE_TAC RAND_CONV [SUM_SWAP_NUMSEG] THEN
    TRANS_TAC EQ_TRANS
     `sum(0..N-1) (\u. (if u = t then &N / &2 * h t else &0) +
                       (if u = (N - t) MOD N then &N / &2 * h t else &0))` THEN
    CONJ_TAC THENL
    [REWRITE_TAC[SUM_ADD_NUMSEG; SUM_DELTA; IN_NUMSEG] THEN
     SUBGOAL_THEN `(N - t) MOD N <= N - 1 /\ t <= N - 1` STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`N - t:num`; `N:num`] MOD_LT_EQ) THEN ASM_ARITH_TAC;
       ALL_TAC] THEN
     ASM_REWRITE_TAC[LE_0] THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!j. (h u * cos(&2 * pi * &j * &u / &N)) * cos(&2 * pi * &j * &t / &N) =
          h u / &2 * (cos(&2 * pi * &j * (&u - &t) / &N) +
                      cos(&2 * pi * &j * (&u + &t) / &N))`
     (fun th -> REWRITE_TAC[th]) THENL
    [GEN_TAC THEN
     REWRITE_TAC[REAL_ARITH `&2 * pi * &j * (&u - &t) / &N =
                             &2 * pi * &j * &u / &N - &2 * pi * &j * &t / &N`;
                 REAL_ARITH `&2 * pi * &j * (&u + &t) / &N =
                             &2 * pi * &j * &u / &N + &2 * pi * &j * &t / &N`]
                               THEN
     REWRITE_TAC[COS_ADD; COS_SUB] THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
    REWRITE_TAC[SUM_LMUL; SUM_ADD_NUMSEG] THEN
    MP_TAC(SPECL [`N:num`; `&u - (&t:real)`] sbw_cossum) THEN
    MP_TAC(SPECL [`N:num`; `&u + (&t:real)`] sbw_cossum) THEN
    ASM_SIMP_TAC[INTEGER_CLOSED] THEN
    MP_TAC(SPECL [`N:num`; `u:num`; `t:num`] sbw_int) THEN
    ASM_SIMP_TAC[ARITH_RULE `u <= N - 1 /\ ~(N = 0) ==> u < N`] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(u:num) = t` THEN ASM_CASES_TAC `u = (N - t) MOD N` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC) in
  let sbw_hatw = prove
   (`!N j. 0 < j /\ j < N
           ==> sum(0..N-1) (\t. (&6 * &t pow 2 - &6 * &N * &t + &N pow 2) *
                                cos(&2 * pi * &j * &t / &N)) *
               (&2 - &2 * cos(&2 * pi * &j / &N)) = &12 * &N`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `&2 * pi * &j * &t / &N = &t * (&2 * pi * &j / &N)`]
      THEN
    ABBREV_TAC `x = &2 * pi * &j / &N` THEN
    SUBGOAL_THEN `cos(&N * x) = &1 /\ sin(&N * x) = &0` STRIP_ASSUME_TAC THENL
    [SUBGOAL_THEN `&N * x = (&2 * pi) * &j` SUBST1_TAC THENL
     [EXPAND_TAC "x" THEN UNDISCH_TAC `~(N = 0)` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD;
      SIMP_TAC[COS_INTEGER_2PI; SIN_INTEGER_2PI; INTEGER_CLOSED]];
     ALL_TAC] THEN
    SUBGOAL_THEN `sum(0..N-1) (\t. cos(&t * x)) = &0` ASSUME_TAC THENL
    [EXPAND_TAC "x" THEN
     REWRITE_TAC[REAL_ARITH `&t * &2 * pi * &j / &N = &2 * pi * &t * &j / &N`]
       THEN
     ASM_SIMP_TAC[sbw_cossum; INTEGER_CLOSED] THEN
     MP_TAC(SPECL [`N:num`; `j:num`; `0`] sbw_int) THEN
     ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_THEN(fun th ->
       REWRITE_TAC[CONJUNCT1 th]) THEN
     ASM_SIMP_TAC[ARITH_RULE `0 < j ==> ~(j = 0)`];
     ALL_TAC] THEN
    SUBGOAL_THEN `cos((&N - &1) * x) = cos x` ASSUME_TAC THENL
    [REWRITE_TAC[REAL_SUB_RDISTRIB; REAL_MUL_LID; COS_SUB] THEN
     ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN `!f:num->real. sum(0..N-1) (\k. f(k + 1)) = sum(0..N-1) f + f
      N - f 0`
     (LABEL_TAC "sh") THENL
    [GEN_TAC THEN MP_TAC(SPECL [`0`; `N - 1`] SUM_DIFFS_ALT) THEN
     ASM_SIMP_TAC[SUM_SUB_NUMSEG; LE_0; ETA_AX;
                  ARITH_RULE `~(N = 0) ==> N - 1 + 1 = N`] THEN
     REAL_ARITH_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN
     `!W:real->real. (!y. W(y - &1) + W(y + &1) = &2 * W y + &12) /\ W(&N) =
       W(&0) /\
          W(&N - &1) - W(-- &1) = --(&12 * &N)
          ==> sum(0..N-1) (\t. W(&t) * cos(&t * x)) * (&2 - &2 * cos x) = &12 *
            &N`
     MP_TAC THENL
    [GEN_TAC THEN STRIP_TAC THEN
     SUBGOAL_THEN
      `sum(0..N-1) (\t. (W:real->real)(&t) * cos((&t + &1) * x)) =
       sum(0..N-1) (\t. W(&t - &1) * cos(&t * x)) + W(&N - &1) - W(-- &1)`
      ASSUME_TAC THENL
     [USE_THEN "sh" (MP_TAC o SPEC `\t. (W:real->real)(&t - &1) * cos(&t * x)`)
       THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ARITH `(&t + &1) - &1 =
        (&t:real)`] THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO; COS_0; REAL_SUB_LZERO; REAL_MUL_RID];
      ALL_TAC] THEN
     SUBGOAL_THEN
      `sum(0..N-1) (\t. (W:real->real)(&t + &1) * cos(&t * x)) =
       sum(0..N-1) (\t. W(&t) * cos((&t - &1) * x)) + W(&0) * cos x - W(&0) *
         cos x`
      ASSUME_TAC THENL
     [USE_THEN "sh" (MP_TAC o SPEC `\t. (W:real->real)(&t) * cos((&t - &1) *
       x)`) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ARITH `(&t + &1) - &1 =
        (&t:real)`] THEN
      ASM_REWRITE_TAC[REAL_SUB_LZERO; REAL_MUL_LNEG; REAL_MUL_LID; COS_NEG];
      ALL_TAC] THEN
     SUBGOAL_THEN
      `sum(0..N-1) (\t. (W:real->real)(&t) * cos((&t + &1) * x)) +
       sum(0..N-1) (\t. W(&t) * cos((&t - &1) * x)) =
       &2 * cos x * sum(0..N-1) (\t. W(&t) * cos(&t * x))`
      ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUM_ADD_NUMSEG; GSYM SUM_LMUL] THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_SUB_RDISTRIB; REAL_MUL_LID;
                  COS_ADD; COS_SUB] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
     SUBGOAL_THEN
      `sum(0..N-1) (\t. (W:real->real)(&t + &1) * cos(&t * x)) +
       sum(0..N-1) (\t. W(&t - &1) * cos(&t * x)) =
       &2 * sum(0..N-1) (\t. W(&t) * cos(&t * x)) +
       &12 * sum(0..N-1) (\t. cos(&t * x))`
      ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUM_ADD_NUMSEG; GSYM SUM_LMUL] THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `(&t:real)`) THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
     ASM_REAL_ARITH_TAC;
     ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `\y:real. &6 * y pow 2 - &6 * &N * y + &N pow 2`)
      THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY GEN_TAC THEN CONV_TAC REAL_RING) in
  let sbw_weven = prove
   (`!N t. t < N
           ==> (&6:real) * &((N - t) MOD N) pow 2 - &6 * &N * &((N - t) MOD N)
             + &N pow 2 =
               &6 * &t pow 2 - &6 * &N * &t + &N pow 2`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `t = 0` THENL
    [ASM_SIMP_TAC[SUB_0; MOD_REFL; ARITH_RULE `t < N ==> ~(N = 0)`];
     ASM_SIMP_TAC[MOD_LT; ARITH_RULE `~(t = 0) /\ t < N ==> N - t < N`] THEN
     ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN CONV_TAC REAL_RING]) in
  let sbw_cosmod = prove
   (`!N j m. ~(N = 0)
             ==> cos(&2 * pi * &j * &(m MOD N) / &N) = cos(&2 * pi * &j * &m /
               &N)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`m:num`; `N:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [th]) (K
        ALL_TAC)) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
    SUBGOAL_THEN
     `&2 * pi * &j * (&(m DIV N) * &N + &(m MOD N)) / &N =
      &2 * pi * &j * &(m MOD N) / &N + (&2 * pi) * (&j * &(m DIV N))`
     SUBST1_TAC THENL
    [UNDISCH_TAC `~(N = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
     CONV_TAC REAL_FIELD;
     SIMP_TAC[COS_ADD; COS_INTEGER_2PI; SIN_INTEGER_2PI; INTEGER_CLOSED] THEN
     REAL_ARITH_TAC]) in
  let sbw_hwpos = prove
   (`!N j. 0 < j /\ j < N
           ==> &0 < &2 - &2 * cos(&2 * pi * &j / &N) /\
               &0 < sum(0..N-1) (\t. (&6 * &t pow 2 - &6 * &N * &t + &N pow 2) *
                                     cos(&2 * pi * &j * &t / &N))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL [`N:num`; `j:num`]
      sbw_hatw) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= &2 - &2 * cos(&2 * pi * &j / &N)` ASSUME_TAC THENL
    [MP_TAC(SPEC `&2 * pi * &j / &N` COS_BOUND) THEN REAL_ARITH_TAC; ALL_TAC]
      THEN
    SUBGOAL_THEN `!a c:real. a * c = &12 * &N /\ &0 <= c ==> &0 < c /\ &0 < a`
     MATCH_MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < a * (c:real)` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[REAL_ARITH `&0 < &12 * x <=> &0 < (x:real)`;
      REAL_OF_NUM_LT] THEN
     ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
    [ASM_SMT_TAC[REAL_MUL_RZERO; REAL_LT_REFL; REAL_LT_LE];
     REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
     MP_TAC(SPECL [`--(a:real)`; `c:real`] REAL_LE_MUL) THEN
       ASM_REAL_ARITH_TAC]) in
  let sbw_hwfacts = prove
   (`!N hw. 3 <= N /\
            (!j. hw j = sum(0..N-1) (\t. (&6 * &t pow 2 - &6 * &N * &t + &N pow
              2) *
                                         cos(&2 * pi * &j * &t / &N)))
            ==> (!j. j < N ==> &0 <= hw j) /\ hw(N - 1) = hw 1 /\
                &N pow 3 < &4 * hw 1 /\ sum(0..N-1) hw = &N pow 3`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hw"))
      THEN
    SUBGOAL_THEN `~(N = 0) /\ &0 < (&N:real)` STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(hw:num->real) 0 = &N` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ARITH `&0 / x = &0`;
      COS_0;
                     REAL_MUL_RID] THEN
     SUBGOAL_THEN
      `!n. sum(0..n) (\t. &6 * &t pow 2 - &6 * &N * &t + &N pow 2) =
           &n * (&n + &1) * (&2 * &n + &1) - &3 * &N * &n * (&n + &1) +
           (&n + &1) * &N pow 2` (fun th -> REWRITE_TAC[th]) THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; GSYM
       REAL_OF_NUM_SUC] THEN
      CONV_TAC REAL_RING;
      ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; ARITH_RULE `~(N = 0) ==> 1 <= N`] THEN
      CONV_TAC REAL_RING];
     ALL_TAC] THEN
    SUBGOAL_THEN `!j. 0 < j /\ j < N ==> &0 < &2 - &2 * cos(&2 * pi * &j / &N)
      /\ &0 < (hw:num->real) j`
     ASSUME_TAC THENL
    [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC sbw_hwpos
      THEN
     ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `sum(0..N-1) hw = &N pow 3` ASSUME_TAC THENL
    [MP_TAC(ISPECL [`N:num`; `\t. (&6:real) * &t pow 2 - &6 * &N * &t + &N pow
      2`; `0`]
                   sbw_inv) THEN
     REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[sbw_weven];
       ASM_ARITH_TAC];
      ALL_TAC] THEN
     REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ARITH `&0 / x = &0`;
       COS_0; REAL_MUL_RID] THEN
     USE_THEN "hw" (fun th -> REWRITE_TAC[GSYM th]) THEN
     REWRITE_TAC[ETA_AX] THEN CONV_TAC REAL_RING;
     ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `1`] sbw_hatw) THEN
    MP_TAC(SPECL [`N:num`; `N - 1`] sbw_hatw) THEN
    ASM_SIMP_TAC[ARITH_RULE `3 <= N ==> 0 < N - 1 /\ N - 1 < N /\ 0 < 1 /\ 1 <
      N`] THEN
    REWRITE_TAC[ARITH_RULE `0 < 1`] THEN
    USE_THEN "hw" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REMOVE_THEN "hw" (K ALL_TAC) THEN
    SUBGOAL_THEN `cos(&2 * pi * &(N - 1) / &N) = cos(&2 * pi * &1 / &N)`
      SUBST1_TAC THENL
    [ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; ARITH_RULE `3 <= N ==> 1 <= N`] THEN
     SUBGOAL_THEN `&2 * pi * (&N - &1) / &N = (&2 * pi) * &1 - &2 * pi * &1 /
       &N`
      SUBST1_TAC THENL
     [UNDISCH_TAC `~(N = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
      CONV_TAC REAL_FIELD;
      SIMP_TAC[COS_SUB; COS_INTEGER_2PI; SIN_INTEGER_2PI; INTEGER_CLOSED] THEN
      REAL_ARITH_TAC];
     ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `c = &2 - &2 * cos(&2 * pi * &1 / &N)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
    [ASM_CASES_TAC `j = 0` THENL
     [ASM_MESON_TAC[REAL_LT_IMP_LE];
      ASM_MESON_TAC[REAL_LT_IMP_LE; ARITH_RULE `~(j = 0) ==> 0 < j`]];
     MATCH_MP_TAC(REAL_FIELD `!a b c k:real. a * c = k /\ b * c = k /\ ~(c =
       &0) ==> a = b`) THEN
     MAP_EVERY EXISTS_TAC [`c:real`; `&12 * (&N:real)`] THEN
     ASM_SIMP_TAC[REAL_LT_IMP_NZ];
     SUBGOAL_THEN `c <= (&2 * pi / &N) pow 2` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN
      MP_TAC(SPEC `pi / &N` COS_DOUBLE_SIN) THEN
      MP_TAC(SPEC `pi / &N` REAL_ABS_SIN_BOUND_LE) THEN
      REWRITE_TAC[REAL_LE_SQUARE_ABS] THEN
      REWRITE_TAC[REAL_ARITH `&2 * pi * &1 / &N = &2 * (pi / &N)`] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
     SUBGOAL_THEN `pi pow 2 < &12` ASSUME_TAC THENL
     [SUBGOAL_THEN `pi * pi < &16 / &5 * pi` MP_TAC THENL
      [MATCH_MP_TAC REAL_LT_RMUL THEN REWRITE_TAC[PI_POS] THEN
       MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC;
       MP_TAC PI_APPROX_32 THEN REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
     SUBGOAL_THEN `&N pow 2 * (c:real) < &48` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&N pow 2 * (&2 * pi / &N)
       pow 2` THEN
      CONJ_TAC THENL
      [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
       SUBGOAL_THEN `&N pow 2 * (&2 * pi / &N) pow 2 = &4 * pi pow 2`
         SUBST1_TAC THENL
       [UNDISCH_TAC `~(N = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
        CONV_TAC REAL_FIELD;
        ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
     MP_TAC(SPECL [`(&N:real) pow 3`; `&4 * (hw:num->real) 1`; `c:real`]
       REAL_LT_RMUL_EQ) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
     SUBGOAL_THEN `&N * (&N pow 2 * (c:real)) < &N * &48` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     ASM_REAL_ARITH_TAC]) in
  let sbw_wexp = prove
   (`!N m. ~(N = 0)
           ==> &N * (&6 * &(m MOD N) pow 2 - &6 * &N * &(m MOD N) + &N pow 2) =
               sum(0..N-1) (\j. sum(0..N-1) (\t. (&6 * &t pow 2 - &6 * &N * &t
                 + &N pow 2) *
                                                 cos(&2 * pi * &j * &t / &N)) *
                                cos(&2 * pi * &j * &m / &N))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `\t. (&6:real) * &t pow 2 - &6 * &N * &t + &N pow
      2`; `m MOD N`]
                  sbw_inv) THEN
    ASM_SIMP_TAC[sbw_weven; MOD_LT_EQ; sbw_cosmod] THEN
    DISCH_THEN(fun th -> ACCEPT_TAC th)) in
  let sbw_e1 = prove
   (`!N (g:num->real) s. ~(N = 0)
       ==> &N * sum(0..N-1) (\r. g r * (&6 * &((s * r) MOD N) pow 2 -
                                        &6 * &N * &((s * r) MOD N) + &N pow 2))
                                          =
           sum(0..N-1) (\j. sum(0..N-1) (\t. (&6 * &t pow 2 - &6 * &N * &t + &N
             pow 2) *
                                             cos(&2 * pi * &j * &t / &N)) *
                            sum(0..N-1) (\r. g r * cos(&2 * pi * &(j * s) * &r
                              / &N)))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
    TRANS_TAC EQ_TRANS
     `sum(0..N-1) (\r. g r *
        sum(0..N-1) (\j. sum(0..N-1) (\t. (&6 * &t pow 2 - &6 * &N * &t + &N
          pow 2) *
                                          cos(&2 * pi * &j * &t / &N)) *
                         cos(&2 * pi * &j * &(s * r) / &N)))` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
     ASM_SIMP_TAC[GSYM sbw_wexp] THEN REAL_ARITH_TAC;
     REWRITE_TAC[GSYM SUM_LMUL] THEN GEN_REWRITE_TAC LAND_CONV
       [SUM_SWAP_NUMSEG] THEN
     MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
     REWRITE_TAC[] THEN
     MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
     REWRITE_TAC[] THEN
     SUBGOAL_THEN `&2 * pi * &(j * s) * &r / &N = &2 * pi * &j * &(s * r) / &N`
      SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC; REAL_ARITH_TAC]])
       in
  let sbw_dom = prove
   (`!N (hw:num->real) (P:num->real) k0.
       3 <= N /\ (!j. j < N ==> &0 <= hw j) /\ hw(N - 1) = hw 1 /\
       &N pow 3 < &4 * hw 1 /\ sum(0..N-1) hw = &N pow 3 /\
       (!k. abs(P k) <= abs(P k0)) /\ P((N - 1) * k0) = P k0 /\
       sum(0..N-1) (\j. hw j * P(j * k0)) = &0
       ==> P k0 = &0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(1 = N - 1)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!f. sum(0..N-1) f = f 1 + f(N - 1) + sum((0..N-1) DIFF {1, N - 1}) f`
     (LABEL_TAC "sp") THENL
    [GEN_TAC THEN MP_TAC(ISPECL [`f:num->real`; `0..N-1`; `{1, N - 1}`]
      SUM_DIFF) THEN
     ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; INSERT_SUBSET; EMPTY_SUBSET; IN_NUMSEG] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
     SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
       NOT_IN_EMPTY] THEN
     ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN
     `&2 * hw 1 * P k0 = --(sum((0..N-1) DIFF {1, N - 1}) (\j. hw j * P(j *
       k0)))`
     ASSUME_TAC THENL
    [UNDISCH_TAC `sum(0..N-1) (\j. hw j * P(j * k0)) = &0` THEN
     USE_THEN "sp" (fun th -> REWRITE_TAC[th]) THEN
     ASM_REWRITE_TAC[MULT_CLAUSES] THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN `sum((0..N-1) DIFF {1, N - 1}) hw = &N pow 3 - &2 * hw 1`
      ASSUME_TAC THENL
    [USE_THEN "sp" (MP_TAC o SPEC `hw:num->real`) THEN
     REWRITE_TAC[ASSUME `sum(0..N-1) hw = &N pow 3`; ASSUME `(hw:num->real)(N -
       1) = hw 1`] THEN
     REAL_ARITH_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN
     `abs(sum((0..N-1) DIFF {1, N - 1}) (\j. hw j * P(j * k0))) <=
      (&N pow 3 - &2 * hw 1) * abs(P k0)`
     ASSUME_TAC THENL
    [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM SUM_RMUL] THEN
     MATCH_MP_TAC SUM_ABS_LE THEN SIMP_TAC[FINITE_DIFF; FINITE_NUMSEG] THEN
     X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_DIFF; IN_NUMSEG] THEN STRIP_TAC THEN
     REWRITE_TAC[REAL_ABS_MUL] THEN
     SUBGOAL_THEN `&0 <= (hw:num->real) j` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
     ASM_SIMP_TAC[REAL_ARITH `&0 <= (x:real) ==> abs x = x`] THEN
     MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN `abs(&2 * hw 1 * (P:num->real) k0) = &2 * hw 1 * abs(P k0)`
      ASSUME_TAC THENL
    [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
     SUBGOAL_THEN `abs((hw:num->real) 1) = hw 1` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_REFL] THEN FIRST_ASSUM MATCH_MP_TAC THEN
       ASM_ARITH_TAC;
      REAL_ARITH_TAC];
     ALL_TAC] THEN
    SUBGOAL_THEN `(&4 * hw 1 - &N pow 3) * abs((P:num->real) k0) <= &0` MP_TAC
      THENL
    [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_ABS_ZERO] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= (m:real) /\ ~(&0 < m) ==> m = &0`) THEN
    REWRITE_TAC[REAL_ABS_POS] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`&4 * (hw:num->real) 1 - &N pow 3`; `abs((P:num->real) k0)`]
      REAL_LT_MUL) THEN
    ASM_REAL_ARITH_TAC) in
  let sbw_inj3 = prove
   (`!N (g:num->real).
       3 <= N /\ (!t. t < N ==> g((N - t) MOD N) = g t) /\
       (!s. s < N ==> sum(0..N-1) (\r. g r * (&6 * &((s * r) MOD N) pow 2 -
                                             &6 * &N * &((s * r) MOD N) + &N
                                               pow 2)) = &0)
       ==> !t. t < N ==> g t = &0`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "ev") (LABEL_TAC "tz"))) THEN
    SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `?hw. !j. hw j = sum(0..N-1) (\t. (&6 * &t pow 2 - &6 * &N * &t + &N pow
       2) *
                                       cos(&2 * pi * &j * &t / &N))`
     (X_CHOOSE_THEN `hw:num->real` (LABEL_TAC "hw")) THENL
    [EXISTS_TAC `\j. sum(0..N-1) (\t. (&6 * &t pow 2 - &6 * &N * &t + &N pow 2)
      *
                                      cos(&2 * pi * &j * &t / &N))` THEN
                                        REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN `?P. !k. P k = sum(0..N-1) (\r. g r * cos(&2 * pi * &k * &r /
      &N))`
     (X_CHOOSE_THEN `P:num->real` (LABEL_TAC "P")) THENL
    [EXISTS_TAC `\k. sum(0..N-1) (\r. g r * cos(&2 * pi * &k * &r / &N))` THEN
     REWRITE_TAC[];
     ALL_TAC] THEN
    MP_TAC(SPECL [`N:num`; `hw:num->real`] sbw_hwfacts) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `!s. s < N ==> sum(0..N-1) (\j. hw j * P(j * s)) = &0`
      ASSUME_TAC THENL
    [REPEAT STRIP_TAC THEN
     USE_THEN "tz" (fun th -> MP_TAC(MP (SPEC `s:num` th) (ASSUME `(s:num) <
       N`))) THEN
     DISCH_TAC THEN
     MP_TAC(SPECL [`N:num`; `g:num->real`; `s:num`] sbw_e1) THEN
     ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM
       th]);
     ALL_TAC] THEN
    SUBGOAL_THEN `?k0. k0 < N /\ !k. k < N ==> abs((P:num->real) k) <= abs(P
      k0)`
     STRIP_ASSUME_TAC THENL
    [MP_TAC(ISPEC `IMAGE (\k. abs((P:num->real) k)) {k | k < (N:num)}`
      SUP_FINITE) THEN
     ANTS_TAC THENL
     [REWRITE_TAC[IMAGE_EQ_EMPTY] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY;
       IN_ELIM_THM] THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN EXISTS_TAC `0` THEN
        ASM_ARITH_TAC;
      REWRITE_TAC[FORALL_IN_IMAGE; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]];
     ALL_TAC] THEN
    SUBGOAL_THEN `!k. (P:num->real) k = P(k MOD N)` ASSUME_TAC THENL
    [GEN_TAC THEN USE_THEN "P" (fun th -> REWRITE_TAC[th]) THEN
     MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
     ONCE_REWRITE_TAC[REAL_ARITH `&2 * pi * a * b / c = &2 * pi * b * a / c`]
       THEN
     ASM_SIMP_TAC[sbw_cosmod];
     ALL_TAC] THEN
    SUBGOAL_THEN `!k. (P:num->real)((N - 1) * k) = P k` ASSUME_TAC THENL
    [GEN_TAC THEN USE_THEN "P" (fun th -> REWRITE_TAC[th]) THEN
     MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `r:num` THEN STRIP_TAC THEN
     REWRITE_TAC[] THEN AP_TERM_TAC THEN
     ASM_SIMP_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_SUB;
                  ARITH_RULE `~(N = 0) ==> 1 <= N`] THEN
     SUBGOAL_THEN `&2 * pi * ((&N - &1) * &k) * &r / &N =
                   (&2 * pi) * (&k * &r) - &2 * pi * &k * &r / &N` SUBST1_TAC
                     THENL
     [UNDISCH_TAC `~(N = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
      CONV_TAC REAL_FIELD;
      SIMP_TAC[COS_SUB; COS_INTEGER_2PI; SIN_INTEGER_2PI; INTEGER_CLOSED] THEN
      REAL_ARITH_TAC];
     ALL_TAC] THEN
    SUBGOAL_THEN `!k. abs((P:num->real) k) <= abs(P k0)` ASSUME_TAC THENL
    [X_GEN_TAC `k:num` THEN
     SUBGOAL_THEN `(P:num->real) k = P(k MOD N)` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ASM_SMT_TAC[MOD_LT_EQ]];
     ALL_TAC] THEN
    SUBGOAL_THEN `(P:num->real) k0 = &0` ASSUME_TAC THENL
    [MATCH_MP_TAC sbw_dom THEN MAP_EVERY EXISTS_TAC [`N:num`; `hw:num->real`]
      THEN
     REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY(FIRST_ASSUM
       MATCH_ACCEPT_TAC) THEN
     FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `g:num->real`; `t:num`] sbw_inv) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "P" (fun th -> REWRITE_TAC[GSYM th]) THEN
    SUBGOAL_THEN `!k. (P:num->real) k = &0` (fun th -> REWRITE_TAC[th]) THENL
    [X_GEN_TAC `k:num` THEN UNDISCH_TAC `!k. abs((P:num->real) k) <= abs(P k0)`
      THEN
     DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
     REWRITE_TAC[ASSUME `(P:num->real) k0 = &0`; REAL_ABS_0] THEN
       REAL_ARITH_TAC;
     REWRITE_TAC[REAL_MUL_LZERO; SUM_0] THEN ASM_SIMP_TAC[REAL_ENTIRE;
       REAL_OF_NUM_EQ]]) in
  let sbw_inj = prove
   (`!N (g:num->real).
       ~(N = 0) /\ (!t. t < N ==> g((N - t) MOD N) = g t) /\
       (!s. s < N ==> sum(0..N-1) (\r. g r * (&6 * &((s * r) MOD N) pow 2 -
                                             &6 * &N * &((s * r) MOD N) + &N
                                               pow 2)) = &0)
       ==> !t. t < N ==> g t = &0`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "tz"))) THEN
    ASM_CASES_TAC `3 <= N` THENL [MATCH_MP_TAC sbw_inj3 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `N = 1 \/ N = 2` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    USE_THEN "tz" (MP_TAC o SPEC `0`) THEN USE_THEN "tz" (MP_TAC o SPEC `1`)
      THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SIMP_TAC[SUM_CLAUSES_LEFT; LE_0; SUM_SING_NUMSEG; MULT_CLAUSES; ADD_CLAUSES;
             SUM_TRIV_NUMSEG; ARITH] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[ARITH_RULE `t < 1 <=> t = 0`; ARITH_RULE `t < 2 <=> t = 0 \/ t
      = 1`] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC) in
  let sbw_homog = prove
   (`!m (J:num->bool) (A:num->num->real).
       FINITE J /\ m < CARD J /\ (!i j. i < m /\ j IN J ==> rational(A i j))
       ==> ?x. (!j. j IN J ==> rational(x j)) /\ (?j. j IN J /\ ~(x j = &0)) /\
               (!i. i < m ==> sum J (\j. A i j * x j) = &0)`,
    INDUCT_TAC THENL
    [REPEAT GEN_TAC THEN REWRITE_TAC[LT] THEN STRIP_TAC THEN
     SUBGOAL_THEN `?j0:num. j0 IN J` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MEMBER_NOT_EMPTY] THEN ASM_MESON_TAC[CARD_EQ_0; LT_REFL];
       ALL_TAC] THEN
     EXISTS_TAC `\j:num. if j = j0 then (&1:real) else &0` THEN REWRITE_TAC[]
       THEN
     CONJ_TAC THENL [GEN_TAC THEN COND_CASES_TAC THEN
       REWRITE_TAC[RATIONAL_NUM]; ALL_TAC] THEN
     EXISTS_TAC `j0:num` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `!j. j IN J ==> (A:num->num->real) m j = &0` THENL
    [FIRST_X_ASSUM(MP_TAC o SPECL [`J:num->bool`; `A:num->num->real`]) THEN
     ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
      [ASM_REWRITE_TAC[]; ASM_ARITH_TAC;
       ASM_MESON_TAC[ARITH_RULE `i < m ==> i < SUC m`]];
      ALL_TAC] THEN
     MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:num->real` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       ASSUME_TAC)) THEN
     ASM_REWRITE_TAC[LT] THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC SUM_EQ_0 THEN ASM_SIMP_TAC[REAL_MUL_LZERO]; ASM_SIMP_TAC[]];
     ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP] THEN DISCH_THEN(X_CHOOSE_THEN `j0:num`
      STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`J DELETE (j0:num)`; `\i j. (A:num->num->real) i j - A i j0 * A m j / A m
       j0`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
    [ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE; IN_DELETE] THEN CONJ_TAC THENL
     [ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RATIONAL_SUB THEN CONJ_TAC THENL
      [ASM_MESON_TAC[ARITH_RULE `i < m ==> i < SUC m`]; ALL_TAC] THEN
      MATCH_MP_TAC RATIONAL_MUL THEN CONJ_TAC THENL
      [ASM_MESON_TAC[ARITH_RULE `i < m ==> i < SUC m`]; ALL_TAC] THEN
      MATCH_MP_TAC RATIONAL_DIV THEN ASM_MESON_TAC[ARITH_RULE `m < SUC m`]];
     ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:num->real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `j1:num` STRIP_ASSUME_TAC) (LABEL_TAC
        "yrow")))) THEN
    ABBREV_TAC `S = sum (J DELETE j0) (\k. (A:num->num->real) m k * y k)` THEN
    EXISTS_TAC `\j. if j = j0 then --S / (A:num->num->real) m j0 else y j` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
    [X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC RATIONAL_DIV THEN CONJ_TAC THENL
      [MATCH_MP_TAC RATIONAL_NEG THEN EXPAND_TAC "S" THEN MATCH_MP_TAC
        RATIONAL_SUM THEN
       X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC
         RATIONAL_MUL THEN
       ASM_SMT_TAC[IN_DELETE; ARITH_RULE `m < SUC m`];
       ASM_MESON_TAC[ARITH_RULE `m < SUC m`]];
      ASM_MESON_TAC[IN_DELETE]];
     EXISTS_TAC `j1:num` THEN RULE_ASSUM_TAC(REWRITE_RULE[IN_DELETE]) THEN
     ASM_REWRITE_TAC[];
     X_GEN_TAC `i:num` THEN DISCH_TAC THEN
     SUBGOAL_THEN
      `sum J (\j. (A:num->num->real) i j * (if j = j0 then --S / A m j0 else y
        j)) =
       A i j0 * (--S / A m j0) + sum (J DELETE j0) (\j. A i j * y j)`
      SUBST1_TAC THENL
     [MP_TAC(ISPECL [`\j. (A:num->num->real) i j * (if j = j0 then --S / A m j0
       else y j)`;
                     `J:num->bool`; `j0:num`] SUM_DELETE) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `sum (J DELETE j0) (\j. (A:num->num->real) i j * (if j = j0 then --S / A
         m j0 else y j)) =
        sum (J DELETE j0) (\j. A i j * y j)` SUBST1_TAC THENL
      [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[IN_DELETE]; REAL_ARITH_TAC];
      ALL_TAC] THEN
     FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[LT]) THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~((A:num->num->real) m j0 = &0)` THEN CONV_TAC REAL_FIELD;
      USE_THEN "yrow" (fun th -> MP_TAC(MP (SPEC `i:num` th) (ASSUME `(i:num) <
        m`))) THEN
      SUBGOAL_THEN
       `sum (J DELETE j0) (\j. ((A:num->num->real) i j - A i j0 * A m j / A m
         j0) * y j) =
        sum (J DELETE j0) (\j. A i j * y j) - A i j0 / A m j0 * S` SUBST1_TAC
          THENL
      [EXPAND_TAC "S" THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
       SIMP_TAC[GSYM SUM_SUB; FINITE_DELETE; ASSUME `FINITE(J:num->bool)`] THEN
       MATCH_MP_TAC SUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
         REAL_ARITH_TAC;
       UNDISCH_TAC `~((A:num->num->real) m j0 = &0)` THEN CONV_TAC
         REAL_FIELD]]]) in
  let sbw_negmod = prove
   (`!N a b. ~(N = 0) /\ (a + b) MOD N = 0 ==> a MOD N = (N - b MOD N) MOD N`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(a MOD N + b MOD N) MOD N = 0` MP_TAC THENL
     [ASM_MESON_TAC[MOD_ADD_MOD]; ALL_TAC] THEN
    MP_TAC(SPECL [`a:num`; `N:num`] MOD_LT_EQ) THEN
    MP_TAC(SPECL [`b:num`; `N:num`] MOD_LT_EQ) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`a MOD N`,`x:num`) THEN SPEC_TAC(`b MOD N`,`y:num`) THEN
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `y = 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_SIMP_TAC[SUB_0; MOD_REFL] THEN
      UNDISCH_TAC `(x + 0) MOD N = 0` THEN ASM_SIMP_TAC[ADD_CLAUSES; MOD_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(N - y) MOD N = N - y` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`x + y:num`; `N:num`] MOD_CASES) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_ARITH_TAC) in
  let sbw_tev = prove
   (`!N (c:num->real) r.
       ~(N = 0) /\ r < N
       ==> sum(0..N-1) (\s. c s * (&6 * &((s * ((N - r) MOD N)) MOD N) pow 2 -
                                   &6 * &N * &((s * ((N - r) MOD N)) MOD N) +
                                   &N pow 2)) =
           sum(0..N-1) (\s. c s * (&6 * &((s * r) MOD N) pow 2 -
                                   &6 * &N * &((s * r) MOD N) + &N pow 2))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    X_GEN_TAC `s:num` THEN STRIP_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`N:num`; `s * ((N - r) MOD N)`; `s * (r:num)`] sbw_negmod)
      THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `r = 0` THENL
       [ASM_SIMP_TAC[SUB_0; MOD_REFL; MULT_CLAUSES; ADD_CLAUSES; MOD_0];
        SUBGOAL_THEN `(N - r) MOD N = N - r` SUBST1_TAC THENL
         [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[GSYM LEFT_ADD_DISTRIB] THEN
        ASM_SIMP_TAC[SUB_ADD; LT_IMP_LE; MOD_EQ_0] THEN MESON_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC sbw_weven THEN ASM_SIMP_TAC[MOD_LT_EQ]) in
  prove
   (`!(N:num) (f:num->real).
       ~(N = 0) /\ (!r. r < N ==> rational(f r))
       ==> ((?c. (!s. s < N ==> rational(c s)) /\
                 (!r. r < N
                      ==> f r = sum(0..N-1)
                                  (\s. c s *
                                       (&6 * &((s * r) MOD N) pow 2 -
                                        &6 * &N * &((s * r) MOD N) +
                                        &N pow 2))))
            <=> (!r. r < N ==> f((N - r) MOD N) = f r))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
    [DISCH_THEN(X_CHOOSE_THEN `c:num->real`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fc"))) THEN
     X_GEN_TAC `r:num` THEN DISCH_TAC THEN
     SUBGOAL_THEN `(N - r) MOD N < N` ASSUME_TAC THENL
      [ASM_SIMP_TAC[MOD_LT_EQ]; ALL_TAC] THEN
     USE_THEN "fc" (fun th -> REWRITE_TAC[MATCH_MP th
       (ASSUME `(N - r) MOD N < N`)]) THEN
     USE_THEN "fc" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(r:num) < N`)])
       THEN
     MATCH_MP_TAC sbw_tev THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "fe") THEN
    MP_TAC(ISPECL [`N:num`; `0..N`;
     `\i j. if 2 * i <= N
            then (if j < N then &6 * &((j * i) MOD N) pow 2 -
                                &6 * &N * &((j * i) MOD N) + &N pow 2
                  else --((f:num->real) i))
            else (if j = i then &1 else &0) - (if j = N - i then &1 else &0)`]
     sbw_homog) THEN
    REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; IN_NUMSEG] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN REPEAT STRIP_TAC THEN
      REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[RATIONAL_CLOSED] THEN
      MESON_TAC[RATIONAL_CLOSED; RATIONAL_POW];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num->real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rows")))) THEN
    SUBGOAL_THEN `!i. i < N /\ N < 2 * i ==> (x:num->real) i = x(N - i)`
      (LABEL_TAC "xev1") THENL
    [REPEAT STRIP_TAC THEN USE_THEN "rows" (MP_TAC o SPEC `i:num`) THEN
     REWRITE_TAC[GSYM NOT_LT; ASSUME `(N:num) < 2 * i`; ASSUME `(i:num) < N`]
       THEN
     REWRITE_TAC[REAL_SUB_RDISTRIB; SUM_SUB_NUMSEG] THEN
     SUBGOAL_THEN `!j k. (if j = k then &1 else &0) * (x:num->real) j =
                         if j = k then x k else &0` (fun th -> REWRITE_TAC[th])
     THENL [REPEAT GEN_TAC THEN COND_CASES_TAC THEN
            ASM_REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LZERO]; ALL_TAC] THEN
    REWRITE_TAC[SUM_DELTA; IN_NUMSEG; LE_0] THEN
    ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `(N:num) - i <= N`] THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN `!t. t < N ==> (x:num->real)((N - t) MOD N) = x t`
      (LABEL_TAC "xev") THENL
    [REPEAT STRIP_TAC THEN ASM_CASES_TAC `t = 0` THENL
      [ASM_SIMP_TAC[SUB_0; MOD_REFL]; ALL_TAC] THEN
     SUBGOAL_THEN `(N - t) MOD N = N - t` SUBST1_TAC THENL
      [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
     ASM_CASES_TAC `N < 2 * t` THENL
      [MATCH_MP_TAC EQ_SYM THEN USE_THEN "xev1" MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     ASM_CASES_TAC `2 * t = N` THENL
      [AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
     USE_THEN "xev1" (MP_TAC o SPEC `N - t:num`) THEN
     ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     SUBGOAL_THEN `(N:num) - (N - t) = t` SUBST1_TAC THENL
      [ASM_ARITH_TAC; MESON_TAC[]];
     ALL_TAC] THEN
    SUBGOAL_THEN `0 < N` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < N /\ 2 * i <= N
                      ==> sum(0..N-1) (\s. (x:num->real) s *
                            (&6 * &((s * i) MOD N) pow 2 -
                             &6 * &N * &((s * i) MOD N) + &N pow 2)) =
                          f i * x N` (LABEL_TAC "eqh") THENL
    [REPEAT STRIP_TAC THEN USE_THEN "rows" (MP_TAC o SPEC `i:num`) THEN
     REWRITE_TAC[ASSUME `2 * (i:num) <= N`; ASSUME `(i:num) < N`] THEN
     SIMP_TAC[SUM_CLAUSES_RIGHT; LE_0; ASSUME `0 < N`] THEN
     REWRITE_TAC[LT_REFL] THEN
     MATCH_MP_TAC(REAL_ARITH `(a:real) = b ==> a + --c * d = &0 ==> b = c * d`)
       THEN
     MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
     BETA_TAC THEN COND_CASES_TAC THENL [REAL_ARITH_TAC; ASM_ARITH_TAC];
     ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < N
                      ==> sum(0..N-1) (\s. (x:num->real) s *
                            (&6 * &((s * i) MOD N) pow 2 -
                             &6 * &N * &((s * i) MOD N) + &N pow 2)) =
                          f i * x N` (LABEL_TAC "eqa") THENL
    [REPEAT STRIP_TAC THEN ASM_CASES_TAC `2 * i <= N` THENL
      [USE_THEN "eqh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
     MP_TAC(SPECL [`N:num`; `x:num->real`; `i:num`] sbw_tev) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
     SUBGOAL_THEN `(N - i) MOD N = N - i` (fun th -> REWRITE_TAC[th] THEN
       ASSUME_TAC th) THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC]
         THEN
     USE_THEN "fe" (MP_TAC o SPEC `i:num`) THEN
     REWRITE_TAC[ASSUME `(i:num) < N`; ASSUME `(N - i) MOD N = N - i`] THEN
     DISCH_THEN(SUBST1_TAC o SYM) THEN
     USE_THEN "eqh" MATCH_MP_TAC THEN ASM_ARITH_TAC;
     ALL_TAC] THEN
    SUBGOAL_THEN `~((x:num->real) N = &0)` ASSUME_TAC THENL
    [DISCH_TAC THEN
     MP_TAC(SPECL [`N:num`; `x:num->real`] sbw_inj) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `s:num` THEN DISCH_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
       USE_THEN "eqa" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(s:num) <
         N`)]) THEN
       ASM_REWRITE_TAC[REAL_MUL_RZERO];
       DISCH_TAC] THEN
     ASM_SMT_TAC[LE_LT];
     ALL_TAC] THEN
    EXISTS_TAC `\s. (x:num->real) s / x N` THEN REWRITE_TAC[] THEN CONJ_TAC
      THENL
    [REPEAT STRIP_TAC THEN MATCH_MP_TAC RATIONAL_DIV THEN CONJ_TAC THEN
     FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
     X_GEN_TAC `r:num` THEN DISCH_TAC THEN REWRITE_TAC[real_div] THEN
     ONCE_REWRITE_TAC[REAL_ARITH `(a * i) * c:real = i * (a * c)`] THEN
     REWRITE_TAC[SUM_LMUL] THEN
     USE_THEN "eqa" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(r:num) < N`)])
       THEN
     MATCH_MP_TAC(REAL_FIELD `~(b = &0) ==> a = inv b * (a * b)`) THEN
     ASM_REWRITE_TAC[]]);;

