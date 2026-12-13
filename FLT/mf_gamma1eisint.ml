(* ========================================================================= *)
(* Integral Eisenstein series for Gamma1(M). For 3 <= k and M <> 0, the      *)
(* weight-k Eisenstein series G c for Gamma1(M), (k-1)!/(-2 pi i)^k times the *)
(* sum over e mod M of the lattice sums with congruence conditions for the   *)
(* classes (c,e) of FLT/mf_eisgn.ml, depend only on c mod M; when M does     *)
(* not divide c they have the integral q-expansion whose n-th coefficient is *)
(* the sum of m^(k-1) over the divisors m of n with n/m == c (mod M) plus    *)
(* (-1)^k times the same sum for -c, and G c |_k A = G (c a) for every A in  *)
(* Gamma0(M) with top left entry a.                                          *)
(*                                                                           *)
(* Theorem:                                                                  *)
(*   GAMMA1_EISENSTEIN_INTEGRAL_QEXP_SLASH                                   *)
(*     (G is indexed by an integer c, the integral q-expansion is            *)
(*     is_integral_qexp with an integer coefficient map)                     *)
(*                                                                           *)
(* All helpers are local lets of the theorem (prefix QR3_);                  *)
(* QR3_ESUM_* and QR3_RESPERM, QR3_SLASH, QR3_CX_ISUM are local copies of    *)
(* the k-general helpers of EISLAT_CONG_SUM_QEXPANSION and of the weight-4   *)
(* theorem EISLAT_CONG_GAMMA1_WEIGHT4 in FLT/mf_eisgn.ml, and QR3_SUMQ is    *)
(* the sum q-expansion for every weight k >= 3 (odd k with the sign (-1)^k). *)
(* ========================================================================= *)

needs "Multivariate/gamma.ml";;
needs "100/dirichlet.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "FLT/mf_eisgn.ml";;
needs "FLT/modcurve_x1.ml";;

(* ------------------------------------------------------------------------- *)
(* For 3 <= k the weight-k Eisenstein series G c for Gamma1(M) (the sum over *)
(* e mod M of the lattice sums for the classes (c,e), times the factor       *)
(* (k-1)!/(-2 pi i)^k) depend only on c mod M; if M does not divide c, the   *)
(* n-th coefficient is the sum of m^(k-1) over the divisors m of n with n/m  *)
(* == c (mod M) plus (-1)^k times the same sum for -c, and G c |_k A = G (c  *)
(* a) for A in Gamma0(M) with top left entry a. The q-expansion copies the   *)
(* k-general helpers of the even-weight sum in FLT/mf_eisgn.ml (local        *)
(* copies).                                                                  *)
(* ------------------------------------------------------------------------- *)
let GAMMA1_EISENSTEIN_INTEGRAL_QEXP_SLASH =
  let QR3_ESUM_ROOTS = prove
   (`!N d. ~(N = 0)
           ==> vsum (0..N-1)
                 (\e. cexp(Cx(&2) * Cx pi * ii *
                           Cx(&d * real_of_int(&e)) / Cx(&N))) =
               (if N divides d then Cx(&N) else Cx(&0))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `0..N-1 = {b:num | b < N}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_NUMSEG; IN_ELIM_THM] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `vsum {b:num | b < N}
                  (\b. cexp(Cx(&2) * Cx pi * ii * Cx(&d) / Cx(&N)) pow b)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      REWRITE_TAC[int_of_num_th; GSYM CEXP_N; GSYM REAL_OF_NUM_MUL; CX_MUL;
                  complex_div] THEN
      AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[ROOT_UNITY_SUM]]) in
  let QR3_ESUM_ROOTS_NEG = prove
   (`!N d. ~(N = 0)
           ==> vsum (0..N-1)
                 (\e. cexp(Cx(&2) * Cx pi * ii *
                           Cx(&d * real_of_int(--(&e))) / Cx(&N))) =
               (if N divides d then Cx(&N) else Cx(&0))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `d:num` o MATCH_MP QR3_ESUM_ROOTS) THEN
    DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
    SUBGOAL_THEN
     `cnj(if N divides d then Cx(&N) else Cx(&0)) =
      (if N divides d then Cx(&N) else Cx(&0))`
    SUBST1_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX]; ALL_TAC] THEN
    SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG; CNJ_CEXP; CNJ_MUL; CNJ_DIV; CNJ_CX;
             CNJ_II] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    REWRITE_TAC[int_neg_th; int_of_num_th; REAL_MUL_RNEG; CX_NEG;
                complex_div] THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING) in
  let QR3_ESUM_REINDEX = prove
   (`!(f:num->complex) l N.
       ~(N = 0) /\ (f sums l) (from 0) /\
       (!n. ~(N divides n) ==> f n = Cx(&0))
       ==> ((\m. f(N * m)) sums l) (from 0)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[SERIES_FROM] THEN
    SUBGOAL_THEN
     `!n. vsum(0..n) (\m. (f:num->complex)(N * m)) = vsum(0..N * n) f`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `vsum (IMAGE (\m:num. N * m) (0..n)) (f:num->complex)` THEN
      CONJ_TAC THENL
       [W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o rand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[EQ_MULT_LCANCEL; FINITE_NUMSEG];
          DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG; IN_IMAGE] THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[LE_0; LE_MULT_LCANCEL];
          X_GEN_TAC `j:num` THEN STRIP_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[divides] THEN
          DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
          ASM_MESON_TAC[LE_MULT_LCANCEL; LE_0]]];
      ALL_TAC] THEN
    UNDISCH_TAC `((f:num->complex) sums l) (from 0)` THEN
    REWRITE_TAC[SERIES_FROM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\n. vsum(0..n) (f:num->complex)`; `\m:num. N * m`;
                   `l:complex`] LIM_SUBSEQUENCE) THEN
    ASM_SIMP_TAC[LT_MULT_LCANCEL; o_DEF]) in
  let QR3_ESUM_REINDEX_FWD = prove
   (`!(f:num->complex) l.
       (f sums l) (from 0)
       ==> !N g. ~(N = 0) /\ (!n. ~(N divides n) ==> f n = Cx(&0)) /\
                 (!m. f(N * m) = g m)
                 ==> (g sums l) (from 0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `g = (\m. (f:num->complex)(N * m))` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[FUN_EQ_THM]; MATCH_MP_TAC QR3_ESUM_REINDEX THEN
       ASM_REWRITE_TAC[]]) in
  let QR3_ESUM_DIVISORS = prove
   (`!N m (g:num->complex).
       ~(N = 0) /\ ~(m = 0)
       ==> vsum {d | d divides N * m}
             (\d. if N divides d then g d else Cx(&0)) =
           vsum {d | d divides m} (\d. g(N * d))`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; GSYM VSUM_RESTRICT_SET] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `vsum (IMAGE (\d:num. N * d) {d | d divides m})
      (g:num->complex)` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `d:num` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
         (X_CHOOSE_THEN `x:num` SUBST_ALL_TAC o REWRITE_RULE[divides])) THEN
        ASM_SIMP_TAC[DIVIDES_LMUL2_EQ] THEN MESON_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `x:num` (CONJUNCTS_THEN2 SUBST1_TAC
          ASSUME_TAC)) THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[DIVIDES_LMUL2_EQ]; MESON_TAC[divides]]];
      W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_DIVISORS; EQ_MULT_LCANCEL];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]]) in
  let QR3_ESUM_DSIG = prove
   (`!N (chr:num->complex) j n.
       ~(N = 0) /\ ~(n = 0)
       ==> vsum (0..N-1)
             (\e. dsigmachar chr
                    (\l. cexp(Cx(&2) * Cx pi * ii *
                              Cx(&l * real_of_int(&e)) / Cx(&N))) j n) =
           Cx(&N) *
           vsum {d | d divides n}
             (\d. if N divides d then chr(n DIV d) * Cx(&d) pow j
                  else Cx(&0))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[dsigmachar] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; FINITE_DIVISORS] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_DIVISORS] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
    ASM_SIMP_TAC[QR3_ESUM_ROOTS] THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
    CONV_TAC COMPLEX_RING) in
  let QR3_ESUM_DSIG_NEG = prove
   (`!N (chr:num->complex) j n.
       ~(N = 0) /\ ~(n = 0)
       ==> vsum (0..N-1)
             (\e. dsigmachar chr
                    (\l. cexp(Cx(&2) * Cx pi * ii *
                              Cx(&l * real_of_int(--(&e))) / Cx(&N))) j n) =
           Cx(&N) *
           vsum {d | d divides n}
             (\d. if N divides d then chr(n DIV d) * Cx(&d) pow j
                  else Cx(&0))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[dsigmachar] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; FINITE_DIVISORS] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_DIVISORS] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
    ASM_SIMP_TAC[QR3_ESUM_ROOTS_NEG] THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
    CONV_TAC COMPLEX_RING) in
  let QR3_ESUM_CLASS = prove
   (`!k N a e z.
       3 <= k /\ ~(N = 0) /\ ~((&N:int) divides a) /\ z IN upper_halfplane
       ==> ((\n. ((inv(Cx(&N) pow k) * (--(Cx(&2) * Cx pi * ii)) pow k /
                   Cx(&(FACT(k - 1)))) *
                  (dsigmachar
                     (\n. if (&N:int) divides (&n - a) then Cx(&1) else Cx(&0))
                     (\l. cexp(Cx(&2) * Cx pi * ii *
                               Cx(&l * real_of_int(&e)) / Cx(&N)))
                     (k - 1) n +
                   --Cx(&1) pow k *
                   dsigmachar
                     (\n. if (&N:int) divides (&n + a) then Cx(&1) else Cx(&0))
                     (\l. cexp(Cx(&2) * Cx pi * ii *
                               Cx(&l * real_of_int(--(&e))) / Cx(&N)))
                     (k - 1) n)) *
                 nome (&N) z pow n) sums
            eislat k 1
              (\m. if (&N:int) divides (m - a) then Cx(&1) else Cx(&0))
              (\m. if (&N:int) divides (m - &e) then Cx(&1) else Cx(&0)) z)
           (from 0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:num`; `N:num`; `a:int`; `&e:int`; `z:complex`]
      EISLAT_CONG_QEXPANSION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] SUMS_EQ))
      THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[dsigmachar; DIV_0; INT_SUB_LZERO; INT_ADD_LID;
      INT_DIVIDES_RNEG; INT_DIVIDES_LNEG] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN CONV_TAC COMPLEX_RING) in
  let QR3_ESUM_COEFF = prove
     (`!k N a n.
         ~(N = 0) /\ ~(n = 0)
         ==> vsum (0..N-1)
               (\e. (inv(Cx(&N) pow k) * (--(Cx(&2) * Cx pi * ii)) pow k /
                     Cx(&(FACT(k - 1)))) *
                    (dsigmachar
                       (\n. if (&N:int) divides (&n - a) then Cx(&1) else
                           Cx(&0))
                       (\l. cexp(Cx(&2) * Cx pi * ii *
                                 Cx(&l * real_of_int(&e)) / Cx(&N)))
                       (k - 1) n +
                     --Cx(&1) pow k *
                     dsigmachar
                       (\n. if (&N:int) divides (&n + a) then Cx(&1) else
                           Cx(&0))
                       (\l. cexp(Cx(&2) * Cx pi * ii *
                                 Cx(&l * real_of_int(--(&e))) / Cx(&N)))
                       (k - 1) n)) =
             (inv(Cx(&N) pow k) * (--(Cx(&2) * Cx pi * ii)) pow k /
              Cx(&(FACT(k - 1)))) *
             Cx(&N) *
             vsum {d | d divides n}
               (\d. if N divides d
                    then ((if (&N:int) divides (&(n DIV d) - a) then Cx(&1)
                           else Cx(&0)) +
                          --Cx(&1) pow k *
                          (if (&N:int) divides (&(n DIV d) + a) then Cx(&1)
                           else Cx(&0))) * Cx(&d) pow (k - 1)
                    else Cx(&0))`,
      REPEAT STRIP_TAC THEN
      SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG; VSUM_ADD] THEN
      ASM_SIMP_TAC[QR3_ESUM_DSIG; QR3_ESUM_DSIG_NEG] THEN
      ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD; FINITE_DIVISORS] THEN
      MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `d:num` THEN DISCH_TAC THEN BETA_TAC THEN
      ASM_CASES_TAC `(N:num) divides d` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC COMPLEX_RING) in
  let QR3_SUMQ = prove
     (`!N k (a:int) z.
         ~(N = 0) /\ ~((&N:int) divides a) /\ 3 <= k /\ z IN upper_halfplane
         ==> ((\n. (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) *
                   vsum {d | d divides n}
                     (\d. (if (&N:int) divides (&(n DIV d) - a)
                           then Cx(&d) pow (k - 1) else Cx(&0)) +
                          --Cx(&1) pow k *
                          (if (&N:int) divides (&(n DIV d) + a)
                           then Cx(&d) pow (k - 1) else Cx(&0))) *
                   cexp(Cx(&2) * Cx pi * ii * z) pow n) sums
              vsum (0..N-1)
                (\e. eislat k 1
                       (\m. if (&N:int) divides
                        (m - a) then Cx(&1) else Cx(&0))
                       (\m. if (&N:int) divides (m - &e) then Cx(&1) else
                           Cx(&0))
                       z))
             (from 0)`,
      REPEAT STRIP_TAC THEN
      MP_TAC(GEN `e:num` (SPECL [`k:num`; `N:num`; `a:int`; `e:num`;
          `z:complex`]
        QR3_ESUM_CLASS)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUMS_VSUM_FAMILY o
        CONJ (SPECL [`0:num`; `(N:num) - 1`] FINITE_NUMSEG) o
        (fun th -> GEN `e:num` (DISCH `(e:num) IN 0..N-1` (SPEC `e:num` th))))
          THEN
      REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP QR3_ESUM_REINDEX_FWD) THEN
      EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `~((n:num) = 0)` ASSUME_TAC THENL
         [ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
        SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
            ASM_SIMP_TAC[QR3_ESUM_COEFF]
          THEN
        MATCH_MP_TAC(COMPLEX_RING `x = Cx(&0) ==> (a * b * x) * c = Cx(&0)`)
            THEN
        REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
        X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        ASM_CASES_TAC `(N:num) divides d` THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[DIVIDES_TRANS];
        ALL_TAC] THEN
      X_GEN_TAC `m:num` THEN ASM_CASES_TAC `(m:num) = 0` THENL
       [ASM_REWRITE_TAC[MULT_CLAUSES] THEN
        REWRITE_TAC[dsigmachar; DIV_0; INT_SUB_LZERO; INT_ADD_LID;
                    INT_DIVIDES_RNEG; INT_DIVIDES_LNEG] THEN
        ASM_REWRITE_TAC[] THEN
        REPEAT(CHANGED_TAC(REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
          COMPLEX_ADD_LID; COMPLEX_ADD_RID;
          prove(`!s. vsum s (\x:num. Cx(&0)) = Cx(&0)`,
                REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0])]));
        ALL_TAC] THEN
      SUBGOAL_THEN
       `nome (&N) (z:complex) pow ((N:num) * m) = cexp(Cx(&2) * Cx pi * ii * z)
         pow m`
      SUBST1_TAC THENL
       [REWRITE_TAC[nome; GSYM COMPLEX_POW_POW; GSYM CEXP_N] THEN
        AP_TERM_TAC THEN AP_TERM_TAC THEN
        MP_TAC(ASSUME `~(N = 0)`) THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN CONV_TAC
            COMPLEX_FIELD;
        ALL_TAC] THEN
      SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
      ASM_SIMP_TAC[QR3_ESUM_COEFF; MULT_EQ_0] THEN
      ASM_SIMP_TAC[QR3_ESUM_DIVISORS; DIV_MULT2] THEN
      MATCH_MP_TAC(COMPLEX_RING
       `u1 * Cx(&N) * Cx(&N) pow (k - 1) = u2 /\ w1 = Cx(&N) pow (k - 1) * w2
        ==> (u1 * Cx(&N) * w1) * w3 = u2 * w2 * w3`) THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `Cx(&N) * Cx(&N) pow ((k:num) - 1) = Cx(&N) pow k`
         SUBST1_TAC THENL
         [REWRITE_TAC[GSYM(CONJUNCT2 complex_pow)] THEN AP_TERM_TAC THEN
          ASM_ARITH_TAC;
          ALL_TAC] THEN
        MATCH_MP_TAC(COMPLEX_FIELD `~(x = Cx(&0)) ==> (inv x * c) * x = c`) THEN
        ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ; REAL_OF_NUM_EQ];
        ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_DIVISORS] THEN
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
        BETA_TAC THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; COMPLEX_POW_MUL] THEN
        SPEC_TAC(`Cx(&(N:num)) pow ((k:num) - 1)`, `p:complex`) THEN
        SPEC_TAC(`Cx(&(d:num)) pow ((k:num) - 1)`, `q:complex`) THEN
        REPEAT COND_CASES_TAC THEN REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING])
            in
  let QR3_RESPERM = prove
   (`!N (f:int->complex) (b:int) (d:int).
       ~(N = 0) /\ coprime(d,&N) /\
       (!x y. (x == y) (mod &N) ==> f x = f y)
       ==> vsum (0..N-1) (\e. f (b + &e * d)) = vsum (0..N-1) (\e. f (&e))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(&N:int = &0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:int. &(num_of_int(x rem &N)) = x rem &N /\
              num_of_int(x rem &N) < N /\ (x rem &N == x) (mod &N)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:int` THEN
      MP_TAC(SPECL [`x:int`; `&N:int`] INT_DIVISION) THEN
      ASM_REWRITE_TAC[INT_ABS_NUM] THEN STRIP_TAC THEN
      MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ c ==> a /\ b /\ c`) THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `vsum (0..N-1) (\e. (f:int->complex) (b + &e * d)) =
      vsum (0..N-1) ((\e. f (&e)) o (\e. num_of_int((b + &e * d) rem &N)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ONCE_REWRITE_TAC[INT_CONG_SYM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC VSUM_INJECTION THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o SPEC `b + &e * d:int`) THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(&x:int == &y) (mod &N)` MP_TAC THENL
     [FIRST_ASSUM(MP_TAC o AP_TERM `(&):num->int`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[INT_REM_EQ] THEN
      UNDISCH_TAC `coprime(d:int,&N)` THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&N:int` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&x:int < &N /\ &y:int < &N` MP_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `x:num` INT_POS) THEN MP_TAC(SPEC `y:num` INT_POS) THEN
    INT_ARITH_TAC) in
  let QR3_SLASH = prove
   (`!k M (C:complex) (c:int) A (u:int) z.
       3 <= k /\ ~(M = 0) /\ A IN congruence_subgroup_0 M /\
           (u * A$2$2 == &1) (mod &M) /\
       z IN upper_halfplane
       ==> modular_slash (&k) A (\w. vsum (0..M-1)
                      (\e. C * eislat k 1
                             (\m. if (&M:int) divides (m - c) then Cx(&1) else
                               Cx(&0))
                             (\m. if (&M:int) divides (m - &e) then Cx(&1) else
                               Cx(&0))
                             w)) z =
           vsum (0..M-1)
             (\e. C * eislat k 1
                    (\m. if (&M:int) divides (m - c * u) then Cx(&1) else
                      Cx(&0))
                    (\m. if (&M:int) divides (m - &e) then Cx(&1) else Cx(&0))
                    z)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(A:mat2)$1$1 * A$2$2 - A$1$2 * A$2$1 = &1` ASSUME_TAC
      THENL
     [UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
      SPEC_TAC(`A:mat2`,`A:mat2`) THEN
      REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(v0:int) (v1:int).
        modular_slash (&k) A
            (eislat k 1
             (\m. if (&M:int) divides (m - v0) then Cx(&1) else Cx(&0))
                             (\n. if (&M:int) divides (n - v1) then Cx(&1) else
                               Cx(&0))) z =
        eislat k 1
          (\m. if (&M:int) divides (m - (v0 * A$1$1 + v1 * A$2$1))
               then Cx(&1) else Cx(&0))
          (\n. if (&M:int) divides (n - (v0 * A$1$2 + v1 * A$2$2))
               then Cx(&1) else Cx(&0)) z`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      MP_TAC(SPECL [`k:num`; `M:num`; `v0:int`; `v1:int`]
        EISLAT_CONG_MODULAR_FORM) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SLASH_VSUM; FINITE_NUMSEG; SLASH_CMUL; ETA_AX] THEN
    SUBGOAL_THEN
     `!e:num. (\m. if (&M:int) divides (m - (c * (A:mat2)$1$1 + &e * A$2$1))
                   then Cx(&1) else Cx(&0)) =
              (\m. if (&M:int) divides (m - c * u) then Cx(&1) else Cx(&0))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:int` THEN
      AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`(A:mat2)$1$1 * A$2$2 - A$1$2 * A$2$1 = &1`;
        `(&M:int) divides (A:mat2)$2$1`; `(u * (A:mat2)$2$2 == &1) (mod &M)`]
        THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`M:num`;
      `\x:int. C * eislat k 1
                  (\m. if (&M:int) divides (m - c * u) then Cx(&1) else Cx(&0))
                  (\m. if (&M:int) divides (m - x) then Cx(&1) else Cx(&0)) z`;
      `c * ((A:mat2)$1$2):int`; `((A:mat2)$2$2):int`] QR3_RESPERM) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(u * (A:mat2)$2$2 == &1) (mod &M)` THEN
        CONV_TAC INTEGER_RULE;
        REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:int` THEN
        AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        UNDISCH_TAC `(x:int == y) (mod &M)` THEN CONV_TAC INTEGER_RULE];
      DISCH_THEN(fun th -> REWRITE_TAC[th])]) in
  let QR3_CX_ISUM = prove
   (`!(f:A->int) s.
       FINITE s
       ==> Cx(real_of_int(isum s f)) = vsum s (\x. Cx(real_of_int(f x)))`,
    GEN_TAC THEN REWRITE_TAC[VSUM_CX; CX_INJ] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[ISUM_CLAUSES; SUM_CLAUSES; int_add_th; int_of_num_th]) in
  let QR3_QCOEFF = prove
   (`!M k (c:int).
       ~(M = 0) /\ 3 <= k /\ ~((&M:int) divides c)
       ==> qcoefficient (&1)
             (\z. vsum (0..M-1)
                    (\e. inv((--(Cx(&2) * Cx pi * ii)) pow k /
                             Cx(&(FACT(k - 1)))) *
                         eislat k 1
                           (\m. if (&M:int) divides (m - c) then Cx(&1)
                                else Cx(&0))
                           (\m. if (&M:int) divides (m - &e) then Cx(&1)
                                else Cx(&0))
                           z)) =
           (\n. Cx(real_of_int
                  (if n = 0 then &0
                   else isum {m | m divides n /\ (&(n DIV m) == c) (mod &M)}
                             (\m. &m pow (k - 1)) +
                        (-- &1) pow k *
                        isum {m | m divides n /\ (&(n DIV m) == --c) (mod &M)}
                             (\m. &m pow (k - 1)))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `~((--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) = Cx(&0))`
    ASSUME_TAC THENL
     [REWRITE_TAC[complex_div; COMPLEX_ENTIRE; COMPLEX_POW_EQ_0;
                  COMPLEX_NEG_EQ_0; COMPLEX_INV_EQ_0; CX_INJ; PI_NZ; II_NZ;
                  REAL_OF_NUM_EQ; FACT_NZ; ARITH_EQ];
      ALL_TAC] THEN
    MATCH_MP_TAC QCOEFF_UNIQUE THEN
    REWRITE_TAC[REAL_LT_01; nome; COMPLEX_DIV_1] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MP_TAC(SPECL [`M:num`; `k:num`; `c:int`; `z:complex`] QR3_SUMQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
      SPEC `inv((--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))))` o
      MATCH_MP SERIES_COMPLEX_LMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `vsum {d | d divides n}
        (\d. (if (&M:int) divides (&(n DIV d) - c) then Cx(&d) pow (k - 1)
              else Cx(&0)) +
             --Cx(&1) pow k *
             (if (&M:int) divides (&(n DIV d) + c) then Cx(&d) pow (k - 1)
              else Cx(&0))) =
      Cx(real_of_int
           (if n = 0 then &0
            else isum {m | m divides n /\ (&(n DIV m) == c) (mod &M)}
                      (\m. &m pow (k - 1)) +
                 (-- &1) pow k *
                 isum {m | m divides n /\ (&(n DIV m) == --c) (mod &M)}
                      (\m. &m pow (k - 1))))`
    SUBST1_TAC THENL
     [ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THENL
       [REWRITE_TAC[DIV_0; INT_SUB_LZERO; INT_ADD_LID; INT_DIVIDES_RNEG;
                    int_of_num_th] THEN
        ASM_REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_MUL_RZERO] THEN
        REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!Q. {m:num | m divides n /\ Q m} = {m | m IN {d | d divides n} /\ Q m}`
      (fun th -> ONCE_REWRITE_TAC[th]) THENL
       [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      REWRITE_TAC[ISUM_RESTRICT_SET] THEN
      ASM_SIMP_TAC[GSYM ISUM_LMUL; GSYM ISUM_ADD; FINITE_DIVISORS] THEN
      ASM_SIMP_TAC[QR3_CX_ISUM; FINITE_DIVISORS] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      BETA_TAC THEN
      SUBGOAL_THEN
       `((&(n DIV d) == c) (mod &M) <=> (&M:int) divides (&(n DIV d) - c)) /\
        ((&(n DIV d) == --c) (mod &M) <=> (&M:int) divides (&(n DIV d) + c))`
      (fun th -> REWRITE_TAC[th]) THENL
       [SPEC_TAC(`&(n DIV d):int`,`x:int`) THEN SPEC_TAC(`&M:int`,`u:int`) THEN
        CONV_TAC INTEGER_RULE;
        ALL_TAC] THEN
      ASM_CASES_TAC `(&M:int) divides (&(n DIV d) - c)` THEN
      ASM_CASES_TAC `(&M:int) divides (&(n DIV d) + c)` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[int_add_th; int_mul_th; int_pow_th; int_neg_th; int_of_num_th;
                  CX_ADD; CX_MUL; CX_POW; CX_NEG] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID]) in
 prove
 (`!M k.
     ~(M = 0) /\ 3 <= k
     ==> ?G:int->complex->complex.
           (!c. modular_form k (congruence_subgroup_1 M) (G c)) /\
           (!c c'. (c == c') (mod &M) ==> G c = G c') /\
           (!c. ~((c == &0) (mod &M))
                ==> is_integral_qexp (G c)
                      (\i:1->num.
                         if i one = 0 then &0
                         else isum {m | m divides i one /\
                                        (&(i one DIV m) == c) (mod &M)}
                                   (\m. &m pow (k - 1)) +
                              (-- &1) pow k *
                              isum {m | m divides i one /\
                                        (&(i one DIV m) == --c) (mod &M)}
                                   (\m. &m pow (k - 1)))) /\
           (!c A z. A IN congruence_subgroup_0 M /\ z IN upper_halfplane
                    ==> modular_slash (&k) A (G c) z = G (c * A$1$1) z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!A. A IN congruence_subgroup_0 M
      ==> (A$1$1 * A$2$2 == &1) (mod &M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                RING_MAT2_COMPONENT]
    THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    SPEC_TAC(`&M:int`,`u:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  EXISTS_TAC
   `\(c:int) (z:complex).
      vsum (0..M-1)
        (\e. inv((--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1)))) *
             eislat k 1
               (\m. if (&M:int) divides (m - c) then Cx(&1) else Cx(&0))
               (\m. if (&M:int) divides (m - &e) then Cx(&1) else Cx(&0))
               z)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!c A u z.
      A IN congruence_subgroup_0 M /\ (u * A$2$2 == &1) (mod &M) /\
          z IN upper_halfplane
      ==> modular_slash (&k) A (\z. vsum (0..M-1)
                           (\e. inv((--(Cx(&2) * Cx pi * ii)) pow k /
                                    Cx(&(FACT(k - 1)))) *
                                eislat k 1
                                  (\m. if (&M:int) divides (m - c) then Cx(&1)
                                       else Cx(&0))
                                  (\m. if (&M:int) divides (m - &e) then Cx(&1)
                                       else Cx(&0))
                                  z)) z =
          vsum (0..M-1)
            (\e. inv((--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1)))) *
                 eislat k 1
                   (\m. if (&M:int) divides (m - c * u) then Cx(&1)
                        else Cx(&0))
                   (\m. if (&M:int) divides (m - &e) then Cx(&1)
                        else Cx(&0))
                   z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QR3_SLASH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:int` THEN
    MP_TAC(ISPECL
     [`k:num`; `principal_congruence_subgroup M`;
      `\(e:num). eislat k 1
                   (\m. if (&M:int) divides (m - c) then Cx(&1) else Cx(&0))
                   (\m. if (&M:int) divides (m - &e) then Cx(&1) else Cx(&0))`;
      `\(e:num). inv((--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))))`;
      `0..M-1`] MODULAR_FORM_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EISLAT_CONG_MODULAR_FORM];
      ALL_TAC] THEN
    REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONGRUENCE_SUBGROUP_1_ALT; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:int`; `A:mat2`; `&1:int`; `z:complex`])
      THEN
    ASM_REWRITE_TAC[INT_MUL_LID; INT_MUL_RID];
    MAP_EVERY X_GEN_TAC [`c:int`; `c':int`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!m:int. (&M:int) divides (m - c) <=> (&M:int) divides (m - c')`
    (fun th -> REWRITE_TAC[th]) THEN
    GEN_TAC THEN UNDISCH_TAC `((c:int) == c') (mod &M)` THEN
    SPEC_TAC(`&M:int`,`u:int`) THEN CONV_TAC INTEGER_RULE;
    X_GEN_TAC `c:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((&M:int) divides c)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(((c:int) == &0) (mod &M))` THEN
      REWRITE_TAC[CONTRAPOS_THM] THEN
      SPEC_TAC(`&M:int`,`u:int`) THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[IS_INTEGRAL_QEXP] THEN ASM_SIMP_TAC[QR3_QCOEFF];
    MAP_EVERY X_GEN_TAC [`c:int`; `A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
                  [`c:int`; `A:mat2`; `(A:mat2)$1$1`; `z:complex`])
      THEN
    ASM_SIMP_TAC[]]);;
