(* ========================================================================= *)
(* Fourier coefficients of the level N Eisenstein series with congruence     *)
(* conditions: for 3 <= k and N <> 0 let G(z) be the sum of 1/(m z + n)^k    *)
(* over the pairs (m,n) of integers with m == v0 and n == v1 (mod N),        *)
(* written eislat k 1 a b z with the indicators a, b of these classes (no    *)
(* new constant). Its width N q-coefficients are: the constant term          *)
(* [N | v0] sum_j 1/(v1 + N j)^k, and for n >= 1                             *)
(*   (-2 pi i)^k / ((k-1)! N^k) sum_{d | n} d^(k-1) ([n/d == v0] e(d v1/N)   *)
(*     + (-1)^k [n/d == -v0] e(-d v1/N)),  e(x) = exp(2 pi i x).             *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   EISLAT_CONG_QCOEFF_ZERO                                                 *)
(*   EISLAT_CONG_QCOEFF                                                      *)
(*     (G is any function equal to the lattice sum on the upper half         *)
(*     plane, and the class v in (Z/N)^2 is given by integers v0, v1)        *)
(*   EISLAT_CONG_MODULAR_FORM                                                *)
(*     (the lattice sum is a modular form of weight k for Gamma(N),          *)
(*     and its slash by A in SL2(Z) is the lattice sum for the class         *)
(*     (v0,v1) A)                                                            *)
(*   EISLAT_CONG_QCOEFF_EQ                                                   *)
(*     (the two coefficient formulas in one statement, by cases on n = 0,    *)
(*     for the lattice sum itself)                                           *)
(*   EISLAT_CONG_SUM_QEXPANSION                                              *)
(*     (for N not dividing a and k even, the sum over the classes e mod N    *)
(*     of the lattice sums for (a,e) is a q-expansion in exp(2 pi i z))      *)
(*   EISLAT_CONG_GAMMA1_WEIGHT4                                              *)
(*     (for 3 <= M and c coprime to M, (k-1)!/(-2 pi i)^k times the sum      *)
(*     over e mod M of the weight-4 lattice sums for (c,e) is a modular      *)
(*     form for Gamma1(M) whose width-1 q-coefficients are the sums of       *)
(*     d^3 over the divisors d of n with n/d == c or -c (mod M), and its     *)
(*     slash by A in Gamma0(M) is the form for c u, u d(A) == 1 (mod M))     *)
(*                                                                           *)
(* Route: in each row m of the lattice sum the terms with n == v1 (mod N)    *)
(* give N^-k lip k ((m z + v1)/N) (ZSUMS_LIPSCHITZ); the row -m is (-1)^k    *)
(* times the row m for -v1, and the row 0 is the constant term. Regrouping   *)
(* by m l (LAMBERT_SERIES_CHAR, twice) gives the q-expansion                 *)
(* (EISLAT_CONG_QEXPANSION; its helpers are local lets with prefix QF_), and *)
(* QCOEFF_UNIQUE gives all coefficients                                      *)
(* (EISLAT_CONG_QCOEFF_FUN). Modular form: SLASH_EISLAT and the              *)
(* bijection x -> x A of Z^2 (USUM_BIJECTION_EQ) move the class (v0,v1)      *)
(* to (v0,v1) A, Gamma(N) fixes it, and the q-expansion gives the            *)
(* holomorphy (EISLAT_CONG_MODULAR_FORM).                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 8 theorems of this file are kept.    *)

needs "FLT/mf_eischar.ml";;

let EISLAT_CONG_QEXPANSION =
  let QF_ROW_REINDEX = prove
   (`!N r (f:int->complex).
       ~(N = 0)
       ==> family_sum (:int)
             (\n. (if (&N:int) divides (n - r) then Cx(&1) else Cx(&0)) *
                  f n) =
           family_sum (:int) (\j. f(r + &N * j))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `family_sum (IMAGE (\j. r + &N * j) (:int))
           (\n. (if (&N:int) divides (n - r) then Cx(&1) else Cx(&0)) *
                (f:int->complex) n)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[family_sum] THEN AP_TERM_TAC THEN ABS_TAC THEN
      MATCH_MP_TAC FAMILY_SUMS_SUPERSET THEN
      REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE; int_divides] THEN
      X_GEN_TAC `n:int` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
      ASM_MESON_TAC[INT_ARITH `!n r a x:int. n - r = a * x ==> n = r + a * x`];
      MP_TAC(ISPECL
       [`\j:int. r + &N * j`; `(:int)`;
        `\n. (if (&N:int) divides (n - r) then Cx(&1) else Cx(&0)) *
             (f:int->complex) n`] FAMILY_SUM_REINDEX) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_UNIV; INT_EQ_ADD_LCANCEL; INT_EQ_MUL_LCANCEL;
                    INT_OF_NUM_EQ] THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
      X_GEN_TAC `j:int` THEN
      SUBGOAL_THEN `(&N:int) divides ((r + &N * j) - r)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
      REWRITE_TAC[int_divides] THEN EXISTS_TAC `j:int` THEN INT_ARITH_TAC]) in
  let QF_ROW_POS = prove
   (`!k N m r z.
       3 <= k /\ ~(N = 0) /\ 1 <= m /\ z IN upper_halfplane
       ==> family_sum (:int)
             (\j. inv((Cx(&m) * z + Cx(real_of_int (r + &N * j))) pow k)) =
           inv(Cx(&N) pow k) *
           ((--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) *
            qps (k - 1) ((Cx(&m) * z + Cx(real_of_int r)) / Cx(&N)))`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `w = (Cx(&m) * z + Cx(real_of_int r)) / Cx(&N)` THEN
    SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `(w:complex) IN upper_halfplane` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN UNDISCH_TAC `(z:complex) IN upper_halfplane` THEN
      REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_DIV_CX; IM_ADD; IM_MUL_CX;
                  IM_CX;
                  REAL_ADD_RID] THEN
      DISCH_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_MUL; ALL_TAC] THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. inv((Cx(&m) * z + Cx(real_of_int (r + &N * j))) pow k) =
          inv(Cx(&N) pow k) * inv((w + Cx(real_of_int j)) pow k)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_INV_MUL; GSYM COMPLEX_POW_MUL] THEN
      AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "w" THEN
      REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; CX_ADD; CX_MUL] THEN
      UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN
    MP_TAC(SPECL [`k:num`; `\n:int. Cx(&1)`; `&1:int`; `w:complex`]
      EISLAT_ROW_USUMMABLE) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL;
                    COMPLEX_MUL_LID; int_of_num_th] THEN
    DISCH_THEN(MP_TAC o MATCH_MP USUMS_USUM) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC ZSUMS_UNIQUE THEN
    EXISTS_TAC `\n. inv((w + Cx(real_of_int n)) pow k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC USUM_ZSUM;
      MATCH_MP_TAC ZSUMS_LIPSCHITZ THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC] THEN
    MP_TAC(SPECL [`k:num`; `\n:int. Cx(&1)`; `&1:int`; `w:complex`]
      EISLAT_ROW_USUMMABLE) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL;
                    COMPLEX_MUL_LID; int_of_num_th]) in
  let QF_ROW_USUMMABLE = prove
   (`!k N c r z.
       3 <= k /\ ~(N = 0) /\ z IN upper_halfplane
       ==> family_summable (:int)
             (\j. inv((Cx(real_of_int c) * z +
                       Cx(real_of_int (r + &N * j))) pow k))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\j:int. r + &N * j`; `(:int)`;
      `\n:int. inv((Cx(real_of_int c) * z + Cx(real_of_int n)) pow k)`]
      FAMILY_SUMMABLE_REINDEX) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_UNIV; INT_EQ_ADD_LCANCEL; INT_EQ_MUL_LCANCEL;
                  INT_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `(:int)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN
    MP_TAC(SPECL [`k:num`; `\n:int. Cx(&1)`; `c:int`; `z:complex`]
      EISLAT_ROW_USUMMABLE) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL;
                    COMPLEX_MUL_LID] THEN
    REWRITE_TAC[ETA_AX]) in
  let QF_ROW_NEG = prove
   (`!k N m r z.
       3 <= k /\ ~(N = 0) /\ 1 <= m /\ z IN upper_halfplane
       ==> family_sum (:int)
             (\j. inv((Cx(--(&m)) * z + Cx(real_of_int (r + &N * j))) pow k)) =
           --Cx(&1) pow k *
           family_sum (:int)
             (\j. inv((Cx(&m) * z + Cx(real_of_int (--r + &N * j))) pow k))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!f:int->complex. family_sum (:int) f =
        family_sum (:int) (\j. f(--j))`
     (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`(--):int->int`; `(:int)`; `f:int->complex`]
        FAMILY_SUM_REINDEX) THEN
      REWRITE_TAC[INT_EQ_NEG2; o_DEF] THEN
      SUBGOAL_THEN `IMAGE (--) (:int) = (:int)` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[INT_NEG_NEG];
        MESON_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!j. inv((Cx(--(&m)) * z + Cx(real_of_int (r + &N * --j))) pow k) =
          --Cx(&1) pow k *
          inv((Cx(&m) * z + Cx(real_of_int (--r + &N * j))) pow k)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      SUBGOAL_THEN
       `Cx(--(&m)) * z + Cx(real_of_int (r + &N * --j)) =
        --Cx(&1) * (Cx(&m) * z + Cx(real_of_int (--r + &N * j)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[int_add_th; int_mul_th; int_neg_th; int_of_num_th;
                    CX_ADD; CX_MUL; CX_NEG] THEN CONV_TAC COMPLEX_RING;
        REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_INV_MUL; GSYM COMPLEX_POW_INV;
                    COMPLEX_INV_NEG; COMPLEX_INV_1]];
      ALL_TAC] THEN
    MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN
    MATCH_MP_TAC USUMS_USUM THEN
    MP_TAC(SPECL [`k:num`; `N:num`; `&m:int`; `--r:int`; `z:complex`]
      QF_ROW_USUMMABLE) THEN
    ASM_REWRITE_TAC[int_of_num_th]) in
  let QF_QPS = prove
   (`!j N m r z.
       ~(N = 0)
       ==> qps j ((Cx(&m) * z + Cx(real_of_int r)) / Cx(&N)) =
           infsum (from 1)
             (\l. cexp(Cx(&2) * Cx pi * ii * Cx(&l * real_of_int r) / Cx(&N)) *
                  Cx(&l) pow j * (nome (&N) z pow m) pow l)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    REWRITE_TAC[qps] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `l:num` THEN REWRITE_TAC[nome; GSYM CEXP_N] THEN
    MATCH_MP_TAC(COMPLEX_RING `x = a * y ==> b * x = a * b * y:complex`) THEN
    REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[CX_MUL] THEN UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD) in
  let QF_ROWS = prove
   (`!k a b z.
       3 <= k /\ (!m. norm(a m) <= &1) /\ (!n. norm(b n) <= &1) /\
           z IN upper_halfplane
       ==> ((\i. a i *
                 family_sum (:int)
                   (\j. b j * inv((Cx(&1 * real_of_int i) * z +
                                   Cx(real_of_int j)) pow k)))
            family_sums (eislat k 1 a b z)) (:int)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(:int)`; `(:int)`;
      `\x:int#int. (a:int->complex) (FST x) * (b:int->complex) (SND x) *
                   inv((Cx(&1 * real_of_int(FST x)) * z +
                        Cx(real_of_int(SND x))) pow k)`] FAMILY_SUMS_FST) THEN
    ASM_SIMP_TAC[CROSS_UNIV; EISLAT_USUMMABLE; GSYM eislat; ARITH_EQ] THEN
    REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
    REWRITE_TAC[IN_UNIV; FST; SND] THEN
    X_GEN_TAC `i:int` THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN MATCH_MP_TAC USUMS_USUM THEN
    MP_TAC(SPECL [`k:num`; `b:int->complex`; `&1 * i:int`; `z:complex`]
      EISLAT_ROW_USUMMABLE) THEN
    ASM_REWRITE_TAC[int_mul_th; int_of_num_th]) in
  let QF_ZFOLD = prove
   (`!k N v0 v1 z.
       3 <= k /\ ~(N = 0) /\ z IN upper_halfplane
       ==> zfold (\i. (if (&N:int) divides (i - v0) then Cx(&1) else Cx(&0)) *
                      family_sum (:int)
                        (\j. (if (&N:int) divides (j - v1) then Cx(&1)
                              else Cx(&0)) *
                             inv((Cx(&1 * real_of_int i) * z +
                                  Cx(real_of_int j)) pow k))) =
           \n. if n = 0
               then (if (&N:int) divides v0
                     then family_sum (:int)
                            (\j. inv((Cx(real_of_int v1) +
                                      Cx(&N) * Cx(real_of_int j)) pow k))
                     else Cx(&0))
               else (inv(Cx(&N) pow k) *
                     (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1)))) *
                    ((if (&N:int) divides (&n - v0) then Cx(&1) else Cx(&0)) *
                     infsum (from 1)
                       (\l. cexp(Cx(&2) * Cx pi * ii *
                                 Cx(&l * real_of_int v1) / Cx(&N)) *
                            Cx(&l) pow (k - 1) * (nome (&N) z pow n) pow l) +
                     --Cx(&1) pow k *
                     ((if (&N:int) divides (&n + v0) then Cx(&1) else Cx(&0)) *
                      infsum (from 1)
                        (\l. cexp(Cx(&2) * Cx pi * ii *
                                  Cx(&l * real_of_int (--v1)) / Cx(&N)) *
                             Cx(&l) pow (k - 1) * (nome (&N) z pow
                               n) pow l)))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; zfold] THEN
    X_GEN_TAC `n:num` THEN ASM_SIMP_TAC[QF_ROW_REINDEX] THEN
    COND_CASES_TAC THENL
     [REWRITE_TAC[int_of_num_th; REAL_MUL_RZERO; COMPLEX_MUL_LZERO;
                  COMPLEX_ADD_LID; INT_SUB_LZERO; INT_DIVIDES_RNEG] THEN
      REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; CX_ADD; CX_MUL] THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[int_of_num_th; int_neg_th; REAL_MUL_LID] THEN
    ASM_SIMP_TAC[QF_ROW_NEG] THEN ASM_SIMP_TAC[QF_ROW_POS] THEN
    ASM_SIMP_TAC[QF_QPS] THEN REWRITE_TAC[int_neg_th] THEN
    SUBGOAL_THEN `(&N:int) divides (--(&n) - v0) <=> (&N:int) divides (&n + v0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[INT_ARITH `--x - y:int = --(x + y)`; INT_DIVIDES_RNEG];
      CONV_TAC COMPLEX_RING]) in
  let QF_SUMS_COMBINE = prove
   (`!c0 K s (g1:num->complex) (g2:num->complex) (d1:num->complex)
       (d2:num->complex) L1 L2 q (e:complex).
       ((\n. if n = 0 then c0 else K * (g1 n + s * g2 n)) sums (e - c0))
         (from 1) /\
       (g1 sums L1) (from 1) /\ (g2 sums L2) (from 1) /\
       ((\n. d1 n * q pow n) sums L1) (from 1) /\
       ((\n. d2 n * q pow n) sums L2) (from 1)
       ==> ((\n. (if n = 0 then c0 else K * (d1 n + s * d2 n)) * q pow n)
            sums e) (from 0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `((\n. K * (g1 n + s * g2 n)) sums (K * (L1 + s * L2))) (from 1)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN MATCH_MP_TAC SERIES_ADD THEN
      ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
      ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN `e - c0:complex = K * (L1 + s * L2)` ASSUME_TAC THENL
     [MATCH_MP_TAC SERIES_UNIQUE THEN
      MAP_EVERY EXISTS_TAC
       [`\n:num. (K:complex) * ((g1:num->complex) n + (s:complex) * g2 n)`;
        `from 1`] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `((\n. if n = 0 then (c0:complex)
              else (K:complex) * ((g1:num->complex) n + (s:complex) * g2 n))
         sums ((e:complex) - c0)) (from 1)` THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
      REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((\n. (if n = 0 then c0 else K * (d1 n + s * d2 n)) * q pow n) sums
       (K * (L1 + s * L2))) (from 1)`
    MP_TAC THENL
     [MATCH_MP_TAC SUMS_EQ THEN
      EXISTS_TAC `\n. (K:complex) * ((d1:num->complex) n * (q:complex) pow n +
                                  (s:complex) * ((d2:num->complex) n * q
                                    pow n))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
        CONV_TAC COMPLEX_RING;
        MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN MATCH_MP_TAC SERIES_ADD THEN
        ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
        ASM_REWRITE_TAC[ETA_AX]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `0` o MATCH_MP
               (REWRITE_RULE[IMP_CONJ] SUMS_OFFSET_REV)) THEN
    REWRITE_TAC[ARITH; NUMSEG_SING; VSUM_SING; complex_pow;
      COMPLEX_MUL_RID] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `(e:complex) - c0 = K * (L1 + s * L2)` THEN
    CONV_TAC COMPLEX_RING) in
  let QF_CEXP_NORM = prove
   (`!t x. norm(cexp(Cx(&2) * Cx pi * ii * Cx t / Cx x)) <= &1`,
    REWRITE_TAC[NORM_CEXP; RE_MUL_CX; RE_MUL_II; IM_DIV_CX; IM_CX] THEN
    REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_NEG_0; REAL_MUL_RZERO;
                REAL_EXP_0; REAL_LE_REFL]) in
  prove
   (`!k N v0 v1 z.
       3 <= k /\ ~(N = 0) /\ z IN upper_halfplane
       ==> ((\n. (if n = 0
                  then (if (&N:int) divides v0
                        then family_sum (:int)
                               (\j. inv((Cx(real_of_int v1) +
                                         Cx(&N) * Cx(real_of_int j)) pow k))
                        else Cx(&0))
                  else (inv(Cx(&N) pow k) *
                        (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1)))) *
                       (dsigmachar
                          (\n. if (&N:int) divides (&n - v0) then Cx(&1)
                               else Cx(&0))
                          (\l. cexp(Cx(&2) * Cx pi * ii *
                                    Cx(&l * real_of_int v1) / Cx(&N)))
                          (k - 1) n +
                        --Cx(&1) pow k *
                        dsigmachar
                          (\n. if (&N:int) divides (&n + v0) then Cx(&1)
                               else Cx(&0))
                          (\l. cexp(Cx(&2) * Cx pi * ii *
                                    Cx(&l * real_of_int (--v1)) / Cx(&N)))
                          (k - 1) n)) *
                 nome (&N) z pow n) sums
            eislat k 1
              (\m. if (&N:int) divides (m - v0) then Cx(&1) else Cx(&0))
              (\n. if (&N:int) divides (n - v1) then Cx(&1) else Cx(&0)) z)
           (from 0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:num`; `\m:int. if (&N:int) divides (m - v0) then Cx(&1) else Cx(&0)`;
      `\n:int. if (&N:int) divides (n - v1) then Cx(&1) else Cx(&0)`;
      `z:complex`] QF_ROWS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP USUMS_ZSUMS) THEN REWRITE_TAC[zsums] THEN
    ASM_SIMP_TAC[QF_ZFOLD] THEN
    DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP
               (REWRITE_RULE[IMP_CONJ] SUMS_OFFSET)) THEN
    REWRITE_TAC[ARITH; NUMSEG_SING; VSUM_SING] THEN DISCH_TAC THEN
    SUBGOAL_THEN `norm(nome (&N) z) < &1` ASSUME_TAC THENL
     [MP_TAC(SPECL [`&N:real`; `z:complex`] QNOME_IN_BALL) THEN
      ASM_REWRITE_TAC[IN_BALL_CX0; REAL_OF_NUM_LT; LT_NZ];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(SPECL
     [`\n:num. if (&N:int) divides (&n - v0) then Cx(&1) else Cx(&0)`;
      `\l:num. cexp(Cx(&2) * Cx pi * ii * Cx(&l * real_of_int v1) / Cx(&N))`;
      `k - 1`; `nome (&N) z`] LAMBERT_SERIES_CHAR)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[QF_CEXP_NORM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN REAL_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `L1:complex` STRIP_ASSUME_TAC)] THEN
    MP_TAC(BETA_RULE(SPECL
     [`\n:num. if (&N:int) divides (&n + v0) then Cx(&1) else Cx(&0)`;
      `\l:num. cexp(Cx(&2) * Cx pi * ii * Cx(&l * real_of_int (--v1)) /
                    Cx(&N))`;
      `k - 1`; `nome (&N) z`] LAMBERT_SERIES_CHAR)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[QF_CEXP_NORM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN REAL_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `L2:complex` STRIP_ASSUME_TAC)] THEN
    MATCH_MP_TAC QF_SUMS_COMBINE THEN
    MAP_EVERY EXISTS_TAC
     [`\n:num. (if (&N:int) divides (&n - v0) then Cx(&1) else Cx(&0)) *
               infsum (from 1)
                 (\l. cexp(Cx(&2) * Cx pi * ii *
                           Cx(&l * real_of_int v1) / Cx(&N)) *
                      Cx(&l) pow (k - 1) * (nome (&N) z pow n) pow l)`;
      `\n:num. (if (&N:int) divides (&n + v0) then Cx(&1) else Cx(&0)) *
               infsum (from 1)
                 (\l. cexp(Cx(&2) * Cx pi * ii *
                           Cx(&l * real_of_int (--v1)) / Cx(&N)) *
                      Cx(&l) pow (k - 1) * (nome (&N) z pow n) pow l)`;
      `L1:complex`; `L2:complex`] THEN
    ASM_REWRITE_TAC[]);;

let EISLAT_CONG_QCOEFF_FUN = prove
 (`!k N v0 v1 (G:complex->complex).
     3 <= k /\ ~(N = 0) /\
     (!z. z IN upper_halfplane
          ==> G z =
              eislat k 1
                (\m. if (&N:int) divides (m - v0) then Cx(&1) else Cx(&0))
                (\n. if (&N:int) divides (n - v1) then Cx(&1) else Cx(&0)) z)
     ==> qcoefficient (&N) G =
         (\n. (if n = 0
                then (if (&N:int) divides v0
                      then family_sum (:int)
                             (\j. inv((Cx(real_of_int v1) +
                                       Cx(&N) * Cx(real_of_int j)) pow k))
                      else Cx(&0))
                else (inv(Cx(&N) pow k) *
                      (--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1)))) *
                     (dsigmachar
                        (\n. if (&N:int) divides (&n - v0) then Cx(&1)
                             else Cx(&0))
                        (\l. cexp(Cx(&2) * Cx pi * ii *
                                  Cx(&l * real_of_int v1) / Cx(&N)))
                        (k - 1) n +
                      --Cx(&1) pow k *
                      dsigmachar
                        (\n. if (&N:int) divides (&n + v0) then Cx(&1)
                             else Cx(&0))
                        (\l. cexp(Cx(&2) * Cx pi * ii *
                                  Cx(&l * real_of_int (--v1)) / Cx(&N)))
                        (k - 1) n)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; EISLAT_CONG_QEXPANSION]);;

let EISLAT_CONG_MODULAR_FORM =
  let EISCONG_CLASS_SL2 = prove
   (`!(N:int) (p:int) (q:int) (r:int) (s:int) (x:int) (y:int).
       p * s - q * r = &1
       ==> (N divides (x * p + y * r) /\ N divides (x * q + y * s) <=>
            N divides x /\ N divides y)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN CONJ_TAC THEN
      POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN CONV_TAC INTEGER_RULE;
      CONV_TAC INTEGER_RULE]) in
  let EISCONG_SL2_BIJ = prove
   (`!(p:int) (q:int) (r:int) (s:int).
       p * s - q * r = &1
       ==> (!y:int#int. ?x:int#int.
              (FST x * p + SND x * r,FST x * q + SND x * s) = y) /\
           (!x y:int#int.
              (FST x * p + SND x * r,FST x * q + SND x * s) =
              (FST y * p + SND y * r,FST y * q + SND y * s)
              ==> x = y)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; PAIR_EQ] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`y1:int`; `y2:int`] THEN
      MAP_EVERY EXISTS_TAC [`y1 * s - y2 * r:int`; `y2 * p - y1 * q:int`] THEN
      CONJ_TAC THEN UNDISCH_TAC `p * s - q * r:int = &1` THEN CONV_TAC INT_RING;
      MAP_EVERY X_GEN_TAC [`x1:int`; `x2:int`; `y1:int`; `y2:int`] THEN
      STRIP_TAC THEN CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN
      CONV_TAC INT_RING]) in
  let EISCONG_IND_NORM = prove
   (`!P. norm(if P then Cx(&1) else Cx(&0)) <= &1`,
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_NORM_CX] THEN
    REAL_ARITH_TAC) in
  let EISCONG_SLASH = prove
   (`!k N (v0:int) (v1:int) A z.
       3 <= k /\ A IN group_carrier modular_group /\ z IN upper_halfplane
       ==> modular_slash (&k) A (eislat k 1
                    (\m. if (&N:int) divides (m - v0) then Cx(&1) else Cx(&0))
                    (\n. if (&N:int) divides (n - v1) then Cx(&1) else Cx(&0)))
                        z =
           eislat k 1
             (\m. if (&N:int) divides (m - (v0 * A$1$1 + v1 * A$2$1))
                  then Cx(&1) else Cx(&0))
             (\n. if (&N:int) divides (n - (v0 * A$1$2 + v1 * A$2$2))
                  then Cx(&1) else Cx(&0)) z`,
    let IND_MUL = prove
     (`!P Q. (if P then Cx(&1) else Cx(&0)) * (if Q then Cx(&1) else Cx(&0)) =
             (if P /\ Q then Cx(&1) else Cx(&0))`,
      REPEAT GEN_TAC THEN MAP_EVERY ASM_CASES_TAC [`P:bool`; `Q:bool`] THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO]) in
    REWRITE_TAC[FORALL_MAT2; RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC
     [`k:num`; `N:num`; `v0:int`; `v1:int`;
      `p:int`; `q:int`; `r:int`; `s:int`; `z:complex`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[SLASH_EISLAT; EISCONG_IND_NORM; ARITH_EQ] THEN
    REWRITE_TAC[eislat; INT_MUL_LID; REAL_MUL_LID] THEN
    SUBGOAL_THEN `p * s - q * r:int = &1` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM IN_MODULAR_GROUP_MAT2]; ALL_TAC] THEN
    MP_TAC(SPECL [`p:int`; `q:int`; `r:int`; `s:int`] EISCONG_SL2_BIJ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC USUM_BIJECTION_EQ THEN
    EXISTS_TAC `\x:int#int. (FST x * p + SND x * r,FST x * q + SND x * s)` THEN
    ASM_REWRITE_TAC[FST; SND] THEN X_GEN_TAC `x:int#int` THEN
    SUBGOAL_THEN
     `!u w:int. (FST(x:int#int) * u + SND x * w) - (v0 * u + v1 * w) =
                (FST x - v0) * u + (SND x - v1) * w`
     (fun th -> REWRITE_TAC[th]) THENL [INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; IND_MUL] THEN
    ASM_SIMP_TAC[EISCONG_CLASS_SL2]) in
  prove
   (`!k N (v0:int) (v1:int).
       3 <= k /\ ~(N = 0)
       ==> modular_form k (principal_congruence_subgroup N)
             (eislat k 1
                (\m. if (&N:int) divides (m - v0) then Cx(&1) else Cx(&0))
                (\n. if (&N:int) divides (n - v1) then Cx(&1) else Cx(&0))) /\
           (!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
                  ==> modular_slash (&k) A (eislat k 1
                                  (\m. if (&N:int) divides (m - v0) then Cx(&1)
                                       else Cx(&0))
                                  (\n. if (&N:int) divides (n - v1) then Cx(&1)
                                       else Cx(&0))) z =
                      eislat k 1
                        (\m. if (&N:int) divides
                                  (m - (v0 * A$1$1 + v1 * A$2$1))
                             then Cx(&1) else Cx(&0))
                        (\n. if (&N:int) divides
                                  (n - (v0 * A$1$2 + v1 * A$2$2))
                             then Cx(&1) else Cx(&0)) z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC EISCONG_SLASH THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC QEXPANSION_HOLOMORPHIC THEN EXISTS_TAC `&N:real` THEN
      EXISTS_TAC
       `qcoefficient (&N)
          (eislat k 1
            (\m. if (&N:int) divides (m - v0) then Cx(&1) else Cx(&0))
            (\n. if (&N:int) divides (n - v1) then Cx(&1) else Cx(&0)))` THEN
      MP_TAC(SPECL
       [`k:num`; `N:num`; `v0:int`; `v1:int`;
        `eislat k 1
          (\m. if (&N:int) divides (m - v0) then Cx(&1) else Cx(&0))
          (\n. if (&N:int) divides (n - v1) then Cx(&1) else Cx(&0))`]
       EISLAT_CONG_QCOEFF_FUN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[REAL_OF_NUM_LT; LT_NZ; EISLAT_CONG_QEXPANSION];
      REWRITE_TAC[FORALL_MAT2; IN_GAMMAN] THEN
      MAP_EVERY X_GEN_TAC
       [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(ring_mat2 a b c d:mat2)`; `z:complex`])
      THEN
      ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT]
      THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID] THEN
      SUBGOAL_THEN
       `!m:int. (&N:int) divides (m - (v0 * a + v1 * c)) <=>
                (&N:int) divides (m - v0)`
       (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN
        MAP_EVERY UNDISCH_TAC
         [`(a:int == &1) (mod &N)`; `(c:int == &0) (mod &N)`] THEN
        CONV_TAC INTEGER_RULE;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!n:int. (&N:int) divides (n - (v0 * b + v1 * d)) <=>
                (&N:int) divides (n - v1)`
       (fun th -> REWRITE_TAC[th]) THEN
      GEN_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`(b:int == &0) (mod &N)`; `(d:int == &1) (mod &N)`] THEN
      CONV_TAC INTEGER_RULE;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC EISLAT_SLASH_BOUNDED THEN
      ASM_SIMP_TAC[ARITH_EQ; EISCONG_IND_NORM]]);;

let EISLAT_CONG_QCOEFF_ZERO = prove
 (`!k N v0 v1 (G:complex->complex).
     3 <= k /\ ~(N = 0) /\
     (!z. z IN upper_halfplane
          ==> G z =
              eislat k 1
                (\m. if (&N:int) divides (m - v0) then Cx(&1) else Cx(&0))
                (\n. if (&N:int) divides (n - v1) then Cx(&1) else Cx(&0)) z)
     ==> qcoefficient (&N) G 0 =
         if (&N:int) divides v0
         then family_sum (:int)
                (\n. inv((Cx(real_of_int v1) + Cx(&N) * Cx(real_of_int n))
                         pow k))
         else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `N:num`; `v0:int`; `v1:int`; `G:complex->complex`]
    EISLAT_CONG_QCOEFF_FUN) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[]);;

let EISLAT_CONG_QCOEFF = prove
 (`!k N v0 v1 (G:complex->complex) n.
     3 <= k /\ ~(N = 0) /\
     (!z. z IN upper_halfplane
          ==> G z =
              eislat k 1
                (\m. if (&N:int) divides (m - v0) then Cx(&1) else Cx(&0))
                (\n. if (&N:int) divides (n - v1) then Cx(&1) else Cx(&0)) z)
                    /\
     1 <= n
     ==> qcoefficient (&N) G n =
         (--(Cx(&2) * Cx pi * ii)) pow k /
         (Cx(&(FACT(k - 1))) * Cx(&N) pow k) *
         vsum {d | d divides n}
           (\d. Cx(&d) pow (k - 1) *
                ((if (&N:int) divides (&(n DIV d) - v0)
                  then cexp(Cx(&2) * Cx pi * ii *
                            Cx(&d * real_of_int v1) / Cx(&N))
                  else Cx(&0)) +
                 --Cx(&1) pow k *
                 (if (&N:int) divides (&(n DIV d) + v0)
                  then cexp(--(Cx(&2) * Cx pi * ii *
                               Cx(&d * real_of_int v1) / Cx(&N)))
                  else Cx(&0))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `N:num`; `v0:int`; `v1:int`; `G:complex->complex`]
    EISLAT_CONG_QCOEFF_FUN) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `inv(Cx(&N) pow k) * (--(Cx(&2) * Cx pi * ii)) pow k /
    Cx(&(FACT(k - 1))) =
    (--(Cx(&2) * Cx pi * ii)) pow k / (Cx(&(FACT(k - 1))) * Cx(&N) pow k)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(Cx(&N) = Cx(&0)) /\ ~(Cx(&(FACT(k - 1))) = Cx(&0))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; FACT_NZ]; ALL_TAC] THEN
    CONV_TAC COMPLEX_FIELD;
    AP_TERM_TAC] THEN
  REWRITE_TAC[dsigmachar] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD; FINITE_DIVISORS] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  REWRITE_TAC[int_neg_th; REAL_MUL_RNEG] THEN
  SUBGOAL_THEN
   `!t. Cx(&2) * Cx pi * ii * Cx(--t) / Cx(&N) =
        --(Cx(&2) * Cx pi * ii * Cx t / Cx(&N))`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[CX_NEG; complex_div] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN CONV_TAC COMPLEX_RING);;

let EISLAT_CONG_QCOEFF_EQ = prove
 (`!k N v0 v1 n.
     3 <= k /\ ~(N = 0)
     ==> qcoefficient (&N)
           (eislat k 1
              (\m. if (&N:int) divides (m - v0) then Cx(&1) else Cx(&0))
              (\m. if (&N:int) divides (m - v1) then Cx(&1) else Cx(&0)))
           n =
         if n = 0
         then if (&N:int) divides v0
              then family_sum (:int)
                     (\j. inv((Cx(real_of_int v1) +
                               Cx(&N) * Cx(real_of_int j)) pow k))
              else Cx(&0)
         else (--(Cx(&2) * Cx pi * ii)) pow k /
              (Cx(&(FACT(k - 1))) * Cx(&N) pow k) *
              vsum {d | d divides n}
                (\d. Cx(&d) pow (k - 1) *
                     ((if (&N:int) divides (&(n DIV d) - v0)
                       then cexp(Cx(&2) * Cx pi * ii *
                                 Cx(&d * real_of_int v1) / Cx(&N))
                       else Cx(&0)) +
                      --Cx(&1) pow k *
                      (if (&N:int) divides (&(n DIV d) + v0)
                       then cexp(--(Cx(&2) * Cx pi * ii *
                                    Cx(&d * real_of_int v1) / Cx(&N)))
                       else Cx(&0))))`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN MATCH_MP_TAC EISLAT_CONG_QCOEFF_ZERO THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC EISLAT_CONG_QCOEFF THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC]);;
