(* ========================================================================= *)
(* The q-expansion of the Weierstrass function.                              *)
(* For t in the upper half-plane, |Im z| < Im t and z off the lattice Z t +  *)
(* Z, with u = e^(2 pi i z) and q = e^(2 pi i t):                            *)
(*                                                                           *)
(*   WP_QEXPANSION and WP_QEXPANSION_EQ:                                     *)
(*     wp t z = (2 pi i)^2 (1/12 + u/(1-u)^2                                 *)
(*              + sum_(n>=1) wpqcoeff u n q^n),                              *)
(*   where wpqcoeff u n = sum_(d|n) d (u^d + u^-d - 2).                      *)
(*                                                                           *)
(*   WP_LAMBERT_SERIES: the Lambert form, wp t z / (2 pi i)^2 - 1/12 -       *)
(*   u/(1-u)^2 = sum_(m>=1) (S(u q^m) + S(q^m / u) - 2 S(q^m)) with          *)
(*   S(x) = sum_(j>=1) j x^j (qps 1).                                        *)
(*                                                                           *)
(* Proofs. wp t z is an absolutely convergent sum over Z^2                   *)
(* (WPTERM_USUMMABLE), hence the two-sided sum over m of its rows (WP_ROWS). *)
(* Row m is lip 2 (z - m t) minus the m-th row of E2 (WP_ROW, from LIP_2_COT *)
(* and E2_ROW_0, E2_ROW_NZ), lip 2 z = (2 pi i)^2 u/(1-u)^2 off the integers *)
(* (LIP_2_EXP), and lip 2 w = (2 pi i)^2 qps 1 w on the upper half-plane     *)
(* (LIP_2_QPS, from                                                          *)
(* LIPSCHITZ), which gives the rows m and -m together (WP_ROW_PAIR). The     *)
(* double series is absolutely summable for |q| < |u| < 1/|q|                *)
(* (LAMBERT_POW_USUMMABLE, WP_LAMBERT_USUMMABLE), so grouping by n = m j     *)
(* gives the divisor sums (LAMBERT_SERIES_USUMMABLE, LAMBERT_FIBRE_GEN).     *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 19 theorems of this file are kept.  *)

needs "FLT/mf_eisconst.ml";;
needs "FLT/mf_weierstrass.ml";;
let mf_wpqexp_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The rows of wp: as an absolutely convergent sum over Z^2, wp t z is the   *)
(* two-sided sum over m of the row sums over n, and row m is lip 2 (z - m t) *)
(* minus the m-th row of E2.                                                 *)
(* ------------------------------------------------------------------------- *)

let WP_ROWS = prove
 (`!t z. t IN upper_halfplane
         ==> zsums (\m. family_sum (:int) (\n. wpterm t z (m,n))) (wp t z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC USUMS_ZSUMS THEN REWRITE_TAC[wp] THEN
  MP_TAC(ISPECL [`(:int)`; `(:int)`; `wpterm t z`] FAMILY_SUMS_FST) THEN
  REWRITE_TAC[CROSS_UNIV] THEN ASM_SIMP_TAC[WPTERM_USUMMABLE]);;

let LIP_2_ZSUMS = prove
 (`!w. ~(csin(Cx pi * w) = Cx(&0))
       ==> zsums (\n. inv((w + Cx(real_of_int n)) pow 2)) (lip 2 w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lip] THEN MATCH_MP_TAC ZSUMS_ZSUM THEN
  REWRITE_TAC[zsummable] THEN ASM_MESON_TAC[LIP_2_COT]);;

let LIP_2_NEG = prove
 (`!w. lip 2 (--w) = lip 2 w`,
  GEN_TAC THEN REWRITE_TAC[lip; zsum] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o ABS_CONV) [GSYM ZSUMS_NEG_ARG] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; int_neg_th; CX_NEG] THEN GEN_TAC THEN
  AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let CSIN_PI_LATTICE = prove
 (`!t z m. ~(z IN lattice t)
           ==> ~(csin(Cx pi * (z - Cx(real_of_int m) * t)) = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTRAPOS_THM; CSIN_EQ_0; IN_LATTICE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(m:int,int_of_real x)` THEN REWRITE_TAC[mf_lat] THEN
  FIRST_X_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [int_rep]) THEN
  MP_TAC PI_NZ THEN
  UNDISCH_TAC `Cx pi * (z - Cx(real_of_int m) * t) = Cx(x * pi)` THEN
  REWRITE_TAC[CX_MUL; GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

let WP_ROW = prove
 (`!t z m. t IN upper_halfplane /\ ~(z IN lattice t)
           ==> family_sum (:int) (\n. wpterm t z (m,n)) =
               lip 2 (z - Cx(real_of_int m) * t) -
               (if m = &0 then Cx(pi pow 2 / &3)
                else lip 2 (Cx(&(num_of_int(abs m))) * t))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ZSUMS_UNIQUE THEN
  EXISTS_TAC `\n. wpterm t z (m,n)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC USUM_ZSUM THEN
    MP_TAC(ISPECL [`(:int)`; `(:int)`; `wpterm t z`; `m:int`]
           FAMILY_SUMMABLE_ROW) THEN
    ASM_SIMP_TAC[CROSS_UNIV; WPTERM_USUMMABLE; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[wpterm] THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
   [`\n. inv((z - mf_lat t (m,n)) pow 2)`; `\n. inv(mf_lat t (m,n) pow 2)`]
   ZSUMS_SUB)) THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM ZSUMS_NEG_ARG] THEN
    MP_TAC(SPEC `z - Cx(real_of_int m) * t` LIP_2_ZSUMS) THEN
    ASM_SIMP_TAC[CSIN_PI_LATTICE] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ZSUMS_EQ) THEN
    REWRITE_TAC[mf_lat; int_neg_th; CX_NEG] THEN GEN_TAC THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[mf_lat] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[E2_ROW_NZ; E2_ROW_0]]);;

(* ------------------------------------------------------------------------- *)
(* lip 2 z = pi^2 / sin^2(pi z) = (2 pi i)^2 u/(1-u)^2 with u = e^(2 pi i    *)
(* z), off the integers.                                                     *)
(* ------------------------------------------------------------------------- *)

let LIP_2_EXP = prove
 (`!z. ~(csin(Cx pi * z) = Cx(&0))
       ==> lip 2 z = (Cx(&2) * Cx pi * ii) pow 2 *
                     nome (&1) z / (Cx(&1) - nome (&1) z) pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `z:complex` LIP_2_ZSUMS) THEN
  MP_TAC(SPEC `z:complex` LIP_2_COT) THEN ASM_REWRITE_TAC[IMP_IMP] THEN
  ONCE_REWRITE_TAC[CONJ_SYM] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP ZSUMS_UNIQUE) THEN
  SUBGOAL_THEN `nome (&1) z = cexp(ii * (Cx pi * z)) pow 2` SUBST1_TAC THENL
   [REWRITE_TAC[nome; COMPLEX_POW_2; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  UNDISCH_TAC `~(csin(Cx pi * z) = Cx(&0))` THEN
  REWRITE_TAC[csin; COMPLEX_MUL_LNEG; CEXP_NEG] THEN
  MP_TAC(SPEC `ii * (Cx pi * z)` CEXP_NZ) THEN
  SPEC_TAC(`cexp(ii * (Cx pi * z))`,`v:complex`) THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Rows m and -m together, for |Im z| < Im t and m >= 1, through lip 2 w =   *)
(* (2 pi i)^2 qps 1 w on the upper half-plane:                               *)
(* the Lambert form of the expansion.                                        *)
(* ------------------------------------------------------------------------- *)

let LIP_2_QPS = prove
 (`!w. w IN upper_halfplane
  ==> lip 2 w = (Cx(&2) * Cx pi * ii) pow 2 * qps 1 w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `w:complex`] LIPSCHITZ) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[FACT_ONE; COMPLEX_DIV_1] THEN CONV_TAC COMPLEX_RING);;

let WP_ROW_PAIR = prove
 (`!t z k. abs(Im z) < Im t /\ ~(z IN lattice t) /\ 1 <= k
           ==> family_sum (:int) (\n. wpterm t z (&k,n)) +
               family_sum (:int) (\n. wpterm t z (--(&k),n)) =
               (Cx(&2) * Cx pi * ii) pow 2 *
               (qps 1 (Cx(&k) * t + z) + qps 1 (Cx(&k) * t - z) -
                Cx(&2) * qps 1 (Cx(&k) * t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t IN upper_halfplane /\ Cx(&k) * t IN upper_halfplane /\
                Cx(&k) * t + z IN upper_halfplane /\
                    Cx(&k) * t - z IN upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_SUB; IM_MUL_CX] THEN
    SUBGOAL_THEN `Im t <= &k * Im t` MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[WP_ROW] THEN
  ASM_SIMP_TAC[INT_OF_NUM_EQ; INT_NEG_EQ_0; LE_1; INT_ABS_NEG; INT_ABS_NUM;
               NUM_OF_INT_OF_NUM; int_of_num_th; int_neg_th; CX_NEG;
               ARITH_RULE `1 <= k ==> ~(k = 0)`] THEN
  SUBGOAL_THEN `lip 2 (z - Cx(&k) * t) = lip 2 (Cx(&k) * t - z)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM LIP_2_NEG] THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `z - --Cx(&k) * t = Cx(&k) * t + z` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SIMP_TAC[LIP_2_QPS] THEN CONV_TAC COMPLEX_RING);;

let WP_LAMBERT_SERIES = prove
 (`!t z. abs(Im z) < Im t /\ ~(z IN lattice t)
         ==> ((\k. qps 1 (Cx(&k) * t + z) + qps 1 (Cx(&k) * t - z) -
                   Cx(&2) * qps 1 (Cx(&k) * t))
              sums (wp t z / (Cx(&2) * Cx pi * ii) pow 2 - Cx(&1) / Cx(&12) -
                    nome (&1) z / (Cx(&1) - nome (&1) z) pow 2))
             (from 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `wrow = \m. family_sum (:int) (\n. wpterm t z (m,n))` THEN
  SUBGOAL_THEN `((zfold wrow) sums (wp t z - wrow(&0))) (from 1)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`t:complex`; `z:complex`] WP_ROWS) THEN
    ASM_REWRITE_TAC[zsums] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`zfold wrow`; `wp t z`; `0`; `1`] SUMS_OFFSET) THEN
    ASM_REWRITE_TAC[ARITH; VSUM_SING_NUMSEG] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[VSUM_SING_NUMSEG; zfold];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(wrow:int->complex)(&0) =
    (Cx(&2) * Cx pi * ii) pow 2 *
              nome (&1) z / (Cx(&1) - nome (&1) z) pow 2 -
              Cx(pi pow 2 / &3)`
  ASSUME_TAC THENL
   [EXPAND_TAC "wrow" THEN BETA_TAC THEN
    MP_TAC(SPECL [`t:complex`; `z:complex`; `&0:int`] WP_ROW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO] THEN
    MP_TAC(SPECL [`t:complex`; `z:complex`; `&0:int`] CSIN_PI_LATTICE) THEN
    ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO] THEN
    SIMP_TAC[LIP_2_EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `wp t z / (Cx(&2) * Cx pi * ii) pow 2 - Cx(&1) / Cx(&12) -
    nome (&1) z / (Cx(&1) - nome (&1) z) pow 2 =
    inv((Cx(&2) * Cx pi * ii) pow 2) * (wp t z - (wrow:int->complex)(&0))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[CX_DIV; CX_POW] THEN
    MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC `\k. inv((Cx(&2) * Cx pi * ii) pow 2) * zfold wrow k` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN REWRITE_TAC[ETA_AX] THEN
    FIRST_ASSUM ACCEPT_TAC] THEN
  X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[zfold; LE_1] THEN EXPAND_TAC "wrow" THEN BETA_TAC THEN
  MP_TAC(SPECL [`t:complex`; `z:complex`; `k:num`] WP_ROW_PAIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Summability of the double series sum_(m,j) j (u^j + u^-j - 2) q^(m j) for *)
(* |q| < |u| < 1/|q|, and its rearrangement by n = m j into divisor sums.    *)
(* ------------------------------------------------------------------------- *)

let LAMBERT_POW_USUMMABLE = prove
 (`!v q. norm q < &1 /\ norm q * norm v < &1
         ==> family_summable (from 1 CROSS from 1)
               (\x:num#num. v pow (SND x) * Cx(&(SND x)) pow 1 *
                            q pow (FST x * SND x))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `r = max (&1) (norm(v:complex))` THEN
  SUBGOAL_THEN `&1 <= r /\ norm(v:complex) <= r /\ r * norm(q:complex) < &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[real_max] THEN COND_CASES_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC USUMMABLE_NORM_LE THEN
  EXISTS_TAC `\x:num#num. Cx(&(SND x)) pow 1 *
                          Cx(r * norm(q:complex)) pow (FST x * SND x)` THEN
  EXISTS_TAC `&1:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LAMBERT_USUMMABLE THEN REWRITE_TAC[COMPLEX_NORM_CX] THEN
    MP_TAC(ISPEC `q:complex` NORM_POS_LE) THEN
    SUBGOAL_THEN `&0 <= r * norm(q:complex)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `j:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
              REAL_ABS_NUM; REAL_MUL_LID; REAL_ABS_MUL; REAL_ABS_NORM] THEN
  SUBGOAL_THEN `abs r = r` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_REFL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `norm(v:complex) pow j <= r pow (k * j)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(r:real) pow j` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_SIMP_TAC[NUM_LE_MULT_L]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  MP_TAC(SPECL [`norm(q:complex)`; `k * j:num`] REAL_POW_LE) THEN
  REWRITE_TAC[NORM_POS_LE] THEN
  MP_TAC(SPECL [`&j:real`; `1`] REAL_POW_LE) THEN REWRITE_TAC[REAL_POS] THEN
  SPEC_TAC(`norm(q:complex) pow (k * j)`,`Q:real`) THEN
  SPEC_TAC(`(&j:real) pow 1`,`J:real`) THEN
  SPEC_TAC(`(r:real) pow (k * j)`,`R:real`) THEN
  SPEC_TAC(`norm(v:complex) pow j`,`V:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(R:real) * (J:real) * (Q:real)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL];
    REWRITE_TAC[REAL_MUL_AC; REAL_LE_REFL]]);;

let USUMMABLE_ADD = prove
 (`!s f g:A->real^N.
        family_summable s f /\ family_summable s g
            ==> family_summable s (\x. f x + g x)`,
  REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `B:real`)
   (X_CHOOSE_TAC `C:real`)) THEN
  EXISTS_TAC `B + C:real` THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum t (\x. norm((f:A->real^N) x)) +
              sum t (\x. norm((g:A->real^N) x))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[NORM_TRIANGLE];
    ASM_SIMP_TAC[REAL_LE_ADD2]]);;

let wpqcoeff = new_definition
 `wpqcoeff u n =
    vsum {d | d divides n} (\d. Cx(&d) * (u pow d + inv u pow d - Cx(&2)))`;;

let WPQCOEFF_DSIGGEN = prove
 (`!u n. wpqcoeff u n =
         dsiggen (\m d. u pow d + inv u pow d - Cx(&2)) 1 n`,
  REWRITE_TAC[wpqcoeff; dsiggen; COMPLEX_POW_1] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let LAMBERT_SERIES_USUMMABLE = prove
 (`!c j q.
        family_summable (from 1 CROSS from 1)
          (\x:num#num. c (FST x) (SND x) * Cx(&(SND x)) pow j *
                       q pow (FST x * SND x))
        ==> ?L. ((\N. dsiggen c j N * q pow N) sums L) (from 1) /\
                ((\n. infsum (from 1)
                        (\m. c n m * Cx(&m) pow j * (q pow n) pow m))
                 sums L) (from 1)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `ww = \x:num#num. c (FST x) (SND x) * Cx(&(SND x)) pow j *
                    q pow (FST x * SND x)` THEN
  EXISTS_TAC `family_sum (from 1 CROSS from 1) (ww:num#num->complex)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\x:num#num. FST x * SND x`; `from 1 CROSS from 1`; `from 1`;
      `ww:num#num->complex`] FAMILY_SUMS_PARTITION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM] THEN
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `b:num` THEN
      ASM_SIMP_TAC[NUM_LE_MULT_L];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `N:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    EXPAND_TAC "ww" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC LAMBERT_FIBRE_GEN THEN ASM_ARITH_TAC;
    MP_TAC(ISPECL [`from 1`; `from 1`; `ww:num#num->complex`] FAMILY_SUMS_FST)
    THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
    MP_TAC(ISPECL [`from 1`; `from 1`; `ww:num#num->complex`; `n:num`]
      FAMILY_SUMMABLE_ROW) THEN
    ASM_REWRITE_TAC[IN_FROM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP USUM_SERIES) THEN
    EXPAND_TAC "ww" THEN REWRITE_TAC[FST; SND; COMPLEX_POW_POW]]);;

let WP_LAMBERT_USUMMABLE = prove
 (`!u q. norm q < &1 /\ norm q * norm u < &1 /\ norm q * norm(inv u) < &1
         ==> family_summable (from 1 CROSS from 1)
               (\x:num#num. (u pow (SND x) + inv u pow (SND x) - Cx(&2)) *
                            Cx(&(SND x)) pow 1 * q pow (FST x * SND x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:num#num. (u pow (SND x) + inv u pow (SND x) - Cx(&2)) *
                 Cx(&(SND x)) pow 1 * q pow (FST x * SND x)) =
    (\x. (\x:num#num. u pow (SND x) * Cx(&(SND x)) pow 1 *
                      q pow (FST x * SND x)) x +
         (\x. (\x:num#num. inv u pow (SND x) * Cx(&(SND x)) pow 1 *
                           q pow (FST x * SND x)) x +
              (\x. --Cx(&2) *
                   (\x:num#num. Cx(&(SND x)) pow 1 *
                                q pow (FST x * SND x)) x) x) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC USUMMABLE_ADD THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[LAMBERT_POW_USUMMABLE] THEN
  MATCH_MP_TAC USUMMABLE_COMPLEX_LMUL THEN
  ASM_SIMP_TAC[LAMBERT_USUMMABLE]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of wp: the q^n-coefficient of wp t z / (2 pi i)^2 - 1/12  *)
(* - u/(1-u)^2 is wpqcoeff u n = sum_(d|n) d (u^d + u^-d - 2).               *)
(* ------------------------------------------------------------------------- *)

let QNOME_1_NEG = prove
 (`!z. nome (&1) (--z) = inv(nome (&1) z)`,
  REWRITE_TAC[nome; GSYM CEXP_NEG] THEN GEN_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

let WP_QEXPANSION_TERM = prove
 (`!t z n. abs(Im z) < Im t /\ 1 <= n
           ==> ((\m. (nome (&1) z pow m + inv(nome (&1) z) pow m - Cx(&2)) *
                     Cx(&m) pow 1 * (nome (&1) t pow n) pow m) sums
                (qps 1 (Cx(&n) * t + z) + qps 1 (Cx(&n) * t - z) -
                 Cx(&2) * qps 1 (Cx(&n) * t))) (from 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Cx(&n) * t IN upper_halfplane /\
                Cx(&n) * t + z IN upper_halfplane /\
                    Cx(&n) * t - z IN upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_SUB; IM_MUL_CX] THEN
    SUBGOAL_THEN `Im t <= &n * Im t` MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC
   `\m. Cx(&m) pow 1 * nome (&1) (Cx(&n) * t + z) pow m +
        (Cx(&m) pow 1 * nome (&1) (Cx(&n) * t - z) pow m -
         Cx(&2) * (Cx(&m) pow 1 * nome (&1) (Cx(&n) * t) pow m))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[complex_sub; NOME_ADD; QNOME_1_NEG; QNOME_1_CMUL_NUM] THEN
    REWRITE_TAC[GSYM complex_sub; COMPLEX_POW_MUL] THEN
    CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC QPS_SUMS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SERIES_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC QPS_SUMS THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
        MATCH_MP_TAC QPS_SUMS THEN ASM_REWRITE_TAC[]]]]);;

let WP_QEXPANSION_NORMS = prove
 (`!t z. abs(Im z) < Im t
         ==> norm(nome (&1) t) < &1 /\
             norm(nome (&1) t) * norm(nome (&1) z) < &1 /\
             norm(nome (&1) t) * norm(inv(nome (&1) z)) < &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 < pi * (Im t + Im z) /\ &0 < pi * (Im t - Im z) /\ &0 < pi * Im t`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
    REWRITE_TAC[PI_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_SUB_LDISTRIB] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_INV; NORM_NOME; REAL_DIV_1] THEN
  REWRITE_TAC[GSYM REAL_EXP_NEG; GSYM REAL_EXP_ADD; REAL_NEG_NEG] THEN
  REPEAT CONJ_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
  REWRITE_TAC[REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC);;

let WP_QEXPANSION = prove
 (`!t z. abs(Im z) < Im t /\ ~(z IN lattice t)
         ==> ((\n. wpqcoeff (nome (&1) z) n * nome (&1) t pow n) sums
              (wp t z / (Cx(&2) * Cx pi * ii) pow 2 - Cx(&1) / Cx(&12) -
               nome (&1) z / (Cx(&1) - nome (&1) z) pow 2)) (from 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WP_QEXPANSION_NORMS) THEN
  MP_TAC(ISPECL
   [`\k:num j:num. nome (&1) z pow j + inv(nome (&1) z) pow j - Cx(&2)`;
    `1`; `nome (&1) t`] LAMBERT_SERIES_USUMMABLE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC WP_LAMBERT_USUMMABLE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:complex`
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `L = wp t z / (Cx(&2) * Cx pi * ii) pow 2 - Cx(&1) / Cx(&12) -
        nome (&1) z / (Cx(&1) - nome (&1) z) pow 2`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SERIES_UNIQUE THEN
    EXISTS_TAC `\k. qps 1 (Cx(&k) * t + z) + qps 1 (Cx(&k) * t - z) -
                    Cx(&2) * qps 1 (Cx(&k) * t)` THEN
    EXISTS_TAC `from 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUMS_EQ THEN
      EXISTS_TAC
       `\n. infsum (from 1)
              (\m. (nome (&1) z pow m + inv(nome (&1) z) pow m - Cx(&2)) *
                   Cx(&m) pow 1 * (nome (&1) t pow n) pow m)` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN
      DISCH_TAC THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
      MATCH_MP_TAC WP_QEXPANSION_TERM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC WP_LAMBERT_SERIES THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[WPQCOEFF_DSIGGEN]]);;
the_interface := mf_wpqexp_saved_interface;;
