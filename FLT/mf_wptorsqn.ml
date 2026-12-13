(* ========================================================================= *)
(* The q_N-expansion of wp at the N-torsion points.                          *)
(* For t in the upper half plane, 0 <= r, s < N not both 0,                  *)
(* zeta = e^(2 pi i/N) and q_N = e^(2 pi i t/N):                             *)
(*                                                                           *)
(*   WP_TORSION_QN_EXPANSION:                                                *)
(*     wp t ((r t + s)/N) / (2 pi i)^2 = sum_n wptors_coeff N r s n q_N^n,   *)
(*   with explicit coefficients: the constant 1/12 (plus                     *)
(*   zeta^s/(1-zeta^s)^2 if r = 0), the coefficients of u/(1-u)^2 =          *)
(*   sum_j j u^j for r /= 0 (u = zeta^s q_N^r), and the fibre sums           *)
(*   wptors_lambert N r s n of the Lambert double series.                    *)
(*                                                                           *)
(*   WPTORS_COEFF_ZCYCLO, WP_TORSION_QN_INTEGRAL: the numbers                *)
(*   12 N^2 wptors_coeff N r s n lie in Z[zeta_N], so                        *)
(*   12 N^2 wp t ((r t + s)/N) / (2 pi i)^2 is a power series in q_N with    *)
(*   coefficients in Z[zeta_N].                                              *)
(*                                                                           *)
(*   TORSION_POINT_IM_LT, TORSION_POINT_NOT_IN_LATTICE, WP_LAMBERT_USUM,     *)
(*   USUM_POWER_SERIES_FIBRES.                                               *)
(*                                                                           *)
(*   COMPLEX_POW_SUB_INV, TORSION_EXPONENT_BOUNDS, FINITE_FIBRES_FROM1,      *)
(*   TORSION_LAMBERT_TERMS.                                                  *)
(*                                                                           *)
(*   SUMS_POWER_COMBINE3, LAMBERT_QN_SERIES.                                 *)
(*                                                                           *)
(*   wptors_lambert, WP_TORSION_LAMBERT_QN, TORSION_U_QN.                    *)
(*                                                                           *)
(*   SUMS_POWER_CONST, SUMS_POWER_ADD3, wptors_coeff,                        *)
(*   WP_TORSION_QN_EXPANSION.                                                *)
(*                                                                           *)
(*   WPTORS_COEFF_ZCYCLO, WP_TORSION_QN_INTEGRAL.                            *)
(*                                                                           *)
(* Proofs. wp t z / (2 pi i)^2 - 1/12 - u/(1-u)^2 is the unordered sum over  *)
(* (m,j) in N^+ x N^+ of j (u^j + u^-j - 2) q^(m j) (WP_LAMBERT_USUM, from   *)
(* the rows of mf_wpqexp.ml). At u = zeta^s q_N^r and q = q_N^N each term is *)
(* a sum of three monomials in q_N, with exponents (N m + r) j, (N m - r) j  *)
(* and N m j, all at least m j; each of the three families is absolutely     *)
(* summable, so grouping it by the exponent (FAMILY_SUMS_PARTITION, with     *)
(* finite fibres) gives a power series in q_N. For r /= 0, u/(1-u)^2 =       *)
(* qps 1 ((r t + s)/N), a dilation of sum_j j zeta^(s j) X^j at X = q_N^r;   *)
(* for r = 0 it is the constant of ZCYCLO_TORSION_CONST.                     *)
(* ========================================================================= *)

needs "FLT/mf_zcyclo.ml";;
needs "FLT/mf_levelnstruct.ml";;
let mf_wptorsqn_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The N-torsion points z = (r t + s)/N with 0 <= r, s < N not both 0        *)
(* satisfy |Im z| < Im t and lie off the lattice (TORSION_POINT_IM_LT,       *)
(* TORSION_POINT_NOT_IN_LATTICE, from the proof of WP_TORSION_QEXPANSION).   *)
(* For |Im z| < Im t off the lattice, wp t z / (2 pi i)^2 - 1/12 - u/(1-u)^2 *)
(* is the unordered sum of the Lambert double series sum_(m,j>=1) j (u^j +   *)
(* u^-j - 2) q^(m j) (WP_LAMBERT_USUM; its rows are WP_QEXPANSION_TERM). An  *)
(* absolutely summable family of monomials c_i w^(e_i) with finite fibres of *)
(* e is the power series sum_n (sum_(e_i = n) c_i) w^n                       *)
(* (USUM_POWER_SERIES_FIBRES, from FAMILY_SUMS_PARTITION).                   *)
(* ------------------------------------------------------------------------- *)

let TORSION_POINT_IM_LT = prove
 (`!N r s t. t IN upper_halfplane /\ r < N
             ==> abs(Im((Cx(&r) * t + Cx(&s)) / Cx(&N))) < Im t`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IM_DIV_CX; IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID] THEN
  UNDISCH_TAC `t IN upper_halfplane` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= (&r * Im t) / &N` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x:real`] THEN
  SUBGOAL_THEN `&0 < &N:real` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  ASM_SIMP_TAC[REAL_LT_RMUL_EQ; REAL_OF_NUM_LT]);;

let TORSION_POINT_NOT_IN_LATTICE = prove
 (`!N r s t. t IN upper_halfplane /\ r < N /\ s < N /\ ~(r = 0 /\ s = 0)
             ==> ~((Cx(&r) * t + Cx(&s)) / Cx(&N) IN lattice t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t:complex`; `N:num`; `&r:int`; `&s:int`]
         TORSION_POINT_IN_LATTICE) THEN
  ASM_REWRITE_TAC[int_of_num_th] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM num_divides] THEN
  SUBGOAL_THEN `!m. m < N ==> (N divides m <=> m = 0)`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[DIVIDES_0] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC);;

let WP_LAMBERT_USUM = prove
 (`!t z. abs(Im z) < Im t /\ ~(z IN lattice t)
         ==> wp t z / (Cx(&2) * Cx pi * ii) pow 2 - Cx(&1) / Cx(&12) -
             nome (&1) z / (Cx(&1) - nome (&1) z) pow 2 =
             family_sum (from 1 CROSS from 1)
              (\x:num#num. (nome (&1) z pow (SND x) +
                            inv(nome (&1) z) pow (SND x) - Cx(&2)) *
                           Cx(&(SND x)) pow 1 *
                           nome (&1) t pow (FST x * SND x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WP_QEXPANSION_NORMS) THEN
  ABBREV_TAC
   `ww = \x:num#num. (nome (&1) z pow (SND x) +
                      inv(nome (&1) z) pow (SND x) - Cx(&2)) *
                     Cx(&(SND x)) pow 1 * nome (&1) t pow (FST x *
                       SND x)` THEN
  SUBGOAL_THEN `family_summable (from 1 CROSS from 1) (ww:num#num->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ww" THEN MATCH_MP_TAC WP_LAMBERT_USUMMABLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC `\k. qps 1 (Cx(&k) * t + z) + qps 1 (Cx(&k) * t - z) -
                  Cx(&2) * qps 1 (Cx(&k) * t)` THEN
  EXISTS_TAC `from 1` THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC WP_LAMBERT_SERIES THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`from 1`; `from 1`; `ww:num#num->complex`] FAMILY_SUMS_FST)
  THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC `\j. (ww:num#num->complex)(n,j)` THEN
  EXISTS_TAC `from 1` THEN CONJ_TAC THENL
   [MATCH_MP_TAC USUM_SERIES THEN MATCH_MP_TAC FAMILY_SUMMABLE_ROW THEN
    EXISTS_TAC `from 1` THEN ASM_REWRITE_TAC[IN_FROM];
    MP_TAC(SPECL [`t:complex`; `z:complex`; `n:num`] WP_QEXPANSION_TERM) THEN
    ASM_REWRITE_TAC[COMPLEX_POW_POW] THEN EXPAND_TAC "ww" THEN
    REWRITE_TAC[FST; SND]]);;

let USUM_POWER_SERIES_FIBRES = prove
 (`!s:A->bool e (c:A->complex) (w:complex).
        (!n. FINITE {i | i IN s /\ e i = n}) /\
        family_summable s (\i. c i * w pow (e i))
        ==> ((\n. vsum {i | i IN s /\ e i = n} c * w pow n) sums
             family_sum s (\i. c i * w pow (e i))) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`e:A->num`; `s:A->bool`; `from 0`;
                 `\i:A. (c:A->complex) i * (w:complex) pow (e i)`]
         FAMILY_SUMS_PARTITION) THEN
  ASM_REWRITE_TAC[IN_FROM; LE_0] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FAMILY_SUM_FINITE; GSYM VSUM_COMPLEX_RMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* At u = zeta^s q_N^r and q = q_N^N the terms of the Lambert series are     *)
(* monomials in q_N: j u^j q^(m j) = j zeta^(s j) q_N^((N m + r) j), j u^-j  *)
(* q^(m j) = j zeta^(-s j) q_N^((N m - r) j) and j q^(m j) = j q_N^(N m j)   *)
(* for m, j >= 1 and r < N (TORSION_LAMBERT_TERMS); the exponents are at     *)
(* least m j (TORSION_EXPONENT_BOUNDS), so their fibres are finite           *)
(* (FINITE_FIBRES_FROM1).                                                    *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_POW_SUB_INV = prove
 (`!x:complex a b.
        ~(x = Cx(&0)) /\ a <= b ==> x pow (b - a) = inv(x pow a) * x pow b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV)
    [MATCH_MP (ARITH_RULE `(a:num) <= b ==> b = (b - a) + a`) th]) THEN
  REWRITE_TAC[COMPLEX_POW_ADD] THEN
  MP_TAC(SPECL [`x:complex`; `a:num`] COMPLEX_POW_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

let TORSION_EXPONENT_BOUNDS = prove
 (`!N r m j. r < N /\ 1 <= m /\ 1 <= j
             ==> m * j <= (N * m + r) * j /\ m * j <= (N * m - r) * j /\
                 m * j <= N * m * j /\ r * j <= N * m * j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `(N:num) * (m - 1)`; `(N:num) * m`; `N:num`; `r:num`]
    (ARITH_RULE `!m P Q N r. r < N /\ 1 <= m /\ m - 1 <= P /\ Q = P + N
                             ==> m <= Q - r /\ m <= Q + r /\ r <= Q /\
                                 m <= Q`)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(x:num) = 1 * x`] THEN
      REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      SUBGOAL_THEN `m = (m - 1) + 1`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [ASM_ARITH_TAC; REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES]]];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[MULT_ASSOC; LE_MULT_RCANCEL]);;

let FINITE_FIBRES_FROM1 = prove
 (`!e n. (!m j. 1 <= m /\ 1 <= j ==> m * j <= e(m,j))
         ==> FINITE {x:num#num | x IN from 1 CROSS from 1 /\ e x = n}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `(0..n) CROSS (0..n)` THEN
  SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS; IN_NUMSEG;
              IN_FROM; LE_0] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:num`; `b:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:num) <= a * b /\ (b:num) <= a * b` MP_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(x:num) = x * 1`] THEN
      REWRITE_TAC[LE_MULT_LCANCEL];
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(x:num) = 1 * x`] THEN
      REWRITE_TAC[LE_MULT_RCANCEL]] THEN
    ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let TORSION_LAMBERT_TERMS = prove
 (`!N r s (zeta:complex) (qn:complex) m j.
        ~(qn = Cx(&0)) /\ r < N /\ 1 <= m /\ 1 <= j
        ==> (zeta pow s * qn pow r) pow j * Cx(&j) pow 1 *
            (qn pow N) pow (m * j) =
            (Cx(&j) * zeta pow (s * j)) * qn pow ((N * m + r) * j) /\
            inv(zeta pow s * qn pow r) pow j * Cx(&j) pow 1 *
            (qn pow N) pow (m * j) =
            (Cx(&j) * inv zeta pow (s * j)) * qn pow ((N * m - r) * j) /\
            Cx(&j) pow 1 * (qn pow N) pow (m * j) =
            Cx(&j) * qn pow (N * m * j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `r:num`; `m:num`; `j:num`]
         TORSION_EXPONENT_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `((N:num) * m + r) * j = N * m * j + r * j /\
                ((N:num) * m - r) * j = N * m * j - r * j`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[RIGHT_ADD_DISTRIB; RIGHT_SUB_DISTRIB; MULT_ASSOC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_POW_SUB_INV] THEN
  REWRITE_TAC[COMPLEX_POW_INV; COMPLEX_POW_MUL; COMPLEX_POW_POW;
              COMPLEX_INV_MUL; COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
  REWRITE_TAC[MULT_AC] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The Lambert double series at u = zeta^s q_N^r as a power series in q_N    *)
(* (LAMBERT_QN_SERIES): the three families are absolutely summable           *)
(* (LAMBERT_POW_USUMMABLE, LAMBERT_USUMMABLE), and grouping each by its      *)
(* exponent gives the coefficients sum_(e_i = n) c_i.                        *)
(* ------------------------------------------------------------------------- *)

let SUMS_POWER_COMBINE3 = prove
 (`!a1 a2 a3 (w:complex) L1 L2 L3 k.
        ((\n. a1 n * w pow n) sums L1) k /\
        ((\n. a2 n * w pow n) sums L2) k /\
        ((\n. a3 n * w pow n) sums L3) k
        ==> ((\n. (a1 n + a2 n - Cx(&2) * a3 n) * w pow n) sums
             (L1 + L2 - Cx(&2) * L3)) k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC `\n. (a1:num->complex) n * w pow n +
                  ((a2:num->complex) n * w pow n -
                   Cx(&2) * (a3:num->complex) n * w pow n)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC SERIES_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SERIES_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]]);;

let LAMBERT_QN_SERIES = prove
 (`!N r s (zeta:complex) (qn:complex).
        r < N /\ ~(qn = Cx(&0)) /\ norm(qn pow N) < &1 /\
        norm(qn pow N) * norm(zeta pow s * qn pow r) < &1 /\
        norm(qn pow N) * norm(inv(zeta pow s * qn pow r)) < &1
        ==> ((\n. (vsum {x | x IN from 1 CROSS from 1 /\
                             (N * FST x + r) * SND x = n}
                        (\x. Cx(&(SND x)) * zeta pow (s * SND x)) +
                   vsum {x | x IN from 1 CROSS from 1 /\
                             (N * FST x - r) * SND x = n}
                        (\x. Cx(&(SND x)) * inv zeta pow (s * SND x)) -
                   Cx(&2) *
                   vsum {x | x IN from 1 CROSS from 1 /\
                             N * FST x * SND x = n}
                        (\x. Cx(&(SND x)))) * qn pow n) sums
             family_sum (from 1 CROSS from 1)
              (\x. ((zeta pow s * qn pow r) pow (SND x) +
                    inv(zeta pow s * qn pow r) pow (SND x) - Cx(&2)) *
                   Cx(&(SND x)) pow 1 * (qn pow N) pow (FST x * SND x)))
            (from 0)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `f1 = \x:num#num. (Cx(&(SND x)) * (zeta:complex) pow (s * SND x)) *
                     (qn:complex) pow ((N * FST x + r) * SND x)` THEN
  ABBREV_TAC
   `f2 = \x:num#num. (Cx(&(SND x)) * inv(zeta:complex) pow (s * SND x)) *
                     (qn:complex) pow ((N * FST x - r) * SND x)` THEN
  ABBREV_TAC
   `f3 = \x:num#num. Cx(&(SND x)) * (qn:complex) pow (N * FST x * SND x)` THEN
  SUBGOAL_THEN
   `!x:num#num. x IN from 1 CROSS from 1
        ==> ((zeta:complex) pow s * (qn:complex) pow r) pow (SND x) *
            Cx(&(SND x)) pow 1 * (qn pow N) pow (FST x * SND x) = f1 x /\
            inv(zeta pow s * qn pow r) pow (SND x) * Cx(&(SND x)) pow 1 *
            (qn pow N) pow (FST x * SND x) = f2 x /\
            Cx(&(SND x)) pow 1 * (qn pow N) pow (FST x * SND x) = f3 x`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_FROM] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `j:num`] THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["f1"; "f2"; "f3"] THEN REWRITE_TAC[FST; SND] THEN
    MATCH_MP_TAC TORSION_LAMBERT_TERMS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `family_summable (from 1 CROSS from 1) (f1:num#num->complex) /\
    family_summable (from 1 CROSS from 1) (f2:num#num->complex) /\
    family_summable (from 1 CROSS from 1) (f3:num#num->complex)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC USUMMABLE_NORM_LE THENL
     [EXISTS_TAC
       `\x:num#num. ((zeta:complex) pow s * (qn:complex) pow r) pow (SND x) *
                    Cx(&(SND x)) pow 1 * (qn pow N) pow (FST x * SND x)`;
      EXISTS_TAC
       `\x:num#num. inv((zeta:complex) pow s * (qn:complex) pow r)
                    pow (SND x) *
                    Cx(&(SND x)) pow 1 * (qn pow N) pow (FST x * SND x)`;
      EXISTS_TAC
       `\x:num#num. Cx(&(SND x)) pow 1 *
                    ((qn:complex) pow N) pow (FST x * SND x)`] THEN
    EXISTS_TAC `&1:real` THEN ASM_SIMP_TAC[REAL_MUL_LID; REAL_LE_REFL] THEN
    ASM_SIMP_TAC[LAMBERT_POW_USUMMABLE; LAMBERT_USUMMABLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `family_sum (from 1 CROSS from 1)
     (\x. ((zeta pow s * qn pow r) pow (SND x) +
           inv(zeta pow s * qn pow r) pow (SND x) - Cx(&2)) *
          Cx(&(SND x)) pow 1 * (qn pow N) pow (FST x * SND x)) =
    family_sum (from 1 CROSS from 1) f1 + family_sum (from 1 CROSS from 1) f2 -
    Cx(&2) * family_sum (from 1 CROSS from 1) f3`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN MATCH_MP_TAC FAMILY_SUMS_EQ THEN
    EXISTS_TAC `\x:num#num. (f1:num#num->complex) x +
                            ((f2:num#num->complex) x -
                             Cx(&2) * (f3:num#num->complex) x)` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:num#num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:num#num`) THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC FAMILY_SUMS_ADD THEN ASM_SIMP_TAC[USUMS_USUM] THEN
      MATCH_MP_TAC FAMILY_SUMS_SUB THEN ASM_SIMP_TAC[USUMS_USUM] THEN
      MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN ASM_SIMP_TAC[USUMS_USUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. FINITE {x | x IN from 1 CROSS from 1 /\
                     (N * FST x + r) * SND x = n}) /\
    (!n. FINITE {x | x IN from 1 CROSS from 1 /\
                     (N * FST x - r) * SND x = n}) /\
    (!n. FINITE {x | x IN from 1 CROSS from 1 /\
                     N * FST x * SND x = n})`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_FIBRES_FROM1 THEN
    REWRITE_TAC[FST; SND] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `r:num`; `m:num`; `j:num`]
           TORSION_EXPONENT_BOUNDS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(from 1 CROSS from 1):num#num->bool`;
                 `\x:num#num. (N * FST x + r) * SND x`;
                 `\x:num#num. Cx(&(SND x)) * (zeta:complex) pow (s * SND x)`;
                 `qn:complex`] USUM_POWER_SERIES_FIBRES) THEN
  MP_TAC(ISPECL [`(from 1 CROSS from 1):num#num->bool`;
                 `\x:num#num. (N * FST x - r) * SND x`;
                 `\x:num#num. Cx(&(SND x)) * inv(zeta:complex) pow
                   (s * SND x)`;
                 `qn:complex`] USUM_POWER_SERIES_FIBRES) THEN
  MP_TAC(ISPECL [`(from 1 CROSS from 1):num#num->bool`;
                 `\x:num#num. N * FST x * SND x`;
                 `\x:num#num. Cx(&(SND x))`;
                 `qn:complex`] USUM_POWER_SERIES_FIBRES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC SUMS_POWER_COMBINE3 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The q_N-coefficients wptors_lambert N r s n of the Lambert part of wp at  *)
(* the N-torsion point (r t + s)/N (WP_TORSION_LAMBERT_QN), and for r /= 0   *)
(* the expansion u/(1-u)^2 = sum_j j zeta^(s j) q_N^(r j) (TORSION_U_QN,     *)
(* from qps 1 = u/(1-u)^2 on the upper half plane and SUMS_DILATE).          *)
(* ------------------------------------------------------------------------- *)

let wptors_lambert = new_definition
 `wptors_lambert N r s n =
    vsum {x | x IN from 1 CROSS from 1 /\ (N * FST x + r) * SND x = n}
         (\x. Cx(&(SND x)) *
              cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow (s * SND x)) +
    vsum {x | x IN from 1 CROSS from 1 /\ (N * FST x - r) * SND x = n}
         (\x. Cx(&(SND x)) *
              inv(cexp(Cx(&2) * Cx pi * ii / Cx(&N))) pow (s * SND x)) -
    Cx(&2) * vsum {x | x IN from 1 CROSS from 1 /\ N * FST x * SND x = n}
                  (\x. Cx(&(SND x)))`;;

let WP_TORSION_LAMBERT_QN = prove
 (`!N r s t.
        t IN upper_halfplane /\ r < N /\ s < N /\ ~(r = 0 /\ s = 0)
        ==> ((\n. wptors_lambert N r s n * nome (&N) t pow n) sums
             (wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) /
              (Cx(&2) * Cx pi * ii) pow 2 - Cx(&1) / Cx(&12) -
              (cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s *
               nome (&N) t pow r) /
              (Cx(&1) - cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s *
                        nome (&N) t pow r) pow 2)) (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t:complex`; `(Cx(&r) * t + Cx(&s)) / Cx(&N)`]
         WP_QEXPANSION_NORMS) THEN
  MP_TAC(SPECL [`t:complex`; `(Cx(&r) * t + Cx(&s)) / Cx(&N)`]
         WP_LAMBERT_USUM) THEN
  ASM_SIMP_TAC[TORSION_POINT_IM_LT; TORSION_POINT_NOT_IN_LATTICE;
               QNOME_1_TORSION] THEN
  SUBGOAL_THEN `nome (&1) t = nome (&N) t pow N` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM QNOME_1_POW]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[wptors_lambert] THEN
  MATCH_MP_TAC LAMBERT_QN_SERIES THEN
  ASM_REWRITE_TAC[NOME_NZ]);;

let TORSION_U_QN = prove
 (`!N r s t.
        t IN upper_halfplane /\ r < N /\ s < N /\ ~(r = 0)
        ==> ((\n. (if r divides n
                   then Cx(&(n DIV r)) *
                        cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow (s * (n DIV r))
                   else Cx(&0)) * nome (&N) t pow n) sums
             ((cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s *
               nome (&N) t pow r) /
              (Cx(&1) - cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s *
                        nome (&N) t pow r) pow 2)) (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `z = (Cx(&r) * t + Cx(&s)) / Cx(&N)` THEN
  SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN UNDISCH_TAC `t IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_MUL_CX; IM_CX;
                REAL_ADD_RID] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z IN lattice t)` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN MATCH_MP_TAC TORSION_POINT_NOT_IN_LATTICE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\j. Cx(&j) pow 1 * nome (&1) z pow j) sums
     (nome (&1) z / (Cx(&1) - nome (&1) z) pow 2)) (from 0)`
  MP_TAC THENL
   [MP_TAC(SPECL [`1`; `z:complex`] QPS_SUMS) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `qps 1 z = nome (&1) z / (Cx(&1) - nome (&1) z) pow 2`
    SUBST1_TAC THENL
     [MP_TAC(SPEC `z:complex` LIP_2_QPS) THEN
      MP_TAC(SPEC `z:complex` LIP_2_EXP) THEN
      MP_TAC(SPECL [`t:complex`; `z:complex`; `&0:int`] CSIN_PI_LATTICE) THEN
      ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
      MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
      MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
      MATCH_MP_TAC SUMS_FROM_0_1 THEN
      REWRITE_TAC[COMPLEX_POW_1; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\j. Cx(&j) pow 1 * nome (&1) z pow j`;
                 `nome (&1) z / (Cx(&1) - nome (&1) z) pow 2`; `r:num`]
         SUMS_DILATE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `nome (&1) z = cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s *
                   nome (&N) t pow r`
  SUBST1_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[QNOME_1_TORSION]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO] THEN
  SUBGOAL_THEN `r * n DIV r = n` (fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [SYM th])
  THENL [ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW; COMPLEX_POW_1] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The q_N-expansion of wp at the N-torsion points                           *)
(* (WP_TORSION_QN_EXPANSION): for t in the upper half plane and              *)
(* 0 <= r, s < N not both 0, wp t ((r t + s)/N) / (2 pi i)^2 =               *)
(* sum_n wptors_coeff N r s n q_N^n, where                                   *)
(* the coefficient adds to wptors_lambert the constant 1/12 (with            *)
(* zeta^s/(1-zeta^s)^2 for r = 0) and, for r /= 0, the coefficients of       *)
(* u/(1-u)^2.                                                                *)
(* ------------------------------------------------------------------------- *)

let SUMS_POWER_CONST = prove
 (`!c (w:complex). ((\n. (if n = 0 then c else Cx(&0)) * w pow n) sums c)
                   (from 0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\n. (if n = 0 then c else Cx(&0)) * (w:complex) pow n`;
                 `{0}`; `from 0`] SERIES_FINITE_SUPPORT) THEN
  SUBGOAL_THEN `{0} INTER from 0 = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; IN_FROM] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_SING; IN_SING; VSUM_SING; complex_pow;
              COMPLEX_MUL_RID] THEN
  ANTS_TAC THENL
   [SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]; REWRITE_TAC[]]);;

let SUMS_POWER_ADD3 = prove
 (`!a b c (w:complex) A B C L k.
        ((\n. a n * w pow n) sums A) k /\
        ((\n. b n * w pow n) sums B) k /\
        ((\n. c n * w pow n) sums C) k /\ A + B + C = L
        ==> ((\n. (a n + b n + c n) * w pow n) sums L) k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC `\n. (a:num->complex) n * w pow n +
                  ((b:num->complex) n * w pow n + (c:num->complex) n * w
                    pow n)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC SERIES_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SERIES_ADD THEN ASM_REWRITE_TAC[]]);;

let wptors_coeff = new_definition
 `wptors_coeff N r s n =
    (if n = 0
     then Cx(&1) / Cx(&12) +
          (if r = 0
           then cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s /
                (Cx(&1) - cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s) pow 2
           else Cx(&0))
     else Cx(&0)) +
    (if ~(r = 0) /\ r divides n
     then Cx(&(n DIV r)) *
          cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow (s * (n DIV r))
     else Cx(&0)) +
    wptors_lambert N r s n`;;

let WP_TORSION_QN_EXPANSION = prove
 (`!N r s t.
        t IN upper_halfplane /\ r < N /\ s < N /\ ~(r = 0 /\ s = 0)
        ==> ((\n. wptors_coeff N r s n * nome (&N) t pow n) sums
             (wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) /
              (Cx(&2) * Cx pi * ii) pow 2)) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `r:num`; `s:num`; `t:complex`]
         WP_TORSION_LAMBERT_QN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[wptors_coeff] THEN MATCH_MP_TAC SUMS_POWER_ADD3 THEN
  ASM_CASES_TAC `r = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[complex_pow; COMPLEX_MUL_RID]) THEN
    REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`Cx(&1) / Cx(&12) +
       cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s /
       (Cx(&1) - cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s) pow 2`;
      `Cx(&0)`;
      `wp t ((Cx(&0) * t + Cx(&s)) / Cx(&N)) /
       (Cx(&2) * Cx pi * ii) pow 2 - Cx(&1) / Cx(&12) -
       cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s /
       (Cx(&1) - cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s) pow 2`] THEN
    REWRITE_TAC[SUMS_POWER_CONST] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; SERIES_0];
      CONV_TAC COMPLEX_RING];
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`Cx(&1) / Cx(&12) + Cx(&0)`;
      `(cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s * nome (&N) t pow r) /
       (Cx(&1) - cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s *
                 nome (&N) t pow r) pow 2`;
      `wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) /
       (Cx(&2) * Cx pi * ii) pow 2 - Cx(&1) / Cx(&12) -
       (cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s * nome (&N) t pow r) /
       (Cx(&1) - cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s *
                 nome (&N) t pow r) pow 2`] THEN
    REWRITE_TAC[SUMS_POWER_CONST] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC TORSION_U_QN THEN ASM_REWRITE_TAC[];
      CONV_TAC COMPLEX_RING]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients times 12 N^2 lie in Z[zeta_N] (WPTORS_COEFF_ZCYCLO): the *)
(* fibre sums are finite sums of integers times powers of zeta_N and of its  *)
(* inverse, and for r = 0 the constant is N^2 + 12 N^2 zeta^s/(1-zeta^s)^2   *)
(* (ZCYCLO_TORSION_CONST). So 12 N^2 wp t ((r t + s)/N) / (2 pi i)^2 is a    *)
(* power series in q_N with coefficients in Z[zeta_N]                        *)
(* (WP_TORSION_QN_INTEGRAL).                                                 *)
(* ------------------------------------------------------------------------- *)

let WPTORS_COEFF_ZCYCLO = prove
 (`!N r s n. r < N /\ s < N /\ ~(r = 0 /\ s = 0)
             ==> zcyclo N (Cx(&12 * &N pow 2) * wptors_coeff N r s n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `zcyclo N (Cx(&12 * &N pow 2))` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; ZCYCLO_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n. FINITE {x | x IN from 1 CROSS from 1 /\
                     (N * FST x + r) * SND x = n}) /\
    (!n. FINITE {x | x IN from 1 CROSS from 1 /\
                     (N * FST x - r) * SND x = n}) /\
    (!n. FINITE {x | x IN from 1 CROSS from 1 /\
                     N * FST x * SND x = n})`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_FIBRES_FROM1 THEN
    REWRITE_TAC[FST; SND] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `r:num`; `m:num`; `j:num`]
           TORSION_EXPONENT_BOUNDS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[wptors_coeff; wptors_lambert; COMPLEX_ADD_LDISTRIB;
              COMPLEX_SUB_LDISTRIB] THEN
  REPEAT(MATCH_MP_TAC ZCYCLO_ADD THEN CONJ_TAC) THEN
  TRY(MATCH_MP_TAC ZCYCLO_SUB THEN CONJ_TAC) THENL
   [COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO; ZCYCLO_NUM] THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN
       `Cx(&12 * &N pow 2) *
        (Cx(&1) / Cx(&12) +
         cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s /
         (Cx(&1) - cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s) pow 2) =
        Cx(&(N EXP 2)) +
        Cx(&12) *
        (Cx(&N) pow 2 * cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s /
         (Cx(&1) - cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s) pow 2)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_OF_NUM_POW; CX_MUL; CX_POW] THEN
        CONV_TAC COMPLEX_FIELD;
        MATCH_MP_TAC ZCYCLO_ADD THEN REWRITE_TAC[ZCYCLO_NUM] THEN
        MATCH_MP_TAC ZCYCLO_MUL THEN REWRITE_TAC[ZCYCLO_NUM] THEN
        MATCH_MP_TAC ZCYCLO_TORSION_CONST THEN ASM_ARITH_TAC];
      REWRITE_TAC[COMPLEX_ADD_RID] THEN
      SUBGOAL_THEN `Cx(&12 * &N pow 2) * Cx(&1) / Cx(&12) = Cx(&(N EXP 2))`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_OF_NUM_POW; CX_MUL; CX_POW] THEN
        CONV_TAC COMPLEX_FIELD;
        REWRITE_TAC[ZCYCLO_NUM]]];
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO; ZCYCLO_NUM] THEN
    MATCH_MP_TAC ZCYCLO_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ZCYCLO_MUL THEN REWRITE_TAC[ZCYCLO_NUM; ZCYCLO_ROOT_POW];
    MATCH_MP_TAC ZCYCLO_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ZCYCLO_VSUM THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC ZCYCLO_MUL THEN REWRITE_TAC[ZCYCLO_NUM; ZCYCLO_ROOT_POW];
    MATCH_MP_TAC ZCYCLO_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ZCYCLO_VSUM THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC ZCYCLO_MUL THEN REWRITE_TAC[ZCYCLO_NUM; ZCYCLO_ROOT_INV_POW];
    MATCH_MP_TAC ZCYCLO_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ZCYCLO_MUL THEN REWRITE_TAC[ZCYCLO_NUM] THEN
    MATCH_MP_TAC ZCYCLO_VSUM THEN ASM_REWRITE_TAC[ZCYCLO_NUM]]);;

let WP_TORSION_QN_INTEGRAL = prove
 (`!N r s. r < N /\ s < N /\ ~(r = 0 /\ s = 0)
           ==> ?b. (!n. zcyclo N (b n)) /\
                   !t. t IN upper_halfplane
                       ==> ((\n. b n * nome (&N) t pow n) sums
                            (Cx(&12 * &N pow 2) *
                             wp t ((Cx(&r) * t + Cx(&s)) / Cx(&N)) /
                             (Cx(&2) * Cx pi * ii) pow 2)) (from 0)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\n. Cx(&12 * &N pow 2) * wptors_coeff N r s n` THEN
  ASM_SIMP_TAC[WPTORS_COEFF_ZCYCLO] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
  ASM_SIMP_TAC[WP_TORSION_QN_EXPANSION]);;
the_interface := mf_wptorsqn_saved_interface;;
