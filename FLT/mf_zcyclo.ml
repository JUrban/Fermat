(* ========================================================================= *)
(* The ring Z[zeta_N] and the integral factor q E4 E6 / Delta.               *)
(*                                                                           *)
(*   zcyclo N: the subring Z[zeta_N] of C, zeta_N = e^(2 pi i/N), defined    *)
(*   inductively (the integers and zeta_N, closed under negation, sums and   *)
(*   products).                                                              *)
(*   ZCYCLO_EXPLICIT: for N /= 0 it is the set of integer combinations of    *)
(*   1, zeta_N, ..., zeta_N^(N-1).                                           *)
(*                                                                           *)
(*   ZCYCLO_TORSION_CONST: N^2 u/(1-u)^2 lies in Z[zeta_N] for u = zeta_N^s, *)
(*   0 < s < N.                                                              *)
(*                                                                           *)
(*   QE4E6_DIV_DELTA_INTEGRAL: q E4 E6 / Delta = sum a_n q^n on the upper    *)
(*   half plane with integer a_n and a_0 = 1 (an instance of                 *)
(*   ZQEXP_QNOME_MUL_DIV_DELTA for level-one forms with integer              *)
(*   q-coefficients).                                                        *)
(*                                                                           *)
(*   zcyclo_RULES, zcyclo_INDUCT, zcyclo_CASES, ZCYCLO_NUM, ZCYCLO_ROOT,     *)
(*   ZCYCLO_NEG, ZCYCLO_ADD, ZCYCLO_MUL, ZCYCLO_SUB, ZCYCLO_POW,             *)
(*   ZCYCLO_VSUM, ZCYCLO_INT, ZCYCLO_INTEGER, ZCYCLO_ROOT_POW,               *)
(*   ROOT_UNITY_INV_EQ_POW, ZCYCLO_ROOT_INV_POW, ZCYCLO_DIVIDES,             *)
(*   ZCYCLO_CNJ.                                                             *)
(*                                                                           *)
(*   ZSPAN_POW_MOD, ZSPAN_POW_MONO, ZSPAN_POW_ADD, ZSPAN_POW_INTMUL,         *)
(*   ZSPAN_POW_VSUM, ZSPAN_POW_MUL, ZCYCLO_EXPLICIT.                         *)
(*                                                                           *)
(*   ROOT_UNITY_KSUM, ROOT_UNITY_ONE_SUB_INV, ZCYCLO_TORSION_CONST.          *)
(*                                                                           *)
(*   BOUNDED_AT_INFINITY_QNOME_DIV_DELTA, LEVEL_ONE_PERIODIC_1,              *)
(*   QEXP1_QNOME_MUL_DIV_DELTA, ZQEXP_QNOME_MUL_DIV_DELTA,                   *)
(*   QE4E6_DIV_DELTA_INTEGRAL.                                               *)
(*                                                                           *)
(* Proofs. ZCYCLO_EXPLICIT by induction on zcyclo, with w^m = w^(m mod N)    *)
(* for the powers and the products. The constant: (1 - u)^2 sum_(k<=n) k u^k *)
(* = u - (n+1) u^(n+1) + n u^(n+2) (ROOT_UNITY_KSUM) at n = N - 1 gives      *)
(* (1 - u) sum_(k<N) k u^k = -N. The q-series: q g / Delta has a q-expansion *)
(* (QCOEFF: it is holomorphic, has period 1, and is bounded near infinity    *)
(* since |q / Delta| <= 2 there by DELTA_BELOW), and its product with        *)
(* Delta/q = sum tau(n+1) q^n is g, so ZMULTIPLE_UNIT_DIV gives the          *)
(* integrality, as for q j in mf_jexpansion.ml.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 30 theorems of this file are kept.  *)

needs "FLT/mf_jexpansion.ml";;
let mf_zcyclo_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The subring Z[zeta_N] of C, zeta_N = e^(2 pi i/N): zcyclo N is the        *)
(* smallest set that contains the integers and zeta_N and is closed under    *)
(* negation, sums and products (zcyclo_RULES, zcyclo_INDUCT). It is closed   *)
(* under differences, powers and finite sums, and contains the integers and  *)
(* the powers of zeta_N and of its inverse (ROOT_UNITY_INV_EQ_POW: zeta_N^-1 *)
(* = zeta_N^(N-1)). Z[zeta_M] lies in Z[zeta_N] for M | N, N /= 0            *)
(* (ZCYCLO_DIVIDES), and Z[zeta_N] is closed under complex conjugation       *)
(* (ZCYCLO_CNJ).                                                             *)
(* ------------------------------------------------------------------------- *)

let zcyclo_RULES,zcyclo_INDUCT,zcyclo_CASES = new_inductive_definition
 `(!n. zcyclo N (Cx(&n))) /\
  zcyclo N (cexp(Cx(&2) * Cx pi * ii / Cx(&N))) /\
  (!x. zcyclo N x ==> zcyclo N (--x)) /\
  (!x y. zcyclo N x /\ zcyclo N y ==> zcyclo N (x + y)) /\
  (!x y. zcyclo N x /\ zcyclo N y ==> zcyclo N (x * y))`;;

let ZCYCLO_NUM = prove
 (`!N n. zcyclo N (Cx(&n))`,
  REWRITE_TAC[zcyclo_RULES]);;

let ZCYCLO_ROOT = prove
 (`!N. zcyclo N (cexp(Cx(&2) * Cx pi * ii / Cx(&N)))`,
  REWRITE_TAC[zcyclo_RULES]);;

let ZCYCLO_NEG = prove
 (`!N x. zcyclo N x ==> zcyclo N (--x)`,
  REWRITE_TAC[zcyclo_RULES]);;

let ZCYCLO_ADD = prove
 (`!N x y. zcyclo N x /\ zcyclo N y ==> zcyclo N (x + y)`,
  REWRITE_TAC[zcyclo_RULES]);;

let ZCYCLO_MUL = prove
 (`!N x y. zcyclo N x /\ zcyclo N y ==> zcyclo N (x * y)`,
  REWRITE_TAC[zcyclo_RULES]);;

let ZCYCLO_SUB = prove
 (`!N x y. zcyclo N x /\ zcyclo N y ==> zcyclo N (x - y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_sub] THEN
  ASM_SIMP_TAC[ZCYCLO_ADD; ZCYCLO_NEG]);;

let ZCYCLO_POW = prove
 (`!N x n. zcyclo N x ==> zcyclo N (x pow n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[complex_pow; ZCYCLO_NUM; ZCYCLO_MUL]);;

let ZCYCLO_VSUM = prove
 (`!N f:A->complex s.
        FINITE s /\ (!i. i IN s ==> zcyclo N (f i)) ==> zcyclo N (vsum s f)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; ZCYCLO_NUM; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ZCYCLO_ADD THEN ASM_SIMP_TAC[]);;

let ZCYCLO_INT = prove
 (`!N z. zcyclo N (Cx(real_of_int z))`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC)
   (SPEC `z:int` INT_IMAGE) THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG] THEN
  SIMP_TAC[ZCYCLO_NEG; ZCYCLO_NUM]);;

let ZCYCLO_INTEGER = prove
 (`!N x. integer x ==> zcyclo N (Cx x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INTEGER_CASES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[CX_NEG] THEN
  SIMP_TAC[ZCYCLO_NEG; ZCYCLO_NUM]);;

let ZCYCLO_ROOT_POW = prove
 (`!N k. zcyclo N (cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow k)`,
  SIMP_TAC[ZCYCLO_POW; ZCYCLO_ROOT]);;

let ROOT_UNITY_INV_EQ_POW = prove
 (`!N. inv(cexp(Cx(&2) * Cx pi * ii / Cx(&N))) =
       cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow (N - 1)`,
  GEN_TAC THEN ASM_CASES_TAC `N = 0` THENL
   [ASM_REWRITE_TAC[complex_div; COMPLEX_INV_0; COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[CEXP_0; COMPLEX_INV_1; COMPLEX_POW_ONE];
    ALL_TAC] THEN
  MP_TAC(SPEC `N:num` ROOTU_POW_R) THEN ASM_REWRITE_TAC[rootu] THEN
  SUBGOAL_THEN `N = (N - 1) + 1` (fun th -> GEN_REWRITE_TAC
    (LAND_CONV o LAND_CONV o RAND_CONV) [th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
  MP_TAC(SPEC `Cx(&2) * Cx pi * ii / Cx(&N)` CEXP_NZ) THEN
  CONV_TAC COMPLEX_FIELD);;

let ZCYCLO_ROOT_INV_POW = prove
 (`!N k. zcyclo N (inv(cexp(Cx(&2) * Cx pi * ii / Cx(&N))) pow k)`,
  REWRITE_TAC[ROOT_UNITY_INV_EQ_POW; COMPLEX_POW_POW; ZCYCLO_ROOT_POW]);;

(* ------------------------------------------------------------------------- *)
(* For N /= 0, Z[zeta_N] is the set of integer combinations of 1, zeta_N,    *)
(* ..., zeta_N^(N-1) (ZCYCLO_EXPLICIT). For any w with w^N = 1 these         *)
(* combinations contain the powers of w (ZSPAN_POW_MONO, from w^m = w^(m mod *)
(* N)) and are closed under sums, integer multiples, finite sums and         *)
(* products.                                                                 *)
(* ------------------------------------------------------------------------- *)

let ZSPAN_POW_MOD = prove
 (`!N w m. ~(N = 0) /\ w pow N = Cx(&1) ==> w pow m = w pow (m MOD N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `N:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [CONJUNCT1 th]) THEN
  REWRITE_TAC[COMPLEX_POW_ADD] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_POW_POW; COMPLEX_POW_ONE; COMPLEX_MUL_LID]);;

let ZSPAN_POW_MONO = prove
 (`!N w m. ~(N = 0) /\ w pow N = Cx(&1)
           ==> ?c. w pow m =
                   vsum(0..N-1) (\k. Cx(real_of_int(c k)) * w pow k)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\k. if k = m MOD N then &1:int else &0` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vsum(0..N-1) (\k. Cx(real_of_int(if k = m MOD N then &1:int else &0)) *
                      w pow k) =
    vsum(0..N-1) (\k. if k = m MOD N then w pow (m MOD N) else vec 0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
                    COMPLEX_VEC_0];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0] THEN
  SUBGOAL_THEN `m MOD N <= N - 1` (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(SPECL [`m:num`; `N:num`] MOD_LT_EQ) THEN ASM_ARITH_TAC;
    MATCH_MP_TAC ZSPAN_POW_MOD THEN ASM_REWRITE_TAC[]]);;

let ZSPAN_POW_ADD = prove
 (`!N w x y.
        (?c. x = vsum(0..N-1) (\k. Cx(real_of_int(c k)) * w pow k)) /\
        (?d. y = vsum(0..N-1) (\k. Cx(real_of_int(d k)) * w pow k))
        ==> ?e. x + y = vsum(0..N-1) (\k. Cx(real_of_int(e k)) * w pow k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:num->int` SUBST1_TAC)
    (X_CHOOSE_THEN `d:num->int` SUBST1_TAC)) THEN
  EXISTS_TAC `\k. (c:num->int) k + d k` THEN
  REWRITE_TAC[GSYM VSUM_ADD_NUMSEG; int_add_th; CX_ADD] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let ZSPAN_POW_INTMUL = prove
 (`!N w a x.
        (?c. x = vsum(0..N-1) (\k. Cx(real_of_int(c k)) * w pow k))
        ==> ?e. Cx(real_of_int a) * x =
                vsum(0..N-1) (\k. Cx(real_of_int(e k)) * w pow k)`,
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
  EXISTS_TAC `\k. a * (c:num->int) k` THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG; int_mul_th; CX_MUL] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let ZSPAN_POW_VSUM = prove
 (`!N w f:A->complex s.
        FINITE s /\
        (!i. i IN s
             ==> ?c. f i = vsum(0..N-1) (\k. Cx(real_of_int(c k)) * w pow k))
        ==> ?c. vsum s f = vsum(0..N-1) (\k. Cx(real_of_int(c k)) * w pow k)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [EXISTS_TAC `\k:num. &0:int` THEN
    REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC ZSPAN_POW_ADD THEN ASM_SIMP_TAC[]]);;

let ZSPAN_POW_MUL = prove
 (`!N w x y.
        ~(N = 0) /\ w pow N = Cx(&1) /\
        (?c. x = vsum(0..N-1) (\k. Cx(real_of_int(c k)) * w pow k)) /\
        (?d. y = vsum(0..N-1) (\k. Cx(real_of_int(d k)) * w pow k))
        ==> ?e. x * y = vsum(0..N-1) (\k. Cx(real_of_int(e k)) * w pow k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:num->int` SUBST1_TAC)
    (X_CHOOSE_THEN `d:num->int` SUBST1_TAC)))) THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC ZSPAN_POW_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC ZSPAN_POW_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(Cx(real_of_int(c i)) * w pow i) * Cx(real_of_int(d j)) * w pow j =
    Cx(real_of_int((c:num->int) i * d j)) * w pow (i + j)`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_mul_th; CX_MUL; COMPLEX_POW_ADD] THEN
    CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC ZSPAN_POW_INTMUL THEN MATCH_MP_TAC ZSPAN_POW_MONO THEN
    ASM_REWRITE_TAC[]]);;

let ZCYCLO_EXPLICIT = prove
 (`!N x. ~(N = 0)
         ==> (zcyclo N x <=>
              ?c. x = vsum(0..N-1)
                        (\k. Cx(real_of_int(c k)) *
                             cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow k))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `w = cexp(Cx(&2) * Cx pi * ii / Cx(&N))` THEN
  SUBGOAL_THEN `w pow N = Cx(&1)` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[REWRITE_RULE[rootu] ROOTU_POW_R];
    ALL_TAC] THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
    MATCH_MP_TAC ZCYCLO_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ZCYCLO_MUL THEN
    REWRITE_TAC[ZCYCLO_INT] THEN EXPAND_TAC "w" THEN
    REWRITE_TAC[ZCYCLO_ROOT_POW]] THEN
  SPEC_TAC(`x:complex`,`x:complex`) THEN MATCH_MP_TAC zcyclo_INDUCT THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`N:num`; `w:complex`; `&n:int`; `(w:complex) pow 0`]
           ZSPAN_POW_INTMUL) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC ZSPAN_POW_MONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[int_of_num_th; complex_pow; COMPLEX_MUL_RID];
    GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV) [GSYM COMPLEX_POW_1] THEN
    MATCH_MP_TAC ZSPAN_POW_MONO THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:complex` THEN
    MP_TAC(ISPECL [`N:num`; `w:complex`; `--(&1):int`; `x:complex`]
           ZSPAN_POW_INTMUL) THEN
    REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG] THEN
    REWRITE_TAC[COMPLEX_RING `--Cx(&1) * x = --x`];
    REWRITE_TAC[ZSPAN_POW_ADD];
    REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ZSPAN_POW_MUL THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The constant term at the torsion points with r = 0: for u^N = 1 and u /=  *)
(* 1, (1 - u) sum_(k<N) k u^k = -N (ROOT_UNITY_KSUM,                         *)
(* ROOT_UNITY_ONE_SUB_INV). So N^2 u/(1-u)^2 = u (sum_(k<N) k u^k)^2 lies in *)
(* Z[zeta_N] for u = zeta_N^s with 0 < s < N (ZCYCLO_TORSION_CONST).         *)
(* ------------------------------------------------------------------------- *)

let ROOT_UNITY_KSUM = prove
 (`!u n. (Cx(&1) - u) pow 2 * vsum(0..n) (\k. Cx(&k) * u pow k) =
         u - Cx(&(n + 1)) * u pow (n + 1) + Cx(&n) * u pow (n + 2)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THENL
   [CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_RING;
    ASM_REWRITE_TAC[COMPLEX_ADD_LDISTRIB] THEN
    REWRITE_TAC[ADD1; ARITH_RULE `(n + 1) + 1 = n + 2 /\ (n + 1) + 2 =
      n + 3`] THEN
    REWRITE_TAC[COMPLEX_POW_ADD; GSYM REAL_OF_NUM_ADD; CX_ADD] THEN
    CONV_TAC COMPLEX_RING]);;

let ROOT_UNITY_ONE_SUB_INV = prove
 (`!N u. ~(N = 0) /\ u pow N = Cx(&1) /\ ~(u = Cx(&1))
         ==> (Cx(&1) - u) * vsum(0..N-1) (\k. Cx(&k) * u pow k) = --Cx(&N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`u:complex`; `N - 1`] ROOT_UNITY_KSUM) THEN
  SUBGOAL_THEN `N - 1 + 1 = N /\ N - 1 + 2 = N + 1`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1; COMPLEX_MUL_LID] THEN
  SUBGOAL_THEN `Cx(&(N - 1)) = Cx(&N) - Cx(&1)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LE_1; CX_SUB]; ALL_TAC] THEN
  UNDISCH_TAC `~(u = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD);;

let ZCYCLO_TORSION_CONST = prove
 (`!N s. 0 < s /\ s < N
         ==> zcyclo N (Cx(&N) pow 2 * cexp(Cx(&2) * Cx pi * ii /
           Cx(&N)) pow s /
                       (Cx(&1) - cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s)
                       pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `u = cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s` THEN
  SUBGOAL_THEN `u pow N = Cx(&1)` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[COMPLEX_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
    ASM_SIMP_TAC[REWRITE_RULE[rootu] ROOTU_POW_R; COMPLEX_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u = Cx(&1))` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[GSYM rootu] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `s:num`] ROOTU_POW_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Cx(&1) - u) * vsum(0..N-1) (\k. Cx(&k) * u pow k) = --Cx(&N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ROOT_UNITY_ONE_SUB_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&N) pow 2 * u / (Cx(&1) - u) pow 2 =
    u * vsum(0..N-1) (\k. Cx(&k) * u pow k) pow 2`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `(Cx(&1) - u) * vsum(0..N-1) (\k. Cx(&k) * u pow k) = --Cx(&N)` THEN
    UNDISCH_TAC `~(u = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC ZCYCLO_MUL THEN CONJ_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[ZCYCLO_ROOT_POW]; ALL_TAC] THEN
  MATCH_MP_TAC ZCYCLO_POW THEN MATCH_MP_TAC ZCYCLO_VSUM THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ZCYCLO_MUL THEN REWRITE_TAC[ZCYCLO_NUM] THEN
  EXPAND_TAC "u" THEN REWRITE_TAC[COMPLEX_POW_POW; ZCYCLO_ROOT_POW]);;

(* ------------------------------------------------------------------------- *)
(* q g / Delta has integer q-coefficients if g is a level-one modular form   *)
(* with integer q-coefficients, and its constant term is that of g           *)
(* (ZQEXP_QNOME_MUL_DIV_DELTA). q g / Delta is holomorphic, has period 1 and *)
(* is bounded at infinity, where |q / Delta| <= 2; and (Delta/q)(q g /       *)
(* Delta) = g, where Delta/q is integral with constant term 1                *)
(* (ZMULTIPLE_UNIT_DIV). The case g = E4 E6 (QE4E6_DIV_DELTA_INTEGRAL): q E4 *)
(* E6 / Delta = sum a_n q^n with integer a_n and a_0 = 1.                    *)
(* ------------------------------------------------------------------------- *)

let BOUNDED_AT_INFINITY_QNOME_DIV_DELTA = prove
 (`bounded_at_infinity (\z. nome (&1) z / modular_discriminant z)`,
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
  X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC DELTA_BELOW THEN
  MAP_EVERY EXISTS_TAC [`&2:real`; `c:real`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_ZERO; COMPLEX_NORM_DIV] THEN
  MP_TAC(ISPEC `modular_discriminant z` NORM_POS_LE) THEN
  SPEC_TAC(`norm(modular_discriminant z)`,`d:real`) THEN
  SPEC_TAC(`norm(nome (&1) z)`,`a:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < d:real` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

let LEVEL_ONE_PERIODIC_1 = prove
 (`!k g z. modular_form k (group_carrier modular_group) g /\
  z IN upper_halfplane ==> g(z + Cx(&1)) = g z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:num`; `g:complex->complex`; `sl2_t`; `z:complex`]
         MODULAR_FORM_LEVEL_ONE_TRANSFORM) THEN
  ASM_REWRITE_TAC[MAT2_T_IN_SL2Z; FRACTIONAL_LINEAR_T; AUTOMORPHY_FACTOR_T;
                  COMPLEX_POW_ONE;
                  COMPLEX_MUL_LID]);;

let QEXP1_QNOME_MUL_DIV_DELTA = prove
 (`!k g. modular_form k (group_carrier modular_group) g
         ==> qexp1 (\z. nome (&1) z * g z / modular_discriminant z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[qexp1] THEN MATCH_MP_TAC QCOEFF THEN
  REWRITE_TAC[REAL_LT_01] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    REWRITE_TAC[HOLOMORPHIC_ON_QNOME] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
    REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_MODULAR_DISCRIMINANT;
                MODULAR_DISCRIMINANT_NONZERO] THEN
    MATCH_MP_TAC MODULAR_FORM_HOLOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `group_carrier modular_group`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SIMP_TAC[QNOME_ADD_PERIOD; REAL_LT_01] THEN
    MP_TAC(SPECL [`12`; `modular_discriminant`; `z:complex`]
           LEVEL_ONE_PERIODIC_1) THEN
    MP_TAC(SPECL [`k:num`; `g:complex->complex`; `z:complex`]
           LEVEL_ONE_PERIODIC_1) THEN
    ASM_SIMP_TAC[MODULAR_FORM_DELTA];
    SUBGOAL_THEN
     `(\z. nome (&1) z * g z / modular_discriminant z) =
      (\z. (\z. nome (&1) z / modular_discriminant z) z * g z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; complex_div] THEN GEN_TAC THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_MUL THEN
    REWRITE_TAC[BOUNDED_AT_INFINITY_QNOME_DIV_DELTA; ETA_AX] THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_BOUNDED THEN
    MAP_EVERY EXISTS_TAC
    [`k:num`; `group_carrier modular_group`; `\A:mat2. Cx(&1)`] THEN
    ASM_REWRITE_TAC[GSYM MODULAR_FORM_ALT]]);;

let ZQEXP_QNOME_MUL_DIV_DELTA = prove
 (`!k g. modular_form k (group_carrier modular_group) g /\ zqexp g
         ==> zqexp (\z. nome (&1) z * g z / modular_discriminant z) /\
             qcoefficient (&1) (\z. nome (&1) z * g z / modular_discriminant z)
                 0 =
             qcoefficient (&1) g 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP QEXP1_QNOME_MUL_DIV_DELTA) THEN
  SUBGOAL_THEN
   `!n. vsum(0..n) (\i. rtau(i + 1) *
                        qcoefficient (&1)
                            (\z. nome (&1) z * g z / modular_discriminant z)
                               (n - i)) =
        qcoefficient (&1) g n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\z. modular_discriminant z / nome (&1) z`;
                   `\z. nome (&1) z * g z / modular_discriminant z`] QEXP1_MUL)
                   THEN
    ASM_REWRITE_TAC[QEXP1_DELTA_DIV_Q] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (\z. modular_discriminant z / nome (&1) z *
                       nome (&1) z * g z / modular_discriminant z) =
      qcoefficient (&1) g`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(SPECL [`&1:real`; `z:complex`] NOME_NZ) THEN
      MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
      CONV_TAC COMPLEX_FIELD;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[VSUM_SING_NUMSEG; SUB_0; ADD_CLAUSES; RTAU_0_1;
                COMPLEX_MUL_LID]] THEN
  MATCH_MP_TAC ZQEXP_SERIES THEN
  EXISTS_TAC `qcoefficient (&1)
      (\z. nome (&1) z * g z / modular_discriminant z)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `qexp1 (\z. nome (&1) z * g z / modular_discriminant z)` THEN
    REWRITE_TAC[qexp1]] THEN
  REWRITE_TAC[GSYM ZMULTIPLE_ONE] THEN X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`&1:int`; `\i. rtau(i + 1)`;
                 `qcoefficient (&1)
                     (\z. nome (&1) z * g z / modular_discriminant z)`;
                     `n:num`]
         ZMULTIPLE_UNIT_DIV) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; RTAU_0_1] THEN CONJ_TAC THENL
     [REWRITE_TAC[TAUZ] THEN MESON_TAC[];
      REWRITE_TAC[ZMULTIPLE_ONE] THEN ASM_MESON_TAC[ZQEXP_QCOEFF]];
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LE_REFL]]);;

let QE4E6_DIV_DELTA_INTEGRAL = prove
 (`?a. (!n. integer(a n)) /\ a 0 = &1 /\
       !z. z IN upper_halfplane
           ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                (nome (&1) z *
                 (eisenstein_e 4 z * eisenstein_e 6 z) /
                     modular_discriminant z))
               (from 0)`,
  MP_TAC(ISPECL [`10`; `\z. eisenstein_e 4 z * eisenstein_e 6 z`]
         ZQEXP_QNOME_MUL_DIV_DELTA) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
             [`4`; `6`; `group_carrier modular_group`; `eisenstein_e 4`;
              `eisenstein_e
              6`]
        MODULAR_FORM_PRODUCT) THEN
      SIMP_TAC[EISNORM_MODULAR_FORM; ARITH];
      MATCH_MP_TAC ZQEXP_MUL THEN
      REWRITE_TAC[ETA_AX; ZQEXP_EISNORM_4; ZQEXP_EISNORM_6]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SIMP_TAC[QCOEFF_EISNORM_MUL; ARITH; VSUM_SING_NUMSEG; SUB_0;
           EISNCOEFF_0; COMPLEX_MUL_LID] THEN
  REWRITE_TAC[zqexp] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  EXISTS_TAC `a:num->real` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `qcoefficient (&1)
       (\z. nome (&1) z *
        (eisenstein_e 4 z * eisenstein_e 6 z) / modular_discriminant z) =
    \n. Cx((a:num->real) n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN ASM_REWRITE_TAC[REAL_LT_01];
    ALL_TAC] THEN
  UNDISCH_TAC
   `qcoefficient (&1) (\z. nome (&1) z * (eisenstein_e 4 z * eisenstein_e 6 z)
     / modular_discriminant z) 0 =
    Cx(&1)` THEN
  ASM_REWRITE_TAC[CX_INJ]);;
the_interface := mf_zcyclo_saved_interface;;
