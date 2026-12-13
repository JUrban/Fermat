(* ========================================================================= *)
(* Laurent q-expansions of the modular unit Delta(q) / Delta(q^N) and of     *)
(* the sharp unit series of level l.                                         *)
(*                                                                           *)
(* Laurent series over Q                                                     *)
(* (FLT/laurentfield.ml):                                                    *)
(*   delta_series = q * prod_n (1 - q^n)^24 (dedekind_eta_unit of            *)
(*   FLT/mf_etaunit.ml is the eta product, so the 24th power is explicit),   *)
(*   delta_series_n p = delta_series(q^p) (by laurent_qexpand) and           *)
(*   modular_unit_series p = delta_series / delta_series_n p;                *)
(*   sharp_index l = gcd(l - 1,12), sharp_exp l =                            *)
(*   24 DIV sharp_index l and sharp_unit_series l =                          *)
(*   q^(-K) * P / P(q^l) with P = dedekind_eta_unit^e, e = sharp_exp l       *)
(*   and K = (l - 1) DIV sharp_index l.                                      *)
(* The first statement: for N <> 0 and z in the upper half-plane the         *)
(* coefficients                                                              *)
(* of the inverse of modular_unit_series N, mapped to C, times nome (&1) (m  *)
(* * z) sum unconditionally (family_sums) over the integers to               *)
(* modular_discriminant(fractional_linear (ring_mat2 (&N) (&0) (&0) (&1)) z) *)
(* / modular_discriminant z. The proof maps the product q-expansion of Delta *)
(* (FLT/mf_level1.ml, mf_etaunit.ml) to Laurent series over C and uses       *)
(* uniqueness of Laurent q-expansions (LAURENT_QNOME_USUMS_UNIQUE). Six      *)
(* helpers are top-level lemmas; the other helpers of each statement are     *)
(* local lets.                                                               *)
(*                                                                           *)
(* The theorems: HASSUM_MODULAR_UNIT_SERIES_INV_QPARAM,                      *)
(* HASSUM_MODULAR_UNIT_SERIES_QPARAM,                                        *)
(* HASSUM_SMUL_MODULAR_UNIT_SERIES_QPARAM,                                   *)
(* HASSUM_SMUL_MODULAR_UNIT_SERIES_INV_QPARAM and                            *)
(* SHARP_UNIT_SERIES_POW_SHARP_INDEX.                                        *)
(*                                                                           *)
(* SHARP_UNIT_SERIES_POW_SHARP_INDEX: for                                    *)
(* l <> 0, sharp_unit_series l ^ sharp_index l = modular_unit_series l in    *)
(* the Laurent field over Q. Writing E for the series of                     *)
(* dedekind_eta_unit, both sides reduce to E^24 / t^(l - 1) / E(q^l)^24      *)
(* (e * s = 24 and K * s = l - 1). Its proof carries local copies (fresh     *)
(* names) of LAURENT_QEXPAND_MUL and RING_HOMOMORPHISM_LAURENT_QEXPAND of    *)
(* FLT/modcurve_phi.ml, which is not in this file's needs.                   *)
(*                                                                           *)
(* HASSUM_MODULAR_UNIT_SERIES_QPARAM: for N <> 0 and z in the upper          *)
(* half-plane the coefficients of modular_unit_series N, mapped to C, times  *)
(* nome (&1) (m * z) sum unconditionally over the integers to                *)
(* modular_discriminant z / modular_discriminant(fractional_linear           *)
(* (ring_mat2 (&N) (&0) (&0) (&1)) z): the Laurent series of q^(1 - N) *     *)
(* (E(q) / E(q^N))^24 (E = cexp o ldelta) times the image of                 *)
(* inv(modular_unit_series N) is 1 by uniqueness                             *)
(* (LAURENT_QNOME_USUMS_UNIQUE). HASSUM_SMUL_MODULAR_UNIT_SERIES_QPARAM and  *)
(* HASSUM_SMUL_MODULAR_UNIT_SERIES_INV_QPARAM rescale                        *)
(* HASSUM_MODULAR_UNIT_SERIES_QPARAM and                                     *)
(* HASSUM_MODULAR_UNIT_SERIES_INV_QPARAM at z / N by N^12 (DELTA_S).         *)
(*                                                                           *)
(* New constants: delta_series, delta_series_n, modular_unit_series,         *)
(* sharp_index, sharp_exp, sharp_unit_series.                                *)
(* The file needs FLT/modcurve_curve.ml (first), FLT/modcurve_qparam.ml,     *)
(* FLT/modcurve_laurent.ml, FLT/mf_level1.ml, FLT/mf_etaunit.ml and          *)
(* FLT/mf_thetaeta.ml.                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 11 theorems of this file are kept.  *)

needs "FLT/modcurve_curve.ml";;
needs "FLT/modcurve_qparam.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/mf_level1.ml";;
needs "FLT/mf_etaunit.ml";;
needs "FLT/mf_thetaeta.ml";;

let delta_series = new_definition
 `delta_series =
    laurent_of rational_field
      (\i. if &1 <= i then rpowser_pow dedekind_eta_unit 24 (num_of_int(i - &1))
           else &0)`;;

let delta_series_n = new_definition
 `delta_series_n p = laurent_qexpand rational_field p delta_series`;;

let modular_unit_series = new_definition
 `modular_unit_series (p:num) =
    ring_mul (laurent_field rational_field) delta_series
             (ring_inv (laurent_field rational_field) (delta_series_n p))`;;

(* ------------------------------------------------------------------------- *)
(* Helpers shared with later statements: unconditional sums of q-expansions  *)
(* ------------------------------------------------------------------------- *)

let USUMS_OF_SUMS_NORM_SUMMABLE = prove
 (`!f:num->complex l.
     (f sums l) (from 0) /\ summable (from 0) (\n. Cx(norm(f n)))
     ==> (f family_sums l) (:num)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[summable; SERIES_CAUCHY] THEN
  REWRITE_TAC[sums; FROM_0; INTER_UNIV; LIM_SEQUENTIALLY; family_sums;
    SUBSET_UNIV] THEN
  STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  EXISTS_TAC `0..(N1 + N2)` THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `u:num->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `dist(vsum(0..N1+N2) f,l:complex) < e / &2` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `u:num->bool` num_FINITE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN
  SUBGOAL_THEN `sum((N1+N2+1)..M) (\n. norm((f:num->complex) n)) < e / &2`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`N1+N2+1`; `M:num`]) THEN
    REWRITE_TAC[VSUM_CX; COMPLEX_NORM_CX; GE] THEN
    ANTS_TAC THENL [ARITH_TAC; REAL_ARITH_TAC]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:num->complex`; `u:num->bool`; `0..N1+N2`] VSUM_DIFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `norm(vsum (u DIFF (0..N1+N2)) (f:num->complex)) < e / &2`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `sum (u DIFF (0..N1+N2)) (\n. norm((f:num->complex) n))` THEN
    ASM_SIMP_TAC[VSUM_NORM; FINITE_DIFF] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `sum((N1+N2+1)..M) (\n. norm((f:num->complex) n))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    REWRITE_TAC[FINITE_NUMSEG; NORM_POS_LE; SUBSET; IN_DIFF; IN_NUMSEG;
      LE_0] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `dist(vsum(0..N1+N2) f,l:complex) < e / &2` THEN
    CONV_TAC NORM_ARITH]);;

let USUMS_QNOME_SHIFTED_POWER_SERIES =
  let qnpow = prove
   (`!k z. nome (&1) (Cx(&k) * z) = nome (&1) z pow k`,
    REWRITE_TAC[nome; GSYM CEXP_N; COMPLEX_DIV_1] THEN REPEAT GEN_TAC THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING) in
  prove
 (`!a:num->complex f K z.
     (!w. norm w < &1 ==> ((\n. a n * w pow n) sums f w) (from 0)) /\
     norm(nome (&1) z) < &1
     ==> ((\m. (if &K <= m then a(num_of_int(m - &K)) else Cx(&0)) *
               nome (&1) (Cx(real_of_int m) * z))
          family_sums (nome (&1) z pow K * f(nome (&1) z))) (:int)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\n. a n * nome (&1) z pow n) family_sums (f(nome (&1) z)))
                 (:num)`
  MP_TAC THENL
   [MATCH_MP_TAC USUMS_OF_SUMS_NORM_SUMMABLE THEN
    CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC POWER_SERIES_CONV_IMP_ABSCONV THEN
    EXISTS_TAC `Cx((norm(nome (&1) z) + &1) / &2)` THEN
    REWRITE_TAC[summable; COMPLEX_NORM_CX] THEN
    MP_TAC(ISPEC `nome (&1) z` NORM_POS_LE) THEN DISCH_TAC THEN CONJ_TAC THENL
     [EXISTS_TAC `(f:complex->complex)(Cx((norm(nome (&1) z) + &1) / &2))` THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[COMPLEX_NORM_CX] THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `nome (&1) z pow
             K` o MATCH_MP FAMILY_SUMS_COMPLEX_LMUL)
    THEN
  MP_TAC(ISPECL [`(:int)`; `IMAGE (\n. &(n + K):int) (:num)`;
     `\m. (if &K <= m then (a:num->complex)(num_of_int(m - &K)) else Cx(&0)) *
          nome (&1) (Cx(real_of_int m) * z)`;
     `nome (&1) z pow K * (f:complex->complex)(nome (&1) z)`]
     FAMILY_SUMS_SUPERSET)
       THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE; NOT_EXISTS_THM;
     COMPLEX_VEC_0] THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int(m - &K)`) THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_ADD; INT_OF_NUM_OF_INT; INT_SUB_LE] THEN
    REWRITE_TAC[INT_ARITH `(m - k) + k:int = m`];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[FAMILY_SUMS_REINDEX; IN_UNIV; INT_OF_NUM_EQ; EQ_ADD_RCANCEL] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[int_of_num_th; qnpow; INT_OF_NUM_LE; LE_ADDR] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; INT_ARITH `(x + y) - y:int = x`;
    NUM_OF_INT_OF_NUM] THEN
  REWRITE_TAC[COMPLEX_POW_ADD] THEN CONV_TAC COMPLEX_RING);;

let RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX = prove
 (`ring_homomorphism(rational_field,complex_ring) Cx`,
  REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
              COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
              CX_NEG; CX_ADD; CX_MUL]);;

let QNOME_1_NUM_MUL_POW = prove
   (`!k z. nome (&1) (Cx(&k) * z) = nome (&1) z pow k`,
    REWRITE_TAC[nome; GSYM CEXP_N; COMPLEX_DIV_1] THEN REPEAT GEN_TAC THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let LAURENT_QNOME_USUMS_SHIFT_SUMS = prove
 (`!A K z l.
        (!i. i < -- &K ==> laurent_coeff complex_ring i A = Cx(&0)) /\
        ((\m. laurent_coeff complex_ring m A *
              nome (&1) (Cx(real_of_int m) * z)) family_sums l) (:int)
        ==> ((\n. laurent_coeff complex_ring (&n - &K) A *
                  nome (&1) z pow n) sums (nome (&1) z pow K * l)) (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\m. laurent_coeff complex_ring m A *
          nome (&1) (Cx(real_of_int m) * z)) family_sums l)
     (IMAGE (\n. &n - &K:int) (:num))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`(:int)`; `IMAGE (\n. &n - &K:int) (:num)`;
       `\m. laurent_coeff complex_ring m A *
            nome (&1) (Cx(real_of_int m) * z)`; `l:complex`]
       FAMILY_SUMS_SUPERSET) THEN
    ASM_REWRITE_TAC[SUBSET_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `x:int` THEN
    REWRITE_TAC[IN_UNIV; IN_IMAGE; NOT_EXISTS_THM; COMPLEX_VEC_0] THEN
    DISCH_TAC THEN ASM_CASES_TAC `x < -- &K:int` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int(x + &K)`) THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT;
                 INT_ARITH `~(x < -- k:int) ==> &0 <= x + k`] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[FAMILY_SUMS_REINDEX; IN_UNIV; INT_OF_NUM_EQ;
               INT_ARITH `!a b c:int. a - c = b - c <=> a = b`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
  DISCH_THEN(MP_TAC o SPEC `nome (&1) z pow K` o
             MATCH_MP SERIES_COMPLEX_LMUL) THEN
  REWRITE_TAC[FROM_0] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_DEF] THEN X_GEN_TAC `n:num` THEN BETA_TAC THEN
  REWRITE_TAC[GSYM QNOME_1_NUM_MUL_POW] THEN
  ONCE_REWRITE_TAC[COMPLEX_RING `a * (c * b):complex = c * (a * b)`] THEN
  REWRITE_TAC[GSYM NOME_ADD] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_sub_th; int_of_num_th; GSYM COMPLEX_ADD_RDISTRIB;
              GSYM CX_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* h = 1 complex form of LAURENT_QPARAM_COEFF_UNIQUE                         *)
(* ------------------------------------------------------------------------- *)
let LAURENT_QNOME_USUMS_UNIQUE = prove
 (`!A B f.
     A IN ring_carrier(laurent_field complex_ring) /\
     B IN ring_carrier(laurent_field complex_ring) /\
     (!z. z IN upper_halfplane
          ==> ((\m. laurent_coeff complex_ring m A *
                    nome (&1) (Cx(real_of_int m) * z)) family_sums (f z))
               (:int)) /\
     (!z. z IN upper_halfplane
          ==> ((\m. laurent_coeff complex_ring m B *
                    nome (&1) (Cx(real_of_int m) * z)) family_sums (f z))
               (:int))
     ==> A = B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `complex_ring` LAURENT_COEFF_BOUNDED) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?K. !i. i < -- &K
            ==> laurent_coeff complex_ring i A = Cx(&0) /\
                laurent_coeff complex_ring i B = Cx(&0)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      MP_TAC(MATCH_MP th
        (ASSUME `A IN ring_carrier(laurent_field complex_ring)`)) THEN
      MP_TAC(MATCH_MP th
        (ASSUME `B IN ring_carrier(laurent_field complex_ring)`))) THEN
    DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
    DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN
    EXISTS_TAC `num_of_int(abs a + abs b)` THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_LE_ADD; INT_ABS_POS] THEN
    ASM_MESON_TAC[INT_ARITH `i < --(abs a + abs b) ==> i < a /\ i < b:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\n. laurent_coeff complex_ring (&n - &K) A) =
    (\n. laurent_coeff complex_ring (&n - &K) B)`
  MP_TAC THENL
   [MATCH_MP_TAC QEXPANSION_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`&1`; `\z. nome (&1) z pow K * f z`] THEN
    REWRITE_TAC[REAL_LT_01] THEN BETA_TAC THEN CONJ_TAC THEN
    X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC LAURENT_QNOME_USUMS_SHIFT_SUMS THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[FUN_EQ_THM]) THEN
  MP_TAC(ISPEC `complex_ring` LAURENT_OF_COEFF) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(fun th -> ONCE_REWRITE_TAC
   [GSYM(MATCH_MP th (ASSUME `A IN ring_carrier(laurent_field complex_ring)`));
    GSYM(MATCH_MP th (ASSUME `B IN ring_carrier(laurent_field complex_ring)`))])
  THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:int` THEN
  ASM_CASES_TAC `i < -- &K:int` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int(i + &K)`) THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `~(i < -- k:int) ==> &0 <= i + k`;
               INT_ARITH `!i k:int. (i + k) - k = i`]);;

let HASSUM_MODULAR_UNIT_SERIES_INV_QPARAM =
  let QP39_PSI_HOL = prove
   (`!N. ~(N = 0)
         ==> (\w. (cexp(ldelta(w pow N)) / cexp(ldelta w)) pow 24)
             holomorphic_on ball(Cx(&0),&1)`,
    let qp39_eh = prove
     (`(\w. cexp(ldelta w)) holomorphic_on ball(Cx(&0),&1)`,
      MATCH_MP_TAC POWER_SERIES_HOLOMORPHIC THEN
      MAP_EVERY EXISTS_TAC [`\k. Cx(dedekind_eta_unit k)`; `from 0`] THEN
      REWRITE_TAC[COMPLEX_SUB_RZERO; COMPLEX_IN_BALL_0] THEN
      REWRITE_TAC[DEDEKIND_ETA_UNIT_SUMS]) in
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REWRITE_TAC[CEXP_NZ; qp39_eh] THEN
    SUBGOAL_THEN `(\w. cexp(ldelta(w pow N))) = (\w. cexp(ldelta w)) o (\w. w
      pow N)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
    EXISTS_TAC `ball(Cx(&0),&1)` THEN
    SIMP_TAC[qp39_eh; HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_ID] THEN
    REWRITE_TAC[COMPLEX_IN_BALL_0; COMPLEX_NORM_POW] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `norm(z:complex) pow 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO_INV THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE; LE_1];
      ASM_REWRITE_TAC[REAL_POW_1]]) in
  let QP39_RATIO = prove
   (`!N z. ~(N = 0)
           ==>
           modular_discriminant(fractional_linear
                                (ring_mat2 (&N) (&0) (&0) (&1):int^2^2)
                    z) /
               modular_discriminant z =
               nome (&1) z pow (N - 1) *
               (cexp(ldelta(nome (&1) z pow N)) / cexp(ldelta(nome (&1) z)))
                 pow 24`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `nome (&1) (Cx(&N) * z) = nome (&1) z pow N` ASSUME_TAC THENL
     [REWRITE_TAC[nome; GSYM CEXP_N; COMPLEX_DIV_1] THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_REWRITE_TAC[MOEBIUS_HECKE_DIAG_MATRIX; MODULAR_DISCRIMINANT_LDELTA;
                    CEXP_N] THEN
    FIRST_X_ASSUM(K ALL_TAC) THEN
    SUBGOAL_THEN `?M. N = SUC M` (CHOOSE_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `N - 1` THEN ASM_ARITH_TAC; REWRITE_TAC[SUC_SUB1]] THEN
    MP_TAC(SPEC `Cx(&2) * Cx pi * ii * z / Cx(&1)` CEXP_NZ) THEN
    MP_TAC(SPEC `ldelta(nome (&1) z)` CEXP_NZ) THEN
    REWRITE_TAC[GSYM nome; complex_pow; COMPLEX_POW_DIV] THEN
    SPEC_TAC(`nome (&1) z`,`w:complex`) THEN
    SPEC_TAC(`cexp(ldelta w)`,`b:complex`) THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(w = Cx(&0)) /\ ~(b = Cx(&0)) ==> ((w * x) * a) / (w * b) = x * a / b`)
       THEN
    ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; CEXP_NZ; ARITH_EQ]) in
  let QP39_PSI_SUMS = prove
   (`!N w. ~(N = 0) /\ norm w < &1
           ==> ((\n. higher_complex_derivative n
                       (\w. (cexp(ldelta(w pow N)) / cexp(ldelta w)) pow 24)
                       (Cx(&0)) / Cx(&(FACT n)) * w pow n) sums
                ((cexp(ldelta(w pow N)) / cexp(ldelta w)) pow 24)) (from 0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\w. (cexp(ldelta(w pow N)) / cexp(ldelta w)) pow 24`;
                   `Cx(&0)`; `w:complex`; `&1`] HOLOMORPHIC_POWER_SERIES) THEN
    ASM_SIMP_TAC[QP39_PSI_HOL; COMPLEX_IN_BALL_0; COMPLEX_SUB_RZERO]) in
  let QP40_B_USUMS = prove
   (`!N z. ~(N = 0) /\ z IN upper_halfplane
       ==> ((\m. (if &(N - 1) <= m
                  then higher_complex_derivative (num_of_int(m - &(N - 1)))
                         (\w. (cexp(ldelta(w pow N)) / cexp(ldelta w)) pow 24)
                           (Cx(&0)) /
                       Cx(&(FACT(num_of_int(m - &(N - 1)))))
                  else Cx(&0)) * nome (&1) (Cx(real_of_int m) * z))
            family_sums
                (modular_discriminant(fractional_linear
                          (ring_mat2 (&N) (&0) (&0) (&1):int^2^2) z)
                 / modular_discriminant z))
            (:int)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[QP39_RATIO] THEN
    MP_TAC(ISPECL
     [`\n. higher_complex_derivative n
             (\w. (cexp(ldelta(w pow N)) / cexp(ldelta w)) pow 24) (Cx(&0)) /
           Cx(&(FACT n))`;
      `\w. (cexp(ldelta(w pow N)) / cexp(ldelta w)) pow 24`; `N - 1`;
        `z:complex`]
     USUMS_QNOME_SHIFTED_POWER_SERIES) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[NORM_QNOME_1_LT] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[] QP39_PSI_SUMS) THEN ASM_REWRITE_TAC[]) in
  let QP41_DSC = prove
   (`delta_series IN ring_carrier(laurent_field rational_field) /\
     !i. laurent_coeff rational_field i delta_series =
         if &1 <= i then rpowser_pow dedekind_eta_unit 24 (num_of_int(i - &1))
         else &0`,
    MP_TAC(ISPECL [`rational_field`;
                   `\i:int. if &1 <= i
                            then rpowser_pow dedekind_eta_unit 24
                                   (num_of_int(i - &1))
                            else &0`; `&1:int`] LAURENT_OF) THEN
    REWRITE_TAC[GSYM delta_series; FIELD_RATIONAL_FIELD;
                RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    BETA_TAC THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RATIONAL_NUM] THEN
      MESON_TAC[RATIONAL_INTEGER; RPOWSER_POW_INTEGER;
                DEDEKIND_ETA_UNIT_INTEGER];
      SIMP_TAC[GSYM INT_NOT_LE]]) in
  let QP41_DS_USUMS = prove
   (`!z. z IN upper_halfplane
         ==> ((\m. laurent_coeff complex_ring m
                     (laurent_coeffmap (rational_field,complex_ring) Cx
                                       delta_series) *
                   nome (&1) (Cx(real_of_int m) * z)) family_sums
                       (modular_discriminant z))
              (:int)`,
    let qp41_hol = prove
     (`(\w. cexp(ldelta w) pow 24) holomorphic_on ball(Cx(&0),&1)`,
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      MATCH_MP_TAC POWER_SERIES_HOLOMORPHIC THEN
      MAP_EVERY EXISTS_TAC [`\k. Cx(dedekind_eta_unit k)`; `from 0`] THEN
      REWRITE_TAC[COMPLEX_SUB_RZERO; COMPLEX_IN_BALL_0] THEN
      REWRITE_TAC[DEDEKIND_ETA_UNIT_SUMS]) in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!w. norm w < &1
          ==> ((\n. Cx(rpowser_pow dedekind_eta_unit 24 n) * w pow n) sums
               (cexp(ldelta w) pow 24)) (from 0)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `!n. higher_complex_derivative n (\w. cexp(ldelta w) pow 24) (Cx(&0)) /
            Cx(&(FACT n)) = Cx(rpowser_pow dedekind_eta_unit 24 n)`
       (fun th -> REWRITE_TAC[GSYM th]) THENL
       [MP_TAC(ISPECL
         [`&1`; `\z. cexp(ldelta(nome (&1) z)) pow 24`;
          `\n. higher_complex_derivative n (\w. cexp(ldelta w) pow 24)
                 (Cx(&0)) / Cx(&(FACT n))`;
          `\n. Cx(rpowser_pow dedekind_eta_unit 24 n)`] QEXPANSION_UNIQUE) THEN
        REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THEN
        X_GEN_TAC `y:complex` THEN DISCH_TAC THENL
         [MP_TAC(ISPECL [`\w. cexp(ldelta w) pow 24`; `Cx(&0)`;
                         `nome (&1) y`; `&1`] HOLOMORPHIC_POWER_SERIES) THEN
          ASM_SIMP_TAC[qp41_hol; COMPLEX_IN_BALL_0; COMPLEX_SUB_RZERO;
                       NORM_QNOME_1_LT];
          MP_TAC(SPEC `24` QEXP1_ETA_UNIT_POW) THEN REWRITE_TAC[ARITH] THEN
          DISCH_THEN(fun th -> MP_TAC(CONJUNCT1 th) THEN
                               REWRITE_TAC[CONJUNCT2 th; qexp1]) THEN
          DISCH_THEN(MP_TAC o SPEC `y:complex`) THEN ASM_SIMP_TAC[]];
        REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`\w. cexp(ldelta w) pow 24`; `Cx(&0)`;
                       `w:complex`; `&1`] HOLOMORPHIC_POWER_SERIES) THEN
        ASM_SIMP_TAC[qp41_hol; COMPLEX_IN_BALL_0; COMPLEX_SUB_RZERO]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\n. Cx(rpowser_pow dedekind_eta_unit 24 n)`;
                   `\w. cexp(ldelta w) pow 24`; `1`; `z:complex`]
           USUMS_QNOME_SHIFTED_POWER_SERIES) THEN
    ASM_SIMP_TAC[NORM_QNOME_1_LT] THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`; `delta_series`]
           LAURENT_COEFFMAP) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
      RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX;
                QP41_DSC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    REWRITE_TAC[MODULAR_DISCRIMINANT_LDELTA; COMPLEX_POW_1; CEXP_N] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[]) in
  let QP41_DSN_USUMS = prove
   (`!N z. ~(N = 0) /\ z IN upper_halfplane
           ==> ((\m. laurent_coeff complex_ring m
                       (laurent_coeffmap (rational_field,complex_ring) Cx
                                         (delta_series_n N)) *
                     nome (&1) (Cx(real_of_int m) * z))
                family_sums
                    (modular_discriminant(fractional_linear
                              (ring_mat2 (&N) (&0) (&0) (&1):int^2^2)
                              z)))
                    (:int)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`; `N:num`;
                   `delta_series`] LAURENT_COEFFMAP_QEXPAND) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
      RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX;
                    QP41_DSC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[delta_series_n; th]) THEN
    SUBGOAL_THEN
     `laurent_coeffmap (rational_field,complex_ring) Cx delta_series IN
      ring_carrier(laurent_field complex_ring)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`; `delta_series`]
             LAURENT_COEFFMAP) THEN
      SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
        RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX; QP41_DSC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `N:num`;
       `laurent_coeffmap (rational_field,complex_ring) Cx delta_series`]
       LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    MATCH_MP_TAC(SMT[FAMILY_SUMS_SUPERSET]
     `!s t (f:int->complex) l. t SUBSET s /\ (!x. x IN s /\ ~(x IN t) ==> f x =
       vec 0) /\
                (f family_sums l) t ==> (f family_sums l) s`) THEN
    EXISTS_TAC `IMAGE (\j:int. j * &N) (:int)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:int` THEN REWRITE_TAC[IN_UNIV; IN_IMAGE] THEN
      STRIP_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
      ASM_MESON_TAC[int_divides; INT_MUL_SYM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FAMILY_SUMS_REINDEX; IN_UNIV; INT_EQ_MUL_RCANCEL;
                 INT_OF_NUM_EQ] THEN
    REWRITE_TAC[o_DEF] THEN
    ASM_SIMP_TAC[INT_DIVIDES_LMUL; INT_DIVIDES_REFL; INT_DIV_MUL;
                 INT_OF_NUM_EQ] THEN
    REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
    REWRITE_TAC[MOEBIUS_HECKE_DIAG_MATRIX] THEN
    MATCH_MP_TAC QP41_DS_USUMS THEN ASM_SIMP_TAC[UHP_CMUL_NUM; LE_1]) in
  let QP42_B = prove
   (`!N. ~(N = 0)
         ==> laurent_of complex_ring
               (\m:int. if &(N - 1) <= m
                        then higher_complex_derivative (num_of_int(m - &(N -
                          1)))
                               (\w. (cexp(ldelta(w pow N)) / cexp(ldelta w))
                                pow
                                 24) (Cx(&0)) /
                             Cx(&(FACT(num_of_int(m - &(N - 1)))))
                        else Cx(&0)) IN
                            ring_carrier(laurent_field complex_ring)
                          /\
             !z. z IN upper_halfplane
                 ==> ((\m:int. laurent_coeff complex_ring m
                         (laurent_of complex_ring
                           (\m:int. if &(N - 1) <= m
                                    then higher_complex_derivative
                                      (num_of_int(m - &(N - 1)))
                                           (\w. (cexp(ldelta(w pow N)) /
                                             cexp(ldelta w)) pow 24) (Cx(&0)) /
                                         Cx(&(FACT(num_of_int(m - &(N - 1)))))
                                    else Cx(&0))) * nome (&1) (Cx(real_of_int
                                      m) * z))
                      family_sums
                          (modular_discriminant(fractional_linear
                                    (ring_mat2 (&N) (&0) (&0) (&1):int^2^2) z)
                                        /
                                        modular_discriminant
                                    z)) (:int)`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`;
      `\m:int. if &(N - 1) <= m
               then higher_complex_derivative (num_of_int(m - &(N - 1)))
                      (\w. (cexp(ldelta(w pow N)) / cexp(ldelta w)) pow 24)
                        (Cx(&0)) /
                    Cx(&(FACT(num_of_int(m - &(N - 1)))))
               else Cx(&0)`; `&(N - 1):int`] LAURENT_OF) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    ANTS_TAC THENL [REWRITE_TAC[GSYM INT_NOT_LT] THEN
      SIMP_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[QP40_B_USUMS]) in
  let qp42_bt = `\N. laurent_of complex_ring
       (\m:int. if &(N - 1) <= m
                then higher_complex_derivative (num_of_int(m - &(N - 1)))
                       (\w. (cexp(ldelta(w pow N)) / cexp(ldelta w)) pow 24)
                         (Cx(&0)) /
                     Cx(&(FACT(num_of_int(m - &(N - 1)))))
                else Cx(&0))` in
  let QP42_BDS = prove
   (`!N. ~(N = 0)
         ==> ring_mul (laurent_field complex_ring)
               (laurent_of complex_ring
                 (\m:int. if &(N - 1) <= m
                          then higher_complex_derivative (num_of_int(m - &(N -
                            1)))
                                 (\w. (cexp(ldelta(w pow N)) / cexp(ldelta w))
                                   pow 24) (Cx(&0)) /
                               Cx(&(FACT(num_of_int(m - &(N - 1)))))
                          else Cx(&0)))
               (laurent_coeffmap (rational_field,complex_ring) Cx delta_series)
                 =
             laurent_coeffmap (rational_field,complex_ring) Cx (delta_series_n
               N)`,
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QP42_B) THEN
    SUBGOAL_THEN `delta_series_n N IN ring_carrier(laurent_field
      rational_field)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `N:num`;
       `delta_series`] LAURENT_QEXPAND) THEN
      ASM_SIMP_TAC[delta_series_n; FIELD_RATIONAL_FIELD; QP41_DSC];
        ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`;
      `delta_series_n N`] LAURENT_COEFFMAP) THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`;
      `delta_series`] LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
      RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX; QP41_DSC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1)
      THEN
    MATCH_MP_TAC LAURENT_QNOME_USUMS_UNIQUE THEN
    EXISTS_TAC `\z.
        modular_discriminant(fractional_linear
                             (ring_mat2 (&N) (&0) (&0) (&1):int^2^2) z)`
        THEN
    ASM_SIMP_TAC[RING_MUL; QP41_DSN_USUMS] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`&1:real`; mk_comb(qp42_bt,`N:num`);
       `laurent_coeffmap (rational_field,complex_ring) Cx delta_series`;
       `\z.
           modular_discriminant(fractional_linear
                                (ring_mat2 (&N) (&0) (&0) (&1):int^2^2)
                    z) /
           modular_discriminant z`; `modular_discriminant`]
       HASSUM_QPARAM_MUL_LAURENT) THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_LT_01; QP41_DS_USUMS; MODULAR_DISCRIMINANT_NONZERO;
                 COMPLEX_DIV_RMUL]) in
  let QP42_FINV = prove
   (`!(r:A ring) a b c.
          field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\ c IN
            ring_carrier r /\
          ~(b = ring_0 r) /\ ring_mul r c a = b
          ==> ring_inv r (ring_mul r a (ring_inv r b)) = c`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    TRANS_TAC EQ_TRANS `ring_mul (r:A ring) (ring_mul r (c:A) (a:A)) (ring_inv r
      (b:A))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_AC; RING_MUL; RING_INV];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_RINV THEN
        ASM_SIMP_TAC[FIELD_UNIT]]) in
  let QP42_INV = prove
   (`!N. ~(N = 0)
         ==> laurent_coeffmap (rational_field,complex_ring) Cx
               (ring_inv (laurent_field rational_field) (modular_unit_series N))
                 =
             laurent_of complex_ring
               (\m:int. if &(N - 1) <= m
                        then higher_complex_derivative (num_of_int(m - &(N -
                          1)))
                               (\w. (cexp(ldelta(w pow N)) / cexp(ldelta w)) pow
                                 24) (Cx(&0)) /
                             Cx(&(FACT(num_of_int(m - &(N - 1)))))
                        else Cx(&0))`,
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QP42_B) THEN
    ASSUME_TAC(CONJUNCT1 QP41_DSC) THEN
    SUBGOAL_THEN `!a n. rpowser_pow a n 0 = a 0 pow n` ASSUME_TAC THENL
     [GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[rpowser_pow; rpowser_mul; real_pow; SUM_SING_NUMSEG;
        SUB_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_coeff rational_field (&1) delta_series = &1`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[QP41_DSC; INT_LE_REFL; INT_SUB_REFL;
       NUM_OF_INT_OF_NUM] THEN
      REWRITE_TAC[dedekind_eta_unit; eta_partial; REAL_POW_ONE]; ALL_TAC] THEN
    SUBGOAL_THEN `&N div &N = &1:int` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_DIV_REFL; INT_OF_NUM_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `delta_series_n N IN ring_carrier(laurent_field rational_field)
      /\
                  laurent_coeff rational_field (&N) (delta_series_n N) = &1`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `N:num`;
       `delta_series`] LAURENT_QEXPAND) THEN
      ASM_SIMP_TAC[delta_series_n; FIELD_RATIONAL_FIELD; INT_DIVIDES_REFL];
        ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`;
      `delta_series_n N`] LAURENT_COEFFMAP) THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`;
      `delta_series`] LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
      RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `~(laurent_coeffmap (rational_field,complex_ring) Cx (delta_series_n N) =
        ring_0(laurent_field complex_ring))` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff complex_ring (&N)`) THEN
      ASM_SIMP_TAC[LRF_COEFF_0; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
        CX_INJ;
                   REAL_OF_NUM_EQ; ARITH_EQ]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`;
      `Cx`] RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
      RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN DISCH_TAC THEN
    SUBGOAL_THEN `field(laurent_field rational_field) /\ field(laurent_field
      complex_ring)`
    STRIP_ASSUME_TAC THENL
     [SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING];
       ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field complex_ring`;
                   `laurent_coeffmap (rational_field,complex_ring) Cx`]
                     FIELD_HOMOMORPHISM_INV) THEN
    MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field complex_ring`;
                   `laurent_coeffmap (rational_field,complex_ring) Cx`]
                     RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[modular_unit_series; RING_MUL; RING_INV] THEN
    MATCH_MP_TAC QP42_FINV THEN ASM_SIMP_TAC[QP42_BDS]) in
  prove
   (`!N z. ~(N = 0) /\ z IN upper_halfplane
        ==> ((\m:int. Cx(laurent_coeff rational_field m
                           (ring_inv (laurent_field rational_field)
                                     (modular_unit_series N))) *
                      nome (&1) (Cx(real_of_int m) * z))
             family_sums
                 (modular_discriminant(fractional_linear
                           (ring_mat2 (&N) (&0) (&0) (&1):int^2^2) z)
                  / modular_discriminant z))
             (:int)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `delta_series_n N IN ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `N:num`;
     `delta_series`] LAURENT_QEXPAND) THEN
    ASM_SIMP_TAC[delta_series_n; FIELD_RATIONAL_FIELD; QP41_DSC]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv (laurent_field rational_field) (modular_unit_series N)
    IN
                ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[modular_unit_series; RING_MUL; RING_INV; QP41_DSC];
     ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`;
     `ring_inv (laurent_field rational_field) (modular_unit_series N)`]
       LAURENT_COEFFMAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
     RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX];
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT2 th)])] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QP42_B) THEN
  ASM_SIMP_TAC[QP42_INV]);;

let HASSUM_MODULAR_UNIT_SERIES_QPARAM =
  let QP145_QNOME_SUB_POW = prove
   (`!n K z. nome (&1) (Cx(&n - &K) * z) =
             nome (&1) z pow n / nome (&1) z pow K`,
    REWRITE_TAC[nome; COMPLEX_DIV_1; GSYM CEXP_N; CX_SUB; GSYM CEXP_SUB] THEN
    REPEAT GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING) in
  let QP145_USUMS_QNOME_NEG_SHIFT = prove
   (`!a:num->complex f K z.
       (!w. norm w < &1 ==> ((\n. a n * w pow n) sums f w) (from 0)) /\
       norm(nome (&1) z) < &1
       ==> ((\m. (if -- &K <= m then a(num_of_int(m + &K)) else Cx(&0)) *
                 nome (&1) (Cx(real_of_int m) * z))
            family_sums (inv(nome (&1) z pow K) * f(nome (&1) z))) (:int)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
    `((\n. a n * nome (&1) z pow n) family_sums (f(nome (&1) z)))
                   (:num)`
    MP_TAC THENL
     [MATCH_MP_TAC USUMS_OF_SUMS_NORM_SUMMABLE THEN
      CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC POWER_SERIES_CONV_IMP_ABSCONV THEN
      EXISTS_TAC `Cx((norm(nome (&1) z) + &1) / &2)` THEN
      REWRITE_TAC[summable; COMPLEX_NORM_CX] THEN
      MP_TAC(ISPEC `nome (&1) z` NORM_POS_LE) THEN DISCH_TAC THEN
       CONJ_TAC THENL
       [EXISTS_TAC
         `(f:complex->complex)(Cx((norm(nome (&1) z) + &1) / &2))` THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[COMPLEX_NORM_CX] THEN
        ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `inv(nome (&1) z pow K)` o
      MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
    MP_TAC(ISPECL [`(:int)`; `IMAGE (\n. &n - &K:int) (:num)`;
       `\m. (if -- &K <= m then (a:num->complex)(num_of_int(m + &K))
             else Cx(&0)) * nome (&1) (Cx(real_of_int m) * z)`;
       `inv(nome (&1) z pow K) * (f:complex->complex)(nome (&1) z)`]
       FAMILY_SUMS_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE; NOT_EXISTS_THM;
       COMPLEX_VEC_0] THEN
      X_GEN_TAC `m:int` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int(m + &K)`) THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT;
        INT_ARITH `--k <= m ==> &0 <= m + k:int`] THEN
      REWRITE_TAC[INT_ARITH `(m + k) - k:int = m`];
      DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[FAMILY_SUMS_REINDEX; IN_UNIV; INT_OF_NUM_EQ;
      INT_ARITH `!x y k:int. x - k = y - k <=> x = y`] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[INT_ARITH `--k <= n - k <=> &0 <= n:int`; INT_POS;
      INT_ARITH `(n - k) + k:int = n`; NUM_OF_INT_OF_NUM] THEN
    REWRITE_TAC[int_sub_th; int_of_num_th; QP145_QNOME_SUB_POW] THEN
    REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING) in
  let QP145_PHI_SUMS =
    let qp145_hol = prove
     (`!N. ~(N = 0)
           ==> (\w. (cexp(ldelta w) / cexp(ldelta(w pow N))) pow 24)
               holomorphic_on ball(Cx(&0),&1)`,
      let qp145_eh = prove
       (`(\w. cexp(ldelta w)) holomorphic_on ball(Cx(&0),&1)`,
        MATCH_MP_TAC POWER_SERIES_HOLOMORPHIC THEN
        MAP_EVERY EXISTS_TAC [`\k. Cx(dedekind_eta_unit k)`; `from 0`] THEN
        REWRITE_TAC[COMPLEX_SUB_RZERO; COMPLEX_IN_BALL_0] THEN
        REWRITE_TAC[DEDEKIND_ETA_UNIT_SUMS]) in
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REWRITE_TAC[CEXP_NZ; qp145_eh] THEN
      SUBGOAL_THEN `(\w. cexp(ldelta(w pow N))) =
                    (\w. cexp(ldelta w)) o (\w. w pow N)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
      EXISTS_TAC `ball(Cx(&0),&1)` THEN
      SIMP_TAC[qp145_eh; HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_ID] THEN
      REWRITE_TAC[COMPLEX_IN_BALL_0; COMPLEX_NORM_POW] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC `norm(z:complex) pow 1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_MONO_INV THEN
        ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE; LE_1];
        ASM_REWRITE_TAC[REAL_POW_1]]) in
    prove
     (`!N w. ~(N = 0) /\ norm w < &1
             ==> ((\n. higher_complex_derivative n
                         (\w. (cexp(ldelta w) / cexp(ldelta(w pow N))) pow 24)
                         (Cx(&0)) / Cx(&(FACT n)) * w pow n) sums
                  ((cexp(ldelta w) / cexp(ldelta(w pow N))) pow 24)) (from 0)`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`\w. (cexp(ldelta w) / cexp(ldelta(w pow N))) pow 24`;
                     `Cx(&0)`; `w:complex`; `&1:real`]
                   HOLOMORPHIC_POWER_SERIES) THEN
      ASM_SIMP_TAC[qp145_hol; COMPLEX_IN_BALL_0; COMPLEX_SUB_RZERO]) in
  let QP145_RATIO = prove
   (`!N z. ~(N = 0)
           ==> modular_discriminant z /
               modular_discriminant(fractional_linear
                        (ring_mat2 (&N) (&0) (&0) (&1):int^2^2) z) =
               inv(nome (&1) z pow (N - 1)) *
               (cexp(ldelta(nome (&1) z)) / cexp(ldelta(nome (&1) z pow N)))
                 pow 24`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `nome (&1) (Cx(&N) * z) = nome (&1) z pow N` ASSUME_TAC THENL
     [REWRITE_TAC[nome; GSYM CEXP_N; COMPLEX_DIV_1] THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_REWRITE_TAC[MOEBIUS_HECKE_DIAG_MATRIX; MODULAR_DISCRIMINANT_LDELTA;
                    CEXP_N] THEN
    FIRST_X_ASSUM(K ALL_TAC) THEN
    SUBGOAL_THEN `?M. N = SUC M` (CHOOSE_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `(N:num) - 1` THEN ASM_ARITH_TAC; REWRITE_TAC[SUC_SUB1]] THEN
    REWRITE_TAC[COMPLEX_POW_DIV] THEN
    MP_TAC(SPECL [`&1:real`; `z:complex`] NOME_NZ) THEN
    MP_TAC(SPEC `ldelta(nome (&1) z pow SUC M)` CEXP_NZ) THEN
    SPEC_TAC(`cexp(ldelta(nome (&1) z pow SUC M))`,`c:complex`) THEN
    SPEC_TAC(`cexp(ldelta(nome (&1) z))`,`a:complex`) THEN
    SPEC_TAC(`nome (&1) z`,`w:complex`) THEN
    REWRITE_TAC[complex_pow] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `~(w pow M = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN CONV_TAC COMPLEX_FIELD) in
  let QP145_B1_USUMS = prove
   (`!N z. ~(N = 0) /\ z IN upper_halfplane
       ==> ((\m. (if -- &(N - 1) <= m
                  then higher_complex_derivative (num_of_int(m + &(N - 1)))
                         (\w. (cexp(ldelta w) / cexp(ldelta(w pow N))) pow 24)
                           (Cx(&0)) /
                       Cx(&(FACT(num_of_int(m + &(N - 1)))))
                  else Cx(&0)) * nome (&1) (Cx(real_of_int m) * z))
            family_sums
                (modular_discriminant z /
                 modular_discriminant(fractional_linear
                          (ring_mat2 (&N) (&0) (&0) (&1):int^2^2)
                          z)))
            (:int)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[QP145_RATIO] THEN
    MP_TAC(ISPECL
     [`\n. higher_complex_derivative n
             (\w. (cexp(ldelta w) / cexp(ldelta(w pow N))) pow 24) (Cx(&0)) /
           Cx(&(FACT n))`;
      `\w. (cexp(ldelta w) / cexp(ldelta(w pow N))) pow 24`; `(N:num) - 1`;
        `z:complex`]
     QP145_USUMS_QNOME_NEG_SHIFT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[NORM_QNOME_1_LT] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[] QP145_PHI_SUMS) THEN ASM_REWRITE_TAC[]) in
  let QP145_MUSC = prove
   (`!N. ~(N = 0)
         ==> modular_unit_series N IN
             ring_carrier(laurent_field rational_field)`,
    let qp145_dsc = prove
     (`delta_series IN ring_carrier(laurent_field rational_field)`,
      MP_TAC(ISPECL [`rational_field`;
                     `\i:int. if &1 <= i
                              then rpowser_pow dedekind_eta_unit 24
                                     (num_of_int(i - &1))
                              else &0`; `&1:int`] LAURENT_OF) THEN
      REWRITE_TAC[GSYM delta_series; FIELD_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
      BETA_TAC THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      CONJ_TAC THENL
       [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RATIONAL_NUM] THEN
        MESON_TAC[RATIONAL_INTEGER; RPOWSER_POW_INTEGER;
                  DEDEKIND_ETA_UNIT_INTEGER];
        SIMP_TAC[GSYM INT_NOT_LE]]) in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
      `delta_series_n N IN ring_carrier(laurent_field rational_field)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `N:num`;
       `delta_series`] LAURENT_QEXPAND) THEN
      ASM_SIMP_TAC[delta_series_n; FIELD_RATIONAL_FIELD; qp145_dsc];
      ALL_TAC] THEN
    ASM_SIMP_TAC[modular_unit_series; RING_MUL; RING_INV; qp145_dsc]) in
  let QP145_ONE_USUMS = prove
   (`!z. ((\m. laurent_coeff complex_ring m
                  (ring_1(laurent_field complex_ring)) *
               nome (&1) (Cx(real_of_int m) * z)) family_sums (Cx(&1)))
                   (:int)`,
    GEN_TAC THEN
    SUBGOAL_THEN `!m. laurent_coeff complex_ring m
                        (ring_1(laurent_field complex_ring)) =
                      if m = &0 then Cx(&1) else Cx(&0)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      REWRITE_TAC[GSYM(MATCH_MP LAURENT_CONST_1 FIELD_COMPLEX_RING)] THEN
      MP_TAC(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING) THEN
      REWRITE_TAC[RING_1; COMPLEX_RING_CLAUSES; IN_UNIV] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(:int)`; `{&0:int}`;
      `\m:int. (if m = &0 then Cx(&1) else Cx(&0)) *
               nome (&1) (Cx(real_of_int m) * z)`; `Cx(&1)`]
      FAMILY_SUMS_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_SING; COMPLEX_VEC_0] THEN
      SIMP_TAC[COMPLEX_MUL_LZERO];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`{&0:int}`;
      `\m:int. (if m = &0 then Cx(&1) else Cx(&0)) *
               nome (&1) (Cx(real_of_int m) * z)`] FAMILY_SUMS_FINITE) THEN
    REWRITE_TAC[FINITE_SING; VSUM_SING] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN BETA_TAC THEN
    REWRITE_TAC[int_of_num_th; nome; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
      complex_div; CEXP_0; COMPLEX_MUL_LID]) in
  let qp145_b1 = `\m:int. if -- &(N - 1) <= m
                 then higher_complex_derivative (num_of_int(m + &(N - 1)))
                        (\w. (cexp(ldelta w) / cexp(ldelta(w pow N))) pow 24)
                          (Cx(&0)) /
                      Cx(&(FACT(num_of_int(m + &(N - 1)))))
                 else Cx(&0)` in
  let qp145_B1 = mk_comb(`laurent_of complex_ring`,qp145_b1) in
  let qp145_C = `laurent_coeffmap (rational_field,complex_ring) Cx
                   (modular_unit_series N)` in
  let qp145_IC = mk_comb(`ring_inv (laurent_field complex_ring)`,qp145_C) in
  prove
   (`!N z. ~(N = 0) /\ z IN upper_halfplane
         ==> ((\m:int. Cx(laurent_coeff rational_field m
                            (modular_unit_series N)) *
                       nome (&1) (Cx(real_of_int m) * z))
              family_sums
                  (modular_discriminant z /
                   modular_discriminant(fractional_linear
                            (ring_mat2 (&N) (&0) (&0) (&1):int^2^2)
                            z)))
              (:int)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP QP145_MUSC) THEN
  SUBGOAL_THEN `field(laurent_field rational_field) /\
                field(laurent_field complex_ring)` STRIP_ASSUME_TAC THENL
   [SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`;
    `Cx`] RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
    RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`;
     `modular_unit_series N`] LAURENT_COEFFMAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
     RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX];
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT2 th)] THEN
      ASSUME_TAC(CONJUNCT1 th))] THEN
  MP_TAC(ISPECL [`complex_ring`; qp145_b1; `-- &(N - 1):int`] LAURENT_OF) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ANTS_TAC THENL [REWRITE_TAC[GSYM INT_NOT_LT] THEN SIMP_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN (mk_eq(`laurent_coeffmap (rational_field,complex_ring) Cx
                        (modular_unit_series N)`,
                      mk_comb(`laurent_of complex_ring`,qp145_b1)))
  SUBST1_TAC THENL [ALL_TAC; ASM_SIMP_TAC[QP145_B1_USUMS]] THEN
  MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field complex_ring`;
     `laurent_coeffmap (rational_field,complex_ring) Cx`]
     FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `modular_unit_series N`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> ((\m. laurent_coeff complex_ring m
                    (laurent_coeffmap (rational_field,complex_ring) Cx
                      (ring_inv (laurent_field rational_field)
                                (modular_unit_series N))) *
                  nome (&1) (Cx(real_of_int m) * z))
             family_sums
                 (modular_discriminant(fractional_linear
                           (ring_mat2 (&N) (&0) (&0) (&1):int^2^2) z)
                  / modular_discriminant z))
             (:int)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`;
      `ring_inv (laurent_field rational_field) (modular_unit_series N)`]
      LAURENT_COEFFMAP) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
       RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX; RING_INV];
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])] THEN
    ASM_SIMP_TAC[HASSUM_MODULAR_UNIT_SERIES_INV_QPARAM];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN (mk_eq(list_mk_comb(`ring_mul (laurent_field complex_ring)`,
                                   [qp145_B1; qp145_IC]),
                      `ring_1(laurent_field complex_ring)`))
  ASSUME_TAC THENL
   [MATCH_MP_TAC LAURENT_QNOME_USUMS_UNIQUE THEN
    EXISTS_TAC `\z:complex. Cx(&1)` THEN
    ASM_SIMP_TAC[RING_MUL; RING_1; RING_INV; QP145_ONE_USUMS] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`&1:real`; qp145_B1; qp145_IC;
      `\z. modular_discriminant z /
          modular_discriminant(fractional_linear
                               (ring_mat2 (&N) (&0) (&0) (&1):int^2^2)
                   z)`;
      `\z.
          modular_discriminant(fractional_linear
                               (ring_mat2 (&N) (&0) (&0) (&1):int^2^2) z)
              /
          modular_discriminant z`]
      HASSUM_QPARAM_MUL_LAURENT) THEN
    ASM_SIMP_TAC[REAL_LT_01; RING_INV; QP145_B1_USUMS] THEN
    DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPEC `w:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    MP_TAC(SPEC `fractional_linear (ring_mat2 (&N) (&0) (&0) (&1):int^2^2) w`
           MODULAR_DISCRIMINANT_NONZERO)
    THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_neg(mk_eq(qp145_C,`ring_0(laurent_field complex_ring)`)))
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC (mk_eq(list_mk_comb(
      `ring_mul (laurent_field complex_ring)`,[qp145_B1; qp145_IC]),
      `ring_1(laurent_field complex_ring)`)) THEN
    ASM_SIMP_TAC[RING_INV_0; RING_MUL_RZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field complex_ring`; qp145_B1; qp145_IC]
    RING_LINV_UNIQUE) THEN
  ASM_SIMP_TAC[RING_INV; RING_INV_INV; FIELD_UNIT]);;

let HASSUM_SMUL_MODULAR_UNIT_SERIES_QPARAM = prove
 (`!N z. ~(N = 0) /\ z IN upper_halfplane
         ==> ((\m:int. Cx(inv(&N pow 12) *
                          laurent_coeff rational_field m
                            (modular_unit_series N)) *
                       nome (&N) (Cx(real_of_int m) * z))
              family_sums
                  (modular_discriminant(fractional_linear
                                        (ring_mat2 (&N) (&0) (&0) (&1))
                            (fractional_linear sl2_s z)) /
                           modular_discriminant(fractional_linear sl2_s z)))
                               (:int)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `z / Cx(&N) IN upper_halfplane` ASSUME_TAC THENL
   [UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [UNDISCH_TAC `z IN upper_halfplane` THEN ASM_CASES_TAC `z = Cx(&0)` THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_CX; REAL_LT_REFL]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `z / Cx(&N)`] HASSUM_MODULAR_UNIT_SERIES_QPARAM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(inv(&N pow 12))` o
    MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:int` THEN
    SUBGOAL_THEN `!x. nome (&1) (x * z / Cx(&N)) = nome (&N) (x * z)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[nome] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[CX_MUL; CX_INV; CX_POW] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[MOEBIUS_HECKE_DIAG_MATRIX; FRACTIONAL_LINEAR_S] THEN
    SUBGOAL_THEN `Cx(&N) * --inv z = --inv(z / Cx(&N))` SUBST1_TAC THENL
     [UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `Cx(&N) * z / Cx(&N) = z` SUBST1_TAC THENL
     [UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[DELTA_S] THEN
    MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    MP_TAC(SPEC `z / Cx(&N)` MODULAR_DISCRIMINANT_NONZERO) THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN
    REWRITE_TAC[CX_INV; CX_POW] THEN CONV_TAC COMPLEX_FIELD]);;

let HASSUM_SMUL_MODULAR_UNIT_SERIES_INV_QPARAM = prove
 (`!N z. ~(N = 0) /\ z IN upper_halfplane
         ==> ((\m:int. Cx(&N pow 12 *
                          laurent_coeff rational_field m
                            (ring_inv (laurent_field rational_field)
                                      (modular_unit_series N))) *
                       nome (&N) (Cx(real_of_int m) * z))
              family_sums (modular_discriminant(fractional_linear sl2_s z) /
                    modular_discriminant(fractional_linear
                        (ring_mat2 (&N) (&0) (&0) (&1))
                             (fractional_linear sl2_s z))))
              (:int)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `z / Cx(&N) IN upper_halfplane` ASSUME_TAC THENL
   [UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [UNDISCH_TAC `z IN upper_halfplane` THEN ASM_CASES_TAC `z = Cx(&0)` THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_CX; REAL_LT_REFL]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `z / Cx(&N)`]
    HASSUM_MODULAR_UNIT_SERIES_INV_QPARAM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&N pow 12)` o MATCH_MP FAMILY_SUMS_COMPLEX_LMUL)
  THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:int` THEN
    SUBGOAL_THEN `!x. nome (&1) (x * z / Cx(&N)) = nome (&N) (x * z)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[nome] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    REWRITE_TAC[CX_MUL; CX_POW] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[MOEBIUS_HECKE_DIAG_MATRIX; FRACTIONAL_LINEAR_S] THEN
    SUBGOAL_THEN `Cx(&N) * --inv z = --inv(z / Cx(&N))` SUBST1_TAC THENL
     [UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `Cx(&N) * z / Cx(&N) = z` SUBST1_TAC THENL
     [UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[DELTA_S] THEN
    MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    MP_TAC(SPEC `z / Cx(&N)` MODULAR_DISCRIMINANT_NONZERO) THEN
    UNDISCH_TAC `~(z = Cx(&0))` THEN UNDISCH_TAC `~(Cx(&N) = Cx(&0))` THEN
    REWRITE_TAC[CX_POW] THEN CONV_TAC COMPLEX_FIELD]);;
