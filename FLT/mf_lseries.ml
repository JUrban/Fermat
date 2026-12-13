(* ========================================================================= *)
(* Hecke's estimate, the L-series of a cusp form of level one, and the Euler *)
(* product of a normalized eigenform.                                        *)
(*                                                                           *)
(* For f in M_k(SL2(Z)) the function |f(z)|^2 Im(z)^k is SL2(Z)-invariant    *)
(* (PETERSSON_INVARIANT). For a cusp form it is bounded on the upper         *)
(* half-plane (CUSP_FORM_PETERSSON_BOUNDED), by the fundamental domain, the  *)
(* decay |f| <= B |q| near infinity and y^k e^(-4 pi y) <= (k/(4 pi))^k. The *)
(* coefficients of a q-series are integrals over a horizontal segment        *)
(* (QCOEFF_PATH_INTEGRAL),                                                   *)
(*   a_n = integral over [iy,1+iy] of f(z) e^(-2 pi i n z) dz,               *)
(* and y = 1/n gives Hecke's estimate |a_n|^2 <= C n^k (HECKE_BOUND). Hence  *)
(* |tau(n)|^2 <= C n^12 (RTAU_BOUND), and the L-series                       *)
(* L(f,s) = sum_n a_n n^(-s) converges absolutely for Re s > k/2 + 1         *)
(* (LSERIES_ABSCONV, LSERIES_SUMS).                                          *)
(*                                                                           *)
(* For a multiplicative u with absolutely convergent sum, sieving out the    *)
(* primes p <= x one at a time (EULER_SIEVE, with sieveset P the integers    *)
(* prime to P) shows that the products over p <= x of sum_r u(p^r) tend to   *)
(* sum_n u(n) (EULER_PRODUCT_GEN). For a normalized eigenform the Hecke      *)
(* recursion makes each local factor 1/(1 - a_p X + p^(k-1) X^2) with X =    *)
(* p^(-s) (HECKE_LOCAL_FACTOR), so                                           *)
(*   L(f,s) = prod_p (1 - a_p p^(-s) + p^(k-1-2s))^(-1)                      *)
(* for Re s > k/2 + 1 (HECKE_EIGENFORM_EULER_PRODUCT). For Delta this is     *)
(* Ramanujan's product for sum tau(n) n^(-s), Re s > 7                       *)
(* (LSERIES_DELTA_EULER).                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 30 theorems of this file are kept.  *)

needs "FLT/mf_ramanujan.ml";;
let mf_lseries_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The invariant |f(z)|^2 Im(z)^k is bounded for cusp forms of level one.    *)
(* ------------------------------------------------------------------------- *)

let REAL_POW_LE_EXP = prove
 (`!x k. &0 <= x ==> x pow k <= &k pow k * exp x`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
    MP_TAC(SPEC `x:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `exp x = exp(x / &k) pow k` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < &k` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `x / &k` REAL_EXP_LE_X) THEN
  SUBGOAL_THEN `x = &k * x / &k` MP_TAC THENL
   [UNDISCH_TAC `&0 < &k` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= x / &k` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS]; ALL_TAC] THEN
  SPEC_TAC(`x / &k`,`t:real`) THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC);;

let REAL_EXP_NEG_MUL_POW_LE = prove
 (`!a y k. &0 < a /\ &0 <= y ==> exp(--(a * y)) * y pow k <= (&k / a) pow k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a * y:real`; `k:num`] REAL_POW_LE_EXP) THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[REAL_EXP_NEG; REAL_POW_MUL; REAL_POW_DIV] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < a pow k /\ &0 < exp(a * y)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT; REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(exp(a * y)) * y pow k =
    (a pow k * y pow k) * inv(a pow k * exp(a * y)) /\
    &k pow k / a pow k = (&k pow k * exp(a * y)) * inv(a pow k * exp(a * y))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN
    UNDISCH_TAC `&0 < a pow k` THEN UNDISCH_TAC `&0 < exp(a * y)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]);;

let COMPACT_FDOM_BOX = prove
 (`!c. compact {z | abs(Re z) <= &1 / &2 /\ &1 / &2 <= Im z /\ Im z <= c}`,
  GEN_TAC THEN REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED] THEN CONJ_TAC THENL
   [REWRITE_TAC[bounded; IN_ELIM_THM] THEN
    EXISTS_TAC `&1 / &2 + abs c + &1` THEN X_GEN_TAC `w:complex` THEN
    STRIP_TAC THEN MP_TAC(SPEC `w:complex` COMPLEX_NORM_LE_RE_IM) THEN
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN
     `{z | abs(Re z) <= &1 / &2 /\ &1 / &2 <= Im z /\ Im z <= c} =
      {z | Re z <= &1 / &2} INTER {z | Re z >= --(&1 / &2)} INTER
      {z | Im z >= &1 / &2} INTER {z | Im z <= c}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      REPEAT(MATCH_MP_TAC CLOSED_INTER THEN CONJ_TAC) THEN
      REWRITE_TAC[CLOSED_HALFSPACE_RE_LE; CLOSED_HALFSPACE_RE_GE;
                  CLOSED_HALFSPACE_IM_LE; CLOSED_HALFSPACE_IM_GE]]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of a q-series as integrals over a horizontal segment.    *)
(* ------------------------------------------------------------------------- *)

let IM_HORIZONTAL_SEGMENT = prove
 (`!y z. z IN segment[ii * Cx y,Cx(&1) + ii * Cx y] ==> Im z = y`,
  REWRITE_TAC[IN_SEGMENT] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_CMUL; IM_ADD; IM_MUL_CX; IM_MUL_II;
    RE_CX; IM_CX] THEN
  REAL_ARITH_TAC);;

let QSERIES_TERM_PATH_INTEGRAL = prove
 (`!y m n.
        ((\z. nome (&1) z pow m * cexp(--(Cx(&2) * Cx pi * ii * Cx(&n) * z)))
         has_path_integral (if m = n then Cx(&1) else Cx(&0)))
        (linepath(ii * Cx y,Cx(&1) + ii * Cx y))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(\z. nome (&1) z pow m * cexp(--(Cx(&2) * Cx pi * ii * Cx(&n) * z))) =
    (\z. cexp((Cx(&2) * Cx pi * ii * (Cx(&m) - Cx(&n))) * z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; nome; COMPLEX_DIV_1; GSYM CEXP_N;
                GSYM CEXP_ADD] THEN
    GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO;
                    CEXP_0] THEN
    MP_TAC(ISPECL [`ii * Cx y`; `Cx(&1) + ii * Cx y`; `Cx(&1)`]
      HAS_PATH_INTEGRAL_CONST_LINEPATH) THEN
    REWRITE_TAC[COMPLEX_RING `Cx(&1) * ((Cx(&1) + w) - w) = Cx(&1)`];
    ALL_TAC] THEN
  ABBREV_TAC `K = Cx(&2) * Cx pi * ii * (Cx(&m) - Cx(&n))` THEN
  SUBGOAL_THEN `~(K = Cx(&0))` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; PI_NZ; II_NZ; COMPLEX_SUB_0;
                REAL_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z. cexp(K * z) / K`; `\z. cexp(K * z)`;
                 `linepath(ii * Cx y,Cx(&1) + ii * Cx y)`; `(:complex)`]
    PATH_INTEGRAL_PRIMITIVE) THEN
  REWRITE_TAC[VALID_PATH_LINEPATH; SUBSET_UNIV; IN_UNIV; PATHSTART_LINEPATH;
              PATHFINISH_LINEPATH] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN COMPLEX_DIFF_TAC THEN
    UNDISCH_TAC `~(K = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `cexp K = Cx(&1)` MP_TAC THENL
   [EXPAND_TAC "K" THEN
    SUBGOAL_THEN
     `Cx(&2) * Cx pi * ii * (Cx(&m) - Cx(&n)) =
      Cx(&2 * (&m - &n) * pi) * ii`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_MUL; CX_SUB] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC CEXP_INTEGER_2PI THEN SIMP_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_ADD_LDISTRIB; COMPLEX_MUL_RID; CEXP_ADD] THEN
  DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `~(K = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let QSERIES_UNIFORM_SEGMENT = prove
 (`!f a y (E:complex->complex).
        &0 < y /\
        (!z. z IN upper_halfplane ==> ((\m. a m * nome (&1) z pow m) sums f z)
          (from 0)) /\
        (!z. z IN segment[ii * Cx y,Cx(&1) + ii * Cx y]
             ==> norm(E z) = norm(E(ii * Cx y)))
        ==> !e. &0 < e
                ==> ?N. !M z. N <= M /\
                              z IN segment[ii * Cx y,Cx(&1) + ii * Cx y]
                              ==> norm(vsum(0..M)
                                         (\m. a m * nome (&1) z pow m * E z) -
                                       f z * E z) < e`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `S = segment[ii * Cx y,Cx(&1) + ii * Cx y]` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. z IN S
      ==> z IN upper_halfplane /\ Im z = y` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[IM_HORIZONTAL_SEGMENT; IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ii * Cx y) IN upper_halfplane` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z m. (a:num->complex) m * nome (&1) z pow m * E z`;
    `\m. norm((a:num->complex) m * nome (&1) (ii * Cx y) pow m) *
         norm((E:complex->complex)(ii * Cx y))`;
    `\z:complex. z IN S`; `from 0`] SERIES_COMPARISON_UNIFORM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM summable; o_DEF] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[LIFT_CMUL] THEN
      MATCH_MP_TAC SUMMABLE_CMUL THEN
      MATCH_MP_TAC QEXPANSION_ABSCONV THEN
      EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[REAL_LT_01];
      EXISTS_TAC `0` THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
      ASM_SIMP_TAC[NORM_NOME; IM_MUL_II; RE_CX; REAL_MUL_ASSOC;
                   REAL_LE_REFL]];
    ALL_TAC] THEN
  REWRITE_TAC[FROM_INTER_NUMSEG] THEN
  DISCH_THEN(X_CHOOSE_TAC `l:complex->complex`) THEN
  SUBGOAL_THEN `!z. z IN S ==> (l:complex->complex) z = f z * E z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
    EXISTS_TAC `\M. vsum(0..M) (\m. (a:num->complex) m *
                                    nome (&1) z pow m * E z)` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [REWRITE_TAC[LIM_SEQUENTIALLY] THEN X_GEN_TAC `e:real` THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN
       `((\m. (a:num->complex) m * nome (&1) z pow m) sums f z) (from 0)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `(E:complex->complex) z` o
                 MATCH_MP SERIES_COMPLEX_RMUL) THEN
      REWRITE_TAC[sums; FROM_INTER_NUMSEG; GSYM COMPLEX_MUL_ASSOC]];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`M:num`; `z:complex`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`M:num`; `z:complex`]) THEN
  ASM_SIMP_TAC[dist]);;

let QCOEFF_PATH_INTEGRAL = prove
 (`!f a y n.
        &0 < y /\
        (!z. z IN upper_halfplane
         ==> ((\m. a m * nome (&1) z pow m) sums f z) (from 0))
        ==> ((\z. f z * cexp(--(Cx(&2) * Cx pi * ii * Cx(&n) * z)))
             has_path_integral a n) (linepath(ii * Cx y,Cx(&1) + ii * Cx y))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `E = \z. cexp(--(Cx(&2) * Cx pi * ii * Cx(&n) * z))` THEN
  SUBGOAL_THEN
   `(\z. f z * cexp(--(Cx(&2) * Cx pi * ii * Cx(&n) * z))) =
    (\z. f z * (E:complex->complex) z)`
  SUBST1_TAC THENL [EXPAND_TAC "E" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN segment[ii * Cx y,Cx(&1) + ii * Cx y]
        ==> norm((E:complex->complex) z) = norm(E(ii * Cx y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP IM_HORIZONTAL_SEGMENT) THEN
    EXPAND_TAC "E" THEN REWRITE_TAC[NORM_CEXP] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[RE_NEG; RE_MUL_CX; RE_MUL_II; IM_MUL_CX; IM_MUL_II; RE_CX;
                IM_CX] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `a:num->complex`; `y:real`;
                 `E:complex->complex`] QSERIES_UNIFORM_SEGMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!M. ((\z. vsum(0..M) (\m. (a:num->complex) m * nome (&1) z pow m * E z))
         has_path_integral
         vsum(0..M) (\m. a m * (if m = n then Cx(&1) else Cx(&0))))
        (linepath(ii * Cx y,Cx(&1) + ii * Cx y))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC HAS_PATH_INTEGRAL_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC HAS_PATH_INTEGRAL_COMPLEX_LMUL THEN
    EXPAND_TAC "E" THEN REWRITE_TAC[QSERIES_TERM_PATH_INTEGRAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`sequentially`;
    `\M z. vsum(0..M) (\m. (a:num->complex) m * nome (&1) z pow m * E z)`;
    `&1`; `linepath(ii * Cx y,Cx(&1) + ii * Cx y)`;
    `\z. f z * (E:complex->complex) z`] PATH_INTEGRAL_UNIFORM_LIMIT) THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; VALID_PATH_LINEPATH;
              VECTOR_DERIVATIVE_LINEPATH_AT; PATH_IMAGE_LINEPATH] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_RING `(Cx(&1) + w) - w = Cx(&1)`; COMPLEX_NORM_CX;
                  REAL_ABS_NUM; REAL_LE_REFL];
      REWRITE_TAC[EVENTUALLY_SEQUENTIALLY; path_integrable_on] THEN
      EXISTS_TAC `0` THEN ASM_SMT_TAC[];
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP
    HAS_PATH_INTEGRAL_INTEGRAL) MP_TAC) THEN
  SUBGOAL_THEN
   `((\M. path_integral (linepath(ii * Cx y,Cx(&1) + ii * Cx y))
            (\z. vsum(0..M) (\m. (a:num->complex) m * nome (&1) z pow m *
                                 E z))) --> a n) sequentially`
  MP_TAC THENL
   [MATCH_MP_TAC LIM_EVENTUALLY THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    EXISTS_TAC `n:num` THEN X_GEN_TAC `M:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PATH_INTEGRAL_UNIQUE
      (SPEC `M:num` th)]) THEN
    SUBGOAL_THEN
     `vsum(0..M) (\m. (a:num->complex) m *
                      (if m = n then Cx(&1) else Cx(&0))) =
      vsum(0..M) (\m. if m = n then a n else vec 0)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
      REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LIM_UNIQUE o
    CONJ TRIVIAL_LIMIT_SEQUENTIALLY) THEN
  DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The L-series of a cusp form converges absolutely for Re s > k/2 + 1.      *)
(* ------------------------------------------------------------------------- *)

let SQRT_POW_RPOW = prove
 (`!x k. &0 <= x ==> sqrt(x pow k) = x rpow (&k / &2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= x pow k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RPOW_SQRT] THEN REWRITE_TAC[GSYM RPOW_POW] THEN
  ASM_SIMP_TAC[RPOW_RPOW] THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let lseries = new_definition
 `lseries f s = infsum (from 1) (\n. qcoefficient (&1) f n / Cx(&n) cpow s)`;;

(* ------------------------------------------------------------------------- *)
(* Euler products of multiplicative functions, by sieving out primes.        *)
(* ------------------------------------------------------------------------- *)

let sieveset = new_definition
 `sieveset P = {n | 1 <= n /\ !p. p IN P ==> ~(p divides n)}`;;

let SIEVESET_EMPTY = prove
 (`sieveset {} = from 1`,
  REWRITE_TAC[sieveset; NOT_IN_EMPTY; EXTENSION; IN_ELIM_THM; IN_FROM]);;

let SIEVESET_SUBSET = prove
 (`!P. sieveset P SUBSET from 1`,
  SIMP_TAC[sieveset; SUBSET; IN_ELIM_THM; IN_FROM]);;

let SIEVESET_FIBRE = prove
 (`!P q r. prime q /\ ~(q IN P) /\ (!p. p IN P ==> prime p)
           ==> {n | n IN sieveset P /\ index q n = r} =
               IMAGE (\m. q EXP r * m) (sieveset (q INSERT P))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; sieveset; IN_INSERT] THEN
  X_GEN_TAC `n:num` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(SPECL [`n:num`; `q:num`] INDEX_DECOMPOSITION_PRIME) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ; ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
    DISCH_TAC THEN EXISTS_TAC `m:num` THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `~(m = 0) ==> 1 <= m`) THEN DISCH_TAC THEN
      UNDISCH_TAC `1 <= q EXP r * m` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `p:num` THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o check (is_forall o concl)) THEN
    ASM_SIMP_TAC[DIVIDES_LMUL];
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `~(q divides m)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> 1 <= n`) THEN
      ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN ASM_ARITH_TAC;
      X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `prime p /\ ~(p = q) /\ ~(p divides m)` STRIP_ASSUME_TAC
      THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN
      DISCH_THEN(MP_TAC o MATCH_MP PRIME_DIVEXP o CONJ (ASSUME `prime p`)) THEN
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME];
      MATCH_MP_TAC INDEX_UNIQUE THEN EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[]]]);;

let EULER_FACTOR_SUMS = prove
 (`!u:num->complex q.
        family_summable (from 1) u /\ prime q
        ==> ((\r. u(q EXP r)) sums infsum (from 0) (\r. u(q EXP r))) (from 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUMS_INFSUM] THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(q = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `family_summable (from 0) (\r. (u:num->complex)(q EXP r))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`\r. q EXP r`; `from 0`; `u:num->complex`]
      FAMILY_SUMMABLE_REINDEX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[EQ_EXP] THEN MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `from 1` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_FROM] THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; EXP_EQ_0];
    DISCH_THEN(MP_TAC o MATCH_MP USUM_SERIES) THEN MESON_TAC[summable]]);;

let EULER_SIEVE_STEP = prove
 (`!u:num->complex P q.
        (!m n. coprime(m,n) ==> u(m * n) = u m * u n) /\
        family_summable (from 1) u /\ prime q /\ ~(q IN P) /\
        (!p. p IN P ==> prime p)
        ==> family_sum (sieveset P) u =
            infsum (from 0) (\r. u(q EXP r)) *
            family_sum (sieveset (q INSERT P)) u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `!P. family_summable (sieveset P) (u:num->complex)` ASSUME_TAC
  THENL
   [GEN_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
    EXISTS_TAC `from 1` THEN ASM_REWRITE_TAC[SIEVESET_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`index q`; `sieveset P`; `from 0`; `u:num->complex`]
    FAMILY_SUMS_PARTITION) THEN
  ASM_REWRITE_TAC[IN_FROM; LE_0] THEN
  SUBGOAL_THEN
   `!r. family_sum {x | x IN sieveset P /\ index q x = r} (u:num->complex) =
        u(q EXP r) * family_sum (sieveset (q INSERT P)) u`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[SIEVESET_FIBRE] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) FAMILY_SUM_REINDEX o lhs o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[EQ_MULT_LCANCEL; EXP_EQ_0] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_EQ THEN
    EXISTS_TAC `\m. (u:num->complex)(q EXP r) * u m` THEN CONJ_TAC THENL
     [X_GEN_TAC `m:num` THEN
      REWRITE_TAC[sieveset; IN_ELIM_THM; IN_INSERT] THEN STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN MATCH_MP_TAC COPRIME_EXP THEN
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN ASM_SIMP_TAC[USUMS_USUM]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC `\r. (u:num->complex)(q EXP r) *
      family_sum (sieveset (q INSERT P)) u`
  THEN EXISTS_TAC `from 0` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SERIES_COMPLEX_RMUL THEN
  MATCH_MP_TAC EULER_FACTOR_SUMS THEN ASM_REWRITE_TAC[]);;

let EULER_SIEVE = prove
 (`!u:num->complex P.
        (!m n. coprime(m,n) ==> u(m * n) = u m * u n) /\
        family_summable (from 1) u /\ FINITE P /\ (!p. p IN P ==> prime p)
        ==> family_sum (from 1) u =
            cproduct P (\p. infsum (from 0) (\r. u(p EXP r))) *
            family_sum (sieveset P) u`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[CPRODUCT_CLAUSES; SIEVESET_EMPTY; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `P:num->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
  MP_TAC(ISPECL [`u:num->complex`; `P:num->bool`; `q:num`]
    EULER_SIEVE_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Sieving by all primes up to x leaves 1 and numbers beyond x.              *)
(* ------------------------------------------------------------------------- *)

let SIEVESET_PRIMES_LE = prove
 (`!x n. n IN sieveset {p | prime p /\ p <= x} ==> n = 1 \/ x < n`,
  REWRITE_TAC[sieveset; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `n = 1` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC);;

let ONE_IN_SIEVESET = prove
 (`!P. (!p. p IN P ==> prime p) ==> 1 IN sieveset P`,
  REWRITE_TAC[sieveset; IN_ELIM_THM; LE_REFL; DIVIDES_ONE] THEN
  MESON_TAC[PRIME_1]);;

let USUM_DELETE_POINT = prove
 (`!s (u:num->complex) a.
        family_summable s u /\ a IN s ==> family_sum s u = u a +
            family_sum (s DELETE a) u`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  SUBGOAL_THEN
   `((u:num->complex) family_sums (u a + family_sum (s DELETE a) u))
     ({a:num} UNION (s DELETE a))`
  MP_TAC THENL
   [MATCH_MP_TAC USUMS_UNION THEN REPEAT CONJ_TAC THENL
     [SET_TAC[];
      MP_TAC(ISPECL [`{a:num}`; `u:num->complex`] FAMILY_SUMS_FINITE) THEN
      REWRITE_TAC[FINITE_SING; VSUM_SING];
      MATCH_MP_TAC USUMS_USUM THEN MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
      EXISTS_TAC `s:num->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[]];
    SUBGOAL_THEN `{a} UNION (s DELETE a) = s:num->bool` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[]]]);;

let EULER_SIEVE_LIMIT = prove
 (`!u:num->complex.
        real_summable (from 1) (\n. norm(u n))
        ==> ((\x. family_sum (sieveset {p | prime p /\ p <= x}) u) --> u 1)
            sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `family_summable (from 1) (u:num->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC USUMMABLE_REAL_SUMMABLE THEN
    EXISTS_TAC `\n. norm((u:num->complex) n)` THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\n. norm((u:num->complex) n)`; `from 1`]
    REAL_SUMS_INFSUM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `L = real_infsum (from 1) (\n. norm((u:num->complex) n))` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(REWRITE_RULE[real_sums; FROM_INTER_NUMSEG;
                        REALLIM_SEQUENTIALLY] th)) THEN
  DISCH_TAC THEN
  REWRITE_TAC[LIM_SEQUENTIALLY] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 1` THEN
  X_GEN_TAC `x:num` THEN DISCH_TAC THEN
  ABBREV_TAC `S = sieveset {p | prime p /\ p <= x}` THEN
  SUBGOAL_THEN `(1 IN S) /\
      family_summable S (u:num->complex)` STRIP_ASSUME_TAC
  THENL
   [EXPAND_TAC "S" THEN CONJ_TAC THENL
     [MATCH_MP_TAC ONE_IN_SIEVESET THEN SIMP_TAC[IN_ELIM_THM];
      MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `from 1` THEN
      ASM_REWRITE_TAC[SIEVESET_SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:num->bool`; `u:num->complex`; `1`] USUM_DELETE_POINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[dist; VECTOR_ARITH `(a + b) - a:real^N = b`] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `real_infsum (from (x + 1)) (\n. norm((u:num->complex) n))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC USUM_NORM_LE THEN CONJ_TAC THENL
     [MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `S:num->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t:num->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM_GEN THEN
    ASM_REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_FROM] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `n IN S DELETE 1` MP_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "S" THEN REWRITE_TAC[IN_DELETE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP SIEVESET_PRIMES_LE)
        ASSUME_TAC) THEN
      ASM_ARITH_TAC;
      MATCH_MP_TAC REAL_SUMMABLE_FROM_ELSEWHERE THEN EXISTS_TAC `1` THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`\n. norm((u:num->complex) n)`; `L:real`; `1`; `x + 1`]
      REAL_SUMS_OFFSET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN
    REWRITE_TAC[ADD_SUB] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; REAL_ARITH_TAC]]);;

let EULER_PRODUCT_GEN = prove
 (`!u:num->complex.
        (!m n. coprime(m,n) ==> u(m * n) = u m * u n) /\ u 1 = Cx(&1) /\
        real_summable (from 1) (\n. norm(u n))
        ==> ((\x. cproduct {p | prime p /\ p <= x}
                           (\p. infsum (from 0) (\r. u(p EXP r))))
             --> family_sum (from 1) u) sequentially`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `family_summable (from 1) (u:num->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC USUMMABLE_REAL_SUMMABLE THEN
    EXISTS_TAC `\n. norm((u:num->complex) n)` THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EULER_SIEVE_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `U =
       \x. family_sum (sieveset {p | prime p /\ p <= x}) (u:num->complex)` THEN
  ABBREV_TAC `G = \p. infsum (from 0) (\r. (u:num->complex)(p EXP r))` THEN
  SUBGOAL_THEN
   `!x. family_sum (from 1) (u:num->complex) =
        cproduct {p | prime p /\ p <= x} G * U x`
  ASSUME_TAC THENL
   [GEN_TAC THEN MAP_EVERY EXPAND_TAC ["U"; "G"] THEN
    MATCH_MP_TAC EULER_SIEVE THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{m:num | m <= x}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LE] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((U:num->complex) --> Cx(&1)) sequentially` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\x. family_sum (from 1) (u:num->complex) /
      (U:num->complex) x` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `&1` o REWRITE_RULE[LIM_SEQUENTIALLY]) THEN
    REWRITE_TAC[REAL_LT_01; EVENTUALLY_SEQUENTIALLY] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
    DISCH_TAC THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `~((U:num->complex) x = Cx(&0))` MP_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `dist((U:num->complex) x,Cx(&1)) < &1` THEN
      ASM_REWRITE_TAC[DIST_0; COMPLEX_NORM_CX] THEN
      REWRITE_TAC[dist; COMPLEX_SUB_LZERO; NORM_NEG; COMPLEX_NORM_CX] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
      [SPEC `x:num` th]) THEN
    UNDISCH_TAC `~((U:num->complex) x = Cx(&0))` THEN
    SPEC_TAC(`(U:num->complex) x`,`W:complex`) THEN
    SPEC_TAC(`cproduct {p | prime p /\ p <= x} G`,`Q:complex`) THEN
    CONV_TAC COMPLEX_FIELD;
    MP_TAC(ISPECL
           [`sequentially`; `\x:num. family_sum (from 1) (u:num->complex)`;
                   `U:num->complex`; `family_sum (from 1) (u:num->complex)`;
                   `Cx(&1)`] LIM_COMPLEX_DIV) THEN
    REWRITE_TAC[LIM_CONST; COMPLEX_DIV_1; CX_INJ; REAL_OF_NUM_EQ;
                ARITH_EQ] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Euler product of a normalized Hecke eigenform of level one.           *)
(* ------------------------------------------------------------------------- *)

let CPOW_NUM_MUL = prove
 (`!m n s. Cx(&(m * n)) cpow s = Cx(&m) cpow s * Cx(&n) cpow s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
  MATCH_MP_TAC CPOW_MUL_REAL THEN REWRITE_TAC[REAL_CX; RE_CX; REAL_POS]);;

let LSERIES_TERM_MULTIPLICATIVE = prove
 (`!a s. (!m n. coprime(m,n) ==> a(m * n) = a m * a n)
         ==> !m n. coprime(m,n)
                   ==> a(m * n) / Cx(&(m * n)) cpow s =
                       (a m / Cx(&m) cpow s) * (a n / Cx(&n) cpow s)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CPOW_NUM_MUL] THEN
  REWRITE_TAC[complex_div; COMPLEX_INV_MUL] THEN CONV_TAC COMPLEX_RING);;
the_interface := mf_lseries_saved_interface;;
