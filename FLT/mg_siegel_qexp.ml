(* ========================================================================= *)
(* q-expansions of the Siegel functions. For 0 <= r < N (and N not dividing  *)
(* s when r = 0) the function siegel_fun N r s, divided by its leading       *)
(* exponential, is a power series in exp(2 pi i z / N) whose coefficients    *)
(* are algebraic integers, with constant term 1 - exp(2 pi i s / N) (r = 0)  *)
(* or 1 (r > 0); the same for finite products of powers 12 N k.              *)
(*                                                                           *)
(* The theorems are SIEGEL_UNIT_EXISTS_ISINTEGRAL_HASSUM_SIEGEL_FUN and      *)
(* SIEGEL_UNIT_EXISTS_ISINTEGRAL_HASSUM_PROD_SIEGEL_FUN_POW. (Integral means *)
(* complex_algebraic_integer; the series are sums from 0 in the powers of    *)
(* nome (&N) z; a limit L at i oo is the limit Cx(&0) of the difference at   *)
(* the net at_im_posinfinity, as in FLT/mf_eiscuspval.ml.)                   *)
(*                                                                           *)
(* Route: siegel_fun N r s z times the Euler function of exp(2 pi i z) is    *)
(* an exponential times the two-variable theta function (SIEGEL_FUN_THETA    *)
(* of FLT/mg_siegel.ml, from the Jacobi triple product); the theta           *)
(* series is a family of roots of unity times powers of nome (&N) z and is   *)
(* regrouped by the exponent (QSERIES_FAMILY_SUMS_WEIGHTED); the quotient    *)
(* by the Euler function has a q-expansion (QEXPANSION_DIV), whose           *)
(* coefficients are integral since the Euler function has integer            *)
(* coefficients and constant term 1 (QSERIES_QUOTIENT_ALGEBRAIC_INTEGER).    *)
(* Products are Cauchy products (integral_qseries, SIEGEL_PROD_QEXP over     *)
(* any finite index set, which also serves the slashes of the products in    *)
(* FLT/mg_siegel_forms.ml;                                                   *)
(* SIEGEL_PROD_QEXP_NESTED for the products over r, s < N).                  *)
(*                                                                           *)
(*   integral_qseries h f d: all d n are algebraic integers and              *)
(*                           f z = sum_n d n * nome h z ^ n                  *)
(*                           on upper_halfplane.                             *)
(*                                                                           *)
(* General lemmas: COMPLEX_ALGEBRAIC_INTEGER_ROOT_OF_UNITY,                  *)
(* COMPLEX_ALGEBRAIC_INTEGER_POW, COMPLEX_ALGEBRAIC_INTEGER_NEG,             *)
(* COMPLEX_ALGEBRAIC_INTEGER_LEVEL_OVER_ONE_SUB_ROOT (N / (1 - w) is         *)
(* integral for a root of unity w <> 1 of order dividing N); QEXPANSION_DIV, *)
(* QEXPANSION_UNSHIFT, QSERIES_QUOTIENT_ALGEBRAIC_INTEGER,                   *)
(* QEXPANSION_VANISHING_SUB; CPRODUCT_CPRODUCT_PAIRS, ISUM_ISUM_PAIRS,       *)
(* NSUM_NSUM_PAIRS, VSUM_INDEX_GEOMETRIC.                                    *)
(*                                                                           *)
(* Loading: the order of the needs lines and the calls of prioritize         *)
(* between them are chosen so that in a fresh load every file is read under  *)
(* the order of the numeral priorities that a fresh load of the first of     *)
(* these lines that reads it gives it: FLT/mf_frickedenom.ml comes           *)
(* first and reads its files as in its own fresh load (Library/sl2z.ml is    *)
(* named for the order only). type_invention_error is off for the needs      *)
(* lines and on for the text, which is read with the complex numbers first;  *)
(* the interface and the flag are restored at the end.                       *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 39 theorems of this file are kept.  *)

let mg_siegel_qexp_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mf_frickedenom.ml";;
type_invention_error := false;;
needs "FLT/mg_theta2.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "Library/sl2z.ml";;
type_invention_error := false;;
needs "FLT/mg_siegel.ml";;
type_invention_error := false;;
needs "FLT/mf_structure.ml";;
type_invention_error := false;;
needs "FLT/mf_arith.ml";;
type_invention_error := true;;

let mg_siegel_qexp_saved_interface = !the_interface;;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Algebraic integers (complex_algebraic_integer of FLT/mf_heckering.ml;     *)
(* sums and products are in FLT/mf_frickedenom.ml).                          *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_ALGEBRAIC_INTEGER_ROOT_OF_UNITY = prove
 (`!z n. ~(n = 0) /\ z pow n = Cx(&1) ==> complex_algebraic_integer z`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC)
   (SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[NOT_SUC] THEN DISCH_TAC THEN
  REWRITE_TAC[complex_algebraic_integer] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `\j:num. if j = 0 then &1:int else &0`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\j:num. Cx(real_of_int(if j = 0 then &1 else &0)) * z pow j`;
    `0`; `k:num`] VSUM_CLAUSES_LEFT) THEN
  REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[int_of_num_th; complex_pow; COMPLEX_MUL_LID; ADD_CLAUSES] THEN
  MATCH_MP_TAC(COMPLEX_RING `s = Cx(&0) ==> Cx(&1) = Cx(&1) + s`) THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= j ==> ~(j = 0)`; int_of_num_th;
               COMPLEX_MUL_LZERO; COMPLEX_VEC_0]);;

let COMPLEX_ALGEBRAIC_INTEGER_POW = prove
 (`!z n. complex_algebraic_integer z ==> complex_algebraic_integer(z pow n)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[complex_pow; COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]);;

let COMPLEX_ALGEBRAIC_INTEGER_NEG = prove
 (`!z. complex_algebraic_integer z ==> complex_algebraic_integer(--z)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `--z = Cx(real_of_int(-- &1)) * z` SUBST1_TAC THENL
   [REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG] THEN
    CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]]);;

let VSUM_INDEX_GEOMETRIC = prove
 (`!w n. (w - Cx(&1)) pow 2 * vsum(0..n) (\k. Cx(&k) * w pow k) =
         Cx(&n) * w pow (SUC n) * (w - Cx(&1)) - w pow (SUC n) + w`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0; COMPLEX_ADD_LDISTRIB] THEN
  REWRITE_TAC[complex_pow; GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
  CONV_TAC COMPLEX_RING);;

let COMPLEX_ALGEBRAIC_INTEGER_LEVEL_OVER_ONE_SUB_ROOT = prove
 (`!w N. ~(N = 0) /\ w pow N = Cx(&1) /\ ~(w = Cx(&1))
         ==> complex_algebraic_integer(Cx(&N) * inv(Cx(&1) - w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `Cx(&N) * inv(Cx(&1) - w) = --vsum(0..N-1) (\k. Cx(&k) * w pow k)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`w:complex`; `N - 1`] VSUM_INDEX_GEOMETRIC) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(N = 0) ==> SUC(N - 1) = N`] THEN
    SUBGOAL_THEN `Cx(&(N - 1)) = Cx(&N) - Cx(&1)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; CX_SUB;
                   ARITH_RULE `~(N = 0) ==> 1 <= N`];
      ALL_TAC] THEN
    UNDISCH_TAC `~(w = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_NEG THEN
    MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
    REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES] THEN
    MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_POW THEN
    MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_ROOT_OF_UNITY THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* q-expansions with algebraic integer coefficients. integral_qseries        *)
(* h f d: on the upper half plane f is the sum of the series d n *           *)
(* nome h z pow n, and every d n is an algebraic integer.                    *)
(* ------------------------------------------------------------------------- *)

let integral_qseries = new_definition
 `integral_qseries h (f:complex->complex) (d:num->complex) <=>
        (!n. complex_algebraic_integer(d n)) /\
        (!z. z IN upper_halfplane
         ==> ((\n. d n * nome h z pow n) sums f z) (from 0))`;;

let INTEGRAL_QSERIES_EQ = prove
 (`!h f gf d. (!z. z IN upper_halfplane ==> f z = gf z) /\
  integral_qseries h f d
             ==> integral_qseries h gf d`,
  REWRITE_TAC[integral_qseries] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
  ASM_CASES_TAC `(z:complex) IN upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[]);;

let INTEGRAL_QSERIES_ONE = prove
 (`!h. integral_qseries h (\z. Cx(&1))
                          (\n. if n = 0 then Cx(&1) else Cx(&0))`,
  GEN_TAC THEN REWRITE_TAC[integral_qseries; QSERIES_CONST] THEN
  GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]);;

let INTEGRAL_QSERIES_MUL = prove
 (`!h f gf a b.
        &0 < h /\ integral_qseries h f a /\ integral_qseries h gf b
        ==> integral_qseries h (\z. f z * gf z)
                               (\n. vsum(0..n) (\i. a i * b(n - i)))`,
  REWRITE_TAC[integral_qseries] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_VSUM THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; COMPLEX_ALGEBRAIC_INTEGER_CLAUSES];
    MP_TAC(ISPECL
     [`h:real`; `f:complex->complex`; `gf:complex->complex`;
      `a:num->complex`; `b:num->complex`] QEXPANSION_MUL) THEN
    ASM_SIMP_TAC[]]);;

let INTEGRAL_QSERIES_POW = prove
 (`!h f a. &0 < h /\ integral_qseries h f a
           ==> !k. ?d. integral_qseries h (\z. f z pow k) d /\
                       d 0 = a 0 pow k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[complex_pow] THENL
   [EXISTS_TAC `\n. if n = 0 then Cx(&1) else Cx(&0)` THEN
    REWRITE_TAC[INTEGRAL_QSERIES_ONE];
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:num->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\n. vsum(0..n) (\i. (a:num->complex) i * d(n - i))` THEN
    ASM_SIMP_TAC[INTEGRAL_QSERIES_MUL] THEN
    REWRITE_TAC[VSUM_SING_NUMSEG; SUB_REFL] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The quotient of two q-expansions, where the denominator has no zero on    *)
(* the upper half plane and a nonzero constant term, has a q-expansion, and  *)
(* the numerator is the Cauchy product.                                      *)
(* ------------------------------------------------------------------------- *)

let QEXPANSION_DIV = prove
 (`!h f gf a b.
        &0 < h /\
        (!z. z IN upper_halfplane
         ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. z IN upper_halfplane
         ==> ((\n. b n * nome h z pow n) sums gf z) (from 0)) /\
        ~(b 0 = Cx(&0)) /\ (!z. z IN upper_halfplane ==> ~(gf z = Cx(&0)))
        ==> ?c. (!z. z IN upper_halfplane
                     ==> ((\n. c n * nome h z pow n) sums f z / gf z)
                         (from 0)) /\
                (!n. a n = vsum(0..n) (\i. c i * b(n - i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> ((\n. qcoefficient h (\z. f z / gf z) n * nome h z pow n) sums
             (\z. f z / gf z) z) (from 0)`
  MP_TAC THENL
   [MATCH_MP_TAC QCOEFF THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN MATCH_MP_TAC QEXPANSION_HOLOMORPHIC THENL
       [MAP_EVERY EXISTS_TAC [`h:real`; `a:num->complex`];
        MAP_EVERY EXISTS_TAC [`h:real`; `b:num->complex`]] THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`]
        QEXPANSION_PERIODIC) THEN
      MP_TAC(ISPECL [`h:real`; `gf:complex->complex`; `b:num->complex`]
        QEXPANSION_PERIODIC) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `a:num->complex`]
        QEXPANSION_BOUNDED) THEN
      MP_TAC(ISPECL [`h:real`; `gf:complex->complex`; `b:num->complex`]
        QEXPANSION_LIMIT) THEN
      ASM_REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
      DISCH_THEN(MP_TAC o SPEC `norm((b:num->complex) 0) / &2`) THEN
      ASM_REWRITE_TAC[REAL_HALF; COMPLEX_NORM_NZ] THEN
      DISCH_THEN(X_CHOOSE_THEN `c2:real`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g"))) THEN
      DISCH_THEN(X_CHOOSE_THEN `Bv:real` (X_CHOOSE_TAC `c1:real`)) THEN
      MAP_EVERY EXISTS_TAC
       [`Bv * inv(norm((b:num->complex) 0) / &2)`; `max c1 c2`] THEN
      X_GEN_TAC `z:complex` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
      REWRITE_TAC[complex_div; COMPLEX_NORM_MUL; COMPLEX_NORM_INV] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_INV_EQ] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_REWRITE_TAC[REAL_HALF; COMPLEX_NORM_NZ] THEN
      REMOVE_THEN "g" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NORM_ARITH];
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  EXISTS_TAC `qcoefficient h (\z. (f:complex->complex) z / gf z)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`h:real`; `\z. (f:complex->complex) z / gf z`; `gf:complex->complex`;
    `qcoefficient h (\z. (f:complex->complex) z / gf z)`; `b:num->complex`]
   QEXPANSION_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`h:real`; `f:complex->complex`; `a:num->complex`;
    `\n. vsum(0..n)
          (\i. qcoefficient h (\z. (f:complex->complex) z / gf z) i *
           b(n - i))`]
   QEXPANSION_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[COMPLEX_DIV_RMUL];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let QSERIES_QUOTIENT_ALGEBRAIC_INTEGER = prove
 (`!a b c:num->complex.
        (!n. a n = vsum(0..n) (\i. c i * b(n - i))) /\ b 0 = Cx(&1) /\
        (!n. complex_algebraic_integer(a n)) /\
        (!n. complex_algebraic_integer(b n))
        ==> !n. complex_algebraic_integer(c n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(c:num->complex) n =
    a n + --vsum(0..n) (\i. if i = n then Cx(&0) else c i * b(n - i))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [th]) THEN
    MATCH_MP_TAC(COMPLEX_RING `s = c + r ==> c = s + --r`) THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
     `vsum(0..n) (\i. (if i = n then (c:num->complex) n else Cx(&0)) +
                      (if i = n then Cx(&0) else c i * b(n - i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[SUB_REFL; COMPLEX_MUL_RID; COMPLEX_ADD_RID;
                      COMPLEX_ADD_LID];
      SIMP_TAC[VSUM_ADD; FINITE_NUMSEG] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_DELTA; IN_NUMSEG; LE_0;
                  LE_REFL]];
    MATCH_MP_TAC(el 2 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
    CONJ_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_NEG THEN
    MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN X_GEN_TAC `i:num` THEN
    STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES] THEN
    MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM MATCH_ACCEPT_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`~(i:num = n)`; `i:num <= n`] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication of a q-expansion by a constant and a power of the          *)
(* nome shifts the coefficients upwards.                                     *)
(* ------------------------------------------------------------------------- *)

let QEXPANSION_UNSHIFT = prove
 (`!h (d:num->complex) l Cv M z.
        ((\n. d n * nome h z pow n) sums l) (from 0)
        ==> ((\n. (if M <= n then Cv * d(n - M) else Cx(&0)) *
                  nome h z pow n) sums
             (Cv * nome h z pow M * l)) (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FROM_0] THEN
  SUBGOAL_THEN
   `(\n. (if M <= n then Cv * (d:num->complex)(n - M) else Cx(&0)) *
         nome h z pow n) =
    (\n. if n IN from M
         then (\n. Cv * d(n - M) * nome h z pow n) n else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; IN_FROM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [SERIES_RESTRICT] THEN
  MP_TAC(ISPECL
   [`M:num`; `\n. Cv * (d:num->complex)(n - M) * nome h z pow n`;
    `Cv * nome h z pow M * l`; `0`] SUMS_REINDEX) THEN
  REWRITE_TAC[ADD_CLAUSES; ADD_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(MP_TAC o SPEC `Cv * nome h z pow M` o
    MATCH_MP SERIES_COMPLEX_LMUL) THEN
  REWRITE_TAC[COMPLEX_POW_ADD; GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* A summable family of terms c x * w pow (u x) with weights of absolute     *)
(* value one has finite fibres of u, and regrouped by the exponent it is     *)
(* a power series (the weighted form of QSERIES_FAMILY_SUMS_NOME_POW of      *)
(* Modular/theta.ml).                                                        *)
(* ------------------------------------------------------------------------- *)

let QSERIES_FAMILY_FIBRES_FINITE = prove
 (`!(s:A->bool) (u:A->num) (c:A->complex) w.
        ~(w = Cx(&0)) /\ (!x. x IN s ==> norm(c x) = &1) /\
        family_summable s (\x. c x * w pow (u x))
        ==> !n. FINITE {x | x IN s /\ u x = n}`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `norm(w:complex) pow n` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] FAMILY_SUMMABLE_FINITE_NORM_GE)) THEN
  ASM_SIMP_TAC[REAL_POW_LT; COMPLEX_NORM_NZ] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; REAL_MUL_LID;
               REAL_LE_REFL]);;

let QSERIES_FAMILY_SUMS_WEIGHTED = prove
 (`!(s:A->bool) (u:A->num) (c:A->complex) w l.
        (!n. FINITE {x | x IN s /\ u x = n}) /\
        ((\x. c x * w pow (u x)) family_sums l) s
        ==> ((\n. vsum {x | x IN s /\ u x = n} c * w pow n) sums l)
            (from 0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FROM_0] THEN MATCH_MP_TAC FAMILY_SUMS_SERIES THEN
  MP_TAC(ISPECL
   [`u:A->num`; `s:A->bool`; `(:num)`; `\x:A. c x * w pow (u x)`]
   FAMILY_SUMS_PARTITION) THEN
  REWRITE_TAC[IN_UNIV] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[FAMILY_SUMS_SUMMABLE]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FAMILY_SUM_FINITE; GSYM VSUM_COMPLEX_RMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The exponents of the theta series of a Siegel function: for 0 <= r < N    *)
(* the number N n (n - 1) / 2 + r n is a natural number for every integer n, *)
(* and it is 0 only for n = 0, and for n = 1 when r = 0.                     *)
(* ------------------------------------------------------------------------- *)

let INT_CONSECUTIVE_PRODUCT_HALF = prove
 (`!n:int. &2 <= n \/ n <= -- &1
           ==> ?q. &1 <= q /\ --n <= q /\ n * (n - &1) = &2 * q`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&2:int) divides n * (n - &1)` MP_TAC THENL
   [REWRITE_TAC[INT_2_DIVIDES_MUL; INT_2_DIVIDES_SUB; GSYM num_divides;
                DIVIDES_ONE; ARITH] THEN CONV_TAC TAUT;
    REWRITE_TAC[int_divides]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:int` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [MP_TAC(ISPECL [`&2:int`; `n:int`; `&1:int`; `n - &1:int`]
      INT_LE_MUL2) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    MP_TAC(ISPECL [`--n:int`; `&2:int`; `&1 - n:int`] INT_LE_LMUL) THEN
    REWRITE_TAC[INT_ARITH `--n * (&1 - n):int = n * (n - &1)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]);;

let SIEGEL_QEXP_EXPONENT = prove
 (`!N r. &0 <= r /\ r < &N
         ==> ?p:int->num.
                (!n. &2 * &(p n) = &N * n * (n - &1) + &2 * r * n) /\
                (!n. p n = 0 <=> n = &0 \/ n = &1 /\ r = &0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM FORALL_AND_THM; GSYM SKOLEM_THM] THEN
  X_GEN_TAC `n:int` THEN
  SUBGOAL_THEN
   `?t:int. &0 <= t /\ &N * n * (n - &1) + &2 * r * n = &2 * t /\
            (t = &0 <=> n = &0 \/ n = &1 /\ r = &0)`
  STRIP_ASSUME_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `num_of_int t` THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_EQ; INT_OF_NUM_OF_INT]] THEN
  MP_TAC(SPEC `n:int` (INT_ARITH
   `!n:int. n = &0 \/ n = &1 \/ &2 <= n \/ n <= -- &1`)) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
   (DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC)) THENL
   [EXISTS_TAC `&0:int` THEN INT_ARITH_TAC;
    EXISTS_TAC `r:int` THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INT_CONSECUTIVE_PRODUCT_HALF) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(&N - r) * q + r * (q + n):int` THEN
  SUBGOAL_THEN `&0 < (&N - r) * q /\ &0 <= r * (q + n:int)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC INT_LT_MUL; MATCH_MP_TAC INT_LE_MUL] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_INT_ARITH_TAC;
    UNDISCH_TAC `n * (n - &1):int = &2 * q` THEN CONV_TAC INT_RING;
    ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The terms of the theta series of a Siegel function: a root of unity times *)
(* a power of nome (&N) z.                                                   *)
(* ------------------------------------------------------------------------- *)

let THETA_SIEGEL_TERM = prove
 (`!N r s (p:int->num) n z.
        ~(N = 0) /\
        (!n. &2 * &(p n) = &N * n * (n - &1) + &2 * r * n)
        ==> cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int n) *
                 ((Cx(real_of_int r) * z + Cx(real_of_int s)) / Cx(&N) +
                  (Cx(&1) - z) / Cx(&2)) +
                 Cx pi * ii * Cx(real_of_int n) pow 2 * z) =
            cexp(Cx pi * ii * Cx(real_of_int n) *
                 (Cx(&N) + Cx(&2) * Cx(real_of_int s)) / Cx(&N)) *
            nome (&N) z pow (p n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[nome; GSYM CEXP_N; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `Cx(&((p:int->num) n)) =
    (Cx(&N) * Cx(real_of_int n) * (Cx(real_of_int n) - Cx(&1)) +
     Cx(&2) * Cx(real_of_int r) * Cx(real_of_int n)) / Cx(&2)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `real_of_int` o SPEC `n:int`) THEN
    REWRITE_TAC[int_mul_th; int_add_th; int_sub_th; int_of_num_th] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN
    REWRITE_TAC[CX_MUL; CX_ADD; CX_SUB] THEN CONV_TAC COMPLEX_FIELD;
    SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]]);;

let SIEGEL_EPS_VALUES = prove
 (`!N s. ~(N = 0)
         ==> cexp(Cx pi * ii * Cx(real_of_int(&0)) *
                  (Cx(&N) + Cx(&2) * Cx(real_of_int s)) / Cx(&N)) =
             Cx(&1) /\
             cexp(Cx pi * ii * Cx(real_of_int(&1)) *
                  (Cx(&N) + Cx(&2) * Cx(real_of_int s)) / Cx(&N)) =
             --cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int s) / Cx(&N))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
              CEXP_0] THEN
  SUBGOAL_THEN
   `Cx pi * ii * Cx(&1) * (Cx(&N) + Cx(&2) * Cx(real_of_int s)) / Cx(&N) =
    Cx pi * ii + Cx(&2) * Cx pi * ii * Cx(real_of_int s) / Cx(&N)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
    REWRITE_TAC[CEXP_ADD; CEXP_PI_II] THEN CONV_TAC COMPLEX_RING]);;

let NORM_SIEGEL_EPS = prove
 (`!N s n. norm(cexp(Cx pi * ii * Cx(real_of_int n) *
                     (Cx(&N) + Cx(&2) * Cx(real_of_int s)) / Cx(&N))) = &1`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `Cx pi * ii * Cx(real_of_int n) *
    (Cx(&N) + Cx(&2) * Cx(real_of_int s)) / Cx(&N) =
    ii * Cx(pi * real_of_int n * (&N + &2 * real_of_int s) / &N)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL; CX_DIV; CX_ADD] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[NORM_CEXP_II]]);;

let SIEGEL_EPS_ROOT = prove
 (`!N s n. ~(N = 0)
           ==> cexp(Cx pi * ii * Cx(real_of_int n) *
                    (Cx(&N) + Cx(&2) * Cx(real_of_int s)) / Cx(&N))
               pow (2 * N) = Cx(&1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CEXP_N] THEN
  SUBGOAL_THEN
   `Cx(&(2 * N)) * Cx pi * ii * Cx(real_of_int n) *
    (Cx(&N) + Cx(&2) * Cx(real_of_int s)) / Cx(&N) =
    Cx(&2) * Cx pi * ii * Cx(real_of_int(n * (&N + &2 * s)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; int_mul_th; int_add_th;
                int_of_num_th; CX_ADD] THEN
    SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
    MATCH_MP_TAC CEXP_2_PI_II_INTEGER THEN
    REWRITE_TAC[INTEGER_REAL_OF_INT]]);;

let CEXP_2_PI_II_DIV_LEVEL_NE_1 = prove
 (`!N s. ~(N = 0) /\ ~(&N divides s)
         ==> ~(cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int s) / Cx(&N)) =
               Cx(&1))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `N = 0` THEN ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
  SUBGOAL_THEN
   `Cx(&2) * Cx pi * ii * Cx(real_of_int s) / Cx(&N) =
    ii * Cx(&2 * pi * real_of_int s / &N)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL; CX_DIV] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[CEXP_EQ_1; RE_MUL_II; IM_MUL_II; IM_CX; RE_CX; REAL_NEG_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:real` (CONJUNCTS_THEN2
   (ASSUME_TAC o REWRITE_RULE[int_rep]) ASSUME_TAC)) THEN
  REWRITE_TAC[int_divides] THEN EXISTS_TAC `int_of_real m` THEN
  ASM_REWRITE_TAC[int_eq; int_mul_th; int_of_num_th] THEN
  SUBGOAL_THEN `~(&N = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
  MP_TAC PI_POS THEN
  UNDISCH_TAC `&2 * pi * real_of_int s / &N = &2 * m * pi` THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The theta series of a Siegel function as a power series in nome (&N) z    *)
(* with algebraic integer coefficients.                                      *)
(* ------------------------------------------------------------------------- *)

let THETA_SIEGEL_QSERIES = prove
 (`!N r s.
     &0 <= r /\ r < &N
     ==> ?a. (!n. complex_algebraic_integer(a n)) /\
             a 0 = (if r = &0
                    then Cx(&1) - cexp(Cx(&2) * Cx pi * ii *
                                       Cx(real_of_int s) / Cx(&N))
                    else Cx(&1)) /\
             (!z. z IN upper_halfplane
                  ==> ((\n. a n * nome (&N) z pow n) sums
                       jacobi_theta2
                        ((Cx(real_of_int r) * z + Cx(real_of_int s)) /
                         Cx(&N) + (Cx(&1) - z) / Cx(&2)) z) (from 0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `r:int`] SIEGEL_QEXP_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int->num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `eps = \n:int. cexp(Cx pi * ii * Cx(real_of_int n) *
                       (Cx(&N) + Cx(&2) * Cx(real_of_int s)) / Cx(&N))` THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> ((\n:int. eps n * nome (&N) z pow (p n)) family_sums
             jacobi_theta2
              ((Cx(real_of_int r) * z + Cx(real_of_int s)) / Cx(&N) +
               (Cx(&1) - z) / Cx(&2)) z) (:int)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`(Cx(real_of_int r) * z + Cx(real_of_int s)) / Cx(&N) +
       (Cx(&1) - z) / Cx(&2)`; `z:complex`] FAMILY_SUMS_JACOBI_THETA2) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
    X_GEN_TAC `n:int` THEN DISCH_TAC THEN EXPAND_TAC "eps" THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC THETA_SIEGEL_TERM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. FINITE {n:int | n IN (:int) /\ (p:int->num) n = m}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QSERIES_FAMILY_FIBRES_FINITE THEN
    MAP_EVERY EXISTS_TAC [`eps:int->complex`; `nome (&N) ii`] THEN
    REWRITE_TAC[NOME_NZ] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "eps" THEN
      REWRITE_TAC[NORM_SIEGEL_EPS];
      MATCH_MP_TAC FAMILY_SUMS_SUMMABLE THEN EXISTS_TAC
       `jacobi_theta2
         ((Cx(real_of_int r) * ii + Cx(real_of_int s)) / Cx(&N) +
          (Cx(&1) - ii) / Cx(&2)) ii` THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01]];
    ALL_TAC] THEN
  EXISTS_TAC
   `\m. vsum {n:int | n IN (:int) /\ (p:int->num) n = m}
             (eps:int->complex)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_VSUM THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:int` THEN DISCH_TAC THEN
    MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_ROOT_OF_UNITY THEN
    EXISTS_TAC `2 * N` THEN ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
    EXPAND_TAC "eps" THEN ASM_SIMP_TAC[SIEGEL_EPS_ROOT];
    ASM_REWRITE_TAC[IN_UNIV] THEN COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [SUBGOAL_THEN `{n:int | n = &0 \/ n = &1} = {&0, &1}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY];
        ALL_TAC] THEN
      SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY; INT_OF_NUM_EQ; ARITH_EQ] THEN
      EXPAND_TAC "eps" THEN ASM_SIMP_TAC[SIEGEL_EPS_VALUES] THEN
      REWRITE_TAC[COMPLEX_VEC_0] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[SING_GSPEC; VSUM_SING] THEN EXPAND_TAC "eps" THEN
      ASM_SIMP_TAC[SIEGEL_EPS_VALUES]];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC QSERIES_FAMILY_SUMS_WEIGHTED THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Euler function of exp(2 pi i z) as a power series in nome (&N) z,     *)
(* and the quotient of a Siegel function by its leading exponential as a     *)
(* quotient of the theta function by the Euler function.                     *)
(* ------------------------------------------------------------------------- *)

let EULER_FUNCTION_QEXPANSION_WIDTH = prove
 (`!N. ~(N = 0)
       ==> ?b. (!n. complex_algebraic_integer(b n)) /\ b 0 = Cx(&1) /\
               !z. z IN upper_halfplane
                   ==> ((\n. b n * nome (&N) z pow n) sums
                        euler_function(cexp(Cx(&2) * Cx pi * ii * z)))
                       (from 0)`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC
    EULER_FUNCTION_INTEGER_SERIES THEN
  EXISTS_TAC `qexpand N (\n:num. Cx(a n))` THEN REWRITE_TAC[qexpand] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_ALGEBRAIC_INTEGER_CLAUSES] THEN
    ASM_MESON_TAC[int_rep; COMPLEX_ALGEBRAIC_INTEGER_CLAUSES];
    ASM_SIMP_TAC[DIVIDES_0; DIV_0];
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`N:num`; `\z. euler_function(cexp(Cx(&2) * Cx pi * ii * z))`;
      `\n:num. Cx(a n)`; `z:complex`] QEXPANSION_QEXPAND_WIDTH) THEN
    ASM_REWRITE_TAC[qexpand; nome; COMPLEX_DIV_1] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[NORM_CEXP_2_PI_II_LT_1]]);;

let SIEGEL_FUN_OVER_LEADING = prove
 (`!N r s z.
     ~(N = 0) /\ z IN upper_halfplane
     ==> siegel_fun N r s z /
         (--cexp(Cx pi * ii * Cx(real_of_int s) *
                 (Cx(real_of_int r) - Cx(&N)) / Cx(&N) pow 2) *
          cexp(Cx(&2) * Cx pi * ii *
               (Cx(&6) * Cx(real_of_int r) pow 2 -
                Cx(&6) * Cx(real_of_int r) * Cx(&N) + Cx(&N) pow 2) * z /
               (Cx(&12) * Cx(&N) pow 2))) =
         jacobi_theta2
          ((Cx(real_of_int r) * z + Cx(real_of_int s)) / Cx(&N) +
           (Cx(&1) - z) / Cx(&2)) z /
         euler_function(cexp(Cx(&2) * Cx pi * ii * z))`,
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REPEAT STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(p = Cx(&0)) /\ ~(a = Cx(&0)) /\ ~(e = Cx(&0)) /\
    gf * p = --(a * e * t)
    ==> t / p = gf / (--a * e)`) THEN
  ASM_SIMP_TAC[CEXP_NZ; EULER_FUNCTION_NONZERO; NORM_CEXP_2_PI_II_LT_1;
               SIEGEL_FUN_THETA] THEN
  REPEAT AP_TERM_TAC THEN AP_THM_TAC THEN REPEAT AP_TERM_TAC THEN
  SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

let SIEGEL_CONSTANT_TERM = prove
 (`!N s. ~(N = 0) /\ ~(&N divides s)
         ==> ~(Cx(&1) - cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int s) /
                             Cx(&N)) = Cx(&0)) /\
             complex_algebraic_integer
              (Cx(&N) * inv(Cx(&1) - cexp(Cx(&2) * Cx pi * ii *
                                         Cx(real_of_int s) / Cx(&N))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `s:int`] CEXP_2_PI_II_DIV_LEVEL_NE_1) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `w = cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int s) / Cx(&N))` THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `~(w = Cx(&1))` THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_LEVEL_OVER_ONE_SUB_ROOT THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "w" THEN REWRITE_TAC[GSYM CEXP_N] THEN
  SUBGOAL_THEN
   `Cx(&N) * Cx(&2) * Cx pi * ii * Cx(real_of_int s) / Cx(&N) =
    Cx(&2) * Cx pi * ii * Cx(real_of_int s)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
    MATCH_MP_TAC CEXP_2_PI_II_INTEGER THEN
    REWRITE_TAC[INTEGER_REAL_OF_INT]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of a Siegel function over its leading exponential.        *)
(* ------------------------------------------------------------------------- *)

let SIEGEL_FUN_QEXP = prove
 (`!N r s.
     &0 <= r /\ r < &N /\ (r = &0 ==> ~(&N divides s))
     ==> ?c. integral_qseries (&N)
              (\z. siegel_fun N r s z /
                   (--cexp(Cx pi * ii * Cx(real_of_int s) *
                           (Cx(real_of_int r) - Cx(&N)) / Cx(&N) pow 2) *
                    cexp(Cx(&2) * Cx pi * ii *
                         (Cx(&6) * Cx(real_of_int r) pow 2 -
                          Cx(&6) * Cx(real_of_int r) * Cx(&N) +
                          Cx(&N) pow 2) * z /
                         (Cx(&12) * Cx(&N) pow 2)))) c /\
             c 0 = (if r = &0
                    then Cx(&1) - cexp(Cx(&2) * Cx pi * ii *
                                       Cx(real_of_int s) / Cx(&N))
                    else Cx(&1)) /\
             ~(c 0 = Cx(&0)) /\
             complex_algebraic_integer(Cx(&N) * inv(c 0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `r:int`; `s:int`] THETA_SIEGEL_QSERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `N:num` EULER_FUNCTION_QEXPANSION_WIDTH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`&N:real`;
    `\z. jacobi_theta2
          ((Cx(real_of_int r) * z + Cx(real_of_int s)) / Cx(&N) +
           (Cx(&1) - z) / Cx(&2)) z`;
    `\z. euler_function(cexp(Cx(&2) * Cx pi * ii * z))`;
    `a:num->complex`; `b:num->complex`] QEXPANSION_DIV) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ; CX_INJ; REAL_OF_NUM_EQ;
                  ARITH_EQ] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC EULER_FUNCTION_NONZERO THEN
    ASM_SIMP_TAC[NORM_CEXP_2_PI_II_LT_1];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `0` th) THEN
    MP_TAC(MATCH_MP
     (REWRITE_RULE[IMP_CONJ] QSERIES_QUOTIENT_ALGEBRAIC_INTEGER) th)) THEN
  ASM_REWRITE_TAC[VSUM_SING_NUMSEG; SUB_REFL; COMPLEX_MUL_RID] THEN
  DISCH_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  EXISTS_TAC `c:num->complex` THEN ASM_REWRITE_TAC[integral_qseries] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[SIEGEL_FUN_OVER_LEADING];
    COND_CASES_TAC THENL
     [MATCH_MP_TAC SIEGEL_CONSTANT_TERM THEN ASM_SMT_TAC[];
      REWRITE_TAC[COMPLEX_INV_1; COMPLEX_MUL_RID; CX_INJ; REAL_OF_NUM_EQ;
                  ARITH_EQ; COMPLEX_ALGEBRAIC_INTEGER_CLAUSES]]]);;

(* ------------------------------------------------------------------------- *)
(* Powers 12 N k of one Siegel function: the leading factor is a root of     *)
(* unity of order N times an exponential, and the quotient is an integral    *)
(* q-series.                                                                 *)
(* ------------------------------------------------------------------------- *)

let SIEGEL_LEADING_POW = prove
 (`!N u v k z.
     ~(N = 0)
     ==> (--cexp(Cx pi * ii * Cx(real_of_int v) *
                 (Cx(real_of_int u) - Cx(&N)) / Cx(&N) pow 2) *
          cexp(Cx(&2) * Cx pi * ii *
               (Cx(&6) * Cx(real_of_int u) pow 2 -
                Cx(&6) * Cx(real_of_int u) * Cx(&N) + Cx(&N) pow 2) * z /
               (Cx(&12) * Cx(&N) pow 2))) pow (12 * N * k) =
         cexp(Cx(&12) * Cx pi * ii * Cx(&k) * Cx(real_of_int v) *
              (Cx(real_of_int u) - Cx(&N)) / Cx(&N)) *
         cexp(Cx(&2) * Cx pi * ii *
              Cx(real_of_int
                  (&k * (&6 * u pow 2 - &6 * &N * u + &N pow 2))) *
              z / Cx(&N))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_NEG; EVEN_MULT; ARITH] THEN
  REWRITE_TAC[GSYM CEXP_N] THEN BINOP_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL; int_mul_th; int_sub_th;
              int_add_th; int_pow_th; int_of_num_th; CX_SUB; CX_ADD;
              CX_POW] THEN
  SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD;
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

let SIEGEL_LEADING_CONST_ROOT = prove
 (`!N u v k.
     ~(N = 0)
     ==> cexp(Cx(&12) * Cx pi * ii * Cx(&k) * Cx(real_of_int v) *
              (Cx(real_of_int u) - Cx(&N)) / Cx(&N)) pow N = Cx(&1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CEXP_N] THEN
  SUBGOAL_THEN
   `Cx(&N) * Cx(&12) * Cx pi * ii * Cx(&k) * Cx(real_of_int v) *
    (Cx(real_of_int u) - Cx(&N)) / Cx(&N) =
    Cx(&2) * Cx pi * ii * Cx(real_of_int(&6 * &k * v * (u - &N)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_mul_th; int_sub_th; int_of_num_th; CX_MUL; CX_SUB] THEN
    SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
    MATCH_MP_TAC CEXP_2_PI_II_INTEGER THEN
    REWRITE_TAC[INTEGER_REAL_OF_INT]]);;

let SIEGEL_POW_QEXP = prove
 (`!N u v k.
     ~(N = 0) /\
     (k = 0 \/ &0 <= u /\ u < &N /\ (u = &0 ==> ~(&N divides v)))
     ==> ?Cv d. Cv pow N = Cx(&1) /\
               integral_qseries (&N)
                (\z. siegel_fun N u v z pow (12 * N * k) /
                     (Cv * cexp(Cx(&2) * Cx pi * ii *
                               Cx(real_of_int
                                   (&k * (&6 * u pow 2 - &6 * &N * u +
                                          &N pow 2))) * z / Cx(&N)))) d /\
               d 0 = (if u = &0
                      then Cx(&1) - cexp(Cx(&2) * Cx pi * ii *
                                         Cx(real_of_int v) / Cx(&N))
                      else Cx(&1)) pow (12 * N * k) /\
               ~((if u = &0
                  then Cx(&1) - cexp(Cx(&2) * Cx pi * ii *
                                     Cx(real_of_int v) / Cx(&N))
                  else Cx(&1)) pow (12 * N * k) = Cx(&0)) /\
               complex_algebraic_integer
                (Cx(&N) pow (12 * N * k) *
                 inv((if u = &0
                      then Cx(&1) - cexp(Cx(&2) * Cx pi * ii *
                                         Cx(real_of_int v) / Cx(&N))
                      else Cx(&1)) pow (12 * N * k)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THENL
   [MAP_EVERY EXISTS_TAC
     [`Cx(&1)`; `\n. if n = 0 then Cx(&1) else Cx(&0)`] THEN
    REWRITE_TAC[MULT_CLAUSES; complex_pow; INT_MUL_LZERO; int_of_num_th;
                COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; CEXP_0;
                COMPLEX_POW_ONE; COMPLEX_MUL_LID; COMPLEX_DIV_1;
                COMPLEX_INV_1; INTEGRAL_QSERIES_ONE; CX_INJ;
                REAL_OF_NUM_EQ; ARITH_EQ; COMPLEX_ALGEBRAIC_INTEGER_CLAUSES];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SIEGEL_FUN_QEXP) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ_ALT] INTEGRAL_QSERIES_POW)) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN(MP_TAC o SPEC `12 * N * k`) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->complex` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`cexp(Cx(&12) * Cx pi * ii * Cx(&k) * Cx(real_of_int v) *
          (Cx(real_of_int u) - Cx(&N)) / Cx(&N))`; `d:num->complex`] THEN
  ASM_SIMP_TAC[SIEGEL_LEADING_CONST_ROOT; COMPLEX_POW_EQ_0] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ_ALT] INTEGRAL_QSERIES_EQ)) THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_POW_DIV] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[SIEGEL_LEADING_POW];
    REWRITE_TAC[GSYM COMPLEX_POW_INV; GSYM COMPLEX_POW_MUL] THEN
    MATCH_MP_TAC COMPLEX_ALGEBRAIC_INTEGER_POW THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Products: if f1 and f2, divided by a constant times an exponential        *)
(* exp(2 pi i L z / N), are integral q-series, so is the product, with the   *)
(* product of the constants and the sum of the exponents.                    *)
(* ------------------------------------------------------------------------- *)

let TWISTED_QSERIES_MUL = prove
 (`!N (f1:complex->complex) (f2:complex->complex) C1 C2 L1 L2 d1 d2.
     ~(N = 0) /\
     integral_qseries (&N)
      (\z. f1 z / (C1 * cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int L1) * z /
                             Cx(&N)))) d1 /\
     integral_qseries (&N)
      (\z. f2 z / (C2 * cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int L2) * z /
                             Cx(&N)))) d2
     ==> integral_qseries (&N)
          (\z. (f1 z * f2 z) /
               ((C1 * C2) *
                cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(L1 + L2)) * z /
                     Cx(&N))))
          (\n. vsum(0..n) (\i. d1 i * d2(n - i)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_QSERIES_EQ THEN EXISTS_TAC
   `\z. (f1 z / (C1 * cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int L1) * z /
                           Cx(&N)))) *
        ((f2:complex->complex) z /
         (C2 * cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int L2) * z /
                    Cx(&N))))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[int_add_th; CX_ADD; complex_div; COMPLEX_ADD_RDISTRIB;
                COMPLEX_ADD_LDISTRIB; CEXP_ADD; COMPLEX_INV_MUL] THEN
    CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC INTEGRAL_QSERIES_MUL THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* Products of powers 12 N k of Siegel functions over a finite index set.    *)
(* ------------------------------------------------------------------------- *)

let SIEGEL_PROD_QEXP = prove
 (`!N (u:A->int) (v:A->int) (k:A->num) s.
     ~(N = 0) /\ FINITE s /\
     (!x. x IN s
          ==> k x = 0 \/
              &0 <= u x /\ u x < &N /\ (u x = &0 ==> ~(&N divides v x)))
     ==> ?Cv d.
           Cv pow N = Cx(&1) /\
           integral_qseries (&N)
            (\z. cproduct s
                  (\x. siegel_fun N (u x) (v x) z pow (12 * N * k x)) /
                 (Cv * cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int
                               (isum s (\x. &(k x) *
                                            (&6 * u x pow 2 -
                                             &6 * &N * u x + &N pow 2)))) *
                           z / Cx(&N)))) d /\
           d 0 = cproduct s
                  (\x. (if u x = &0
                        then Cx(&1) - cexp(Cx(&2) * Cx pi * ii *
                                           Cx(real_of_int(v x)) / Cx(&N))
                        else Cx(&1)) pow (12 * N * k x)) /\
           ~(cproduct s
              (\x. (if u x = &0
                    then Cx(&1) - cexp(Cx(&2) * Cx pi * ii *
                                       Cx(real_of_int(v x)) / Cx(&N))
                    else Cx(&1)) pow (12 * N * k x)) = Cx(&0)) /\
           complex_algebraic_integer
            (Cx(&N) pow (12 * N * nsum s k) *
             inv(cproduct s
                  (\x. (if u x = &0
                        then Cx(&1) - cexp(Cx(&2) * Cx pi * ii *
                                           Cx(real_of_int(v x)) / Cx(&N))
                        else Cx(&1)) pow (12 * N * k x))))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `N = 0` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN MAP_EVERY EXISTS_TAC
     [`Cx(&1)`; `\n. if n = 0 then Cx(&1) else Cx(&0)`] THEN
    REWRITE_TAC[CPRODUCT_CLAUSES; ISUM_CLAUSES; NSUM_CLAUSES; MULT_CLAUSES;
                complex_pow; int_of_num_th; COMPLEX_MUL_LZERO;
                COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_POW_ONE;
                COMPLEX_MUL_LID; COMPLEX_DIV_1; COMPLEX_INV_1;
                INTEGRAL_QSERIES_ONE; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ;
                COMPLEX_ALGEBRAIC_INTEGER_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o MATCH_MP ih))) THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:complex`
   (X_CHOOSE_THEN `d2:num->complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`N:num`; `(u:A->int) x`; `(v:A->int) x`; `(k:A->num) x`]
    SIEGEL_POW_QEXP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:complex`
   (X_CHOOSE_THEN `d1:num->complex` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`C1 * C2:complex`;
    `\n. vsum(0..n) (\i. (d1:num->complex) i * d2(n - i))`] THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; ISUM_CLAUSES; NSUM_CLAUSES] THEN
  REWRITE_TAC[VSUM_SING_NUMSEG; SUB_REFL] THEN
  ASM_REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_MUL_LID; COMPLEX_ENTIRE] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TWISTED_QSERIES_MUL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LEFT_ADD_DISTRIB; COMPLEX_POW_ADD; COMPLEX_INV_MUL] THEN
    ONCE_REWRITE_TAC[COMPLEX_RING `(a * b) * c * d = (a * c) * b * d`] THEN
    MATCH_MP_TAC(el 3 (CONJUNCTS COMPLEX_ALGEBRAIC_INTEGER_CLAUSES)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Iterated products and sums over two finite sets as products and           *)
(* sums over the set of pairs.                                               *)
(* ------------------------------------------------------------------------- *)

let CPRODUCT_CPRODUCT_PAIRS = prove
 (`!(s:A->bool) (t:B->bool) (f:A->B->complex).
        FINITE s /\ FINITE t
        ==> cproduct s (\i. cproduct t (\j. f i j)) =
            cproduct {i,j | i IN s /\ j IN t} (\p. f (FST p) (SND p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `\i:A. (t:B->bool)`; `f:A->B->complex`]
   (MATCH_MP ITERATE_ITERATE_PRODUCT MONOIDAL_COMPLEX_MUL)) THEN
  ASM_REWRITE_TAC[GSYM cproduct; ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; FST; SND]);;

let ISUM_ISUM_PAIRS = prove
 (`!(s:A->bool) (t:B->bool) (f:A->B->int).
        FINITE s /\ FINITE t
        ==> isum s (\i. isum t (\j. f i j)) =
            isum {i,j | i IN s /\ j IN t} (\p. f (FST p) (SND p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `\i:A. (t:B->bool)`; `f:A->B->int`]
   ISUM_ISUM_PRODUCT) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; FST; SND]);;

let NSUM_NSUM_PAIRS = prove
 (`!(s:A->bool) (t:B->bool) (f:A->B->num).
        FINITE s /\ FINITE t
        ==> nsum s (\i. nsum t (\j. f i j)) =
            nsum {i,j | i IN s /\ j IN t} (\p. f (FST p) (SND p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `\i:A. (t:B->bool)`; `f:A->B->num`]
   NSUM_NSUM_PRODUCT) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; FST; SND]);;

(* ------------------------------------------------------------------------- *)
(* The products over the index pairs (r,s) with r, s < N, for index          *)
(* functions u r s and v r s and exponents 12 N (k r s).                     *)
(* ------------------------------------------------------------------------- *)

let SIEGEL_PROD_QEXP_NESTED = prove
 (`!N (u:num->num->int) (v:num->num->int) (k:num->num->num).
     ~(N = 0) /\
     (!r s. r < N /\ s < N
            ==> k r s = 0 \/
                &0 <= u r s /\ u r s < &N /\
                (u r s = &0 ==> ~(&N divides v r s)))
     ==> ?Cv d.
           Cv pow N = Cx(&1) /\
           integral_qseries (&N)
            (\z. cproduct (0..N-1)
                  (\r. cproduct (0..N-1)
                        (\s. siegel_fun N (u r s) (v r s) z pow
                             (12 * N * k r s))) /
                 (Cv * cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int
                               (isum (0..N-1)
                                 (\r. isum (0..N-1)
                                       (\s. &(k r s) *
                                            (&6 * u r s pow 2 -
                                             &6 * &N * u r s +
                                             &N pow 2))))) *
                           z / Cx(&N)))) d /\
           d 0 = cproduct (0..N-1)
                  (\r. cproduct (0..N-1)
                        (\s. (if u r s = &0
                              then Cx(&1) -
                                   cexp(Cx(&2) * Cx pi * ii *
                                        Cx(real_of_int(v r s)) / Cx(&N))
                              else Cx(&1)) pow (12 * N * k r s))) /\
           ~(d 0 = Cx(&0)) /\
           complex_algebraic_integer
            (Cx(&N) pow
             (12 * N * nsum (0..N-1) (\r. nsum (0..N-1) (\s. k r s))) *
             inv(d 0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `\p:num#num. (u:num->num->int) (FST p) (SND p)`;
    `\p:num#num. (v:num->num->int) (FST p) (SND p)`;
    `\p:num#num. (k:num->num->num) (FST p) (SND p)`;
    `{r,s | r IN 0..N-1 /\ s IN 0..N-1}`] SIEGEL_PROD_QEXP) THEN
  ASM_SIMP_TAC[FINITE_PRODUCT; FINITE_NUMSEG] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_NUMSEG; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`r:num`; `s:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`r <= N - 1`; `s <= N - 1`; `~(N = 0)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[
   GSYM(REWRITE_RULE[FINITE_NUMSEG] (ISPECL
    [`0..N-1`; `0..N-1`;
     `\r s. siegel_fun N ((u:num->num->int) r s) (v r s) z pow
            (12 * N * (k:num->num->num) r s)`] CPRODUCT_CPRODUCT_PAIRS));
   GSYM(REWRITE_RULE[FINITE_NUMSEG] (ISPECL
    [`0..N-1`; `0..N-1`;
     `\r s. (if (u:num->num->int) r s = &0
             then Cx(&1) - cexp(Cx(&2) * Cx pi * ii *
                                Cx(real_of_int(v r s)) / Cx(&N))
             else Cx(&1)) pow (12 * N * (k:num->num->num) r s)`]
    CPRODUCT_CPRODUCT_PAIRS));
   GSYM(REWRITE_RULE[FINITE_NUMSEG] (ISPECL
    [`0..N-1`; `0..N-1`;
     `\r s. &((k:num->num->num) r s) *
            (&6 * (u:num->num->int) r s pow 2 - &6 * &N * u r s +
             &N pow 2)`] ISUM_ISUM_PAIRS));
   GSYM(REWRITE_RULE[FINITE_NUMSEG] (ISPECL
    [`0..N-1`; `0..N-1`; `k:num->num->num`] NSUM_NSUM_PAIRS))] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Cv:complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:num->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := mg_siegel_qexp_saved_interface;;
type_invention_error := mg_siegel_qexp_saved_tie;;
