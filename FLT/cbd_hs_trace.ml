(* ========================================================================= *)
(* Integral operators with kernels in L2 of a product measure                *)
(* (Hilbert-Schmidt kernels): finite rank kernels are dense, the operators   *)
(* are compact, and the trace of a product of two of them is the double      *)
(* integral of the two kernels.                                              *)
(*                                                                           *)
(* The measure spaces are those of FLT/measurespace.ml, L2 of m is the       *)
(* set measure_lp m (&2) of complex functions with the pairing               *)
(* \u v. measure_integral m (\x. cnj(u x) * v x), a semi-definite inner      *)
(* product space of functions (FLT/cbd_hs_defs.ml and                        *)
(* FLT/cbd_hs_kernel.ml), and a kernel is a function of the pair,            *)
(* k:A#B->complex, in L2 of prod_measure m1 m2, with                         *)
(*                                                                           *)
(*   integral_operator m2 k u = \x. measure_integral m2 (\y. k(x,y) * u y).  *)
(*                                                                           *)
(* The main theorems:                                                        *)
(*                                                                           *)
(*   MEASURE_LP_2_PROD_FINITE_RANK_DENSE                                     *)
(*       every kernel in L2 of a product measure is a limit in L2 of finite  *)
(*       sums of products u(x) * v(y) with u in L2 of the first factor and   *)
(*       v in L2 of the second. For all measure spaces: no sigma-finiteness. *)
(*   MEASURE_LP_2_CLOSED_SUBSPACE_INDICATORS,                                *)
(*   MEASURE_LP_2_PROD_CLOSED_SUBSPACE_RECTANGLES                            *)
(*       a subset of L2 that is closed under sums, complex multiples and     *)
(*       limits in L2 and contains the indicator function of every set of    *)
(*       finite measure (on a product: of every rectangle with sides of      *)
(*       finite measure) is all of L2.                                       *)
(*   PROD_MEASURE_RECTANGLES_APPROX                                          *)
(*       a set of finite product measure differs from a finite union of      *)
(*       such rectangles by a set of arbitrarily small measure.              *)
(*   INTEGRAL_OPERATOR_COMPACT                                               *)
(*       if every row of the kernel is in L2, the operator is a compact      *)
(*       operator of the inner product space L2 (ips_compact_op).            *)
(*   INTEGRAL_OPERATOR_COMPACT_SEQUENTIALLY                                  *)
(*       for every kernel: the images of a bounded sequence of L2 have a     *)
(*       subsequence that converges in L2.                                   *)
(*   MEASURE_LP_2_PROD_ROWS_SEPARABLE                                        *)
(*       almost every row of a kernel lies in the closed span of one         *)
(*       countable set of vectors.                                           *)
(*   INTEGRAL_OPERATOR_TRACE_PRODUCT                                         *)
(*       for kernels k1 in L2 of m1 x m2 and k2 in L2 of m2 x m1 and an      *)
(*       orthonormal family b of L2 of m1 whose closed span contains the     *)
(*       conjugate of almost every row of k2, the family of the numbers      *)
(*       <e, T1 (T2 e)>, e in b, is absolutely summable (family_sums of      *)
(*       Multivariate/family_sums.ml) with sum the integral over x of the    *)
(*       integral over y of k1(x,y) * k2(y,x).                               *)
(*   INTEGRAL_OPERATOR_TRACE_PRODUCT_BASIS                                   *)
(*       the same for an orthonormal basis b of L2 of m1.                    *)
(*   INTEGRAL_OPERATOR_HILBERT_SCHMIDT_NORM                                  *)
(*       for an orthonormal basis b of L2 of m2 the squares of the norms of  *)
(*       the images T e, e in b, sum to the square of the norm of the        *)
(*       kernel.                                                             *)
(*                                                                           *)
(* An integral that does not exist is 0 in this vocabulary, and the norm     *)
(* measure_lnorm m (&2) f is 0 when f is not in L2. So approximations are    *)
(* stated together with the membership of the approximant, the compactness   *)
(* of the operator as an operator of functions needs every row in L2 (it     *)
(* is not additive at a row that is not), and all exchanges of integrals     *)
(* go through functions whose integrability is proved first.                 *)
(*                                                                           *)
(* Method. Density: a set of finite product measure is, by the construction  *)
(* of prod_measure as a Caratheodory measure, covered by countably many      *)
(* rectangles with sides of finite measure whose costs sum to little more    *)
(* than its measure; a finite part of the cover approximates it in measure,  *)
(* and the indicator of a finite union of rectangles is a finite sum of      *)
(* products (inclusion and exclusion). The indicators of the sets of finite  *)
(* measure span a dense subspace of L2 of any measure space (dyadic step     *)
(* functions below the positive and negative parts of the real and           *)
(* imaginary part, and dominated convergence). Compactness: the kernel is    *)
(* changed on a null set of rows so that all rows are in L2, and then the    *)
(* operator is Hilbert-Schmidt for an orthonormal basis of L2 (Bessel's      *)
(* inequality for the kernel, FLT/cbd_hs_kernel.ml, and the criterion        *)
(* of FLT/cbd_hs_compact.ml). Trace: <e, T1 (T2 e)> is the integral          *)
(* over y of <r y, e> * <e, c y> with the row r y = \x. cnj(k2(y,x)) and     *)
(* the column c y = \x. k1(x,y) (the adjoint identity); for almost every y   *)
(* these terms sum over b to <r y, c y> (Parseval), dominated by half the    *)
(* sum of the squares of the two norms (Bessel). Since almost every row      *)
(* lies in the closed span of a countable set dv, only the countably many    *)
(* members of b that are not orthogonal to dv contribute, with one null set  *)
(* for all the others; so the sum over b is a series, and dominated          *)
(* convergence and Fubini's theorem give its value. Absolute summability     *)
(* over all of b follows from the Cauchy-Schwarz inequality and Bessel's     *)
(* inequality for both kernels. The Hilbert-Schmidt norm is the trace of     *)
(* the product of the operator with its adjoint.                             *)
(*                                                                           *)
(* No definitions, overloads or infix. The file pins the numeral priorities  *)
(* after its needs lines and restores the interface at its end; its own      *)
(* text is read with type_invention_error on.                                *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 20 theorems of this file are kept.  *)

let cbd_hs_trace_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_hs_defs.ml";;
type_invention_error := false;;
needs "FLT/cfunhaarint.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_inner.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_compact.ml";;
type_invention_error := false;;
needs "FLT/measurelp2.ml";;
type_invention_error := false;;
needs "FLT/measurel2operator.ml";;
type_invention_error := false;;
needs "FLT/haarquotient.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_kernel.ml";;
type_invention_error := true;;

let cbd_hs_trace_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the sum of two finite sums as one sum; measurability of   *)
(* Cx o f; the pairing of a member of L2 with itself.                        *)
(* ------------------------------------------------------------------------- *)

let VSUM_NUMSEG_CONCAT = prove
 (`!(f:num->real^N) (h:num->real^N) m n.
        vsum (1..m) f + vsum (1..n) h =
        vsum (1..m + n) (\i. if i <= m then f i else h (i - m))`,
  REPEAT GEN_TAC THEN
  (* split the sum over 1..m+n at m and shift the second part *)
  MP_TAC(ISPECL [`\i. if i <= m then (f:num->real^N) i else h (i - m)`;
                 `1`; `m:num`; `n:num`] VSUM_ADD_SPLIT) THEN
  REWRITE_TAC[ARITH_RULE `1 <= m + 1`] THEN DISCH_THEN SUBST1_TAC THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN SIMP_TAC[];
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o BINOP_CONV) [ADD_SYM] THEN
    REWRITE_TAC[VSUM_OFFSET] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    SIMP_TAC[ARITH_RULE `1 <= i ==> ~(i + m <= m)`; ADD_SUB]]);;

let MEASURE_MEASURABLE_CX = prove
 (`!(m:A measure_space) (f:A->real).
        measure_measurable m (\x. Cx(f x)) <=>
        measure_measurable m (lift o f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
  (* the real part is f; the level sets of the imaginary part 0 are trivial *)
  REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN
  REWRITE_TAC[GSYM RIGHT_IMP_FORALL_THM] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; GSYM RE_DEF; GSYM IM_DEF; RE_CX;
              IM_CX] THEN
  MATCH_MP_TAC(TAUT `q ==> (p /\ q <=> p)`) THEN X_GEN_TAC `t:real` THEN
  ASM_CASES_TAC `t < &0` THEN
  ASM_REWRITE_TAC[SET_RULE `{x:A | x IN s} = s`; EMPTY_GSPEC;
                  MEASURE_SETS_CARRIER; MEASURE_SETS_EMPTY]);;

(* ------------------------------------------------------------------------- *)
(* Indicator functions of sets of finite measure (they are in L2:            *)
(* MEASURE_LP_2_INDICATOR of FLT/cbd_hs_kernel.ml): the distance of          *)
(* two of them is the square root of the measure of the symmetric            *)
(* difference.                                                               *)
(* ------------------------------------------------------------------------- *)

let MEASURE_LNORM_2_INDICATOR_SUB = prove
 (`!(m:A measure_space) (s:A->bool) (t:A->bool).
        s IN measure_finite m /\ t IN measure_finite m
        ==> measure_lnorm m (&2)
              (\x. (if x IN s then Cx(&1) else Cx(&0)) -
                   (if x IN t then Cx(&1) else Cx(&0))) pow 2 =
            measure_value m (s DIFF t) + measure_value m (t DIFF s)`,
  REPEAT STRIP_TAC THEN
  (* the difference has the norm of the indicator of the symmetric
     difference *)
  SUBGOAL_THEN
   `measure_lnorm m (&2)
      (\x:A. (if x IN s then Cx(&1) else Cx(&0)) -
             (if x IN t then Cx(&1) else Cx(&0))) =
    measure_lnorm m (&2)
      (\x:A. if x IN (s DIFF t) UNION (t DIFF s) then Cx(&1) else Cx(&0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[measure_lnorm] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; IN_UNION; IN_DIFF] THEN
    X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN s` THEN ASM_CASES_TAC `(x:A) IN t` THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_SUB_RZERO; COMPLEX_SUB_LZERO;
                    NORM_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s DIFF t:A->bool) IN measure_finite m /\ (t DIFF s) IN measure_finite m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MEASURE_FINITE_DIFF THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `(s DIFF t) UNION (t DIFF s):A->bool`;
                 `Cx(&1)`] MEASURE_LP_2_INDICATOR) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_UNION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_POW_ONE; REAL_MUL_LID] THEN
  MATCH_MP_TAC MEASURE_VALUE_DISJOINT_UNION THEN ASM_REWRITE_TAC[] THEN
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A closed subspace of L2 that contains the indicator functions of the      *)
(* sets of finite measure is all of L2: the simple functions are dense.      *)
(* lemma1: finite sums of multiples of such indicators. lemma2: a function   *)
(* Cx o p in L2 with p >= 0, as the limit of the dyadic step functions       *)
(* below p (their level sets have finite measure because p pow 2 is          *)
(* integrable), by dominated convergence. Then f is split into the positive  *)
(* and negative parts of its real and imaginary part.                        *)
(* ------------------------------------------------------------------------- *)

let MEASURE_LP_2_CLOSED_SUBSPACE_INDICATORS =
  let lemma1 = prove
   (`!(m:A measure_space) (v:(A->complex)->bool).
        (!f h. f IN v /\ h IN v ==> (\x. f x + h x) IN v) /\
        (!c f. f IN v ==> (\x. c * f x) IN v) /\
        (!s. s IN measure_finite m
             ==> (\x. if x IN s then Cx(&1) else Cx(&0)) IN v)
        ==> !n (d:real) (s:num->A->bool).
                (!k. k IN 1..n ==> s k IN measure_finite m)
                ==> (\x. Cx(sum (1..n) (\k. if x IN s k then d else &0)))
                    IN v`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add")
     (CONJUNCTS_THEN2 (LABEL_TAC "mul") (LABEL_TAC "ind"))) THEN
    (* induction on the number of terms; the empty sum is the indicator
       of the empty set *)
    INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "fin") THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_EQ; ARITH_RULE `1 <= SUC n`] THENL
     [USE_THEN "ind" (MP_TAC o SPEC `{}:A->bool`) THEN
      REWRITE_TAC[MEASURE_FINITE_EMPTY; NOT_IN_EMPTY];
      ALL_TAC] THEN
    REWRITE_TAC[CX_ADD] THEN
    SUBGOAL_THEN
     `(\x:A. Cx(sum (1..n) (\k. if x IN s k then d else &0)) +
             Cx(if x IN s (SUC n) then d else &0)) =
      (\x. Cx(sum (1..n) (\k. if x IN (s:num->A->bool) k then d else &0)) +
           Cx d * (if x IN s (SUC n) then Cx(&1) else Cx(&0)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN AP_TERM_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO];
      ALL_TAC] THEN
    USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`d:real`; `s:num->A->bool`]) THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `k:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      USE_THEN "fin" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN
      ASM_ARITH_TAC;
      USE_THEN "mul" MATCH_MP_TAC THEN USE_THEN "ind" MATCH_MP_TAC THEN
      USE_THEN "fin" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN
      ARITH_TAC]) in
  let lemma2 = prove
   (`!(m:A measure_space) (v:(A->complex)->bool) (p:A->real).
        (!f h. f IN v /\ h IN v ==> (\x. f x + h x) IN v) /\
        (!c f. f IN v ==> (\x. c * f x) IN v) /\
        (!f. f IN measure_lp m (&2) /\
             (!e. &0 < e
                  ==> ?h. h IN v /\
                          measure_lnorm m (&2) (\x. f x - h x) < e)
             ==> f IN v) /\
        (!s. s IN measure_finite m
             ==> (\x. if x IN s then Cx(&1) else Cx(&0)) IN v) /\
        v SUBSET measure_lp m (&2) /\
        (!x. &0 <= p x) /\ (\x. Cx(p x)) IN measure_lp m (&2)
        ==> (\x. Cx(p x)) IN v`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add")
     (CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "lim")
       (CONJUNCTS_THEN2 (LABEL_TAC "ind") (CONJUNCTS_THEN2 (LABEL_TAC "sub")
         (CONJUNCTS_THEN2 (LABEL_TAC "pos") (LABEL_TAC "pl2"))))))) THEN
    (* p is measurable and its level sets have finite measure *)
    SUBGOAL_THEN
     `!t. {x:A | x IN measure_carrier m /\ t <= p x} IN measure_sets m`
    (LABEL_TAC "meas") THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `p:A->real`]
        MEASURE_SETS_LE_FROM_GT) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REWRITE_TAC[GSYM MEASURE_MEASURABLE_REAL;
                  GSYM MEASURE_MEASURABLE_CX] THEN
      USE_THEN "pl2" MP_TAC THEN SIMP_TAC[MEASURE_LP_2_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_real_integrable m (\x:A. norm(Cx(p x)) pow 2)`
    (LABEL_TAC "int") THENL
     [USE_THEN "pl2" MP_TAC THEN SIMP_TAC[MEASURE_LP_2_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. &0 < c
          ==> {x:A | x IN measure_carrier m /\ c <= p x} IN measure_finite m`
    (LABEL_TAC "fin") THENL
     [X_GEN_TAC `c:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
      EXISTS_TAC
       `{x:A | x IN measure_carrier m /\
               c pow 2 / &2 < norm(Cx(p x)) pow 2}` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`m:A measure_space`; `\x:A. norm(Cx(p x)) pow 2`;
                       `c pow 2 / &2`] MEASURE_REAL_MARKOV_POS) THEN
        ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ANTS_TAC THENL
         [ASM_SIMP_TAC[REAL_HALF; REAL_POW_LT]; SIMP_TAC[]];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; COMPLEX_NORM_CX; REAL_POW2_ABS] THEN
        X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(REAL_ARITH
         `&0 < a /\ a <= y ==> a / &2 < y`) THEN
        ASM_SIMP_TAC[REAL_POW_LT] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    (* the dyadic step functions below p *)
    SUBGOAL_THEN
     `?q:num->A->real.
          (!n. (\x. Cx(q n x)) IN (v:(A->complex)->bool)) /\
          (!n x. x IN measure_carrier m ==> &0 <= q n x /\ q n x <= p x) /\
          (!x. x IN measure_carrier m
               ==> ((\n. q n x) ---> p x) sequentially)`
    (X_CHOOSE_THEN `q:num->A->real` (CONJUNCTS_THEN2 (LABEL_TAC "qv")
      (CONJUNCTS_THEN2 (LABEL_TAC "qb") (LABEL_TAC "ql")))) THENL
     [EXISTS_TAC
       `\n (x:A). sum (1..n * 2 EXP n)
                     (\k. if x IN {x | x IN measure_carrier m /\
                                       &k * inv(&2 pow n) <= p x}
                          then inv(&2 pow n) else &0)` THEN
      REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `n:num` THEN
        MP_TAC(ISPECL [`m:A measure_space`; `v:(A->complex)->bool`]
          lemma1) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL
         [`n * 2 EXP n`; `inv(&2 pow n)`;
          `\k. {x:A | x IN measure_carrier m /\
                      &k * inv(&2 pow n) <= p x}`]) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
        USE_THEN "fin" MATCH_MP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_SIMP_TAC[REAL_OF_NUM_LT; REAL_LT_INV_EQ; REAL_LT_POW2;
                     ARITH_RULE `1 <= k ==> 0 < k`];
        MAP_EVERY X_GEN_TAC [`n:num`; `x:A`] THEN DISCH_TAC THEN
        USE_THEN "pos" (ASSUME_TAC o SPEC `x:A`) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[DYADIC_SUM_FLOOR; DYADIC_FLOOR_BOUNDS];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        USE_THEN "pos" (ASSUME_TAC o SPEC `x:A`) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[DYADIC_SUM_FLOOR; DYADIC_FLOOR_LIMIT]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. (\x:A. Cx(p x) - Cx(q (n:num) x)) IN measure_lp m (&2)`
    (LABEL_TAC "dl2") THENL
     [X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Cx(p x)`;
                     `\x:A. Cx(q (n:num) x)`] MEASURE_LP_2_SUB) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* dominated convergence: the distance of p to the steps tends to 0 *)
    USE_THEN "lim" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `\n (x:A). norm(Cx(p x) - Cx(q (n:num) x)) pow 2`;
      `\x:A. &0`; `\x:A. norm(Cx(p x)) pow 2`]
      MEASURE_REAL_DOMINATED_CONVERGENCE) THEN
    REWRITE_TAC[MEASURE_REAL_INTEGRAL_ZERO] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `n:num` THEN USE_THEN "dl2" (MP_TAC o SPEC `n:num`) THEN
        SIMP_TAC[MEASURE_LP_2_POW];
        X_GEN_TAC `n:num` THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX; REAL_ABS_POW;
                    REAL_ABS_ABS] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN
        USE_THEN "qb" (MP_TAC o SPECL [`n:num`; `x:A`]) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REAL_ARITH_TAC];
        MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN
        DISCH_TAC THEN
        REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX; REAL_POW2_ABS] THEN
        SUBGOAL_THEN `&0 = ((p:A->real) x - p x) pow 2` SUBST1_TAC THENL
         [REWRITE_TAC[REAL_SUB_REFL] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
          ALL_TAC] THEN
        MATCH_MP_TAC REALLIM_POW THEN MATCH_MP_TAC REALLIM_SUB THEN
        REWRITE_TAC[REALLIM_CONST] THEN USE_THEN "ql" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
    DISCH_THEN(MP_TAC o SPEC `(e:real) pow 2`) THEN
    ASM_SIMP_TAC[REAL_POW_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `n0:num` (MP_TAC o SPEC `n0:num`)) THEN
    REWRITE_TAC[LE_REFL; REAL_SUB_RZERO] THEN DISCH_TAC THEN
    EXISTS_TAC `\x:A. Cx(q (n0:num) x)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `2` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    USE_THEN "dl2"
     (MP_TAC o MATCH_MP MEASURE_LNORM_2_SQRT o SPEC `n0:num`) THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[SQRT_POW_2] THEN
    ASM_REAL_ARITH_TAC) in
  prove
   (`!(m:A measure_space) (v:(A->complex)->bool).
        v SUBSET measure_lp m (&2) /\
        (!f h. f IN v /\ h IN v ==> (\x. f x + h x) IN v) /\
        (!c f. f IN v ==> (\x. c * f x) IN v) /\
        (!f. f IN measure_lp m (&2) /\
             (!e. &0 < e
                  ==> ?h. h IN v /\
                          measure_lnorm m (&2) (\x. f x - h x) < e)
             ==> f IN v) /\
        (!s. s IN measure_finite m
             ==> (\x. if x IN s then Cx(&1) else Cx(&0)) IN v)
        ==> v = measure_lp m (&2)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub")
     (CONJUNCTS_THEN2 (LABEL_TAC "add") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
       (CONJUNCTS_THEN2 (LABEL_TAC "lim") (LABEL_TAC "ind"))))) THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:A->complex` THEN DISCH_TAC THEN
    (* the positive part of a real function dominated by f is in v *)
    SUBGOAL_THEN
     `!r:A->real.
          measure_measurable m (lift o r) /\
          (!x. abs(r x) <= norm((f:A->complex) x))
          ==> (\x. Cx(max (r x) (&0))) IN (v:(A->complex)->bool)`
    (LABEL_TAC "part") THENL
     [X_GEN_TAC `r:A->real` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `v:(A->complex)->bool`;
                     `\x:A. max ((r:A->real) x) (&0)`] lemma2) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `measure_measurable m (\x:A. Cx(max ((r:A->real) x) (&0)))`
      ASSUME_TAC THENL
       [REWRITE_TAC[MEASURE_MEASURABLE_CX] THEN
        MP_TAC(ISPECL [`m:A measure_space`; `r:A->real`; `\x:A. &0`]
          MEASURE_MEASURABLE_REAL_MAX) THEN
        ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL_CONST];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[MEASURE_LP_2_POW] THEN
      MP_TAC(ISPECL
       [`m:A measure_space`;
        `\x:A. norm(Cx(max ((r:A->real) x) (&0))) pow 2`;
        `\x:A. norm((f:A->complex) x) pow 2`]
        MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_NORM_POW_2 THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `(f:A->complex) IN measure_lp m (&2)` THEN
        SIMP_TAC[MEASURE_LP_2_POW];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        REWRITE_TAC[REAL_LE_POW_2; COMPLEX_NORM_CX] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    (* the real and imaginary parts of f are measurable *)
    SUBGOAL_THEN
     `measure_measurable m (lift o (\x:A. Re((f:A->complex) x))) /\
      measure_measurable m (lift o (\x:A. Im((f:A->complex) x)))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
      UNDISCH_TAC `(f:A->complex) IN measure_lp m (&2)` THEN
      REWRITE_TAC[MEASURE_LP_2_POW; MEASURE_MEASURABLE_COMPONENTWISE] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[GSYM RIGHT_IMP_FORALL_THM] THEN
      REWRITE_TAC[DIMINDEX_2; FORALL_2; GSYM RE_DEF; GSYM IM_DEF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_measurable m (lift o (\x:A. --Re((f:A->complex) x))) /\
      measure_measurable m (lift o (\x:A. --Im((f:A->complex) x)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MEASURE_MEASURABLE_REAL_NEG THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* f is a combination of its four parts *)
    REMOVE_THEN "part" (fun th ->
      MP_TAC(SPEC `\x:A. Re((f:A->complex) x)` th) THEN
      MP_TAC(SPEC `\x:A. --Re((f:A->complex) x)` th) THEN
      MP_TAC(SPEC `\x:A. Im((f:A->complex) x)` th) THEN
      MP_TAC(SPEC `\x:A. --Im((f:A->complex) x)` th)) THEN
    ASM_REWRITE_TAC[REAL_ABS_NEG; COMPLEX_NORM_GE_RE_IM] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:A->complex) =
      (\x. (Cx(max (Re(f x)) (&0)) + --Cx(&1) * Cx(max (--Re(f x)) (&0))) +
           (ii * Cx(max (Im(f x)) (&0)) +
            --ii * Cx(max (--Im(f x)) (&0))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
      GEN_REWRITE_TAC LAND_CONV [COMPLEX_EXPAND] THEN
      SUBGOAL_THEN
       `Cx(Re((f:A->complex) x)) =
        Cx(max (Re(f x)) (&0)) - Cx(max (--Re(f x)) (&0)) /\
        Cx(Im(f x)) = Cx(max (Im(f x)) (&0)) - Cx(max (--Im(f x)) (&0))`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[GSYM CX_SUB; CX_INJ] THEN REAL_ARITH_TAC;
        CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THEN
    USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THEN
    TRY(USE_THEN "mul" MATCH_MP_TAC) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sets of finite product measure. The value of prod_measure is the infimum  *)
(* of the sums of the costs of the countable covers by rectangles with       *)
(* sides of finite measure (PROD_MEASURE_VALUE, PROD_COVERING_SUMS of        *)
(* FLT/measureproduct.ml), so there is a cover that costs little more        *)
(* than the measure; the union u of the cover exceeds the set by little,     *)
(* and the union of the first n0 + 1 rectangles misses little of u (the      *)
(* tail of a convergent series). No sigma-finiteness is needed.              *)
(* ------------------------------------------------------------------------- *)

let PROD_MEASURE_COVERING_APPROX = prove
 (`!(m1:A measure_space) (m2:B measure_space) (w:A#B->bool) e.
        w IN measure_finite (prod_measure m1 m2) /\ &0 < e
        ==> ?(a:num->A->bool) (b:num->B->bool) r.
               (!n. a n IN measure_finite m1 /\ b n IN measure_finite m2) /\
               w SUBSET UNIONS {a n CROSS b n | n IN (:num)} /\
               ((\n. measure_value m1 (a n) * measure_value m2 (b n))
                real_sums r) (from 0) /\
               r < measure_value (prod_measure m1 m2) w + e`,
  REPEAT STRIP_TAC THEN
  (* the measure of w is the infimum of the set cs of the costs of covers *)
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `w:A#B->bool`]
    PROD_MEASURE_VALUE) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `w:A#B->bool`]
    PROD_MEASURE_FINITE) THEN
  ASM_REWRITE_TAC[PROD_COVERING_SUMS] THEN
  ABBREV_TAC
   `cs = {r | ?(a:num->A->bool) (b:num->B->bool).
                  (!n. a n IN measure_finite m1 /\
                       b n IN measure_finite m2) /\
                  (w:A#B->bool) SUBSET UNIONS {a n CROSS b n | n IN (:num)} /\
                  ((\n. measure_value m1 (a n) * measure_value m2 (b n))
                   real_sums r) (from 0)}` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  (* cs is not empty and bounded below by 0: some member is below inf + e *)
  SUBGOAL_THEN `?r. r IN (cs:real->bool) /\ r < inf cs + e`
  (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPEC `cs:real->bool` INF) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `&0` THEN EXPAND_TAC "cs" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `r:real` THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_SERIES_POS THEN
      MAP_EVERY EXISTS_TAC
       [`\n. measure_value m1 ((a:num->A->bool) n) *
             measure_value m2 ((b:num->B->bool) n)`; `from 0`] THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[MEASURE_VALUE_POS];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `inf cs + e` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[REAL_ARITH `i + e <= i <=> ~(&0 < e)`] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; REAL_NOT_LE] THEN MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(r:real) IN cs` THEN EXPAND_TAC "cs" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:num->A->bool`; `b:num->B->bool`; `r:real`] THEN
  ASM_REWRITE_TAC[]);;

let PROD_MEASURE_RECTANGLES_APPROX = prove
 (`!(m1:A measure_space) (m2:B measure_space) (w:A#B->bool) e.
        w IN measure_finite (prod_measure m1 m2) /\ &0 < e
        ==> ?n (a:num->A->bool) (b:num->B->bool).
               (!i. i < n
                    ==> a i IN measure_finite m1 /\
                        b i IN measure_finite m2) /\
               measure_value (prod_measure m1 m2)
                 (w DIFF UNIONS {a i CROSS b i | i < n}) +
               measure_value (prod_measure m1 m2)
                 (UNIONS {a i CROSS b i | i < n} DIFF w) < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `w:A#B->bool`;
                 `e / &2`] PROD_MEASURE_COVERING_APPROX) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool` (X_CHOOSE_THEN `b:num->B->bool`
   (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `pm = prod_measure (m1:A measure_space) (m2:B measure_space)` THEN
  ABBREV_TAC
   `c = \n. measure_value m1 ((a:num->A->bool) n) *
            measure_value m2 ((b:num->B->bool) n)` THEN
  (* the rectangles of the cover, their union and its tails *)
  SUBGOAL_THEN
   `!n. ((a:num->A->bool) n CROSS (b:num->B->bool) n) IN measure_finite pm /\
        measure_value pm (a n CROSS b n) = c n`
  (LABEL_TAC "rect") THENL
   [GEN_TAC THEN MAP_EVERY EXPAND_TAC ["pm"; "c"] THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC PROD_MEASURE_RECTANGLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = UNIONS {(a:num->A->bool) n CROSS (b:num->B->bool) n |
                n IN (:num)}` THEN
  SUBGOAL_THEN
   `(u:A#B->bool) IN measure_finite pm /\ measure_value pm u <= r`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    MP_TAC(ISPECL
     [`pm:(A#B)measure_space`;
      `\n. (a:num->A->bool) n CROSS (b:num->B->bool) n`; `r:real`]
      MEASURE_VALUE_COUNTABLE_SUBADDITIVE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n0. r - sum (0..n0) c < e / &2` (X_CHOOSE_TAC `n0:num`) THENL
   [UNDISCH_TAC `((c:num->real) real_sums r) (from 0)` THEN
    REWRITE_TAC[real_sums; FROM_INTER_NUMSEG; REALLIM_SEQUENTIALLY] THEN
    DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_THEN `n0:num` (MP_TAC o SPEC `n0:num`)) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN EXISTS_TAC `n0:num` THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `tl = UNIONS {(a:num->A->bool) (n + SUC n0) CROSS
                 (b:num->B->bool) (n + SUC n0) | n IN (:num)}` THEN
  SUBGOAL_THEN
   `(tl:A#B->bool) IN measure_finite pm /\
    measure_value pm tl <= r - sum (0..n0) c`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tl" THEN
    MP_TAC(ISPECL
     [`pm:(A#B)measure_space`;
      `\n. (a:num->A->bool) (n + SUC n0) CROSS (b:num->B->bool) (n + SUC n0)`;
      `r - sum (0..n0) c`]
      MEASURE_VALUE_COUNTABLE_SUBADDITIVE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_SUMS_REINDEX; ADD_CLAUSES] THEN
    MP_TAC(ISPECL [`c:num->real`; `r:real`; `0`; `SUC n0`]
      REAL_SUMS_OFFSET) THEN
    ASM_REWRITE_TAC[LT_0; SUC_SUB1];
    ALL_TAC] THEN
  (* the first N + 1 rectangles *)
  MAP_EVERY EXISTS_TAC [`SUC n0`; `a:num->A->bool`; `b:num->B->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `uf = UNIONS {(a:num->A->bool) i CROSS (b:num->B->bool) i |
                 i < SUC n0}` THEN
  SUBGOAL_THEN `(uf:A#B->bool) IN measure_finite pm` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["uf"; "pm"] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `SUC n0`;
                   `a:num->A->bool`; `b:num->B->bool`] TP_FINITE_UNIONS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:A#B->bool) IN measure_sets pm /\
    (uf:A#B->bool) SUBSET u /\ u SUBSET uf UNION tl`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
    MAP_EVERY EXPAND_TAC ["u"; "uf"; "tl"] THEN
    REWRITE_TAC[SUBSET; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `z:A#B` THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    ASM_CASES_TAC `n < SUC n0` THENL
     [DISJ1_TAC THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `n - SUC n0` THEN
      ASM_SIMP_TAC[ARITH_RULE `~(n < SUC n0) ==> n - SUC n0 + SUC n0 = n`]];
    ALL_TAC] THEN
  (* the two differences are inside the tail and inside u DIFF w *)
  SUBGOAL_THEN
   `measure_value pm (w DIFF uf:A#B->bool) <= measure_value pm tl /\
    measure_value pm (uf DIFF w) <= measure_value pm (u DIFF w) /\
    measure_value pm (u DIFF w) = measure_value pm u - measure_value pm w`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_VALUE_MONO THEN
      ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_FINITE_IMP_SETS] THEN
      MAP_EVERY UNDISCH_TAC
       [`(w:A#B->bool) SUBSET u`; `(u:A#B->bool) SUBSET uf UNION tl`] THEN
      SET_TAC[];
      MATCH_MP_TAC MEASURE_VALUE_MONO THEN
      ASM_SIMP_TAC[MEASURE_SETS_DIFF; MEASURE_FINITE_IMP_SETS;
                   MEASURE_FINITE_DIFF] THEN
      UNDISCH_TAC `(uf:A#B->bool) SUBSET u` THEN SET_TAC[];
      MATCH_MP_TAC MEASURE_VALUE_DIFF_SUBSET THEN ASM_REWRITE_TAC[]];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* On a product, the indicators of the rectangles with sides of finite       *)
(* measure suffice: the indicator of a finite union of them is obtained by   *)
(* induction from 1_(r UNION u) = 1_r + 1_u - 1_(r INTER u), where r INTER u *)
(* is again a union of as many rectangles as u.                              *)
(* ------------------------------------------------------------------------- *)

let MEASURE_LP_2_PROD_CLOSED_SUBSPACE_RECTANGLES = prove
 (`!(m1:A measure_space) (m2:B measure_space) (v:(A#B->complex)->bool).
        v SUBSET measure_lp (prod_measure m1 m2) (&2) /\
        (!f h. f IN v /\ h IN v ==> (\p. f p + h p) IN v) /\
        (!c f. f IN v ==> (\p. c * f p) IN v) /\
        (!f. f IN measure_lp (prod_measure m1 m2) (&2) /\
             (!e. &0 < e
                  ==> ?h. h IN v /\
                          measure_lnorm (prod_measure m1 m2) (&2)
                            (\p. f p - h p) < e)
             ==> f IN v) /\
        (!s t. s IN measure_finite m1 /\ t IN measure_finite m2
               ==> (\p. if p IN s CROSS t then Cx(&1) else Cx(&0)) IN v)
        ==> v = measure_lp (prod_measure m1 m2) (&2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 (LABEL_TAC "add") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
     (CONJUNCTS_THEN2 (LABEL_TAC "lim") (LABEL_TAC "rect"))))) THEN
  (* indicators of finite unions of rectangles, by inclusion-exclusion *)
  SUBGOAL_THEN
   `!n (a:num->A->bool) (b:num->B->bool).
        (!i. i < n
             ==> a i IN measure_finite m1 /\ b i IN measure_finite m2)
        ==> (\p. if p IN UNIONS {a i CROSS b i | i < n}
                 then Cx(&1) else Cx(&0)) IN (v:(A#B->complex)->bool)`
  (LABEL_TAC "fu") THENL
   [INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "fin") THENL
     [SUBGOAL_THEN
       `UNIONS {(a:num->A->bool) i CROSS (b:num->B->bool) i | i < 0} = {}`
      SUBST1_TAC THENL
       [REWRITE_TAC[UNIONS_GSPEC; LT; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY];
        ALL_TAC] THEN
      USE_THEN "rect" (MP_TAC o SPECL [`{}:A->bool`; `{}:B->bool`]) THEN
      REWRITE_TAC[MEASURE_FINITE_EMPTY; CROSS_EMPTY; NOT_IN_EMPTY];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\p:A#B. if p IN UNIONS {(a:num->A->bool) i CROSS
                               (b:num->B->bool) i | i < SUC n}
               then Cx(&1) else Cx(&0)) =
      (\p. ((if p IN a n CROSS b n then Cx(&1) else Cx(&0)) +
            (if p IN UNIONS {a i CROSS b i | i < n}
             then Cx(&1) else Cx(&0))) +
           --Cx(&1) *
           (if p IN UNIONS {(a i INTER a n) CROSS (b i INTER b n) | i | i < n}
            then Cx(&1) else Cx(&0)))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `!p:A#B.
          (p IN UNIONS {(a:num->A->bool) i CROSS (b:num->B->bool) i |
                        i < SUC n} <=>
           p IN a n CROSS b n \/ p IN UNIONS {a i CROSS b i | i < n}) /\
          (p IN UNIONS {(a i INTER a n) CROSS (b i INTER b n) | i | i < n} <=>
           p IN a n CROSS b n /\ p IN UNIONS {a i CROSS b i | i < n})`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[FORALL_PAIR_THM; UNIONS_GSPEC; IN_ELIM_THM; IN_CROSS;
                    IN_INTER; LT] THEN
        REWRITE_TAC[RIGHT_OR_DISTRIB; EXISTS_OR_THM; UNWIND_THM2] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `p:A#B` THEN
      ASM_CASES_TAC
       `(p:A#B) IN (a:num->A->bool) n CROSS (b:num->B->bool) n` THEN
      ASM_CASES_TAC
       `(p:A#B) IN UNIONS {(a:num->A->bool) i CROSS (b:num->B->bool) i |
                           i < n}` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "rect" MATCH_MP_TAC THEN USE_THEN "fin" MATCH_MP_TAC THEN
        ARITH_TAC;
        FIRST_ASSUM(MP_TAC o SPECL [`a:num->A->bool`; `b:num->B->bool`]) THEN
        DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "fin" MATCH_MP_TAC THEN ASM_ARITH_TAC];
      USE_THEN "mul" MATCH_MP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL
       [`\i. (a:num->A->bool) i INTER a (n:num)`;
        `\i. (b:num->B->bool) i INTER b (n:num)`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "fin" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ARITH_RULE `n < SUC n`))) THEN
      USE_THEN "fin" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      ASM_SIMP_TAC[MEASURE_FINITE_INTER; MEASURE_FINITE_IMP_SETS]];
    ALL_TAC] THEN
  (* the criterion for a single measure space, for the product *)
  MATCH_MP_TAC MEASURE_LP_2_CLOSED_SUBSPACE_INDICATORS THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:A#B->bool` THEN DISCH_TAC THEN
  USE_THEN "lim" MATCH_MP_TAC THEN ASM_SIMP_TAC[MEASURE_LP_2_INDICATOR] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `w:A#B->bool`;
                 `(e:real) pow 2`] PROD_MEASURE_RECTANGLES_APPROX) THEN
  ASM_SIMP_TAC[REAL_POW_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `a:num->A->bool`
   (X_CHOOSE_THEN `b:num->B->bool` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC
   `\p:A#B. if p IN UNIONS {(a:num->A->bool) i CROSS
                            (b:num->B->bool) i | i < n}
            then Cx(&1) else Cx(&0)` THEN
  CONJ_TAC THENL
   [USE_THEN "fu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `2` THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MP_TAC(ISPECL
   [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
    `w:A#B->bool`;
    `UNIONS {(a:num->A->bool) i CROSS (b:num->B->bool) i | i < n}`]
    MEASURE_LNORM_2_INDICATOR_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`; `n:num`;
                   `a:num->A->bool`; `b:num->B->bool`] TP_FINITE_UNIONS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finite rank kernels are dense in L2 of a product measure: the kernels     *)
(* that are limits of finite rank kernels form a closed subspace (sums by    *)
(* concatenation of the two finite sums) that contains the indicators of     *)
(* the rectangles, which have rank one. The finite rank kernel is asserted   *)
(* to be in L2 of the product, so that the norm of the difference is the     *)
(* distance in L2.                                                           *)
(* ------------------------------------------------------------------------- *)

let MEASURE_LP_2_PROD_FINITE_RANK_DENSE = prove
 (`!(m1:A measure_space) (m2:B measure_space) (k:A#B->complex) e.
        k IN measure_lp (prod_measure m1 m2) (&2) /\ &0 < e
        ==> ?n (u:num->A->complex) (v:num->B->complex).
               (!i. i IN 1..n
                    ==> u i IN measure_lp m1 (&2) /\
                        v i IN measure_lp m2 (&2)) /\
               (\p. vsum (1..n) (\i. u i (FST p) * v i (SND p))) IN
               measure_lp (prod_measure m1 m2) (&2) /\
               measure_lnorm (prod_measure m1 m2) (&2)
                 (\p. k p - vsum (1..n) (\i. u i (FST p) * v i (SND p))) < e`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `pm = prod_measure (m1:A measure_space) (m2:B measure_space)` THEN
  (* the set of the kernels that can be approximated is all of L2 *)
  SUBGOAL_THEN
   `{f:A#B->complex |
       f IN measure_lp pm (&2) /\
       !e. &0 < e
           ==> ?n (u:num->A->complex) (v:num->B->complex).
                  (!i. i IN 1..n
                       ==> u i IN measure_lp m1 (&2) /\
                           v i IN measure_lp m2 (&2)) /\
                  (\p. vsum (1..n) (\i. u i (FST p) * v i (SND p))) IN
                  measure_lp pm (&2) /\
                  measure_lnorm pm (&2)
                    (\p. f p - vsum (1..n) (\i. u i (FST p) * v i (SND p)))
                  < e} =
    measure_lp pm (&2)`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `k:A#B->complex` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
    ASM_REWRITE_TAC[]] THEN
  EXPAND_TAC "pm" THEN
  MATCH_MP_TAC MEASURE_LP_2_PROD_CLOSED_SUBSPACE_RECTANGLES THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [(* a subset of L2 *)
    SIMP_TAC[];
    (* sums: concatenate the two finite sums *)
    MAP_EVERY X_GEN_TAC [`f:A#B->complex`; `h:A#B->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fa"))
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ga"))) THEN
    ASM_SIMP_TAC[MEASURE_LP_2_ADD] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    REMOVE_THEN "fa" (MP_TAC o SPEC `e / &2`) THEN
    REMOVE_THEN "ga" (MP_TAC o SPEC `e / &2`) THEN
    ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_THEN `n2:num` (X_CHOOSE_THEN `u2:num->A->complex`
     (X_CHOOSE_THEN `v2:num->B->complex` (CONJUNCTS_THEN2 (LABEL_TAC "m2")
       (CONJUNCTS_THEN2 (LABEL_TAC "l2") (LABEL_TAC "d2")))))) THEN
    DISCH_THEN(X_CHOOSE_THEN `n1:num` (X_CHOOSE_THEN `u1:num->A->complex`
     (X_CHOOSE_THEN `v1:num->B->complex` (CONJUNCTS_THEN2 (LABEL_TAC "m1")
       (CONJUNCTS_THEN2 (LABEL_TAC "l1") (LABEL_TAC "d1")))))) THEN
    MAP_EVERY EXISTS_TAC
     [`(n1:num) + n2`;
      `\i. if i <= n1 then (u1:num->A->complex) i else u2 (i - n1)`;
      `\i. if i <= n1 then (v1:num->B->complex) i else v2 (i - n1)`] THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!p:A#B.
        vsum (1..n1 + n2)
          (\i. (if i <= n1 then (u1:num->A->complex) i else u2 (i - n1))
                 (FST p) *
               (if i <= n1 then (v1:num->B->complex) i else v2 (i - n1))
                 (SND p)) =
        vsum (1..n1) (\i. u1 i (FST p) * v1 i (SND p)) +
        vsum (1..n2) (\i. u2 i (FST p) * v2 i (SND p))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[VSUM_NUMSEG_CONCAT] THEN
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      ASM_CASES_TAC `i <= (n1:num)` THEN ASM_REWRITE_TAC[] THENL
       [USE_THEN "m1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_NUMSEG];
        USE_THEN "m2" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN
        ASM_ARITH_TAC];
      MATCH_MP_TAC MEASURE_LP_2_ADD THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `(\p:A#B. (f p + h p) -
                 (vsum (1..n1)
                    (\i. (u1:num->A->complex) i (FST p) *
                         (v1:num->B->complex) i (SND p)) +
                  vsum (1..n2)
                    (\i. (u2:num->A->complex) i (FST p) *
                         (v2:num->B->complex) i (SND p)))) =
        (\p. (f p - vsum (1..n1) (\i. u1 i (FST p) * v1 i (SND p))) +
             (h p - vsum (1..n2) (\i. u2 i (FST p) * v2 i (SND p))))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH
       `!a b. x <= a + b /\ a < e / &2 /\ b < e / &2 ==> x < e`) THEN
      MAP_EVERY EXISTS_TAC
       [`measure_lnorm pm (&2)
          (\p:A#B. (f:A#B->complex) p -
                   vsum (1..n1)
                     (\i. (u1:num->A->complex) i (FST p) *
                          (v1:num->B->complex) i (SND p)))`;
        `measure_lnorm pm (&2)
          (\p:A#B. (h:A#B->complex) p -
                   vsum (1..n2)
                     (\i. (u2:num->A->complex) i (FST p) *
                          (v2:num->B->complex) i (SND p)))`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_LNORM_2_TRIANGLE THEN
      CONJ_TAC THEN MATCH_MP_TAC MEASURE_LP_2_SUB THEN
      ASM_REWRITE_TAC[ETA_AX]];
    (* scalar multiples *)
    MAP_EVERY X_GEN_TAC [`c:complex`; `f:A#B->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fa")) THEN
    ASM_SIMP_TAC[MEASURE_LP_2_COMPLEX_LMUL] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < norm(c:complex) + &1` ASSUME_TAC THENL
     [MP_TAC(ISPEC `c:complex` NORM_POS_LE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "fa" (MP_TAC o SPEC `e / (norm(c:complex) + &1)`) THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `u:num->A->complex`
     (X_CHOOSE_THEN `v:num->B->complex` (CONJUNCTS_THEN2 (LABEL_TAC "m1")
       (CONJUNCTS_THEN2 (LABEL_TAC "l1") (LABEL_TAC "d1")))))) THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `\i (x:A). (c:complex) * (u:num->A->complex) i x`;
      `v:num->B->complex`] THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    REWRITE_TAC[GSYM COMPLEX_SUB_LDISTRIB] THEN
    SUBGOAL_THEN
     `(\p:A#B. (f:A#B->complex) p -
               vsum (1..n)
                 (\i. (u:num->A->complex) i (FST p) *
                      (v:num->B->complex) i (SND p))) IN measure_lp pm (&2)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_LP_2_SUB THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "m1" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`m1:A measure_space`; `(u:num->A->complex) i`;
                     `c:complex`] MEASURE_LP_2_COMPLEX_LMUL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      USE_THEN "l1" (MP_TAC o SPEC `c:complex` o
        MATCH_MP MEASURE_LP_2_COMPLEX_LMUL) THEN
      SIMP_TAC[];
      FIRST_ASSUM(MP_TAC o SPEC `c:complex` o
        MATCH_MP MEASURE_LP_2_COMPLEX_LMUL) THEN
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_LNORM_2_POS_LE) THEN
      REMOVE_THEN "d1" MP_TAC THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
      REAL_ARITH_TAC];
    (* limits *)
    X_GEN_TAC `f:A#B->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fa")) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    REMOVE_THEN "fa" (MP_TAC o SPEC `e / &2`) THEN
    ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:A#B->complex`
     (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `e / &2`)) ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[REAL_HALF] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:num->A->complex` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:num->B->complex` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `!a b. x <= a + b /\ a < e / &2 /\ b < e / &2 ==> x < e`) THEN
    MAP_EVERY EXISTS_TAC
     [`measure_lnorm pm (&2) (\p:A#B. (f:A#B->complex) p - h p)`;
      `measure_lnorm pm (&2)
         (\p:A#B. (h:A#B->complex) p -
                  vsum (1..n)
                    (\i. (u:num->A->complex) i (FST p) *
                         (v:num->B->complex) i (SND p)))`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`pm:(A#B)measure_space`; `f:A#B->complex`; `h:A#B->complex`;
      `\p:A#B. vsum (1..n)
                 (\i. (u:num->A->complex) i (FST p) *
                      (v:num->B->complex) i (SND p))`]
      MEASURE_LNORM_2_SUB_TRIANGLE) THEN
    ASM_REWRITE_TAC[];
    (* rectangles: rank one *)
    MAP_EVERY X_GEN_TAC [`s:A->bool`; `t:B->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(\p:A#B. if p IN s CROSS t then Cx(&1) else Cx(&0)) IN
      measure_lp pm (&2)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`pm:(A#B)measure_space`;
                     `(s:A->bool) CROSS (t:B->bool)`; `Cx(&1)`]
        MEASURE_LP_2_INDICATOR) THEN
      ANTS_TAC THENL
       [EXPAND_TAC "pm" THEN ASM_SIMP_TAC[PROD_MEASURE_RECTANGLE];
        SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`1`; `\(i:num) (x:A). if x IN s then Cx(&1) else Cx(&0)`;
      `\(i:num) (y:B). if y IN t then Cx(&1) else Cx(&0)`] THEN
    REWRITE_TAC[VSUM_SING_NUMSEG] THEN
    SUBGOAL_THEN
     `!p:A#B. (if FST p IN s then Cx(&1) else Cx(&0)) *
              (if SND p IN t then Cx(&1) else Cx(&0)) =
              (if p IN s CROSS t then Cx(&1) else Cx(&0))`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `y:B`] THEN
      ASM_CASES_TAC `(x:A) IN s` THEN ASM_CASES_TAC `(y:B) IN t` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[MEASURE_LP_2_INDICATOR];
      REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_LP_2_ZERO] THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Compactness. A kernel in L2 of a product of sigma-finite measures can be  *)
(* changed on a null set of rows so that every row is in L2. For kernels     *)
(* with all rows in L2 the operator is linear as a map of functions, and it  *)
(* is compact by the Hilbert-Schmidt criterion for an orthonormal basis of   *)
(* L2. For an arbitrary kernel this gives convergent subsequences of the     *)
(* images of bounded sequences.                                              *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_OPERATOR_COMPACT = prove
 (`!(m:A measure_space) (k:A#A->complex).
        sigma_finite_measure m /\ k IN measure_lp (prod_measure m m) (&2) /\
        (!x. (\y. k(x,y)) IN measure_lp m (&2))
        ==> ips_compact_op (measure_lp m (&2))
              (\u v. measure_integral m (\x. cnj(u x) * v x))
              (integral_operator m k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`measure_lp (m:A measure_space) (&2):(A->complex)->bool`;
    `\(u:A->complex) (v:A->complex).
        measure_integral (m:A measure_space) (\x. cnj(u x) * v x)`;
    `{}:(A->complex)->bool`]
    IPS_ORTHONORMAL_BASIS_EXISTS) THEN
  REWRITE_TAC[MEASURE_LP_2_IPS_SEMI_SPACE; MEASURE_LP_2_IPS_COMPLETE;
              EMPTY_SUBSET; ips_orthonormal; NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(A->complex)->bool` ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ips_orthonormal_basis]) THEN
  MATCH_MP_TAC IPS_COMPACT_OP_HILBERT_SCHMIDT THEN
  MAP_EVERY EXISTS_TAC
   [`b:(A->complex)->bool`;
    `measure_lnorm (prod_measure (m:A measure_space) m) (&2)
                   (k:A#A->complex)`] THEN
  ASM_REWRITE_TAC[MEASURE_LP_2_IPS_SEMI_SPACE; MEASURE_LP_2_IPS_COMPLETE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_OPERATOR_IPS_LINEAR THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `u:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`;
                   `k:A#A->complex`; `u:A->complex`]
      INTEGRAL_OPERATOR_LP_2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MEASURE_LP_2_IPS_NORM];
    MATCH_MP_TAC FAMILY_SUMMABLE_EQ THEN
    EXISTS_TAC
     `\e:A->complex.
         lift(measure_lnorm (m:A measure_space) (&2)
                (integral_operator m (k:A#A->complex) e) pow 2)` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC MEASURE_LP_2_IPS_NORM THEN
      MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`;
                     `k:A#A->complex`; `e:A->complex`]
        INTEGRAL_OPERATOR_LP_2) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; SIMP_TAC[]];
      MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`;
                     `k:A#A->complex`; `b:(A->complex)->bool`]
        INTEGRAL_OPERATOR_BESSEL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas on semi-definite inner product spaces of functions: a vector       *)
(* orthogonal to a set is orthogonal to the closure of its span; a bound     *)
(* for the terms of the polarized Parseval sum over a finite orthonormal     *)
(* set, from Bessel's inequality and 2 * a * b <= a pow 2 + b pow 2.         *)
(* ------------------------------------------------------------------------- *)

let IPS_SEMI_INNER_SPAN_EQ_0 = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool) e.
        ips_semi_space s ip /\ v SUBSET s /\ e IN s /\
        (!d. d IN v ==> ip e d = Cx(&0))
        ==> !w. w IN ips_span v ==> ip e w = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_semi_space] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "zero") (CONJUNCTS_THEN2 (LABEL_TAC "add")
     (CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "sym")
       (CONJUNCTS_THEN2 (LABEL_TAC "radd")
         (CONJUNCTS_THEN2 (LABEL_TAC "rmul") (LABEL_TAC "pos")))))))
   (CONJUNCTS_THEN2 (LABEL_TAC "vs")
     (CONJUNCTS_THEN2 (LABEL_TAC "es") (LABEL_TAC "orth")))) THEN
  (* finite combinations, by induction on their length *)
  SUBGOAL_THEN
   `!p (c:num->complex) (z:num->A->complex).
        (!i. i IN 1..p ==> z i IN v)
        ==> (\x. vsum (1..p) (\i. c i * z i x)) IN s /\
            ip (e:A->complex) (\x. vsum (1..p) (\i. c i * z i x)) = Cx(&0)`
  (LABEL_TAC "ind") THENL
   [INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "gv") THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_EQ; ARITH_RULE `1 <= SUC p`;
                COMPLEX_VEC_0] THENL
     [USE_THEN "rmul" (MP_TAC o SPECL
       [`Cx(&0)`; `e:A->complex`; `e:A->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
      DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:num->complex`; `z:num->A->complex`]) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      USE_THEN "gv" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN
      ASM_ARITH_TAC;
      STRIP_TAC] THEN
    SUBGOAL_THEN `(z:num->A->complex) (SUC p) IN v` ASSUME_TAC THENL
     [USE_THEN "gv" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(z:num->A->complex) (SUC p) IN s /\
      ip (e:A->complex) (z (SUC p)) = Cx(&0)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "vs" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "orth" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\x:A. (c:num->complex) (SUC p) * (z:num->A->complex) (SUC p) x) IN s`
    ASSUME_TAC THENL
     [USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "radd" (MP_TAC o SPECL
       [`e:A->complex`;
        `\x:A. vsum (1..p) (\i. (c:num->complex) i *
                                (z:num->A->complex) i x)`;
        `\x:A. (c:num->complex) (SUC p) *
               (z:num->A->complex) (SUC p) x`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "rmul" (MP_TAC o SPECL
       [`(c:num->complex) (SUC p)`; `e:A->complex`;
        `(z:num->A->complex) (SUC p)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID]];
    ALL_TAC] THEN
  X_GEN_TAC `w:A->complex` THEN REWRITE_TAC[ips_span; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `c:num->complex`
   (X_CHOOSE_THEN `z:num->A->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  USE_THEN "ind" (MP_TAC o SPECL
   [`p:num`; `c:num->complex`; `z:num->A->complex`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);;

let IPS_SEMI_INNER_CLOSURE_SPAN_EQ_0 = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool) e x.
        ips_semi_space s ip /\ v SUBSET s /\ e IN s /\
        (!d. d IN v ==> ip e d = Cx(&0)) /\
        x IN ips_closure s ip (ips_span v)
        ==> ip e x = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_closure; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`s:(A->complex)->bool`;
                `ip:(A->complex)->(A->complex)->complex`;
                `v:(A->complex)->bool`; `e:A->complex`]
    IPS_SEMI_INNER_SPAN_EQ_0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`s:(A->complex)->bool`;
                `ip:(A->complex)->(A->complex)->complex`;
                `v:(A->complex)->bool`] IPS_SEMI_SPAN_SUBSET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[SUBSET] THEN DISCH_TAC] THEN
  ASM_CASES_TAC
   `(ip:(A->complex)->(A->complex)->complex) e x = Cx(&0)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `&0 < norm((ip:(A->complex)->(A->complex)->complex) e x)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL [`s:(A->complex)->bool`;
                `ip:(A->complex)->(A->complex)->complex`; `e:A->complex`]
    IPS_SEMI_NORM_POS_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* a member w of the span close to x: ip e x = ip e (x - w) is small *)
  FIRST_X_ASSUM(MP_TAC o SPEC
   `norm((ip:(A->complex)->(A->complex)->complex) e x) /
    (ips_norm ip e + &1)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(w:A->complex) IN s /\
    (ip:(A->complex)->(A->complex)->complex) e w = Cx(&0)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`s:(A->complex)->bool`;
                `ip:(A->complex)->(A->complex)->complex`; `e:A->complex`;
                `x:A->complex`; `w:A->complex`] IPS_SEMI_INNER_RSUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[COMPLEX_SUB_RZERO] THEN DISCH_TAC] THEN
  MP_TAC(SPECL [`s:(A->complex)->bool`;
                `ip:(A->complex)->(A->complex)->complex`;
                `x:A->complex`; `w:A->complex`] IPS_SEMI_SUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`s:(A->complex)->bool`;
                `ip:(A->complex)->(A->complex)->complex`; `e:A->complex`;
                `\a:A. (x:A->complex) a - w a`] IPS_SEMI_CAUCHY_SCHWARZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`s:(A->complex)->bool`;
                `ip:(A->complex)->(A->complex)->complex`;
                `\a:A. (x:A->complex) a - w a`] IPS_SEMI_NORM_POS_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `ips_norm (ip:(A->complex)->(A->complex)->complex)
             (\a. (x:A->complex) a - w a) <
    norm(ip (e:A->complex) x) / (ips_norm ip e + &1)` THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH `&0 <= n ==> &0 < n + &1`] THEN
  REAL_ARITH_TAC);;

let IPS_BESSEL_INNER_BOUND = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (b:(A->complex)->bool) x y.
        ips_semi_space s ip /\ b SUBSET s /\ FINITE b /\
        ips_orthonormal ip b /\ x IN s /\ y IN s
        ==> sum b (\e. norm(ip x e * ip e y)) <=
            (ips_norm ip x pow 2 + ips_norm ip y pow 2) / &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:(A->complex)->bool`;
                `ip:(A->complex)->(A->complex)->complex`;
                `b:(A->complex)->bool`; `x:A->complex`]
    IPS_BESSEL_INEQUALITY_FINITE) THEN
  MP_TAC(SPECL [`s:(A->complex)->bool`;
                `ip:(A->complex)->(A->complex)->complex`;
                `b:(A->complex)->bool`; `y:A->complex`]
    IPS_BESSEL_INEQUALITY_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `l <= (a + b) / &2
    ==> b <= y2 ==> a <= x2 ==> l <= (x2 + y2) / &2`) THEN
  ASM_SIMP_TAC[GSYM SUM_ADD] THEN REWRITE_TAC[real_div; GSYM SUM_RMUL] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(e:A->complex) IN s` ASSUME_TAC THENL
   [UNDISCH_TAC `(e:A->complex) IN b` THEN
    UNDISCH_TAC `(b:(A->complex)->bool) SUBSET s` THEN SET_TAC[];
    ALL_TAC] THEN
  (* norm(ip x e) = norm(ip e x) by conjugate symmetry; then 2ab <= a^2+b^2 *)
  SUBGOAL_THEN
   `(ip:(A->complex)->(A->complex)->complex) x e = cnj(ip e x)`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `ips_semi_space (s:(A->complex)->bool)
                     (ip:(A->complex)->(A->complex)->complex)` THEN
    REWRITE_TAC[ips_semi_space] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ] THEN
  MP_TAC(SPEC
   `norm((ip:(A->complex)->(A->complex)->complex) e x) - norm(ip e y)`
   REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Almost every row of a kernel in L2 of a product measure lies in the       *)
(* closed span of one countable set of vectors: the second factors of        *)
(* finite rank kernels F n within 1 / 2 pow (n + 1) of k. The squares of     *)
(* the norms of the rows of k - F n have summable integrals, so their sum    *)
(* is finite for almost every x (monotone convergence), and then the rows    *)
(* of the F n approximate the row of k.                                      *)
(* ------------------------------------------------------------------------- *)

let MEASURE_LP_2_PROD_ROWS_SEPARABLE = prove
 (`!(m1:A measure_space) (m2:B measure_space) (k:A#B->complex).
        k IN measure_lp (prod_measure m1 m2) (&2)
        ==> ?d. COUNTABLE d /\ d SUBSET measure_lp m2 (&2) /\
                measure_ae m1
                  (\x. (\y. k(x,y)) IN
                       ips_closure (measure_lp m2 (&2))
                         (\u v. measure_integral m2 (\x. cnj(u x) * v x))
                         (ips_span d))`,
  REPEAT STRIP_TAC THEN
  (* finite rank kernels within 1 / 2^(n+1) of k; d = their second factors *)
  MP_TAC(GEN `n:num` (SPECL
   [`m1:A measure_space`; `m2:B measure_space`; `k:A#B->complex`;
    `inv(&2 pow (n + 1))`] MEASURE_LP_2_PROD_FINITE_RANK_DENSE)) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ; REAL_LT_POW2] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`rk:num->num`; `u:num->num->A->complex`; `v:num->num->B->complex`] THEN
  REWRITE_TAC[FORALL_AND_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uv")
   (CONJUNCTS_THEN2 (LABEL_TAC "fl2") (LABEL_TAC "near"))) THEN
  EXISTS_TAC `{(v:num->num->B->complex) n i | n,i | i IN 1..rk n}` THEN
  SUBGOAL_THEN
   `{(v:num->num->B->complex) n i | n,i | i IN 1..rk n} SUBSET
    measure_lp m2 (&2)`
  (LABEL_TAC "dsub") THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC COUNTABLE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\p. (v:num->num->B->complex) (FST p) (SND p)) (:num#num)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC[GSYM CROSS_UNIV] THEN
      MATCH_MP_TAC COUNTABLE_CROSS THEN REWRITE_TAC[NUM_COUNTABLE];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE; IN_UNIV;
                  EXISTS_PAIR_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  (* the squared distances of the rows: integrable, with small integrals *)
  SUBGOAL_THEN
   `!n. (\p:A#B. (k:A#B->complex) p -
                 vsum (1..rk n)
                   (\i. (u:num->num->A->complex) n i (FST p) *
                        (v:num->num->B->complex) n i (SND p))) IN
        measure_lp (prod_measure m1 m2) (&2)`
  (LABEL_TAC "dl2") THENL
   [GEN_TAC THEN MATCH_MP_TAC MEASURE_LP_2_SUB THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. measure_ae m1
          (\x:A. (\y:B. (k:A#B->complex)(x,y) -
                        vsum (1..rk n)
                          (\i. (u:num->num->A->complex) n i x *
                               (v:num->num->B->complex) n i y)) IN
                 measure_lp m2 (&2)) /\
        measure_real_integrable m1
          (\x. measure_lnorm m2 (&2)
                 (\y. k(x,y) - vsum (1..rk n) (\i. u n i x * v n i y))
               pow 2) /\
        measure_real_integral m1
          (\x. measure_lnorm m2 (&2)
                 (\y. k(x,y) - vsum (1..rk n) (\i. u n i x * v n i y))
               pow 2) <= inv(&2 pow (n + 1))`
  MP_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(SPECL
     [`m1:A measure_space`; `m2:B measure_space`;
      `\p:A#B. (k:A#B->complex) p -
               vsum (1..rk n)
                 (\i. (u:num->num->A->complex) n i (FST p) *
                      (v:num->num->B->complex) n i (SND p))`]
      MEASURE_LP_2_PROD_ROWS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "near" (MP_TAC o SPEC `n:num`) THEN
    USE_THEN "dl2" (MP_TAC o MATCH_MP MEASURE_LNORM_2_POS_LE o
      SPEC `n:num`) THEN
    SUBGOAL_THEN `inv(&2 pow (n + 1)) <= &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT DISCH_TAC THEN REWRITE_TAC[REAL_POW_2] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inv(&2 pow (n + 1)) * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_RID; REAL_LE_REFL]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_AND_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rl2")
   (CONJUNCTS_THEN2 (LABEL_TAC "qint") (LABEL_TAC "qle"))) THEN
  (* monotone convergence: their series converges almost everywhere *)
  MP_TAC(ISPECL
   [`m1:A measure_space`;
    `\n0 (x:A). sum (0..n0)
        (\n. measure_lnorm (m2:B measure_space) (&2)
               (\y. (k:A#B->complex)(x,y) -
                    vsum (1..rk n)
                      (\i. (u:num->num->A->complex) n i x *
                           (v:num->num->B->complex) n i y)) pow 2)`;
    `&1`] MEASURE_MONOTONE_CONVERGENCE_POS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n0:num` THEN
      MP_TAC(ISPECL
       [`m1:A measure_space`;
        `\n (x:A). measure_lnorm (m2:B measure_space) (&2)
               (\y. (k:A#B->complex)(x,y) -
                    vsum (1..rk n)
                      (\i. (u:num->num->A->complex) n i x *
                           (v:num->num->B->complex) n i y)) pow 2`;
        `0..n0`] MEASURE_REAL_INTEGRAL_SUM) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`n0:num`; `x:A`] THEN DISCH_TAC THEN
      REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0; REAL_LE_ADDR; REAL_LE_POW_2] THEN
      MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[REAL_LE_POW_2];
      X_GEN_TAC `n0:num` THEN
      MP_TAC(ISPECL
       [`m1:A measure_space`;
        `\n (x:A). measure_lnorm (m2:B measure_space) (&2)
               (\y. (k:A#B->complex)(x,y) -
                    vsum (1..rk n)
                      (\i. (u:num->num->A->complex) n i x *
                           (v:num->num->B->complex) n i y)) pow 2`;
        `0..n0`] MEASURE_REAL_INTEGRAL_SUM) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `sum (0..n0) (\n. inv(&2 pow (n + 1)))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUM_LE_NUMSEG THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUM_INV_POW2_NUMSEG] THEN
        REWRITE_TAC[REAL_ARITH `&1 - x <= &1 <=> &0 <= x`;
                    REAL_LE_INV_EQ] THEN
        MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sl:A->real` (MP_TAC o CONJUNCT1 o CONJUNCT2)) THEN
  (* for almost every x: all these rows are in L2 and the series converges *)
  USE_THEN "rl2" (MP_TAC o GEN_REWRITE_RULE I [GSYM MEASURE_AE_COUNTABLE]) THEN
  REWRITE_TAC[IMP_IMP; GSYM MEASURE_AE_AND] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] MEASURE_AE_MONO) THEN
  X_GEN_TAC `x:A` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "xl2") (LABEL_TAC "xlim"))) THEN
  (* the rows of the finite rank kernels are in the span of d *)
  SUBGOAL_THEN
   `!n. (\y:B. vsum (1..rk n)
                 (\i. (u:num->num->A->complex) n i x *
                      (v:num->num->B->complex) n i y)) IN
        ips_span {v n i | n,i | i IN 1..rk n}`
  (LABEL_TAC "fsp") THENL
   [X_GEN_TAC `n:num` THEN REWRITE_TAC[ips_span; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`(rk:num->num) n`; `\i. (u:num->num->A->complex) n i x`;
      `\i. (v:num->num->B->complex) n i`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ips_span {(v:num->num->B->complex) n i | n,i | i IN 1..rk n} SUBSET
    measure_lp m2 (&2)`
  (LABEL_TAC "spl2") THENL
   [MP_TAC(ISPECL
     [`measure_lp (m2:B measure_space) (&2):(B->complex)->bool`;
      `\(u:B->complex) (v:B->complex).
          measure_integral (m2:B measure_space) (\x. cnj(u x) * v x)`;
      `{(v:num->num->B->complex) n i | n,i | i IN 1..rk n}`]
      IPS_SEMI_SPAN_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ACCEPT_TAC(ISPEC `m2:B measure_space` MEASURE_LP_2_IPS_SEMI_SPACE);
    ALL_TAC] THEN
  REWRITE_TAC[ips_closure; IN_ELIM_THM] THEN CONJ_TAC THENL
   [(* the row of k is the row of k - F 0 plus the row of F 0 *)
    SUBGOAL_THEN
     `(\y:B. (k:A#B->complex)(x,y)) =
      (\y. (\y. k(x,y) -
                vsum (1..rk 0)
                  (\i. (u:num->num->A->complex) 0 i x *
                       (v:num->num->B->complex) 0 i y)) y +
           (\y. vsum (1..rk 0) (\i. u 0 i x * v 0 i y)) y)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_LP_2_ADD THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "spl2" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* and it is as close to the rows of the F n as we like *)
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?n. measure_lnorm (m2:B measure_space) (&2)
          (\y. (k:A#B->complex)(x,y) -
               vsum (1..rk n)
                 (\i. (u:num->num->A->complex) n i x *
                      (v:num->num->B->complex) n i y)) pow 2 < e pow 2`
  (X_CHOOSE_TAC `n:num`) THENL
   [MP_TAC(ISPECL
     [`from 0`;
      `\n. measure_lnorm (m2:B measure_space) (&2)
             (\y. (k:A#B->complex)(x,y) -
                  vsum (1..rk n)
                    (\i. (u:num->num->A->complex) n i x *
                         (v:num->num->B->complex) n i y)) pow 2`]
      REAL_SERIES_GOESTOZERO) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[real_summable; real_sums; FROM_INTER_NUMSEG] THEN
      EXISTS_TAC `(sl:A->real) x` THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(e:real) pow 2`) THEN
    ASM_SIMP_TAC[REAL_POW_LT] THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY; IN_FROM; LE_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `n0:num` (MP_TAC o SPEC `n0:num`)) THEN
    REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN EXISTS_TAC `n0:num` THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `\y:B. vsum (1..rk n)
            (\i. (u:num->num->A->complex) n i x *
                 (v:num->num->B->complex) n i y)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`m2:B measure_space`;
    `\y:B. (k:A#B->complex)(x,y) -
           vsum (1..rk n)
             (\i. (u:num->num->A->complex) n i x *
                  (v:num->num->B->complex) n i y)`]
    MEASURE_LP_2_IPS_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `2` THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* The trace of a product. First the diagonal coefficient <e, T1 (T2 e)> as  *)
(* an integral over the second factor (the adjoint identity of               *)
(* FLT/cbd_hs_kernel.ml). Then the theorem; the steps are marked in          *)
(* the proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_OPERATOR_PRODUCT_COEFFICIENT = prove
 (`!(m1:A measure_space) (m2:B measure_space) (k1:A#B->complex)
    (k2:B#A->complex) (e:A->complex).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        k1 IN measure_lp (prod_measure m1 m2) (&2) /\
        k2 IN measure_lp (prod_measure m2 m1) (&2) /\
        e IN measure_lp m1 (&2)
        ==> integral_operator m1 k2 e IN measure_lp m2 (&2) /\
            integral_operator m1 (\p. cnj(k1(SND p,FST p))) e IN
            measure_lp m2 (&2) /\
            measure_integrable m2
              (\y. measure_integral m1 (\x. k2(y,x) * e x) *
                   measure_integral m1 (\x. cnj(e x) * k1(x,y))) /\
            measure_integral m1
              (\x. cnj(e x) *
                   integral_operator m2 k1 (integral_operator m1 k2 e) x) =
            measure_integral m2
              (\y. measure_integral m1 (\x. k2(y,x) * e x) *
                   measure_integral m1 (\x. cnj(e x) * k1(x,y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the adjoint kernel is in L2; both operators map e into L2 *)
  SUBGOAL_THEN
   `(\p:B#A. cnj((k1:A#B->complex)(SND p,FST p))) IN
    measure_lp (prod_measure m2 m1) (&2)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`m1:A measure_space`; `m2:B measure_space`;
                  `k1:A#B->complex`] MEASURE_LP_2_PROD_SWAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP
     (ISPEC `prod_measure (m2:B measure_space) (m1:A measure_space)`
        MEASURE_LP_2_CNJ) o CONJUNCT1) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_operator m1 (k2:B#A->complex) (e:A->complex) IN
    measure_lp (m2:B measure_space) (&2) /\
    integral_operator m1 (\p:B#A. cnj((k1:A#B->complex)(SND p,FST p))) e IN
    measure_lp m2 (&2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`m2:B measure_space`; `m1:A measure_space`;
                     `k2:B#A->complex`; `e:A->complex`]
        INTEGRAL_OPERATOR_LP_2);
      MP_TAC(ISPECL [`m2:B measure_space`; `m1:A measure_space`;
                     `\p:B#A. cnj((k1:A#B->complex)(SND p,FST p))`;
                     `e:A->complex`]
        INTEGRAL_OPERATOR_LP_2)] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the integrand is the one of the adjoint identity *)
  SUBGOAL_THEN
   `(\y:B. measure_integral m1 (\x:A. (k2:B#A->complex)(y,x) * e x) *
           measure_integral m1 (\x. cnj(e x) * (k1:A#B->complex)(x,y))) =
    (\y. cnj(integral_operator m1 (\p:B#A. cnj(k1(SND p,FST p))) e y) *
         integral_operator m1 k2 e y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; integral_operator] THEN X_GEN_TAC `y:B` THEN
    REWRITE_TAC[GSYM MEASURE_INTEGRAL_CNJ; CNJ_MUL; CNJ_CNJ] THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`m2:B measure_space`;
      `integral_operator m1 (\p:B#A. cnj((k1:A#B->complex)(SND p,FST p)))
                         (e:A->complex)`;
      `integral_operator m1 (k2:B#A->complex) (e:A->complex)`]
      MEASURE_LP_2_CNJ_MUL_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MATCH_MP_TAC INTEGRAL_OPERATOR_ADJOINT THEN ASM_REWRITE_TAC[]]);;

let INTEGRAL_OPERATOR_TRACE_PRODUCT = prove
 (`!(m1:A measure_space) (m2:B measure_space) (k1:A#B->complex)
    (k2:B#A->complex) (b:(A->complex)->bool).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        k1 IN measure_lp (prod_measure m1 m2) (&2) /\
        k2 IN measure_lp (prod_measure m2 m1) (&2) /\
        b SUBSET measure_lp m1 (&2) /\
        ips_orthonormal (\u v. measure_integral m1 (\x. cnj(u x) * v x)) b /\
        measure_ae m2
          (\y. (\x. cnj(k2(y,x))) IN
               ips_closure (measure_lp m1 (&2))
                 (\u v. measure_integral m1 (\x. cnj(u x) * v x))
                 (ips_span b))
        ==> ((\e. measure_integral m1
                    (\x. cnj(e x) *
                         integral_operator m2 k1
                           (integral_operator m1 k2 e) x))
             family_sums
             measure_integral m1
               (\x. measure_integral m2 (\y. k1(x,y) * k2(y,x)))) b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "bs") (CONJUNCTS_THEN2 (LABEL_TAC "bo")
       (LABEL_TAC "rows"))))))) THEN
  ASSUME_TAC(SPEC `m1:A measure_space` MEASURE_LP_2_IPS_SEMI_SPACE) THEN
  (* a e = the diagonal coefficient; tm e y = its integrand over m2;
     fl y = the inner integral of the right side; bd = the dominating
     function *)
  ABBREV_TAC
   `a = \e:A->complex.
          measure_integral m1
            (\x. cnj(e x) *
                 integral_operator m2 (k1:A#B->complex)
                   (integral_operator m1 (k2:B#A->complex) e) x)` THEN
  ABBREV_TAC
   `tm = \(e:A->complex) (y:B).
           measure_integral m1 (\x. (k2:B#A->complex)(y,x) * e x) *
           measure_integral m1 (\x. cnj(e x) * (k1:A#B->complex)(x,y))` THEN
  ABBREV_TAC
   `fl = \y:B. measure_integral m1
                 (\x:A. (k1:A#B->complex)(x,y) * (k2:B#A->complex)(y,x))` THEN
  ABBREV_TAC
   `bd = \y:B. (measure_lnorm m1 (&2) (\x:A. (k2:B#A->complex)(y,x)) pow 2 +
               measure_lnorm m1 (&2) (\x:A. (k1:A#B->complex)(x,y)) pow 2) /
              &2` THEN
  SUBGOAL_THEN
   `(\p:B#A. cnj((k1:A#B->complex)(SND p,FST p))) IN
    measure_lp (prod_measure m2 m1) (&2)`
  (LABEL_TAC "ka") THENL
   [MP_TAC(SPECL [`m1:A measure_space`; `m2:B measure_space`;
                  `k1:A#B->complex`] MEASURE_LP_2_PROD_SWAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP
     (ISPEC `prod_measure (m2:B measure_space) (m1:A measure_space)`
        MEASURE_LP_2_CNJ) o CONJUNCT1) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  (* (1) every coefficient is an integral over m2 *)
  SUBGOAL_THEN
   `!e:A->complex.
        e IN b
        ==> e IN measure_lp m1 (&2) /\
            integral_operator m1 (k2:B#A->complex) e IN
            measure_lp (m2:B measure_space) (&2) /\
            integral_operator m1
              (\p:B#A. cnj((k1:A#B->complex)(SND p,FST p))) e IN
            measure_lp m2 (&2) /\
            measure_integrable m2 ((tm:(A->complex)->B->complex) e) /\
            (a:(A->complex)->complex) e = measure_integral m2 (tm e)`
  (LABEL_TAC "coef") THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e:A->complex) IN measure_lp m1 (&2)` ASSUME_TAC THENL
     [USE_THEN "bs" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["a"; "tm"] THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_OPERATOR_PRODUCT_COEFFICIENT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the right side is the integral of fl over m2 (Fubini, twice) *)
  SUBGOAL_THEN
   `measure_integrable m2 (fl:B->complex) /\
    measure_integral m1
      (\x:A. measure_integral m2
               (\y:B. (k1:A#B->complex)(x,y) * (k2:B#A->complex)(y,x))) =
    measure_integral m2 fl`
  (CONJUNCTS_THEN2 (LABEL_TAC "fint") SUBST1_TAC) THENL
   [SUBGOAL_THEN
     `measure_integrable (prod_measure m1 m2)
        (\p:A#B. (k1:A#B->complex) p * (k2:B#A->complex)(SND p,FST p))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m2:B measure_space`; `m1:A measure_space`;
                     `k2:B#A->complex`] MEASURE_LP_2_PROD_SWAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL
       [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
        `k1:A#B->complex`] MEASURE_LP_2_CNJ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL
       [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
        `\p:A#B. cnj((k1:A#B->complex) p)`;
        `\p:A#B. (k2:B#A->complex)(SND p,FST p)`]
        MEASURE_LP_2_CNJ_MUL_INTEGRAL) THEN
      ASM_REWRITE_TAC[CNJ_CNJ] THEN SIMP_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "fl" THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PROD_FUBINI_VECTOR) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PROD_FUBINI_VECTOR_SWAP) THEN
    REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* (3) countably many vectors dv whose closed span contains almost every
     row r y = (\x. cnj(k2(y,x))); b1 = the members of b that are not
     orthogonal to all of them *)
  MP_TAC(ISPECL [`m2:B measure_space`; `m1:A measure_space`;
                 `\p:B#A. cnj((k2:B#A->complex) p)`]
    MEASURE_LP_2_PROD_ROWS_SEPARABLE) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`prod_measure (m2:B measure_space) (m1:A measure_space)`;
      `k2:B#A->complex`] MEASURE_LP_2_CNJ) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `dv:(A->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "dl2") (LABEL_TAC "sep")))) THEN
  ABBREV_TAC
   `b1 = {e:A->complex |
            e IN b /\
            ?d. d IN dv /\
                ~(measure_integral m1 (\x. cnj(e x) * d x) = Cx(&0))}` THEN
  SUBGOAL_THEN
   `!e:A->complex.
        e IN b /\ ~(e IN b1)
        ==> !d. d IN dv
                ==> measure_integral m1 (\x. cnj(e x) * d x) = Cx(&0)`
  (LABEL_TAC "off") THENL
   [EXPAND_TAC "b1" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `COUNTABLE (b1:(A->complex)->bool) /\ b1 SUBSET b`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; EXPAND_TAC "b1" THEN SET_TAC[]] THEN
    MATCH_MP_TAC COUNTABLE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE
        (\d:A->complex.
            {e:A->complex |
               e IN b /\
               ~(measure_integral m1 (\x. cnj(e x) * d x) = Cx(&0))})
        dv)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_UNIONS THEN ASM_SIMP_TAC[COUNTABLE_IMAGE] THEN
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `d:A->complex` THEN
      DISCH_TAC THEN
      MP_TAC(SPECL
       [`measure_lp (m1:A measure_space) (&2):(A->complex)->bool`;
        `\(u:A->complex) (v:A->complex).
            measure_integral (m1:A measure_space) (\x. cnj(u x) * v x)`;
        `b:(A->complex)->bool`; `d:A->complex`]
        IPS_ORTHONORMAL_COEFFICIENTS_COUNTABLE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "dl2" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      EXPAND_TAC "b1" THEN
      REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  (* an enumeration of b1 *)
  MP_TAC(ISPEC `b1:(A->complex)->bool`
    COUNTABLE_AS_INJECTIVE_IMAGE_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `en:num->A->complex`
   (X_CHOOSE_THEN `ix:num->bool`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC (LABEL_TAC "inj")))) THEN
  SUBGOAL_THEN `!j:num. j IN ix ==> (en:num->A->complex) j IN b`
  (LABEL_TAC "enb") THENL
   [UNDISCH_TAC `IMAGE (en:num->A->complex) ix SUBSET b` THEN SET_TAC[];
    ALL_TAC] THEN
  (* the columns of k1 are in L2 almost everywhere; bd is integrable *)
  SUBGOAL_THEN
   `measure_ae m2
      (\y:B. (\x:A. (k1:A#B->complex)(x,y)) IN measure_lp m1 (&2)) /\
    measure_real_integrable m2 (bd:B->real)`
  (CONJUNCTS_THEN2 (LABEL_TAC "cols") (LABEL_TAC "bint")) THENL
   [MP_TAC(SPECL [`m1:A measure_space`; `m2:B measure_space`;
                  `k1:A#B->complex`] MEASURE_LP_2_PROD_SWAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
     (ISPECL [`m2:B measure_space`; `m1:A measure_space`]
        MEASURE_LP_2_PROD_ROWS) o CONJUNCT1) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `m1:A measure_space`;
                   `k2:B#A->complex`] MEASURE_LP_2_PROD_ROWS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "bd" THEN
    REWRITE_TAC[REAL_ARITH `(s + t) / &2 = inv(&2) * (s + t)`] THEN
    MP_TAC(ISPECL
     [`m2:B measure_space`;
      `\y:B. measure_lnorm m1 (&2) (\x:A. (k2:B#A->complex)(y,x)) pow 2`;
      `\y:B. measure_lnorm m1 (&2) (\x:A. (k1:A#B->complex)(x,y)) pow 2`]
      MEASURE_REAL_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `inv(&2)` o
      MATCH_MP MEASURE_REAL_INTEGRAL_LMUL o CONJUNCT1) THEN
    REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* (2) for almost every y: Parseval, the bound, and tm e y = 0 off b1 *)
  SUBGOAL_THEN
   `measure_ae m2
     (\y:B. ((\e:A->complex. (tm:(A->complex)->B->complex) e y) family_sums
             (fl:B->complex) y) b /\
            (!t. FINITE t /\ t SUBSET b
                 ==> sum t (\e. norm(tm e y)) <= (bd:B->real) y) /\
            (!e. e IN b /\ ~(e IN IMAGE (en:num->A->complex) ix)
                 ==> tm e y = Cx(&0)))`
  (LABEL_TAC "good") THENL
   [USE_THEN "rows" MP_TAC THEN USE_THEN "sep" MP_TAC THEN
    USE_THEN "cols" MP_TAC THEN
    REWRITE_TAC[IMP_IMP; GSYM MEASURE_AE_AND] THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] MEASURE_AE_MONO) THEN
    X_GEN_TAC `y:B` THEN REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "cy") (LABEL_TAC "ryd"))
     (LABEL_TAC "ryb"))) THEN
    SUBGOAL_THEN
     `(\x:A. cnj((k2:B#A->complex)(y,x))) IN measure_lp m1 (&2)`
    (LABEL_TAC "ry") THENL
     [USE_THEN "ryb" MP_TAC THEN REWRITE_TAC[ips_closure; IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["tm"; "fl"; "bd"] THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [(* the polarized Parseval identity for r y and the column c y *)
      MP_TAC(SPECL
       [`measure_lp (m1:A measure_space) (&2):(A->complex)->bool`;
        `\(u:A->complex) (v:A->complex).
            measure_integral (m1:A measure_space) (\x. cnj(u x) * v x)`;
        `b:(A->complex)->bool`; `\x:A. cnj((k2:B#A->complex)(y,x))`;
        `\x:A. (k1:A#B->complex)(x,y)`] IPS_PARSEVAL_INNER) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[CNJ_CNJ] THEN MATCH_MP_TAC EQ_IMP THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
      (* Bessel for both vectors *)
      X_GEN_TAC `t:(A->complex)->bool` THEN STRIP_TAC THEN
      MP_TAC(SPECL
       [`measure_lp (m1:A measure_space) (&2):(A->complex)->bool`;
        `\(u:A->complex) (v:A->complex).
            measure_integral (m1:A measure_space) (\x. cnj(u x) * v x)`;
        `t:(A->complex)->bool`; `\x:A. cnj((k2:B#A->complex)(y,x))`;
        `\x:A. (k1:A#B->complex)(x,y)`] IPS_BESSEL_INNER_BOUND) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [UNDISCH_TAC `(t:(A->complex)->bool) SUBSET b` THEN
          USE_THEN "bs" MP_TAC THEN SET_TAC[];
          USE_THEN "bo" MP_TAC THEN REWRITE_TAC[ips_orthonormal] THEN
          DISCH_TAC THEN
          MAP_EVERY X_GEN_TAC [`u:A->complex`; `w:A->complex`] THEN
          STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          MAP_EVERY UNDISCH_TAC
           [`(u:A->complex) IN t`; `(w:A->complex) IN t`;
            `(t:(A->complex)->bool) SUBSET b`] THEN
          SET_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[CNJ_CNJ] THEN
      MP_TAC(SPECL [`m1:A measure_space`;
                    `\x:A. cnj((k2:B#A->complex)(y,x))`]
        MEASURE_LP_2_IPS_NORM) THEN
      MP_TAC(SPECL [`m1:A measure_space`; `\x:A. (k1:A#B->complex)(x,y)`]
        MEASURE_LP_2_IPS_NORM) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      SUBGOAL_THEN
       `measure_lnorm m1 (&2) (\x:A. cnj((k2:B#A->complex)(y,x))) =
        measure_lnorm m1 (&2) (\x. k2(y,x))`
      SUBST1_TAC THENL
       [REWRITE_TAC[measure_lnorm; COMPLEX_NORM_CNJ]; ALL_TAC] THEN
      REWRITE_TAC[];
      (* off b1 the vector e is orthogonal to dv, hence to r y *)
      X_GEN_TAC `e:A->complex` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `measure_integral m1
          (\x:A. cnj((e:A->complex) x) * cnj((k2:B#A->complex)(y,x))) =
        Cx(&0)`
      MP_TAC THENL
       [MP_TAC(SPECL
         [`measure_lp (m1:A measure_space) (&2):(A->complex)->bool`;
          `\(u:A->complex) (v:A->complex).
              measure_integral (m1:A measure_space) (\x. cnj(u x) * v x)`;
          `dv:(A->complex)->bool`; `e:A->complex`;
          `\x:A. cnj((k2:B#A->complex)(y,x))`]
          IPS_SEMI_INNER_CLOSURE_SPAN_EQ_0) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [USE_THEN "bs" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
          FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "off" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
      REWRITE_TAC[GSYM MEASURE_INTEGRAL_CNJ; CNJ_MUL; CNJ_CNJ; CNJ_CX] THEN
      SUBGOAL_THEN
       `(\x:A. (e:A->complex) x * (k2:B#A->complex)(y,x)) =
        (\x. k2(y,x) * e x)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
        MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO]];
    ALL_TAC] THEN
  (* (I) absolute summability over all of b: the product of two
     Hilbert-Schmidt operators (Cauchy-Schwarz and Bessel for both) *)
  SUBGOAL_THEN `family_summable b (a:(A->complex)->complex)`
  (LABEL_TAC "summ") THENL
   [REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
    EXISTS_TAC
     `(measure_lnorm (prod_measure m2 m1) (&2)
         (\p:B#A. cnj((k1:A#B->complex)(SND p,FST p))) pow 2 +
       measure_lnorm (prod_measure m2 m1) (&2) (k2:B#A->complex) pow 2) /
      &2` THEN
    X_GEN_TAC `t:(A->complex)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!kern:B#A->complex.
          kern IN measure_lp (prod_measure m2 m1) (&2)
          ==> sum t (\e:A->complex.
                       measure_lnorm m2 (&2)
                         (integral_operator m1 kern e) pow 2) <=
              measure_lnorm (prod_measure m2 m1) (&2) kern pow 2`
    (LABEL_TAC "hsb") THENL
     [X_GEN_TAC `kern:B#A->complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`m2:B measure_space`; `m1:A measure_space`;
                     `kern:B#A->complex`; `b:(A->complex)->bool`]
        INTEGRAL_OPERATOR_BESSEL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `drop(family_sum b
               (\e:A->complex.
                   lift(measure_lnorm m2 (&2)
                          (integral_operator m1 (kern:B#A->complex) e)
                        pow 2)))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`b:(A->complex)->bool`;
        `\e:A->complex.
            lift(measure_lnorm m2 (&2)
                   (integral_operator m1 (kern:B#A->complex) e) pow 2)`;
        `family_sum b
           (\e:A->complex.
               lift(measure_lnorm m2 (&2)
                      (integral_operator m1 (kern:B#A->complex) e) pow 2))`;
        `t:(A->complex)->bool`] FAMILY_SUMS_DROP_PARTIAL_LE) THEN
      ASM_REWRITE_TAC[FAMILY_SUMS_FAMILY_SUM; LIFT_DROP; REAL_LE_POW_2] THEN
      ASM_SIMP_TAC[DROP_VSUM; o_DEF; LIFT_DROP];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum t (\e:A->complex.
        (measure_lnorm m2 (&2)
           (integral_operator m1
              (\p:B#A. cnj((k1:A#B->complex)(SND p,FST p))) e) pow 2 +
         measure_lnorm m2 (&2)
           (integral_operator m1 (k2:B#A->complex) e) pow 2) / &2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(e:A->complex) IN b` ASSUME_TAC THENL
       [UNDISCH_TAC `(e:A->complex) IN t` THEN
        UNDISCH_TAC `(t:(A->complex)->bool) SUBSET b` THEN SET_TAC[];
        ALL_TAC] THEN
      USE_THEN "coef" (MP_TAC o SPEC `e:A->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
      EXPAND_TAC "a" THEN
      MP_TAC(SPECL
       [`m1:A measure_space`; `m2:B measure_space`; `k1:A#B->complex`;
        `integral_operator m1 (k2:B#A->complex) (e:A->complex)`;
        `e:A->complex`] INTEGRAL_OPERATOR_ADJOINT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`measure_lp (m2:B measure_space) (&2):(B->complex)->bool`;
        `\(u:B->complex) (v:B->complex).
            measure_integral (m2:B measure_space) (\y. cnj(u y) * v y)`;
        `integral_operator m1
           (\p:B#A. cnj((k1:A#B->complex)(SND p,FST p))) (e:A->complex)`;
        `integral_operator m1 (k2:B#A->complex) (e:A->complex)`]
        IPS_SEMI_CAUCHY_SCHWARZ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        ACCEPT_TAC(ISPEC `m2:B measure_space` MEASURE_LP_2_IPS_SEMI_SPACE);
        REWRITE_TAC[]] THEN
      MP_TAC(ISPECL
       [`m2:B measure_space`;
        `integral_operator m1
           (\p:B#A. cnj((k1:A#B->complex)(SND p,FST p))) (e:A->complex)`]
        MEASURE_LP_2_IPS_NORM) THEN
      MP_TAC(ISPECL
       [`m2:B measure_space`;
        `integral_operator m1 (k2:B#A->complex) (e:A->complex)`]
        MEASURE_LP_2_IPS_NORM) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= (s - t) pow 2
        ==> n <= s * t ==> n <= (s pow 2 + t pow 2) / &2`) THEN
      REWRITE_TAC[REAL_LE_POW_2];
      REWRITE_TAC[real_div; SUM_RMUL] THEN ASM_SIMP_TAC[SUM_ADD] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
        USE_THEN "hsb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        CONV_TAC REAL_RAT_REDUCE_CONV]];
    ALL_TAC] THEN
  (* the coefficients vanish off b1 *)
  SUBGOAL_THEN
   `!e:A->complex.
        e IN b /\ ~(e IN IMAGE (en:num->A->complex) ix)
        ==> (a:(A->complex)->complex) e = Cx(&0)`
  (LABEL_TAC "azero") THENL
   [X_GEN_TAC `e:A->complex` THEN STRIP_TAC THEN
    USE_THEN "coef" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    SUBGOAL_THEN
     `measure_integrable m2 (\y:B. Cx(&0)) /\
      measure_integral m2 (\y:B. Cx(&0)) = Cx(&0)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`m2:B measure_space`; `\y:B. Cx(&0)`;
      `(tm:(A->complex)->B->complex) e`] MEASURE_INTEGRAL_AE_EQ) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    USE_THEN "good" MP_TAC THEN
    MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] MEASURE_AE_MONO) THEN
    X_GEN_TAC `y:B` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* (4) the series along the enumeration, by dominated convergence *)
  SUBGOAL_THEN
   `((\n:num. (a:(A->complex)->complex) ((en:num->A->complex) n)) sums
     measure_integral m2 (fl:B->complex)) ix`
  (LABEL_TAC "ser") THENL
   [REWRITE_TAC[sums] THEN
    SUBGOAL_THEN
     `!n:num.
        vsum (ix INTER (0..n))
             (\j. (a:(A->complex)->complex) ((en:num->A->complex) j)) =
        measure_integral m2
          (\y:B. vsum (ix INTER (0..n))
                      (\j. (tm:(A->complex)->B->complex) (en j) y)) /\
        measure_integrable m2
          (\y:B. vsum (ix INTER (0..n)) (\j. tm (en j) y))`
    (fun th -> REWRITE_TAC[th] THEN LABEL_TAC "psum" th) THENL
     [X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`m2:B measure_space`;
        `\j:num. (tm:(A->complex)->B->complex) ((en:num->A->complex) j)`;
        `ix INTER (0..n)`] MEASURE_INTEGRAL_VSUM) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [SIMP_TAC[FINITE_INTER; FINITE_NUMSEG] THEN X_GEN_TAC `j:num` THEN
        REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
        USE_THEN "coef" (MP_TAC o SPEC `(en:num->A->complex) j`) THEN
        ANTS_TAC THENL
         [USE_THEN "enb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          SIMP_TAC[]];
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
        X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
        REWRITE_TAC[] THEN
        USE_THEN "coef" (MP_TAC o SPEC `(en:num->A->complex) j`) THEN
        ANTS_TAC THENL
         [USE_THEN "enb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          SIMP_TAC[]]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`m2:B measure_space`;
      `\(n:num) (y:B).
          vsum (ix INTER (0..n))
               (\j. (tm:(A->complex)->B->complex)
                      ((en:num->A->complex) j) y)`;
      `fl:B->complex`; `bd:B->real`] MEASURE_DOMINATED_CONVERGENCE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [(* the partial sums are dominated by bd *)
      X_GEN_TAC `n:num` THEN USE_THEN "good" MP_TAC THEN
      MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] MEASURE_AE_MONO) THEN
      X_GEN_TAC `y:B` THEN REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "ybd") ASSUME_TAC))) THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum (ix INTER (0..n))
            (\j. norm((tm:(A->complex)->B->complex)
                        ((en:num->A->complex) j) y))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_NORM THEN SIMP_TAC[FINITE_INTER; FINITE_NUMSEG];
        ALL_TAC] THEN
      USE_THEN "ybd" (MP_TAC o SPEC
       `IMAGE (en:num->A->complex) (ix INTER (0..n))`) THEN
      ANTS_TAC THENL
       [SIMP_TAC[FINITE_IMAGE; FINITE_INTER; FINITE_NUMSEG] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
        REPEAT STRIP_TAC THEN USE_THEN "enb" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL
       [`en:num->A->complex`;
        `\e:A->complex. norm((tm:(A->complex)->B->complex) e y)`;
        `ix INTER (0..n)`] SUM_IMAGE) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_INTER] THEN
        USE_THEN "inj" (fun th -> MESON_TAC[th]);
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
      (* and converge to fl y: the unordered sum over b is a series *)
      USE_THEN "good" MP_TAC THEN
      MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] MEASURE_AE_MONO) THEN
      X_GEN_TAC `y:B` THEN REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "ysum")
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yoff")))) THEN
      REWRITE_TAC[GSYM sums] THEN MATCH_MP_TAC FAMILY_SUMS_SERIES THEN
      MP_TAC(ISPECL
       [`en:num->A->complex`; `ix:num->bool`;
        `\e:A->complex. (tm:(A->complex)->B->complex) e y`;
        `(fl:B->complex) y`] FAMILY_SUMS_REINDEX) THEN
      ANTS_TAC THENL
       [USE_THEN "inj" (fun th -> MESON_TAC[th]);
        REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL
       [`b:(A->complex)->bool`; `IMAGE (en:num->A->complex) ix`;
        `\e:A->complex. (tm:(A->complex)->B->complex) e y`;
        `(fl:B->complex) y`] FAMILY_SUMS_SUPERSET) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[COMPLEX_VEC_0];
        DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  (* the unordered sum over b is the sum of that series *)
  USE_THEN "summ" (MP_TAC o
    GEN_REWRITE_RULE I [GSYM FAMILY_SUMS_FAMILY_SUM]) THEN
  ABBREV_TAC `l = family_sum b (a:(A->complex)->complex)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `measure_integral m2 (fl:B->complex) = l` SUBST1_TAC THENL
   [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`\n:num. (a:(A->complex)->complex) ((en:num->A->complex) n)`;
    `ix:num->bool`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC FAMILY_SUMS_SERIES THEN
  MP_TAC(ISPECL
   [`en:num->A->complex`; `ix:num->bool`; `a:(A->complex)->complex`;
    `l:complex`] FAMILY_SUMS_REINDEX) THEN
  ANTS_TAC THENL
   [USE_THEN "inj" (fun th -> MESON_TAC[th]);
    REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`b:(A->complex)->bool`; `IMAGE (en:num->A->complex) ix`;
    `a:(A->complex)->complex`; `l:complex`] FAMILY_SUMS_SUPERSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_VEC_0];
    DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Hilbert-Schmidt norm: the trace of the product of the operator of     *)
(* the adjoint kernel with the operator, term by term (the adjoint           *)
(* identity) and as a double integral (Fubini).                              *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_hs_trace_saved_interface;;
type_invention_error := cbd_hs_trace_saved_tie;;
